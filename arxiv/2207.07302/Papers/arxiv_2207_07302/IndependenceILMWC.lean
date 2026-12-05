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

public import Papers.arxiv_2207_07302.Independence

import Mathlib.Tactic.FinCases

/-!
# Section 4 (Independence): Example 9 (No ILMWC) and Logical Independence

This module formalizes Example 9 (`\label{noihc}`, `main.tex`,
lines 601–623) and the combined logical independence theorem (`\label{sec:ax}`, lines 572–623)
of Michele Aleandri, Vito Fragnelli, and Stefano Moretti, *Lexicographic Ranking based on Minimal
Winning Coalitions* (`arXiv:2207.07302v2`):

- **Reverse coalition-size profile and Example 9 errata (`\label{noihc}`, lines 601–623)**:
  We define the reverse coalition-size profile $\overline{\theta}_v(i) = (i_n, \dots, i_1)$
  (`SimpleGame.revTheta`), verify the reversed lexicographic comparison
  $\overline{\theta}_{v'}(2) = (0, 1, 0, 1, 0) >_L (0, 0, 3, 1, 0) = \overline{\theta}_{v'}(1)$
  on `example6Game` (`revTheta_example6Game`), and formalize the two discrepancies in the paper's
  piecewise definition `example9LiteralAsymm`:
  1. in `example6Game` ($v'$ of Example 6), player `1` is actually strictly more desirable than
     player `2` ($1 \succ^{v'} 2$, `strictlyDesirable_example6Game_0_1`), so the literal piecewise
     formula ranks $1 \, P_{ILMWC}^{v'} \, 2$ rather than $2 \, P_{ILMWC}^{v'} \, 1$
     (`example9LiteralAsymm_example6Game_0_1`), and
  2. `example9LiteralAsymm` violates Property 2 (AMWC) on the 5-player AMWC pair
     `example9AMWCCounterexampleGame1` vs `example9AMWCCounterexampleGame2`
     (`not_amwc_example9LiteralAsymm`).
- **Repaired `noILMWCSolution` on `Fin 5`**:
  Comparing the transformed coalition-size profile
  `noILMWCProfile` ($(\theta_1, 3\theta_2 + \theta_3, \theta_3, \theta_4, \theta_5)$)
  lexicographically defines a valid total-preorder ranking solution `noILMWCSolution` on `Fin 5`
  satisfying Property 1 (`satisfiesDesirableMonotonicity_noILMWCSolution`) and Property 2
  (`satisfiesAMWC_noILMWCSolution`), while violating Property 3
  (`not_satisfiesILMWC_noILMWCSolution` on `noILMWCBaseGame` vs `noILMWCExtGame`).
- **Logical independence (`logical_independence_of_axioms`)**:
  Combining `noDMSolution`, `noAMWCSolution` (from `Papers.arxiv_2207_07302.Independence`), and
  `noILMWCSolution` establishes the logical independence of Properties 1 (DM), 2 (AMWC), and 3
  (ILMWC) on 5-player simple games.

## Formalization Notes

In Example 9 (`\label{noihc}`, `main.tex`, lines 601–623), the
paper asserts (line 620) that $(1, 2) \notin \succeq^{v'}$ and $(2, 1) \notin \succeq^{v'}$ in
game $v'$ of Example 6 (`example6Game`), whereas in fact $1 \succ^{v'} 2$
(`strictlyDesirable_example6Game_0_1`); moreover, ordering desirability-incomparable players by
$\overline{\theta}_v$ (`example9LiteralAsymm`) fails Property 2 (AMWC)
(`not_amwc_example9LiteralAsymm`). Using the lexicographic comparison of `noILMWCProfile`
($(\theta_1, 3\theta_2 + \theta_3, \theta_3, \theta_4, \theta_5)$) on `Fin 5` gives a ranking
solution `noILMWCSolution` satisfying DM and AMWC while violating ILMWC.
-/

namespace Papers.arxiv_2207_07302

open Finset

public section

/-! ### 1. Example 9: No Property 3 (ILMWC) -/

section Example9

/-! #### 1a. The reverse coalition-size profile $\overline{\theta}_v$ and Example 9 errata -/

/-- The reverse coalition-size profile $\overline{\theta}_v(i) = (i_n, \dots, i_1)$ of Example 9
(`\label{noihc}`, `main.tex`, line 603). -/
noncomputable def SimpleGame.revTheta {N : Type*} [Fintype N] [DecidableEq N]
    (v : SimpleGame N) (i : N) (m : Fin (Fintype.card N)) : ℕ :=
  v.sizeCount i (Fintype.card N - m.val)

/-- Definitional expansion of `SimpleGame.revTheta`. -/
theorem SimpleGame.revTheta_def {N : Type*} [Fintype N] [DecidableEq N]
    (v : SimpleGame N) (i : N) (m : Fin (Fintype.card N)) :
    v.revTheta i m = v.sizeCount i (Fintype.card N - m.val) := by
  rfl

/-- In `example6Game` ($v'$ of Examples 6 and 9),
$\overline{\theta}_{v'}(2) = (0, 1, 0, 1, 0) >_L (0, 0, 3, 1, 0) = \overline{\theta}_{v'}(1)$
(for players `1` and `2`, indices `0` and `1`), matching
`main.tex`, line 621. -/
theorem revTheta_example6Game :
    (∀ m : Fin 5,
      example6Game.revTheta 0 ⟨m.val, m.isLt⟩ = ![0, 0, 3, 1, 0] m) ∧
    (∀ m : Fin 5,
      example6Game.revTheta 1 ⟨m.val, m.isLt⟩ = ![0, 1, 0, 1, 0] m) ∧
    lexGt (example6Game.revTheta 1) (example6Game.revTheta 0) := by
  simp only [SimpleGame.revTheta_def, SimpleGame.sizeCount_eq_card_filter,
    minWinningCoalitions_example6Game, Fintype.card_fin]
  refine ⟨by decide, by decide, ?_⟩
  rw [lexGt_iff]
  simp only [SimpleGame.revTheta_def, SimpleGame.sizeCount_eq_card_filter,
    minWinningCoalitions_example6Game, Fintype.card_fin]
  refine ⟨⟨1, by decide⟩, fun t ht ↦ ?_, by decide⟩
  revert t ht; decide

/-- Discrepancy 1 in Example 9 (`main.tex`, line 620):
contrary to the claim in line 620 that $(1, 2) \notin \succeq^{v'}$ and $(2, 1) \notin \succeq^{v'}$
in game $v'$ of Example 6 (`example6Game`), player `1` (index `0`) is in fact strictly more
desirable than player `2` (index `1`) in `example6Game` ($1 \succ^{v'} 2$). -/
theorem strictlyDesirable_example6Game_0_1 :
    example6Game.StrictlyDesirable 0 1 := by
  simp only [GameTheory.Coalition.SimpleGame.strictlyDesirable_iff,
    GameTheory.Coalition.SimpleGame.desirable_iff, example6Game_def,
    GameTheory.Coalition.SimpleGame.mem_ofMinWinningCoalitions_iff]
  decide

/-- The literal strict relation $P_{ILMWC}^v$ from the piecewise formula in Example 9
(`main.tex`, lines 604–612):
$i \, P_{ILMWC}^v \, j$ holds if $i \succ^v j$, or if $(i, j) \notin \succeq^v$,
$(j, i) \notin \succeq^v$, and $\overline{\theta}_v(i) >_L \overline{\theta}_v(j)$. -/
def example9LiteralAsymm {N : Type*} [Fintype N] [DecidableEq N]
    (v : SimpleGame N) (i j : N) : Prop :=
  v.StrictlyDesirable i j ∨
  (¬ v.Desirable i j ∧ ¬ v.Desirable j i ∧ lexGt (v.revTheta i) (v.revTheta j))

/-- Definitional expansion of `example9LiteralAsymm`. -/
theorem example9LiteralAsymm_def {N : Type*} [Fintype N] [DecidableEq N]
    (v : SimpleGame N) (i j : N) :
    example9LiteralAsymm v i j =
      (v.StrictlyDesirable i j ∨
        (¬ v.Desirable i j ∧ ¬ v.Desirable j i ∧ lexGt (v.revTheta i) (v.revTheta j))) := by
  rfl

/-- Because $1 \succ^{v'} 2$ in `example6Game` (`strictlyDesirable_example6Game_0_1`), the literal
formula `example9LiteralAsymm` of Example 9 actually satisfies $1 \, P_{ILMWC}^{v'} \, 2$ (and not
$2 \, P_{ILMWC}^{v'} \, 1$) on `example6Game`. -/
theorem example9LiteralAsymm_example6Game_0_1 :
    example9LiteralAsymm example6Game 0 1 ∧ ¬ example9LiteralAsymm example6Game 1 0 := by
  have h01 := (example6Game.strictlyDesirable_iff_desirable_and_not_desirable 0 1).mp
    strictlyDesirable_example6Game_0_1
  refine ⟨Or.inl strictlyDesirable_example6Game_0_1, ?_⟩
  rintro (h21 | ⟨_, hnot12, _⟩)
  · exact h01.2 ((GameTheory.Coalition.SimpleGame.strictlyDesirable_iff _ _ _).mp h21).1
  · exact hnot12 h01.1

/-- First game $\mathcal{W}^{v_1}_{\min} = \{\{1, 2\}, \{1, 3\}, \{2, 3, 4\}\}$
(`{{0, 1}, {0, 2}, {1, 2, 3}}`) on `Fin 5` showing that the literal piecewise definition
`example9LiteralAsymm` in Example 9 violates Property 2 (AMWC). -/
@[expose]
def example9AMWCCounterexampleCoalitions1 : Finset (Finset (Fin 5)) :=
  {{0, 1}, {0, 2}, {1, 2, 3}}

/-- Definitional expansion of `example9AMWCCounterexampleCoalitions1`. -/
theorem example9AMWCCounterexampleCoalitions1_def :
    example9AMWCCounterexampleCoalitions1 = {{0, 1}, {0, 2}, {1, 2, 3}} := rfl

/-- `example9AMWCCounterexampleCoalitions1` is valid. -/
theorem example9AMWCCounterexampleCoalitions1_valid :
    example9AMWCCounterexampleCoalitions1.Nonempty ∧
    ∅ ∉ example9AMWCCounterexampleCoalitions1 ∧
    IsAntichain (· ⊆ ·) (example9AMWCCounterexampleCoalitions1 : Set (Finset (Fin 5))) := by
  refine ⟨by decide, by decide, ?_⟩
  change ∀ A ∈ example9AMWCCounterexampleCoalitions1,
    ∀ B ∈ example9AMWCCounterexampleCoalitions1, A ≠ B → ¬ A ⊆ B
  decide

/-- The game $v_1$ with $\mathcal{W}^{v_1}_{\min} = \{\{1, 2\}, \{1, 3\}, \{2, 3, 4\}\}$. -/
def example9AMWCCounterexampleGame1 : SimpleGame (Fin 5) :=
  GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions example9AMWCCounterexampleCoalitions1
    example9AMWCCounterexampleCoalitions1_valid.1
    example9AMWCCounterexampleCoalitions1_valid.2.1

/-- Definitional expansion of `example9AMWCCounterexampleGame1`. -/
theorem example9AMWCCounterexampleGame1_def :
    example9AMWCCounterexampleGame1 =
      GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions example9AMWCCounterexampleCoalitions1
        example9AMWCCounterexampleCoalitions1_valid.1
        example9AMWCCounterexampleCoalitions1_valid.2.1 := by
  rfl

/-- Winning coalition membership in `example9AMWCCounterexampleGame1`. -/
@[simp]
theorem mem_example9AMWCCounterexampleGame1_winning_iff {S : Finset (Fin 5)} :
    S ∈ example9AMWCCounterexampleGame1.winning ↔
      ∃ W ∈ example9AMWCCounterexampleCoalitions1, W ⊆ S := by
  rw [example9AMWCCounterexampleGame1_def,
    GameTheory.Coalition.SimpleGame.mem_ofMinWinningCoalitions_iff]

/-- Minimal winning coalitions of `example9AMWCCounterexampleGame1`. -/
@[simp]
theorem minWinningCoalitions_example9AMWCCounterexampleGame1 :
    example9AMWCCounterexampleGame1.minWinningCoalitions =
      example9AMWCCounterexampleCoalitions1 :=
  GameTheory.Coalition.SimpleGame.minWinningCoalitions_ofMinWinningCoalitions
    example9AMWCCounterexampleCoalitions1_valid.1
    example9AMWCCounterexampleCoalitions1_valid.2.1
    example9AMWCCounterexampleCoalitions1_valid.2.2

/-- Second game $\mathcal{W}^{v_2}_{\min} = \{\{1, 2\}, \{1, 3\}, \{2, 4, 5\}\}$
(`{{0, 1}, {0, 2}, {1, 3, 4}}`) on `Fin 5`, obtained from `example9AMWCCounterexampleGame1` by
swapping $\{3, 4\}$ and $\{4, 5\}$ in $2^{\{3, 4, 5\}}$. -/
@[expose]
def example9AMWCCounterexampleCoalitions2 : Finset (Finset (Fin 5)) :=
  {{0, 1}, {0, 2}, {1, 3, 4}}

/-- Definitional expansion of `example9AMWCCounterexampleCoalitions2`. -/
theorem example9AMWCCounterexampleCoalitions2_def :
    example9AMWCCounterexampleCoalitions2 = {{0, 1}, {0, 2}, {1, 3, 4}} := rfl

/-- `example9AMWCCounterexampleCoalitions2` is valid. -/
theorem example9AMWCCounterexampleCoalitions2_valid :
    example9AMWCCounterexampleCoalitions2.Nonempty ∧
    ∅ ∉ example9AMWCCounterexampleCoalitions2 ∧
    IsAntichain (· ⊆ ·) (example9AMWCCounterexampleCoalitions2 : Set (Finset (Fin 5))) := by
  refine ⟨by decide, by decide, ?_⟩
  change ∀ A ∈ example9AMWCCounterexampleCoalitions2,
    ∀ B ∈ example9AMWCCounterexampleCoalitions2, A ≠ B → ¬ A ⊆ B
  decide

/-- The game $v_2$ with $\mathcal{W}^{v_2}_{\min} = \{\{1, 2\}, \{1, 3\}, \{2, 4, 5\}\}$. -/
def example9AMWCCounterexampleGame2 : SimpleGame (Fin 5) :=
  GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions example9AMWCCounterexampleCoalitions2
    example9AMWCCounterexampleCoalitions2_valid.1
    example9AMWCCounterexampleCoalitions2_valid.2.1

/-- Definitional expansion of `example9AMWCCounterexampleGame2`. -/
theorem example9AMWCCounterexampleGame2_def :
    example9AMWCCounterexampleGame2 =
      GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions example9AMWCCounterexampleCoalitions2
        example9AMWCCounterexampleCoalitions2_valid.1
        example9AMWCCounterexampleCoalitions2_valid.2.1 := by
  rfl

/-- Winning coalition membership in `example9AMWCCounterexampleGame2`. -/
@[simp]
theorem mem_example9AMWCCounterexampleGame2_winning_iff {S : Finset (Fin 5)} :
    S ∈ example9AMWCCounterexampleGame2.winning ↔
      ∃ W ∈ example9AMWCCounterexampleCoalitions2, W ⊆ S := by
  rw [example9AMWCCounterexampleGame2_def,
    GameTheory.Coalition.SimpleGame.mem_ofMinWinningCoalitions_iff]

/-- Minimal winning coalitions of `example9AMWCCounterexampleGame2`. -/
@[simp]
theorem minWinningCoalitions_example9AMWCCounterexampleGame2 :
    example9AMWCCounterexampleGame2.minWinningCoalitions =
      example9AMWCCounterexampleCoalitions2 :=
  GameTheory.Coalition.SimpleGame.minWinningCoalitions_ofMinWinningCoalitions
    example9AMWCCounterexampleCoalitions2_valid.1
    example9AMWCCounterexampleCoalitions2_valid.2.1
    example9AMWCCounterexampleCoalitions2_valid.2.2

/-- The subcoalition $\{3, 4\}$ (`{2, 3}`) in $2^{N \setminus \{1, 2\}}$. -/
@[expose]
def subcoalition23 : SubcoalitionWithout (Fin 5) 0 1 :=
  ⟨{2, 3}, by decide, by decide⟩

/-- The subcoalition $\{4, 5\}$ (`{3, 4}`) in $2^{N \setminus \{1, 2\}}$. -/
@[expose]
def subcoalition34 : SubcoalitionWithout (Fin 5) 0 1 :=
  ⟨{3, 4}, by decide, by decide⟩

/-- Discrepancy 2 in Example 9 (`main.tex`, lines 601–612, 620–621):
the games $v_1$ (`example9AMWCCounterexampleGame1`) and $v_2$ (`example9AMWCCounterexampleGame2`)
form an AMWC pair for players `1` and `2` (indices `0` and `1`), yet the piecewise relation
`example9LiteralAsymm` ranks $1 \, P_{ILMWC}^{v_1} \, 2$ in $v_1$ (since $1 \succ^{v_1} 2$) and
$2 \, P_{ILMWC}^{v_2} \, 1$ in $v_2$ (since $1$ and $2$ are desirability-incomparable in $v_2$ and
$\overline{\theta}_{v_2}(2) = (0, 0, 1, 1, 0) >_L (0, 0, 0, 2, 0) = \overline{\theta}_{v_2}(1)$),
violating Property 2 (AMWC). -/
theorem not_amwc_example9LiteralAsymm :
    IsAMWCPair example9AMWCCounterexampleGame1 example9AMWCCounterexampleGame2 0 1
      (Equiv.swap subcoalition23 subcoalition34) ∧
    example9LiteralAsymm example9AMWCCounterexampleGame1 0 1 ∧
    ¬ example9LiteralAsymm example9AMWCCounterexampleGame2 0 1 ∧
    example9LiteralAsymm example9AMWCCounterexampleGame2 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isAMWCPair_iff]
    refine ⟨fun ⟨S, h0, h1⟩ ↦ ?_, fun ⟨S, h0, h1⟩ ↦ ?_, fun ⟨S, h0, h1⟩ ↦ ?_⟩
    · revert S h0 h1; decide
    · rw [minWinningCoalitions_example9AMWCCounterexampleGame1,
        minWinningCoalitions_example9AMWCCounterexampleGame2]
      revert S h0 h1; decide
    · rw [minWinningCoalitions_example9AMWCCounterexampleGame1,
        minWinningCoalitions_example9AMWCCounterexampleGame2]
      revert S h0 h1; decide
  · left
    simp only [GameTheory.Coalition.SimpleGame.strictlyDesirable_iff,
      GameTheory.Coalition.SimpleGame.desirable_iff,
      mem_example9AMWCCounterexampleGame1_winning_iff]
    decide
  · rintro (hstrict | ⟨_, _, hgt⟩)
    · simp only [GameTheory.Coalition.SimpleGame.strictlyDesirable_iff,
        GameTheory.Coalition.SimpleGame.desirable_iff,
        mem_example9AMWCCounterexampleGame2_winning_iff] at hstrict
      revert hstrict; decide
    · rw [lexGt_iff] at hgt
      simp only [SimpleGame.revTheta_def, SimpleGame.sizeCount_eq_card_filter,
        minWinningCoalitions_example9AMWCCounterexampleGame2, Fintype.card_fin] at hgt
      obtain ⟨m, h_eq, h_lt⟩ := hgt
      revert m h_eq h_lt; decide
  · right
    simp only [GameTheory.Coalition.SimpleGame.desirable_iff,
      mem_example9AMWCCounterexampleGame2_winning_iff]
    refine ⟨by decide, by decide, ?_⟩
    rw [lexGt_iff]
    simp only [SimpleGame.revTheta_def, SimpleGame.sizeCount_eq_card_filter,
      minWinningCoalitions_example9AMWCCounterexampleGame2, Fintype.card_fin]
    refine ⟨⟨2, by decide⟩, fun t ht ↦ ?_, by decide⟩
    revert t ht; decide

/-! #### 1b. The repaired ranking solution `noILMWCSolution` satisfying DM and AMWC but not ILMWC -/

/-- The transformed coalition-size profile
$M(\theta_1, \theta_2, \theta_3, \theta_4, \theta_5) =
(\theta_1, 3\theta_2 + \theta_3, \theta_3, \theta_4, \theta_5)$ on 5-player simple games. -/
noncomputable def noILMWCProfile (v : SimpleGame (Fin 5)) (i : Fin 5) : Fin 5 → ℕ :=
  ![v.theta i 0, 3 * v.theta i 1 + v.theta i 2, v.theta i 2, v.theta i 3, v.theta i 4]

/-- Definitional expansion of `noILMWCProfile`. -/
theorem noILMWCProfile_def (v : SimpleGame (Fin 5)) (i : Fin 5) :
    noILMWCProfile v i =
      ![v.theta i 0, 3 * v.theta i 1 + v.theta i 2, v.theta i 2, v.theta i 3, v.theta i 4] := by
  rfl

/-- The ranking solution `noILMWCSolution` on `Fin 5` comparing `noILMWCProfile v i`
lexicographically. It satisfies Properties 1 (Desirable Monotonicity) and 2 (AMWC) on all
5-player simple games, while violating Property 3 (ILMWC). -/
noncomputable def noILMWCSolution : RankingSolution (Fin 5) :=
  fun v ↦ totalPreorderOfOrder (fun i ↦ toLex (noILMWCProfile v i))

/-- Definitional expansion of `noILMWCSolution`. -/
theorem noILMWCSolution_def :
    noILMWCSolution = fun v ↦ totalPreorderOfOrder (fun i ↦ toLex (noILMWCProfile v i)) := by
  rfl

/-- Explicit characterization of `noILMWCSolution v i j`. -/
@[simp]
theorem noILMWCSolution_apply (v : SimpleGame (Fin 5)) (i j : Fin 5) :
    noILMWCSolution v i j ↔ lexGe (noILMWCProfile v i) (noILMWCProfile v j) := by
  rw [noILMWCSolution_def, totalPreorderOfOrder_apply, lexGe_def]

/-- Explicit characterization of the strict part `(noILMWCSolution v).Strict i j`. -/
theorem noILMWCSolution_asymmPart_iff (v : SimpleGame (Fin 5)) (i j : Fin 5) :
    (noILMWCSolution v).Strict i j ↔ lexGt (noILMWCProfile v i) (noILMWCProfile v j) := by
  rw [noILMWCSolution_def, strict_totalPreorderOfOrder, lexGt_def]
  rfl

/-- Key combinatorial bound on `Fin 5`: if player $i$ is at least as desirable as player $j$
($i \succeq^v j$) and $v.\mathrm{theta}\,j\,1 < v.\mathrm{theta}\,i\,1$, then
$3 \cdot v.\mathrm{theta}\,j\,1 + v.\mathrm{theta}\,j\,2 <
3 \cdot v.\mathrm{theta}\,i\,1 + v.\mathrm{theta}\,i\,2$. -/
theorem theta_weighted_lt_of_desirable_fin5 (v : SimpleGame (Fin 5)) {i j : Fin 5}
    (hdes : v.Desirable i j) (hlt1 : v.theta j 1 < v.theta i 1) :
    3 * v.theta j 1 + v.theta j 2 < 3 * v.theta i 1 + v.theta i 2 := by
  have hij : i ≠ j := fun h ↦ lt_irrefl _ (h ▸ hlt1)
  have hU_card : ((Finset.univ.erase i).erase j).card = 3 := by
    clear hdes hlt1 v; revert i j hij; decide
  let U2 := Finset.univ.filter fun S : Finset (Fin 5) ↦ j ∉ S ∧ i ∉ S ∧ S.card + 1 = 3
  have hU2_card : U2.card = 3 := by
    change (Finset.univ.filter fun S : Finset (Fin 5) ↦ j ∉ S ∧ i ∉ S ∧ S.card + 1 = 3).card = 3
    clear U2 hU_card hdes hlt1 v; revert i j hij; decide
  have hboth2 :
      (v.minWinningCoalitions.filter fun W ↦ j ∈ W ∧ i ∈ W ∧ W.card = 2) =
      (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∈ W ∧ W.card = 2) := by
    ext W; simp [and_left_comm]
  have hboth3 :
      (v.minWinningCoalitions.filter fun W ↦ j ∈ W ∧ i ∈ W ∧ W.card = 3) =
      (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∈ W ∧ W.card = 3) := by
    ext W; simp [and_left_comm]
  simp only [SimpleGame.theta_apply] at hlt1 ⊢
  change v.sizeCount j 2 < v.sizeCount i 2 at hlt1
  change 3 * v.sizeCount j 2 + v.sizeCount j 3 < 3 * v.sizeCount i 2 + v.sizeCount i 3
  rw [v.sizeCount_eq_both_add_only i j 2, v.sizeCount_eq_both_add_only j i 2, hboth2] at hlt1 ⊢
  rw [v.sizeCount_eq_both_add_only i j 3, v.sizeCount_eq_both_add_only j i 3, hboth3]
  rw [v.card_minWinningCoalitions_only_eq hij 2,
    v.card_minWinningCoalitions_only_eq (Ne.symm hij) 2] at hlt1 ⊢
  rw [v.card_minWinningCoalitions_only_eq hij 3,
    v.card_minWinningCoalitions_only_eq (Ne.symm hij) 3]
  let P_i2 := Finset.univ.filter fun S : Finset (Fin 5) ↦
    i ∉ S ∧ j ∉ S ∧ S.card + 1 = 2 ∧ S ∪ {i} ∈ v.minWinningCoalitions
  let P_j2 := Finset.univ.filter fun S : Finset (Fin 5) ↦
    j ∉ S ∧ i ∉ S ∧ S.card + 1 = 2 ∧ S ∪ {j} ∈ v.minWinningCoalitions
  let P_i3 := Finset.univ.filter fun S : Finset (Fin 5) ↦
    i ∉ S ∧ j ∉ S ∧ S.card + 1 = 3 ∧ S ∪ {i} ∈ v.minWinningCoalitions
  let P_j3 := Finset.univ.filter fun S : Finset (Fin 5) ↦
    j ∉ S ∧ i ∉ S ∧ S.card + 1 = 3 ∧ S ∪ {j} ∈ v.minWinningCoalitions
  change (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∈ W ∧ W.card = 2).card + P_j2.card <
    (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∈ W ∧ W.card = 2).card + P_i2.card at hlt1
  change 3 * ((v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∈ W ∧ W.card = 2).card +
      P_j2.card) +
      ((v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∈ W ∧ W.card = 3).card + P_j3.card) <
    3 * ((v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∈ W ∧ W.card = 2).card + P_i2.card) +
      ((v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∈ W ∧ W.card = 3).card + P_i3.card)
  have hlt_P2 : P_j2.card < P_i2.card := by omega
  have hPj3_sub : P_j3 ⊆ U2 := fun S hS ↦ by
    rcases mem_filter.mp hS with ⟨_, hjS, hiS, hSc, _⟩
    exact mem_filter.mpr ⟨mem_univ _, hjS, hiS, hSc⟩
  have hPj3_le : P_j3.card ≤ 3 := hU2_card ▸ card_le_card hPj3_sub
  rcases lt_or_eq_of_le hPj3_le with hPj3_lt | hPj3_eq
  · omega
  · have hPj3_eq_U2 : P_j3 = U2 := eq_of_subset_of_card_le hPj3_sub (by omega)
    by_cases hPi3_pos : 0 < P_i3.card
    · omega
    · have hPi3_empty : P_i3 = ∅ := card_eq_zero.mp (by omega)
      by_cases hPi2_gt1 : P_j2.card + 2 ≤ P_i2.card
      · omega
      · -- The impossible case: `P_j3 = U2`, `P_i3 = ∅`, and `P_i2.card = P_j2.card + 1 = 1`
        have hPi2_pos : 0 < P_i2.card := by omega
        obtain ⟨T₀, hT₀⟩ := card_pos.mp hPi2_pos
        rcases (mem_filter.mp hT₀).2 with ⟨hiT₀, hjT₀, hT₀c, hT₀_win⟩
        let S₀ : Finset (Fin 5) := ((Finset.univ.erase i).erase j) \ T₀
        have hS₀_U2 : S₀ ∈ U2 := by
          have hT₀_sub : T₀ ⊆ (Finset.univ.erase i).erase j := fun x hx ↦ by
            simp only [mem_erase, mem_univ, and_true]
            exact ⟨fun h ↦ hjT₀ (h ▸ hx), fun h ↦ hiT₀ (h ▸ hx)⟩
          have hS₀_card : S₀.card = 2 := by
            rw [card_sdiff_of_subset hT₀_sub, hU_card]
            omega
          refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, by omega⟩
          · simp [S₀]
          · simp [S₀]
        have hS₀_Pj3 : S₀ ∈ P_j3 := hPj3_eq_U2 ▸ hS₀_U2
        rcases (mem_filter.mp hS₀_Pj3).2 with ⟨hjS₀, hiS₀, hS₀c, hS₀j_mwc⟩
        have hS₀i_win : S₀ ∪ {i} ∈ v.winning :=
          (GameTheory.Coalition.SimpleGame.desirable_iff v i j).mp hdes S₀ hiS₀ hjS₀
            (v.winning_of_mem_minWinningCoalitions hS₀j_mwc)
        obtain ⟨W, hW_mwc, hW_sub⟩ :=
          v.mem_winning_iff_exists_mem_minWinningCoalitions.mp hS₀i_win
        have hiW : i ∈ W := by
          by_contra hiW
          have hW_S₀ : W ⊆ S₀ := fun x hx ↦ by
            rcases mem_union.mp (hW_sub hx) with hxS₀ | hxi
            · exact hxS₀
            · exact False.elim (hiW (mem_singleton.mp hxi ▸ hx))
          have hW_S₀j : W ⊆ S₀ ∪ {j} := hW_S₀.trans subset_union_left
          have hW_ne : W ≠ S₀ ∪ {j} := fun hEq ↦
            hjS₀ (hW_S₀ (hEq ▸ mem_union_right S₀ (mem_singleton_self j)))
          exact v.isAntichain_minWinningCoalitions hW_mwc hS₀j_mwc hW_ne hW_S₀j
        have hjW : j ∉ W := fun hjW ↦ by
          rcases mem_union.mp (hW_sub hjW) with hjS₀' | hji
          · exact hjS₀ hjS₀'
          · exact hij (mem_singleton.mp hji).symm
        let T : Finset (Fin 5) := W.erase i
        have hTW : T ∪ {i} = W := by
          rw [union_comm, ← insert_eq, insert_erase hiW]
        have hiT : i ∉ T := notMem_erase i W
        have hjT : j ∉ T := fun h ↦ hjW (mem_of_mem_erase h)
        have hT_S₀ : T ⊆ S₀ := fun x hx ↦ by
          rcases mem_union.mp (hW_sub (mem_of_mem_erase hx)) with hxS₀ | hxi
          · exact hxS₀
          · exact False.elim ((ne_of_mem_erase hx) (mem_singleton.mp hxi))
        have hT_le : T.card ≤ 2 := by
          have := card_le_card hT_S₀
          omega
        have hT_ne0 : T.card ≠ 0 := fun h0 ↦ by
          have hTeq : T = ∅ := card_eq_zero.mp h0
          have hWeq : W = {i} := by rw [← hTW, hTeq, empty_union]
          have hW_sub_T₀i : W ⊆ T₀ ∪ {i} := hWeq ▸ subset_union_right
          have hW_ne_T₀i : W ≠ T₀ ∪ {i} := fun hEq ↦ by
            have hc := congrArg Finset.card hEq
            rw [hWeq, card_singleton,
              card_union_of_disjoint (disjoint_singleton_right.mpr hiT₀), card_singleton] at hc
            omega
          exact v.isAntichain_minWinningCoalitions hW_mwc hT₀_win hW_ne_T₀i hW_sub_T₀i
        have hT_ne2 : T.card ≠ 2 := fun h2 ↦ by
          have hT_Pi3 : T ∈ P_i3 :=
            mem_filter.mpr ⟨mem_univ _, hiT, hjT, by omega, hTW ▸ hW_mwc⟩
          rw [hPi3_empty] at hT_Pi3
          exact notMem_empty T hT_Pi3
        have hT_card1 : T.card = 1 := by omega
        have hT_Pi2 : T ∈ P_i2 :=
          mem_filter.mpr ⟨mem_univ _, hiT, hjT, by omega, hTW ▸ hW_mwc⟩
        have hPj2_empty : P_j2 = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro A hA
          rcases (mem_filter.mp hA).2 with ⟨hjA, hiA, hAc, hAj_mwc⟩
          obtain ⟨a, rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
          have ha_U : a ∈ (Finset.univ.erase i).erase j := by
            simp only [mem_erase, mem_univ, and_true]
            exact ⟨fun h ↦ hjA (h ▸ mem_singleton_self a),
              fun h ↦ hiA (h ▸ mem_singleton_self a)⟩
          have hUa_card : (((Finset.univ.erase i).erase j).erase a).card = 2 := by
            rw [card_erase_of_mem ha_U, hU_card]
          obtain ⟨b, hb⟩ := card_pos.mp
            (show 0 < (((Finset.univ.erase i).erase j).erase a).card by omega)
          let B : Finset (Fin 5) := ((Finset.univ.erase i).erase j).erase b
          have hb_ne_a : b ≠ a := (mem_erase.mp hb).1
          have hb_U : b ∈ (Finset.univ.erase i).erase j := (mem_erase.mp hb).2
          have hB_card : B.card = 2 := by
            rw [card_erase_of_mem hb_U, hU_card]
          have hB_U2 : B ∈ U2 := by
            refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, by omega⟩
            · simp [B]
            · simp [B]
          have hB_Pj3 : B ∈ P_j3 := hPj3_eq_U2 ▸ hB_U2
          have hBj_mwc : B ∪ {j} ∈ v.minWinningCoalitions := (mem_filter.mp hB_Pj3).2.2.2.2
          have ha_B : a ∈ B := mem_erase.mpr ⟨hb_ne_a.symm, ha_U⟩
          have hsub : {a} ∪ {j} ⊆ B ∪ {j} :=
            union_subset_union_left (singleton_subset_iff.mpr ha_B)
          have hne : {a} ∪ {j} ≠ B ∪ {j} := fun hEq ↦ by
            have hc := congrArg Finset.card hEq
            have hjB : j ∉ B := by simp [B]
            rw [card_union_of_disjoint (disjoint_singleton_right.mpr hjA),
              card_union_of_disjoint (disjoint_singleton_right.mpr hjB),
              card_singleton, hB_card] at hc
            omega
          exact v.isAntichain_minWinningCoalitions hAj_mwc hBj_mwc hne hsub
        have hPi2_card1 : P_i2.card = 1 := by
          have : P_j2.card = 0 := by rw [hPj2_empty, card_empty]
          omega
        obtain ⟨x, hxT⟩ := card_pos.mp (show 0 < T.card by omega)
        have hT_eq_T₀ : T = T₀ :=
          card_le_one.mp hPi2_card1.le T hT_Pi2 T₀ hT₀
        have hxS₀ : x ∈ S₀ := hT_S₀ hxT
        have hx_not_T₀ : x ∉ T₀ := (mem_sdiff.mp hxS₀).2
        exact False.elim (hx_not_T₀ (hT_eq_T₀ ▸ hxT))

/-- The repaired ranking solution `noILMWCSolution` satisfies Property 1 (Desirable
Monotonicity). -/
theorem satisfiesDesirableMonotonicity_noILMWCSolution :
    SatisfiesDesirableMonotonicity noILMWCSolution := by
  rw [satisfiesDesirableMonotonicity_iff]
  intro v i j
  refine ⟨fun hEq ↦ ?_, fun hStrict ↦ ?_⟩
  · have hI_lrm : (lrmSolution v).Indiff i j :=
      (satisfiesDesirableMonotonicity_iff.mp
        satisfiesDesirableMonotonicity_lrmSolution v i j).1 hEq
    rw [← lrmSymm_def] at hI_lrm
    have htheta : v.theta i = v.theta j := (lrmSymm_iff v i j).mp hI_lrm
    have hprof : noILMWCProfile v i = noILMWCProfile v j := by
      simp only [noILMWCProfile, htheta]
    rw [noILMWCSolution_def, indiff_totalPreorderOfOrder,
      EmbeddingLike.apply_eq_iff_eq, hprof]
  · rw [noILMWCSolution_asymmPart_iff, lexGt_iff]
    have hP_lrm : (lrmSolution v).Strict i j :=
      (satisfiesDesirableMonotonicity_iff.mp
        satisfiesDesirableMonotonicity_lrmSolution v i j).2 hStrict
    rw [← lrmAsymm_def] at hP_lrm
    rw [lrmAsymm_iff, lexGt_iff] at hP_lrm
    obtain ⟨m₀, h_eq, h_lt⟩ := hP_lrm
    change Fin 5 at m₀
    fin_cases m₀
    · refine ⟨0, fun t ht ↦ False.elim (Nat.not_lt_zero t.val ht), ?_⟩
      exact h_lt
    · refine ⟨1, fun t ht ↦ ?_, ?_⟩
      · have ht0 : t = 0 := Fin.ext (Nat.lt_one_iff.mp ht)
        subst ht0
        exact h_eq 0 (by decide)
      · exact theta_weighted_lt_of_desirable_fin5 v
          ((GameTheory.Coalition.SimpleGame.strictlyDesirable_iff v i j).mp hStrict).1 h_lt
    · refine ⟨1, fun t ht ↦ ?_, ?_⟩
      · have ht0 : t = 0 := Fin.ext (Nat.lt_one_iff.mp ht)
        subst ht0
        exact h_eq 0 (by decide)
      · have h1 : v.theta i 1 = v.theta j 1 := h_eq 1 (by decide)
        have hlt2 : v.theta j 2 < v.theta i 2 := h_lt
        change 3 * v.theta j 1 + v.theta j 2 < 3 * v.theta i 1 + v.theta i 2
        omega
    · refine ⟨3, fun t ht ↦ ?_, h_lt⟩
      have h0 : v.theta i 0 = v.theta j 0 := h_eq 0 (by decide)
      have h1 : v.theta i 1 = v.theta j 1 := h_eq 1 (by decide)
      have h2 : v.theta i 2 = v.theta j 2 := h_eq 2 (by decide)
      fin_cases t
      · exact h0
      · change 3 * v.theta i 1 + v.theta i 2 = 3 * v.theta j 1 + v.theta j 2
        omega
      · exact h2
      · exact False.elim (lt_irrefl _ ht)
      · exact False.elim (by revert ht; decide)
    · refine ⟨4, fun t ht ↦ ?_, h_lt⟩
      have h0 : v.theta i 0 = v.theta j 0 := h_eq 0 (by decide)
      have h1 : v.theta i 1 = v.theta j 1 := h_eq 1 (by decide)
      have h2 : v.theta i 2 = v.theta j 2 := h_eq 2 (by decide)
      have h3 : v.theta i 3 = v.theta j 3 := h_eq 3 (by decide)
      fin_cases t
      · exact h0
      · change 3 * v.theta i 1 + v.theta i 2 = 3 * v.theta j 1 + v.theta j 2
        omega
      · exact h2
      · exact h3
      · exact False.elim (lt_irrefl _ ht)

/-- Under an AMWC pair $(v, v_\pi, i, j, \pi)$ on `Fin 5`, for every index $m \in \mathrm{Fin}\,5$,
the coordinate comparisons of `noILMWCProfile` between $i$ and $j$ are preserved between $v$ and
$v_\pi$. -/
theorem IsAMWCPair.noILMWCProfile_cmp_iff {v v_π : SimpleGame (Fin 5)} {i j : Fin 5}
    {π : Equiv.Perm (SubcoalitionWithout (Fin 5) i j)} (hπ : IsAMWCPair v v_π i j π)
    (m : Fin 5) :
    (noILMWCProfile v i m = noILMWCProfile v j m ↔
      noILMWCProfile v_π i m = noILMWCProfile v_π j m) ∧
    (noILMWCProfile v j m < noILMWCProfile v i m ↔
      noILMWCProfile v_π j m < noILMWCProfile v_π i m) ∧
    (noILMWCProfile v i m < noILMWCProfile v j m ↔
      noILMWCProfile v_π i m < noILMWCProfile v_π j m) := by
  by_cases hij : i = j
  · subst hij; simp
  · fin_cases m
    · dsimp only
      simpa [noILMWCProfile] using hπ.theta_cmp_iff 0
    · dsimp only
      obtain ⟨h_i2, h_j2⟩ := hπ.card_only_eq hij 2
      obtain ⟨h_i3, h_j3⟩ := hπ.card_only_eq hij 3
      have hboth_v2 :
          (v.minWinningCoalitions.filter fun W ↦ j ∈ W ∧ i ∈ W ∧ W.card = 2) =
          (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∈ W ∧ W.card = 2) := by
        ext W; simp [and_left_comm]
      have hboth_vπ2 :
          (v_π.minWinningCoalitions.filter fun W ↦ j ∈ W ∧ i ∈ W ∧ W.card = 2) =
          (v_π.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∈ W ∧ W.card = 2) := by
        ext W; simp [and_left_comm]
      have hboth_v3 :
          (v.minWinningCoalitions.filter fun W ↦ j ∈ W ∧ i ∈ W ∧ W.card = 3) =
          (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∈ W ∧ W.card = 3) := by
        ext W; simp [and_left_comm]
      have hboth_vπ3 :
          (v_π.minWinningCoalitions.filter fun W ↦ j ∈ W ∧ i ∈ W ∧ W.card = 3) =
          (v_π.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∈ W ∧ W.card = 3) := by
        ext W; simp [and_left_comm]
      simp only [noILMWCProfile, SimpleGame.theta_apply]
      change (3 * v.sizeCount i 2 + v.sizeCount i 3 = 3 * v.sizeCount j 2 + v.sizeCount j 3 ↔
          3 * v_π.sizeCount i 2 + v_π.sizeCount i 3 = 3 * v_π.sizeCount j 2 + v_π.sizeCount j 3) ∧
        (3 * v.sizeCount j 2 + v.sizeCount j 3 < 3 * v.sizeCount i 2 + v.sizeCount i 3 ↔
          3 * v_π.sizeCount j 2 + v_π.sizeCount j 3 < 3 * v_π.sizeCount i 2 + v_π.sizeCount i 3) ∧
        (3 * v.sizeCount i 2 + v.sizeCount i 3 < 3 * v.sizeCount j 2 + v.sizeCount j 3 ↔
          3 * v_π.sizeCount i 2 + v_π.sizeCount i 3 < 3 * v_π.sizeCount j 2 + v_π.sizeCount j 3)
      simp only [v.sizeCount_eq_both_add_only i j 2, v.sizeCount_eq_both_add_only j i 2,
        v.sizeCount_eq_both_add_only i j 3, v.sizeCount_eq_both_add_only j i 3,
        v_π.sizeCount_eq_both_add_only i j 2, v_π.sizeCount_eq_both_add_only j i 2,
        v_π.sizeCount_eq_both_add_only i j 3, v_π.sizeCount_eq_both_add_only j i 3,
        hboth_v2, hboth_vπ2, hboth_v3, hboth_vπ3, h_i2, h_j2, h_i3, h_j3]
      omega
    · dsimp only
      simpa [noILMWCProfile] using hπ.theta_cmp_iff 2
    · dsimp only
      simpa [noILMWCProfile] using hπ.theta_cmp_iff 3
    · dsimp only
      simpa [noILMWCProfile] using hπ.theta_cmp_iff 4

/-- The repaired ranking solution `noILMWCSolution` satisfies Property 2 (AMWC). -/
theorem satisfiesAMWC_noILMWCSolution : SatisfiesAMWC noILMWCSolution := by
  rw [satisfiesAMWC_iff]
  intro v v_π i j π hπ
  have hcmp := hπ.noILMWCProfile_cmp_iff
  have heq : noILMWCProfile v i = noILMWCProfile v j ↔
      noILMWCProfile v_π i = noILMWCProfile v_π j := by
    simp only [funext_iff, (hcmp _).1]
  have hgt_ij : lexGt (noILMWCProfile v i) (noILMWCProfile v j) ↔
      lexGt (noILMWCProfile v_π i) (noILMWCProfile v_π j) := by
    simp only [lexGt_iff, (hcmp _).1, (hcmp _).2.1]
  have hgt_ji : lexGt (noILMWCProfile v j) (noILMWCProfile v i) ↔
      lexGt (noILMWCProfile v_π j) (noILMWCProfile v_π i) := by
    simp only [lexGt_iff, eq_comm (a := noILMWCProfile v j _),
      eq_comm (a := noILMWCProfile v_π j _), (hcmp _).1, (hcmp _).2.2]
  simp only [noILMWCSolution_apply, lexGe_iff, ← lexGt_iff, heq, hgt_ij, hgt_ji,
    eq_comm (a := noILMWCProfile v j), eq_comm (a := noILMWCProfile v_π j)]
  tauto

/-- Base game $\mathcal{W}^v_{\min} = \{\{1, 3\}\}$ (`{{0, 2}}`) on `Fin 5` witnessing that
`noILMWCSolution` violates Property 3 (ILMWC). -/
@[expose]
def noILMWCBaseCoalitions : Finset (Finset (Fin 5)) :=
  {{0, 2}}

/-- Definitional expansion of `noILMWCBaseCoalitions`. -/
theorem noILMWCBaseCoalitions_def :
    noILMWCBaseCoalitions = {{0, 2}} := rfl

/-- `noILMWCBaseCoalitions` is valid. -/
theorem noILMWCBaseCoalitions_valid :
    noILMWCBaseCoalitions.Nonempty ∧
    ∅ ∉ noILMWCBaseCoalitions ∧
    IsAntichain (· ⊆ ·) (noILMWCBaseCoalitions : Set (Finset (Fin 5))) := by
  refine ⟨by decide, by decide, ?_⟩
  change ∀ A ∈ noILMWCBaseCoalitions, ∀ B ∈ noILMWCBaseCoalitions, A ≠ B → ¬ A ⊆ B
  decide

/-- The base game $v$ with $\mathcal{W}^v_{\min} = \{\{1, 3\}\}$. -/
def noILMWCBaseGame : SimpleGame (Fin 5) :=
  GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions noILMWCBaseCoalitions
    noILMWCBaseCoalitions_valid.1 noILMWCBaseCoalitions_valid.2.1

/-- Definitional expansion of `noILMWCBaseGame`. -/
theorem noILMWCBaseGame_def :
    noILMWCBaseGame =
      GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions noILMWCBaseCoalitions
        noILMWCBaseCoalitions_valid.1 noILMWCBaseCoalitions_valid.2.1 := by
  rfl

/-- Minimal winning coalitions of `noILMWCBaseGame`. -/
@[simp]
theorem minWinningCoalitions_noILMWCBaseGame :
    noILMWCBaseGame.minWinningCoalitions = noILMWCBaseCoalitions :=
  GameTheory.Coalition.SimpleGame.minWinningCoalitions_ofMinWinningCoalitions
    noILMWCBaseCoalitions_valid.1 noILMWCBaseCoalitions_valid.2.1 noILMWCBaseCoalitions_valid.2.2

/-- Extended game $\mathcal{W}^{v'}_{\min} = \{\{1, 3\}, \{2, 3, 4\}, \{2, 3, 5\}, \{2, 4, 5\}\}$
(`{{0, 2}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}}`) on `Fin 5`. -/
@[expose]
def noILMWCExtCoalitions : Finset (Finset (Fin 5)) :=
  {{0, 2}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}}

/-- Definitional expansion of `noILMWCExtCoalitions`. -/
theorem noILMWCExtCoalitions_def :
    noILMWCExtCoalitions = {{0, 2}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}} := rfl

/-- `noILMWCExtCoalitions` is valid. -/
theorem noILMWCExtCoalitions_valid :
    noILMWCExtCoalitions.Nonempty ∧
    ∅ ∉ noILMWCExtCoalitions ∧
    IsAntichain (· ⊆ ·) (noILMWCExtCoalitions : Set (Finset (Fin 5))) := by
  refine ⟨by decide, by decide, ?_⟩
  change ∀ A ∈ noILMWCExtCoalitions, ∀ B ∈ noILMWCExtCoalitions, A ≠ B → ¬ A ⊆ B
  decide

/-- The extended game $v'$ with
$\mathcal{W}^{v'}_{\min} = \{\{1, 3\}, \{2, 3, 4\}, \{2, 3, 5\}, \{2, 4, 5\}\}$. -/
def noILMWCExtGame : SimpleGame (Fin 5) :=
  GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions noILMWCExtCoalitions
    noILMWCExtCoalitions_valid.1 noILMWCExtCoalitions_valid.2.1

/-- Definitional expansion of `noILMWCExtGame`. -/
theorem noILMWCExtGame_def :
    noILMWCExtGame =
      GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions noILMWCExtCoalitions
        noILMWCExtCoalitions_valid.1 noILMWCExtCoalitions_valid.2.1 := by
  rfl

/-- Minimal winning coalitions of `noILMWCExtGame`. -/
@[simp]
theorem minWinningCoalitions_noILMWCExtGame :
    noILMWCExtGame.minWinningCoalitions = noILMWCExtCoalitions :=
  GameTheory.Coalition.SimpleGame.minWinningCoalitions_ofMinWinningCoalitions
    noILMWCExtCoalitions_valid.1 noILMWCExtCoalitions_valid.2.1 noILMWCExtCoalitions_valid.2.2

/-- The repaired ranking solution `noILMWCSolution` does NOT satisfy Property 3 (ILMWC):
in `noILMWCBaseGame` ($v$), $1 \, P^v \, 2$ (for players `1` and `2`, indices `0` and `1`), yet in
the valid ILMWC extension `noILMWCExtGame` ($v'$) obtained by adding $\mathcal{S}_h =
\{\{2, 3, 4\}, \{2, 3, 5\}, \{2, 4, 5\}\}$ of size $3 > h = 2$, $2 \, P^{v'} \, 1$ holds. -/
theorem not_satisfiesILMWC_noILMWCSolution :
    ¬ SatisfiesILMWC noILMWCSolution := by
  rw [satisfiesILMWC_iff]
  intro hILMWC
  have hext : IsILMWCExtension noILMWCBaseGame noILMWCExtGame 0 1
      {{1, 2, 3}, {1, 2, 4}, {1, 3, 4}} := by
    rw [isILMWCExtension_iff]
    refine ⟨?_, ?_⟩
    · simp only [SimpleGame.maxCoalitionSizePair_def, minWinningCoalitions_noILMWCBaseGame]
      decide
    · rw [minWinningCoalitions_noILMWCExtGame, minWinningCoalitions_noILMWCBaseGame]
      decide
  have hP_base : (noILMWCSolution noILMWCBaseGame).Strict 0 1 := by
    rw [noILMWCSolution_asymmPart_iff, lexGt_iff]
    refine ⟨⟨1, by decide⟩, fun t ht ↦ ?_, ?_⟩
    · simp only [noILMWCProfile, SimpleGame.theta_apply, SimpleGame.sizeCount_eq_card_filter,
        minWinningCoalitions_noILMWCBaseGame]
      revert t ht; decide
    · simp only [noILMWCProfile, SimpleGame.theta_apply, SimpleGame.sizeCount_eq_card_filter,
        minWinningCoalitions_noILMWCBaseGame]
      decide
  have hP_ext : (noILMWCSolution noILMWCExtGame).Strict 0 1 :=
    hILMWC noILMWCBaseGame noILMWCExtGame 0 1 {{1, 2, 3}, {1, 2, 4}, {1, 3, 4}} hext hP_base
  have hP_ext_rev : (noILMWCSolution noILMWCExtGame).Strict 1 0 := by
    rw [noILMWCSolution_asymmPart_iff, lexGt_iff]
    refine ⟨⟨2, by decide⟩, fun t ht ↦ ?_, ?_⟩
    · simp only [noILMWCProfile, SimpleGame.theta_apply, SimpleGame.sizeCount_eq_card_filter,
        minWinningCoalitions_noILMWCExtGame]
      revert t ht; decide
    · simp only [noILMWCProfile, SimpleGame.theta_apply, SimpleGame.sizeCount_eq_card_filter,
        minWinningCoalitions_noILMWCExtGame]
      decide
  rw [GameTheory.WeakOrderPref.strict_iff] at hP_ext hP_ext_rev
  exact hP_ext_rev.2 hP_ext.1

/-- Combined logical independence theorem (`main.tex`,
lines 572–623): Properties 1 (Desirable Monotonicity), 2 (Anonymity of Minimal
Winning Coalitions), and 3 (Independence of Larger Minimal Winning Coalitions) are logically
independent on 5-player simple games. -/
theorem logical_independence_of_axioms :
    (∃ R : RankingSolution (Fin 5),
      ¬ SatisfiesDesirableMonotonicity R ∧ SatisfiesAMWC R ∧ SatisfiesILMWC R) ∧
    (∃ R : RankingSolution (Fin 5),
      SatisfiesDesirableMonotonicity R ∧ ¬ SatisfiesAMWC R ∧ SatisfiesILMWC R) ∧
    (∃ R : RankingSolution (Fin 5),
      SatisfiesDesirableMonotonicity R ∧ SatisfiesAMWC R ∧ ¬ SatisfiesILMWC R) :=
  ⟨⟨noDMSolution, not_satisfiesDesirableMonotonicity_noDMSolution,
      satisfiesAMWC_noDMSolution, satisfiesILMWC_noDMSolution⟩,
   ⟨noAMWCSolution, satisfiesDesirableMonotonicity_noAMWCSolution,
      not_satisfiesAMWC_noAMWCSolution, satisfiesILMWC_noAMWCSolution⟩,
   ⟨noILMWCSolution, satisfiesDesirableMonotonicity_noILMWCSolution,
      satisfiesAMWC_noILMWCSolution, not_satisfiesILMWC_noILMWCSolution⟩⟩

end Example9

end

end Papers.arxiv_2207_07302
