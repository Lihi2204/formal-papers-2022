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

public import Papers.arxiv_2207_07302.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Section 2 and Section 3 Running Examples

This module formalizes the running 5-player simple game example across Sections 2 and 3 of
Michele Aleandri, Vito Fragnelli, and Stefano Moretti, *Lexicographic Ranking based on Minimal
Winning Coalitions* (`arXiv:2207.07302v2`), using only standard Lean axioms:

- **Example 1 (`\label{ex: 1}`, `main.tex`, lines 254–265)**: `example1MinCoalitions`,
  `example1Game`, `publicGoodIndex_example1Game` ($h_v = (3/12, 2/12, 2/12, 3/12, 2/12)$), and
  `example1Game_player3_dominates_player5` ($h_v(3) = h_v(5)$ while player `3` strictly dominates
  player `5`).
- **Deegan–Packel Index Example (`main.tex`, lines 270–276)**: `deeganPackelIndex_example1Game`
  ($\delta_v = (8/30, 5/30, 6/30, 7/30, 4/30)$) and `deeganPackelIndex_example1Game_ord`.
- **Example 3 (`\label{ex:LRM1}`, `main.tex`, lines 323–335)**: `theta_example1Game`,
  `lrmAsymm_example1Game` ($1 \, P_{\boldsymbol{l}}^v \, 3 \, P_{\boldsymbol{l}}^v \, 4 \,
  P_{\boldsymbol{l}}^v \, 2 \, P_{\boldsymbol{l}}^v \, 5$), and `example1Game_lrm_vs_pgi_dpi`
  contrasting LRM against both PGI and DPI on players `3` and `4`.
-/

namespace Papers.arxiv_2207_07302

open Finset

public section

/-! ### 1. Example 1 -/

section Example1

/-- The family of minimal winning coalitions of Example 1 (`\label{ex: 1}`,
`main.tex`, lines 254–258) on $N = \{1, 2, 3, 4, 5\}$ (indexed by
`Fin 5` as `0, 1, 2, 3, 4` for players `1, 2, 3, 4, 5`):
$\mathcal{W}^v_{\min} = \{\{1, 2\}, \{1, 3\}, \{3, 4\}, \{2, 4, 5\}, \{1, 4, 5\}\}$. -/
@[expose]
def example1MinCoalitions : Finset (Finset (Fin 5)) :=
  {{0, 1}, {0, 2}, {2, 3}, {1, 3, 4}, {0, 3, 4}}

/-- Definitional expansion of `example1MinCoalitions`. -/
theorem example1MinCoalitions_def :
    example1MinCoalitions = {{0, 1}, {0, 2}, {2, 3}, {1, 3, 4}, {0, 3, 4}} :=
  rfl

/-- `example1MinCoalitions` is nonempty. -/
theorem example1MinCoalitions_nonempty : example1MinCoalitions.Nonempty := by
  decide

/-- The empty coalition is not in `example1MinCoalitions`. -/
theorem empty_notMem_example1MinCoalitions : ∅ ∉ example1MinCoalitions := by
  decide

/-- `example1MinCoalitions` is an inclusion antichain. -/
theorem isAntichain_example1MinCoalitions :
    IsAntichain (· ⊆ ·) (example1MinCoalitions : Set (Finset (Fin 5))) := by
  change ∀ A ∈ example1MinCoalitions, ∀ B ∈ example1MinCoalitions, A ≠ B → ¬ A ⊆ B
  decide

/-- The simple game $(N, v)$ of Example 1 (`\label{ex: 1}`,
`main.tex`, lines 254–263). -/
def example1Game : SimpleGame (Fin 5) :=
  GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions example1MinCoalitions
    example1MinCoalitions_nonempty empty_notMem_example1MinCoalitions

/-- Definitional expansion of `example1Game`. -/
theorem example1Game_def :
    example1Game = GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions example1MinCoalitions
      example1MinCoalitions_nonempty empty_notMem_example1MinCoalitions := by
  rfl

/-- Winning coalition membership in `example1Game`. -/
@[simp]
theorem mem_example1Game_winning_iff {S : Finset (Fin 5)} :
    S ∈ example1Game.winning ↔ ∃ W ∈ example1MinCoalitions, W ⊆ S := by
  rw [example1Game_def, GameTheory.Coalition.SimpleGame.mem_ofMinWinningCoalitions_iff]

/-- The minimal winning coalitions of `example1Game` are exactly `example1MinCoalitions`. -/
@[simp]
theorem minWinningCoalitions_example1Game :
    example1Game.minWinningCoalitions = example1MinCoalitions :=
  GameTheory.Coalition.SimpleGame.minWinningCoalitions_ofMinWinningCoalitions
    example1MinCoalitions_nonempty empty_notMem_example1MinCoalitions
    isAntichain_example1MinCoalitions

/-- Evaluation of the Public Good Index on `example1Game` (`\label{ex: 1}`,
`main.tex`, lines 259–263):
$h_v(1) = 3/12$, $h_v(2) = 2/12$, $h_v(3) = 2/12$, $h_v(4) = 3/12$, $h_v(5) = 2/12$. -/
theorem publicGoodIndex_example1Game :
    example1Game.publicGoodIndex 0 = 3 / 12 ∧
    example1Game.publicGoodIndex 1 = 2 / 12 ∧
    example1Game.publicGoodIndex 2 = 2 / 12 ∧
    example1Game.publicGoodIndex 3 = 3 / 12 ∧
    example1Game.publicGoodIndex 4 = 2 / 12 := by
  have hcard : ∀ i : Fin 5,
      (example1Game.minWinningCoalitionsOf i).card =
        (example1MinCoalitions.filter fun W ↦ i ∈ W).card := fun i ↦ by
    rw [GameTheory.Coalition.SimpleGame.minWinningCoalitionsOf_def,
      minWinningCoalitions_example1Game]
  have h0 : (example1Game.minWinningCoalitionsOf (0 : Fin 5)).card = 3 := by
    rw [hcard 0]; decide
  have h1 : (example1Game.minWinningCoalitionsOf (1 : Fin 5)).card = 2 := by
    rw [hcard 1]; decide
  have h2 : (example1Game.minWinningCoalitionsOf (2 : Fin 5)).card = 2 := by
    rw [hcard 2]; decide
  have h3 : (example1Game.minWinningCoalitionsOf (3 : Fin 5)).card = 3 := by
    rw [hcard 3]; decide
  have h4 : (example1Game.minWinningCoalitionsOf (4 : Fin 5)).card = 2 := by
    rw [hcard 4]; decide
  have hsum : ∑ j : Fin 5, ((example1Game.minWinningCoalitionsOf j).card : ℝ) = 12 := by
    rw [Fin.sum_univ_five, h0, h1, h2, h3, h4]; norm_num
  simp only [GameTheory.Coalition.SimpleGame.publicGoodIndex_def, hsum, h0, h1, h2, h3, h4]
  norm_num

/-- In Example 1 (`main.tex`, lines 264–265), players `3` and `5`
(indices `2` and `4`) have the same Public Good Index $h_v(3) = h_v(5) = 2/12$, yet whenever player
`5` is winning together with a coalition $S \subseteq N \setminus \{3, 5\}$, player `3` is also
winning together with $S$ (and `{0, 2}` is winning while `{0, 4}` is not). -/
theorem example1Game_player3_dominates_player5 :
    example1Game.publicGoodIndex 2 = example1Game.publicGoodIndex 4 ∧
    (∀ S : Finset (Fin 5), (2 : Fin 5) ∉ S → (4 : Fin 5) ∉ S →
      S ∪ {4} ∈ example1Game.winning → S ∪ {2} ∈ example1Game.winning) ∧
    ({0} ∪ {2} : Finset (Fin 5)) ∈ example1Game.winning ∧
    ({0} ∪ {4} : Finset (Fin 5)) ∉ example1Game.winning := by
  refine ⟨by rw [publicGoodIndex_example1Game.2.2.1, publicGoodIndex_example1Game.2.2.2.2],
    ?_, ?_, ?_⟩ <;>
  · simp only [mem_example1Game_winning_iff]
    decide

end Example1

/-! ### 2. Unlabeled Deegan–Packel Index Example -/

section DeeganPackel

/-- Exact evaluation of the Deegan–Packel Index $\delta_v$ on `example1Game`
(`main.tex`, lines 270–274): since $|\mathcal{W}^v_{\min}| = 5$,
$\delta_v(i) = \sum_{W \in \mathcal{W}^v_{\min}(i)} \frac{1}{|\mathcal{W}^v_{\min}|}
\frac{1}{|W|}$ evaluates to $\delta_v = (8/30, 5/30, 6/30, 7/30, 4/30)$. -/
theorem deeganPackelIndex_example1Game :
    example1Game.deeganPackelIndex 0 = 8 / 30 ∧
    example1Game.deeganPackelIndex 1 = 5 / 30 ∧
    example1Game.deeganPackelIndex 2 = 6 / 30 ∧
    example1Game.deeganPackelIndex 3 = 7 / 30 ∧
    example1Game.deeganPackelIndex 4 = 4 / 30 := by
  have hmwc : example1MinCoalitions.card = 5 := by decide
  have hexpand : ∀ i : Fin 5,
      example1Game.deeganPackelIndex i =
        (∑ W ∈ example1MinCoalitions.filter (fun W ↦ i ∈ W), (1 : ℝ) / (W.card : ℝ)) / 5 := by
    intro i
    rw [GameTheory.Coalition.SimpleGame.deeganPackelIndex_def,
      GameTheory.Coalition.SimpleGame.minWinningCoalitionsOf_def,
      minWinningCoalitions_example1Game, hmwc]
    norm_num
  have hsum2 : ∀ {A B : Finset (Fin 5)}, A ≠ B →
      (∑ W ∈ ({A, B} : Finset (Finset (Fin 5))), (1 : ℝ) / (W.card : ℝ)) =
        1 / (A.card : ℝ) + 1 / (B.card : ℝ) := fun {A B} hAB ↦ by
    rw [sum_insert (notMem_singleton.mpr hAB), sum_singleton]
  have hsum3 : ∀ {A B C : Finset (Fin 5)}, A ∉ ({B, C} : Finset (Finset (Fin 5))) → B ≠ C →
      (∑ W ∈ ({A, B, C} : Finset (Finset (Fin 5))), (1 : ℝ) / (W.card : ℝ)) =
        1 / (A.card : ℝ) + (1 / (B.card : ℝ) + 1 / (C.card : ℝ)) := fun {A B C} hA hBC ↦ by
    rw [sum_insert hA, hsum2 hBC]
  have h0 : example1MinCoalitions.filter (fun W ↦ (0 : Fin 5) ∈ W) =
      {{0, 1}, {0, 2}, {0, 3, 4}} := by decide
  have h1 : example1MinCoalitions.filter (fun W ↦ (1 : Fin 5) ∈ W) =
      {{0, 1}, {1, 3, 4}} := by decide
  have h2 : example1MinCoalitions.filter (fun W ↦ (2 : Fin 5) ∈ W) =
      {{0, 2}, {2, 3}} := by decide
  have h3 : example1MinCoalitions.filter (fun W ↦ (3 : Fin 5) ∈ W) =
      {{2, 3}, {1, 3, 4}, {0, 3, 4}} := by decide
  have h4 : example1MinCoalitions.filter (fun W ↦ (4 : Fin 5) ∈ W) =
      {{1, 3, 4}, {0, 3, 4}} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hexpand 0, h0, hsum3 (by decide) (by decide)]; norm_num
  · rw [hexpand 1, h1, hsum2 (by decide)]; norm_num
  · rw [hexpand 2, h2, hsum2 (by decide)]; norm_num
  · rw [hexpand 3, h3, hsum3 (by decide) (by decide)]; norm_num
  · rw [hexpand 4, h4, hsum2 (by decide)]; norm_num

/-- In the Deegan–Packel Index example (`main.tex`, lines 270–276),
player `3` has strictly higher DPI than player `5`, and the full DPI ordering is
$\delta_v(5) < \delta_v(2) < \delta_v(3) < \delta_v(4) < \delta_v(1)$. -/
theorem deeganPackelIndex_example1Game_ord :
    example1Game.deeganPackelIndex 4 < example1Game.deeganPackelIndex 1 ∧
    example1Game.deeganPackelIndex 1 < example1Game.deeganPackelIndex 2 ∧
    example1Game.deeganPackelIndex 2 < example1Game.deeganPackelIndex 3 ∧
    example1Game.deeganPackelIndex 3 < example1Game.deeganPackelIndex 0 := by
  rcases deeganPackelIndex_example1Game with ⟨h0, h1, h2, h3, h4⟩
  rw [h0, h1, h2, h3, h4]; norm_num

end DeeganPackel

/-! ### 3. Example 3 -/

section Example3

/-- In Example 3 (`\label{ex:LRM1}`, `main.tex`, lines 323–329),
the minimal winning coalition size profile vectors $\theta_v(i)$ for `example1Game` are:
$\theta_v(1) = (0, 2, 1, 0, 0)$, $\theta_v(2) = (0, 1, 1, 0, 0)$, $\theta_v(3) = (0, 2, 0, 0, 0)$,
$\theta_v(4) = (0, 1, 2, 0, 0)$, and $\theta_v(5) = (0, 0, 2, 0, 0)$. -/
theorem theta_example1Game (m : Fin 5) :
    example1Game.sizeCount 0 (m.val + 1) = (![0, 2, 1, 0, 0] : Fin 5 → ℕ) m ∧
    example1Game.sizeCount 1 (m.val + 1) = (![0, 1, 1, 0, 0] : Fin 5 → ℕ) m ∧
    example1Game.sizeCount 2 (m.val + 1) = (![0, 2, 0, 0, 0] : Fin 5 → ℕ) m ∧
    example1Game.sizeCount 3 (m.val + 1) = (![0, 1, 2, 0, 0] : Fin 5 → ℕ) m ∧
    example1Game.sizeCount 4 (m.val + 1) = (![0, 0, 2, 0, 0] : Fin 5 → ℕ) m := by
  simp only [SimpleGame.sizeCount_eq_card_filter, minWinningCoalitions_example1Game]
  revert m
  decide

/-- In Example 3 (`\label{ex:LRM1}`, `main.tex`, lines 330–333),
the LRM solution ranks the players strictly as
$1 \, P_{\boldsymbol{l}}^v \, 3 \, P_{\boldsymbol{l}}^v \, 4 \, P_{\boldsymbol{l}}^v \, 2 \,
P_{\boldsymbol{l}}^v \, 5$. -/
theorem lrmAsymm_example1Game :
    lrmAsymm example1Game 0 2 ∧
    lrmAsymm example1Game 2 3 ∧
    lrmAsymm example1Game 3 1 ∧
    lrmAsymm example1Game 1 4 := by
  simp only [lrmAsymm_iff, lexGt_iff, SimpleGame.theta_apply]
  have hm (t : Fin (Fintype.card (Fin 5))) : t.val < 5 :=
    Nat.lt_of_lt_of_eq t.isLt (Fintype.card_fin 5)
  refine ⟨⟨⟨2, by simp⟩, fun t ht ↦ ?_, ?_⟩,
    ⟨⟨1, by simp⟩, fun t ht ↦ ?_, ?_⟩,
    ⟨⟨2, by simp⟩, fun t ht ↦ ?_, ?_⟩,
    ⟨⟨1, by simp⟩, fun t ht ↦ ?_, ?_⟩⟩
  · rw [(theta_example1Game ⟨t.val, hm t⟩).1, (theta_example1Game ⟨t.val, hm t⟩).2.2.1]
    rcases (by change t.val < 2 at ht; omega : t.val = 0 ∨ t.val = 1) with h | h <;> simp [h]
  · rw [(theta_example1Game ⟨2, by omega⟩).1, (theta_example1Game ⟨2, by omega⟩).2.2.1]; decide
  · rw [(theta_example1Game ⟨t.val, hm t⟩).2.2.1, (theta_example1Game ⟨t.val, hm t⟩).2.2.2.1]
    have h : t.val = 0 := by change t.val < 1 at ht; omega
    simp [h]
  · rw [(theta_example1Game ⟨1, by omega⟩).2.2.1,
      (theta_example1Game ⟨1, by omega⟩).2.2.2.1]; decide
  · rw [(theta_example1Game ⟨t.val, hm t⟩).2.2.2.1, (theta_example1Game ⟨t.val, hm t⟩).2.1]
    rcases (by change t.val < 2 at ht; omega : t.val = 0 ∨ t.val = 1) with h | h <;> simp [h]
  · rw [(theta_example1Game ⟨2, by omega⟩).2.2.2.1, (theta_example1Game ⟨2, by omega⟩).2.1]; decide
  · rw [(theta_example1Game ⟨t.val, hm t⟩).2.1, (theta_example1Game ⟨t.val, hm t⟩).2.2.2.2]
    have h : t.val = 0 := by change t.val < 1 at ht; omega
    simp [h]
  · rw [(theta_example1Game ⟨1, by omega⟩).2.1, (theta_example1Game ⟨1, by omega⟩).2.2.2.2]; decide

/-- In Example 3 (`\label{ex:LRM1}`, `main.tex`, lines 334–335),
both the Public Good Index and the Deegan–Packel Index rank player `4` strictly above player `3`
($h_v(4) > h_v(3)$ and $\delta_v(4) > \delta_v(3)$), whereas the LRM solution ranks player `3`
strictly above player `4` ($3 \, P_{\boldsymbol{l}}^v \, 4$). -/
theorem example1Game_lrm_vs_pgi_dpi :
    example1Game.publicGoodIndex 2 < example1Game.publicGoodIndex 3 ∧
    example1Game.deeganPackelIndex 2 < example1Game.deeganPackelIndex 3 ∧
    lrmAsymm example1Game 2 3 := by
  refine ⟨?_, deeganPackelIndex_example1Game_ord.2.2.1, lrmAsymm_example1Game.2.1⟩
  rw [publicGoodIndex_example1Game.2.2.1, publicGoodIndex_example1Game.2.2.2.1]
  norm_num

end Example3

end

end Papers.arxiv_2207_07302
