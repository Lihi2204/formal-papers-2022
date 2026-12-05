module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Pakanun Dokyeesun, Sandi
   Klavžar, "Thresholds for the monochromatic clique transversal game", arXiv:2207.03203v1,
   https://arxiv.org/abs/2207.03203, DOI: https://doi.org/10.1016/j.exmath.2022.11.001. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PositionalGame.TurnBiasedThreshold
public import PaperLib.Combinatorics.SimpleGraph.CliqueHypergraph

/-!
# Monochromatic Transversal and Clique-Transversal Games

Formalization of Section 1 of Csilla Bujtás, Pakanun Dokyeesun,
and Sandi Klavžar, *Thresholds for the monochromatic clique transversal game*
(`arXiv:2207.03203v1`).

## Main declarations

- **MT and MCT game predicates**:
  `Papers.arxiv_2207_03203.mtAliceWins`, `Papers.arxiv_2207_03203.mtBobWins`,
  `Papers.arxiv_2207_03203.mtAliceWins_def`, `Papers.arxiv_2207_03203.mtBobWins_def`,
  `Papers.arxiv_2207_03203.not_mtAliceWins_zero_left`,
  `Papers.arxiv_2207_03203.not_mtAliceWins_zero_right`,
  `Papers.arxiv_2207_03203.not_mtBobWins_zero_left`,
  `Papers.arxiv_2207_03203.not_mtBobWins_zero_right`,
  `Papers.arxiv_2207_03203.mtAliceWins_iff_not_mtBobWins`,
  `Papers.arxiv_2207_03203.mtBobWins_iff_not_mtAliceWins`,
  `Papers.arxiv_2207_03203.mctAliceWins`, `Papers.arxiv_2207_03203.mctBobWins`,
  `Papers.arxiv_2207_03203.mctAliceWins_def`, `Papers.arxiv_2207_03203.mctBobWins_def`,
  `Papers.arxiv_2207_03203.mctAliceWins_iff_mtAliceWins`,
  `Papers.arxiv_2207_03203.mctBobWins_iff_mtBobWins`,
  `Papers.arxiv_2207_03203.not_mctAliceWins_zero_left`,
  `Papers.arxiv_2207_03203.not_mctAliceWins_zero_right`,
  `Papers.arxiv_2207_03203.not_mctBobWins_zero_left`,
  `Papers.arxiv_2207_03203.not_mctBobWins_zero_right`,
  `Papers.arxiv_2207_03203.mctAliceWins_iff_not_mctBobWins`,
  `Papers.arxiv_2207_03203.mctBobWins_iff_not_mctAliceWins`,
  `Papers.arxiv_2207_03203.mctAliceWins_mono_left`,
  `Papers.arxiv_2207_03203.mctAliceWins_anti_right`,
  `Papers.arxiv_2207_03203.mctBobWins_anti_left`,
  `Papers.arxiv_2207_03203.mctBobWins_mono_right`,
  `Papers.arxiv_2207_03203.mctAliceWins_of_cliqueHyperedges_subset`,
  `Papers.arxiv_2207_03203.mctBobWins_of_cliqueHyperedges_subset`.
- **Threshold biases**:
  `Papers.arxiv_2207_03203.mctAliceThreshold`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold`,
  `Papers.arxiv_2207_03203.mctBobStartThresholdENat`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_def`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_def`,
  `Papers.arxiv_2207_03203.mctBobStartThresholdENat_def`,
  `Papers.arxiv_2207_03203.exists_mctAliceWins_true`,
  `Papers.arxiv_2207_03203.one_le_mctAliceThreshold`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_le_card_max`,
  `Papers.arxiv_2207_03203.mctAliceWins_iff_le_mctAliceThreshold`,
  `Papers.arxiv_2207_03203.mctBobWins_iff_lt_mctAliceThreshold`,
  `Papers.arxiv_2207_03203.exists_mctAliceWins_false_of_not_isIsolated`,
  `Papers.arxiv_2207_03203.one_le_mctBobStartThreshold`,
  `Papers.arxiv_2207_03203.mctBobStartThresholdENat_eq_natCast`,
  `Papers.arxiv_2207_03203.mctAliceWins_false_iff_le_mctBobStartThreshold`,
  `Papers.arxiv_2207_03203.mctBobWins_false_iff_lt_mctBobStartThreshold`,
  `Papers.arxiv_2207_03203.Iso.mctAliceWins_iff`,
  `Papers.arxiv_2207_03203.Iso.mctBobWins_iff`,
  `Papers.arxiv_2207_03203.Iso.mctAliceThreshold_eq`,
  `Papers.arxiv_2207_03203.Iso.mctBobStartThresholdENat_eq`,
  `Papers.arxiv_2207_03203.Iso.mctBobStartThreshold_eq`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_le_of_cliqueHyperedges_subset`,
  `Papers.arxiv_2207_03203.mctBobStartThresholdENat_le_of_cliqueHyperedges_subset`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_le_of_cliqueHyperedges_subset`.
- **Section 1 observations**:
  `Papers.arxiv_2207_03203.turnMakerWins_transversalDual_switch`,
  `Papers.arxiv_2207_03203.turnBreakerWins_transversalDual_switch`,
  `Papers.arxiv_2207_03203.turnBreakerWinsFrom_terminal_iff_isTransversal`,
  `Papers.arxiv_2207_03203.turnBreakerWinsFrom_terminal_iff_exists_mem_transversalDual`,
  `Papers.arxiv_2207_03203.mtAliceWins_iff_breakerWins`,
  `Papers.arxiv_2207_03203.mtBobWins_iff_makerWins`,
  `Papers.arxiv_2207_03203.mtAliceWins_iff_makerWins_transversalDual`,
  `Papers.arxiv_2207_03203.mctAliceWins_iff_breakerWins`,
  `Papers.arxiv_2207_03203.mctBobWins_iff_makerWins`,
  `Papers.arxiv_2207_03203.mctAliceWins_true_of_false`,
  `Papers.arxiv_2207_03203.mctBobWins_false_of_true`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_le_mctBobStartThresholdENat`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_le_mctBobStartThreshold`,
  `Papers.arxiv_2207_03203.turnBreakerWins_of_no_singletons`,
  `Papers.arxiv_2207_03203.mctAliceWins_of_clique_degree_le`,
  `Papers.arxiv_2207_03203.mctAliceWins_of_clique_degree_le_of_nonempty`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_le_mctBobStartThreshold_le_of_clique_degree_le`.
- **Concrete witnesses**:
  `Papers.arxiv_2207_03203.mctAliceThreshold_top_fin_two`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_top_fin_two`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_pathGraph_three`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_pathGraph_three`,
  `Papers.arxiv_2207_03203.mctBobStartThresholdENat_bot_fin_one`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_bot_fin_one`.

## Source correspondence

- `main.tex` (Section 1):
  - : `Papers.arxiv_2207_03203.turnMakerWins_transversalDual_switch`,
    `Papers.arxiv_2207_03203.turnBreakerWins_transversalDual_switch`.
  - :
    `Papers.arxiv_2207_03203.turnBreakerWinsFrom_terminal_iff_isTransversal`,
    `Papers.arxiv_2207_03203.turnBreakerWinsFrom_terminal_iff_exists_mem_transversalDual`,
    `Papers.arxiv_2207_03203.mtAliceWins_iff_breakerWins`,
    `Papers.arxiv_2207_03203.mtBobWins_iff_makerWins`,
    `Papers.arxiv_2207_03203.mtAliceWins_iff_makerWins_transversalDual`,
    `Papers.arxiv_2207_03203.mctAliceWins_iff_breakerWins`,
    `Papers.arxiv_2207_03203.mctBobWins_iff_makerWins`.
  - : `Papers.arxiv_2207_03203.mctAliceWins_true_of_false`,
    `Papers.arxiv_2207_03203.mctBobWins_false_of_true`.
  - :
    `Papers.arxiv_2207_03203.mctAliceThreshold_le_mctBobStartThresholdENat`,
    `Papers.arxiv_2207_03203.mctAliceThreshold_le_mctBobStartThreshold`.
  - : `Papers.arxiv_2207_03203.turnBreakerWins_of_no_singletons`,
    `Papers.arxiv_2207_03203.mctAliceWins_of_clique_degree_le`,
    `Papers.arxiv_2207_03203.mctAliceWins_of_clique_degree_le_of_nonempty`,
    `Papers.arxiv_2207_03203.mctAliceThreshold_le_mctBobStartThreshold_le_of_clique_degree_le`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_03203

open SimpleGraph

/-! ### 1. Monochromatic Transversal and Clique-Transversal Games -/

section MTAndMCT

variable {V : Type*} [Fintype V]

/-- Alice wins the `(a, b)`-biased monochromatic transversal (MT) game on a finite hyperedge
family `H : Finset (Finset V)` (Alice starting iff `isAliceStart = true`) when Breaker wins the
`(b, a)`-biased Maker–Breaker game on `H` starting at `!isAliceStart`. -/
def mtAliceWins (a b : ℕ) (H : Finset (Finset V)) (isAliceStart : Bool) : Prop :=
  Combinatorics.TurnBreakerWins b a (H : Set (Finset V)) (!isAliceStart)

/-- Bob wins the `(a, b)`-biased monochromatic transversal (MT) game on a finite hyperedge family
`H : Finset (Finset V)` (Alice starting iff `isAliceStart = true`) when Maker wins the
`(b, a)`-biased Maker–Breaker game on `H` starting at `!isAliceStart`. -/
def mtBobWins (a b : ℕ) (H : Finset (Finset V)) (isAliceStart : Bool) : Prop :=
  Combinatorics.TurnMakerWins b a (H : Set (Finset V)) (!isAliceStart)

/-- Definitional unfolding of `Papers.arxiv_2207_03203.mtAliceWins`. -/
theorem mtAliceWins_def (a b : ℕ) (H : Finset (Finset V)) (isAliceStart : Bool) :
    mtAliceWins a b H isAliceStart =
      Combinatorics.TurnBreakerWins b a (H : Set (Finset V)) (!isAliceStart) := by
  delta mtAliceWins; rfl

/-- Definitional unfolding of `Papers.arxiv_2207_03203.mtBobWins`. -/
theorem mtBobWins_def (a b : ℕ) (H : Finset (Finset V)) (isAliceStart : Bool) :
    mtBobWins a b H isAliceStart =
      Combinatorics.TurnMakerWins b a (H : Set (Finset V)) (!isAliceStart) := by
  delta mtBobWins; rfl

/-- On a nonempty vertex set, Alice cannot win the MT game at bias `(0, b)`. -/
@[simp]
theorem not_mtAliceWins_zero_left [Nonempty V] (b : ℕ) (H : Finset (Finset V))
    (isAliceStart : Bool) : ¬ mtAliceWins 0 b H isAliceStart :=
  Combinatorics.not_turnBreakerWins_zero_right b _ (!isAliceStart)

/-- On a nonempty vertex set, Alice cannot win the MT game at bias `(a, 0)`. -/
@[simp]
theorem not_mtAliceWins_zero_right [Nonempty V] (a : ℕ) (H : Finset (Finset V))
    (isAliceStart : Bool) : ¬ mtAliceWins a 0 H isAliceStart :=
  Combinatorics.not_turnBreakerWins_zero_left a _ (!isAliceStart)

/-- On a nonempty vertex set, Bob cannot win the MT game at bias `(0, b)`. -/
@[simp]
theorem not_mtBobWins_zero_left [Nonempty V] (b : ℕ) (H : Finset (Finset V))
    (isAliceStart : Bool) : ¬ mtBobWins 0 b H isAliceStart :=
  Combinatorics.not_turnMakerWins_zero_right b _ (!isAliceStart)

/-- On a nonempty vertex set, Bob cannot win the MT game at bias `(a, 0)`. -/
@[simp]
theorem not_mtBobWins_zero_right [Nonempty V] (a : ℕ) (H : Finset (Finset V))
    (isAliceStart : Bool) : ¬ mtBobWins a 0 H isAliceStart :=
  Combinatorics.not_turnMakerWins_zero_left a _ (!isAliceStart)

/-- Finite determinacy for the `(a, b)`-MT game when `0 < a` and `0 < b`: Alice wins if and only
if Bob does not win. -/
theorem mtAliceWins_iff_not_mtBobWins {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (H : Finset (Finset V)) (isAliceStart : Bool) :
    mtAliceWins a b H isAliceStart ↔ ¬ mtBobWins a b H isAliceStart := by
  rw [mtAliceWins_def, mtBobWins_def]
  exact Combinatorics.turnBreakerWins_iff_not_makerWins hb ha (H : Set (Finset V)) (!isAliceStart)

/-- Finite determinacy for the `(a, b)`-MT game when `0 < a` and `0 < b`: Bob wins if and only if
Alice does not win. -/
theorem mtBobWins_iff_not_mtAliceWins {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (H : Finset (Finset V)) (isAliceStart : Bool) :
    mtBobWins a b H isAliceStart ↔ ¬ mtAliceWins a b H isAliceStart := by
  rw [mtAliceWins_iff_not_mtBobWins ha hb, not_not]

/-- Alice wins the `(a, b)`-biased monochromatic clique-transversal (MCT) game on `G` (Alice
starting iff `isAliceStart = true`) when Breaker wins the `(b, a)`-biased Maker–Breaker game on
`G.cliqueHyperedgesFinset` starting at `!isAliceStart`. -/
def mctAliceWins (G : SimpleGraph V) (a b : ℕ) (isAliceStart : Bool) : Prop :=
  Combinatorics.TurnBreakerWins b a (G.cliqueHyperedgesFinset : Set (Finset V)) (!isAliceStart)

/-- Bob wins the `(a, b)`-biased monochromatic clique-transversal (MCT) game on `G` (Alice
starting iff `isAliceStart = true`) when Maker wins the `(b, a)`-biased Maker–Breaker game on
`G.cliqueHyperedgesFinset` starting at `!isAliceStart`. -/
def mctBobWins (G : SimpleGraph V) (a b : ℕ) (isAliceStart : Bool) : Prop :=
  Combinatorics.TurnMakerWins b a (G.cliqueHyperedgesFinset : Set (Finset V)) (!isAliceStart)

/-- Definitional unfolding of `Papers.arxiv_2207_03203.mctAliceWins`. -/
theorem mctAliceWins_def (G : SimpleGraph V) (a b : ℕ) (isAliceStart : Bool) :
    mctAliceWins G a b isAliceStart =
      Combinatorics.TurnBreakerWins b a (G.cliqueHyperedgesFinset : Set (Finset V))
        (!isAliceStart) := by
  delta mctAliceWins; rfl

/-- Definitional unfolding of `Papers.arxiv_2207_03203.mctBobWins`. -/
theorem mctBobWins_def (G : SimpleGraph V) (a b : ℕ) (isAliceStart : Bool) :
    mctBobWins G a b isAliceStart =
      Combinatorics.TurnMakerWins b a (G.cliqueHyperedgesFinset : Set (Finset V))
        (!isAliceStart) := by
  delta mctBobWins; rfl

/-- Alice's win in the `(a, b)`-MCT game on `G` is identical to Alice's win in the `(a, b)`-MT
game on `G.cliqueHyperedgesFinset`. -/
@[grind =]
theorem mctAliceWins_iff_mtAliceWins (G : SimpleGraph V) (a b : ℕ) (isAliceStart : Bool) :
    mctAliceWins G a b isAliceStart ↔ mtAliceWins a b G.cliqueHyperedgesFinset isAliceStart :=
  Iff.rfl

/-- Bob's win in the `(a, b)`-MCT game on `G` is identical to Bob's win in the `(a, b)`-MT game
on `G.cliqueHyperedgesFinset`. -/
@[grind =]
theorem mctBobWins_iff_mtBobWins (G : SimpleGraph V) (a b : ℕ) (isAliceStart : Bool) :
    mctBobWins G a b isAliceStart ↔ mtBobWins a b G.cliqueHyperedgesFinset isAliceStart :=
  Iff.rfl

/-- On a nonempty vertex set, Alice cannot win the MCT game at bias `(0, b)`. -/
@[simp]
theorem not_mctAliceWins_zero_left [Nonempty V] (G : SimpleGraph V) (b : ℕ)
    (isAliceStart : Bool) : ¬ mctAliceWins G 0 b isAliceStart :=
  Combinatorics.not_turnBreakerWins_zero_right b _ (!isAliceStart)

/-- On a nonempty vertex set, Alice cannot win the MCT game at bias `(a, 0)`. -/
@[simp]
theorem not_mctAliceWins_zero_right [Nonempty V] (G : SimpleGraph V) (a : ℕ)
    (isAliceStart : Bool) : ¬ mctAliceWins G a 0 isAliceStart :=
  Combinatorics.not_turnBreakerWins_zero_left a _ (!isAliceStart)

/-- On a nonempty vertex set, Bob cannot win the MCT game at bias `(0, b)`. -/
@[simp]
theorem not_mctBobWins_zero_left [Nonempty V] (G : SimpleGraph V) (b : ℕ)
    (isAliceStart : Bool) : ¬ mctBobWins G 0 b isAliceStart :=
  Combinatorics.not_turnMakerWins_zero_right b _ (!isAliceStart)

/-- On a nonempty vertex set, Bob cannot win the MCT game at bias `(a, 0)`. -/
@[simp]
theorem not_mctBobWins_zero_right [Nonempty V] (G : SimpleGraph V) (a : ℕ)
    (isAliceStart : Bool) : ¬ mctBobWins G a 0 isAliceStart :=
  Combinatorics.not_turnMakerWins_zero_left a _ (!isAliceStart)

/-- Finite determinacy for the `(a, b)`-MCT game when `0 < a` and `0 < b`: Alice wins if and only
if Bob does not win. -/
theorem mctAliceWins_iff_not_mctBobWins {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (G : SimpleGraph V) (isAliceStart : Bool) :
    mctAliceWins G a b isAliceStart ↔ ¬ mctBobWins G a b isAliceStart := by
  rw [mctAliceWins_def, mctBobWins_def]
  exact Combinatorics.turnBreakerWins_iff_not_makerWins hb ha
    (G.cliqueHyperedgesFinset : Set (Finset V)) (!isAliceStart)

/-- Finite determinacy for the `(a, b)`-MCT game when `0 < a` and `0 < b`: Bob wins if and only
if Alice does not win. -/
theorem mctBobWins_iff_not_mctAliceWins {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (G : SimpleGraph V) (isAliceStart : Bool) :
    mctBobWins G a b isAliceStart ↔ ¬ mctAliceWins G a b isAliceStart := by
  rw [mctAliceWins_iff_not_mctBobWins ha hb, not_not]

private lemma mctAliceWins_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (a b : ℕ)
    (isAliceStart : Bool) : mctAliceWins G a b isAliceStart := by
  classical
  rw [mctAliceWins_def, Combinatorics.turnBreakerWins_def]
  refine Combinatorics.TurnBreakerWinsFrom.terminal (by simp) fun S hS hSub ↦ ?_
  exact (nonempty_of_mem_cliqueHyperedgesFinset (Finset.mem_coe.mp hS)).ne_empty
    (Finset.subset_empty.mp hSub)

private lemma not_mctBobWins_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (a b : ℕ)
    (isAliceStart : Bool) : ¬ mctBobWins G a b isAliceStart := by
  classical
  rw [mctBobWins_def, Combinatorics.turnMakerWins_def,
    Combinatorics.turnMakerWinsFrom_terminal_iff (by simp)]
  rintro ⟨S, hS, hSub⟩
  exact (nonempty_of_mem_cliqueHyperedgesFinset (Finset.mem_coe.mp hS)).ne_empty
    (Finset.subset_empty.mp hSub)

/-- Increasing Alice's bias preserves Alice's winning strategy in the MCT game. -/
theorem mctAliceWins_mono_left {a₁ a₂ b : ℕ} (ha : a₁ ≤ a₂) {G : SimpleGraph V}
    {isAliceStart : Bool} (h : mctAliceWins G a₁ b isAliceStart) :
    mctAliceWins G a₂ b isAliceStart := by
  rcases isEmpty_or_nonempty V with _ | _
  · exact mctAliceWins_of_isEmpty G a₂ b isAliceStart
  · rcases Nat.eq_zero_or_pos a₁ with rfl | ha₁
    · exact absurd h (not_mctAliceWins_zero_left G b isAliceStart)
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · exact absurd h (not_mctAliceWins_zero_right G a₁ isAliceStart)
      · exact Combinatorics.TurnBreakerWins.mono_bias hb ha₁ le_rfl ha h

/-- Decreasing Bob's positive bias preserves Alice's winning strategy in the MCT game. -/
theorem mctAliceWins_anti_right {a b₁ b₂ : ℕ} (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂)
    {G : SimpleGraph V} {isAliceStart : Bool} (h : mctAliceWins G a b₂ isAliceStart) :
    mctAliceWins G a b₁ isAliceStart := by
  rcases isEmpty_or_nonempty V with _ | _
  · exact mctAliceWins_of_isEmpty G a b₁ isAliceStart
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact absurd h (not_mctAliceWins_zero_left G b₂ isAliceStart)
    · exact Combinatorics.TurnBreakerWins.mono_bias hb₁ ha hb le_rfl h

/-- Decreasing Alice's positive bias preserves Bob's winning strategy in the MCT game. -/
theorem mctBobWins_anti_left {a₁ a₂ b : ℕ} (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂)
    {G : SimpleGraph V} {isAliceStart : Bool} (h : mctBobWins G a₂ b isAliceStart) :
    mctBobWins G a₁ b isAliceStart := by
  rcases isEmpty_or_nonempty V with _ | _
  · exact absurd h (not_mctBobWins_of_isEmpty G a₂ b isAliceStart)
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact absurd h (not_mctBobWins_zero_right G a₂ isAliceStart)
    · exact Combinatorics.TurnMakerWins.mono_bias hb ha₁ le_rfl ha h

/-- Increasing Bob's bias preserves Bob's winning strategy in the MCT game. -/
theorem mctBobWins_mono_right {a b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) {G : SimpleGraph V}
    {isAliceStart : Bool} (h : mctBobWins G a b₁ isAliceStart) :
    mctBobWins G a b₂ isAliceStart := by
  rcases isEmpty_or_nonempty V with _ | _
  · exact absurd h (not_mctBobWins_of_isEmpty G a b₁ isAliceStart)
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact absurd h (not_mctBobWins_zero_left G b₁ isAliceStart)
    · rcases Nat.eq_zero_or_pos b₁ with rfl | hb₁
      · exact absurd h (not_mctBobWins_zero_right G a isAliceStart)
      · exact Combinatorics.TurnMakerWins.mono_bias hb₁ ha hb le_rfl h

/-- Shrinking the maximal-clique hyperedge family preserves Alice's winning strategy in the MCT
game. -/
theorem mctAliceWins_of_cliqueHyperedges_subset {a b : ℕ} {G₁ G₂ : SimpleGraph V}
    (hsub : G₁.cliqueHyperedgesFinset ⊆ G₂.cliqueHyperedgesFinset) {isAliceStart : Bool}
    (h : mctAliceWins G₂ a b isAliceStart) : mctAliceWins G₁ a b isAliceStart :=
  Combinatorics.TurnBreakerWins.anti_family (Finset.coe_subset.mpr hsub) h

/-- Enlarging the maximal-clique hyperedge family preserves Bob's winning strategy in the MCT
game. -/
theorem mctBobWins_of_cliqueHyperedges_subset {a b : ℕ} {G₁ G₂ : SimpleGraph V}
    (hsub : G₁.cliqueHyperedgesFinset ⊆ G₂.cliqueHyperedgesFinset) {isAliceStart : Bool}
    (h : mctBobWins G₁ a b isAliceStart) : mctBobWins G₂ a b isAliceStart :=
  Combinatorics.TurnMakerWins.mono_family (Finset.coe_subset.mpr hsub) h

end MTAndMCT

/-! ### 2. Threshold Biases `a_ℓ(G)` and `a_ℓ'(G)` -/

section Thresholds

variable {V : Type*} [Fintype V]

/-- The Alice-start MCT threshold bias $a_\ell(G)$: the smallest positive integer $a$ such that
Alice has a winning strategy in the Alice-start $(a, \ell)$-MCT game on `G`. -/
noncomputable def mctAliceThreshold (G : SimpleGraph V) (ℓ : ℕ) : ℕ :=
  Combinatorics.turnBreakerThreshold ℓ (G.cliqueHyperedgesFinset : Set (Finset V)) false

/-- The Bob-start MCT threshold bias $a_\ell'(G)$ in `ℕ`: the smallest positive integer $a$ such
that Alice wins the Bob-start $(a, \ell)$-MCT game on `G` (`0` if no such integer exists). -/
noncomputable def mctBobStartThreshold (G : SimpleGraph V) (ℓ : ℕ) : ℕ :=
  Combinatorics.turnBreakerThreshold ℓ (G.cliqueHyperedgesFinset : Set (Finset V)) true

/-- The extended Bob-start MCT threshold bias $a_\ell'(G)$ in `ℕ∞`: the infimum of all positive
integers $a$ such that Alice wins the Bob-start $(a, \ell)$-MCT game on `G` (`⊤` when Bob wins
for all $a \ge 1$). -/
noncomputable def mctBobStartThresholdENat (G : SimpleGraph V) (ℓ : ℕ) : ℕ∞ :=
  Combinatorics.turnBreakerThresholdENat ℓ (G.cliqueHyperedgesFinset : Set (Finset V)) true

/-- Definitional unfolding of `Papers.arxiv_2207_03203.mctAliceThreshold`. -/
theorem mctAliceThreshold_def (G : SimpleGraph V) (ℓ : ℕ) :
    mctAliceThreshold G ℓ =
      Combinatorics.turnBreakerThreshold ℓ (G.cliqueHyperedgesFinset : Set (Finset V)) false := by
  delta mctAliceThreshold; rfl

/-- Definitional unfolding of `Papers.arxiv_2207_03203.mctBobStartThreshold`. -/
theorem mctBobStartThreshold_def (G : SimpleGraph V) (ℓ : ℕ) :
    mctBobStartThreshold G ℓ =
      Combinatorics.turnBreakerThreshold ℓ (G.cliqueHyperedgesFinset : Set (Finset V)) true := by
  delta mctBobStartThreshold; rfl

/-- Definitional unfolding of `Papers.arxiv_2207_03203.mctBobStartThresholdENat`. -/
theorem mctBobStartThresholdENat_def (G : SimpleGraph V) (ℓ : ℕ) :
    mctBobStartThresholdENat G ℓ =
      Combinatorics.turnBreakerThresholdENat ℓ
        (G.cliqueHyperedgesFinset : Set (Finset V)) true := by
  delta mctBobStartThresholdENat; rfl

/-- For every `1 ≤ ℓ` and every finite graph `G`, Alice wins the Alice-start `(max 1 |V|, ℓ)`-MCT
game on `G`. -/
theorem exists_mctAliceWins_true {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (G : SimpleGraph V) :
    ∃ a : ℕ, 1 ≤ a ∧ mctAliceWins G a ℓ true :=
  ⟨max 1 (Fintype.card V), le_max_left _ _,
    Combinatorics.turnBreakerWins_one_card_false hℓ
      fun _ hS ↦ nonempty_of_mem_cliqueHyperedgesFinset (Finset.mem_coe.mp hS)⟩

/-- For every `1 ≤ ℓ` and every finite graph `G`, `1 ≤ mctAliceThreshold G ℓ`. -/
theorem one_le_mctAliceThreshold {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (G : SimpleGraph V) :
    1 ≤ mctAliceThreshold G ℓ := by
  have hEx := exists_mctAliceWins_true hℓ G
  simp only [mctAliceWins_def, Bool.not_true] at hEx
  rw [mctAliceThreshold_def, Combinatorics.turnBreakerThreshold_def]
  exact (Nat.sInf_mem
    (s := {a : ℕ | 1 ≤ a ∧
      Combinatorics.TurnBreakerWins ℓ a (G.cliqueHyperedgesFinset : Set (Finset V)) false}) hEx).1

/-- For every `1 ≤ ℓ` and every finite graph `G`, `mctAliceThreshold G ℓ ≤ max 1 (Fintype.card V)`.
-/
theorem mctAliceThreshold_le_card_max {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (G : SimpleGraph V) :
    mctAliceThreshold G ℓ ≤ max 1 (Fintype.card V) := by
  rw [mctAliceThreshold_def, Combinatorics.turnBreakerThreshold_def]
  exact Nat.sInf_le ⟨le_max_left _ _,
    Combinatorics.turnBreakerWins_one_card_false hℓ
      fun _ hS ↦ nonempty_of_mem_cliqueHyperedgesFinset (Finset.mem_coe.mp hS)⟩

/-- For `1 ≤ a` and `1 ≤ ℓ`, Alice wins the Alice-start `(a, ℓ)`-MCT game on `G` if and only if
`mctAliceThreshold G ℓ ≤ a`. -/
theorem mctAliceWins_iff_le_mctAliceThreshold {a ℓ : ℕ} (ha : 1 ≤ a) (hℓ : 1 ≤ ℓ)
    (G : SimpleGraph V) : mctAliceWins G a ℓ true ↔ mctAliceThreshold G ℓ ≤ a := by
  have hEx := exists_mctAliceWins_true hℓ G
  simp only [mctAliceWins_def, Bool.not_true] at hEx
  rw [mctAliceWins_def, mctAliceThreshold_def]
  simpa using Combinatorics.turnBreakerWins_iff_le_breakerThreshold hℓ ha hEx

/-- For `1 ≤ a` and `1 ≤ ℓ`, Bob wins the Alice-start `(a, ℓ)`-MCT game on `G` if and only if
`a < mctAliceThreshold G ℓ`. -/
theorem mctBobWins_iff_lt_mctAliceThreshold {a ℓ : ℕ} (ha : 1 ≤ a) (hℓ : 1 ≤ ℓ)
    (G : SimpleGraph V) : mctBobWins G a ℓ true ↔ a < mctAliceThreshold G ℓ := by
  rw [mctBobWins_iff_not_mctAliceWins ha hℓ, mctAliceWins_iff_le_mctAliceThreshold ha hℓ,
    Nat.not_le]

/-- For every isolate-free finite graph `G`, there exists `a ≥ 1` such that Alice wins the
Bob-start `(a, 1)`-MCT game on `G`. -/
theorem exists_mctAliceWins_false_of_not_isIsolated {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ G.IsIsolated v) : ∃ a : ℕ, 1 ≤ a ∧ mctAliceWins G a 1 false := by
  classical
  let k : ℕ := max 1 G.cliqueHyperedgesFinset.card
  refine ⟨k, le_max_left _ _, ?_⟩
  rw [mctAliceWins_def, Bool.not_false]
  exact Combinatorics.turnBreakerWins_one_of_two_le_card (le_max_left _ _)
    (fun _ he ↦ two_le_card_of_mem_cliqueHyperedgesFinset hiso he)
    (fun v ↦ (Finset.card_le_card (Finset.filter_subset _ _)).trans (le_max_right _ _)) true

/-- Every isolate-free finite graph satisfies `1 ≤ mctBobStartThreshold G 1`. -/
theorem one_le_mctBobStartThreshold {G : SimpleGraph V} (hiso : ∀ v : V, ¬ G.IsIsolated v) :
    1 ≤ mctBobStartThreshold G 1 := by
  have hEx := exists_mctAliceWins_false_of_not_isIsolated hiso
  simp only [mctAliceWins_def, Bool.not_false] at hEx
  rw [mctBobStartThreshold_def, Combinatorics.turnBreakerThreshold_def]
  exact (Nat.sInf_mem
    (s := {a : ℕ | 1 ≤ a ∧
      Combinatorics.TurnBreakerWins 1 a (G.cliqueHyperedgesFinset : Set (Finset V)) true}) hEx).1

private lemma turnBreakerThresholdENat_eq_natCast_of_exists {p : ℕ} {ℱ : Set (Finset V)}
    {isMakerStart : Bool}
    (hEx : ∃ q : ℕ, 1 ≤ q ∧ Combinatorics.TurnBreakerWins p q ℱ isMakerStart) :
    Combinatorics.turnBreakerThresholdENat p ℱ isMakerStart =
      (Combinatorics.turnBreakerThreshold p ℱ isMakerStart : ℕ∞) := by
  rw [Combinatorics.turnBreakerThresholdENat_def, Combinatorics.turnBreakerThreshold_def]
  refine le_antisymm ?_ ?_
  · exact sInf_le ⟨_, Nat.sInf_mem hEx, rfl⟩
  · exact le_sInf fun _ ⟨_, hq, hEq⟩ ↦ hEq ▸ Nat.cast_le.mpr (Nat.sInf_le hq)

/-- For an isolate-free finite graph `G`, `mctBobStartThresholdENat G 1` equals the cast of
`mctBobStartThreshold G 1`. -/
theorem mctBobStartThresholdENat_eq_natCast {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ G.IsIsolated v) :
    mctBobStartThresholdENat G 1 = (mctBobStartThreshold G 1 : ℕ∞) := by
  have hEx := exists_mctAliceWins_false_of_not_isIsolated hiso
  simp only [mctAliceWins_def, Bool.not_false] at hEx
  rw [mctBobStartThresholdENat_def, mctBobStartThreshold_def]
  exact turnBreakerThresholdENat_eq_natCast_of_exists hEx

/-- For `1 ≤ a` and an isolate-free finite graph `G`, Alice wins the Bob-start `(a, 1)`-MCT game
on `G` if and only if `mctBobStartThreshold G 1 ≤ a`. -/
theorem mctAliceWins_false_iff_le_mctBobStartThreshold {a : ℕ} (ha : 1 ≤ a)
    {G : SimpleGraph V} (hiso : ∀ v : V, ¬ G.IsIsolated v) :
    mctAliceWins G a 1 false ↔ mctBobStartThreshold G 1 ≤ a := by
  have hEx := exists_mctAliceWins_false_of_not_isIsolated hiso
  simp only [mctAliceWins_def, Bool.not_false] at hEx
  rw [mctAliceWins_def, mctBobStartThreshold_def]
  simpa using Combinatorics.turnBreakerWins_iff_le_breakerThreshold one_pos ha hEx

/-- For `1 ≤ a` and an isolate-free finite graph `G`, Bob wins the Bob-start `(a, 1)`-MCT game on
`G` if and only if `a < mctBobStartThreshold G 1`. -/
theorem mctBobWins_false_iff_lt_mctBobStartThreshold {a : ℕ} (ha : 1 ≤ a)
    {G : SimpleGraph V} (hiso : ∀ v : V, ¬ G.IsIsolated v) :
    mctBobWins G a 1 false ↔ a < mctBobStartThreshold G 1 := by
  rw [mctBobWins_iff_not_mctAliceWins ha one_pos,
    mctAliceWins_false_iff_le_mctBobStartThreshold ha hiso, Nat.not_le]

/-- Graph isomorphisms preserve Alice's winning status in the `(a, b)`-MCT game. -/
theorem Iso.mctAliceWins_iff {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (a b : ℕ) (isAliceStart : Bool) :
    mctAliceWins G a b isAliceStart ↔ mctAliceWins H a b isAliceStart := by
  classical
  rw [mctAliceWins_def, mctAliceWins_def, cliqueHyperedgesFinset_map_equiv e, Finset.coe_image]
  exact (Combinatorics.turnBreakerWins_mapFamily_iff e.toEquiv b a
    (G.cliqueHyperedgesFinset : Set (Finset V)) (!isAliceStart)).symm

/-- Graph isomorphisms preserve Bob's winning status in the `(a, b)`-MCT game. -/
theorem Iso.mctBobWins_iff {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (a b : ℕ) (isAliceStart : Bool) :
    mctBobWins G a b isAliceStart ↔ mctBobWins H a b isAliceStart := by
  classical
  rw [mctBobWins_def, mctBobWins_def, cliqueHyperedgesFinset_map_equiv e, Finset.coe_image]
  exact (Combinatorics.turnMakerWins_mapFamily_iff e.toEquiv b a
    (G.cliqueHyperedgesFinset : Set (Finset V)) (!isAliceStart)).symm

/-- Graph isomorphisms preserve the Alice-start MCT threshold bias $a_\ell(G)$. -/
theorem Iso.mctAliceThreshold_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (ℓ : ℕ) :
    mctAliceThreshold G ℓ = mctAliceThreshold H ℓ := by
  rw [mctAliceThreshold_def, mctAliceThreshold_def, Combinatorics.turnBreakerThreshold_def,
    Combinatorics.turnBreakerThreshold_def]
  congr 1
  ext a
  exact and_congr_right fun _ ↦ Iso.mctAliceWins_iff e a ℓ true

/-- Graph isomorphisms preserve the extended Bob-start MCT threshold bias $a_\ell'(G)$ in `ℕ∞`. -/
theorem Iso.mctBobStartThresholdENat_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (ℓ : ℕ) :
    mctBobStartThresholdENat G ℓ = mctBobStartThresholdENat H ℓ := by
  rw [mctBobStartThresholdENat_def, mctBobStartThresholdENat_def,
    Combinatorics.turnBreakerThresholdENat_def, Combinatorics.turnBreakerThresholdENat_def]
  congr 2
  ext a
  exact and_congr_right fun _ ↦ Iso.mctAliceWins_iff e a ℓ false

/-- Graph isomorphisms preserve the Bob-start MCT threshold bias $a_\ell'(G)$ in `ℕ`. -/
theorem Iso.mctBobStartThreshold_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (ℓ : ℕ) :
    mctBobStartThreshold G ℓ = mctBobStartThreshold H ℓ := by
  rw [mctBobStartThreshold_def, mctBobStartThreshold_def, Combinatorics.turnBreakerThreshold_def,
    Combinatorics.turnBreakerThreshold_def]
  congr 1
  ext a
  exact and_congr_right fun _ ↦ Iso.mctAliceWins_iff e a ℓ false

/-- If every maximal clique of `G₁` is a maximal clique of `G₂`, then
`mctAliceThreshold G₁ ℓ ≤ mctAliceThreshold G₂ ℓ` for every `1 ≤ ℓ`. -/
theorem mctAliceThreshold_le_of_cliqueHyperedges_subset {G₁ G₂ : SimpleGraph V}
    (hsub : G₁.cliqueHyperedgesFinset ⊆ G₂.cliqueHyperedgesFinset) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    mctAliceThreshold G₁ ℓ ≤ mctAliceThreshold G₂ ℓ := by
  have h1 : 1 ≤ mctAliceThreshold G₂ ℓ := one_le_mctAliceThreshold hℓ G₂
  have hWin₂ : mctAliceWins G₂ (mctAliceThreshold G₂ ℓ) ℓ true :=
    (mctAliceWins_iff_le_mctAliceThreshold h1 hℓ G₂).mpr le_rfl
  exact (mctAliceWins_iff_le_mctAliceThreshold h1 hℓ G₁).mp
    (mctAliceWins_of_cliqueHyperedges_subset hsub hWin₂)

/-- If every maximal clique of `G₁` is a maximal clique of `G₂`, then
`mctBobStartThresholdENat G₁ ℓ ≤ mctBobStartThresholdENat G₂ ℓ` for every `ℓ`. -/
theorem mctBobStartThresholdENat_le_of_cliqueHyperedges_subset {G₁ G₂ : SimpleGraph V}
    (hsub : G₁.cliqueHyperedgesFinset ⊆ G₂.cliqueHyperedgesFinset) (ℓ : ℕ) :
    mctBobStartThresholdENat G₁ ℓ ≤ mctBobStartThresholdENat G₂ ℓ := by
  rw [mctBobStartThresholdENat_def, mctBobStartThresholdENat_def,
    Combinatorics.turnBreakerThresholdENat_def, Combinatorics.turnBreakerThresholdENat_def]
  refine sInf_le_sInf (Set.image_mono fun a ha ↦ ⟨ha.1, ?_⟩)
  exact Combinatorics.TurnBreakerWins.anti_family (Finset.coe_subset.mpr hsub) ha.2

/-- If every maximal clique of `G₁` is a maximal clique of an isolate-free graph `G₂`, then
`mctBobStartThreshold G₁ 1 ≤ mctBobStartThreshold G₂ 1`. -/
theorem mctBobStartThreshold_le_of_cliqueHyperedges_subset {G₁ G₂ : SimpleGraph V}
    (hsub : G₁.cliqueHyperedgesFinset ⊆ G₂.cliqueHyperedgesFinset)
    (hiso₂ : ∀ v : V, ¬ G₂.IsIsolated v) :
    mctBobStartThreshold G₁ 1 ≤ mctBobStartThreshold G₂ 1 := by
  have hiso₁ : ∀ v : V, ¬ G₁.IsIsolated v := fun v hv ↦
    hiso₂ v (mem_cliqueHyperedgesFinset_singleton_iff_isIsolated.mp
      (hsub (mem_cliqueHyperedgesFinset_singleton_iff_isIsolated.mpr hv)))
  have h1 : 1 ≤ mctBobStartThreshold G₂ 1 := one_le_mctBobStartThreshold hiso₂
  have hWin₂ : mctAliceWins G₂ (mctBobStartThreshold G₂ 1) 1 false :=
    (mctAliceWins_false_iff_le_mctBobStartThreshold h1 hiso₂).mpr le_rfl
  exact (mctAliceWins_false_iff_le_mctBobStartThreshold h1 hiso₁).mp
    (mctAliceWins_of_cliqueHyperedges_subset hsub hWin₂)

end Thresholds

/-! ### 3. Section 1 Observations -/

section Observations

variable {V : Type*} [Fintype V]

/-- **Transversal-dual switching**: a `(p, q)`-biased Maker–Breaker game on `H.transversalDual`
starting on `isTurnA` is equivalent to the `(q, p)`-biased Maker–Breaker game on `H` starting on
`!isTurnA` with the roles of Maker and Breaker exchanged. -/
theorem turnMakerWins_transversalDual_switch [DecidableEq V] (p q : ℕ) (H : Finset (Finset V))
    (isTurnA : Bool) :
    Combinatorics.TurnMakerWins p q (H.transversalDual : Set (Finset V)) isTurnA ↔
      Combinatorics.TurnBreakerWins q p (H : Set (Finset V)) (!isTurnA) :=
  Combinatorics.turnMakerWins_transversalDual_iff p q H isTurnA

/-- **Dual transversal switching for Breaker**: for positive biases `0 < p` and `0 < q`, Breaker
wins the `(q, p)`-biased Maker–Breaker game on `H.transversalDual` starting on `!isTurnA` if and
only if Maker wins the `(p, q)`-biased game on `H` starting on `isTurnA`. -/
theorem turnBreakerWins_transversalDual_switch [DecidableEq V] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (H : Finset (Finset V)) (isTurnA : Bool) :
    Combinatorics.TurnBreakerWins q p (H.transversalDual : Set (Finset V)) (!isTurnA) ↔
      Combinatorics.TurnMakerWins p q (H : Set (Finset V)) isTurnA := by
  rw [Combinatorics.turnBreakerWins_iff_not_makerWins hq hp,
    turnMakerWins_transversalDual_switch q p H (!isTurnA), Bool.not_not,
    ← Combinatorics.turnMakerWins_iff_not_breakerWins hp hq]

/-- In a terminal board position `(M, B)` (`Finset.univ \ (M ∪ B) = ∅`, `Disjoint M B`), Breaker
wins the `(p, q)`-biased Maker–Breaker game on `H` if and only if Breaker's vertex set `B` is a
transversal of `H`. -/
theorem turnBreakerWinsFrom_terminal_iff_isTransversal [DecidableEq V] {p q : ℕ}
    {H : Finset (Finset V)} {isMakerTurn : Bool} {M B : Finset V} (hDisj : Disjoint M B)
    (hEnd : Finset.univ \ (M ∪ B) = ∅) :
    Combinatorics.TurnBreakerWinsFrom p q (H : Set (Finset V)) isMakerTurn M B ↔
      H.IsTransversal B := by
  have hCompl : Bᶜ = M := by
    ext x
    simp only [Finset.mem_compl]
    refine ⟨fun hxB ↦ ?_, fun hxM ↦ Finset.disjoint_left.mp hDisj hxM⟩
    have hxMem : x ∈ M ∪ B := by
      by_contra hxNot
      have : x ∈ Finset.univ \ (M ∪ B) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxNot⟩
      rw [hEnd] at this
      exact Finset.notMem_empty x this
    exact (Finset.mem_union.mp hxMem).resolve_right hxB
  rw [Combinatorics.turnBreakerWinsFrom_terminal_iff hEnd,
    Finset.isTransversal_iff_isIndepFamily_compl,
    hCompl, Finset.isIndepFamily_iff]
  exact ⟨fun h S hS ↦ h S (Finset.mem_coe.mpr hS), fun h S hS ↦ h S (Finset.mem_coe.mp hS)⟩

/-- In a terminal board position `(M, B)` (`Finset.univ \ (M ∪ B) = ∅`, `Disjoint M B`), Breaker
wins the `(p, q)`-biased Maker–Breaker game on `H` if and only if Breaker's vertex set `B`
contains a minimal transversal `T ∈ H.transversalDual`. -/
theorem turnBreakerWinsFrom_terminal_iff_exists_mem_transversalDual [DecidableEq V] {p q : ℕ}
    {H : Finset (Finset V)} {isMakerTurn : Bool} {M B : Finset V} (hDisj : Disjoint M B)
    (hEnd : Finset.univ \ (M ∪ B) = ∅) :
    Combinatorics.TurnBreakerWinsFrom p q (H : Set (Finset V)) isMakerTurn M B ↔
      ∃ T ∈ H.transversalDual, T ⊆ B := by
  rw [turnBreakerWinsFrom_terminal_iff_isTransversal hDisj hEnd]
  refine ⟨fun hT ↦ ?_, fun ⟨T, hT, hSub⟩ ↦ ?_⟩
  · obtain ⟨T, hSub, hMin⟩ := Finset.exists_isMinimalTransversal_subset_of_isTransversal hT
    exact ⟨T, Finset.mem_transversalDual_iff.mpr hMin, hSub⟩
  · exact (Finset.mem_transversalDual_iff.mp hT).isTransversal.mono hSub

/-- Alice wins the `(a, b)`-MT game on `H` (starting on `isAliceStart`) if and only if Breaker
wins the `(b, a)`-biased Maker–Breaker game on `H` starting on `!isAliceStart`. -/
theorem mtAliceWins_iff_breakerWins (a b : ℕ) (H : Finset (Finset V)) (isAliceStart : Bool) :
    mtAliceWins a b H isAliceStart ↔
      Combinatorics.TurnBreakerWins b a (H : Set (Finset V)) (!isAliceStart) :=
  Iff.rfl

/-- Bob wins the `(a, b)`-MT game on `H` (starting on `isAliceStart`) if and only if Maker wins
the `(b, a)`-biased Maker–Breaker game on `H` starting on `!isAliceStart`. -/
theorem mtBobWins_iff_makerWins (a b : ℕ) (H : Finset (Finset V)) (isAliceStart : Bool) :
    mtBobWins a b H isAliceStart ↔
      Combinatorics.TurnMakerWins b a (H : Set (Finset V)) (!isAliceStart) :=
  Iff.rfl

/-- Alice wins the `(a, b)`-MT game on `H` (starting on `isAliceStart`) if and only if Maker wins
the `(a, b)`-biased Maker–Breaker game on `H.transversalDual` starting on `isAliceStart`. -/
theorem mtAliceWins_iff_makerWins_transversalDual [DecidableEq V] (a b : ℕ)
    (H : Finset (Finset V)) (isAliceStart : Bool) :
    mtAliceWins a b H isAliceStart ↔
      Combinatorics.TurnMakerWins a b (H.transversalDual : Set (Finset V)) isAliceStart :=
  (turnMakerWins_transversalDual_switch a b H isAliceStart).symm

/-- Alice wins the `(a, b)`-MCT game on `G` (starting on `isAliceStart`) if and only if Breaker
wins the `(b, a)`-biased Maker–Breaker game on `G.cliqueHyperedgesFinset` starting on
`!isAliceStart`. -/
theorem mctAliceWins_iff_breakerWins (G : SimpleGraph V) (a b : ℕ) (isAliceStart : Bool) :
    mctAliceWins G a b isAliceStart ↔
      Combinatorics.TurnBreakerWins b a (G.cliqueHyperedgesFinset : Set (Finset V)) (!isAliceStart)
        :=
  Iff.rfl

/-- Bob wins the `(a, b)`-MCT game on `G` (starting on `isAliceStart`) if and only if Maker wins
the `(b, a)`-biased Maker–Breaker game on `G.cliqueHyperedgesFinset` starting on `!isAliceStart`.
-/
theorem mctBobWins_iff_makerWins (G : SimpleGraph V) (a b : ℕ) (isAliceStart : Bool) :
    mctBobWins G a b isAliceStart ↔
      Combinatorics.TurnMakerWins b a (G.cliqueHyperedgesFinset : Set (Finset V)) (!isAliceStart) :=
  Iff.rfl

/-- **First-player advantage for Alice**: if Alice has a winning strategy in the Bob-start
`(a, b)`-MCT game on `G`, then she also has a winning strategy in the Alice-start `(a, b)`-MCT
game on `G`. -/
theorem mctAliceWins_true_of_false {a b : ℕ} {G : SimpleGraph V}
    (h : mctAliceWins G a b false) : mctAliceWins G a b true :=
  Combinatorics.TurnBreakerWins.asFirst_of_asSecond h

/-- **First-player advantage for Bob**: if Bob has a winning strategy in the Alice-start
`(a, b)`-MCT game on `G`, then he also has a winning strategy in the Bob-start `(a, b)`-MCT game
on `G`. -/
theorem mctBobWins_false_of_true {a b : ℕ} {G : SimpleGraph V}
    (h : mctBobWins G a b true) : mctBobWins G a b false :=
  Combinatorics.TurnMakerWins.asFirst_of_asSecond h

/-- Unconditional extended threshold inequality $a_\ell(G) \le a_\ell'(G)$ in `ℕ∞` for every
finite graph `G` and every `ℓ : ℕ`. -/
theorem mctAliceThreshold_le_mctBobStartThresholdENat (G : SimpleGraph V) (ℓ : ℕ) :
    (mctAliceThreshold G ℓ : ℕ∞) ≤ mctBobStartThresholdENat G ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rcases isEmpty_or_nonempty V with _ | _
    · have hEx : ∃ a : ℕ, 1 ≤ a ∧
          Combinatorics.TurnBreakerWins 0 a (G.cliqueHyperedgesFinset : Set (Finset V)) false :=
        ⟨1, le_rfl, mctAliceWins_of_isEmpty G 1 0 true⟩
      have hEnat : Combinatorics.turnBreakerThresholdENat 0
          (G.cliqueHyperedgesFinset : Set (Finset V)) false =
          (mctAliceThreshold G 0 : ℕ∞) := by
        rw [mctAliceThreshold_def]
        exact turnBreakerThresholdENat_eq_natCast_of_exists hEx
      rw [← hEnat, mctBobStartThresholdENat_def]
      exact Combinatorics.turnBreakerThresholdENat_false_le_true 0 _
    · have hZero : mctAliceThreshold G 0 = 0 := by
        rw [mctAliceThreshold_def, Combinatorics.turnBreakerThreshold_def]
        have hEmp : {a : ℕ | 1 ≤ a ∧
            Combinatorics.TurnBreakerWins 0 a (G.cliqueHyperedgesFinset : Set (Finset V)) false} =
              ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦
            Combinatorics.not_turnBreakerWins_zero_left a _ false ha.2
        rw [hEmp, Nat.sInf_empty]
      rw [hZero, Nat.cast_zero]
      exact zero_le
  · have hEx := exists_mctAliceWins_true hℓ G
    simp only [mctAliceWins_def, Bool.not_true] at hEx
    have hEnat : Combinatorics.turnBreakerThresholdENat ℓ
        (G.cliqueHyperedgesFinset : Set (Finset V)) false =
        (mctAliceThreshold G ℓ : ℕ∞) := by
      rw [mctAliceThreshold_def]
      exact turnBreakerThresholdENat_eq_natCast_of_exists hEx
    rw [← hEnat, mctBobStartThresholdENat_def]
    exact Combinatorics.turnBreakerThresholdENat_false_le_true ℓ _

/-- For every isolate-free finite graph `G`, $a_1(G) \le a_1'(G)$. -/
theorem mctAliceThreshold_le_mctBobStartThreshold {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ G.IsIsolated v) :
    mctAliceThreshold G 1 ≤ mctBobStartThreshold G 1 := by
  have hEx := exists_mctAliceWins_false_of_not_isIsolated hiso
  simp only [mctAliceWins_def, Bool.not_false] at hEx
  rw [mctAliceThreshold_def, mctBobStartThreshold_def]
  exact Combinatorics.turnBreakerThreshold_false_le_true hEx

/-- If `H : Finset (Finset V)` contains no singletons (`∀ e ∈ H, 2 ≤ e.card`), `1 ≤ k`, and every
vertex lies in at most `k` hyperedges of `H`, then Breaker wins the `(1, k)`-biased Maker–Breaker
game on `H` regardless of who starts first. -/
theorem turnBreakerWins_of_no_singletons [DecidableEq V] {H : Finset (Finset V)} {k : ℕ}
    (hk : 1 ≤ k) (hCard : ∀ e ∈ H, 2 ≤ e.card) (hDeg : ∀ v : V, (H.filter (v ∈ ·)).card ≤ k)
    (isMakerStart : Bool) : Combinatorics.TurnBreakerWins 1 k (H : Set (Finset V)) isMakerStart :=
  Combinatorics.turnBreakerWins_one_of_two_le_card hk hCard hDeg isMakerStart

/-- If `G` is an isolate-free finite graph, `1 ≤ k`, and every vertex of `G` belongs to at most
`k` maximal cliques, then Alice wins the `(k, 1)`-MCT game on `G` regardless of who starts first.
-/
theorem mctAliceWins_of_clique_degree_le [DecidableEq V] {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ G.IsIsolated v) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v : V, (G.cliqueHyperedgesFinset.filter (v ∈ ·)).card ≤ k)
    (isAliceStart : Bool) : mctAliceWins G k 1 isAliceStart :=
  turnBreakerWins_of_no_singletons hk (fun _ he ↦ two_le_card_of_mem_cliqueHyperedgesFinset hiso he)
    hdeg (!isAliceStart)

/-- Nonempty-vertex-type specialization of
`Papers.arxiv_2207_03203.mctAliceWins_of_clique_degree_le`: when `V` is nonempty, `1 ≤ k` follows
automatically from each vertex belonging to at least one maximal clique. -/
theorem mctAliceWins_of_clique_degree_le_of_nonempty [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} (hiso : ∀ v : V, ¬ G.IsIsolated v) {k : ℕ}
    (hdeg : ∀ v : V, (G.cliqueHyperedgesFinset.filter (v ∈ ·)).card ≤ k)
    (isAliceStart : Bool) : mctAliceWins G k 1 isAliceStart := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨c, hc, hv₀c⟩ := G.exists_mem_cliqueHyperedgesFinset_mem v₀
  have hk : 1 ≤ k := by
    have hpos : 0 < (G.cliqueHyperedgesFinset.filter (v₀ ∈ ·)).card :=
      Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hv₀c⟩⟩
    exact hpos.trans_le (hdeg v₀)
  exact mctAliceWins_of_clique_degree_le hiso hk hdeg isAliceStart

/-- If `V` is nonempty, `G` is isolate-free, and every vertex belongs to at most `k` maximal
cliques of `G`, then $a_1(G) \le a_1'(G) \le k$. -/
theorem mctAliceThreshold_le_mctBobStartThreshold_le_of_clique_degree_le [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} (hiso : ∀ v : V, ¬ G.IsIsolated v) {k : ℕ}
    (hdeg : ∀ v : V, (G.cliqueHyperedgesFinset.filter (v ∈ ·)).card ≤ k) :
    mctAliceThreshold G 1 ≤ mctBobStartThreshold G 1 ∧ mctBobStartThreshold G 1 ≤ k := by
  have hWin : mctAliceWins G k 1 false :=
    mctAliceWins_of_clique_degree_le_of_nonempty hiso hdeg false
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨c, hc, hv₀c⟩ := G.exists_mem_cliqueHyperedgesFinset_mem v₀
  have hk : 1 ≤ k :=
    (Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hv₀c⟩⟩).trans_le (hdeg v₀)
  exact ⟨mctAliceThreshold_le_mctBobStartThreshold hiso,
    (mctAliceWins_false_iff_le_mctBobStartThreshold hk hiso).mp hWin⟩

end Observations

/-! ### 4. Concrete Nontrivial Witnesses -/

section Witnesses

private lemma cliqueHyperedgesFinset_top_fin_two :
    ((⊤ : SimpleGraph (Fin 2)).cliqueHyperedgesFinset) = {{0, 1}} := by
  have hmem : ({0, 1} : Finset (Fin 2)) ∈ (⊤ : SimpleGraph (Fin 2)).cliqueHyperedgesFinset := by
    rw [mem_cliqueHyperedgesFinset_iff]
    refine ⟨⟨0, by simp⟩, by simp, fun T _ _ x _ ↦ ?_⟩
    fin_cases x <;> simp
  ext s
  refine ⟨fun hs ↦ Finset.mem_singleton.mpr ?_, fun hs ↦ (Finset.mem_singleton.mp hs) ▸ hmem⟩
  refine isAntichain_cliqueHyperedgesFinset (⊤ : SimpleGraph (Fin 2)) |>.eq hs hmem fun x _ ↦ ?_
  fin_cases x <;> simp

private lemma not_isIsolated_top_fin_two (v : Fin 2) :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsIsolated v := by
  fin_cases v
  · exact fun h ↦ h 1 (by decide)
  · exact fun h ↦ h 0 (by decide)

private lemma card_filter_top_fin_two (v : Fin 2) :
    ((⊤ : SimpleGraph (Fin 2)).cliqueHyperedgesFinset.filter (v ∈ ·)).card ≤ 1 := by
  rw [cliqueHyperedgesFinset_top_fin_two]
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)

/-- On `K₂` (`⊤ : SimpleGraph (Fin 2)`), the Alice-start threshold bias satisfies `a₁(K₂) = 1`. -/
theorem mctAliceThreshold_top_fin_two :
    mctAliceThreshold (⊤ : SimpleGraph (Fin 2)) 1 = 1 := by
  have h1 := one_le_mctAliceThreshold le_rfl (⊤ : SimpleGraph (Fin 2))
  have h2 := mctAliceThreshold_le_mctBobStartThreshold_le_of_clique_degree_le
    not_isIsolated_top_fin_two card_filter_top_fin_two
  omega

/-- On `K₂` (`⊤ : SimpleGraph (Fin 2)`), the Bob-start threshold bias satisfies `a₁'(K₂) = 1`. -/
theorem mctBobStartThreshold_top_fin_two :
    mctBobStartThreshold (⊤ : SimpleGraph (Fin 2)) 1 = 1 := by
  have h1 := one_le_mctAliceThreshold le_rfl (⊤ : SimpleGraph (Fin 2))
  have h2 := mctAliceThreshold_le_mctBobStartThreshold_le_of_clique_degree_le
    not_isIsolated_top_fin_two card_filter_top_fin_two
  omega

/-- On the 3-vertex path `pathGraph 3`, the Alice-start threshold bias satisfies `a₁(P₃) = 1`. -/
theorem mctAliceThreshold_pathGraph_three :
    mctAliceThreshold (pathGraph 3) 1 = 1 := by
  have hWin : mctAliceWins (pathGraph 3) 1 1 true := by
    rw [mctAliceWins_def, Combinatorics.turnBreakerWins_def,
      cliqueHyperedgesFinset_pathGraph_three]
    refine Combinatorics.TurnBreakerWinsFrom.breakerStep one_pos one_pos (by decide)
      (Q := {1}) (by decide) (by decide) ?_
    rw [Finset.empty_union]
    refine Combinatorics.TurnBreakerWinsFrom.makerStep one_pos one_pos (by decide)
      fun M₁ hM₁Sub hM₁Card ↦ ?_
    rw [Finset.empty_union] at hM₁Sub hM₁Card ⊢
    have hM₁_card : M₁.card = 1 := by
      have hmin : min 1 (Finset.univ \ ({1} : Finset (Fin 3))).card = 1 := by decide
      rw [hM₁Card, hmin]
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hM₁_card
    have hx : x ∈ Finset.univ \ ({1} : Finset (Fin 3)) := hM₁Sub (Finset.mem_singleton_self x)
    fin_cases x
    · refine Combinatorics.TurnBreakerWinsFrom.breakerStep one_pos one_pos (by decide)
        (Q := {2}) (by decide) (by decide) ?_
      refine Combinatorics.TurnBreakerWinsFrom.terminal (by decide) fun S hS hSub ↦ ?_
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hS
      rcases hS with rfl | rfl <;> revert hSub <;> decide
    · simp at hx
    · refine Combinatorics.TurnBreakerWinsFrom.breakerStep one_pos one_pos (by decide)
        (Q := {0}) (by decide) (by decide) ?_
      refine Combinatorics.TurnBreakerWinsFrom.terminal (by decide) fun S hS hSub ↦ ?_
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hS
      rcases hS with rfl | rfl <;> revert hSub <;> decide
  have h1 := one_le_mctAliceThreshold le_rfl (pathGraph 3)
  have h2 := (mctAliceWins_iff_le_mctAliceThreshold le_rfl le_rfl _).mp hWin
  omega

/-- On the 3-vertex path `pathGraph 3`, the Bob-start threshold bias satisfies `a₁'(P₃) = 2`,
strictly separating `a₁(P₃) = 1` and `a₁'(P₃) = 2`. -/
theorem mctBobStartThreshold_pathGraph_three :
    mctBobStartThreshold (pathGraph 3) 1 = 2 := by
  have hiso : ∀ v : Fin 3, ¬ (pathGraph 3).IsIsolated v := fun v h ↦ by
    fin_cases v
    · exact h 1 (by decide)
    · exact h 0 (by decide)
    · exact h 1 (by decide)
  have hle : mctBobStartThreshold (pathGraph 3) 1 ≤ 2 := by
    rw [mctBobStartThreshold_def, cliqueHyperedgesFinset_pathGraph_three]
    refine Combinatorics.turnBreakerThreshold_le_of_two_le_card (by omega)
      (fun e he ↦ ?_) (fun v ↦ by fin_cases v <;> decide) true
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> decide
  have hBob : mctBobWins (pathGraph 3) 1 1 false := by
    rw [mctBobWins_def, Combinatorics.turnMakerWins_def,
      cliqueHyperedgesFinset_pathGraph_three]
    refine Combinatorics.TurnMakerWinsFrom.makerStep one_pos one_pos (by decide)
      (Q := {1}) (by decide) (by decide) ?_
    rw [Finset.empty_union]
    refine Combinatorics.TurnMakerWinsFrom.breakerStep one_pos one_pos (by decide)
      fun B₁ hB₁Sub hB₁Card ↦ ?_
    simp only [Finset.empty_union, Finset.union_empty] at hB₁Sub hB₁Card ⊢
    have hB₁_card : B₁.card = 1 := by
      have hmin : min 1 (Finset.univ \ ({1} : Finset (Fin 3))).card = 1 := by decide
      rw [hB₁Card, hmin]
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hB₁_card
    have hx : x ∈ Finset.univ \ ({1} : Finset (Fin 3)) := hB₁Sub (Finset.mem_singleton_self x)
    fin_cases x
    · refine Combinatorics.TurnMakerWinsFrom.makerStep one_pos one_pos (by decide)
        (Q := {2}) (by decide) (by decide) ?_
      refine Combinatorics.TurnMakerWinsFrom.terminal (by decide)
        ⟨{1, 2}, by simp, by decide⟩
    · simp at hx
    · refine Combinatorics.TurnMakerWinsFrom.makerStep one_pos one_pos (by decide)
        (Q := {0}) (by decide) (by decide) ?_
      refine Combinatorics.TurnMakerWinsFrom.terminal (by decide)
        ⟨{0, 1}, by simp, by decide⟩
  have hgt : 1 < mctBobStartThreshold (pathGraph 3) 1 :=
    (mctBobWins_false_iff_lt_mctBobStartThreshold le_rfl hiso).mp hBob
  omega

/-- On the single-vertex graph `K₁` (`⊥ : SimpleGraph (Fin 1)`), Bob wins the Bob-start `(a, 1)`-MCT
game for every `a ≥ 1`, so `mctBobStartThresholdENat (⊥ : SimpleGraph (Fin 1)) 1 = ⊤`. -/
theorem mctBobStartThresholdENat_bot_fin_one :
    mctBobStartThresholdENat (⊥ : SimpleGraph (Fin 1)) 1 = ⊤ := by
  have hMem : ({0} : Finset (Fin 1)) ∈ (⊥ : SimpleGraph (Fin 1)).cliqueHyperedgesFinset :=
    mem_cliqueHyperedgesFinset_singleton_iff_isIsolated.mpr fun w h ↦ h
  have hBob : ∀ a : ℕ, 1 ≤ a → mctBobWins (⊥ : SimpleGraph (Fin 1)) a 1 false := fun a ha ↦ by
    rw [mctBobWins_def, Combinatorics.turnMakerWins_def]
    refine Combinatorics.TurnMakerWinsFrom.makerStep one_pos ha (by simp)
      (Q := {0}) (by simp) (by decide) ?_
    refine Combinatorics.TurnMakerWinsFrom.terminal (by ext x; fin_cases x; simp) ?_
    exact ⟨{0}, Finset.mem_coe.mpr hMem, by simp⟩
  have hEmp : {a : ℕ | 1 ≤ a ∧
      Combinatorics.TurnBreakerWins 1 a
        ((⊥ : SimpleGraph (Fin 1)).cliqueHyperedgesFinset : Set (Finset (Fin 1))) true} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun a ⟨ha, hB⟩ ↦ ?_
    have hA : mctAliceWins (⊥ : SimpleGraph (Fin 1)) a 1 false :=
      (mctAliceWins_iff_breakerWins (⊥ : SimpleGraph (Fin 1)) a 1 false).mpr hB
    exact (mctAliceWins_iff_not_mctBobWins ha one_pos _ false).mp hA (hBob a ha)
  rw [mctBobStartThresholdENat_def, Combinatorics.turnBreakerThresholdENat_def, hEmp,
    Set.image_empty,
    sInf_empty]

/-- On `K₁` (`⊥ : SimpleGraph (Fin 1)`), Alice wins as first player with bias `1`, so
`mctAliceThreshold (⊥ : SimpleGraph (Fin 1)) 1 = 1`. -/
theorem mctAliceThreshold_bot_fin_one :
    mctAliceThreshold (⊥ : SimpleGraph (Fin 1)) 1 = 1 := by
  have hWin : mctAliceWins (⊥ : SimpleGraph (Fin 1)) 1 1 true := by
    rw [mctAliceWins_def, Combinatorics.turnBreakerWins_def]
    refine Combinatorics.TurnBreakerWinsFrom.breakerStep one_pos one_pos (by simp)
      (Q := {0}) (by simp) (by decide) ?_
    refine Combinatorics.TurnBreakerWinsFrom.terminal (by ext x; fin_cases x; simp) ?_
    intro S hS hSub
    exact (nonempty_of_mem_cliqueHyperedgesFinset (Finset.mem_coe.mp hS)).ne_empty
      (Finset.subset_empty.mp hSub)
  have h1 := one_le_mctAliceThreshold le_rfl (⊥ : SimpleGraph (Fin 1))
  have h2 := (mctAliceWins_iff_le_mctAliceThreshold le_rfl le_rfl _).mp hWin
  omega

end Witnesses

end Papers.arxiv_2207_03203
