module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lachlan Ge, Yasiru Jayasooriya, Alex Qiu, Michael Sun, Victor Yuan, "Study of Exoo's lower bound
for Ramsey number R(5,5)", arXiv:2212.12630 (2022), https://arxiv.org/abs/2212.12630. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.DenseGraphLimits.Commonality
public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import PaperLib.Combinatorics.Ramsey.RamseyMultiplicityBounds
public import Papers.arxiv_2212_12630.Defs

import Papers.arxiv_2212_12630.BlueCyclic
import Papers.arxiv_2212_12630.BlueExoo
import Papers.arxiv_2212_12630.CyclicStructure
import Papers.arxiv_2212_12630.RedCheck

/-!
# Exoo's Lower Bound $R(5, 5) \ge 43$ and Ramsey Multiplicity Characterizations

This module combines the red and blue $5$-clique-freeness of Exoo's $42$-vertex graph
$\mathrm{Exoo}(42)$ to prove Exoo's lower bound $43 \le R(5, 5)$ on the diagonal clique Ramsey
number `SimpleGraph.cliqueRamsey 5 5`, and establishes equivalences characterizing the open
McKay–Radziszowski conjecture `SimpleGraph.McKayRadziszowskiConjecture` ($R(5, 5) = 43$) via
monochromatic $5$-cliques in $2$-colourings of $K_{43}$ and positivity of the Ramsey multiplicity
`SimpleGraph.ramseyMultiplicity (⊤ : SimpleGraph (Fin 5)) 43`.

## Main declarations

- `nonempty_exoo42Vertex`, `exoo42Red_ne_bot`, and `exoo42Blue_ne_bot`: non-degeneracy witnesses
  for the vertex set and red/blue edge sets of $\mathrm{Exoo}(42)$.
- `exoo42Blue_cliqueFree_five`, `exoo42_red_and_blue_cliqueFree_five`, and
  `exoo42Red_and_compl_cliqueFree_five`: joint $5$-clique-freeness of `exoo42Red` and
  `exoo42Blue` (equivalently `exoo42Redᶜ`).
- `not_isEdgeRamsey₂_top_fin_42_five` and `fortyThree_le_cliqueRamsey_five_five`: obstruction on
  `Fin 42` and Exoo's lower bound `43 ≤ SimpleGraph.cliqueRamsey 5 5`.
- `cliqueRamsey_five_five_eq_43_iff_forall_exists_monochromatic_k5`,
  `cliqueRamsey_five_five_eq_43_iff_forall_monochromatic_cliqueFinset_pos`,
  `cliqueRamsey_five_five_eq_43_iff_ramseyMultiplicity_pos`, and
  `mcKayRadziszowskiConjecture_iff_ramseyMultiplicity_pos`: characterizations of $R(5, 5) = 43$
  and `SimpleGraph.McKayRadziszowskiConjecture` via monochromatic $5$-cliques on `Fin 43` and
  positivity of `SimpleGraph.ramseyMultiplicity (⊤ : SimpleGraph (Fin 5)) 43`.
-/

public section

namespace Papers.arxiv_2212_12630

/-! ### 1. Non-Degeneracy Witnesses for $\mathrm{Exoo}(42)$ -/

/-- The vertex type `{ v : ZMod 43 // v ≠ 0 }` of $\mathrm{Exoo}(42)$ is nonempty. -/
theorem nonempty_exoo42Vertex : Nonempty { v : ZMod 43 // v ≠ 0 } :=
  ⟨⟨1, by decide⟩⟩

/-- Exoo's $42$-vertex red graph `exoo42Red` has at least one edge. -/
theorem exoo42Red_ne_bot : exoo42Red ≠ ⊥ := by
  intro h
  have hadj : exoo42Red.Adj ⟨1, by decide⟩ ⟨2, by decide⟩ := by decide
  rw [h] at hadj
  exact hadj

/-- Exoo's $42$-vertex blue graph `exoo42Blue` has at least one edge. -/
theorem exoo42Blue_ne_bot : exoo42Blue ≠ ⊥ := by
  intro h
  have hadj : exoo42Blue.Adj ⟨1, by decide⟩ ⟨4, by decide⟩ := by decide
  rw [h] at hadj
  exact hadj

/-! ### 2. Joint $5$-Clique-Freeness of $\mathrm{Exoo}(42)$ -/

/-- Exoo's $42$-vertex blue graph `exoo42Blue` contains no $5$-clique. -/
theorem exoo42Blue_cliqueFree_five : exoo42Blue.CliqueFree 5 :=
  fun s hs ↦ cyclic43Blue_cliqueFree_five (s.image Subtype.val)
    (isNClique_exoo42Blue_imp_cyclic43Blue hs)

/-- Both the red graph `exoo42Red` and the blue graph `exoo42Blue` of $\mathrm{Exoo}(42)$ are
$5$-clique-free. -/
theorem exoo42_red_and_blue_cliqueFree_five :
    exoo42Red.CliqueFree 5 ∧ exoo42Blue.CliqueFree 5 :=
  ⟨exoo42Red_cliqueFree_five, exoo42Blue_cliqueFree_five⟩

/-- Both `exoo42Red` and its complement `exoo42Redᶜ` are $5$-clique-free. -/
theorem exoo42Red_and_compl_cliqueFree_five :
    exoo42Red.CliqueFree 5 ∧ exoo42Redᶜ.CliqueFree 5 := by
  rw [← exoo42Blue_eq_compl]
  exact exoo42_red_and_blue_cliqueFree_five

/-! ### 3. Canonical `Fin 42` Edge-Ramsey Obstruction and Exoo's Lower Bound -/

/-- The $42$-vertex complete graph `⊤ : SimpleGraph (Fin 42)` is not two-colour edge-Ramsey for
two copies of `⊤ : SimpleGraph (Fin 5)`. -/
theorem not_isEdgeRamsey₂_top_fin_42_five :
    ¬ (⊤ : SimpleGraph (Fin 42)).IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin 5)) (⊤ : SimpleGraph (Fin 5)) := by
  intro hR
  let e : { v : ZMod 43 // v ≠ 0 } ≃ Fin 42 :=
    Fintype.equivOfCardEq (by rw [card_exoo42Vertex, Fintype.card_fin])
  have hR' : (⊤ : SimpleGraph { v : ZMod 43 // v ≠ 0 }).IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin 5)) (⊤ : SimpleGraph (Fin 5)) :=
    (SimpleGraph.Iso.completeGraph e.symm).isContained.isEdgeRamsey₂ hR
  obtain ⟨hred, hcompl⟩ := exoo42Red_and_compl_cliqueFree_five
  rcases SimpleGraph.isEdgeRamsey₂_iff.mp hR' exoo42Red.toTopEdgeLabeling with h0 | h1
  · rw [exoo42Red.toTopEdgeLabeling_labelGraph_compl,
      ← SimpleGraph.not_cliqueFree_iff_top_isContained] at h0
    exact h0 hcompl
  · rw [exoo42Red.toTopEdgeLabeling_labelGraph,
      ← SimpleGraph.not_cliqueFree_iff_top_isContained] at h1
    exact h1 hred

/-- **Exoo's lower bound on $R(5, 5)$.** The diagonal clique Ramsey number `cliqueRamsey 5 5` is at
least `43`. -/
theorem fortyThree_le_cliqueRamsey_five_five : 43 ≤ SimpleGraph.cliqueRamsey 5 5 :=
  Nat.succ_le_of_lt (SimpleGraph.lt_cliqueRamsey_iff.mpr not_isEdgeRamsey₂_top_fin_42_five)

/-! ### 4. Characterizations of the McKay–Radziszowski Conjecture $R(5, 5) = 43$ -/

/-- The equality `SimpleGraph.cliqueRamsey 5 5 = 43` holds if and only if every graph `G` on
`Fin 43` contains a $5$-clique in `G` or in its complement `Gᶜ`. -/
theorem cliqueRamsey_five_five_eq_43_iff_forall_exists_monochromatic_k5 :
    SimpleGraph.cliqueRamsey 5 5 = 43 ↔
      ∀ G : SimpleGraph (Fin 43), ¬ G.CliqueFree 5 ∨ ¬ Gᶜ.CliqueFree 5 :=
  ⟨fun h ↦ SimpleGraph.cliqueRamsey_le_iff_forall_not_cliqueFree.mp h.le,
    fun h ↦ le_antisymm (SimpleGraph.cliqueRamsey_le_iff_forall_not_cliqueFree.mpr h)
      fortyThree_le_cliqueRamsey_five_five⟩

/-- The equality `SimpleGraph.cliqueRamsey 5 5 = 43` holds if and only if every $2$-colouring
`(G, Gᶜ)` of `K_43` has strictly positive total number of monochromatic $5$-cliques. -/
theorem cliqueRamsey_five_five_eq_43_iff_forall_monochromatic_cliqueFinset_pos :
    SimpleGraph.cliqueRamsey 5 5 = 43 ↔
      ∀ (G : SimpleGraph (Fin 43)) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj],
        0 < (G.cliqueFinset 5).card + (Gᶜ.cliqueFinset 5).card := by
  classical
  rw [cliqueRamsey_five_five_eq_43_iff_forall_exists_monochromatic_k5]
  constructor
  · intro h G _ _
    rw [Nat.add_pos_iff_pos_or_pos, Finset.card_pos, Finset.card_pos]
    simpa [Finset.Nonempty, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.CliqueFree] using h G
  · intro h G
    have hG := h G
    rw [Nat.add_pos_iff_pos_or_pos, Finset.card_pos, Finset.card_pos] at hG
    simpa [Finset.Nonempty, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.CliqueFree] using hG

/-- The equality `SimpleGraph.cliqueRamsey 5 5 = 43` holds if and only if the Ramsey multiplicity
`SimpleGraph.ramseyMultiplicity (⊤ : SimpleGraph (Fin 5)) 43` is strictly positive. -/
theorem cliqueRamsey_five_five_eq_43_iff_ramseyMultiplicity_pos :
    SimpleGraph.cliqueRamsey 5 5 = 43 ↔
      0 < SimpleGraph.ramseyMultiplicity (⊤ : SimpleGraph (Fin 5)) 43 :=
  ⟨fun h ↦ SimpleGraph.cliqueRamsey_le_iff_ramseyMultiplicity_pos.mp h.le,
    fun h ↦ le_antisymm (SimpleGraph.cliqueRamsey_le_iff_ramseyMultiplicity_pos.mpr h)
      fortyThree_le_cliqueRamsey_five_five⟩

/-- The McKay–Radziszowski conjecture `SimpleGraph.McKayRadziszowskiConjecture` holds if and only
if the Ramsey multiplicity `SimpleGraph.ramseyMultiplicity (⊤ : SimpleGraph (Fin 5)) 43` is
strictly positive. -/
theorem mcKayRadziszowskiConjecture_iff_ramseyMultiplicity_pos :
    SimpleGraph.McKayRadziszowskiConjecture ↔
      0 < SimpleGraph.ramseyMultiplicity (⊤ : SimpleGraph (Fin 5)) 43 :=
  SimpleGraph.mcKayRadziszowskiConjecture_iff.trans
    cliqueRamsey_five_five_eq_43_iff_ramseyMultiplicity_pos

end Papers.arxiv_2212_12630
