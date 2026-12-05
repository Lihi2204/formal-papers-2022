module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abeer M. Albalahi, Igor Z. Milovanovic,
   Zahid Raza, Akbar Ali, Amjad E. Hamza, "On the Vertex-Degree-Function Indices of Connected
   (n,m)-Graphs of Maximum Degree at Most Four", arXiv:2207.00353,
   https://arxiv.org/abs/2207.00353. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00353.ChemicalGraphs
public import Papers.arxiv_2207_00353.RandicExdegLodeg
public import Papers.arxiv_2207_00353.ZagrebForgotten

import Mathlib.Tactic.NormNum

/-!
# Joint Positive Non-Vacuity and Strict-Inequality Witnesses (`arXiv:2207.00353`)

Joint positive non-vacuity witnesses across all three residue classes `2m - n ≡ 0, 1, 2 (mod 3)`
(including `11 ≤ n` for the forgotten coindex) and strict-inequality witnesses for all bounds in
`MainBounds.lean`, `RandicExdegLodeg.lean`, and `ZagrebForgotten.lean`, using the concrete chemical
graphs and invariants from `ChemicalGraphs.lean`, proved under standard Lean axioms.

## Main declarations

- Joint positive non-vacuity witnesses:
  `Papers.arxiv_2207_00353.starChemicalGraph_positive_witness`,
  `Papers.arxiv_2207_00353.subdividedStar6_positive_witness`,
  `Papers.arxiv_2207_00353.subdividedStar7_positive_witness`,
  `Papers.arxiv_2207_00353.doubleLeafTree11_positive_witness`.
- Strict-inequality witnesses:
  `Papers.arxiv_2207_00353.pathGraph_five_strict_witness`,
  `Papers.arxiv_2207_00353.pathGraph_five_strict_concrete`,
  `Papers.arxiv_2207_00353.pathGraph_eleven_forgotten_strict_witness`.

## Source correspondence

- `main.tex` (Section 2):
  - Joint non-vacuity and equality-attainment witnesses across `2m - n ≡ 0, 1, 2 (mod 3)` and
    `11 ≤ n` for `\overline{F}` (`starChemicalGraph`, `subdividedStar6`, `subdividedStar7`,
    `doubleLeafTree11`).
  - Strict-inequality witnesses confirming non-vacuity of every parameter regime and strict
    inequality off `IsExtremalChemicalDegreeSet` (`pathGraph 5`, `pathGraph 11`).
-/

public section

namespace Papers.arxiv_2207_00353

open SimpleGraph
open scoped Finset

section Helpers

private lemma extremal_equalities_of_isExtremal {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 5 ≤ Fintype.card V) (hconn : G.Connected)
    (hmax : G.maxDegree ≤ 4) (hext : IsExtremalChemicalDegreeSet G) :
    (∀ f : ℕ → ℝ, xiOne f < 0 → xiTwo f < 0 → 2 * xiTwo f < xiOne f → xiOne f < xiTwo f / 2 →
        G.vertexDegreeFunctionIndex f = chemicalBound (Fintype.card V) #G.edgeFinset f) ∧
      (∀ f : ℕ → ℝ, 0 < xiOne f → 0 < xiTwo f → xiTwo f / 2 < xiOne f → xiOne f < 2 * xiTwo f →
        G.vertexDegreeFunctionIndex f = chemicalBound (Fintype.card V) #G.edgeFinset f) ∧
      (∀ f : ℕ → ℝ, xiOne f < 0 → xiTwo f < 0 → 2 * xiTwo f < xiOne f → xiOne f < xiTwo f / 2 →
        G.vertexDegreeSumIndex f + G.vertexDegreeCoindex f =
          ((Fintype.card V : ℝ) - 1) * chemicalBound (Fintype.card V) #G.edgeFinset f) ∧
      (∀ f : ℕ → ℝ, 0 < xiOne f → 0 < xiTwo f → xiTwo f / 2 < xiOne f → xiOne f < 2 * xiTwo f →
        G.vertexDegreeSumIndex f + G.vertexDegreeCoindex f =
          ((Fintype.card V : ℝ) - 1) * chemicalBound (Fintype.card V) #G.edgeFinset f) ∧
      (∀ α : ℝ, 1 < α ∨ α < 0 →
        G.genZerothOrderRandicIndex α = randicChemicalBound (Fintype.card V) #G.edgeFinset α) ∧
      (∀ α : ℝ, 0 < α → α < 1 →
        G.genZerothOrderRandicIndex α = randicChemicalBound (Fintype.card V) #G.edgeFinset α) ∧
      (∀ a : ℝ, (0 < a ∧ a < 1 / 3) ∨ 1 < a →
        G.variableSumExdegIndex a = exdegChemicalBound (Fintype.card V) #G.edgeFinset a) ∧
      (∀ a : ℝ, 1 / 2 < a → a < 1 →
        G.variableSumExdegIndex a = exdegChemicalBound (Fintype.card V) #G.edgeFinset a) ∧
      (∀ a : ℝ, lodegThreshold < a →
        G.variableSumLodegIndex a = lodegChemicalBound (Fintype.card V) #G.edgeFinset a) ∧
      (∀ a : ℝ, a < 0 →
        G.genMulFirstZagrebIndex a =
          mulFirstZagrebChemicalBound (Fintype.card V) #G.edgeFinset a) ∧
      (∀ a : ℝ, 0 < a →
        G.genMulFirstZagrebIndex a =
          mulFirstZagrebChemicalBound (Fintype.card V) #G.edgeFinset a) ∧
      (∀ a : ℝ, a < 0 →
        G.genMulSecondZagrebIndex a =
          mulSecondZagrebChemicalBound (Fintype.card V) #G.edgeFinset a) ∧
      (∀ a : ℝ, 0 < a →
        G.genMulSecondZagrebIndex a =
          mulSecondZagrebChemicalBound (Fintype.card V) #G.edgeFinset a) :=
  ⟨fun f h1 h2 hl hr ↦
      (vertexDegreeFunctionIndex_le_chemicalBound G hn hconn hmax f h1 h2 hl hr).2.mpr hext,
   fun f h1 h2 hl hr ↦
      (chemicalBound_le_vertexDegreeFunctionIndex G hn hconn hmax f h1 h2 hl hr).2.mpr hext,
   fun f h1 h2 hl hr ↦
      (vertexDegreeSumIndex_add_coindex_le G hn hconn hmax f h1 h2 hl hr).2.mpr hext,
   fun f h1 h2 hl hr ↦
      (le_vertexDegreeSumIndex_add_coindex G hn hconn hmax f h1 h2 hl hr).2.mpr hext,
   fun _ hα ↦
      (genZerothOrderRandicIndex_le_randicChemicalBound G hn hconn hmax hα).2.mpr hext,
   fun _ h0 h1 ↦
      (randicChemicalBound_le_genZerothOrderRandicIndex G hn hconn hmax h0 h1).2.mpr hext,
   fun _ ha ↦
      (variableSumExdegIndex_le_exdegChemicalBound G hn hconn hmax ha).2.mpr hext,
   fun _ h0 h1 ↦
      (exdegChemicalBound_le_variableSumExdegIndex G hn hconn hmax h0 h1).2.mpr hext,
   fun _ ha ↦
      (variableSumLodegIndex_le_lodegChemicalBound G hn hconn hmax ha).2.mpr hext,
   fun _ ha ↦
      (genMulFirstZagrebIndex_le_mulFirstZagrebChemicalBound G hn hconn hmax ha).2.mpr hext,
   fun _ ha ↦
      (mulFirstZagrebChemicalBound_le_genMulFirstZagrebIndex G hn hconn hmax ha).2.mpr hext,
   fun _ ha ↦
      (mulSecondZagrebChemicalBound_le_genMulSecondZagrebIndex G hn hconn hmax ha).2.mpr hext,
   fun _ ha ↦
      (genMulSecondZagrebIndex_le_mulSecondZagrebChemicalBound G hn hconn hmax ha).2.mpr hext⟩

private lemma strict_inequalities_of_not_isExtremal {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 5 ≤ Fintype.card V) (hconn : G.Connected)
    (hmax : G.maxDegree ≤ 4) (hne : ¬ IsExtremalChemicalDegreeSet G) :
    (∀ f : ℕ → ℝ, xiOne f < 0 → xiTwo f < 0 → 2 * xiTwo f < xiOne f → xiOne f < xiTwo f / 2 →
        G.vertexDegreeFunctionIndex f < chemicalBound (Fintype.card V) #G.edgeFinset f) ∧
      (∀ f : ℕ → ℝ, 0 < xiOne f → 0 < xiTwo f → xiTwo f / 2 < xiOne f → xiOne f < 2 * xiTwo f →
        chemicalBound (Fintype.card V) #G.edgeFinset f < G.vertexDegreeFunctionIndex f) ∧
      (∀ f : ℕ → ℝ, xiOne f < 0 → xiTwo f < 0 → 2 * xiTwo f < xiOne f → xiOne f < xiTwo f / 2 →
        G.vertexDegreeSumIndex f + G.vertexDegreeCoindex f <
          ((Fintype.card V : ℝ) - 1) * chemicalBound (Fintype.card V) #G.edgeFinset f) ∧
      (∀ f : ℕ → ℝ, 0 < xiOne f → 0 < xiTwo f → xiTwo f / 2 < xiOne f → xiOne f < 2 * xiTwo f →
        ((Fintype.card V : ℝ) - 1) * chemicalBound (Fintype.card V) #G.edgeFinset f <
          G.vertexDegreeSumIndex f + G.vertexDegreeCoindex f) ∧
      (∀ α : ℝ, 1 < α ∨ α < 0 →
        G.genZerothOrderRandicIndex α < randicChemicalBound (Fintype.card V) #G.edgeFinset α) ∧
      (∀ α : ℝ, 0 < α → α < 1 →
        randicChemicalBound (Fintype.card V) #G.edgeFinset α < G.genZerothOrderRandicIndex α) ∧
      (∀ a : ℝ, (0 < a ∧ a < 1 / 3) ∨ 1 < a →
        G.variableSumExdegIndex a < exdegChemicalBound (Fintype.card V) #G.edgeFinset a) ∧
      (∀ a : ℝ, 1 / 2 < a → a < 1 →
        exdegChemicalBound (Fintype.card V) #G.edgeFinset a < G.variableSumExdegIndex a) ∧
      (∀ a : ℝ, lodegThreshold < a →
        G.variableSumLodegIndex a < lodegChemicalBound (Fintype.card V) #G.edgeFinset a) ∧
      (∀ a : ℝ, a < 0 →
        G.genMulFirstZagrebIndex a <
          mulFirstZagrebChemicalBound (Fintype.card V) #G.edgeFinset a) ∧
      (∀ a : ℝ, 0 < a →
        mulFirstZagrebChemicalBound (Fintype.card V) #G.edgeFinset a <
          G.genMulFirstZagrebIndex a) ∧
      (∀ a : ℝ, a < 0 →
        mulSecondZagrebChemicalBound (Fintype.card V) #G.edgeFinset a <
          G.genMulSecondZagrebIndex a) ∧
      (∀ a : ℝ, 0 < a →
        G.genMulSecondZagrebIndex a <
          mulSecondZagrebChemicalBound (Fintype.card V) #G.edgeFinset a) :=
  ⟨fun f h1 h2 hl hr ↦
      let h := vertexDegreeFunctionIndex_le_chemicalBound G hn hconn hmax f h1 h2 hl hr
      lt_of_le_of_ne h.1 (mt h.2.mp hne),
   fun f h1 h2 hl hr ↦
      let h := chemicalBound_le_vertexDegreeFunctionIndex G hn hconn hmax f h1 h2 hl hr
      lt_of_le_of_ne h.1 (Ne.symm (mt h.2.mp hne)),
   fun f h1 h2 hl hr ↦
      let h := vertexDegreeSumIndex_add_coindex_le G hn hconn hmax f h1 h2 hl hr
      lt_of_le_of_ne h.1 (mt h.2.mp hne),
   fun f h1 h2 hl hr ↦
      let h := le_vertexDegreeSumIndex_add_coindex G hn hconn hmax f h1 h2 hl hr
      lt_of_le_of_ne h.1 (Ne.symm (mt h.2.mp hne)),
   fun _ hα ↦
      let h := genZerothOrderRandicIndex_le_randicChemicalBound G hn hconn hmax hα
      lt_of_le_of_ne h.1 (mt h.2.mp hne),
   fun _ h0 h1 ↦
      let h := randicChemicalBound_le_genZerothOrderRandicIndex G hn hconn hmax h0 h1
      lt_of_le_of_ne h.1 (Ne.symm (mt h.2.mp hne)),
   fun _ ha ↦
      let h := variableSumExdegIndex_le_exdegChemicalBound G hn hconn hmax ha
      lt_of_le_of_ne h.1 (mt h.2.mp hne),
   fun _ h0 h1 ↦
      let h := exdegChemicalBound_le_variableSumExdegIndex G hn hconn hmax h0 h1
      lt_of_le_of_ne h.1 (Ne.symm (mt h.2.mp hne)),
   fun _ ha ↦
      let h := variableSumLodegIndex_le_lodegChemicalBound G hn hconn hmax ha
      lt_of_le_of_ne h.1 (mt h.2.mp hne),
   fun _ ha ↦
      let h := genMulFirstZagrebIndex_le_mulFirstZagrebChemicalBound G hn hconn hmax ha
      lt_of_le_of_ne h.1 (mt h.2.mp hne),
   fun _ ha ↦
      let h := mulFirstZagrebChemicalBound_le_genMulFirstZagrebIndex G hn hconn hmax ha
      lt_of_le_of_ne h.1 (Ne.symm (mt h.2.mp hne)),
   fun _ ha ↦
      let h := mulSecondZagrebChemicalBound_le_genMulSecondZagrebIndex G hn hconn hmax ha
      lt_of_le_of_ne h.1 (Ne.symm (mt h.2.mp hne)),
   fun _ ha ↦
      let h := genMulSecondZagrebIndex_le_mulSecondZagrebChemicalBound G hn hconn hmax ha
      lt_of_le_of_ne h.1 (mt h.2.mp hne)⟩

end Helpers

/-! ### Joint Positive Non-Vacuity and Strict-Inequality Witnesses -/

section NonVacuityWitnesses

/-- Joint positive witness on `starChemicalGraph` (`2m - n ≡ 0 (mod 3)`, `degreeSet = {1, 4}`,
`1 ∈ degreeSet`) achieving equality across all general `n ≥ 5` bounds. -/
theorem starChemicalGraph_positive_witness :
    5 ≤ Fintype.card (Fin 5) ∧ starChemicalGraph.Connected ∧ starChemicalGraph.maxDegree ≤ 4 ∧
      #starChemicalGraph.edgeFinset = 4 ∧
      (2 * (#starChemicalGraph.edgeFinset : ℤ) - (Fintype.card (Fin 5) : ℤ)) % 3 = 0 ∧
      starChemicalGraph.degreeSet = {1, 4} ∧ 1 ∈ starChemicalGraph.degreeSet ∧
      IsExtremalChemicalDegreeSet starChemicalGraph ∧
      (∀ f : ℕ → ℝ, xiOne f < 0 → xiTwo f < 0 → 2 * xiTwo f < xiOne f → xiOne f < xiTwo f / 2 →
        starChemicalGraph.vertexDegreeFunctionIndex f =
          chemicalBound (Fintype.card (Fin 5)) #starChemicalGraph.edgeFinset f) ∧
      (∀ f : ℕ → ℝ, 0 < xiOne f → 0 < xiTwo f → xiTwo f / 2 < xiOne f → xiOne f < 2 * xiTwo f →
        starChemicalGraph.vertexDegreeFunctionIndex f =
          chemicalBound (Fintype.card (Fin 5)) #starChemicalGraph.edgeFinset f) ∧
      (∀ f : ℕ → ℝ, xiOne f < 0 → xiTwo f < 0 → 2 * xiTwo f < xiOne f → xiOne f < xiTwo f / 2 →
        starChemicalGraph.vertexDegreeSumIndex f + starChemicalGraph.vertexDegreeCoindex f =
          ((Fintype.card (Fin 5) : ℝ) - 1) *
            chemicalBound (Fintype.card (Fin 5)) #starChemicalGraph.edgeFinset f) ∧
      (∀ f : ℕ → ℝ, 0 < xiOne f → 0 < xiTwo f → xiTwo f / 2 < xiOne f → xiOne f < 2 * xiTwo f →
        starChemicalGraph.vertexDegreeSumIndex f + starChemicalGraph.vertexDegreeCoindex f =
          ((Fintype.card (Fin 5) : ℝ) - 1) *
            chemicalBound (Fintype.card (Fin 5)) #starChemicalGraph.edgeFinset f) ∧
      (∀ α : ℝ, 1 < α ∨ α < 0 →
        starChemicalGraph.genZerothOrderRandicIndex α =
          randicChemicalBound (Fintype.card (Fin 5)) #starChemicalGraph.edgeFinset α) ∧
      (∀ α : ℝ, 0 < α → α < 1 →
        starChemicalGraph.genZerothOrderRandicIndex α =
          randicChemicalBound (Fintype.card (Fin 5)) #starChemicalGraph.edgeFinset α) ∧
      (∀ a : ℝ, (0 < a ∧ a < 1 / 3) ∨ 1 < a →
        starChemicalGraph.variableSumExdegIndex a =
          exdegChemicalBound (Fintype.card (Fin 5)) #starChemicalGraph.edgeFinset a) ∧
      (∀ a : ℝ, 1 / 2 < a → a < 1 →
        starChemicalGraph.variableSumExdegIndex a =
          exdegChemicalBound (Fintype.card (Fin 5)) #starChemicalGraph.edgeFinset a) ∧
      (∀ a : ℝ, lodegThreshold < a →
        starChemicalGraph.variableSumLodegIndex a =
          lodegChemicalBound (Fintype.card (Fin 5)) #starChemicalGraph.edgeFinset a) ∧
      (∀ a : ℝ, a < 0 →
        starChemicalGraph.genMulFirstZagrebIndex a =
          mulFirstZagrebChemicalBound (Fintype.card (Fin 5)) #starChemicalGraph.edgeFinset a) ∧
      (∀ a : ℝ, 0 < a →
        starChemicalGraph.genMulFirstZagrebIndex a =
          mulFirstZagrebChemicalBound (Fintype.card (Fin 5)) #starChemicalGraph.edgeFinset a) ∧
      (∀ a : ℝ, a < 0 →
        starChemicalGraph.genMulSecondZagrebIndex a =
          mulSecondZagrebChemicalBound (Fintype.card (Fin 5)) #starChemicalGraph.edgeFinset a) ∧
      (∀ a : ℝ, 0 < a →
        starChemicalGraph.genMulSecondZagrebIndex a =
          mulSecondZagrebChemicalBound (Fintype.card (Fin 5)) #starChemicalGraph.edgeFinset a) := by
  obtain ⟨h5, hconn, hmax, hedge, hmod, hdegSet, hext⟩ := starChemicalGraph_invariants
  have h1mem : 1 ∈ starChemicalGraph.degreeSet := by
    rw [hdegSet]
    decide
  exact ⟨by omega, hconn, hmax, hedge, hmod, hdegSet, h1mem, hext,
    extremal_equalities_of_isExtremal _ (by omega) hconn hmax hext⟩

/-- Joint positive witness on `subdividedStar6` (`2m - n ≡ 1 (mod 3)`, `degreeSet = {1, 2, 4}`,
`degreeCount 2 = 1`, `1 ∈ degreeSet`) achieving equality across all general `n ≥ 5` bounds. -/
theorem subdividedStar6_positive_witness :
    5 ≤ Fintype.card (Fin 6) ∧ subdividedStar6.Connected ∧ subdividedStar6.maxDegree ≤ 4 ∧
      #subdividedStar6.edgeFinset = 5 ∧
      (2 * (#subdividedStar6.edgeFinset : ℤ) - (Fintype.card (Fin 6) : ℤ)) % 3 = 1 ∧
      subdividedStar6.degreeSet = {1, 2, 4} ∧ subdividedStar6.degreeCount 2 = 1 ∧
      1 ∈ subdividedStar6.degreeSet ∧ IsExtremalChemicalDegreeSet subdividedStar6 ∧
      (∀ f : ℕ → ℝ, xiOne f < 0 → xiTwo f < 0 → 2 * xiTwo f < xiOne f → xiOne f < xiTwo f / 2 →
        subdividedStar6.vertexDegreeFunctionIndex f =
          chemicalBound (Fintype.card (Fin 6)) #subdividedStar6.edgeFinset f) ∧
      (∀ f : ℕ → ℝ, 0 < xiOne f → 0 < xiTwo f → xiTwo f / 2 < xiOne f → xiOne f < 2 * xiTwo f →
        subdividedStar6.vertexDegreeFunctionIndex f =
          chemicalBound (Fintype.card (Fin 6)) #subdividedStar6.edgeFinset f) ∧
      (∀ f : ℕ → ℝ, xiOne f < 0 → xiTwo f < 0 → 2 * xiTwo f < xiOne f → xiOne f < xiTwo f / 2 →
        subdividedStar6.vertexDegreeSumIndex f + subdividedStar6.vertexDegreeCoindex f =
          ((Fintype.card (Fin 6) : ℝ) - 1) *
            chemicalBound (Fintype.card (Fin 6)) #subdividedStar6.edgeFinset f) ∧
      (∀ f : ℕ → ℝ, 0 < xiOne f → 0 < xiTwo f → xiTwo f / 2 < xiOne f → xiOne f < 2 * xiTwo f →
        subdividedStar6.vertexDegreeSumIndex f + subdividedStar6.vertexDegreeCoindex f =
          ((Fintype.card (Fin 6) : ℝ) - 1) *
            chemicalBound (Fintype.card (Fin 6)) #subdividedStar6.edgeFinset f) ∧
      (∀ α : ℝ, 1 < α ∨ α < 0 →
        subdividedStar6.genZerothOrderRandicIndex α =
          randicChemicalBound (Fintype.card (Fin 6)) #subdividedStar6.edgeFinset α) ∧
      (∀ α : ℝ, 0 < α → α < 1 →
        subdividedStar6.genZerothOrderRandicIndex α =
          randicChemicalBound (Fintype.card (Fin 6)) #subdividedStar6.edgeFinset α) ∧
      (∀ a : ℝ, (0 < a ∧ a < 1 / 3) ∨ 1 < a →
        subdividedStar6.variableSumExdegIndex a =
          exdegChemicalBound (Fintype.card (Fin 6)) #subdividedStar6.edgeFinset a) ∧
      (∀ a : ℝ, 1 / 2 < a → a < 1 →
        subdividedStar6.variableSumExdegIndex a =
          exdegChemicalBound (Fintype.card (Fin 6)) #subdividedStar6.edgeFinset a) ∧
      (∀ a : ℝ, lodegThreshold < a →
        subdividedStar6.variableSumLodegIndex a =
          lodegChemicalBound (Fintype.card (Fin 6)) #subdividedStar6.edgeFinset a) ∧
      (∀ a : ℝ, a < 0 →
        subdividedStar6.genMulFirstZagrebIndex a =
          mulFirstZagrebChemicalBound (Fintype.card (Fin 6)) #subdividedStar6.edgeFinset a) ∧
      (∀ a : ℝ, 0 < a →
        subdividedStar6.genMulFirstZagrebIndex a =
          mulFirstZagrebChemicalBound (Fintype.card (Fin 6)) #subdividedStar6.edgeFinset a) ∧
      (∀ a : ℝ, a < 0 →
        subdividedStar6.genMulSecondZagrebIndex a =
          mulSecondZagrebChemicalBound (Fintype.card (Fin 6)) #subdividedStar6.edgeFinset a) ∧
      (∀ a : ℝ, 0 < a →
        subdividedStar6.genMulSecondZagrebIndex a =
          mulSecondZagrebChemicalBound (Fintype.card (Fin 6)) #subdividedStar6.edgeFinset a) := by
  obtain ⟨hn, hconn, hmax, hedge, hmod, hdegSet, hcnt2, hext⟩ := subdividedStar6_invariants
  have h1mem : 1 ∈ subdividedStar6.degreeSet := by
    rw [hdegSet]
    decide
  exact ⟨hn, hconn, hmax, hedge, hmod, hdegSet, hcnt2, h1mem, hext,
    extremal_equalities_of_isExtremal _ hn hconn hmax hext⟩

/-- Joint positive witness on `subdividedStar7` (`2m - n ≡ 2 (mod 3)`, `degreeSet = {1, 3, 4}`,
`degreeCount 3 = 1`, `1 ∈ degreeSet`) achieving equality across all general `n ≥ 5` bounds. -/
theorem subdividedStar7_positive_witness :
    5 ≤ Fintype.card (Fin 7) ∧ subdividedStar7.Connected ∧ subdividedStar7.maxDegree ≤ 4 ∧
      #subdividedStar7.edgeFinset = 6 ∧
      (2 * (#subdividedStar7.edgeFinset : ℤ) - (Fintype.card (Fin 7) : ℤ)) % 3 = 2 ∧
      subdividedStar7.degreeSet = {1, 3, 4} ∧ subdividedStar7.degreeCount 3 = 1 ∧
      1 ∈ subdividedStar7.degreeSet ∧ IsExtremalChemicalDegreeSet subdividedStar7 ∧
      (∀ f : ℕ → ℝ, xiOne f < 0 → xiTwo f < 0 → 2 * xiTwo f < xiOne f → xiOne f < xiTwo f / 2 →
        subdividedStar7.vertexDegreeFunctionIndex f =
          chemicalBound (Fintype.card (Fin 7)) #subdividedStar7.edgeFinset f) ∧
      (∀ f : ℕ → ℝ, 0 < xiOne f → 0 < xiTwo f → xiTwo f / 2 < xiOne f → xiOne f < 2 * xiTwo f →
        subdividedStar7.vertexDegreeFunctionIndex f =
          chemicalBound (Fintype.card (Fin 7)) #subdividedStar7.edgeFinset f) ∧
      (∀ f : ℕ → ℝ, xiOne f < 0 → xiTwo f < 0 → 2 * xiTwo f < xiOne f → xiOne f < xiTwo f / 2 →
        subdividedStar7.vertexDegreeSumIndex f + subdividedStar7.vertexDegreeCoindex f =
          ((Fintype.card (Fin 7) : ℝ) - 1) *
            chemicalBound (Fintype.card (Fin 7)) #subdividedStar7.edgeFinset f) ∧
      (∀ f : ℕ → ℝ, 0 < xiOne f → 0 < xiTwo f → xiTwo f / 2 < xiOne f → xiOne f < 2 * xiTwo f →
        subdividedStar7.vertexDegreeSumIndex f + subdividedStar7.vertexDegreeCoindex f =
          ((Fintype.card (Fin 7) : ℝ) - 1) *
            chemicalBound (Fintype.card (Fin 7)) #subdividedStar7.edgeFinset f) ∧
      (∀ α : ℝ, 1 < α ∨ α < 0 →
        subdividedStar7.genZerothOrderRandicIndex α =
          randicChemicalBound (Fintype.card (Fin 7)) #subdividedStar7.edgeFinset α) ∧
      (∀ α : ℝ, 0 < α → α < 1 →
        subdividedStar7.genZerothOrderRandicIndex α =
          randicChemicalBound (Fintype.card (Fin 7)) #subdividedStar7.edgeFinset α) ∧
      (∀ a : ℝ, (0 < a ∧ a < 1 / 3) ∨ 1 < a →
        subdividedStar7.variableSumExdegIndex a =
          exdegChemicalBound (Fintype.card (Fin 7)) #subdividedStar7.edgeFinset a) ∧
      (∀ a : ℝ, 1 / 2 < a → a < 1 →
        subdividedStar7.variableSumExdegIndex a =
          exdegChemicalBound (Fintype.card (Fin 7)) #subdividedStar7.edgeFinset a) ∧
      (∀ a : ℝ, lodegThreshold < a →
        subdividedStar7.variableSumLodegIndex a =
          lodegChemicalBound (Fintype.card (Fin 7)) #subdividedStar7.edgeFinset a) ∧
      (∀ a : ℝ, a < 0 →
        subdividedStar7.genMulFirstZagrebIndex a =
          mulFirstZagrebChemicalBound (Fintype.card (Fin 7)) #subdividedStar7.edgeFinset a) ∧
      (∀ a : ℝ, 0 < a →
        subdividedStar7.genMulFirstZagrebIndex a =
          mulFirstZagrebChemicalBound (Fintype.card (Fin 7)) #subdividedStar7.edgeFinset a) ∧
      (∀ a : ℝ, a < 0 →
        subdividedStar7.genMulSecondZagrebIndex a =
          mulSecondZagrebChemicalBound (Fintype.card (Fin 7)) #subdividedStar7.edgeFinset a) ∧
      (∀ a : ℝ, 0 < a →
        subdividedStar7.genMulSecondZagrebIndex a =
          mulSecondZagrebChemicalBound (Fintype.card (Fin 7)) #subdividedStar7.edgeFinset a) := by
  obtain ⟨hn, hconn, hmax, hedge, hmod, hdegSet, hcnt3, hext⟩ := subdividedStar7_invariants
  have h1mem : 1 ∈ subdividedStar7.degreeSet := by
    rw [hdegSet]
    decide
  exact ⟨hn, hconn, hmax, hedge, hmod, hdegSet, hcnt3, h1mem, hext,
    extremal_equalities_of_isExtremal _ hn hconn hmax hext⟩

/-- Joint positive witness on `doubleLeafTree11` (`n = 11 ≥ 11`, `m = 10`, `2m - n ≡ 0 (mod 3)`,
`degreeSet = {1, 4}`, `1 ∈ degreeSet`) achieving equality `360` for `\overline{F}`. -/
theorem doubleLeafTree11_positive_witness :
    11 ≤ Fintype.card (Fin 11) ∧ doubleLeafTree11.Connected ∧ doubleLeafTree11.maxDegree ≤ 4 ∧
      #doubleLeafTree11.edgeFinset = 10 ∧
      (2 * (#doubleLeafTree11.edgeFinset : ℤ) - (Fintype.card (Fin 11) : ℤ)) % 3 = 0 ∧
      doubleLeafTree11.degreeSet = {1, 4} ∧ 1 ∈ doubleLeafTree11.degreeSet ∧
      IsExtremalChemicalDegreeSet doubleLeafTree11 ∧
      doubleLeafTree11.forgottenCoindex = forgottenChemicalBound 11 10 ∧
      doubleLeafTree11.forgottenCoindex = 360 := by
  obtain ⟨hn, hconn, hmax, hedge, hmod, hdegSet, hext⟩ := doubleLeafTree11_invariants
  have h1mem : 1 ∈ doubleLeafTree11.degreeSet := by
    rw [hdegSet]
    decide
  have heq :=
    (forgottenCoindex_le_forgottenChemicalBound doubleLeafTree11 hn hconn hmax).2.mpr hext
  rw [Fintype.card_fin, hedge] at heq
  have hval : doubleLeafTree11.forgottenCoindex = 360 := by
    rw [forgottenCoindex_eq_natCast _ doubleLeafTree11_degree_eq,
      show ∑ v : Fin 11,
        (Fintype.card (Fin 11) - 1 - if v.val ≤ 2 then 4 else 1) *
          (if v.val ≤ 2 then 4 else 1) ^ 2 = 360 by decide]
    norm_num
  exact ⟨hn, hconn, hmax, hedge, hmod, hdegSet, h1mem, hext, heq, hval⟩

private lemma pathGraph_five_degree_eq :
    ∀ v : Fin 5, (pathGraph 5).degree v = if v.val = 0 ∨ v.val = 4 then 1 else 2 := by
  decide

private lemma pathGraph_five_not_isExtremal :
    (pathGraph 5).Connected ∧ (pathGraph 5).maxDegree ≤ 4 ∧
      2 ≤ (pathGraph 5).degreeCount 2 + (pathGraph 5).degreeCount 3 ∧
      ¬ IsExtremalChemicalDegreeSet (pathGraph 5) := by
  have hconn : (pathGraph 5).Connected := connected_pathGraph_add_one 4
  have hmax : (pathGraph 5).maxDegree ≤ 4 :=
    ((pathGraph 5).maxDegree_le_iff_forall_degree_le 4).mpr fun v ↦ by
      rw [pathGraph_five_degree_eq]
      split_ifs <;> omega
  have hcnt2 : (pathGraph 5).degreeCount 2 = 3 :=
    degreeCount_eq_of_degree_eq (pathGraph 5) pathGraph_five_degree_eq (by decide)
  have h23 : 2 ≤ (pathGraph 5).degreeCount 2 + (pathGraph 5).degreeCount 3 := by omega
  have hne : ¬ IsExtremalChemicalDegreeSet (pathGraph 5) := by
    rw [isExtremalChemicalDegreeSet_iff_degreeCount (pathGraph 5) (by decide) hconn hmax]
    omega
  exact ⟨hconn, hmax, h23, hne⟩

/-- Strict-inequality witness on `pathGraph 5` covering every general `n ≥ 5` bound and
corollary across all parameter regimes. -/
theorem pathGraph_five_strict_witness :
    (pathGraph 5).Connected ∧ (pathGraph 5).maxDegree ≤ 4 ∧
      2 ≤ (pathGraph 5).degreeCount 2 + (pathGraph 5).degreeCount 3 ∧
      ¬ IsExtremalChemicalDegreeSet (pathGraph 5) ∧
      (∀ f : ℕ → ℝ, xiOne f < 0 → xiTwo f < 0 → 2 * xiTwo f < xiOne f → xiOne f < xiTwo f / 2 →
        (pathGraph 5).vertexDegreeFunctionIndex f <
          chemicalBound (Fintype.card (Fin 5)) #(pathGraph 5).edgeFinset f) ∧
      (∀ f : ℕ → ℝ, 0 < xiOne f → 0 < xiTwo f → xiTwo f / 2 < xiOne f → xiOne f < 2 * xiTwo f →
        chemicalBound (Fintype.card (Fin 5)) #(pathGraph 5).edgeFinset f <
          (pathGraph 5).vertexDegreeFunctionIndex f) ∧
      (∀ f : ℕ → ℝ, xiOne f < 0 → xiTwo f < 0 → 2 * xiTwo f < xiOne f → xiOne f < xiTwo f / 2 →
        (pathGraph 5).vertexDegreeSumIndex f + (pathGraph 5).vertexDegreeCoindex f <
          ((Fintype.card (Fin 5) : ℝ) - 1) *
            chemicalBound (Fintype.card (Fin 5)) #(pathGraph 5).edgeFinset f) ∧
      (∀ f : ℕ → ℝ, 0 < xiOne f → 0 < xiTwo f → xiTwo f / 2 < xiOne f → xiOne f < 2 * xiTwo f →
        ((Fintype.card (Fin 5) : ℝ) - 1) *
            chemicalBound (Fintype.card (Fin 5)) #(pathGraph 5).edgeFinset f <
          (pathGraph 5).vertexDegreeSumIndex f + (pathGraph 5).vertexDegreeCoindex f) ∧
      (∀ α : ℝ, 1 < α ∨ α < 0 →
        (pathGraph 5).genZerothOrderRandicIndex α <
          randicChemicalBound (Fintype.card (Fin 5)) #(pathGraph 5).edgeFinset α) ∧
      (∀ α : ℝ, 0 < α → α < 1 →
        randicChemicalBound (Fintype.card (Fin 5)) #(pathGraph 5).edgeFinset α <
          (pathGraph 5).genZerothOrderRandicIndex α) ∧
      (∀ a : ℝ, (0 < a ∧ a < 1 / 3) ∨ 1 < a →
        (pathGraph 5).variableSumExdegIndex a <
          exdegChemicalBound (Fintype.card (Fin 5)) #(pathGraph 5).edgeFinset a) ∧
      (∀ a : ℝ, 1 / 2 < a → a < 1 →
        exdegChemicalBound (Fintype.card (Fin 5)) #(pathGraph 5).edgeFinset a <
          (pathGraph 5).variableSumExdegIndex a) ∧
      (∀ a : ℝ, lodegThreshold < a →
        (pathGraph 5).variableSumLodegIndex a <
          lodegChemicalBound (Fintype.card (Fin 5)) #(pathGraph 5).edgeFinset a) ∧
      (∀ a : ℝ, a < 0 →
        (pathGraph 5).genMulFirstZagrebIndex a <
          mulFirstZagrebChemicalBound (Fintype.card (Fin 5)) #(pathGraph 5).edgeFinset a) ∧
      (∀ a : ℝ, 0 < a →
        mulFirstZagrebChemicalBound (Fintype.card (Fin 5)) #(pathGraph 5).edgeFinset a <
          (pathGraph 5).genMulFirstZagrebIndex a) ∧
      (∀ a : ℝ, a < 0 →
        mulSecondZagrebChemicalBound (Fintype.card (Fin 5)) #(pathGraph 5).edgeFinset a <
          (pathGraph 5).genMulSecondZagrebIndex a) ∧
      (∀ a : ℝ, 0 < a →
        (pathGraph 5).genMulSecondZagrebIndex a <
          mulSecondZagrebChemicalBound (Fintype.card (Fin 5)) #(pathGraph 5).edgeFinset a) := by
  obtain ⟨hconn, hmax, h23, hne⟩ := pathGraph_five_not_isExtremal
  exact ⟨hconn, hmax, h23, hne,
    strict_inequalities_of_not_isExtremal _ (by decide) hconn hmax hne⟩

/-- Concrete parameter instantiations of the strict inequalities on `pathGraph 5`, confirming
non-vacuity of every parameter condition. -/
theorem pathGraph_five_strict_concrete :
    (pathGraph 5).vertexDegreeFunctionIndex (fun d ↦ (d : ℝ) ^ 2) <
        chemicalBound 5 4 (fun d ↦ (d : ℝ) ^ 2) ∧
      chemicalBound 5 4 (fun d ↦ -((d : ℝ) ^ 2)) <
        (pathGraph 5).vertexDegreeFunctionIndex (fun d ↦ -((d : ℝ) ^ 2)) ∧
      (pathGraph 5).vertexDegreeSumIndex (fun d ↦ (d : ℝ) ^ 2) +
          (pathGraph 5).vertexDegreeCoindex (fun d ↦ (d : ℝ) ^ 2) <
        4 * chemicalBound 5 4 (fun d ↦ (d : ℝ) ^ 2) ∧
      4 * chemicalBound 5 4 (fun d ↦ -((d : ℝ) ^ 2)) <
        (pathGraph 5).vertexDegreeSumIndex (fun d ↦ -((d : ℝ) ^ 2)) +
          (pathGraph 5).vertexDegreeCoindex (fun d ↦ -((d : ℝ) ^ 2)) ∧
      (pathGraph 5).genZerothOrderRandicIndex 2 < randicChemicalBound 5 4 2 ∧
      randicChemicalBound 5 4 (1 / 2) < (pathGraph 5).genZerothOrderRandicIndex (1 / 2) ∧
      (pathGraph 5).variableSumExdegIndex 2 < exdegChemicalBound 5 4 2 ∧
      exdegChemicalBound 5 4 (3 / 4) < (pathGraph 5).variableSumExdegIndex (3 / 4) ∧
      (pathGraph 5).variableSumLodegIndex 1 < lodegChemicalBound 5 4 1 ∧
      (pathGraph 5).genMulFirstZagrebIndex (-1) < mulFirstZagrebChemicalBound 5 4 (-1) ∧
      mulFirstZagrebChemicalBound 5 4 1 < (pathGraph 5).genMulFirstZagrebIndex 1 ∧
      mulSecondZagrebChemicalBound 5 4 (-1) < (pathGraph 5).genMulSecondZagrebIndex (-1) ∧
      (pathGraph 5).genMulSecondZagrebIndex 1 < mulSecondZagrebChemicalBound 5 4 1 := by
  obtain ⟨_, _, _, _, hHf1, hHf2, hTI1, hTI2, hR1, hR2, hE1, hE2, hL,
    hZ1n, hZ1p, hZ2n, hZ2p⟩ := pathGraph_five_strict_witness
  have h5 : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
  have h4 : ((5 : ℕ) : ℝ) - 1 = 4 := by norm_num
  have hedge : #(pathGraph 5).edgeFinset = 4 :=
    card_edgeFinset_eq_of_degree_eq (pathGraph 5) pathGraph_five_degree_eq (by decide)
  obtain ⟨hx1n, hx2n, hln, hrn⟩ := xi_neg_sq
  obtain ⟨hx1p, hx2p, hlp, hrp⟩ := xi_pos_neg_sq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hHf1 _ hx1n hx2n hln hrn; rwa [h5, hedge] at h
  · have h := hHf2 _ hx1p hx2p hlp hrp; rwa [h5, hedge] at h
  · have h := hTI1 _ hx1n hx2n hln hrn; rwa [h5, hedge, h4] at h
  · have h := hTI2 _ hx1p hx2p hlp hrp; rwa [h5, hedge, h4] at h
  · have h := hR1 2 (Or.inl (by norm_num)); rwa [h5, hedge] at h
  · have h := hR2 (1 / 2) (by norm_num) (by norm_num); rwa [h5, hedge] at h
  · have h := hE1 2 (Or.inr (by norm_num)); rwa [h5, hedge] at h
  · have h := hE2 (3 / 4) (by norm_num) (by norm_num); rwa [h5, hedge] at h
  · have h := hL 1 lodegThreshold_lt_one; rwa [h5, hedge] at h
  · have h := hZ1n (-1) (by norm_num); rwa [h5, hedge] at h
  · have h := hZ1p 1 (by norm_num); rwa [h5, hedge] at h
  · have h := hZ2n (-1) (by norm_num); rwa [h5, hedge] at h
  · have h := hZ2p 1 (by norm_num); rwa [h5, hedge] at h

private lemma pathGraph_eleven_degree_eq :
    ∀ v : Fin 11, (pathGraph 11).degree v = if v.val = 0 ∨ v.val = 10 then 1 else 2 := by
  decide

/-- Strict-inequality witness for `\overline{F}` on `pathGraph 11` (`n = 11 ≥ 11`, `m = 10`). -/
theorem pathGraph_eleven_forgotten_strict_witness :
    11 ≤ Fintype.card (Fin 11) ∧ (pathGraph 11).Connected ∧ (pathGraph 11).maxDegree ≤ 4 ∧
      2 ≤ (pathGraph 11).degreeCount 2 + (pathGraph 11).degreeCount 3 ∧
      ¬ IsExtremalChemicalDegreeSet (pathGraph 11) ∧
      (pathGraph 11).forgottenCoindex <
        forgottenChemicalBound (Fintype.card (Fin 11)) #(pathGraph 11).edgeFinset := by
  have hconn : (pathGraph 11).Connected := connected_pathGraph_add_one 10
  have hmax : (pathGraph 11).maxDegree ≤ 4 :=
    ((pathGraph 11).maxDegree_le_iff_forall_degree_le 4).mpr fun v ↦ by
      rw [pathGraph_eleven_degree_eq]
      split_ifs <;> omega
  have hcnt2 : (pathGraph 11).degreeCount 2 = 9 :=
    degreeCount_eq_of_degree_eq (pathGraph 11) pathGraph_eleven_degree_eq (by decide)
  have h23 : 2 ≤ (pathGraph 11).degreeCount 2 + (pathGraph 11).degreeCount 3 := by omega
  have hne : ¬ IsExtremalChemicalDegreeSet (pathGraph 11) := by
    rw [isExtremalChemicalDegreeSet_iff_degreeCount (pathGraph 11) (by decide) hconn hmax]
    omega
  have hbound := forgottenCoindex_le_forgottenChemicalBound (pathGraph 11) (by decide) hconn hmax
  exact ⟨by decide, hconn, hmax, h23, hne, lt_of_le_of_ne hbound.1 (mt hbound.2.mp hne)⟩

end NonVacuityWitnesses

end Papers.arxiv_2207_00353
