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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Errata Counterexamples and Literal-Statement Refutations (`arXiv:2207.00353`)

Standing-assumption-compliant counterexamples to the omitted `1 ∉ degreeSet` boundary equality
cases (`{4}` and `{2, 4}`) and to the prose label swap preceding Corollary 4 in `arXiv:2207.00353`,
together with explicit universal refutations of the literal published equality characterizations,
proved under standard Lean axioms.

## Main declarations

- Extremal equality aggregator:
  `Papers.arxiv_2207_00353.extremal_equalities_of_isExtremal`.
- Standing-assumption-compliant counterexamples:
  `Papers.arxiv_2207_00353.top_fin_five_errata_general`,
  `Papers.arxiv_2207_00353.top_fin_five_errata_concrete`,
  `Papers.arxiv_2207_00353.subdividedK5_errata_general`,
  `Papers.arxiv_2207_00353.subdividedK5_errata_concrete`,
  `Papers.arxiv_2207_00353.circulantFour11_errata_forgottenCoindex`,
  `Papers.arxiv_2207_00353.subdividedCirculant12_errata_forgottenCoindex`,
  `Papers.arxiv_2207_00353.pathGraph_three_log_genMulFirstZagrebIndex`,
  `Papers.arxiv_2207_00353.pathGraph_three_log_genMulSecondZagrebIndex`,
  `Papers.arxiv_2207_00353.pathGraph_three_zagreb_label_swap_ne`.
- Explicit refutations of the literal published equality characterizations:
  `Papers.arxiv_2207_00353.thm1_literal_equality_false_mod_zero`,
  `Papers.arxiv_2207_00353.thm1_literal_equality_false_mod_one`,
  `Papers.arxiv_2207_00353.forgottenCoindex_literal_equality_false_mod_zero`,
  `Papers.arxiv_2207_00353.forgottenCoindex_literal_equality_false_mod_one`.

## Source correspondence

- `main.tex` (Section 2):
  - Counterexamples and explicit refutations for the published `1 ∈ degreeSet` equality
    characterizations in Theorem 2, Theorem 3, and Corollaries 1–4
    (on `K₅`, `subdividedK5`, `circulantFour11`, and `subdividedCirculant12`).
  - Counterexample to the prose label swap between `\ln \Pi_{1,a}` and `\ln \Pi_{2,a}` at
    `main.tex:388` (on `pathGraph 3`).

## Formalization notes

- For `2m - n ≡ 0 (mod 3)` with `2m = 4n`, the `4`-regular graphs `K₅` (`n = 5`) and
  `circulantFour11` (`n = 11`) satisfy every standing hypothesis and achieve equality in the
  bounds, while `degreeSet = {4} ≠ {1, 4}`.
- For `2m - n ≡ 1 (mod 3)` with `2m = 4n - 2`, `subdividedK5` (`n = 6`) and
  `subdividedCirculant12` (`n = 12`) satisfy every standing hypothesis, have `degreeCount 2 = 1`,
  and achieve equality in the bounds, while `degreeSet = {2, 4} ≠ {1, 2, 4}`.
- At `main.tex:388`, the prose pairs `f(x) = \ln x^{ax}` with `\ln \Pi_{1,a}` and
  `f(x) = \ln x^a` with `\ln \Pi_{2,a}`; on `pathGraph 3`, `H_{d ↦ \ln d^d}` equals
  `\ln \Pi_{2,1}(P₃) = \ln 4 ≠ \ln 2 = \ln \Pi_{1,1}(P₃)`.
-/

public section

namespace Papers.arxiv_2207_00353

open SimpleGraph
open scoped Finset

section ExtremalAggregator

/-- Any connected chemical graph `G` with `5 ≤ |V|` and `IsExtremalChemicalDegreeSet G` attains
equality simultaneously across the general vertex-degree-function, sum-plus-coindex, Randić,
exdeg, lodeg, and multiplicative Zagreb bounds. -/
theorem extremal_equalities_of_isExtremal {V : Type*} [Fintype V] (G : SimpleGraph V)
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

end ExtremalAggregator

/-! ### Standing-Assumption-Compliant Errata Counterexamples -/

section ErrataCounterexamples

/-- Standing-assumption-compliant counterexample on `K₅`: equality holds across all general
vertex-degree-function, sum-plus-coindex, Randić, exdeg, lodeg, and multiplicative Zagreb bounds
with `2m - n ≡ 0 (mod 3)`, while `(⊤ : SimpleGraph (Fin 5)).degreeSet = {4} ≠ {1, 4}`. -/
theorem top_fin_five_errata_general :
    5 ≤ Fintype.card (Fin 5) ∧ (⊤ : SimpleGraph (Fin 5)).Connected ∧
      (⊤ : SimpleGraph (Fin 5)).maxDegree ≤ 4 ∧
      (2 * (#(⊤ : SimpleGraph (Fin 5)).edgeFinset : ℤ) - (Fintype.card (Fin 5) : ℤ)) % 3 = 0 ∧
      (⊤ : SimpleGraph (Fin 5)).degreeSet = {4} ∧
      (⊤ : SimpleGraph (Fin 5)).degreeSet ≠ {1, 4} ∧
      (∀ f : ℕ → ℝ, xiOne f < 0 → xiTwo f < 0 → 2 * xiTwo f < xiOne f → xiOne f < xiTwo f / 2 →
        (⊤ : SimpleGraph (Fin 5)).vertexDegreeFunctionIndex f =
          chemicalBound (Fintype.card (Fin 5)) #(⊤ : SimpleGraph (Fin 5)).edgeFinset f) ∧
      (∀ f : ℕ → ℝ, 0 < xiOne f → 0 < xiTwo f → xiTwo f / 2 < xiOne f → xiOne f < 2 * xiTwo f →
        (⊤ : SimpleGraph (Fin 5)).vertexDegreeFunctionIndex f =
          chemicalBound (Fintype.card (Fin 5)) #(⊤ : SimpleGraph (Fin 5)).edgeFinset f) ∧
      (∀ f : ℕ → ℝ, xiOne f < 0 → xiTwo f < 0 → 2 * xiTwo f < xiOne f → xiOne f < xiTwo f / 2 →
        (⊤ : SimpleGraph (Fin 5)).vertexDegreeSumIndex f +
            (⊤ : SimpleGraph (Fin 5)).vertexDegreeCoindex f =
          ((Fintype.card (Fin 5) : ℝ) - 1) *
            chemicalBound (Fintype.card (Fin 5)) #(⊤ : SimpleGraph (Fin 5)).edgeFinset f) ∧
      (∀ f : ℕ → ℝ, 0 < xiOne f → 0 < xiTwo f → xiTwo f / 2 < xiOne f → xiOne f < 2 * xiTwo f →
        (⊤ : SimpleGraph (Fin 5)).vertexDegreeSumIndex f +
            (⊤ : SimpleGraph (Fin 5)).vertexDegreeCoindex f =
          ((Fintype.card (Fin 5) : ℝ) - 1) *
            chemicalBound (Fintype.card (Fin 5)) #(⊤ : SimpleGraph (Fin 5)).edgeFinset f) ∧
      (∀ α : ℝ, 1 < α ∨ α < 0 →
        (⊤ : SimpleGraph (Fin 5)).genZerothOrderRandicIndex α =
          randicChemicalBound (Fintype.card (Fin 5)) #(⊤ : SimpleGraph (Fin 5)).edgeFinset α) ∧
      (∀ α : ℝ, 0 < α → α < 1 →
        (⊤ : SimpleGraph (Fin 5)).genZerothOrderRandicIndex α =
          randicChemicalBound (Fintype.card (Fin 5)) #(⊤ : SimpleGraph (Fin 5)).edgeFinset α) ∧
      (∀ a : ℝ, (0 < a ∧ a < 1 / 3) ∨ 1 < a →
        (⊤ : SimpleGraph (Fin 5)).variableSumExdegIndex a =
          exdegChemicalBound (Fintype.card (Fin 5)) #(⊤ : SimpleGraph (Fin 5)).edgeFinset a) ∧
      (∀ a : ℝ, 1 / 2 < a → a < 1 →
        (⊤ : SimpleGraph (Fin 5)).variableSumExdegIndex a =
          exdegChemicalBound (Fintype.card (Fin 5)) #(⊤ : SimpleGraph (Fin 5)).edgeFinset a) ∧
      (∀ a : ℝ, lodegThreshold < a →
        (⊤ : SimpleGraph (Fin 5)).variableSumLodegIndex a =
          lodegChemicalBound (Fintype.card (Fin 5)) #(⊤ : SimpleGraph (Fin 5)).edgeFinset a) ∧
      (∀ a : ℝ, a < 0 →
        (⊤ : SimpleGraph (Fin 5)).genMulFirstZagrebIndex a =
          mulFirstZagrebChemicalBound (Fintype.card (Fin 5))
            #(⊤ : SimpleGraph (Fin 5)).edgeFinset a) ∧
      (∀ a : ℝ, 0 < a →
        (⊤ : SimpleGraph (Fin 5)).genMulFirstZagrebIndex a =
          mulFirstZagrebChemicalBound (Fintype.card (Fin 5))
            #(⊤ : SimpleGraph (Fin 5)).edgeFinset a) ∧
      (∀ a : ℝ, a < 0 →
        (⊤ : SimpleGraph (Fin 5)).genMulSecondZagrebIndex a =
          mulSecondZagrebChemicalBound (Fintype.card (Fin 5))
            #(⊤ : SimpleGraph (Fin 5)).edgeFinset a) ∧
      (∀ a : ℝ, 0 < a →
        (⊤ : SimpleGraph (Fin 5)).genMulSecondZagrebIndex a =
          mulSecondZagrebChemicalBound (Fintype.card (Fin 5))
            #(⊤ : SimpleGraph (Fin 5)).edgeFinset a) := by
  obtain ⟨hn, hconn, hmax, _, hmod, hdegSet, hext, hne⟩ := top_fin_five_invariants
  exact ⟨hn, hconn, hmax, hmod, hdegSet, hne,
    extremal_equalities_of_isExtremal _ hn hconn hmax hext⟩

/-- Concrete parameter specializations of the `K₅` errata counterexample alongside
`(⊤ : SimpleGraph (Fin 5)).degreeSet ≠ {1, 4}`. -/
theorem top_fin_five_errata_concrete :
    (⊤ : SimpleGraph (Fin 5)).degreeSet ≠ {1, 4} ∧
      (⊤ : SimpleGraph (Fin 5)).vertexDegreeFunctionIndex (fun d ↦ (d : ℝ) ^ 2) =
        chemicalBound 5 10 (fun d ↦ (d : ℝ) ^ 2) ∧
      (⊤ : SimpleGraph (Fin 5)).vertexDegreeFunctionIndex (fun d ↦ -((d : ℝ) ^ 2)) =
        chemicalBound 5 10 (fun d ↦ -((d : ℝ) ^ 2)) ∧
      (⊤ : SimpleGraph (Fin 5)).vertexDegreeSumIndex (fun d ↦ (d : ℝ) ^ 2) +
          (⊤ : SimpleGraph (Fin 5)).vertexDegreeCoindex (fun d ↦ (d : ℝ) ^ 2) =
        4 * chemicalBound 5 10 (fun d ↦ (d : ℝ) ^ 2) ∧
      (⊤ : SimpleGraph (Fin 5)).vertexDegreeSumIndex (fun d ↦ -((d : ℝ) ^ 2)) +
          (⊤ : SimpleGraph (Fin 5)).vertexDegreeCoindex (fun d ↦ -((d : ℝ) ^ 2)) =
        4 * chemicalBound 5 10 (fun d ↦ -((d : ℝ) ^ 2)) ∧
      (⊤ : SimpleGraph (Fin 5)).genZerothOrderRandicIndex 2 = randicChemicalBound 5 10 2 ∧
      (⊤ : SimpleGraph (Fin 5)).genZerothOrderRandicIndex 2 = 80 ∧
      (⊤ : SimpleGraph (Fin 5)).genZerothOrderRandicIndex (1 / 2) =
        randicChemicalBound 5 10 (1 / 2) ∧
      (⊤ : SimpleGraph (Fin 5)).variableSumExdegIndex 2 = exdegChemicalBound 5 10 2 ∧
      (⊤ : SimpleGraph (Fin 5)).variableSumExdegIndex 2 = 320 ∧
      (⊤ : SimpleGraph (Fin 5)).variableSumExdegIndex (3 / 4) =
        exdegChemicalBound 5 10 (3 / 4) ∧
      (⊤ : SimpleGraph (Fin 5)).variableSumLodegIndex 1 = lodegChemicalBound 5 10 1 ∧
      (⊤ : SimpleGraph (Fin 5)).variableSumLodegIndex 1 = 20 * Real.log 4 ∧
      (⊤ : SimpleGraph (Fin 5)).genMulFirstZagrebIndex (-1) =
        mulFirstZagrebChemicalBound 5 10 (-1) ∧
      (⊤ : SimpleGraph (Fin 5)).genMulFirstZagrebIndex (-1) = 1 / 1024 ∧
      (⊤ : SimpleGraph (Fin 5)).genMulFirstZagrebIndex 1 =
        mulFirstZagrebChemicalBound 5 10 1 ∧
      (⊤ : SimpleGraph (Fin 5)).genMulFirstZagrebIndex 1 = 1024 ∧
      (⊤ : SimpleGraph (Fin 5)).genMulSecondZagrebIndex (-1) =
        mulSecondZagrebChemicalBound 5 10 (-1) ∧
      (⊤ : SimpleGraph (Fin 5)).genMulSecondZagrebIndex 1 =
        mulSecondZagrebChemicalBound 5 10 1 := by
  obtain ⟨hn, hconn, hmax, hedge, _, _, hext, hne⟩ := top_fin_five_invariants
  obtain ⟨hHf1, hHf2, hTI1, hTI2, hR1, hR2, hE1, hE2, hL, hZ1n, hZ1p, hZ2n, hZ2p⟩ :=
    extremal_equalities_of_isExtremal _ hn hconn hmax hext
  have h5 : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
  have h4 : ((5 : ℕ) : ℝ) - 1 = 4 := by norm_num
  have hdeg : ∀ v : Fin 5, (⊤ : SimpleGraph (Fin 5)).degree v = 4 := fun v ↦ by simp
  have hR2v : (⊤ : SimpleGraph (Fin 5)).genZerothOrderRandicIndex 2 = 80 := by
    rw [genZerothOrderRandicIndex_def, vertexDegreeFunctionIndex_of_regular _ hdeg]
    norm_num
  have hE2v : (⊤ : SimpleGraph (Fin 5)).variableSumExdegIndex 2 = 320 := by
    rw [variableSumExdegIndex_def, vertexDegreeFunctionIndex_of_regular _ hdeg]
    norm_num
  have hL1v : (⊤ : SimpleGraph (Fin 5)).variableSumLodegIndex 1 = 20 * Real.log 4 := by
    rw [variableSumLodegIndex_def, vertexDegreeFunctionIndex_of_regular _ hdeg]
    norm_num
    linarith
  have hZ1nv : (⊤ : SimpleGraph (Fin 5)).genMulFirstZagrebIndex (-1) = 1 / 1024 := by
    rw [genMulFirstZagrebIndex_def]
    simp [hdeg, Real.rpow_neg_one]
    norm_num
  have hZ1v : (⊤ : SimpleGraph (Fin 5)).genMulFirstZagrebIndex 1 = 1024 := by
    rw [genMulFirstZagrebIndex_def]
    simp [hdeg]
    norm_num
  obtain ⟨hx1n, hx2n, hln, hrn⟩ := xi_neg_sq
  obtain ⟨hx1p, hx2p, hlp, hrp⟩ := xi_pos_neg_sq
  refine ⟨hne, ?_, ?_, ?_, ?_, ?_, hR2v, ?_, ?_, hE2v, ?_, ?_, hL1v, ?_, hZ1nv, ?_, hZ1v, ?_, ?_⟩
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

/-- Standing-assumption-compliant counterexample on `subdividedK5`: equality holds across all
general `n ≥ 5` bounds with `2m - n ≡ 1 (mod 3)` and `degreeCount 2 = 1`, while
`subdividedK5.degreeSet = {2, 4} ≠ {1, 2, 4}`. -/
theorem subdividedK5_errata_general :
    5 ≤ Fintype.card (Fin 6) ∧ subdividedK5.Connected ∧ subdividedK5.maxDegree ≤ 4 ∧
      (2 * (#subdividedK5.edgeFinset : ℤ) - (Fintype.card (Fin 6) : ℤ)) % 3 = 1 ∧
      subdividedK5.degreeSet = {2, 4} ∧ subdividedK5.degreeCount 2 = 1 ∧
      subdividedK5.degreeSet ≠ {1, 2, 4} ∧
      (∀ f : ℕ → ℝ, xiOne f < 0 → xiTwo f < 0 → 2 * xiTwo f < xiOne f → xiOne f < xiTwo f / 2 →
        subdividedK5.vertexDegreeFunctionIndex f =
          chemicalBound (Fintype.card (Fin 6)) #subdividedK5.edgeFinset f) ∧
      (∀ f : ℕ → ℝ, 0 < xiOne f → 0 < xiTwo f → xiTwo f / 2 < xiOne f → xiOne f < 2 * xiTwo f →
        subdividedK5.vertexDegreeFunctionIndex f =
          chemicalBound (Fintype.card (Fin 6)) #subdividedK5.edgeFinset f) ∧
      (∀ f : ℕ → ℝ, xiOne f < 0 → xiTwo f < 0 → 2 * xiTwo f < xiOne f → xiOne f < xiTwo f / 2 →
        subdividedK5.vertexDegreeSumIndex f + subdividedK5.vertexDegreeCoindex f =
          ((Fintype.card (Fin 6) : ℝ) - 1) *
            chemicalBound (Fintype.card (Fin 6)) #subdividedK5.edgeFinset f) ∧
      (∀ f : ℕ → ℝ, 0 < xiOne f → 0 < xiTwo f → xiTwo f / 2 < xiOne f → xiOne f < 2 * xiTwo f →
        subdividedK5.vertexDegreeSumIndex f + subdividedK5.vertexDegreeCoindex f =
          ((Fintype.card (Fin 6) : ℝ) - 1) *
            chemicalBound (Fintype.card (Fin 6)) #subdividedK5.edgeFinset f) ∧
      (∀ α : ℝ, 1 < α ∨ α < 0 →
        subdividedK5.genZerothOrderRandicIndex α =
          randicChemicalBound (Fintype.card (Fin 6)) #subdividedK5.edgeFinset α) ∧
      (∀ α : ℝ, 0 < α → α < 1 →
        subdividedK5.genZerothOrderRandicIndex α =
          randicChemicalBound (Fintype.card (Fin 6)) #subdividedK5.edgeFinset α) ∧
      (∀ a : ℝ, (0 < a ∧ a < 1 / 3) ∨ 1 < a →
        subdividedK5.variableSumExdegIndex a =
          exdegChemicalBound (Fintype.card (Fin 6)) #subdividedK5.edgeFinset a) ∧
      (∀ a : ℝ, 1 / 2 < a → a < 1 →
        subdividedK5.variableSumExdegIndex a =
          exdegChemicalBound (Fintype.card (Fin 6)) #subdividedK5.edgeFinset a) ∧
      (∀ a : ℝ, lodegThreshold < a →
        subdividedK5.variableSumLodegIndex a =
          lodegChemicalBound (Fintype.card (Fin 6)) #subdividedK5.edgeFinset a) ∧
      (∀ a : ℝ, a < 0 →
        subdividedK5.genMulFirstZagrebIndex a =
          mulFirstZagrebChemicalBound (Fintype.card (Fin 6)) #subdividedK5.edgeFinset a) ∧
      (∀ a : ℝ, 0 < a →
        subdividedK5.genMulFirstZagrebIndex a =
          mulFirstZagrebChemicalBound (Fintype.card (Fin 6)) #subdividedK5.edgeFinset a) ∧
      (∀ a : ℝ, a < 0 →
        subdividedK5.genMulSecondZagrebIndex a =
          mulSecondZagrebChemicalBound (Fintype.card (Fin 6)) #subdividedK5.edgeFinset a) ∧
      (∀ a : ℝ, 0 < a →
        subdividedK5.genMulSecondZagrebIndex a =
          mulSecondZagrebChemicalBound (Fintype.card (Fin 6)) #subdividedK5.edgeFinset a) := by
  obtain ⟨hn, hconn, hmax, _, hmod, hdegSet, hcnt2, hext, hne⟩ := subdividedK5_invariants
  exact ⟨hn, hconn, hmax, hmod, hdegSet, hcnt2, hne,
    extremal_equalities_of_isExtremal _ hn hconn hmax hext⟩

/-- Concrete parameter specializations of the `subdividedK5` errata counterexample alongside
`subdividedK5.degreeSet ≠ {1, 2, 4}`. -/
theorem subdividedK5_errata_concrete :
    subdividedK5.degreeSet ≠ {1, 2, 4} ∧
      subdividedK5.genZerothOrderRandicIndex 2 = randicChemicalBound 6 11 2 ∧
      subdividedK5.genZerothOrderRandicIndex 2 = 84 ∧
      subdividedK5.variableSumExdegIndex 2 = exdegChemicalBound 6 11 2 ∧
      subdividedK5.variableSumExdegIndex 2 = 328 ∧
      subdividedK5.variableSumLodegIndex 1 = lodegChemicalBound 6 11 1 ∧
      subdividedK5.genMulFirstZagrebIndex 1 = mulFirstZagrebChemicalBound 6 11 1 ∧
      subdividedK5.genMulFirstZagrebIndex 1 = 2048 ∧
      subdividedK5.genMulFirstZagrebIndex (-1) = mulFirstZagrebChemicalBound 6 11 (-1) ∧
      subdividedK5.genMulSecondZagrebIndex 1 = mulSecondZagrebChemicalBound 6 11 1 ∧
      subdividedK5.genMulSecondZagrebIndex (-1) = mulSecondZagrebChemicalBound 6 11 (-1) := by
  obtain ⟨hn, hconn, hmax, hedge, _, _, _, hext, hne⟩ := subdividedK5_invariants
  obtain ⟨_, _, _, _, hR1, _, hE1, _, hL, hZ1n, hZ1p, hZ2n, hZ2p⟩ :=
    extremal_equalities_of_isExtremal _ hn hconn hmax hext
  have h6 : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
  have hR2v : subdividedK5.genZerothOrderRandicIndex 2 = 84 := by
    rw [genZerothOrderRandicIndex_def,
      vertexDegreeFunctionIndex_eq_of_degree_eq _ subdividedK5_degree_eq]
    simp [Fin.sum_univ_six]
    norm_num
  have hE2v : subdividedK5.variableSumExdegIndex 2 = 328 := by
    rw [variableSumExdegIndex_def,
      vertexDegreeFunctionIndex_eq_of_degree_eq _ subdividedK5_degree_eq]
    simp [Fin.sum_univ_six]
    norm_num
  have hZ1v : subdividedK5.genMulFirstZagrebIndex 1 = 2048 := by
    rw [genMulFirstZagrebIndex_def]
    simp [subdividedK5_degree_eq, Fin.prod_univ_six]
    norm_num
  refine ⟨hne, ?_, hR2v, ?_, hE2v, ?_, ?_, hZ1v, ?_, ?_, ?_⟩
  · have h := hR1 2 (Or.inl (by norm_num)); rwa [h6, hedge] at h
  · have h := hE1 2 (Or.inr (by norm_num)); rwa [h6, hedge] at h
  · have h := hL 1 lodegThreshold_lt_one; rwa [h6, hedge] at h
  · have h := hZ1p 1 (by norm_num); rwa [h6, hedge] at h
  · have h := hZ1n (-1) (by norm_num); rwa [h6, hedge] at h
  · have h := hZ2p 1 (by norm_num); rwa [h6, hedge] at h
  · have h := hZ2n (-1) (by norm_num); rwa [h6, hedge] at h

/-- Standing-assumption-compliant counterexample for `\overline{F}` on `circulantFour11`
(`n = 11 ≥ 11`, `m = 22`, `2m - n ≡ 0 (mod 3)`): equality `1056` holds while
`circulantFour11.degreeSet = {4} ≠ {1, 4}`. -/
theorem circulantFour11_errata_forgottenCoindex :
    11 ≤ Fintype.card (Fin 11) ∧ circulantFour11.Connected ∧ circulantFour11.maxDegree ≤ 4 ∧
      #circulantFour11.edgeFinset = 22 ∧
      (2 * (#circulantFour11.edgeFinset : ℤ) - (Fintype.card (Fin 11) : ℤ)) % 3 = 0 ∧
      circulantFour11.degreeSet = {4} ∧ circulantFour11.degreeSet ≠ {1, 4} ∧
      circulantFour11.forgottenCoindex = forgottenChemicalBound 11 22 ∧
      circulantFour11.forgottenCoindex = 1056 := by
  obtain ⟨hn, hconn, hmax, hedge, hmod, hdegSet, hext, hne⟩ := circulantFour11_invariants
  have heq := (forgottenCoindex_le_forgottenChemicalBound circulantFour11 hn hconn hmax).2.mpr hext
  rw [Fintype.card_fin, hedge] at heq
  have hval : circulantFour11.forgottenCoindex = 1056 := by
    rw [forgottenCoindex_def, vertexDegreeFunctionIndex_of_regular _ circulantFour11_degree_eq]
    norm_num
  exact ⟨hn, hconn, hmax, hedge, hmod, hdegSet, hne, heq, hval⟩

/-- Standing-assumption-compliant counterexample for `\overline{F}` on `subdividedCirculant12`
(`n = 12 ≥ 11`, `m = 23`, `2m - n ≡ 1 (mod 3)`): equality `1268` holds with `degreeCount 2 = 1`,
while `subdividedCirculant12.degreeSet = {2, 4} ≠ {1, 2, 4}`. -/
theorem subdividedCirculant12_errata_forgottenCoindex :
    11 ≤ Fintype.card (Fin 12) ∧ subdividedCirculant12.Connected ∧
      subdividedCirculant12.maxDegree ≤ 4 ∧ #subdividedCirculant12.edgeFinset = 23 ∧
      (2 * (#subdividedCirculant12.edgeFinset : ℤ) - (Fintype.card (Fin 12) : ℤ)) % 3 = 1 ∧
      subdividedCirculant12.degreeSet = {2, 4} ∧ subdividedCirculant12.degreeCount 2 = 1 ∧
      subdividedCirculant12.degreeSet ≠ {1, 2, 4} ∧
      subdividedCirculant12.forgottenCoindex = forgottenChemicalBound 12 23 ∧
      subdividedCirculant12.forgottenCoindex = 1268 := by
  obtain ⟨hn, hconn, hmax, hedge, hmod, hdegSet, hcnt2, hext, hne⟩ :=
    subdividedCirculant12_invariants
  have heq :=
    (forgottenCoindex_le_forgottenChemicalBound subdividedCirculant12 hn hconn hmax).2.mpr hext
  rw [Fintype.card_fin, hedge] at heq
  have hval : subdividedCirculant12.forgottenCoindex = 1268 := by
    rw [forgottenCoindex_eq_natCast _ subdividedCirculant12_degree_eq,
      show ∑ v : Fin 12,
        (Fintype.card (Fin 12) - 1 - if v.val = 11 then 2 else 4) *
          (if v.val = 11 then 2 else 4) ^ 2 = 1268 by decide]
    norm_num
  exact ⟨hn, hconn, hmax, hedge, hmod, hdegSet, hcnt2, hne, heq, hval⟩

private lemma pathGraph_three_degree_pos : ∀ v : Fin 3, 1 ≤ (pathGraph 3).degree v := by
  decide

/-- Logarithmic evaluation of `genMulFirstZagrebIndex 1` on `pathGraph 3`. -/
theorem pathGraph_three_log_genMulFirstZagrebIndex :
    Real.log ((pathGraph 3).genMulFirstZagrebIndex 1) =
      (pathGraph 3).vertexDegreeFunctionIndex (fun d ↦ Real.log ((d : ℝ) ^ (1 : ℝ))) :=
  (pathGraph 3).log_genMulFirstZagrebIndex pathGraph_three_degree_pos 1

/-- Logarithmic evaluation of `genMulSecondZagrebIndex 1` on `pathGraph 3`. -/
theorem pathGraph_three_log_genMulSecondZagrebIndex :
    Real.log ((pathGraph 3).genMulSecondZagrebIndex 1) =
      (pathGraph 3).vertexDegreeFunctionIndex
        (fun d ↦ Real.log ((d : ℝ) ^ ((1 : ℝ) * (d : ℝ)))) :=
  (pathGraph 3).log_genMulSecondZagrebIndex pathGraph_three_degree_pos 1

/-- Witness on `pathGraph 3` refuting the swapped prose assignment for `\ln \Pi_{1,a}`:
`H_{d ↦ \ln d^d}(P₃) = \ln 4 ≠ \ln 2 = \ln \Pi_{1,1}(P₃)`. -/
theorem pathGraph_three_zagreb_label_swap_ne :
    (pathGraph 3).vertexDegreeFunctionIndex
        (fun d ↦ Real.log ((d : ℝ) ^ ((1 : ℝ) * (d : ℝ)))) ≠
      Real.log ((pathGraph 3).genMulFirstZagrebIndex 1) := by
  rw [← pathGraph_three_log_genMulSecondZagrebIndex, genMulSecondZagrebIndex_pathGraph_three]
  have h1 : (pathGraph 3).genMulFirstZagrebIndex 1 = 2 := by
    rw [genMulFirstZagrebIndex_def]
    have h0 : (pathGraph 3).degree 0 = 1 := by decide
    have h1 : (pathGraph 3).degree 1 = 2 := by decide
    have h2 : (pathGraph 3).degree 2 = 1 := by decide
    simp [Fin.prod_univ_three, h0, h1, h2]
  rw [h1]
  exact (Real.log_injOn_pos.ne_iff (by norm_num) (by norm_num)).mpr (by norm_num)

end ErrataCounterexamples

/-! ### Explicit Refutations of the Literal Published Equality Characterizations -/

section LiteralRefutations

private def uliftGraph.{u} {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (ULift.{u} (Fin n)) :=
  G.comap ULift.down

private def uliftGraphIso.{u} {n : ℕ} (G : SimpleGraph (Fin n)) : uliftGraph.{u} G ≃g G where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

private instance instDecidableRelUliftGraphAdj.{u} {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : DecidableRel (uliftGraph.{u} G).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u.down v.down))

private lemma uliftGraph_connected.{u} {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected) :
    (uliftGraph.{u} G).Connected := by
  obtain ⟨v⟩ := hconn.nonempty
  have : Nonempty (ULift.{u} (Fin n)) := ⟨ULift.up v⟩
  exact ⟨fun a b ↦ (hconn a.down b.down).map (uliftGraphIso.{u} G).symm.toHom⟩

private lemma uliftGraph_maxDegree_le.{u} {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {B : ℕ} (hB : G.maxDegree ≤ B) : (uliftGraph.{u} G).maxDegree ≤ B := by
  rw [SimpleGraph.maxDegree_le_iff_forall_degree_le] at hB ⊢
  intro v
  rw [← (uliftGraphIso.{u} G).degree_eq v]
  exact hB v.down

private lemma uliftGraph_card_edgeFinset.{u} {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : #(uliftGraph.{u} G).edgeFinset = #G.edgeFinset := by
  have h1 := (uliftGraph.{u} G).sum_degrees_eq_twice_card_edges
  have h2 := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : ULift.{u} (Fin n), (uliftGraph.{u} G).degree v = ∑ v : Fin n, G.degree v :=
    Fintype.sum_equiv (uliftGraphIso.{u} G).toEquiv _ _ fun v ↦
      ((uliftGraphIso.{u} G).degree_eq v).symm
  omega

private lemma uliftGraph_degreeSet.{u} {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (uliftGraph.{u} G).degreeSet = G.degreeSet := by
  ext k
  rw [SimpleGraph.mem_degreeSet_iff, SimpleGraph.mem_degreeSet_iff]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.down, (uliftGraphIso.{u} G).degree_eq v⟩
  · rintro ⟨v, rfl⟩
    exact ⟨ULift.up v, ((uliftGraphIso.{u} G).degree_eq (ULift.up v)).symm⟩

private lemma uliftGraph_forgottenCoindex.{u} {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : (uliftGraph.{u} G).forgottenCoindex = G.forgottenCoindex := by
  rw [SimpleGraph.forgottenCoindex_def, SimpleGraph.forgottenCoindex_def, Fintype.card_ulift]
  exact (uliftGraphIso.{u} G).vertexDegreeFunctionIndex_eq _

/-- Refutation of the literal published equality characterization in the `2m - n ≡ 0 (mod 3)` case
of the general vertex-degree-function bound: the `4`-regular graph `K₅` (lifted to any universe `u`)
achieves equality for `f(d) = d²` while its degree set is `{4} ≠ {1, 4}`. -/
theorem thm1_literal_equality_false_mod_zero.{u} :
    ¬ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        5 ≤ Fintype.card V → G.Connected → G.maxDegree ≤ 4 →
        (2 * (#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) % 3 = 0 →
        ∀ f : ℕ → ℝ, xiOne f < 0 → xiTwo f < 0 →
          2 * xiTwo f < xiOne f → xiOne f < xiTwo f / 2 →
          (G.vertexDegreeFunctionIndex f =
            chemicalBound (Fintype.card V) #G.edgeFinset f ↔ G.degreeSet = {1, 4}) := by
  intro hlit
  obtain ⟨_, hconn, hmax, hmod, _, hne, hHf, _⟩ := top_fin_five_errata_general
  obtain ⟨hx1, hx2, hleft, hright⟩ := xi_neg_sq
  have hn' : 5 ≤ Fintype.card (ULift.{u} (Fin 5)) := by simp [Fintype.card_ulift]
  have hconn' : (uliftGraph.{u} (⊤ : SimpleGraph (Fin 5))).Connected := uliftGraph_connected hconn
  have hmax' : (uliftGraph.{u} (⊤ : SimpleGraph (Fin 5))).maxDegree ≤ 4 :=
    uliftGraph_maxDegree_le hmax
  have hedge' :
      #(uliftGraph.{u} (⊤ : SimpleGraph (Fin 5))).edgeFinset =
        #(⊤ : SimpleGraph (Fin 5)).edgeFinset :=
    uliftGraph_card_edgeFinset (⊤ : SimpleGraph (Fin 5))
  have hmod' :
      (2 * (#(uliftGraph.{u} (⊤ : SimpleGraph (Fin 5))).edgeFinset : ℤ) -
        (Fintype.card (ULift.{u} (Fin 5)) : ℤ)) % 3 = 0 := by
    rw [hedge', Fintype.card_ulift]
    exact hmod
  have hiff := hlit (uliftGraph.{u} (⊤ : SimpleGraph (Fin 5))) hn' hconn' hmax' hmod'
    (fun d ↦ (d : ℝ) ^ 2) hx1 hx2 hleft hright
  have heq :
      (uliftGraph.{u} (⊤ : SimpleGraph (Fin 5))).vertexDegreeFunctionIndex (fun d ↦ (d : ℝ) ^ 2) =
        chemicalBound (Fintype.card (ULift.{u} (Fin 5)))
          #(uliftGraph.{u} (⊤ : SimpleGraph (Fin 5))).edgeFinset (fun d ↦ (d : ℝ) ^ 2) := by
    rw [(uliftGraphIso.{u} (⊤ : SimpleGraph (Fin 5))).vertexDegreeFunctionIndex_eq,
      Fintype.card_ulift, hedge']
    exact hHf _ hx1 hx2 hleft hright
  have hdeg : (uliftGraph.{u} (⊤ : SimpleGraph (Fin 5))).degreeSet = {1, 4} := hiff.mp heq
  rw [uliftGraph_degreeSet (⊤ : SimpleGraph (Fin 5))] at hdeg
  exact hne hdeg

/-- Refutation of the literal published equality characterization in the `2m - n ≡ 1 (mod 3)` case
of the general vertex-degree-function bound: `subdividedK5` (lifted to any universe `u`) achieves
equality for `f(d) = d²` with `degreeCount 2 = 1` while its degree set is `{2, 4} ≠ {1, 2, 4}`. -/
theorem thm1_literal_equality_false_mod_one.{u} :
    ¬ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        5 ≤ Fintype.card V → G.Connected → G.maxDegree ≤ 4 →
        (2 * (#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) % 3 = 1 →
        ∀ f : ℕ → ℝ, xiOne f < 0 → xiTwo f < 0 →
          2 * xiTwo f < xiOne f → xiOne f < xiTwo f / 2 →
          (G.vertexDegreeFunctionIndex f =
            chemicalBound (Fintype.card V) #G.edgeFinset f ↔
            G.degreeSet = {1, 2, 4} ∧ G.degreeCount 2 = 1) := by
  intro hlit
  obtain ⟨_, hconn, hmax, hmod, _, _, hne, hHf, _⟩ := subdividedK5_errata_general
  obtain ⟨hx1, hx2, hleft, hright⟩ := xi_neg_sq
  have hn' : 5 ≤ Fintype.card (ULift.{u} (Fin 6)) := by simp [Fintype.card_ulift]
  have hconn' : (uliftGraph.{u} subdividedK5).Connected := uliftGraph_connected hconn
  have hmax' : (uliftGraph.{u} subdividedK5).maxDegree ≤ 4 := uliftGraph_maxDegree_le hmax
  have hedge' : #(uliftGraph.{u} subdividedK5).edgeFinset = #subdividedK5.edgeFinset :=
    uliftGraph_card_edgeFinset subdividedK5
  have hmod' :
      (2 * (#(uliftGraph.{u} subdividedK5).edgeFinset : ℤ) -
        (Fintype.card (ULift.{u} (Fin 6)) : ℤ)) % 3 = 1 := by
    rw [hedge', Fintype.card_ulift]
    exact hmod
  have hiff := hlit (uliftGraph.{u} subdividedK5) hn' hconn' hmax' hmod' (fun d ↦ (d : ℝ) ^ 2)
    hx1 hx2 hleft hright
  have heq : (uliftGraph.{u} subdividedK5).vertexDegreeFunctionIndex (fun d ↦ (d : ℝ) ^ 2) =
      chemicalBound (Fintype.card (ULift.{u} (Fin 6))) #(uliftGraph.{u} subdividedK5).edgeFinset
        (fun d ↦ (d : ℝ) ^ 2) := by
    rw [(uliftGraphIso.{u} subdividedK5).vertexDegreeFunctionIndex_eq, Fintype.card_ulift, hedge']
    exact hHf _ hx1 hx2 hleft hright
  have hdeg : (uliftGraph.{u} subdividedK5).degreeSet = {1, 2, 4} := (hiff.mp heq).1
  rw [uliftGraph_degreeSet subdividedK5] at hdeg
  exact hne hdeg

/-- Refutation of the literal published equality characterization in the `2m - n ≡ 0 (mod 3)` case
of the forgotten coindex bound: `circulantFour11` (lifted to any universe `u`) satisfies `11 ≤ n`
and achieves equality while its degree set is `{4} ≠ {1, 4}`. -/
theorem forgottenCoindex_literal_equality_false_mod_zero.{u} :
    ¬ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        11 ≤ Fintype.card V → G.Connected → G.maxDegree ≤ 4 →
        (2 * (#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) % 3 = 0 →
        (G.forgottenCoindex = forgottenChemicalBound (Fintype.card V) #G.edgeFinset ↔
          G.degreeSet = {1, 4}) := by
  intro hlit
  obtain ⟨_, hconn, hmax, hedge, hmod, _, hne, heq, _⟩ := circulantFour11_errata_forgottenCoindex
  have hn' : 11 ≤ Fintype.card (ULift.{u} (Fin 11)) := by simp [Fintype.card_ulift]
  have hconn' : (uliftGraph.{u} circulantFour11).Connected := uliftGraph_connected hconn
  have hmax' : (uliftGraph.{u} circulantFour11).maxDegree ≤ 4 := uliftGraph_maxDegree_le hmax
  have hedge' : #(uliftGraph.{u} circulantFour11).edgeFinset = #circulantFour11.edgeFinset :=
    uliftGraph_card_edgeFinset circulantFour11
  have hmod' :
      (2 * (#(uliftGraph.{u} circulantFour11).edgeFinset : ℤ) -
        (Fintype.card (ULift.{u} (Fin 11)) : ℤ)) % 3 = 0 := by
    rw [hedge', Fintype.card_ulift]
    exact hmod
  have hiff := hlit (uliftGraph.{u} circulantFour11) hn' hconn' hmax' hmod'
  have heq' : (uliftGraph.{u} circulantFour11).forgottenCoindex =
      forgottenChemicalBound (Fintype.card (ULift.{u} (Fin 11)))
        #(uliftGraph.{u} circulantFour11).edgeFinset := by
    rw [uliftGraph_forgottenCoindex circulantFour11, Fintype.card_ulift, hedge', Fintype.card_fin,
      hedge]
    exact heq
  have hdeg : (uliftGraph.{u} circulantFour11).degreeSet = {1, 4} := hiff.mp heq'
  rw [uliftGraph_degreeSet circulantFour11] at hdeg
  exact hne hdeg

/-- Refutation of the literal published equality characterization in the `2m - n ≡ 1 (mod 3)` case
of the forgotten coindex bound: `subdividedCirculant12` (lifted to any universe `u`) satisfies
`11 ≤ n` and achieves equality with `degreeCount 2 = 1` while its degree set is
`{2, 4} ≠ {1, 2, 4}`. -/
theorem forgottenCoindex_literal_equality_false_mod_one.{u} :
    ¬ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        11 ≤ Fintype.card V → G.Connected → G.maxDegree ≤ 4 →
        (2 * (#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) % 3 = 1 →
        (G.forgottenCoindex = forgottenChemicalBound (Fintype.card V) #G.edgeFinset ↔
          G.degreeSet = {1, 2, 4} ∧ G.degreeCount 2 = 1) := by
  intro hlit
  obtain ⟨_, hconn, hmax, hedge, hmod, _, _, hne, heq, _⟩ :=
    subdividedCirculant12_errata_forgottenCoindex
  have hn' : 11 ≤ Fintype.card (ULift.{u} (Fin 12)) := by simp [Fintype.card_ulift]
  have hconn' : (uliftGraph.{u} subdividedCirculant12).Connected := uliftGraph_connected hconn
  have hmax' : (uliftGraph.{u} subdividedCirculant12).maxDegree ≤ 4 :=
    uliftGraph_maxDegree_le hmax
  have hedge' :
      #(uliftGraph.{u} subdividedCirculant12).edgeFinset = #subdividedCirculant12.edgeFinset :=
    uliftGraph_card_edgeFinset subdividedCirculant12
  have hmod' :
      (2 * (#(uliftGraph.{u} subdividedCirculant12).edgeFinset : ℤ) -
        (Fintype.card (ULift.{u} (Fin 12)) : ℤ)) % 3 = 1 := by
    rw [hedge', Fintype.card_ulift]
    exact hmod
  have hiff := hlit (uliftGraph.{u} subdividedCirculant12) hn' hconn' hmax' hmod'
  have heq' : (uliftGraph.{u} subdividedCirculant12).forgottenCoindex =
      forgottenChemicalBound (Fintype.card (ULift.{u} (Fin 12)))
        #(uliftGraph.{u} subdividedCirculant12).edgeFinset := by
    rw [uliftGraph_forgottenCoindex subdividedCirculant12, Fintype.card_ulift, hedge',
      Fintype.card_fin, hedge]
    exact heq
  have hdeg : (uliftGraph.{u} subdividedCirculant12).degreeSet = {1, 2, 4} := (hiff.mp heq').1
  rw [uliftGraph_degreeSet subdividedCirculant12] at hdeg
  exact hne hdeg

end LiteralRefutations

end Papers.arxiv_2207_00353
