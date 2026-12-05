module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophia Knight, Pavel Naumov, Qi Shi,
   Vigasan Suntharraj, "Truth Set Algebra: A New Way to Prove Undefinability", arXiv:2208.04422
   (v1), https://arxiv.org/abs/2208.04422. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04422.ThreeValued
public import Mathlib.Data.Finset.Card

/-!
# Three-Valued Truth Set Algebra and Connective Undefinability

This module formalizes Subsections 5.2–5.6 of Sophia Knight, Pavel Naumov, Qi Shi, and
Vigasan Suntharraj, *"Truth Set Algebra: A New Way to Prove Undefinability"*
(`arXiv:2208.04422v1`), establishing the remaining connective undefinability theorems for
three-valued logic via fuzzy truth set algebra:

1. **Expressive power of Kleene's implication (`diagramA`–`diagramR`, `familyS`)**: the 18
   two-variable fuzzy truth sets `diagramA` through `diagramR`, pairwise distinctness and
   cardinality `18` (`familySFinset_card`), closure of `familyS` under `fuzzyKimp` across all
   324 cells (`fuzzyKimp_diagramAt`, `fuzzyKimp_mem_familyS`), containment of `⟦φ⟧` in `familyS`
   for every `{→_K}`-formula (`fuzzyTruthSet₂_mem_familyS_of_usesOnlyKimp`), and undefinability
   of `∧`, `∨`, and `→_L` from `→_K` alone.
2. **Relation-preserving fuzzy truth sets (`PreservesRel`)**: algebraic closure of
   `preservesRelFamily R = {μ | PreservesRel R μ}` under complement, meet, join, Kleene
   implication, Łukasiewicz implication, projections, and constants.
3. **Undefinability of conjunction, disjunction, and Kleene implication**: undefinability of
   `p ∧ q` from `{∨, →_K, →_L}` (`RelOrKimpLimp`), of `p ∨ q` from `{∧, →_K}` (`RelAndKimp`),
   and of `p →_K q` from `{∧, ∨, →_L}` (`RelAndOrLimp`).
4. **Undefinability of Łukasiewicz implication without and with constants**: undefinability of
   `p →_L q` from `{¬, ∧, ∨, →_K}` (via both the all-`1/2` valuation and `RelNegAndOrKimp`),
   and its strengthening with truth constants `0, 1/2, 1` (`PropFormula₃Const`).

## Main declarations

- Diagrams & Kleene implication closure: `mkDiagram`, `diagramA`–`diagramR`, `diagramAt`,
  `diagramAt_injective`, `pairwise_ne_diagramAt`, `familyS`, `mem_familyS_iff`,
  `familySFinset`, `familySFinset_card`, `table1Index`, `fuzzyKimp_diagramAt`,
  `fuzzyKimp_mem_familyS`.
- Undefinability from `{→_K}`: `PropFormula₃.UsesOnlyKimp`,
  `fuzzyTruthSet₂_mem_familyS_of_usesOnlyKimp`, `and_not_mem_familyS`, `or_not_mem_familyS`,
  `limp_not_mem_familyS`, `not_semEquiv₃₂_and_of_usesOnlyKimp`,
  `not_semEquiv₃_and_of_usesOnlyKimp`, `not_semEquiv₃₂_or_of_usesOnlyKimp`,
  `not_semEquiv₃_or_of_usesOnlyKimp`, `not_semEquiv₃₂_limp_of_usesOnlyKimp`,
  `not_semEquiv₃_limp_of_usesOnlyKimp`.
- Invariant algebra & undefinability of `∧`, `∨`, `→_K`, `→_L`: `PreservesRel`,
  `preservesRelFamily`, `preservesRel_var_zero`, `preservesRel_var_one`, `preservesRel_const`,
  `preservesRel_fuzzyCompl`, `preservesRel_inf`, `preservesRel_sup`, `preservesRel_fuzzyKimp`,
  `preservesRel_fuzzyLimp`, `ne_of_preservesRel_of_not`, `PropFormula₃.UsesOnlyOrKimpLimp`,
  `RelOrKimpLimp`, `preservesRel_orKimpLimp`, `not_semEquiv₃₂_and_of_usesOnlyOrKimpLimp`,
  `not_semEquiv₃_and_of_usesOnlyOrKimpLimp`, `PropFormula₃.UsesOnlyAndKimp`, `RelAndKimp`,
  `preservesRel_andKimp`, `not_semEquiv₃₂_or_of_usesOnlyAndKimp`,
  `not_semEquiv₃_or_of_usesOnlyAndKimp`, `PropFormula₃.UsesOnlyAndOrLimp`, `RelAndOrLimp`,
  `preservesRel_andOrLimp`, `not_semEquiv₃₂_kimp_of_usesOnlyAndOrLimp`,
  `not_semEquiv₃_kimp_of_usesOnlyAndOrLimp`, `PropFormula₃.UsesOnlyNegAndOrKimp`,
  `eval₃_all_half_of_usesOnlyNegAndOrKimp`, `RelNegAndOrKimp`, `preservesRel_negAndOrKimp`,
  `not_semEquiv₃₂_limp_of_usesOnlyNegAndOrKimp`,
  `not_semEquiv₃_limp_of_usesOnlyNegAndOrKimp_of_half`,
  `not_semEquiv₃_limp_of_usesOnlyNegAndOrKimp`.
- Extended language with constants: `PropFormula₃Const`, `PropFormula₃Const.bind`, `eval₃Const`,
  `fuzzyTruthSetConst`, `fuzzyTruthSet₂Const`, `SemEquiv₃Const`, `SemEquiv₃Const.refl`,
  `SemEquiv₃Const.symm`, `SemEquiv₃Const.trans`, `SemEquiv₃Const.bind`, `SemEquiv₃₂Const`,
  `PropFormula₃Const.UsesOnlyNegAndOrKimp`, `preservesRel_const_negAndOrKimp`,
  `not_semEquiv₃₂Const_limp_of_usesOnlyNegAndOrKimp`,
  `not_semEquiv₃Const_limp_fin2_of_usesOnlyNegAndOrKimp`,
  `not_semEquiv₃Const_limp_of_usesOnlyNegAndOrKimp`.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2208.04422v1`):
- Subsection 5.2 (lines 652–722), Figure 10, Table 1,  (Lemma 17),  (Lemma 18),
   (Theorem 9): `diagramA`–`diagramR`, `familyS`,
  `table1Index`, `fuzzyKimp_mem_familyS`, `PropFormula₃.UsesOnlyKimp`, and
  `not_semEquiv₃_*_of_usesOnlyKimp`.
- Subsections 5.3–5.5 (lines 743–793): `RelOrKimpLimp` / `not_semEquiv₃_and_of_usesOnlyOrKimpLimp`,
  `RelAndKimp` / `not_semEquiv₃_or_of_usesOnlyAndKimp`, `RelAndOrLimp` /
  `not_semEquiv₃_kimp_of_usesOnlyAndOrLimp`.
- Subsection 5.6 (lines 795–807, ):
  `eval₃_all_half_of_usesOnlyNegAndOrKimp`, `RelNegAndOrKimp`,
  `not_semEquiv₃_limp_of_usesOnlyNegAndOrKimp`, `PropFormula₃Const`, and
  `not_semEquiv₃Const_limp_of_usesOnlyNegAndOrKimp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04422

/-! ### The 18 diagrams and closure under Kleene implication -/

/-- Constructs a two-variable three-valued fuzzy truth set from its nine entries ordered
row-by-row as `(0, 0), (0, 1/2), (0, 1), (1/2, 0), (1/2, 1/2), (1/2, 1), (1, 0), (1, 1/2),
(1, 1)`. -/
def mkDiagram (v00 v0h v01 vh0 vhh vh1 v10 v1h v11 : TriVal) :
    FuzzySet.LFuzzySet TriVal (TriVal × TriVal) where
  memGrade
    | (.zero, .zero) => v00 | (.zero, .half) => v0h | (.zero, .one) => v01
    | (.half, .zero) => vh0 | (.half, .half) => vhh | (.half, .one) => vh1
    | (.one, .zero) => v10 | (.one, .half) => v1h | (.one, .one) => v11

/-- First row (`p = 0`) of `mkDiagram`. -/
@[simp, grind =] lemma mkDiagram_zero (v00 v0h v01 vh0 vhh vh1 v10 v1h v11 b₂ : TriVal) :
    mkDiagram v00 v0h v01 vh0 vhh vh1 v10 v1h v11 (.zero, b₂) =
      match b₂ with | .zero => v00 | .half => v0h | .one => v01 := by cases b₂ <;> rfl

/-- Second row (`p = 1/2`) of `mkDiagram`. -/
@[simp, grind =] lemma mkDiagram_half (v00 v0h v01 vh0 vhh vh1 v10 v1h v11 b₂ : TriVal) :
    mkDiagram v00 v0h v01 vh0 vhh vh1 v10 v1h v11 (.half, b₂) =
      match b₂ with | .zero => vh0 | .half => vhh | .one => vh1 := by cases b₂ <;> rfl

/-- Third row (`p = 1`) of `mkDiagram`. -/
@[simp, grind =] lemma mkDiagram_one (v00 v0h v01 vh0 vhh vh1 v10 v1h v11 b₂ : TriVal) :
    mkDiagram v00 v0h v01 vh0 vhh vh1 v10 v1h v11 (.one, b₂) =
      match b₂ with | .zero => v10 | .half => v1h | .one => v11 := by cases b₂ <;> rfl

/-- Diagram `A`: `(1, 1, 1; 1/2, 1/2, 1/2; 1, 1, 1)`. -/
def diagramA : FuzzySet.LFuzzySet TriVal (TriVal × TriVal) :=
  mkDiagram .one .one .one .half .half .half .one .one .one
/-- Diagram `B`: `(1, 1, 1; 1/2, 1/2, 1; 0, 1/2, 1)`. -/
def diagramB : FuzzySet.LFuzzySet TriVal (TriVal × TriVal) :=
  mkDiagram .one .one .one .half .half .one .zero .half .one
/-- Diagram `C`: `(1, 1/2, 0; 1, 1/2, 1/2; 1, 1, 1)`. -/
def diagramC : FuzzySet.LFuzzySet TriVal (TriVal × TriVal) :=
  mkDiagram .one .half .zero .one .half .half .one .one .one
/-- Diagram `D`: `(1, 1, 1; 1, 1/2, 1/2; 1, 1, 1)`. -/
def diagramD : FuzzySet.LFuzzySet TriVal (TriVal × TriVal) :=
  mkDiagram .one .one .one .one .half .half .one .one .one
/-- Diagram `E`: `(1, 1/2, 1; 1, 1/2, 1; 1, 1/2, 1)`. -/
def diagramE : FuzzySet.LFuzzySet TriVal (TriVal × TriVal) :=
  mkDiagram .one .half .one .one .half .one .one .half .one
/-- Diagram `F`: `(1, 1, 1; 1, 1/2, 1; 1, 1/2, 1)`. -/
def diagramF : FuzzySet.LFuzzySet TriVal (TriVal × TriVal) :=
  mkDiagram .one .one .one .one .half .one .one .half .one
/-- Diagram `G`: `(0, 1/2, 1; 1/2, 1/2, 1; 0, 1/2, 1)`. -/
def diagramG : FuzzySet.LFuzzySet TriVal (TriVal × TriVal) :=
  mkDiagram .zero .half .one .half .half .one .zero .half .one
/-- Diagram `H`: `(0, 1/2, 1; 1/2, 1/2, 1; 1, 1/2, 1)`. -/
def diagramH : FuzzySet.LFuzzySet TriVal (TriVal × TriVal) :=
  mkDiagram .zero .half .one .half .half .one .one .half .one
/-- Diagram `I`: `(1, 1, 1; 1/2, 1/2, 1; 1, 1/2, 1)`. -/
def diagramI : FuzzySet.LFuzzySet TriVal (TriVal × TriVal) :=
  mkDiagram .one .one .one .half .half .one .one .half .one
/-- Diagram `J`: `(0, 1/2, 1; 1/2, 1/2, 1/2; 1, 1, 1)`. -/
def diagramJ : FuzzySet.LFuzzySet TriVal (TriVal × TriVal) :=
  mkDiagram .zero .half .one .half .half .half .one .one .one
/-- Diagram `K`: `(1, 1/2, 1; 1, 1/2, 1/2; 1, 1, 1)`. -/
def diagramK : FuzzySet.LFuzzySet TriVal (TriVal × TriVal) :=
  mkDiagram .one .half .one .one .half .half .one .one .one
/-- Diagram `L`: `(0, 1/2, 0; 1/2, 1/2, 1/2; 1, 1, 1)`. -/
def diagramL : FuzzySet.LFuzzySet TriVal (TriVal × TriVal) :=
  mkDiagram .zero .half .zero .half .half .half .one .one .one
/-- Diagram `M`: `(1, 1/2, 0; 1/2, 1/2, 1/2; 1, 1, 1)`. -/
def diagramM : FuzzySet.LFuzzySet TriVal (TriVal × TriVal) :=
  mkDiagram .one .half .zero .half .half .half .one .one .one
/-- Diagram `N`: `(1, 1/2, 1; 1/2, 1/2, 1/2; 1, 1, 1)`. -/
def diagramN : FuzzySet.LFuzzySet TriVal (TriVal × TriVal) :=
  mkDiagram .one .half .one .half .half .half .one .one .one
/-- Diagram `O`: `(1, 1/2, 1; 1/2, 1/2, 1; 1, 1/2, 1)`. -/
def diagramO : FuzzySet.LFuzzySet TriVal (TriVal × TriVal) :=
  mkDiagram .one .half .one .half .half .one .one .half .one
/-- Diagram `P`, coinciding with `⟦p⟧`: `(0, 0, 0; 1/2, 1/2, 1/2; 1, 1, 1)`. -/
def diagramP : FuzzySet.LFuzzySet TriVal (TriVal × TriVal) :=
  mkDiagram .zero .zero .zero .half .half .half .one .one .one
/-- Diagram `Q`, coinciding with `⟦q⟧`: `(0, 1/2, 1; 0, 1/2, 1; 0, 1/2, 1)`. -/
def diagramQ : FuzzySet.LFuzzySet TriVal (TriVal × TriVal) :=
  mkDiagram .zero .half .one .zero .half .one .zero .half .one
/-- Diagram `R`: `(1, 1/2, 1; 1/2, 1/2, 1; 0, 1/2, 1)`. -/
def diagramR : FuzzySet.LFuzzySet TriVal (TriVal × TriVal) :=
  mkDiagram .one .half .one .half .half .one .zero .half .one

/-- Indexed enumeration `Fin 18 → FuzzySet.LFuzzySet TriVal (TriVal × TriVal)` of the 18 diagrams
`diagramA` through `diagramR`. -/
def diagramAt (i : Fin 18) : FuzzySet.LFuzzySet TriVal (TriVal × TriVal) :=
  ![diagramA, diagramB, diagramC, diagramD, diagramE, diagramF,
    diagramG, diagramH, diagramI, diagramJ, diagramK, diagramL,
    diagramM, diagramN, diagramO, diagramP, diagramQ, diagramR] i

private abbrev TriGrid :=
  (TriVal × TriVal × TriVal) × (TriVal × TriVal × TriVal) × (TriVal × TriVal × TriVal)

private def toGrid (μ : FuzzySet.LFuzzySet TriVal (TriVal × TriVal)) : TriGrid :=
  ((μ (.zero, .zero), μ (.zero, .half), μ (.zero, .one)),
   (μ (.half, .zero), μ (.half, .half), μ (.half, .one)),
   (μ (.one, .zero), μ (.one, .half), μ (.one, .one)))

private lemma toGrid_injective : Function.Injective toGrid := by
  intro μ₁ μ₂ h; ext ⟨b₁, b₂⟩
  have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h
  cases b₁ <;> cases b₂
  exacts [congr_arg Prod.fst h1, congr_arg (fun t ↦ t.2.1) h1, congr_arg (fun t ↦ t.2.2) h1,
    congr_arg (fun t ↦ t.1.1) h2, congr_arg (fun t ↦ t.1.2.1) h2, congr_arg (fun t ↦ t.1.2.2) h2,
    congr_arg (fun t ↦ t.2.1) h2, congr_arg (fun t ↦ t.2.2.1) h2, congr_arg (fun t ↦ t.2.2.2) h2]

private def gridKimp (g₁ g₂ : TriGrid) : TriGrid :=
  ((g₁.1.1.kimp g₂.1.1, g₁.1.2.1.kimp g₂.1.2.1, g₁.1.2.2.kimp g₂.1.2.2),
   (g₁.2.1.1.kimp g₂.2.1.1, g₁.2.1.2.1.kimp g₂.2.1.2.1, g₁.2.1.2.2.kimp g₂.2.1.2.2),
   (g₁.2.2.1.kimp g₂.2.2.1, g₁.2.2.2.1.kimp g₂.2.2.2.1, g₁.2.2.2.2.kimp g₂.2.2.2.2))

private def gridAt (i : Fin 18) : TriGrid := toGrid (diagramAt i)

private lemma toGrid_diagramAt (i : Fin 18) : toGrid (diagramAt i) = gridAt i := rfl

private def findGrid (g : TriGrid) : Option (Fin 18) :=
  (List.finRange 18).find? (fun i ↦ gridAt i == g)

private lemma findGrid_gridAt : ∀ i : Fin 18, findGrid (gridAt i) = some i := by decide

/-- Multiplication-table index function on `Fin 18` encoding all 324 cells of the Kleene
implication table for diagrams `A`–`R` (`0`–`17`). -/
def table1Index (i j : Fin 18) : Fin 18 :=
  (![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 6, 17],
     ![0, 8, 2, 3, 4, 5, 7, 7, 8, 9, 10, 11, 12, 13, 14, 15, 7, 14],
     ![0, 1, 10, 3, 4, 5, 6, 7, 8, 9, 10, 9, 13, 13, 14, 9, 16, 17],
     ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17],
     ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 11, 16, 17],
     ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17],
     ![0, 8, 2, 3, 4, 5, 14, 14, 8, 13, 10, 12, 12, 13, 14, 12, 14, 14],
     ![0, 1, 2, 3, 4, 5, 17, 14, 8, 13, 10, 12, 12, 13, 14, 12, 17, 17],
     ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 6, 17],
     ![0, 1, 2, 3, 4, 5, 17, 14, 8, 13, 10, 12, 12, 13, 14, 12, 17, 17],
     ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 11, 16, 17],
     ![0, 1, 10, 3, 4, 5, 17, 14, 8, 13, 10, 13, 13, 13, 14, 13, 17, 17],
     ![0, 1, 10, 3, 4, 5, 6, 7, 8, 9, 10, 9, 13, 13, 14, 9, 6, 17],
     ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 11, 6, 17],
     ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 11, 6, 17],
     ![0, 1, 3, 3, 5, 5, 1, 8, 8, 0, 3, 0, 0, 0, 8, 0, 1, 1],
     ![3, 5, 2, 3, 4, 5, 4, 4, 5, 10, 10, 2, 2, 10, 4, 2, 4, 4],
     ![0, 8, 2, 3, 4, 5, 7, 7, 8, 9, 10, 11, 12, 13, 14, 11, 7, 14]] i) j

private lemma gridKimp_table1 (i : Fin 18) :
    ∀ j : Fin 18, gridKimp (gridAt i) (gridAt j) = gridAt (table1Index i j) := by
  fin_cases i <;> decide

/-- All 18 diagrams `diagramA` through `diagramR` are pairwise distinct. -/
theorem diagramAt_injective : Function.Injective diagramAt := by
  intro i j hij
  have h1 : findGrid (gridAt i) = findGrid (gridAt j) := by
    rw [← toGrid_diagramAt i, ← toGrid_diagramAt j, hij]
  rw [findGrid_gridAt i, findGrid_gridAt j] at h1
  exact Option.some.inj h1

/-- Distinct indices `i ≠ j` in `Fin 18` yield distinct diagrams `diagramAt i ≠ diagramAt j`. -/
theorem pairwise_ne_diagramAt {i j : Fin 18} (hij : i ≠ j) : diagramAt i ≠ diagramAt j :=
  diagramAt_injective.ne hij

/-- The 18-element family $\mathcal{S} = \{A, B, \dots, R\}$ of two-variable fuzzy truth sets
closed under Kleene implication $\to_{\mathrm{K}}$. -/
def familyS : Set (FuzzySet.LFuzzySet TriVal (TriVal × TriVal)) :=
  {diagramA, diagramB, diagramC, diagramD, diagramE, diagramF, diagramG, diagramH, diagramI,
   diagramJ, diagramK, diagramL, diagramM, diagramN, diagramO, diagramP, diagramQ, diagramR}

private def diagramList : List (FuzzySet.LFuzzySet TriVal (TriVal × TriVal)) :=
  [diagramA, diagramB, diagramC, diagramD, diagramE, diagramF, diagramG, diagramH, diagramI,
   diagramJ, diagramK, diagramL, diagramM, diagramN, diagramO, diagramP, diagramQ, diagramR]

private lemma mem_familyS_iff_mem_diagramList
    (μ : FuzzySet.LFuzzySet TriVal (TriVal × TriVal)) :
    μ ∈ familyS ↔ μ ∈ diagramList := by simp [familyS, diagramList]

private lemma diagramList_getElem (i : Fin 18) : diagramList[i.val] = diagramAt i := by
  fin_cases i <;> rfl

/-- Membership in `familyS` is equivalent to being one of the 18 indexed diagrams `diagramAt i`. -/
theorem mem_familyS_iff (μ : FuzzySet.LFuzzySet TriVal (TriVal × TriVal)) :
    μ ∈ familyS ↔ ∃ i : Fin 18, μ = diagramAt i := by
  rw [mem_familyS_iff_mem_diagramList, List.mem_iff_getElem]
  constructor
  · rintro ⟨n, hn, rfl⟩; exact ⟨⟨n, hn⟩, diagramList_getElem ⟨n, hn⟩⟩
  · rintro ⟨i, rfl⟩; exact ⟨i.val, i.isLt, diagramList_getElem i⟩

/-- Finite-set version of `familyS`, having cardinality `18`. -/
def familySFinset : Finset (FuzzySet.LFuzzySet TriVal (TriVal × TriVal)) :=
  Finset.univ.map ⟨diagramAt, diagramAt_injective⟩

/-- Membership in `familySFinset` coincides with membership in `familyS`. -/
theorem mem_familySFinset_iff (μ : FuzzySet.LFuzzySet TriVal (TriVal × TriVal)) :
    μ ∈ familySFinset ↔ μ ∈ familyS := by
  rw [familySFinset, Finset.mem_map, mem_familyS_iff]; simp [eq_comm]

/-- The finite family `familySFinset` has cardinality `18`. -/
theorem familySFinset_card : familySFinset.card = 18 := by
  rw [familySFinset, Finset.card_map, Finset.card_fin]

/-- The fuzzy truth set `⟦p⟧` of variable `0` equals `diagramP`. -/
theorem fuzzyTruthSet₂_var_zero : fuzzyTruthSet₂ (.var 0) = diagramP := by
  ext ⟨b₁, b₂⟩; rw [fuzzyTruthSet₂_apply]; cases b₁ <;> cases b₂ <;> rfl

/-- The fuzzy truth set `⟦q⟧` of variable `1` equals `diagramQ`. -/
theorem fuzzyTruthSet₂_var_one : fuzzyTruthSet₂ (.var 1) = diagramQ := by
  ext ⟨b₁, b₂⟩; rw [fuzzyTruthSet₂_apply]; cases b₁ <;> cases b₂ <;> rfl

/-- Diagram `P = ⟦p⟧` belongs to `familyS`. -/
theorem diagramP_mem_familyS : diagramP ∈ familyS := (mem_familyS_iff diagramP).mpr ⟨15, rfl⟩

/-- Diagram `Q = ⟦q⟧` belongs to `familyS`. -/
theorem diagramQ_mem_familyS : diagramQ ∈ familyS := (mem_familyS_iff diagramQ).mpr ⟨16, rfl⟩

/-- Explicit Kleene-implication table entry for `diagramAt i` and `diagramAt j`. -/
theorem fuzzyKimp_diagramAt (i j : Fin 18) :
    fuzzyKimp (diagramAt i) (diagramAt j) = diagramAt (table1Index i j) :=
  toGrid_injective (gridKimp_table1 i j)

/-- The 18-element family `familyS` is closed under pointwise Kleene implication `fuzzyKimp`. -/
theorem fuzzyKimp_mem_familyS {μ₁ μ₂ : FuzzySet.LFuzzySet TriVal (TriVal × TriVal)}
    (h₁ : μ₁ ∈ familyS) (h₂ : μ₂ ∈ familyS) : fuzzyKimp μ₁ μ₂ ∈ familyS := by
  rw [mem_familyS_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨i, rfl⟩; rcases h₂ with ⟨j, rfl⟩
  exact ⟨table1Index i j, fuzzyKimp_diagramAt i j⟩

/-! ### Undefinability of `∧`, `∨`, and `→_L` via Kleene implication -/

/-- Predicate holding when a $\Phi_3$-formula is built solely from propositional variables and
Kleene implication $\to_{\mathrm{K}}$. -/
def PropFormula₃.UsesOnlyKimp {V : Type*} : PropFormula₃ V → Prop
  | .var _ => True | .kimp φ ψ => φ.UsesOnlyKimp ∧ ψ.UsesOnlyKimp | _ => False

/-- Unfolding characterization of `PropFormula₃.UsesOnlyKimp`. -/
lemma PropFormula₃.usesOnlyKimp_def {V : Type*} (φ : PropFormula₃ V) :
    φ.UsesOnlyKimp ↔ match φ with
      | .var _ => True | .kimp ψ χ => ψ.UsesOnlyKimp ∧ χ.UsesOnlyKimp | _ => False := by
  cases φ <;> rfl

/-- Variables satisfy `PropFormula₃.UsesOnlyKimp`. -/
@[simp, grind =] lemma PropFormula₃.usesOnlyKimp_var {V : Type*} (x : V) :
    (PropFormula₃.var x).UsesOnlyKimp ↔ True := Iff.rfl

/-- Kleene implications satisfy `PropFormula₃.UsesOnlyKimp` iff both subformulae do. -/
@[simp, grind =] lemma PropFormula₃.usesOnlyKimp_kimp {V : Type*} (φ ψ : PropFormula₃ V) :
    (PropFormula₃.kimp φ ψ).UsesOnlyKimp ↔ φ.UsesOnlyKimp ∧ ψ.UsesOnlyKimp := Iff.rfl

/-- Simultaneous substitution preserves `PropFormula₃.UsesOnlyKimp`. -/
theorem PropFormula₃.UsesOnlyKimp.bind {V W : Type*} {φ : PropFormula₃ V}
    (hφ : φ.UsesOnlyKimp) {σ : V → PropFormula₃ W} (hσ : ∀ x, (σ x).UsesOnlyKimp) :
    (φ.bind σ).UsesOnlyKimp := by
  induction φ with
  | var x => exact hσ x
  | kimp ψ χ ihψ ihχ => exact ⟨ihψ hφ.1, ihχ hφ.2⟩
  | _ => exact False.elim hφ

/-- Every two-variable $\Phi_3$-formula using only $\to_{\mathrm{K}}$ has its fuzzy truth set in
`familyS`. -/
theorem fuzzyTruthSet₂_mem_familyS_of_usesOnlyKimp {φ : PropFormula₃ (Fin 2)}
    (h : φ.UsesOnlyKimp) : fuzzyTruthSet₂ φ ∈ familyS := by
  induction φ with
  | var i =>
    rcases i with ⟨_ | _ | n, hn⟩
    · have hi : (⟨0, hn⟩ : Fin 2) = 0 := rfl
      rw [hi, fuzzyTruthSet₂_var_zero]; exact diagramP_mem_familyS
    · have hi : (⟨1, hn⟩ : Fin 2) = 1 := rfl
      rw [hi, fuzzyTruthSet₂_var_one]; exact diagramQ_mem_familyS
    · omega
  | kimp ψ χ ihψ ihχ => exact fuzzyKimp_mem_familyS (ihψ h.1) (ihχ h.2)
  | _ => exact False.elim h

private lemma and_grid_ne_gridAt :
    ∀ i : Fin 18, toGrid (fuzzyTruthSet₂ (.and (.var 0) (.var 1))) ≠ gridAt i := by decide
private lemma or_grid_ne_gridAt :
    ∀ i : Fin 18, toGrid (fuzzyTruthSet₂ (.or (.var 0) (.var 1))) ≠ gridAt i := by decide
private lemma limp_grid_ne_gridAt :
    ∀ i : Fin 18, toGrid (fuzzyTruthSet₂ (.limp (.var 0) (.var 1))) ≠ gridAt i := by decide

/-- The fuzzy truth set `⟦p ∧ q⟧` does not belong to `familyS`. -/
theorem and_not_mem_familyS : fuzzyTruthSet₂ (.and (.var 0) (.var 1)) ∉ familyS := by
  rw [mem_familyS_iff]; rintro ⟨i, hi⟩; exact and_grid_ne_gridAt i (by rw [hi, toGrid_diagramAt])

/-- The fuzzy truth set `⟦p ∨ q⟧` does not belong to `familyS`. -/
theorem or_not_mem_familyS : fuzzyTruthSet₂ (.or (.var 0) (.var 1)) ∉ familyS := by
  rw [mem_familyS_iff]; rintro ⟨i, hi⟩; exact or_grid_ne_gridAt i (by rw [hi, toGrid_diagramAt])

/-- The fuzzy truth set `⟦p →_L q⟧` does not belong to `familyS`. -/
theorem limp_not_mem_familyS : fuzzyTruthSet₂ (.limp (.var 0) (.var 1)) ∉ familyS := by
  rw [mem_familyS_iff]; rintro ⟨i, hi⟩; exact limp_grid_ne_gridAt i (by rw [hi, toGrid_diagramAt])

private def projectVar {V : Type*} [DecidableEq V] (p q x : V) : PropFormula₃ (Fin 2) :=
  if x = p then .var 0 else if x = q then .var 1 else .var 0

private lemma projectVar_left {V : Type*} [DecidableEq V] (p q : V) :
    projectVar p q p = .var 0 := by simp [projectVar]

private lemma projectVar_right {V : Type*} [DecidableEq V] {p q : V} (hpq : p ≠ q) :
    projectVar p q q = .var 1 := by simp [projectVar, hpq.symm]

private lemma projectVar_eq_var {V : Type*} [DecidableEq V] (p q x : V) :
    ∃ i : Fin 2, projectVar p q x = .var i := by
  dsimp only [projectVar]; split_ifs
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]

private lemma not_semEquiv₃_of_fin2 {V : Type*} (p q : V) (hpq : p ≠ q)
    (targetV : PropFormula₃ V) (target2 : PropFormula₃ (Fin 2))
    (htarget : ∀ σ : V → PropFormula₃ (Fin 2), σ p = .var 0 → σ q = .var 1 →
      targetV.bind σ = target2)
    (PV : PropFormula₃ V → Prop) (P2 : PropFormula₃ (Fin 2) → Prop)
    (hP_var : ∀ i : Fin 2, P2 (.var i))
    (hP_bind : ∀ {φ : PropFormula₃ V} {σ : V → PropFormula₃ (Fin 2)},
      PV φ → (∀ x, P2 (σ x)) → P2 (φ.bind σ))
    (hfin2 : ∀ {ψ : PropFormula₃ (Fin 2)}, P2 ψ → ¬ SemEquiv₃₂ target2 ψ)
    {φ : PropFormula₃ V} (hφ : PV φ) :
    ¬ SemEquiv₃ targetV φ := by
  classical
  intro heq
  have h1 := heq.bind (projectVar p q)
  rw [htarget (projectVar p q) (projectVar_left p q) (projectVar_right hpq),
    semEquiv₃_fin2_iff_semEquiv₃₂] at h1
  refine hfin2 (hP_bind hφ fun x ↦ ?_) h1
  obtain ⟨i, hi⟩ := projectVar_eq_var p q x
  rw [hi]; exact hP_var i

/-- Over `Fin 2`, `p ∧ q` is not two-variable semantically equivalent to any formula built solely
from Kleene implication $\to_{\mathrm{K}}$. -/
theorem not_semEquiv₃₂_and_of_usesOnlyKimp {φ : PropFormula₃ (Fin 2)} (h : φ.UsesOnlyKimp) :
    ¬ SemEquiv₃₂ (.and (.var 0) (.var 1)) φ := fun heq ↦
  and_not_mem_familyS ((semEquiv₃₂_def _ _).mp heq ▸ fuzzyTruthSet₂_mem_familyS_of_usesOnlyKimp h)

/-- Over `Fin 2`, `p ∨ q` is not two-variable semantically equivalent to any formula built solely
from Kleene implication $\to_{\mathrm{K}}$. -/
theorem not_semEquiv₃₂_or_of_usesOnlyKimp {φ : PropFormula₃ (Fin 2)} (h : φ.UsesOnlyKimp) :
    ¬ SemEquiv₃₂ (.or (.var 0) (.var 1)) φ := fun heq ↦
  or_not_mem_familyS ((semEquiv₃₂_def _ _).mp heq ▸ fuzzyTruthSet₂_mem_familyS_of_usesOnlyKimp h)

/-- Over `Fin 2`, `p →_L q` is not two-variable semantically equivalent to any formula built
solely from Kleene implication $\to_{\mathrm{K}}$. -/
theorem not_semEquiv₃₂_limp_of_usesOnlyKimp {φ : PropFormula₃ (Fin 2)} (h : φ.UsesOnlyKimp) :
    ¬ SemEquiv₃₂ (.limp (.var 0) (.var 1)) φ := fun heq ↦
  limp_not_mem_familyS ((semEquiv₃₂_def _ _).mp heq ▸ fuzzyTruthSet₂_mem_familyS_of_usesOnlyKimp h)

/-- Over any variable type `V` with distinct `p ≠ q`, `p ∧ q` is not semantically equivalent to
any $\Phi_3$-formula built solely from $\to_{\mathrm{K}}$. -/
theorem not_semEquiv₃_and_of_usesOnlyKimp {V : Type*} (p q : V) (hpq : p ≠ q)
    {φ : PropFormula₃ V} (h : φ.UsesOnlyKimp) : ¬ SemEquiv₃ (.and (.var p) (.var q)) φ :=
  not_semEquiv₃_of_fin2 p q hpq (.and (.var p) (.var q)) (.and (.var 0) (.var 1))
    (fun _ hp hq ↦ by simp [hp, hq]) PropFormula₃.UsesOnlyKimp PropFormula₃.UsesOnlyKimp
    (fun _ ↦ trivial) (fun hφ hσ ↦ hφ.bind hσ) not_semEquiv₃₂_and_of_usesOnlyKimp h

/-- Over any variable type `V` with distinct `p ≠ q`, `p ∨ q` is not semantically equivalent to
any $\Phi_3$-formula built solely from $\to_{\mathrm{K}}$. -/
theorem not_semEquiv₃_or_of_usesOnlyKimp {V : Type*} (p q : V) (hpq : p ≠ q)
    {φ : PropFormula₃ V} (h : φ.UsesOnlyKimp) : ¬ SemEquiv₃ (.or (.var p) (.var q)) φ :=
  not_semEquiv₃_of_fin2 p q hpq (.or (.var p) (.var q)) (.or (.var 0) (.var 1))
    (fun _ hp hq ↦ by simp [hp, hq]) PropFormula₃.UsesOnlyKimp PropFormula₃.UsesOnlyKimp
    (fun _ ↦ trivial) (fun hφ hσ ↦ hφ.bind hσ) not_semEquiv₃₂_or_of_usesOnlyKimp h

/-- Over any variable type `V` with distinct `p ≠ q`, `p →_L q` is not semantically equivalent to
any $\Phi_3$-formula built solely from $\to_{\mathrm{K}}$. -/
theorem not_semEquiv₃_limp_of_usesOnlyKimp {V : Type*} (p q : V) (hpq : p ≠ q)
    {φ : PropFormula₃ V} (h : φ.UsesOnlyKimp) : ¬ SemEquiv₃ (.limp (.var p) (.var q)) φ :=
  not_semEquiv₃_of_fin2 p q hpq (.limp (.var p) (.var q)) (.limp (.var 0) (.var 1))
    (fun _ hp hq ↦ by simp [hp, hq]) PropFormula₃.UsesOnlyKimp PropFormula₃.UsesOnlyKimp
    (fun _ ↦ trivial) (fun hφ hσ ↦ hφ.bind hσ) not_semEquiv₃₂_limp_of_usesOnlyKimp h

/-! ### Relation-preserving fuzzy truth sets -/

/-- A two-variable fuzzy truth set `μ : FuzzySet.LFuzzySet TriVal (TriVal × TriVal)` preserves a
binary relation `R : TriVal → TriVal → Prop` if `R x₁ x₂` and `R y₁ y₂` imply
`R (μ (x₁, y₁)) (μ (x₂, y₂))`. -/
def PreservesRel (R : TriVal → TriVal → Prop)
    (μ : FuzzySet.LFuzzySet TriVal (TriVal × TriVal)) : Prop :=
  ∀ x₁ y₁ x₂ y₂, R x₁ x₂ → R y₁ y₂ → R (μ (x₁, y₁)) (μ (x₂, y₂))

/-- The family of all two-variable fuzzy truth sets preserving a binary relation `R` on
`TriVal`. -/
def preservesRelFamily (R : TriVal → TriVal → Prop) :
    Set (FuzzySet.LFuzzySet TriVal (TriVal × TriVal)) := {μ | PreservesRel R μ}

/-- Membership in `preservesRelFamily R` unfolds to `PreservesRel R`. -/
@[simp, grind =] lemma mem_preservesRelFamily_iff {R : TriVal → TriVal → Prop}
    {μ : FuzzySet.LFuzzySet TriVal (TriVal × TriVal)} :
    μ ∈ preservesRelFamily R ↔ PreservesRel R μ := Iff.rfl

/-- The first projection `⟦p⟧` preserves every binary relation `R`. -/
theorem preservesRel_var_zero (R : TriVal → TriVal → Prop) :
    PreservesRel R (fuzzyTruthSet₂ (.var 0)) := fun _ _ _ _ hx _ ↦ hx

/-- The second projection `⟦q⟧` preserves every binary relation `R`. -/
theorem preservesRel_var_one (R : TriVal → TriVal → Prop) :
    PreservesRel R (fuzzyTruthSet₂ (.var 1)) := fun _ _ _ _ _ hy ↦ hy

/-- A constant fuzzy truth set `⟨fun _ ↦ c⟩` preserves `R` whenever `R c c`. -/
theorem preservesRel_const {R : TriVal → TriVal → Prop} {c : TriVal} (hc : R c c) :
    PreservesRel R ⟨fun _ ↦ c⟩ := fun _ _ _ _ _ _ ↦ hc

/-- Pointwise complement `fuzzyCompl` preserves `R` whenever `TriVal.neg` preserves `R`. -/
theorem preservesRel_fuzzyCompl {R : TriVal → TriVal → Prop}
    (hneg : ∀ a b, R a b → R a.neg b.neg)
    {μ : FuzzySet.LFuzzySet TriVal (TriVal × TriVal)} (hμ : PreservesRel R μ) :
    PreservesRel R (fuzzyCompl μ) := fun x₁ y₁ x₂ y₂ hx hy ↦
  hneg _ _ (hμ x₁ y₁ x₂ y₂ hx hy)

/-- Pointwise meet `μ₁ ⊓ μ₂` preserves `R` whenever `TriVal.tand` preserves `R`. -/
theorem preservesRel_inf {R : TriVal → TriVal → Prop}
    (hand : ∀ a₁ b₁ a₂ b₂, R a₁ a₂ → R b₁ b₂ → R (a₁.tand b₁) (a₂.tand b₂))
    {μ₁ μ₂ : FuzzySet.LFuzzySet TriVal (TriVal × TriVal)}
    (h₁ : PreservesRel R μ₁) (h₂ : PreservesRel R μ₂) :
    PreservesRel R (μ₁ ⊓ μ₂) := fun x₁ y₁ x₂ y₂ hx hy ↦
  hand _ _ _ _ (h₁ x₁ y₁ x₂ y₂ hx hy) (h₂ x₁ y₁ x₂ y₂ hx hy)

/-- Pointwise join `μ₁ ⊔ μ₂` preserves `R` whenever `TriVal.tor` preserves `R`. -/
theorem preservesRel_sup {R : TriVal → TriVal → Prop}
    (hor : ∀ a₁ b₁ a₂ b₂, R a₁ a₂ → R b₁ b₂ → R (a₁.tor b₁) (a₂.tor b₂))
    {μ₁ μ₂ : FuzzySet.LFuzzySet TriVal (TriVal × TriVal)}
    (h₁ : PreservesRel R μ₁) (h₂ : PreservesRel R μ₂) :
    PreservesRel R (μ₁ ⊔ μ₂) := fun x₁ y₁ x₂ y₂ hx hy ↦
  hor _ _ _ _ (h₁ x₁ y₁ x₂ y₂ hx hy) (h₂ x₁ y₁ x₂ y₂ hx hy)

/-- Pointwise Kleene implication `fuzzyKimp` preserves `R` whenever `TriVal.kimp` preserves `R`. -/
theorem preservesRel_fuzzyKimp {R : TriVal → TriVal → Prop}
    (hkimp : ∀ a₁ b₁ a₂ b₂, R a₁ a₂ → R b₁ b₂ → R (a₁.kimp b₁) (a₂.kimp b₂))
    {μ₁ μ₂ : FuzzySet.LFuzzySet TriVal (TriVal × TriVal)}
    (h₁ : PreservesRel R μ₁) (h₂ : PreservesRel R μ₂) :
    PreservesRel R (fuzzyKimp μ₁ μ₂) := fun x₁ y₁ x₂ y₂ hx hy ↦
  hkimp _ _ _ _ (h₁ x₁ y₁ x₂ y₂ hx hy) (h₂ x₁ y₁ x₂ y₂ hx hy)

/-- Pointwise Łukasiewicz implication `fuzzyLimp` preserves `R` whenever `TriVal.limp` preserves
`R`. -/
theorem preservesRel_fuzzyLimp {R : TriVal → TriVal → Prop}
    (hlimp : ∀ a₁ b₁ a₂ b₂, R a₁ a₂ → R b₁ b₂ → R (a₁.limp b₁) (a₂.limp b₂))
    {μ₁ μ₂ : FuzzySet.LFuzzySet TriVal (TriVal × TriVal)}
    (h₁ : PreservesRel R μ₁) (h₂ : PreservesRel R μ₂) :
    PreservesRel R (fuzzyLimp μ₁ μ₂) := fun x₁ y₁ x₂ y₂ hx hy ↦
  hlimp _ _ _ _ (h₁ x₁ y₁ x₂ y₂ hx hy) (h₂ x₁ y₁ x₂ y₂ hx hy)

/-- Separation lemma: if `μ₁` preserves `R` while `μ₂` violates `R` at `(x₁, y₁)` and
`(x₂, y₂)`, then `μ₁ ≠ μ₂`. -/
theorem ne_of_preservesRel_of_not {R : TriVal → TriVal → Prop}
    {μ₁ μ₂ : FuzzySet.LFuzzySet TriVal (TriVal × TriVal)}
    (h₁ : PreservesRel R μ₁) (x₁ y₁ x₂ y₂ : TriVal)
    (hx : R x₁ x₂) (hy : R y₁ y₂) (hnot : ¬ R (μ₂ (x₁, y₁)) (μ₂ (x₂, y₂))) :
    μ₁ ≠ μ₂ := fun heq ↦ hnot (heq ▸ h₁ x₁ y₁ x₂ y₂ hx hy)

/-! ### Undefinability of conjunction via `{∨, →_K, →_L}` -/

/-- Predicate holding when a $\Phi_3$-formula is built solely from variables and the connectives
$\vee$, $\to_{\mathrm{K}}$, and $\to_{\mathrm{L}}$. -/
def PropFormula₃.UsesOnlyOrKimpLimp {V : Type*} : PropFormula₃ V → Prop
  | .var _ => True
  | .or φ ψ | .limp φ ψ | .kimp φ ψ => φ.UsesOnlyOrKimpLimp ∧ ψ.UsesOnlyOrKimpLimp
  | _ => False

/-- Unfolding characterization of `PropFormula₃.UsesOnlyOrKimpLimp`. -/
lemma PropFormula₃.usesOnlyOrKimpLimp_def {V : Type*} (φ : PropFormula₃ V) :
    φ.UsesOnlyOrKimpLimp ↔ match φ with
      | .var _ => True
      | .or ψ χ | .limp ψ χ | .kimp ψ χ => ψ.UsesOnlyOrKimpLimp ∧ χ.UsesOnlyOrKimpLimp
      | _ => False := by cases φ <;> rfl

/-- Variables satisfy `PropFormula₃.UsesOnlyOrKimpLimp`. -/
@[simp, grind =] lemma PropFormula₃.usesOnlyOrKimpLimp_var {V : Type*} (x : V) :
    (PropFormula₃.var x).UsesOnlyOrKimpLimp ↔ True := Iff.rfl

/-- Simultaneous substitution preserves `PropFormula₃.UsesOnlyOrKimpLimp`. -/
theorem PropFormula₃.UsesOnlyOrKimpLimp.bind {V W : Type*} {φ : PropFormula₃ V}
    (hφ : φ.UsesOnlyOrKimpLimp) {σ : V → PropFormula₃ W} (hσ : ∀ x, (σ x).UsesOnlyOrKimpLimp) :
    (φ.bind σ).UsesOnlyOrKimpLimp := by
  induction φ with
  | var x => exact hσ x
  | or ψ χ ihψ ihχ | limp ψ χ ihψ ihχ | kimp ψ χ ihψ ihχ => exact ⟨ihψ hφ.1, ihχ hφ.2⟩
  | _ => exact False.elim hφ

/-- Invariant relation `¬(a = 0 ∧ b = 0)` separating `{∨, →_K, →_L}` from `∧`. -/
def RelOrKimpLimp (a b : TriVal) : Prop := ¬(a = .zero ∧ b = .zero)

/-- Decidability of `RelOrKimpLimp`. -/
instance : DecidableRel RelOrKimpLimp :=
  fun a b ↦ inferInstanceAs (Decidable (¬(a = .zero ∧ b = .zero)))

private lemma relOrKimpLimp_tor : ∀ a₁ b₁ a₂ b₂,
    RelOrKimpLimp a₁ a₂ → RelOrKimpLimp b₁ b₂ → RelOrKimpLimp (a₁.tor b₁) (a₂.tor b₂) := by decide
private lemma relOrKimpLimp_kimp : ∀ a₁ b₁ a₂ b₂,
    RelOrKimpLimp a₁ a₂ → RelOrKimpLimp b₁ b₂ → RelOrKimpLimp (a₁.kimp b₁) (a₂.kimp b₂) := by decide
private lemma relOrKimpLimp_limp : ∀ a₁ b₁ a₂ b₂,
    RelOrKimpLimp a₁ a₂ → RelOrKimpLimp b₁ b₂ → RelOrKimpLimp (a₁.limp b₁) (a₂.limp b₂) := by decide

/-- Every two-variable $\Phi_3$-formula built solely from `{∨, →_K, →_L}` has its fuzzy truth set
in `preservesRelFamily RelOrKimpLimp`. -/
theorem preservesRel_orKimpLimp {φ : PropFormula₃ (Fin 2)} (h : φ.UsesOnlyOrKimpLimp) :
    PreservesRel RelOrKimpLimp (fuzzyTruthSet₂ φ) := by
  induction φ with
  | var i =>
    rcases i with ⟨_ | _ | n, hn⟩
    exacts [preservesRel_var_zero RelOrKimpLimp, preservesRel_var_one RelOrKimpLimp, by omega]
  | or ψ χ ihψ ihχ => exact preservesRel_sup relOrKimpLimp_tor (ihψ h.1) (ihχ h.2)
  | kimp ψ χ ihψ ihχ => exact preservesRel_fuzzyKimp relOrKimpLimp_kimp (ihψ h.1) (ihχ h.2)
  | limp ψ χ ihψ ihχ => exact preservesRel_fuzzyLimp relOrKimpLimp_limp (ihψ h.1) (ihχ h.2)
  | _ => exact False.elim h

/-- Over `Fin 2`, `p ∧ q` is not two-variable semantically equivalent to any formula built solely
from `{∨, →_K, →_L}`. -/
theorem not_semEquiv₃₂_and_of_usesOnlyOrKimpLimp {φ : PropFormula₃ (Fin 2)}
    (h : φ.UsesOnlyOrKimpLimp) : ¬ SemEquiv₃₂ (.and (.var 0) (.var 1)) φ := fun heq ↦
  ne_of_preservesRel_of_not (preservesRel_orKimpLimp h) .one .zero .zero .one
    (by decide) (by decide) (by simp [RelOrKimpLimp]) ((semEquiv₃₂_def _ _).mp heq).symm

/-- Over any variable type `V` with distinct `p ≠ q`, `p ∧ q` is not semantically equivalent to
any $\Phi_3$-formula built solely from `{∨, →_K, →_L}`. -/
theorem not_semEquiv₃_and_of_usesOnlyOrKimpLimp {V : Type*} (p q : V) (hpq : p ≠ q)
    {φ : PropFormula₃ V} (h : φ.UsesOnlyOrKimpLimp) : ¬ SemEquiv₃ (.and (.var p) (.var q)) φ :=
  not_semEquiv₃_of_fin2 p q hpq (.and (.var p) (.var q)) (.and (.var 0) (.var 1))
    (fun _ hp hq ↦ by simp [hp, hq]) PropFormula₃.UsesOnlyOrKimpLimp PropFormula₃.UsesOnlyOrKimpLimp
    (fun _ ↦ trivial) (fun hφ hσ ↦ hφ.bind hσ) not_semEquiv₃₂_and_of_usesOnlyOrKimpLimp h

/-! ### Undefinability of disjunction via `{∧, →_K}` -/

/-- Predicate holding when a $\Phi_3$-formula is built solely from variables and the connectives
$\wedge$ and $\to_{\mathrm{K}}$. -/
def PropFormula₃.UsesOnlyAndKimp {V : Type*} : PropFormula₃ V → Prop
  | .var _ => True | .and φ ψ | .kimp φ ψ => φ.UsesOnlyAndKimp ∧ ψ.UsesOnlyAndKimp | _ => False

/-- Unfolding characterization of `PropFormula₃.UsesOnlyAndKimp`. -/
lemma PropFormula₃.usesOnlyAndKimp_def {V : Type*} (φ : PropFormula₃ V) :
    φ.UsesOnlyAndKimp ↔ match φ with
      | .var _ => True | .and ψ χ | .kimp ψ χ => ψ.UsesOnlyAndKimp ∧ χ.UsesOnlyAndKimp
      | _ => False := by cases φ <;> rfl

/-- Variables satisfy `PropFormula₃.UsesOnlyAndKimp`. -/
@[simp, grind =] lemma PropFormula₃.usesOnlyAndKimp_var {V : Type*} (x : V) :
    (PropFormula₃.var x).UsesOnlyAndKimp ↔ True := Iff.rfl

/-- Simultaneous substitution preserves `PropFormula₃.UsesOnlyAndKimp`. -/
theorem PropFormula₃.UsesOnlyAndKimp.bind {V W : Type*} {φ : PropFormula₃ V}
    (hφ : φ.UsesOnlyAndKimp) {σ : V → PropFormula₃ W} (hσ : ∀ x, (σ x).UsesOnlyAndKimp) :
    (φ.bind σ).UsesOnlyAndKimp := by
  induction φ with
  | var x => exact hσ x
  | and ψ χ ihψ ihχ | kimp ψ χ ihψ ihχ => exact ⟨ihψ hφ.1, ihχ hφ.2⟩
  | _ => exact False.elim hφ

/-- Invariant relation `a ≠ 0 ∧ b ≠ 0 ∧ ¬(a = 1 ∧ b = 1)` separating `{∧, →_K}` from `∨`. -/
def RelAndKimp (a b : TriVal) : Prop := a ≠ .zero ∧ b ≠ .zero ∧ ¬(a = .one ∧ b = .one)

/-- Decidability of `RelAndKimp`. -/
instance : DecidableRel RelAndKimp :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ .zero ∧ b ≠ .zero ∧ ¬(a = .one ∧ b = .one)))

private lemma relAndKimp_tand : ∀ a₁ b₁ a₂ b₂,
    RelAndKimp a₁ a₂ → RelAndKimp b₁ b₂ → RelAndKimp (a₁.tand b₁) (a₂.tand b₂) := by decide
private lemma relAndKimp_kimp : ∀ a₁ b₁ a₂ b₂,
    RelAndKimp a₁ a₂ → RelAndKimp b₁ b₂ → RelAndKimp (a₁.kimp b₁) (a₂.kimp b₂) := by decide

/-- Every two-variable $\Phi_3$-formula built solely from `{∧, →_K}` has its fuzzy truth set in
`preservesRelFamily RelAndKimp`. -/
theorem preservesRel_andKimp {φ : PropFormula₃ (Fin 2)} (h : φ.UsesOnlyAndKimp) :
    PreservesRel RelAndKimp (fuzzyTruthSet₂ φ) := by
  induction φ with
  | var i =>
    rcases i with ⟨_ | _ | n, hn⟩
    exacts [preservesRel_var_zero RelAndKimp, preservesRel_var_one RelAndKimp, by omega]
  | and ψ χ ihψ ihχ => exact preservesRel_inf relAndKimp_tand (ihψ h.1) (ihχ h.2)
  | kimp ψ χ ihψ ihχ => exact preservesRel_fuzzyKimp relAndKimp_kimp (ihψ h.1) (ihχ h.2)
  | _ => exact False.elim h

/-- Over `Fin 2`, `p ∨ q` is not two-variable semantically equivalent to any formula built solely
from `{∧, →_K}`. -/
theorem not_semEquiv₃₂_or_of_usesOnlyAndKimp {φ : PropFormula₃ (Fin 2)}
    (h : φ.UsesOnlyAndKimp) : ¬ SemEquiv₃₂ (.or (.var 0) (.var 1)) φ := fun heq ↦
  ne_of_preservesRel_of_not (preservesRel_andKimp h) .half .one .one .half
    (by decide) (by decide) (by simp [RelAndKimp]) ((semEquiv₃₂_def _ _).mp heq).symm

/-- Over any variable type `V` with distinct `p ≠ q`, `p ∨ q` is not semantically equivalent to
any $\Phi_3$-formula built solely from `{∧, →_K}`. -/
theorem not_semEquiv₃_or_of_usesOnlyAndKimp {V : Type*} (p q : V) (hpq : p ≠ q)
    {φ : PropFormula₃ V} (h : φ.UsesOnlyAndKimp) : ¬ SemEquiv₃ (.or (.var p) (.var q)) φ :=
  not_semEquiv₃_of_fin2 p q hpq (.or (.var p) (.var q)) (.or (.var 0) (.var 1))
    (fun _ hp hq ↦ by simp [hp, hq]) PropFormula₃.UsesOnlyAndKimp PropFormula₃.UsesOnlyAndKimp
    (fun _ ↦ trivial) (fun hφ hσ ↦ hφ.bind hσ) not_semEquiv₃₂_or_of_usesOnlyAndKimp h

/-! ### Undefinability of Kleene implication via `{∧, ∨, →_L}` -/

/-- Predicate holding when a $\Phi_3$-formula is built solely from variables and the connectives
$\wedge$, $\vee$, and $\to_{\mathrm{L}}$. -/
def PropFormula₃.UsesOnlyAndOrLimp {V : Type*} : PropFormula₃ V → Prop
  | .var _ => True
  | .and φ ψ | .or φ ψ | .limp φ ψ => φ.UsesOnlyAndOrLimp ∧ ψ.UsesOnlyAndOrLimp
  | _ => False

/-- Unfolding characterization of `PropFormula₃.UsesOnlyAndOrLimp`. -/
lemma PropFormula₃.usesOnlyAndOrLimp_def {V : Type*} (φ : PropFormula₃ V) :
    φ.UsesOnlyAndOrLimp ↔ match φ with
      | .var _ => True
      | .and ψ χ | .or ψ χ | .limp ψ χ => ψ.UsesOnlyAndOrLimp ∧ χ.UsesOnlyAndOrLimp
      | _ => False := by cases φ <;> rfl

/-- Variables satisfy `PropFormula₃.UsesOnlyAndOrLimp`. -/
@[simp, grind =] lemma PropFormula₃.usesOnlyAndOrLimp_var {V : Type*} (x : V) :
    (PropFormula₃.var x).UsesOnlyAndOrLimp ↔ True := Iff.rfl

/-- Simultaneous substitution preserves `PropFormula₃.UsesOnlyAndOrLimp`. -/
theorem PropFormula₃.UsesOnlyAndOrLimp.bind {V W : Type*} {φ : PropFormula₃ V}
    (hφ : φ.UsesOnlyAndOrLimp) {σ : V → PropFormula₃ W} (hσ : ∀ x, (σ x).UsesOnlyAndOrLimp) :
    (φ.bind σ).UsesOnlyAndOrLimp := by
  induction φ with
  | var x => exact hσ x
  | and ψ χ ihψ ihχ | or ψ χ ihψ ihχ | limp ψ χ ihψ ihχ => exact ⟨ihψ hφ.1, ihχ hφ.2⟩
  | _ => exact False.elim hφ

/-- Invariant relation `(a = 0 ∧ b = 1/2) ∨ (a = 1 ∧ b = 1)` separating `{∧, ∨, →_L}` from
`→_K`. -/
def RelAndOrLimp (a b : TriVal) : Prop := (a = .zero ∧ b = .half) ∨ (a = .one ∧ b = .one)

/-- Decidability of `RelAndOrLimp`. -/
instance : DecidableRel RelAndOrLimp :=
  fun a b ↦ inferInstanceAs (Decidable ((a = .zero ∧ b = .half) ∨ (a = .one ∧ b = .one)))

private lemma relAndOrLimp_tand : ∀ a₁ b₁ a₂ b₂,
    RelAndOrLimp a₁ a₂ → RelAndOrLimp b₁ b₂ → RelAndOrLimp (a₁.tand b₁) (a₂.tand b₂) := by decide
private lemma relAndOrLimp_tor : ∀ a₁ b₁ a₂ b₂,
    RelAndOrLimp a₁ a₂ → RelAndOrLimp b₁ b₂ → RelAndOrLimp (a₁.tor b₁) (a₂.tor b₂) := by decide
private lemma relAndOrLimp_limp : ∀ a₁ b₁ a₂ b₂,
    RelAndOrLimp a₁ a₂ → RelAndOrLimp b₁ b₂ → RelAndOrLimp (a₁.limp b₁) (a₂.limp b₂) := by decide

/-- Every two-variable $\Phi_3$-formula built solely from `{∧, ∨, →_L}` has its fuzzy truth set
in `preservesRelFamily RelAndOrLimp`. -/
theorem preservesRel_andOrLimp {φ : PropFormula₃ (Fin 2)} (h : φ.UsesOnlyAndOrLimp) :
    PreservesRel RelAndOrLimp (fuzzyTruthSet₂ φ) := by
  induction φ with
  | var i =>
    rcases i with ⟨_ | _ | n, hn⟩
    exacts [preservesRel_var_zero RelAndOrLimp, preservesRel_var_one RelAndOrLimp, by omega]
  | and ψ χ ihψ ihχ => exact preservesRel_inf relAndOrLimp_tand (ihψ h.1) (ihχ h.2)
  | or ψ χ ihψ ihχ => exact preservesRel_sup relAndOrLimp_tor (ihψ h.1) (ihχ h.2)
  | limp ψ χ ihψ ihχ => exact preservesRel_fuzzyLimp relAndOrLimp_limp (ihψ h.1) (ihχ h.2)
  | _ => exact False.elim h

/-- Over `Fin 2`, `p →_K q` is not two-variable semantically equivalent to any formula built
solely from `{∧, ∨, →_L}`. -/
theorem not_semEquiv₃₂_kimp_of_usesOnlyAndOrLimp {φ : PropFormula₃ (Fin 2)}
    (h : φ.UsesOnlyAndOrLimp) : ¬ SemEquiv₃₂ (.kimp (.var 0) (.var 1)) φ := fun heq ↦
  ne_of_preservesRel_of_not (preservesRel_andOrLimp h) .zero .zero .half .half
    (by decide) (by decide) (by simp [RelAndOrLimp]) ((semEquiv₃₂_def _ _).mp heq).symm

/-- Over any variable type `V` with distinct `p ≠ q`, `p →_K q` is not semantically equivalent to
any $\Phi_3$-formula built solely from `{∧, ∨, →_L}`. -/
theorem not_semEquiv₃_kimp_of_usesOnlyAndOrLimp {V : Type*} (p q : V) (hpq : p ≠ q)
    {φ : PropFormula₃ V} (h : φ.UsesOnlyAndOrLimp) : ¬ SemEquiv₃ (.kimp (.var p) (.var q)) φ :=
  not_semEquiv₃_of_fin2 p q hpq (.kimp (.var p) (.var q)) (.kimp (.var 0) (.var 1))
    (fun _ hp hq ↦ by simp [hp, hq]) PropFormula₃.UsesOnlyAndOrLimp PropFormula₃.UsesOnlyAndOrLimp
    (fun _ ↦ trivial) (fun hφ hσ ↦ hφ.bind hσ) not_semEquiv₃₂_kimp_of_usesOnlyAndOrLimp h

/-! ### Undefinability of Łukasiewicz implication without and with constants -/

/-- Predicate holding when a $\Phi_3$-formula is built solely from variables and the connectives
$\neg$, $\wedge$, $\vee$, and $\to_{\mathrm{K}}$. -/
def PropFormula₃.UsesOnlyNegAndOrKimp {V : Type*} : PropFormula₃ V → Prop
  | .var _ => True
  | .neg φ => φ.UsesOnlyNegAndOrKimp
  | .and φ ψ | .or φ ψ | .kimp φ ψ => φ.UsesOnlyNegAndOrKimp ∧ ψ.UsesOnlyNegAndOrKimp
  | .limp _ _ => False

/-- Unfolding characterization of `PropFormula₃.UsesOnlyNegAndOrKimp`. -/
lemma PropFormula₃.usesOnlyNegAndOrKimp_def {V : Type*} (φ : PropFormula₃ V) :
    φ.UsesOnlyNegAndOrKimp ↔ match φ with
      | .var _ => True | .neg ψ => ψ.UsesOnlyNegAndOrKimp
      | .and ψ χ | .or ψ χ | .kimp ψ χ => ψ.UsesOnlyNegAndOrKimp ∧ χ.UsesOnlyNegAndOrKimp
      | .limp _ _ => False := by cases φ <;> rfl

/-- Variables satisfy `PropFormula₃.UsesOnlyNegAndOrKimp`. -/
@[simp, grind =] lemma PropFormula₃.usesOnlyNegAndOrKimp_var {V : Type*} (x : V) :
    (PropFormula₃.var x).UsesOnlyNegAndOrKimp ↔ True := Iff.rfl

/-- Simultaneous substitution preserves `PropFormula₃.UsesOnlyNegAndOrKimp`. -/
theorem PropFormula₃.UsesOnlyNegAndOrKimp.bind {V W : Type*} {φ : PropFormula₃ V}
    (hφ : φ.UsesOnlyNegAndOrKimp) {σ : V → PropFormula₃ W}
    (hσ : ∀ x, (σ x).UsesOnlyNegAndOrKimp) : (φ.bind σ).UsesOnlyNegAndOrKimp := by
  induction φ with
  | var x => exact hσ x
  | neg ψ ih => exact ih hφ
  | and ψ χ ihψ ihχ | or ψ χ ihψ ihχ | kimp ψ χ ihψ ihχ => exact ⟨ihψ hφ.1, ihχ hφ.2⟩
  | limp _ _ => exact False.elim hφ

/-- Under the all-`1/2` valuation `fun _ ↦ TriVal.half`, every formula using only
`{¬, ∧, ∨, →_K}` evaluates to `TriVal.half`. -/
theorem eval₃_all_half_of_usesOnlyNegAndOrKimp {V : Type*} {φ : PropFormula₃ V}
    (h : φ.UsesOnlyNegAndOrKimp) : eval₃ (fun _ ↦ .half) φ = .half := by
  induction φ with
  | var _ => rfl
  | neg ψ ih => rw [eval₃_neg, ih h, TriVal.neg_half]
  | and ψ χ ihψ ihχ => rw [eval₃_and, ihψ h.1, ihχ h.2, TriVal.tand_half_half]
  | or ψ χ ihψ ihχ => rw [eval₃_or, ihψ h.1, ihχ h.2, TriVal.tor_half_half]
  | limp _ _ => exact False.elim h
  | kimp ψ χ ihψ ihχ => rw [eval₃_kimp, ihψ h.1, ihχ h.2, TriVal.kimp_half_half]

/-- Direct valuation proof: `p →_L q` is not semantically equivalent to any formula built solely
from `{¬, ∧, ∨, →_K}` because the all-`1/2` valuation sends `p →_L q` to `1` while sending
every `{¬, ∧, ∨, →_K}`-formula to `1/2`. -/
theorem not_semEquiv₃_limp_of_usesOnlyNegAndOrKimp_of_half {V : Type*} (p q : V)
    {φ : PropFormula₃ V} (h : φ.UsesOnlyNegAndOrKimp) :
    ¬ SemEquiv₃ (.limp (.var p) (.var q)) φ := by
  rw [semEquiv₃_iff_forall_eval₃]
  intro heq
  have h1 := heq (fun _ ↦ .half)
  rw [eval₃_limp, eval₃_var, eval₃_var, TriVal.limp_half_half,
    eval₃_all_half_of_usesOnlyNegAndOrKimp h] at h1
  exact TriVal.noConfusion h1

/-- Invariant relation `a = b ∨ b = 1/2` separating `{¬, ∧, ∨, →_K}` (even with all three truth
constants `0, 1/2, 1`) from `→_L`. -/
def RelNegAndOrKimp (a b : TriVal) : Prop := a = b ∨ b = .half

/-- Decidability of `RelNegAndOrKimp`. -/
instance : DecidableRel RelNegAndOrKimp :=
  fun a b ↦ inferInstanceAs (Decidable (a = b ∨ b = .half))

private lemma relNegAndOrKimp_neg :
    ∀ a b, RelNegAndOrKimp a b → RelNegAndOrKimp a.neg b.neg := by decide
private lemma relNegAndOrKimp_tand : ∀ a₁ b₁ a₂ b₂,
    RelNegAndOrKimp a₁ a₂ → RelNegAndOrKimp b₁ b₂ →
      RelNegAndOrKimp (a₁.tand b₁) (a₂.tand b₂) := by decide
private lemma relNegAndOrKimp_tor : ∀ a₁ b₁ a₂ b₂,
    RelNegAndOrKimp a₁ a₂ → RelNegAndOrKimp b₁ b₂ →
      RelNegAndOrKimp (a₁.tor b₁) (a₂.tor b₂) := by decide
private lemma relNegAndOrKimp_kimp : ∀ a₁ b₁ a₂ b₂,
    RelNegAndOrKimp a₁ a₂ → RelNegAndOrKimp b₁ b₂ →
      RelNegAndOrKimp (a₁.kimp b₁) (a₂.kimp b₂) := by decide

/-- Every two-variable $\Phi_3$-formula built solely from `{¬, ∧, ∨, →_K}` has its fuzzy truth
set in `preservesRelFamily RelNegAndOrKimp`. -/
theorem preservesRel_negAndOrKimp {φ : PropFormula₃ (Fin 2)} (h : φ.UsesOnlyNegAndOrKimp) :
    PreservesRel RelNegAndOrKimp (fuzzyTruthSet₂ φ) := by
  induction φ with
  | var i =>
    rcases i with ⟨_ | _ | n, hn⟩
    exacts [preservesRel_var_zero RelNegAndOrKimp, preservesRel_var_one RelNegAndOrKimp, by omega]
  | neg ψ ih => exact preservesRel_fuzzyCompl relNegAndOrKimp_neg (ih h)
  | and ψ χ ihψ ihχ => exact preservesRel_inf relNegAndOrKimp_tand (ihψ h.1) (ihχ h.2)
  | or ψ χ ihψ ihχ => exact preservesRel_sup relNegAndOrKimp_tor (ihψ h.1) (ihχ h.2)
  | limp _ _ => exact False.elim h
  | kimp ψ χ ihψ ihχ => exact preservesRel_fuzzyKimp relNegAndOrKimp_kimp (ihψ h.1) (ihχ h.2)

/-- Over `Fin 2`, `p →_L q` is not two-variable semantically equivalent to any formula built
solely from `{¬, ∧, ∨, →_K}`. -/
theorem not_semEquiv₃₂_limp_of_usesOnlyNegAndOrKimp {φ : PropFormula₃ (Fin 2)}
    (h : φ.UsesOnlyNegAndOrKimp) : ¬ SemEquiv₃₂ (.limp (.var 0) (.var 1)) φ := fun heq ↦
  ne_of_preservesRel_of_not (preservesRel_negAndOrKimp h) .half .zero .half .half
    (by decide) (by decide) (by simp [RelNegAndOrKimp]) ((semEquiv₃₂_def _ _).mp heq).symm

/-- Over any variable type `V` with distinct `p ≠ q`, `p →_L q` is not semantically equivalent to
any $\Phi_3$-formula built solely from `{¬, ∧, ∨, →_K}`. -/
theorem not_semEquiv₃_limp_of_usesOnlyNegAndOrKimp {V : Type*} (p q : V) (hpq : p ≠ q)
    {φ : PropFormula₃ V} (h : φ.UsesOnlyNegAndOrKimp) :
    ¬ SemEquiv₃ (.limp (.var p) (.var q)) φ :=
  not_semEquiv₃_of_fin2 p q hpq (.limp (.var p) (.var q)) (.limp (.var 0) (.var 1))
    (fun _ hp hq ↦ by simp [hp, hq]) PropFormula₃.UsesOnlyNegAndOrKimp
    PropFormula₃.UsesOnlyNegAndOrKimp (fun _ ↦ trivial) (fun hφ hσ ↦ hφ.bind hσ)
    not_semEquiv₃₂_limp_of_usesOnlyNegAndOrKimp h

/-! ### Extended language with three-valued constants `0`, `1/2`, `1` -/

/-- Extended three-valued propositional language over variable type `V` with primitive truth
constants `const c` for `c : TriVal` (`0`, `1/2`, `1`). -/
inductive PropFormula₃Const (V : Type*) : Type _
  | var : V → PropFormula₃Const V
  | const : TriVal → PropFormula₃Const V
  | neg : PropFormula₃Const V → PropFormula₃Const V
  | and : PropFormula₃Const V → PropFormula₃Const V → PropFormula₃Const V
  | or : PropFormula₃Const V → PropFormula₃Const V → PropFormula₃Const V
  | limp : PropFormula₃Const V → PropFormula₃Const V → PropFormula₃Const V
  | kimp : PropFormula₃Const V → PropFormula₃Const V → PropFormula₃Const V
  deriving DecidableEq, Repr

/-- Default formula `PropFormula₃Const.var default` when `V` is inhabited. -/
instance {V : Type*} [Inhabited V] : Inhabited (PropFormula₃Const V) := ⟨.var default⟩

/-- Simultaneous variable substitution on `PropFormula₃Const`, leaving truth constants fixed. -/
def PropFormula₃Const.bind {V W : Type*} (φ : PropFormula₃Const V)
    (σ : V → PropFormula₃Const W) : PropFormula₃Const W :=
  match φ with
  | .var x => σ x
  | .const c => .const c
  | .neg ψ => .neg (ψ.bind σ)
  | .and ψ₁ ψ₂ => .and (ψ₁.bind σ) (ψ₂.bind σ)
  | .or ψ₁ ψ₂ => .or (ψ₁.bind σ) (ψ₂.bind σ)
  | .limp ψ₁ ψ₂ => .limp (ψ₁.bind σ) (ψ₂.bind σ)
  | .kimp ψ₁ ψ₂ => .kimp (ψ₁.bind σ) (ψ₂.bind σ)

/-- Substitution on `var x`. -/
@[simp, grind =] lemma PropFormula₃Const.bind_var {V W : Type*} (x : V)
    (σ : V → PropFormula₃Const W) : (PropFormula₃Const.var x).bind σ = σ x := rfl
/-- Substitution on `const c`. -/
@[simp, grind =] lemma PropFormula₃Const.bind_const {V W : Type*} (c : TriVal)
    (σ : V → PropFormula₃Const W) : (PropFormula₃Const.const c).bind σ = .const c := rfl
/-- Substitution on `neg`. -/
@[simp, grind =] lemma PropFormula₃Const.bind_neg {V W : Type*} (ψ : PropFormula₃Const V)
    (σ : V → PropFormula₃Const W) : (PropFormula₃Const.neg ψ).bind σ = .neg (ψ.bind σ) := rfl
namespace PropFormula₃Const
/-- Substitution on `and`. -/
@[simp, grind =] lemma bind_and {V W : Type*} (ψ₁ ψ₂ : PropFormula₃Const V)
    (σ : V → PropFormula₃Const W) : (and ψ₁ ψ₂).bind σ = and (ψ₁.bind σ) (ψ₂.bind σ) := rfl
/-- Substitution on `or`. -/
@[simp, grind =] lemma bind_or {V W : Type*} (ψ₁ ψ₂ : PropFormula₃Const V)
    (σ : V → PropFormula₃Const W) : (or ψ₁ ψ₂).bind σ = or (ψ₁.bind σ) (ψ₂.bind σ) := rfl
/-- Substitution on `limp`. -/
@[simp, grind =] lemma bind_limp {V W : Type*} (ψ₁ ψ₂ : PropFormula₃Const V)
    (σ : V → PropFormula₃Const W) : (limp ψ₁ ψ₂).bind σ = limp (ψ₁.bind σ) (ψ₂.bind σ) := rfl
/-- Substitution on `kimp`. -/
@[simp, grind =] lemma bind_kimp {V W : Type*} (ψ₁ ψ₂ : PropFormula₃Const V)
    (σ : V → PropFormula₃Const W) : (kimp ψ₁ ψ₂).bind σ = kimp (ψ₁.bind σ) (ψ₂.bind σ) := rfl
end PropFormula₃Const

/-- Three-valued evaluation of `PropFormula₃Const V` under a valuation `v : V → TriVal`. -/
def eval₃Const {V : Type*} (v : V → TriVal) : PropFormula₃Const V → TriVal
  | .var x => v x | .const c => c | .neg ψ => (eval₃Const v ψ).neg
  | .and ψ₁ ψ₂ => (eval₃Const v ψ₁).tand (eval₃Const v ψ₂)
  | .or ψ₁ ψ₂ => (eval₃Const v ψ₁).tor (eval₃Const v ψ₂)
  | .limp ψ₁ ψ₂ => (eval₃Const v ψ₁).limp (eval₃Const v ψ₂)
  | .kimp ψ₁ ψ₂ => (eval₃Const v ψ₁).kimp (eval₃Const v ψ₂)

/-- Evaluation of `var x`. -/
@[simp, grind =] lemma eval₃Const_var {V : Type*} (v : V → TriVal) (x : V) :
    eval₃Const v (.var x) = v x := rfl
/-- Evaluation of `const c`. -/
@[simp, grind =] lemma eval₃Const_const {V : Type*} (v : V → TriVal) (c : TriVal) :
    eval₃Const v (.const c) = c := rfl
/-- Evaluation of `neg`. -/
@[simp, grind =] lemma eval₃Const_neg {V : Type*} (v : V → TriVal) (ψ : PropFormula₃Const V) :
    eval₃Const v (.neg ψ) = (eval₃Const v ψ).neg := rfl
/-- Evaluation of `and`. -/
@[simp, grind =] lemma eval₃Const_and {V : Type*} (v : V → TriVal) (ψ₁ ψ₂ : PropFormula₃Const V) :
    eval₃Const v (.and ψ₁ ψ₂) = (eval₃Const v ψ₁).tand (eval₃Const v ψ₂) := rfl
/-- Evaluation of `or`. -/
@[simp, grind =] lemma eval₃Const_or {V : Type*} (v : V → TriVal) (ψ₁ ψ₂ : PropFormula₃Const V) :
    eval₃Const v (.or ψ₁ ψ₂) = (eval₃Const v ψ₁).tor (eval₃Const v ψ₂) := rfl
/-- Evaluation of `limp`. -/
@[simp, grind =] lemma eval₃Const_limp {V : Type*} (v : V → TriVal) (ψ₁ ψ₂ : PropFormula₃Const V) :
    eval₃Const v (.limp ψ₁ ψ₂) = (eval₃Const v ψ₁).limp (eval₃Const v ψ₂) := rfl
/-- Evaluation of `kimp`. -/
@[simp, grind =] lemma eval₃Const_kimp {V : Type*} (v : V → TriVal) (ψ₁ ψ₂ : PropFormula₃Const V) :
    eval₃Const v (.kimp ψ₁ ψ₂) = (eval₃Const v ψ₁).kimp (eval₃Const v ψ₂) := rfl

/-- Evaluation commutes with simultaneous substitution `PropFormula₃Const.bind`. -/
@[simp, grind =] theorem eval₃Const_bind {V W : Type*} (w : W → TriVal)
    (φ : PropFormula₃Const V) (σ : V → PropFormula₃Const W) :
    eval₃Const w (φ.bind σ) = eval₃Const (fun x ↦ eval₃Const w (σ x)) φ := by
  induction φ <;> simp [*]

/-- The fuzzy truth set `⟦φ⟧` of `φ : PropFormula₃Const V`. -/
def fuzzyTruthSetConst {V : Type*} (φ : PropFormula₃Const V) :
    FuzzySet.LFuzzySet TriVal (V → TriVal) := ⟨fun v ↦ eval₃Const v φ⟩

/-- Definitional unfolding of `fuzzyTruthSetConst`. -/
lemma fuzzyTruthSetConst_def {V : Type*} (φ : PropFormula₃Const V) :
    fuzzyTruthSetConst φ = ⟨fun v ↦ eval₃Const v φ⟩ := rfl

/-- Pointwise evaluation of `fuzzyTruthSetConst φ`. -/
@[simp, grind =] lemma fuzzyTruthSetConst_apply {V : Type*} (φ : PropFormula₃Const V)
    (v : V → TriVal) : fuzzyTruthSetConst φ v = eval₃Const v φ := rfl

/-- The two-variable fuzzy truth set `⟦φ⟧` of `φ : PropFormula₃Const (Fin 2)`. -/
def fuzzyTruthSet₂Const (φ : PropFormula₃Const (Fin 2)) :
    FuzzySet.LFuzzySet TriVal (TriVal × TriVal) :=
  ⟨fun p ↦ eval₃Const (Fin.cases p.1 (fun _ ↦ p.2)) φ⟩

/-- Definitional unfolding of `fuzzyTruthSet₂Const`. -/
lemma fuzzyTruthSet₂Const_def (φ : PropFormula₃Const (Fin 2)) :
    fuzzyTruthSet₂Const φ = ⟨fun p ↦ eval₃Const (Fin.cases p.1 (fun _ ↦ p.2)) φ⟩ := rfl

/-- Pointwise evaluation of `fuzzyTruthSet₂Const φ`. -/
@[simp, grind =] lemma fuzzyTruthSet₂Const_apply (φ : PropFormula₃Const (Fin 2))
    (p : TriVal × TriVal) :
    fuzzyTruthSet₂Const φ p = eval₃Const (Fin.cases p.1 (fun _ ↦ p.2)) φ := rfl

/-- Semantic equivalence of two formulae in `PropFormula₃Const V`. -/
def SemEquiv₃Const {V : Type*} (φ ψ : PropFormula₃Const V) : Prop :=
  fuzzyTruthSetConst φ = fuzzyTruthSetConst ψ

/-- Definitional unfolding of `SemEquiv₃Const`. -/
lemma semEquiv₃Const_def {V : Type*} (φ ψ : PropFormula₃Const V) :
    SemEquiv₃Const φ ψ ↔ fuzzyTruthSetConst φ = fuzzyTruthSetConst ψ := Iff.rfl

/-- Pointwise evaluation characterization of `SemEquiv₃Const`. -/
theorem semEquiv₃Const_iff_forall_eval₃Const {V : Type*} {φ ψ : PropFormula₃Const V} :
    SemEquiv₃Const φ ψ ↔ ∀ v : V → TriVal, eval₃Const v φ = eval₃Const v ψ :=
  ⟨fun h v ↦ congr_fun (congr_arg FuzzySet.LFuzzySet.memGrade h) v,
    fun h ↦ FuzzySet.LFuzzySet.ext (funext h)⟩

namespace SemEquiv₃Const
/-- Reflexivity of `SemEquiv₃Const`. -/
@[refl] theorem refl {V : Type*} (φ : PropFormula₃Const V) : SemEquiv₃Const φ φ := rfl
/-- Symmetry of `SemEquiv₃Const`. -/
@[symm] theorem symm {V : Type*} {φ ψ : PropFormula₃Const V}
    (h : SemEquiv₃Const φ ψ) : SemEquiv₃Const ψ φ := Eq.symm h
/-- Transitivity of `SemEquiv₃Const`. -/
@[trans] theorem trans {V : Type*} {φ ψ χ : PropFormula₃Const V}
    (h₁ : SemEquiv₃Const φ ψ) (h₂ : SemEquiv₃Const ψ χ) : SemEquiv₃Const φ χ := Eq.trans h₁ h₂
/-- `SemEquiv₃Const` is preserved under simultaneous substitution `PropFormula₃Const.bind`. -/
theorem bind {V W : Type*} {φ ψ : PropFormula₃Const V}
    (h : SemEquiv₃Const φ ψ) (σ : V → PropFormula₃Const W) :
    SemEquiv₃Const (φ.bind σ) (ψ.bind σ) := by
  rw [semEquiv₃Const_iff_forall_eval₃Const] at h ⊢
  intro w; simp only [eval₃Const_bind]; exact h (fun x ↦ eval₃Const w (σ x))
end SemEquiv₃Const

/-- Two-variable semantic equivalence for formulae in `PropFormula₃Const (Fin 2)`. -/
def SemEquiv₃₂Const (φ ψ : PropFormula₃Const (Fin 2)) : Prop :=
  fuzzyTruthSet₂Const φ = fuzzyTruthSet₂Const ψ

/-- Definitional unfolding of `SemEquiv₃₂Const`. -/
lemma semEquiv₃₂Const_def (φ ψ : PropFormula₃Const (Fin 2)) :
    SemEquiv₃₂Const φ ψ ↔ fuzzyTruthSet₂Const φ = fuzzyTruthSet₂Const ψ := Iff.rfl

/-- On `PropFormula₃Const (Fin 2)`, `SemEquiv₃Const` coincides with `SemEquiv₃₂Const`. -/
theorem semEquiv₃Const_fin2_iff_semEquiv₃₂Const {φ ψ : PropFormula₃Const (Fin 2)} :
    SemEquiv₃Const φ ψ ↔ SemEquiv₃₂Const φ ψ := by
  rw [semEquiv₃Const_iff_forall_eval₃Const, semEquiv₃₂Const_def]
  refine ⟨fun h ↦ FuzzySet.LFuzzySet.ext (funext fun ⟨b₁, b₂⟩ ↦ h _), fun h v ↦ ?_⟩
  have hv : v = Fin.cases (v 0) (fun _ ↦ v 1) := by ext i; fin_cases i <;> rfl
  rw [hv]; exact congr_fun (congr_arg FuzzySet.LFuzzySet.memGrade h) (v 0, v 1)

/-- Predicate holding when a formula in `PropFormula₃Const V` uses only variables, the truth
constants `0, 1/2, 1`, and the connectives $\neg$, $\wedge$, $\vee$, and $\to_{\mathrm{K}}$. -/
def PropFormula₃Const.UsesOnlyNegAndOrKimp {V : Type*} : PropFormula₃Const V → Prop
  | .var _ | .const _ => True | .neg φ => φ.UsesOnlyNegAndOrKimp
  | .and φ ψ | .or φ ψ | .kimp φ ψ => φ.UsesOnlyNegAndOrKimp ∧ ψ.UsesOnlyNegAndOrKimp
  | .limp _ _ => False

/-- Unfolding characterization of `PropFormula₃Const.UsesOnlyNegAndOrKimp`. -/
lemma PropFormula₃Const.usesOnlyNegAndOrKimp_def {V : Type*} (φ : PropFormula₃Const V) :
    φ.UsesOnlyNegAndOrKimp ↔ match φ with
      | .var _ | .const _ => True | .neg ψ => ψ.UsesOnlyNegAndOrKimp
      | .and ψ χ | .or ψ χ | .kimp ψ χ => ψ.UsesOnlyNegAndOrKimp ∧ χ.UsesOnlyNegAndOrKimp
      | .limp _ _ => False := by cases φ <;> rfl

/-- Variables satisfy `PropFormula₃Const.UsesOnlyNegAndOrKimp`. -/
@[simp, grind =] lemma PropFormula₃Const.usesOnlyNegAndOrKimp_var {V : Type*} (x : V) :
    (PropFormula₃Const.var x).UsesOnlyNegAndOrKimp ↔ True := Iff.rfl

/-- Truth constants satisfy `PropFormula₃Const.UsesOnlyNegAndOrKimp`. -/
@[simp, grind =] lemma PropFormula₃Const.usesOnlyNegAndOrKimp_const {V : Type*} (c : TriVal) :
    (@PropFormula₃Const.const V c).UsesOnlyNegAndOrKimp ↔ True := Iff.rfl

/-- Simultaneous substitution preserves `PropFormula₃Const.UsesOnlyNegAndOrKimp`. -/
theorem PropFormula₃Const.UsesOnlyNegAndOrKimp.bind {V W : Type*} {φ : PropFormula₃Const V}
    (hφ : φ.UsesOnlyNegAndOrKimp) {σ : V → PropFormula₃Const W}
    (hσ : ∀ x, (σ x).UsesOnlyNegAndOrKimp) : (φ.bind σ).UsesOnlyNegAndOrKimp := by
  induction φ with
  | var x => exact hσ x
  | const _ => trivial
  | neg ψ ih => exact ih hφ
  | and ψ χ ihψ ihχ | or ψ χ ihψ ihχ | kimp ψ χ ihψ ihχ => exact ⟨ihψ hφ.1, ihχ hφ.2⟩
  | limp _ _ => exact False.elim hφ

/-- Every two-variable formula in `PropFormula₃Const (Fin 2)` built from `{¬, ∧, ∨, →_K}` and
constants `0, 1/2, 1` has its fuzzy truth set in `preservesRelFamily RelNegAndOrKimp`. -/
theorem preservesRel_const_negAndOrKimp {φ : PropFormula₃Const (Fin 2)}
    (h : φ.UsesOnlyNegAndOrKimp) : PreservesRel RelNegAndOrKimp (fuzzyTruthSet₂Const φ) := by
  induction φ with
  | var i =>
    rcases i with ⟨_ | _ | n, hn⟩
    · exact fun x₁ y₁ x₂ y₂ hx _ ↦ by simpa using hx
    · exact fun x₁ y₁ x₂ y₂ _ hy ↦ hy
    · omega
  | const c => exact fun _ _ _ _ _ _ ↦ Or.inl rfl
  | neg ψ ih => exact preservesRel_fuzzyCompl relNegAndOrKimp_neg (ih h)
  | and ψ χ ihψ ihχ => exact preservesRel_inf relNegAndOrKimp_tand (ihψ h.1) (ihχ h.2)
  | or ψ χ ihψ ihχ => exact preservesRel_sup relNegAndOrKimp_tor (ihψ h.1) (ihχ h.2)
  | limp _ _ => exact False.elim h
  | kimp ψ χ ihψ ihχ => exact preservesRel_fuzzyKimp relNegAndOrKimp_kimp (ihψ h.1) (ihχ h.2)

/-- Over `Fin 2`, `p →_L q` is not two-variable semantically equivalent to any formula in
`PropFormula₃Const (Fin 2)` built from `{¬, ∧, ∨, →_K}` and truth constants `0, 1/2, 1`. -/
theorem not_semEquiv₃₂Const_limp_of_usesOnlyNegAndOrKimp {φ : PropFormula₃Const (Fin 2)}
    (h : φ.UsesOnlyNegAndOrKimp) : ¬ SemEquiv₃₂Const (.limp (.var 0) (.var 1)) φ := fun heq ↦
  ne_of_preservesRel_of_not (preservesRel_const_negAndOrKimp h) .half .zero .half .half
    (by decide) (by decide) (by
      rw [fuzzyTruthSet₂Const_apply, fuzzyTruthSet₂Const_apply, eval₃Const_limp, eval₃Const_limp,
        eval₃Const_var, eval₃Const_var, eval₃Const_var, eval₃Const_var]
      decide) ((semEquiv₃₂Const_def _ _).mp heq).symm

/-- Over `Fin 2`, `p →_L q` is not semantically equivalent to any formula in
`PropFormula₃Const (Fin 2)` built from `{¬, ∧, ∨, →_K}` and truth constants `0, 1/2, 1`. -/
theorem not_semEquiv₃Const_limp_fin2_of_usesOnlyNegAndOrKimp {φ : PropFormula₃Const (Fin 2)}
    (h : φ.UsesOnlyNegAndOrKimp) : ¬ SemEquiv₃Const (.limp (.var 0) (.var 1)) φ :=
  fun heq ↦ not_semEquiv₃₂Const_limp_of_usesOnlyNegAndOrKimp h
    (semEquiv₃Const_fin2_iff_semEquiv₃₂Const.mp heq)

private def projectVarConst {V : Type*} [DecidableEq V] (p q x : V) :
    PropFormula₃Const (Fin 2) :=
  if x = p then .var 0 else if x = q then .var 1 else .var 0

/-- Over any variable type `V` with distinct `p ≠ q`, `p →_L q` is not semantically equivalent to
any formula in `PropFormula₃Const V` built from `{¬, ∧, ∨, →_K}` and truth constants
`0, 1/2, 1`. -/
theorem not_semEquiv₃Const_limp_of_usesOnlyNegAndOrKimp {V : Type*} (p q : V) (hpq : p ≠ q)
    {φ : PropFormula₃Const V} (h : φ.UsesOnlyNegAndOrKimp) :
    ¬ SemEquiv₃Const (.limp (.var p) (.var q)) φ := by
  classical
  intro heq
  have hp : projectVarConst p q p = .var 0 := by simp [projectVarConst]
  have hq : projectVarConst p q q = .var 1 := by simp [projectVarConst, hpq.symm]
  have h1 := heq.bind (projectVarConst p q)
  rw [PropFormula₃Const.bind_limp, PropFormula₃Const.bind_var, PropFormula₃Const.bind_var,
    hp, hq] at h1
  refine not_semEquiv₃Const_limp_fin2_of_usesOnlyNegAndOrKimp (h.bind fun x ↦ ?_) h1
  dsimp only [projectVarConst]; split_ifs <;> simp

end Papers.arxiv_2208_04422
