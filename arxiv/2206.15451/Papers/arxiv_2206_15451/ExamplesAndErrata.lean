module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nohra Hage, "A super
   Robinson-Schensted-Knuth correspondence with symmetry and the super Littlewood-Richardson
   rule", arXiv:2206.15451v3, https://arxiv.org/abs/2206.15451v3, DOI:
   https://doi.org/10.1007/s10801-026-01524-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_15451.LittlewoodRichardson
public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic

import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Worked Examples and Formalization Notes

Formalization of the worked examples from Sections 2.2 and 4.2 of Nohra Hage, "A super
Robinson-Schensted-Knuth correspondence with symmetry and the super Littlewood-Richardson rule"
(`arXiv:2206.15451v3`), together with compiling witnesses for the notes documented in
`Papers/arxiv_2206_15451/README.md` (`## Formalization Notes`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Section 2.2 worked trace (`Section22WorkedExample`)**:
   verifies all 17 intermediate insertion/recording states for
   `w = [2, 4, 2, 1, 4, 5, 6, 3, 5, 6, 4, 3, 1, 5, 4, 1]` over `{1..6}` with `Σ₀ = {1, 3, 4}`
   (`SuperRSK.tex:846-1165`).
2. **Monomial examples (`MonomialExamples`)**:
   verifies the image monomials under `placticToMvPolynomial` for `Ex:RSKExample1` and
   `Ex:RSKExample2` (`SuperRSK.tex:4030-4040`), together with `ex2_T_monomial_ne_paper` showing
   that `SuperRSK.tex:4037` prints $x_2^2$ instead of $x_2^3$ in $x^{\T(w)}$.
3. **Super Littlewood--Richardson example (`ExSuperLRExample`, `Ex:SuperLRExample`,
   `SuperRSK.tex:4115-4214`)**:
   - constructs all 11 classical Littlewood--Richardson skew tableaux `LR((2,1), (3,1,1))`,
   - proves `exLR_lrTableau_card` classifying `Nat.card (TauCeti.LRTableau lam311 (ofPartition κ)
     mu21)` for every `κ : (8 : ℕ).Partition` (summing to `11`) and compares literal column
     reading versus `colReading.reverse.IsLatticeWord`,
   - proves `exLR_nonempty_outer`, `exLR_superLRCoeff_eq` for all `κ : (8 : ℕ).Partition`, and
     the exact 10-term expansion of `S_{(3,1,1)} S_{(2,1)}` in `R_Σ` and `ℤ[X]`.
4. **Single-occurrence witness (`WorkedNotesWitness`)**:
   - `errata_largestSmallest_single_occ` for `L:SuperplacticLargestSmallest`
     (`SuperRSK.tex:1240-1252`).

## Source correspondence

- `SuperRSK.tex`: Section 2.2 example (lines 846--1165), Section 2.3
  Lemma `L:SuperplacticLargestSmallest` (lines 1240--1252), and Section 4.2 (`SuperRSK.tex`,
  lines 4030--4040 and `Ex:SuperLRExample`, lines 4115--4214).
-/

public section

namespace Papers.arxiv_2206_15451

open SuperPlactic TauCeti List

/-! ### Section 2.2 Worked Robinson--Schensted Trace -/

section Section22WorkedExample

/-- Parity on `ℕ` for the Section 2.2 worked example (`SuperRSK.tex:847`):
`Σ₀ = {1, 3, 4}` (even) and `Σ₁ = {2, 5, 6}` (odd). -/
@[expose] def ex22Eps (k : ℕ) : ZMod 2 := if k = 1 ∨ k = 3 ∨ k = 4 then 0 else 1

/-- Decidable equality bridge for `ex22Eps` evaluation. -/
theorem ex22Eps_def (k : ℕ) :
    ex22Eps k = if k = 1 ∨ k = 3 ∨ k = 4 then 0 else 1 := rfl

/-- The 16-letter input word `w = 2421456356431541` (`SuperRSK.tex:847`). -/
def ex22W : List ℕ := [2, 4, 2, 1, 4, 5, 6, 3, 5, 6, 4, 3, 1, 5, 4, 1]

/-- Explicit unfolding of `ex22W`. -/
theorem ex22W_def : ex22W = [2, 4, 2, 1, 4, 5, 6, 3, 5, 6, 4, 3, 1, 5, 4, 1] := by
  unfold ex22W; rfl

/-- All 17 intermediate `(T_k, recording_k)` states from `SuperRSK.tex:849-1164`. -/
def ex22ExpectedTrace : List (List (List ℕ) × List ℕ) :=
  [([], []),
   ([[2]], [0]),
   ([[2, 4]], [0, 0]),
   ([[2, 4], [2]], [0, 0, 1]),
   ([[1, 4], [2], [2]], [0, 0, 1, 2]),
   ([[1, 4, 4], [2], [2]], [0, 0, 1, 2, 0]),
   ([[1, 4, 4, 5], [2], [2]], [0, 0, 1, 2, 0, 0]),
   ([[1, 4, 4, 5, 6], [2], [2]], [0, 0, 1, 2, 0, 0, 0]),
   ([[1, 3, 4, 5, 6], [2, 4], [2]], [0, 0, 1, 2, 0, 0, 0, 1]),
   ([[1, 3, 4, 5, 6], [2, 4, 5], [2]], [0, 0, 1, 2, 0, 0, 0, 1, 1]),
   ([[1, 3, 4, 5, 6], [2, 4, 5, 6], [2]], [0, 0, 1, 2, 0, 0, 0, 1, 1, 1]),
   ([[1, 3, 4, 4, 6], [2, 4, 5, 6], [2, 5]], [0, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2]),
   ([[1, 3, 3, 4, 6], [2, 4, 4, 6], [2, 5], [5]],
     [0, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 3]),
   ([[1, 1, 3, 4, 6], [2, 3, 4, 6], [2, 4], [5], [5]],
     [0, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 3, 4]),
   ([[1, 1, 3, 4, 5], [2, 3, 4, 6], [2, 4, 6], [5], [5]],
     [0, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 3, 4, 2]),
   ([[1, 1, 3, 4, 4], [2, 3, 4, 5], [2, 4, 6], [5, 6], [5]],
     [0, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 3, 4, 2, 3]),
   ([[1, 1, 1, 4, 4], [2, 3, 3, 5], [2, 4, 4], [5, 6], [5, 6]],
     [0, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 3, 4, 2, 3, 4])]

/-- Explicit unfolding of `ex22ExpectedTrace`. -/
theorem ex22ExpectedTrace_def : ex22ExpectedTrace =
    [([], []),
     ([[2]], [0]),
     ([[2, 4]], [0, 0]),
     ([[2, 4], [2]], [0, 0, 1]),
     ([[1, 4], [2], [2]], [0, 0, 1, 2]),
     ([[1, 4, 4], [2], [2]], [0, 0, 1, 2, 0]),
     ([[1, 4, 4, 5], [2], [2]], [0, 0, 1, 2, 0, 0]),
     ([[1, 4, 4, 5, 6], [2], [2]], [0, 0, 1, 2, 0, 0, 0]),
     ([[1, 3, 4, 5, 6], [2, 4], [2]], [0, 0, 1, 2, 0, 0, 0, 1]),
     ([[1, 3, 4, 5, 6], [2, 4, 5], [2]], [0, 0, 1, 2, 0, 0, 0, 1, 1]),
     ([[1, 3, 4, 5, 6], [2, 4, 5, 6], [2]], [0, 0, 1, 2, 0, 0, 0, 1, 1, 1]),
     ([[1, 3, 4, 4, 6], [2, 4, 5, 6], [2, 5]], [0, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2]),
     ([[1, 3, 3, 4, 6], [2, 4, 4, 6], [2, 5], [5]],
       [0, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 3]),
     ([[1, 1, 3, 4, 6], [2, 3, 4, 6], [2, 4], [5], [5]],
       [0, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 3, 4]),
     ([[1, 1, 3, 4, 5], [2, 3, 4, 6], [2, 4, 6], [5], [5]],
       [0, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 3, 4, 2]),
     ([[1, 1, 3, 4, 4], [2, 3, 4, 5], [2, 4, 6], [5, 6], [5]],
       [0, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 3, 4, 2, 3]),
     ([[1, 1, 1, 4, 4], [2, 3, 3, 5], [2, 4, 4], [5, 6], [5, 6]],
       [0, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 3, 4, 2, 3, 4])] := by
  unfold ex22ExpectedTrace; rfl

/-- Step-by-step verification of all 17 pairs `(T_k, recording_k)` in the Section 2.2 worked
example (`SuperRSK.tex:846-1165`). -/
theorem ex22_superRS_trace :
    (List.range 17).map (fun k ↦ superRS ex22Eps (ex22W.take k)) = ex22ExpectedTrace := by
  rw [ex22W_def, ex22ExpectedTrace_def]; decide

/-- Diagram-level final `(T(w), Q(w))` and round-trip recovery for the Section 2.2 example. -/
theorem ex22_rsAlgo_final :
    (rsAlgo ex22Eps ex22W).2.1.toRows =
      [[1, 1, 1, 4, 4], [2, 3, 3, 5], [2, 4, 4], [5, 6], [5, 6]] ∧
    (rsAlgo ex22Eps ex22W).2.2.rowWord =
      [0, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 3, 4, 2, 3, 4] ∧
    (rsAlgo ex22Eps ex22W).1.rowLens = [5, 4, 3, 2, 2] ∧
    reverseRSAlgo ex22Eps (rsCorrespondence ex22Eps ex22W) = ex22W := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rsAlgo_snd_fst_toRows, ex22W_def]; decide
  · rw [rsAlgo_snd_snd_rowWord, ex22W_def]; decide
  · rw [rsAlgo_fst, SuperTableau.rowLens_wordShape, ex22W_def]; decide
  · rw [rsCorrespondence_apply, reverseRSAlgo_rsAlgo]

end Section22WorkedExample

/-! ### Monomial Examples under `placticToMvPolynomial` -/

section MonomialExamples

private theorem placticToMvPolynomial_superRSK_T {α₁ α₂ : Type*}
    [LinearOrder α₂] (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    placticToMvPolynomial ε₂
        (MonoidAlgebra.single (tableauToPlactic (superRSK_T ε₂ w)) 1) =
      ((w.map Prod.snd).map MvPolynomial.X).prod := by
  rw [tableauToPlactic_def, placticToMvPolynomial_single_mk]
  have hperm : (superRSK_T ε₂ w).colReading.Perm (w.map Prod.snd) := by
    rw [← Multiset.coe_eq_coe, SuperTableau.coe_colReading, content_superRSK_T]
  exact (hperm.map MvPolynomial.X).prod_eq

private theorem placticToMvPolynomial_superRSK_Q {α₁ α₂ : Type*} [LinearOrder α₁]
    [LinearOrder α₂] (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    placticToMvPolynomial ε₁
        (MonoidAlgebra.single (tableauToPlactic (superRSK_Q ε₁ ε₂ w hw)) 1) =
      ((w.map Prod.fst).map MvPolynomial.X).prod := by
  rw [tableauToPlactic_def, placticToMvPolynomial_single_mk]
  have hperm : (superRSK_Q ε₁ ε₂ w hw).colReading.Perm (w.map Prod.fst) := by
    rw [← Multiset.coe_eq_coe, SuperTableau.coe_colReading, content_superRSK_Q]
  exact (hperm.map MvPolynomial.X).prod_eq

theorem ex1_monomials :
    placticToMvPolynomial ex1Eps
        (MonoidAlgebra.single (tableauToPlactic (superRSK_T ex1Eps ex1W)) 1) =
      MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 *
        MvPolynomial.X 3 ^ 4 * MvPolynomial.X 4 ^ 3 * MvPolynomial.X 5 ^ 2 ∧
    placticToMvPolynomial ex1Eps
        (MonoidAlgebra.single
          (tableauToPlactic (superRSK_Q ex1Eps ex1Eps ex1W ex1_isSignedTwoRowed)) 1) =
      MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 ^ 3 *
        MvPolynomial.X 3 ^ 3 * MvPolynomial.X 4 ^ 3 * MvPolynomial.X 5 ^ 3 := by
  rw [placticToMvPolynomial_superRSK_T, placticToMvPolynomial_superRSK_Q]
  have hsnd : ex1W.map Prod.snd = [1, 3, 1, 0, 3, 4, 5, 2, 4, 5, 3, 2, 0, 4, 3, 0] := by
    rw [ex1W_def]; decide
  have hfst : ex1W.map Prod.fst = [0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5] := by
    rw [ex1W_def]; decide
  rw [hsnd, hfst]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact ⟨by ring, by ring⟩

theorem ex2_monomials :
    placticToMvPolynomial ex2Eps₂
        (MonoidAlgebra.single (tableauToPlactic (superRSK_T ex2Eps₂ ex2W)) 1) =
      MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 3 * MvPolynomial.X 3 ^ 2 * MvPolynomial.X 4 ∧
    placticToMvPolynomial ex2Eps₁
        (MonoidAlgebra.single
          (tableauToPlactic (superRSK_Q ex2Eps₁ ex2Eps₂ ex2W ex2_isSignedTwoRowed)) 1) =
      MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 2 *
        MvPolynomial.X 4 ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [placticToMvPolynomial_superRSK_T]
    have hsnd : ex2W.map Prod.snd = [3, 2, 1, 2, 4, 3, 1, 2] := by rw [ex2W_def]; decide
    rw [hsnd]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring
  · have hQ : superRSK_Q ex2Eps₁ ex2Eps₂ ex2W ex2_isSignedTwoRowed = exTab :=
      SuperTableau.toRows_injective (ex2_diagram_toRows.2.1.trans exTab_toRows.symm)
    rw [hQ, tableauToPlactic_def, placticToMvPolynomial_single_mk, exTab_colReading]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring

theorem ex2_T_monomial_ne_paper :
    (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 3 * MvPolynomial.X 3 ^ 2 * MvPolynomial.X 4 :
      MvPolynomial ℕ ℤ) ≠
      MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 2 *
        MvPolynomial.X 4 := by
  intro h
  have hev := congrArg (MvPolynomial.eval (fun _ ↦ (2 : ℤ))) h
  simp only [map_mul, map_pow, MvPolynomial.eval_X] at hev
  omega

end MonomialExamples

/-! ### Super Littlewood--Richardson Example (`Ex:SuperLRExample`, `SuperRSK.tex:4115-4214`) -/

section ExSuperLRExample

/-- Parity on `Fin 4` (representing `[4]` via `0 ↦ 1, 1 ↦ 2, 2 ↦ 3, 3 ↦ 4`) for
`Ex:SuperLRExample` (`SuperRSK.tex:4117`): `Σ₀ = {2, 4}` (`1, 3`) and `Σ₁ = {1, 3}` (`0, 2`). -/
@[expose] def ex4Eps (k : Fin 4) : ZMod 2 := if k = 1 ∨ k = 3 then 0 else 1

/-- Explicit unfolding of `ex4Eps`. -/
theorem ex4Eps_def (k : Fin 4) : ex4Eps k = if k = 1 ∨ k = 3 then 0 else 1 := rfl

/-- Shape `λ = (3, 1, 1)` of `Ex:SuperLRExample`. -/
def lam311 : YoungDiagram := YoungDiagram.ofRowLens [3, 1, 1] (by decide)

/-- Shape `μ = (2, 1)` of `Ex:SuperLRExample`. -/
def mu21 : YoungDiagram := YoungDiagram.ofRowLens [2, 1] (by decide)

theorem lam311_def : lam311 = YoungDiagram.ofRowLens [3, 1, 1] (by decide) := by
  unfold lam311; rfl

theorem mu21_def : mu21 = YoungDiagram.ofRowLens [2, 1] (by decide) := by
  unfold mu21; rfl

private theorem lam311_rowLens : lam311.rowLens = [3, 1, 1] := by
  rw [lam311_def, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]

private theorem lam311_card : lam311.card = 5 := by
  rw [← YoungDiagram.sum_rowLens_eq_card, lam311_rowLens]; decide

private theorem mu21_rowLens : mu21.rowLens = [2, 1] := by
  rw [mu21_def, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]

private theorem mu21_card : mu21.card = 3 := by
  rw [← YoungDiagram.sum_rowLens_eq_card, mu21_rowLens]; decide

private theorem mu21_rowLen (k : ℕ) : mu21.rowLen k = [2, 1].getD k 0 := by
  rw [← YoungDiagram.getD_rowLens, mu21_rowLens]

private def mkPart8 (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = 8) :
    (8 : ℕ).Partition :=
  ⟨↑l, fun hx ↦ hpos _ (Multiset.mem_coe.mp hx), by simpa using hsum⟩

private theorem ofPartition_mkPart8 {l : List ℕ} (hl : l.SortedGE)
    (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = 8) :
    YoungDiagram.ofPartition (mkPart8 l hpos hsum) = YoungDiagram.ofRowLens l hl := by
  have hcard : (YoungDiagram.ofRowLens l hl).card = 8 := by
    rw [← YoungDiagram.sum_rowLens_eq_card, YoungDiagram.rowLens_ofRowLens_eq_self hpos, hsum]
  have hpart : mkPart8 l hpos hsum = (YoungDiagram.ofRowLens l hl).toPartition hcard := by
    apply Nat.Partition.ext
    rw [YoungDiagram.toPartition_parts, YoungDiagram.rowLens_ofRowLens_eq_self hpos]; rfl
  rw [hpart, YoungDiagram.ofPartition_toPartition hcard]

/-- Partition `(5, 2, 1)` of `8`. -/
def p521 : (8 : ℕ).Partition := mkPart8 [5, 2, 1] (by simp) (by decide)
/-- Partition `(5, 1, 1, 1)` of `8`. -/
def p5111 : (8 : ℕ).Partition := mkPart8 [5, 1, 1, 1] (by simp) (by decide)
/-- Partition `(4, 3, 1)` of `8`. -/
def p431 : (8 : ℕ).Partition := mkPart8 [4, 3, 1] (by simp) (by decide)
/-- Partition `(4, 2, 1, 1)` of `8`. -/
def p4211 : (8 : ℕ).Partition := mkPart8 [4, 2, 1, 1] (by simp) (by decide)
/-- Partition `(4, 2, 2)` of `8`. -/
def p422 : (8 : ℕ).Partition := mkPart8 [4, 2, 2] (by simp) (by decide)
/-- Partition `(4, 1, 1, 1, 1)` of `8`. -/
def p41111 : (8 : ℕ).Partition := mkPart8 [4, 1, 1, 1, 1] (by simp) (by decide)
/-- Partition `(3, 3, 2)` of `8`. -/
def p332 : (8 : ℕ).Partition := mkPart8 [3, 3, 2] (by simp) (by decide)
/-- Partition `(3, 3, 1, 1)` of `8`. -/
def p3311 : (8 : ℕ).Partition := mkPart8 [3, 3, 1, 1] (by simp) (by decide)
/-- Partition `(3, 2, 1, 1, 1)` of `8`. -/
def p32111 : (8 : ℕ).Partition := mkPart8 [3, 2, 1, 1, 1] (by simp) (by decide)
/-- Partition `(3, 2, 2, 1)` of `8`. -/
def p3221 : (8 : ℕ).Partition := mkPart8 [3, 2, 2, 1] (by simp) (by decide)

private def p611 : (8 : ℕ).Partition := mkPart8 [6, 1, 1] (by simp) (by decide)
private def p311111 : (8 : ℕ).Partition := mkPart8 [3, 1, 1, 1, 1, 1] (by simp) (by decide)

private theorem rowLens_ofPartition_mkPart8 {l : List ℕ} (hl : l.SortedGE)
    (hp : ∀ x ∈ l, 0 < x) (hs : l.sum = 8) :
    (YoungDiagram.ofPartition (mkPart8 l hp hs)).rowLens = l := by
  rw [ofPartition_mkPart8 hl hp hs, YoungDiagram.rowLens_ofRowLens_eq_self hp]

private theorem p611_rowLens : (YoungDiagram.ofPartition p611).rowLens = [6, 1, 1] :=
  rowLens_ofPartition_mkPart8 (l := [6, 1, 1]) (by decide) (by simp) (by decide)

private theorem p311111_rowLens :
    (YoungDiagram.ofPartition p311111).rowLens = [3, 1, 1, 1, 1, 1] :=
  rowLens_ofPartition_mkPart8 (l := [3, 1, 1, 1, 1, 1]) (by decide) (by simp) (by decide)

/-- The 10 partitions of `8` occurring in `Ex:SuperLRExample` (`SuperRSK.tex:4210-4211`). -/
def exLRPartitions : List ((8 : ℕ).Partition) :=
  [p431, p332, p3311, p521, p5111, p4211, p422, p41111, p32111, p3221]

private theorem exLRPartitions_map_rowLens :
    exLRPartitions.map (fun p ↦ (YoungDiagram.ofPartition p).rowLens) =
      [[4, 3, 1], [3, 3, 2], [3, 3, 1, 1], [5, 2, 1], [5, 1, 1, 1], [4, 2, 1, 1], [4, 2, 2],
       [4, 1, 1, 1, 1], [3, 2, 1, 1, 1], [3, 2, 2, 1]] := by
  rw [exLRPartitions, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
    List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    p431, p332, p3311, p521, p5111, p4211, p422, p41111, p32111, p3221]
  rw [rowLens_ofPartition_mkPart8 (l := [4, 3, 1]) (by decide),
    rowLens_ofPartition_mkPart8 (l := [3, 3, 2]) (by decide),
    rowLens_ofPartition_mkPart8 (l := [3, 3, 1, 1]) (by decide),
    rowLens_ofPartition_mkPart8 (l := [5, 2, 1]) (by decide),
    rowLens_ofPartition_mkPart8 (l := [5, 1, 1, 1]) (by decide),
    rowLens_ofPartition_mkPart8 (l := [4, 2, 1, 1]) (by decide),
    rowLens_ofPartition_mkPart8 (l := [4, 2, 2]) (by decide),
    rowLens_ofPartition_mkPart8 (l := [4, 1, 1, 1, 1]) (by decide),
    rowLens_ofPartition_mkPart8 (l := [3, 2, 1, 1, 1]) (by decide),
    rowLens_ofPartition_mkPart8 (l := [3, 2, 2, 1]) (by decide)]

/-- All 10 partitions of `8` in `Ex:SuperLRExample` are pairwise distinct. -/
theorem exLRPartitions_nodup : exLRPartitions.Nodup :=
  List.Nodup.of_map (fun p : (8 : ℕ).Partition ↦ (YoungDiagram.ofPartition p).rowLens)
    (by rw [exLRPartitions_map_rowLens]; decide)

private theorem lam311_le_iff {ν : YoungDiagram} : lam311 ≤ ν ↔ (0, 2) ∈ ν ∧ (2, 0) ∈ ν := by
  refine ⟨fun h ↦ ⟨h (by rw [lam311_def, YoungDiagram.mem_ofRowLens]; decide),
    h (by rw [lam311_def, YoungDiagram.mem_ofRowLens]; decide)⟩, fun ⟨h02, h20⟩ ⟨i, j⟩ hij ↦ ?_⟩
  rw [lam311_def, YoungDiagram.mem_ofRowLens] at hij
  simp only [List.length_cons, List.length_nil] at hij
  rcases hij with ⟨hi, hj⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · exact ν.up_left_mem le_rfl (by simp at hj; omega) h02
  · have hj0 : j = 0 := by simp at hj; omega
    subst hj0; exact ν.up_left_mem (by omega) le_rfl h20
  · have hj0 : j = 0 := by simp at hj; omega
    subst hj0; exact h20

private theorem lam311_bounds_of_le {ν : YoungDiagram} (hle : lam311 ≤ ν) (hcard : ν.card = 8) :
    ν.colLen 0 ≤ 6 ∧ ν.rowLen 0 ≤ 6 ∧ 3 ≤ ν.rowLen 0 ∧ 1 ≤ ν.rowLen 1 ∧ 1 ≤ ν.rowLen 2 := by
  have hrow0 : 3 ≤ ν.rowLen 0 := by
    have h := YoungDiagram.rowLen_le_of_le hle 0
    rwa [← YoungDiagram.getD_rowLens, lam311_rowLens] at h
  have hrow1 : 1 ≤ ν.rowLen 1 := by
    have h := YoungDiagram.rowLen_le_of_le hle 1
    rwa [← YoungDiagram.getD_rowLens, lam311_rowLens] at h
  have hrow2 : 1 ≤ ν.rowLen 2 := by
    have h := YoungDiagram.rowLen_le_of_le hle 2
    rwa [← YoungDiagram.getD_rowLens, lam311_rowLens] at h
  have hcol : ν.colLen 0 ≤ 6 := by
    by_contra hlt
    have h60 : (6, 0) ∈ ν := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    let S : Finset (ℕ × ℕ) :=
      insert (0, 1) (insert (0, 2) ((Finset.range 7).image fun i ↦ (i, 0)))
    have hsub : S ⊆ ν.cells := by
      intro c hc
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hc
      rcases hc with rfl | rfl | ⟨i, hi, rfl⟩
      · exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      · exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      · exact ν.up_left_mem (by omega) le_rfl h60
    have hS : S.card = 9 := by decide
    have h9 := Finset.card_le_card hsub; rw [hS] at h9; change 9 ≤ ν.card at h9; omega
  have hrow_ub : ν.rowLen 0 ≤ 6 := by
    by_contra hlt
    have h06 : (0, 6) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    let S : Finset (ℕ × ℕ) :=
      insert (1, 0) (insert (2, 0) ((Finset.range 7).image fun j ↦ (0, j)))
    have hsub : S ⊆ ν.cells := by
      intro c hc
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hc
      rcases hc with rfl | rfl | ⟨j, hj, rfl⟩
      · exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      · exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      · exact ν.up_left_mem le_rfl (by omega) h06
    have hS : S.card = 9 := by decide
    have h9 := Finset.card_le_card hsub; rw [hS] at h9; change 9 ≤ ν.card at h9; omega
  exact ⟨hcol, hrow_ub, hrow0, hrow1, hrow2⟩

private theorem sdiff_lam311_subset_fin6 {ν : YoungDiagram} (hle : lam311 ≤ ν)
    (hcard : ν.card = 8) :
    ν.cells \ lam311.cells =
      ((Finset.range 6) ×ˢ (Finset.range 6)).filter (fun c ↦ c ∈ ν ∧ c ∉ lam311) := by
  obtain ⟨hcol, hrow, _, _, _⟩ := lam311_bounds_of_le hle hcard
  ext ⟨i, j⟩
  simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]
  refine ⟨fun ⟨hin, hout⟩ ↦ ⟨⟨(ν.lt_colLen_zero_of_mem hin).trans_le hcol,
    ((YoungDiagram.mem_iff_lt_rowLen.mp hin).trans_le
      (ν.rowLen_anti 0 i (Nat.zero_le _))).trans_le hrow⟩, hin, hout⟩, fun ⟨_, h⟩ ↦ h⟩

private theorem rowList12_of_nat {r0 r1 r2 r3 r4 r5 : ℕ}
    (hr0 : 3 ≤ r0) (hr1 : 1 ≤ r1) (hr2 : 1 ≤ r2)
    (h10 : r1 ≤ r0) (h21 : r2 ≤ r1) (h32 : r3 ≤ r2) (h43 : r4 ≤ r3) (h54 : r5 ≤ r4)
    (hsum : r0 + r1 + r2 + r3 + r4 + r5 = 8) :
    [r0, r1, r2, r3, r4, r5].filter (0 < ·) ∈
      [[6, 1, 1], [5, 2, 1], [5, 1, 1, 1], [4, 3, 1], [4, 2, 2], [4, 2, 1, 1],
       [4, 1, 1, 1, 1], [3, 3, 2], [3, 3, 1, 1], [3, 2, 2, 1], [3, 2, 1, 1, 1],
       [3, 1, 1, 1, 1, 1]] := by
  rcases (by omega : r2 = 1 ∨ r2 = 2) with rfl | rfl
  · rcases (by omega : r3 = 0 ∨ r3 = 1) with rfl | rfl
    · obtain ⟨rfl, rfl⟩ : r4 = 0 ∧ r5 = 0 := by omega
      rcases (by omega : r1 = 1 ∨ r1 = 2 ∨ r1 = 3) with rfl | rfl | rfl
      · obtain rfl : r0 = 6 := by omega
        decide
      · obtain rfl : r0 = 5 := by omega
        decide
      · obtain rfl : r0 = 4 := by omega
        decide
    · rcases (by omega : r4 = 0 ∨ r4 = 1) with rfl | rfl
      · obtain rfl : r5 = 0 := by omega
        rcases (by omega : r1 = 1 ∨ r1 = 2 ∨ r1 = 3) with rfl | rfl | rfl
        · obtain rfl : r0 = 5 := by omega
          decide
        · obtain rfl : r0 = 4 := by omega
          decide
        · obtain rfl : r0 = 3 := by omega
          decide
      · rcases (by omega : r5 = 0 ∨ r5 = 1) with rfl | rfl
        · rcases (by omega : r1 = 1 ∨ r1 = 2) with rfl | rfl
          · obtain rfl : r0 = 4 := by omega
            decide
          · obtain rfl : r0 = 3 := by omega
            decide
        · obtain ⟨rfl, rfl⟩ : r1 = 1 ∧ r0 = 3 := by omega
          decide
  · obtain ⟨rfl, rfl⟩ : r4 = 0 ∧ r5 = 0 := by omega
    rcases (by omega : r3 = 0 ∨ r3 = 1) with rfl | rfl
    · rcases (by omega : r1 = 2 ∨ r1 = 3) with rfl | rfl
      · obtain rfl : r0 = 4 := by omega
        decide
      · obtain rfl : r0 = 3 := by omega
        decide
    · obtain ⟨rfl, rfl⟩ : r1 = 2 ∧ r0 = 3 := by omega
      decide

private theorem exLR_partition_cases {κ : (8 : ℕ).Partition}
    (hle : lam311 ≤ YoungDiagram.ofPartition κ) :
    κ = p611 ∨ κ = p521 ∨ κ = p5111 ∨ κ = p431 ∨ κ = p422 ∨ κ = p4211 ∨
      κ = p41111 ∨ κ = p332 ∨ κ = p3311 ∨ κ = p3221 ∨ κ = p32111 ∨ κ = p311111 := by
  let ν := YoungDiagram.ofPartition κ
  have hcard : ν.card = 8 := YoungDiagram.card_ofPartition κ
  obtain ⟨hcol, _, hrow0, hrow1, hrow2⟩ := lam311_bounds_of_le hle hcard
  have hsum : ν.rowLen 0 + ν.rowLen 1 + ν.rowLen 2 + ν.rowLen 3 + ν.rowLen 4 + ν.rowLen 5 = 8 := by
    have hs := YoungDiagram.card_eq_sum_range_rowLen ν hcol; rw [hcard] at hs
    simpa [Finset.sum_range_succ, add_assoc] using hs.symm
  have hfilt : [ν.rowLen 0, ν.rowLen 1, ν.rowLen 2,
      ν.rowLen 3, ν.rowLen 4, ν.rowLen 5].filter (0 < ·) = ν.rowLens := by
    have hL : [ν.rowLen 0, ν.rowLen 1, ν.rowLen 2,
        ν.rowLen 3, ν.rowLen 4, ν.rowLen 5] = (List.range 6).map ν.rowLen := by
      simp [List.range_succ]
    have hsplit : List.range 6 =
        List.range (ν.colLen 0) ++ (List.range (6 - ν.colLen 0)).map (ν.colLen 0 + ·) := by
      have h6 : 6 = ν.colLen 0 + (6 - ν.colLen 0) := by
        have hcol' : ν.colLen 0 ≤ 6 := hcol; omega
      conv_lhs => rw [h6, List.range_add]
    rw [hL, hsplit, List.map_append, List.filter_append]
    have h1 : ((List.range (ν.colLen 0)).map ν.rowLen).filter (0 < ·) = ν.rowLens := by
      rw [YoungDiagram.rowLens, List.filter_eq_self]
      intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      exact decide_eq_true (YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (List.mem_range.mp hi)))
    have h2 : (((List.range (6 - ν.colLen 0)).map (ν.colLen 0 + ·)).map ν.rowLen).filter (0 < ·) =
        [] := by
      rw [List.filter_eq_nil_iff]; intro r hr
      rw [List.mem_map] at hr; obtain ⟨x, hx, rfl⟩ := hr
      rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.le_add_right _ _)]; decide
    rw [h1, h2, List.append_nil]
  have hmem := rowList12_of_nat hrow0 hrow1 hrow2
    (ν.rowLen_anti 0 1 (by omega)) (ν.rowLen_anti 1 2 (by omega))
    (ν.rowLen_anti 2 3 (by omega)) (ν.rowLen_anti 3 4 (by omega))
    (ν.rowLen_anti 4 5 (by omega)) hsum
  rw [hfilt] at hmem
  have eqOf {l : List ℕ} (hp : ∀ x ∈ l, 0 < x) (hs : l.sum = 8)
      (hlens : ν.rowLens = l) : κ = mkPart8 l hp hs := by
    have hκ : κ = ν.toPartition hcard :=
      YoungDiagram.ofPartition_injective (YoungDiagram.ofPartition_toPartition hcard).symm
    apply Nat.Partition.ext
    conv_lhs => rw [hκ]
    rw [YoungDiagram.toPartition_parts, hlens]; rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (eqOf (by simp) (by decide) h)
  · exact Or.inr (Or.inl (eqOf (by simp) (by decide) h))
  · exact Or.inr (Or.inr (Or.inl (eqOf (by simp) (by decide) h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (eqOf (by simp) (by decide) h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eqOf (by simp) (by decide) h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eqOf (by simp) (by decide) h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (eqOf (by simp) (by decide) h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (eqOf (by simp) (by decide) h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (eqOf (by simp) (by decide) h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (eqOf (by simp) (by decide) h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (eqOf (by simp) (by decide) h)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (eqOf (by simp) (by decide) h)))))))))))

private def validC1On (S : Finset (ℕ × ℕ)) (c₁ : ℕ × ℕ) : Prop :=
  c₁ ∈ S ∧ 0 < c₁.1 ∧
  (∀ c ∈ S, c.1 = c₁.1 → c.2 ≤ c₁.2) ∧
  (∀ a ∈ S, ∀ b ∈ S, a ≠ c₁ → b ≠ c₁ → a.2 = b.2 → a = b) ∧
  (∀ c ∈ S, c.2 = c₁.2 → c.1 ≤ c₁.1) ∧
  (∃ c₀ ∈ S, c₀ ≠ c₁ ∧ c₀.1 < c₁.1)

private instance (S : Finset (ℕ × ℕ)) : DecidablePred (validC1On S) := fun c₁ ↦
  inferInstanceAs (Decidable (c₁ ∈ S ∧ 0 < c₁.1 ∧ (∀ c ∈ S, c.1 = c₁.1 → c.2 ≤ c₁.2) ∧
    (∀ a ∈ S, ∀ b ∈ S, a ≠ c₁ → b ≠ c₁ → a.2 = b.2 → a = b) ∧
    (∀ c ∈ S, c.2 = c₁.2 → c.1 ≤ c₁.1) ∧ (∃ c₀ ∈ S, c₀ ≠ c₁ ∧ c₀.1 < c₁.1)))

private def cellsByCol (lam ν : YoungDiagram) : List (ℕ × ℕ) :=
  (List.range (ν.rowLen 0)).flatMap fun j ↦
    ((List.range (ν.colLen 0)).reverse.filter fun i ↦
      decide ((i, j) ∈ ν.cells \ lam.cells)).map fun i ↦ (i, j)

private theorem mem_cellsByCol {lam ν : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ cellsByCol lam ν ↔ c ∈ ν.cells \ lam.cells := by
  rcases c with ⟨i, j⟩
  simp only [cellsByCol, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_reverse,
    List.mem_range, decide_eq_true_eq, Prod.mk.injEq]
  refine ⟨fun ⟨_, _, _, ⟨_, hc⟩, rfl, rfl⟩ ↦ hc, fun hc ↦ ?_⟩
  have hin : (i, j) ∈ ν := (Finset.mem_sdiff.mp hc).1
  exact ⟨j, (YoungDiagram.mem_iff_lt_rowLen.mp hin).trans_le
    (ν.rowLen_anti 0 i (Nat.zero_le _)), i, ⟨ν.lt_colLen_zero_of_mem hin, hc⟩, rfl, rfl⟩

private theorem pairwise_cellsByCol (lam ν : YoungDiagram) :
    (cellsByCol lam ν).Pairwise (fun a b ↦ a.2 < b.2 ∨ (a.2 = b.2 ∧ b.1 < a.1)) := by
  rw [cellsByCol, List.pairwise_flatMap]
  refine ⟨fun j _ ↦ ?_, (List.pairwise_lt_range (n := ν.rowLen 0)).imp fun {_ _} hj a ha b hb ↦ ?_⟩
  · have hrev : (List.range (ν.colLen 0)).reverse.Pairwise (· > ·) := by
      rw [List.pairwise_reverse]; exact List.pairwise_lt_range
    rw [List.pairwise_map]
    exact (hrev.filter _).imp fun h ↦ Or.inr ⟨rfl, h⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    exact Or.inl hj

private theorem nodup_cellsByCol (lam ν : YoungDiagram) : (cellsByCol lam ν).Nodup :=
  (pairwise_cellsByCol lam ν).imp fun h ↦ by
    rintro rfl; rcases h with h | ⟨_, h⟩ <;> exact lt_irrefl _ h

private theorem length_cellsByCol (lam ν : YoungDiagram) :
    (cellsByCol lam ν).length = (ν.cells \ lam.cells).card := by
  rw [← List.toFinset_card_of_nodup (nodup_cellsByCol lam ν)]
  congr 1; ext c; rw [List.mem_toFinset, mem_cellsByCol]

private theorem colReading_eq_map_cellsByCol {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {lam ν : YoungDiagram} (S : SuperSkewTableau ε lam ν) (f : ℕ × ℕ → α)
    (hf : ∀ c ∈ ν.cells \ lam.cells, S c.1 c.2 = some (f c)) :
    S.colReading = (cellsByCol lam ν).map f := by
  rw [SuperSkewTableau.colReading_def, cellsByCol, List.map_flatMap]
  refine List.flatMap_congr fun j _ ↦ ?_
  rw [SuperSkewTableau.colWord_def, List.map_map]
  have aux : ∀ L : List ℕ, L.filterMap (fun i ↦ S i j) =
      (L.filter fun i ↦ decide ((i, j) ∈ ν.cells \ lam.cells)).map (fun i ↦ f (i, j)) := by
    intro L; induction L with
    | nil => simp
    | cons i L ih =>
      by_cases hc : (i, j) ∈ ν.cells \ lam.cells
      · simp only [List.filterMap_cons, hf (i, j) hc, List.filter_cons, decide_eq_true hc, ih]; rfl
      · simp only [List.filterMap_cons, S.none_of_notMem_sdiff hc, List.filter_cons,
          decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, ih]
  exact aux _

private theorem not_both_lt_of_card_sdiff_eq_three {lam ν : YoungDiagram}
    (hcard : (ν.cells \ lam.cells).card = 3) {a b : ℕ × ℕ}
    (ha : a ∈ ν.cells \ lam.cells) (hb : b ∈ ν.cells \ lam.cells)
    (h1 : a.1 < b.1) (h2 : a.2 < b.2) : False := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; dsimp only at h1 h2
  have hba : (b1, a2) ∈ ν.cells \ lam.cells := by
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at ha hb ⊢
    exact ⟨ν.up_left_mem le_rfl h2.le hb.1, fun hc ↦ ha.2 (lam.up_left_mem h1.le le_rfl hc)⟩
  have hab : (a1, b2) ∈ ν.cells \ lam.cells := by
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at ha hb ⊢
    exact ⟨ν.up_left_mem h1.le le_rfl hb.1, fun hc ↦ ha.2 (lam.up_left_mem le_rfl h2.le hc)⟩
  let Q : Finset (ℕ × ℕ) := {(a1, a2), (b1, b2), (b1, a2), (a1, b2)}
  have hsub : Q ⊆ ν.cells \ lam.cells := by
    intro x hx; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hQ : Q.card = 4 := by
    simp [Q, h1.ne, h2.ne, h2.ne', h1.ne']
  have h4 := Finset.card_le_card hsub; rw [hQ, hcard] at h4; omega

private theorem validC1_sdiff_card {ν : YoungDiagram} (hle : lam311 ≤ ν) (hcard : ν.card = 8) :
    (ν.cells \ lam311.cells).card = 3 := by
  rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hle)]
  change ν.card - lam311.card = 3; rw [hcard, lam311_card]

private theorem lrTableau_entry_lt_two {ν : YoungDiagram} (T : TauCeti.LRTableau lam311 ν mu21)
    {c : ℕ × ℕ} (hc : c ∈ ν.cells \ lam311.cells) : T.1 c.1 c.2 < 2 := by
  by_contra hge
  have hpos : 0 < T.1.content (T.1 c.1 c.2) := by
    rw [T.1.content_apply, Finset.card_pos]; exact ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
  rw [T.2.1, mu21_rowLen] at hpos
  rcases eq_or_lt_of_le (not_lt.mp hge) with h2 | hgt
  · rw [← h2] at hpos; simp at hpos
  · have hm : T.1 c.1 c.2 = T.1 c.1 c.2 - 2 + 2 := by omega
    rw [hm] at hpos; simp at hpos

private theorem lrTableau_unique_one {ν : YoungDiagram} (T : TauCeti.LRTableau lam311 ν mu21) :
    ∃ c₁ ∈ ν.cells \ lam311.cells, T.1 c₁.1 c₁.2 = 1 ∧
      ∀ c ∈ ν.cells \ lam311.cells, c ≠ c₁ → T.1 c.1 c.2 = 0 := by
  have h1 : ((ν.cells \ lam311.cells).filter fun c ↦ T.1 c.1 c.2 = 1).card = 1 := by
    rw [← T.1.content_apply, T.2.1, mu21_rowLen]; rfl
  obtain ⟨c₁, hceq⟩ := Finset.card_eq_one.mp h1
  have hm : c₁ ∈ (ν.cells \ lam311.cells).filter fun c ↦ T.1 c.1 c.2 = 1 := by
    rw [hceq]; exact Finset.mem_singleton_self _
  obtain ⟨hc₁, ht1⟩ := Finset.mem_filter.mp hm
  refine ⟨c₁, hc₁, ht1, fun c hc hne ↦ ?_⟩
  have hlt2 := lrTableau_entry_lt_two T hc
  have hne1 : T.1 c.1 c.2 ≠ 1 := fun h ↦ hne (Finset.mem_singleton.mp
    (hceq ▸ Finset.mem_filter.mpr ⟨hc, h⟩))
  omega

private theorem lrTableau_unique_one_choose_eq {ν : YoungDiagram}
    (T : TauCeti.LRTableau lam311 ν mu21) {c₁ : ℕ × ℕ} (hc₁ : c₁ ∈ ν.cells \ lam311.cells)
    (h1 : T.1 c₁.1 c₁.2 = 1) :
    (lrTableau_unique_one T).choose = c₁ := by
  by_contra hne
  have h0 := (lrTableau_unique_one T).choose_spec.2.2 c₁ hc₁ (Ne.symm hne)
  rw [h1] at h0; exact one_ne_zero h0

private noncomputable def lrTableauEquivValidC1 {ν : YoungDiagram} (hle : lam311 ≤ ν)
    (hcard : ν.card = 8) :
    TauCeti.LRTableau lam311 ν mu21 ≃ { c₁ : ℕ × ℕ // validC1On (ν.cells \ lam311.cells) c₁ } where
  toFun T := by
    classical
    let h := lrTableau_unique_one T
    let c₁ := h.choose
    obtain ⟨hc₁_mem, ht1, hzero⟩ := h.choose_spec
    refine ⟨c₁, hc₁_mem, ?_, ?_, ?_, ?_, ?_⟩
    · have hle0 := T.entry_le c₁.1 c₁.2; rw [ht1] at hle0; exact hle0
    · rintro ⟨r, s⟩ hc hrow; dsimp only at hrow; subst hrow; by_contra hgt
      have hlt : c₁.2 < s := not_le.mp hgt
      have hne : (c₁.1, s) ≠ c₁ := fun h ↦ hlt.ne' (congrArg Prod.snd h)
      have h1 : T.1 c₁.1 c₁.2 ≤ T.1 c₁.1 s := T.1.row_weak hlt (Finset.mem_sdiff.mp hc).1
      have hz : T.1 c₁.1 s = 0 := hzero (c₁.1, s) hc hne
      rw [hz, ht1] at h1; omega
    · rintro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb hna hnb hcol; dsimp only at hcol; subst hcol; by_contra hne
      rcases lt_trichotomy a1 b1 with hlt | heq | hgt
      · have hs := T.1.col_strict hlt (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
        rw [hzero (a1, a2) ha hna, hzero (b1, a2) hb hnb] at hs; exact lt_irrefl 0 hs
      · exact hne (congrArg (·, a2) heq)
      · have hs := T.1.col_strict hgt (Finset.mem_sdiff.mp hb).2 (Finset.mem_sdiff.mp ha).1
        rw [hzero (a1, a2) ha hna, hzero (b1, a2) hb hnb] at hs; exact lt_irrefl 0 hs
    · rintro ⟨r, s⟩ hc hcol; dsimp only at hcol; subst hcol; by_contra hgt
      have hlt : c₁.1 < r := not_le.mp hgt
      have hne : (r, c₁.2) ≠ c₁ := fun h ↦ hlt.ne' (congrArg Prod.fst h)
      have hs : T.1 c₁.1 c₁.2 < T.1 r c₁.2 :=
        T.1.col_strict hlt (Finset.mem_sdiff.mp hc₁_mem).2 (Finset.mem_sdiff.mp hc).1
      have hz : T.1 r c₁.2 = 0 := hzero (r, c₁.2) hc hne
      rw [hz, ht1] at hs; omega
    · have hlat := (SkewSemistandardYoungTableau.isLatticeWord_readingWord_iff T.1).mp T.2.2 0 c₁.1
      have hrc1 : 1 ≤ T.1.rowCount c₁.1 1 := by
        rw [SkewSemistandardYoungTableau.rowCount_def, Nat.succ_le_iff, Finset.card_pos]
        refine ⟨c₁.2, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨not_lt.mp fun h ↦
          (Finset.mem_sdiff.mp hc₁_mem).2 (YoungDiagram.mem_iff_lt_rowLen.mpr h),
          YoungDiagram.mem_iff_lt_rowLen.mp (Finset.mem_sdiff.mp hc₁_mem).1⟩, ht1⟩⟩
      have h1_pos : 1 ≤ ∑ r ∈ Finset.range (c₁.1 + 1), T.1.rowCount r 1 :=
        hrc1.trans (Finset.single_le_sum (f := fun r ↦ T.1.rowCount r 1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self _)))
      have hex : ∃ r ∈ Finset.range c₁.1, 0 < T.1.rowCount r 0 := by
        by_contra hnone; push Not at hnone
        have hz : ∑ r ∈ Finset.range c₁.1, T.1.rowCount r 0 = 0 :=
          Finset.sum_eq_zero fun r hr ↦ Nat.eq_zero_of_le_zero (hnone r hr)
        change ∑ r ∈ Finset.range (c₁.1 + 1), T.1.rowCount r 1 ≤
          ∑ r ∈ Finset.range c₁.1, T.1.rowCount r 0 at hlat; omega
      obtain ⟨r, hr, hrc0⟩ := hex
      rw [SkewSemistandardYoungTableau.rowCount_def, Finset.card_pos] at hrc0
      obtain ⟨j, hj⟩ := hrc0; rw [Finset.mem_filter, Finset.mem_Ico] at hj
      have hrlt : r < c₁.1 := Finset.mem_range.mp hr
      exact ⟨(r, j), Finset.mem_sdiff.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hj.1.2,
        fun hm ↦ (not_le.mpr (YoungDiagram.mem_iff_lt_rowLen.mp hm)) hj.1.1⟩,
        fun h ↦ hrlt.ne (congrArg Prod.fst h), hrlt⟩
  invFun x := by
    rcases x with ⟨⟨r₁, s₁⟩, hc₁_mem, _, hrow, hnodup, hcol, hlat⟩
    have hsdiff := validC1_sdiff_card hle hcard
    let T : SkewSemistandardYoungTableau lam311 ν :=
      { entry := fun i j ↦ if (i, j) = (r₁, s₁) then 1 else 0
        le := hle
        row_weak' := fun {i j₁ j₂} hj h₁ h₂ ↦ by
          by_cases heq1 : (i, j₁) = (r₁, s₁)
          · have hc₂ : (i, j₂) ∈ ν.cells \ lam311.cells := Finset.mem_sdiff.mpr
              ⟨h₂, fun hc ↦ h₁ (lam311.up_left_mem le_rfl hj.le hc)⟩
            have hle2 := hrow (i, j₂) hc₂ (Prod.mk.inj heq1).1
            have hj1_eq : j₁ = s₁ := (Prod.mk.inj heq1).2
            dsimp only at hle2; omega
          · simp [heq1]
        col_strict' := fun {i₁ i₂ j} hi h₁ h₂ ↦ by
          have hc₁' : (i₁, j) ∈ ν.cells \ lam311.cells := Finset.mem_sdiff.mpr
            ⟨ν.up_left_mem hi.le le_rfl h₂, h₁⟩
          have hc₂' : (i₂, j) ∈ ν.cells \ lam311.cells := Finset.mem_sdiff.mpr
            ⟨h₂, fun hc ↦ h₁ (lam311.up_left_mem hi.le le_rfl hc)⟩
          have hne1 : (i₁, j) ≠ (r₁, s₁) := fun h ↦ by
            have hle2 := hcol (i₂, j) hc₂' (Prod.mk.inj h).2
            have hi1_eq : i₁ = r₁ := (Prod.mk.inj h).1
            dsimp only at hle2; omega
          have heq2 : (i₂, j) = (r₁, s₁) := by
            by_contra hne2
            exact hi.ne (congrArg Prod.fst (hnodup (i₁, j) hc₁' (i₂, j) hc₂' hne1 hne2 rfl))
          simp [hne1, heq2]
        zeros_inner' := fun {i j} hin ↦ by
          have hne : (i, j) ≠ (r₁, s₁) := fun h ↦ (Finset.mem_sdiff.mp hc₁_mem).2 (h ▸ hin)
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
        zeros' := fun {i j} hout ↦ by
          have hne : (i, j) ≠ (r₁, s₁) := fun h ↦ hout (h ▸ (Finset.mem_sdiff.mp hc₁_mem).1)
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hne }
    have hcont : ⇑T.content = mu21.rowLen := by
      ext k; rw [T.content_apply, mu21_rowLen]
      rcases k with _ | _ | k
      · have hflt : (ν.cells \ lam311.cells).filter (fun c ↦ T c.1 c.2 = 0) =
            (ν.cells \ lam311.cells).erase (r₁, s₁) := by
          ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_erase, T]
          change ((i, j) ∈ ν.cells \ lam311.cells ∧ (if (i, j) = (r₁, s₁) then 1 else 0) = 0) ↔ _
          by_cases heq : (i, j) = (r₁, s₁) <;> simp [heq]
        rw [hflt, Finset.card_erase_of_mem hc₁_mem, hsdiff]; rfl
      · have hflt : (ν.cells \ lam311.cells).filter (fun c ↦ T c.1 c.2 = 1) = {(r₁, s₁)} := by
          ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_singleton, T]
          change ((i, j) ∈ ν.cells \ lam311.cells ∧ (if (i, j) = (r₁, s₁) then 1 else 0) = 1) ↔ _
          by_cases heq : (i, j) = (r₁, s₁) <;> simp [heq, hc₁_mem]
        rw [hflt, Finset.card_singleton]; rfl
      · have hflt : (ν.cells \ lam311.cells).filter (fun c ↦ T c.1 c.2 = k + 2) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro ⟨i, j⟩ _
          change ¬ (if (i, j) = (r₁, s₁) then 1 else 0) = k + 2; split_ifs <;> simp
        rw [hflt, Finset.card_empty]; rfl
    have hlatWord : T.readingWord.IsLatticeWord := by
      rw [SkewSemistandardYoungTableau.isLatticeWord_readingWord_iff]; intro k x
      rcases k with _ | k
      · by_cases hx : x < r₁
        · have h0 : ∑ r ∈ Finset.range (x + 1), T.rowCount r 1 = 0 := Finset.sum_eq_zero
            fun r hr ↦ by
              rw [SkewSemistandardYoungTableau.rowCount_def, Finset.card_eq_zero,
                Finset.filter_eq_empty_iff]
              intro j _; change ¬ (if (r, j) = (r₁, s₁) then 1 else 0) = 1
              have hne : (r, j) ≠ (r₁, s₁) := fun h ↦
                ((Finset.mem_range.mp hr).trans_le hx).ne (congrArg Prod.fst h)
              simp [hne]
          rw [h0]; exact Nat.zero_le _
        · have hle1 : ∑ r ∈ Finset.range (x + 1), T.rowCount r 1 ≤ 1 := by
            have hc1 : ∑ r ∈ Finset.range (x + 1), T.rowCount r 1 ≤ T.content 1 := by
              rw [← T.sum_range_rowCount_eq_content 1 (N := max (x + 1) (ν.colLen 0))
                (le_max_right _ _)]
              exact Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left _ _))
            rwa [hcont, mu21_rowLen] at hc1
          obtain ⟨c₀, hc₀_mem, hc₀_ne, hc₀_lt⟩ := hlat
          have hc₀_zero : T c₀.1 c₀.2 = 0 := by
            change (if (c₀.1, c₀.2) = (r₁, s₁) then 1 else 0) = 0; simp [hc₀_ne]
          have h1_rhs : 1 ≤ T.rowCount c₀.1 0 := by
            rw [SkewSemistandardYoungTableau.rowCount_def, Nat.succ_le_iff, Finset.card_pos]
            exact ⟨c₀.2, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨not_lt.mp fun h ↦
              (Finset.mem_sdiff.mp hc₀_mem).2 (YoungDiagram.mem_iff_lt_rowLen.mpr h),
              YoungDiagram.mem_iff_lt_rowLen.mp (Finset.mem_sdiff.mp hc₀_mem).1⟩, hc₀_zero⟩⟩
          exact hle1.trans (h1_rhs.trans (Finset.single_le_sum (f := fun r ↦ T.rowCount r 0)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : c₀.1 < x))))
      · have h0 : ∑ r ∈ Finset.range (x + 1), T.rowCount r (k + 2) = 0 := Finset.sum_eq_zero
          fun r _ ↦ by
            rw [SkewSemistandardYoungTableau.rowCount_def, Finset.card_eq_zero,
              Finset.filter_eq_empty_iff]
            intro j _; change ¬ (if (r, j) = (r₁, s₁) then 1 else 0) = k + 2; split_ifs <;> simp
        rw [h0]; exact Nat.zero_le _
    exact ⟨T, hcont, hlatWord⟩
  left_inv T := by
    classical
    apply Subtype.ext; apply SkewSemistandardYoungTableau.ext; intro i j
    have h := lrTableau_unique_one T
    obtain ⟨hc₁_mem, ht1, hzero⟩ := h.choose_spec
    by_cases hij : (i, j) ∈ ν.cells \ lam311.cells
    · by_cases heq : (i, j) = h.choose
      · change (if (i, j) = h.choose then 1 else 0) = T.1 i j
        rw [ite_eq_left heq]; rcases h.choose with ⟨r₁, s₁⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ht1.symm
      · change (if (i, j) = h.choose then 1 else 0) = T.1 i j
        rw [ite_eq_right heq, hzero (i, j) hij heq]
    · have hne : (i, j) ≠ h.choose := fun he ↦ hij (he ▸ hc₁_mem)
      change (if (i, j) = h.choose then 1 else 0) = T.1 i j
      rw [ite_eq_right hne, T.1.zeros_of_notMem_sdiff hij]
  right_inv x := by
    rcases x with ⟨⟨r₁, s₁⟩, hc₁_mem, _, _, _, _, _⟩
    apply Subtype.ext
    exact lrTableau_unique_one_choose_eq _ hc₁_mem (by
      dsimp only
      change (if (r₁, s₁) = (r₁, s₁) then 1 else 0) = 1
      simp)

private theorem lrTableauEquivValidC1_symm_apply {ν : YoungDiagram} (hle : lam311 ≤ ν)
    (hcard : ν.card = 8) (x : { c₁ : ℕ × ℕ // validC1On (ν.cells \ lam311.cells) c₁ })
    (i j : ℕ) : ((lrTableauEquivValidC1 hle hcard).symm x).1 i j = if (i, j) = x.1 then 1 else 0 :=
  rfl

private theorem card_validC1On (S : Finset (ℕ × ℕ)) :
    Nat.card { c₁ : ℕ × ℕ // validC1On S c₁ } = (S.filter (validC1On S)).card := by
  have he : { c₁ : ℕ × ℕ // validC1On S c₁ } ≃ ↥(S.filter (validC1On S)) :=
    ⟨fun ⟨c, hc⟩ ↦ ⟨c, Finset.mem_filter.mpr ⟨hc.1, hc⟩⟩,
      fun ⟨c, hc⟩ ↦ ⟨c, (Finset.mem_filter.mp hc).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem lrCard_eq_p (p : (8 : ℕ).Partition) (l : List ℕ) (S : Finset (ℕ × ℕ)) (n : ℕ)
    (hl : l.SortedGE := by decide) (hp : ∀ x ∈ l, 0 < x := by simp)
    (hs : l.sum = 8 := by decide) (hp_eq : p = mkPart8 l hp hs := by rfl)
    (hle_ok : (0, 2) ∈ YoungDiagram.ofRowLens l hl ∧ (2, 0) ∈ YoungDiagram.ofRowLens l hl := by
      decide)
    (hs_ok : ((Finset.range 6) ×ˢ (Finset.range 6)).filter
      (fun c ↦ c ∈ YoungDiagram.ofRowLens l hl ∧ c ∉ lam311) = S := by decide)
    (hn_ok : (S.filter (validC1On S)).card = n := by decide) :
    Nat.card (TauCeti.LRTableau lam311 (YoungDiagram.ofPartition p) mu21) = n := by
  rw [hp_eq, ofPartition_mkPart8 hl hp hs]
  have hle : lam311 ≤ YoungDiagram.ofRowLens l hl := lam311_le_iff.mpr hle_ok
  have hcard : (YoungDiagram.ofRowLens l hl).card = 8 := by
    rw [← YoungDiagram.sum_rowLens_eq_card, YoungDiagram.rowLens_ofRowLens_eq_self hp, hs]
  have hsdiff : (YoungDiagram.ofRowLens l hl).cells \ lam311.cells = S := by
    rw [sdiff_lam311_subset_fin6 hle hcard, hs_ok]
  rw [Nat.card_congr (lrTableauEquivValidC1 hle hcard), hsdiff, card_validC1On, hn_ok]

private noncomputable def mkExLRTab (l : List ℕ) (S : Finset (ℕ × ℕ)) (c₁ : ℕ × ℕ)
    (hl : l.SortedGE := by decide) (hp : ∀ x ∈ l, 0 < x := by simp)
    (hs : l.sum = 8 := by decide)
    (hle_ok : (0, 2) ∈ YoungDiagram.ofRowLens l hl ∧ (2, 0) ∈ YoungDiagram.ofRowLens l hl := by
      decide)
    (hs_ok : ((Finset.range 6) ×ˢ (Finset.range 6)).filter
      (fun c ↦ c ∈ YoungDiagram.ofRowLens l hl ∧ c ∉ lam311) = S := by decide)
    (hc_ok : validC1On S c₁ := by decide) :
    TauCeti.LRTableau lam311 (YoungDiagram.ofPartition (mkPart8 l hp hs)) mu21 :=
  (ofPartition_mkPart8 hl hp hs).symm ▸
    (lrTableauEquivValidC1 (lam311_le_iff.mpr hle_ok) (by
      rw [← YoungDiagram.sum_rowLens_eq_card, YoungDiagram.rowLens_ofRowLens_eq_self hp, hs])).symm
      ⟨c₁, by
        rwa [sdiff_lam311_subset_fin6 (lam311_le_iff.mpr hle_ok) (by
          rw [← YoungDiagram.sum_rowLens_eq_card, YoungDiagram.rowLens_ofRowLens_eq_self hp, hs]),
          hs_ok]⟩

private theorem mkExLRTab_apply (l : List ℕ) (S : Finset (ℕ × ℕ)) (c₁ : ℕ × ℕ)
    (i j : ℕ) (hl : l.SortedGE := by decide) (hp : ∀ x ∈ l, 0 < x := by simp)
    (hs : l.sum = 8 := by decide)
    (hle_ok : (0, 2) ∈ YoungDiagram.ofRowLens l hl ∧ (2, 0) ∈ YoungDiagram.ofRowLens l hl := by
      decide)
    (hs_ok : ((Finset.range 6) ×ˢ (Finset.range 6)).filter
      (fun c ↦ c ∈ YoungDiagram.ofRowLens l hl ∧ c ∉ lam311) = S := by decide)
    (hc_ok : validC1On S c₁ := by decide) :
    (mkExLRTab l S c₁ hl hp hs hle_ok hs_ok hc_ok).1 i j = if (i, j) = c₁ then 1 else 0 := by
  have hcast : ∀ {ν₁ ν₂ : YoungDiagram} (he : ν₁ = ν₂) (T : TauCeti.LRTableau lam311 ν₁ mu21),
      (he ▸ T).1 i j = T.1 i j := by
    intro ν₁ ν₂ he T; subst he; rfl
  change ((ofPartition_mkPart8 hl hp hs).symm ▸
    (lrTableauEquivValidC1 (lam311_le_iff.mpr hle_ok) _).symm ⟨c₁, _⟩).1 i j = _
  rw [hcast, lrTableauEquivValidC1_symm_apply]

/-- Tableau 1 of `Ex:SuperLRExample` (`SuperRSK.tex:4121-4125`), shape `(5, 2, 1)/(3, 1, 1)`. -/
noncomputable def exLRTab1 : TauCeti.LRTableau lam311 (YoungDiagram.ofPartition p521) mu21 :=
  mkExLRTab [5, 2, 1] {(0, 3), (0, 4), (1, 1)} (1, 1)
/-- Tableau 2 of `Ex:SuperLRExample` (`SuperRSK.tex:4128-4133`), shape `(5, 1, 1, 1)/(3, 1, 1)`. -/
noncomputable def exLRTab2 : TauCeti.LRTableau lam311 (YoungDiagram.ofPartition p5111) mu21 :=
  mkExLRTab [5, 1, 1, 1] {(0, 3), (0, 4), (3, 0)} (3, 0)
/-- Tableau 3 of `Ex:SuperLRExample` (`SuperRSK.tex:4136-4140`), shape `(4, 3, 1)/(3, 1, 1)`. -/
noncomputable def exLRTab3 : TauCeti.LRTableau lam311 (YoungDiagram.ofPartition p431) mu21 :=
  mkExLRTab [4, 3, 1] {(0, 3), (1, 1), (1, 2)} (1, 2)
/-- Tableau 4 of `Ex:SuperLRExample` (`SuperRSK.tex:4143-4148`), shape `(4, 2, 1, 1)/(3, 1, 1)`. -/
noncomputable def exLRTab4 : TauCeti.LRTableau lam311 (YoungDiagram.ofPartition p4211) mu21 :=
  mkExLRTab [4, 2, 1, 1] {(0, 3), (1, 1), (3, 0)} (3, 0)
/-- Tableau 5 of `Ex:SuperLRExample` (`SuperRSK.tex:4151-4155`), shape `(3, 3, 2)/(3, 1, 1)`. -/
noncomputable def exLRTab5 : TauCeti.LRTableau lam311 (YoungDiagram.ofPartition p332) mu21 :=
  mkExLRTab [3, 3, 2] {(1, 1), (1, 2), (2, 1)} (2, 1)
/-- Tableau 6 of `Ex:SuperLRExample` (`SuperRSK.tex:4158-4163`), shape `(3, 3, 1, 1)/(3, 1, 1)`. -/
noncomputable def exLRTab6 : TauCeti.LRTableau lam311 (YoungDiagram.ofPartition p3311) mu21 :=
  mkExLRTab [3, 3, 1, 1] {(1, 1), (1, 2), (3, 0)} (3, 0)
/-- Tableau 7 of `Ex:SuperLRExample` (`SuperRSK.tex:4167-4171`), shape `(4, 2, 2)/(3, 1, 1)`. -/
noncomputable def exLRTab7 : TauCeti.LRTableau lam311 (YoungDiagram.ofPartition p422) mu21 :=
  mkExLRTab [4, 2, 2] {(0, 3), (1, 1), (2, 1)} (2, 1)
/-- Tableau 8 of `Ex:SuperLRExample` (`SuperRSK.tex:4174-4180`),
shape `(4, 1, 1, 1, 1)/(3, 1, 1)`. -/
noncomputable def exLRTab8 : TauCeti.LRTableau lam311 (YoungDiagram.ofPartition p41111) mu21 :=
  mkExLRTab [4, 1, 1, 1, 1] {(0, 3), (3, 0), (4, 0)} (4, 0)
/-- Tableau 9 of `Ex:SuperLRExample` (`SuperRSK.tex:4183-4189`),
shape `(3, 2, 1, 1, 1)/(3, 1, 1)`. -/
noncomputable def exLRTab9 : TauCeti.LRTableau lam311 (YoungDiagram.ofPartition p32111) mu21 :=
  mkExLRTab [3, 2, 1, 1, 1] {(1, 1), (3, 0), (4, 0)} (4, 0)
/-- Tableau 10 of `Ex:SuperLRExample` (`SuperRSK.tex:4192-4197`), shape `(3, 2, 2, 1)/(3, 1, 1)`. -/
noncomputable def exLRTab10 : TauCeti.LRTableau lam311 (YoungDiagram.ofPartition p3221) mu21 :=
  mkExLRTab [3, 2, 2, 1] {(1, 1), (2, 1), (3, 0)} (2, 1)
/-- Tableau 11 of `Ex:SuperLRExample` (`SuperRSK.tex:4200-4205`), shape `(4, 2, 1, 1)/(3, 1, 1)`. -/
noncomputable def exLRTab11 : TauCeti.LRTableau lam311 (YoungDiagram.ofPartition p4211) mu21 :=
  mkExLRTab [4, 2, 1, 1] {(0, 3), (1, 1), (3, 0)} (1, 1)

private theorem exLRTab1_apply (i j : ℕ) :
    exLRTab1.1 i j = if (i, j) = (1, 1) then 1 else 0 :=
  mkExLRTab_apply [5, 2, 1] {(0, 3), (0, 4), (1, 1)} (1, 1) i j

private theorem exLRTab4_apply (i j : ℕ) :
    exLRTab4.1 i j = if (i, j) = (3, 0) then 1 else 0 :=
  mkExLRTab_apply [4, 2, 1, 1] {(0, 3), (1, 1), (3, 0)} (3, 0) i j

private theorem exLRTab11_apply (i j : ℕ) :
    exLRTab11.1 i j = if (i, j) = (1, 1) then 1 else 0 :=
  mkExLRTab_apply [4, 2, 1, 1] {(0, 3), (1, 1), (3, 0)} (1, 1) i j

/-- The two classical LR tableaux of shape `(4, 2, 1, 1)/(3, 1, 1)` are distinct. -/
theorem exLRTab4_ne_exLRTab11 : exLRTab4 ≠ exLRTab11 := by
  intro h
  have h30 := congrArg (fun T : TauCeti.LRTableau lam311 (YoungDiagram.ofPartition p4211) mu21 ↦
    T.1 3 0) h
  rw [exLRTab4_apply, exLRTab11_apply] at h30
  simp at h30

private theorem exLR_ne_p4211 :
    ∀ x ∈ [p431, p332, p3311, p521, p5111, p422, p41111, p32111, p3221], x ≠ p4211 := by
  have hn := exLRPartitions_nodup
  rw [exLRPartitions, show [p431, p332, p3311, p521, p5111, p4211, p422, p41111, p32111, p3221] =
    [p431, p332, p3311, p521, p5111] ++ p4211 :: [p422, p41111, p32111, p3221] from rfl,
    List.nodup_append] at hn
  intro x hx heq; subst heq
  rw [show [p431, p332, p3311, p521, p5111, p422, p41111, p32111, p3221] =
    [p431, p332, p3311, p521, p5111] ++ [p422, p41111, p32111, p3221] from rfl,
    List.mem_append] at hx
  rcases hx with h1 | h2
  · exact hn.2.2 _ h1 _ List.mem_cons_self rfl
  · exact (List.nodup_cons.mp hn.2.1).1 h2

private theorem mem_exLRPartitions_iff (κ : (8 : ℕ).Partition) :
    κ ∈ exLRPartitions ↔
      κ = p4211 ∨ κ ∈ [p431, p332, p3311, p521, p5111, p422, p41111, p32111, p3221] := by
  simp only [exLRPartitions, List.mem_cons, List.not_mem_nil, or_false]
  constructor <;> intro h <;> rcases h with h | h | h | h | h | h | h | h | h | h <;> simp [h]

private theorem p611_notMem_exLRPartitions : p611 ∉ exLRPartitions := by
  intro h
  have hm := List.mem_map_of_mem (f := fun p : (8 : ℕ).Partition ↦
    (YoungDiagram.ofPartition p).rowLens) h
  rw [p611_rowLens, exLRPartitions_map_rowLens] at hm; revert hm; decide

private theorem p311111_notMem_exLRPartitions : p311111 ∉ exLRPartitions := by
  intro h
  have hm := List.mem_map_of_mem (f := fun p : (8 : ℕ).Partition ↦
    (YoungDiagram.ofPartition p).rowLens) h
  rw [p311111_rowLens, exLRPartitions_map_rowLens] at hm; revert hm; decide

/-- Exact classification of `Nat.card (TauCeti.LRTableau lam311 (YoungDiagram.ofPartition κ) mu21)`
across all partitions `κ` of `8` (`Ex:SuperLRExample`, `SuperRSK.tex:4118-4212`). -/
theorem exLR_lrTableau_card (κ : (8 : ℕ).Partition) :
    Nat.card (TauCeti.LRTableau lam311 (YoungDiagram.ofPartition κ) mu21) =
      if κ = p4211 then 2
      else if κ ∈ [p431, p332, p3311, p521, p5111, p422, p41111, p32111, p3221] then 1 else 0 := by
  by_cases hle : lam311 ≤ YoungDiagram.ofPartition κ
  · rcases exLR_partition_cases hle with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl
    · rw [lrCard_eq_p p611 [6, 1, 1] {(0, 3), (0, 4), (0, 5)} 0]
      have hnot := (mem_exLRPartitions_iff p611).not.mp p611_notMem_exLRPartitions
      rw [not_or] at hnot; simp [hnot.1, hnot.2]
    · rw [lrCard_eq_p p521 [5, 2, 1] {(0, 3), (0, 4), (1, 1)} 1]
      simp [exLR_ne_p4211 p521 (by simp)]
    · rw [lrCard_eq_p p5111 [5, 1, 1, 1] {(0, 3), (0, 4), (3, 0)} 1]
      simp [exLR_ne_p4211 p5111 (by simp)]
    · rw [lrCard_eq_p p431 [4, 3, 1] {(0, 3), (1, 1), (1, 2)} 1]
      simp [exLR_ne_p4211 p431 (by simp)]
    · rw [lrCard_eq_p p422 [4, 2, 2] {(0, 3), (1, 1), (2, 1)} 1]
      simp [exLR_ne_p4211 p422 (by simp)]
    · rw [lrCard_eq_p p4211 [4, 2, 1, 1] {(0, 3), (1, 1), (3, 0)} 2]
      simp
    · rw [lrCard_eq_p p41111 [4, 1, 1, 1, 1] {(0, 3), (3, 0), (4, 0)} 1]
      simp [exLR_ne_p4211 p41111 (by simp)]
    · rw [lrCard_eq_p p332 [3, 3, 2] {(1, 1), (1, 2), (2, 1)} 1]
      simp [exLR_ne_p4211 p332 (by simp)]
    · rw [lrCard_eq_p p3311 [3, 3, 1, 1] {(1, 1), (1, 2), (3, 0)} 1]
      simp [exLR_ne_p4211 p3311 (by simp)]
    · rw [lrCard_eq_p p3221 [3, 2, 2, 1] {(1, 1), (2, 1), (3, 0)} 1]
      simp [exLR_ne_p4211 p3221 (by simp)]
    · rw [lrCard_eq_p p32111 [3, 2, 1, 1, 1] {(1, 1), (3, 0), (4, 0)} 1]
      simp [exLR_ne_p4211 p32111 (by simp)]
    · rw [lrCard_eq_p p311111 [3, 1, 1, 1, 1, 1] {(3, 0), (4, 0), (5, 0)} 0]
      have hnot := (mem_exLRPartitions_iff p311111).not.mp p311111_notMem_exLRPartitions
      rw [not_or] at hnot; simp [hnot.1, hnot.2]
  · rw [@Nat.card_of_isEmpty _ (TauCeti.isEmpty_lrTableau_of_not_le hle)]
    have hnot : κ ∉ exLRPartitions := by
      intro hm; apply hle; rw [exLRPartitions] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact exLRTab3.1.le | exact exLRTab5.1.le | exact exLRTab6.1.le
        | exact exLRTab1.1.le | exact exLRTab2.1.le | exact exLRTab4.1.le
        | exact exLRTab7.1.le | exact exLRTab8.1.le | exact exLRTab9.1.le
        | exact exLRTab10.1.le
    have hnot' := (mem_exLRPartitions_iff κ).not.mp hnot
    rw [not_or] at hnot'; simp [hnot'.1, hnot'.2]

/-- Total count of classical Littlewood--Richardson tableaux in `Ex:SuperLRExample` is `11`. -/
theorem exLR_lrTableau_card_sum :
    ∑ κ : (8 : ℕ).Partition,
      Nat.card (TauCeti.LRTableau lam311 (YoungDiagram.ofPartition κ) mu21) = 11 := by
  have hsub : exLRPartitions.toFinset ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun κ _ hκ ↦ by
    rw [exLR_lrTableau_card]
    have hnot : κ ∉ exLRPartitions := by simpa using hκ
    have hnot' := (mem_exLRPartitions_iff κ).not.mp hnot
    rw [not_or] at hnot'; simp [hnot'.1, hnot'.2])]
  rw [List.sum_toFinset _ exLRPartitions_nodup, exLRPartitions]
  simp [exLR_lrTableau_card, exLR_ne_p4211]

/-- Comparison of literal bottom-to-top left-to-right column reading versus `colReading.reverse`
on the first tableau `exLRTab1` (`SuperRSK.tex:4121-4125`). -/
theorem exLR_colReading_vs_reverse :
    ((SuperSkewTableau.equivSkewSemistandardYoungTableau lam311
        (YoungDiagram.ofPartition p521)).symm exLRTab1.1).colReading = [1, 0, 0] ∧
      ¬ ([1, 0, 0] : List ℕ).IsLatticeWord ∧
      ([1, 0, 0] : List ℕ).reverse.IsLatticeWord ∧
      exLRTab1.1.readingWord.IsLatticeWord := by
  let S₁ := (SuperSkewTableau.equivSkewSemistandardYoungTableau lam311
    (YoungDiagram.ofPartition p521)).symm exLRTab1.1
  have hS₁ : S₁.colReading = [1, 0, 0] := by
    have hle : lam311 ≤ YoungDiagram.ofPartition p521 := by
      rw [p521, ofPartition_mkPart8 (l := [5, 2, 1]) (by decide), lam311_le_iff]; decide
    have hcells : (YoungDiagram.ofPartition p521).cells \ lam311.cells =
      {(0, 3), (0, 4), (1, 1)} := by
      rw [sdiff_lam311_subset_fin6 hle (YoungDiagram.card_ofPartition p521),
        p521, ofPartition_mkPart8 (l := [5, 2, 1]) (by decide)]
      decide
    have hf : ∀ c ∈ (YoungDiagram.ofPartition p521).cells \ lam311.cells,
        S₁ c.1 c.2 = some (if c = (1, 1) then 1 else 0) := by
      intro ⟨i, j⟩ hc
      rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hc
      change (if (i, j) ∈ YoungDiagram.ofPartition p521 ∧ (i, j) ∉ lam311 then
        some (exLRTab1.1 i j) else none) = some (if (i, j) = (1, 1) then 1 else 0)
      rw [ite_eq_left hc, exLRTab1_apply]
    rw [colReading_eq_map_cellsByCol S₁ _ hf]
    have hrow : (YoungDiagram.ofPartition p521).rowLen 0 = 5 := by
      rw [← YoungDiagram.getD_rowLens, p521,
        rowLens_ofPartition_mkPart8 (l := [5, 2, 1]) (by decide)]; decide
    have hcol : (YoungDiagram.ofPartition p521).colLen 0 = 3 := by
      rw [← YoungDiagram.length_rowLens, p521,
        rowLens_ofPartition_mkPart8 (l := [5, 2, 1]) (by decide)]; decide
    rw [cellsByCol, hrow, hcol, hcells]
    decide
  refine ⟨hS₁, ?_, ?_, exLRTab1.2.2⟩
  · intro h
    have hcnt := List.isLatticeWord_iff.mp h [1] ⟨[0, 0], rfl⟩ 0
    simp at hcnt
  · exact List.isLatticeWord_of_pairwise_le (by decide) fun i ↦ by
      rcases i with _ | _ | i
      · decide
      · decide
      · simp

private def hook22Entry (i j : ℕ) : Fin 4 :=
  if j = 0 then 0 else if j = 1 then if i = 0 then 1 else 2 else if i = 0 then 1 else 3

private theorem hook22_row_ok {i j₁ j₂ : ℕ} (hj : j₁ < j₂) :
    superRowRel ex4Eps (hook22Entry i j₁) (hook22Entry i j₂) := by
  rw [superRowRel_def, ex4Eps_def]; dsimp only [hook22Entry]
  by_cases hi : i = 0 <;> by_cases hj10 : j₁ = 0 <;> by_cases hj11 : j₁ = 1 <;>
    by_cases hj21 : j₂ = 1 <;>
    simp only [hi, hj10, hj11, hj21, show j₂ ≠ 0 by omega, ↓reduceIte] <;>
    first | omega | decide

private theorem hook22_col_ok {i₁ i₂ j : ℕ} (hi : i₁ < i₂) (h : i₂ < 2 ∨ j < 2) :
    superColRel ex4Eps (hook22Entry i₁ j) (hook22Entry i₂ j) := by
  rw [superColRel_def, ex4Eps_def]; dsimp only [hook22Entry]
  by_cases hj0 : j = 0 <;> by_cases hj1 : j = 1 <;> by_cases hi10 : i₁ = 0 <;>
    simp only [hj0, hj1, hi10, show i₂ ≠ 0 by omega, ↓reduceIte] <;>
    first | omega | decide

private def hook22Tableau {ν : YoungDiagram} (h22 : (2, 2) ∉ ν) : SuperTableau ex4Eps ν where
  entry i j := if (i, j) ∈ ν then some (hook22Entry i j) else none
  isSome' {i j} h := by simp [h]
  zeros' {i j} h := by simp [h]
  row_rel' {i j₁ j₂ x y} hj h₂ hx hy := by
    have h₁ := ν.up_left_mem le_rfl hj.le h₂
    rw [ite_eq_left h₁, Option.some.injEq] at hx; rw [ite_eq_left h₂, Option.some.injEq] at hy
    subst hx; subst hy; exact hook22_row_ok hj
  col_rel' {i₁ i₂ j x y} hi h₂ hx hy := by
    have h₁ := ν.up_left_mem hi.le le_rfl h₂
    rw [ite_eq_left h₁, Option.some.injEq] at hx; rw [ite_eq_left h₂, Option.some.injEq] at hy
    subst hx; subst hy
    have hj : i₂ < 2 ∨ j < 2 := by
      by_contra hbad; rw [not_or, not_lt, not_lt] at hbad
      exact h22 (ν.up_left_mem hbad.1 hbad.2 h₂)
    exact hook22_col_ok hi hj

/-- Every partition `κ` of `8` has `(2, 2) ∉ YoungDiagram.ofPartition κ` (since a `3 × 3` rectangle
contains `9` cells) and therefore admits a `SuperTableau ex4Eps (YoungDiagram.ofPartition κ)`. -/
theorem exLR_nonempty_outer (κ : (8 : ℕ).Partition) :
    Nonempty (SuperTableau ex4Eps (YoungDiagram.ofPartition κ)) := by
  have h22 : (2, 2) ∉ YoungDiagram.ofPartition κ := by
    intro hmem
    let R : Finset (ℕ × ℕ) := (Finset.range 3) ×ˢ (Finset.range 3)
    have hsub : R ⊆ (YoungDiagram.ofPartition κ).cells := by
      intro ⟨i, j⟩ hij
      simp only [R, Finset.mem_product, Finset.mem_range] at hij
      exact (YoungDiagram.ofPartition κ).up_left_mem (by omega) (by omega) hmem
    have h9 := Finset.card_le_card hsub
    have hR : R.card = 9 := by decide
    have hc : (YoungDiagram.ofPartition κ).card = 8 := YoungDiagram.card_ofPartition κ
    rw [hR] at h9; change 9 ≤ (YoungDiagram.ofPartition κ).card at h9; omega
  exact ⟨hook22Tableau h22⟩

private def exLRRefTab : SuperTableau ex4Eps mu21 :=
  SuperTableau.ofRows (rows := [[1, 1], [3]])
    (List.isSuperTableauRows_cons.mpr ⟨by decide, by decide,
      (List.isSuperRowAbove_nil ex4Eps [1, 1]).append_singleton (by decide)
        (by rw [superColRel_def]; left; decide),
      List.isSuperTableauRows_cons.mpr ⟨by decide, by decide,
        List.isSuperRowAbove_nil _ _, List.isSuperTableauRows_nil _⟩⟩)
    (by rw [mu21_rowLens]; rfl)

private theorem toRows_exLRRefTab : exLRRefTab.toRows = [[1, 1], [3]] := by
  unfold exLRRefTab; exact SuperTableau.toRows_ofRows _ _

private theorem exLRRefTab_apply (i j : ℕ) :
    exLRRefTab i j = ([[1, 1], [3]] : List (List (Fin 4)))[i]?.bind (·[j]?) :=
  SuperTableau.ofRows_apply _ _ i j

private theorem colReading_exLRRefTab : exLRRefTab.colReading = [3, 1, 1] := by
  have hrow0 : mu21.rowLen 0 = 2 := by rw [mu21_rowLen]; decide
  have hcol0 : mu21.colLen 0 = 2 := by
    rw [← exLRRefTab.length_toRows, toRows_exLRRefTab]; decide
  rw [SuperTableau.colReading_def, hrow0, show List.range 2 = [0, 1] from rfl,
    List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    SuperTableau.colWord_def, SuperTableau.colWord_def, hcol0]
  simp only [exLRRefTab_apply]
  decide

private theorem skewFiberUniqueThree {ν : YoungDiagram}
    (S : lrSkewFiber ex4Eps lam311 ν exLRRefTab) :
    ∃ c₁ ∈ ν.cells \ lam311.cells, S.1 c₁.1 c₁.2 = some 3 ∧
      ∀ c ∈ ν.cells \ lam311.cells, c ≠ c₁ → S.1 c.1 c.2 = some 1 := by
  have hrel : SuperPlacticRel ex4Eps S.1.colReading [3, 1, 1] := by
    have hr := colReading_rectify_rel S.1
    rw [mem_lrSkewFiber.mp S.2, colReading_exLRRefTab] at hr; exact hr
  have hperm : S.1.colReading.Perm [3, 1, 1] := hrel.perm
  have hcnt3 : ((ν.cells \ lam311.cells).filter fun c ↦ S.1 c.1 c.2 = some 3).card = 1 := by
    rw [← S.1.count_colReading, hperm.count_eq]; decide
  obtain ⟨c₁, hc₁_eq⟩ := Finset.card_eq_one.mp hcnt3
  have hm3 : c₁ ∈ (ν.cells \ lam311.cells).filter fun c ↦ S.1 c.1 c.2 = some 3 := by
    rw [hc₁_eq]; exact Finset.mem_singleton_self _
  obtain ⟨hc₁_mem, hs3⟩ := Finset.mem_filter.mp hm3
  refine ⟨c₁, hc₁_mem, hs3, fun c hc hne ↦ ?_⟩
  have hin := (Finset.mem_sdiff.mp hc).1
  have hout := (Finset.mem_sdiff.mp hc).2
  let a := S.1.get c.1 c.2 hout hin
  have ha_eq : S.1 c.1 c.2 = some a := S.1.eq_some_get hout hin
  have ha_mem : a ∈ S.1.colReading := by
    rw [← List.count_pos_iff, S.1.count_colReading, Finset.card_pos]
    exact ⟨c, Finset.mem_filter.mpr ⟨hc, ha_eq⟩⟩
  have ha_13 : a = 1 ∨ a = 3 := by
    have hm := hperm.mem_iff.mp ha_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h <;> simp [h]
  rcases ha_13 with ha1 | ha3
  · rw [ha_eq, ha1]
  · exfalso; apply hne
    exact Finset.mem_singleton.mp (hc₁_eq ▸ Finset.mem_filter.mpr ⟨hc, ha3 ▸ ha_eq⟩)

private theorem skewFiberUniqueThree_choose_eq {ν : YoungDiagram}
    (S : lrSkewFiber ex4Eps lam311 ν exLRRefTab) {c₁ : ℕ × ℕ}
    (hc₁ : c₁ ∈ ν.cells \ lam311.cells) (h3 : S.1 c₁.1 c₁.2 = some 3) :
    (skewFiberUniqueThree S).choose = c₁ := by
  by_contra hne
  have h1 := (skewFiberUniqueThree S).choose_spec.2.2 c₁ hc₁ (Ne.symm hne)
  rw [h3] at h1; revert h1; decide

private noncomputable def lrSkewFiberEquivValidC1 {ν : YoungDiagram} (hle : lam311 ≤ ν)
    (hcard : ν.card = 8) :
    lrSkewFiber ex4Eps lam311 ν exLRRefTab ≃
      { c₁ : ℕ × ℕ // validC1On (ν.cells \ lam311.cells) c₁ } where
  toFun S := by
    classical
    have hsdiff := validC1_sdiff_card hle hcard
    let h := skewFiberUniqueThree S
    let c₁ := h.choose
    obtain ⟨hc₁_mem, hs3, hone⟩ := h.choose_spec
    change S.1 c₁.1 c₁.2 = some 3 at hs3
    change ∀ c ∈ ν.cells \ lam311.cells, c ≠ c₁ → S.1 c.1 c.2 = some 1 at hone
    have hrow : ∀ c ∈ ν.cells \ lam311.cells, c.1 = c₁.1 → c.2 ≤ c₁.2 := by
      rintro ⟨r, s⟩ hc hreq; dsimp only at hreq; subst hreq; by_contra hgt
      have hlt : c₁.2 < s := not_le.mp hgt
      have hne : (c₁.1, s) ≠ c₁ := fun h ↦ hlt.ne' (congrArg Prod.snd h)
      have hrel' := S.1.row_rel' hlt (Finset.mem_sdiff.mp hc₁_mem).2
        (Finset.mem_sdiff.mp hc).1 hs3 (hone _ hc hne)
      revert hrel'; decide
    have hnodup : ∀ a ∈ ν.cells \ lam311.cells, ∀ b ∈ ν.cells \ lam311.cells,
        a ≠ c₁ → b ≠ c₁ → a.2 = b.2 → a = b := by
      rintro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb hna hnb hceq; dsimp only at hceq; subst hceq
      by_contra hne
      rcases lt_trichotomy a1 b1 with hlt | heq | hgt
      · have hrel' := S.1.col_rel' hlt (Finset.mem_sdiff.mp ha).2
          (Finset.mem_sdiff.mp hb).1 (hone _ ha hna) (hone _ hb hnb)
        revert hrel'; decide
      · exact hne (congrArg (·, a2) heq)
      · have hrel' := S.1.col_rel' hgt (Finset.mem_sdiff.mp hb).2
          (Finset.mem_sdiff.mp ha).1 (hone _ hb hnb) (hone _ ha hna)
        revert hrel'; decide
    have hcol : ∀ c ∈ ν.cells \ lam311.cells, c.2 = c₁.2 → c.1 ≤ c₁.1 := by
      rintro ⟨r, s⟩ hc hceq; dsimp only at hceq; subst hceq; by_contra hgt
      have hlt : c₁.1 < r := not_le.mp hgt
      have hne : (r, c₁.2) ≠ c₁ := fun h ↦ hlt.ne' (congrArg Prod.fst h)
      have hrel' := S.1.col_rel' hlt (Finset.mem_sdiff.mp hc₁_mem).2
        (Finset.mem_sdiff.mp hc).1 hs3 (hone _ hc hne)
      revert hrel'; decide
    have hlat : ∃ c₀ ∈ ν.cells \ lam311.cells, c₀ ≠ c₁ ∧ c₀.1 < c₁.1 := by
      have hcol_map : S.1.colReading =
          (cellsByCol lam311 ν).map (fun c ↦ if c = c₁ then (3 : Fin 4) else 1) :=
        colReading_eq_map_cellsByCol S.1 _ fun c hc ↦ by
          by_cases he : c = c₁ <;> [simp [he, hs3]; simp [he, hone c hc he]]
      have hlen : (cellsByCol lam311 ν).length = 3 := (length_cellsByCol lam311 ν).trans hsdiff
      rcases hL : cellsByCol lam311 ν with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | rest⟩⟩⟩
      · simp [hL] at hlen
      · simp [hL] at hlen
      · simp [hL] at hlen
      · have hne2 : c₁ ≠ p2 := by
          intro he; subst he
          have hp0 : p0 ≠ c₁ := by
            have := List.nodup_cons.mp (hL ▸ nodup_cellsByCol lam311 ν)
            exact fun h ↦ this.1 (by simp [h])
          have hp1 : p1 ≠ c₁ := by
            have := List.nodup_cons.mp (List.nodup_cons.mp (hL ▸ nodup_cellsByCol lam311 ν)).2
            exact fun h ↦ this.1 (by simp [h])
          have hcr : S.1.colReading = [1, 1, 3] := by rw [hcol_map, hL]; simp [hp0, hp1]
          have hrs : (superRS ex4Eps S.1.colReading).1 = exLRRefTab.toRows := by
            rw [← SuperTableau.toRows_ofWord ex4Eps S.1.colReading,
              ← sigma_superTableau_eq_iff_toRows, ← rectify_eq_ofWord, mem_lrSkewFiber.mp S.2]
          rw [hcr, toRows_exLRRefTab] at hrs; revert hrs; decide
        have hp2_mem : p2 ∈ ν.cells \ lam311.cells := mem_cellsByCol.mp (by rw [hL]; simp)
        have hpw : p0 = c₁ ∨ p1 = c₁ := by
          have hc1L : c₁ ∈ [p0, p1, p2] := hL ▸ mem_cellsByCol.mpr hc₁_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc1L
          rcases hc1L with h | h | h
          · exact Or.inl h.symm
          · exact Or.inr h.symm
          · exact absurd h hne2
        have hord : c₁.2 < p2.2 ∨ (c₁.2 = p2.2 ∧ p2.1 < c₁.1) := by
          have hp := hL ▸ pairwise_cellsByCol lam311 ν
          rcases hpw with rfl | rfl
          · exact (List.pairwise_cons.mp hp).1 p2 (by simp)
          · exact (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 p2 (by simp)
        rcases hord with hc2 | ⟨_, hp1⟩
        · have hnot_lt : ¬ c₁.1 < p2.1 := fun hlt ↦
            not_both_lt_of_card_sdiff_eq_three hsdiff hc₁_mem hp2_mem hlt hc2
          have hne_row : p2.1 ≠ c₁.1 := fun h ↦ hc2.not_ge (hrow p2 hp2_mem h)
          exact ⟨p2, hp2_mem, hne2.symm, lt_of_le_of_ne (not_lt.mp hnot_lt) hne_row⟩
        · exact ⟨p2, hp2_mem, hne2.symm, hp1⟩
      · simp [hL] at hlen
    have hc1_pos : 0 < c₁.1 := by obtain ⟨c₀, _, _, hc₀_lt⟩ := hlat; omega
    exact ⟨c₁, hc₁_mem, hc1_pos, hrow, hnodup, hcol, hlat⟩
  invFun x := by
    rcases x with ⟨⟨r₁, s₁⟩, hc₁_mem, _, hrow, hnodup, hcol, hlat⟩
    have hsdiff := validC1_sdiff_card hle hcard
    let S : SuperSkewTableau ex4Eps lam311 ν :=
      { entry := fun i j ↦
          if (i, j) ∈ ν.cells \ lam311.cells then some (if (i, j) = (r₁, s₁) then 3 else 1)
          else none
        le := hle
        isSome' := fun {i j} hin hout ↦ by
          simp [Finset.mem_sdiff.mpr ⟨hout, hin⟩]
        none_inner' := fun {i j} hin ↦
          ite_eq_right_iff.mpr fun hc ↦ absurd hin (Finset.mem_sdiff.mp hc).2
        none_outer' := fun {i j} hout ↦
          ite_eq_right_iff.mpr fun hc ↦ absurd (Finset.mem_sdiff.mp hc).1 hout
        row_rel' := fun {i j₁ j₂ x y} hj hin₁ hout₂ hx hy ↦ by
          have h₁ : (i, j₁) ∈ ν.cells \ lam311.cells := Finset.mem_sdiff.mpr
            ⟨ν.up_left_mem le_rfl hj.le hout₂, hin₁⟩
          have h₂ : (i, j₂) ∈ ν.cells \ lam311.cells := Finset.mem_sdiff.mpr
            ⟨hout₂, fun hc ↦ hin₁ (lam311.up_left_mem le_rfl hj.le hc)⟩
          rw [ite_eq_left h₁, Option.some.injEq] at hx
          rw [ite_eq_left h₂, Option.some.injEq] at hy
          subst hx; subst hy
          by_cases heq1 : (i, j₁) = (r₁, s₁)
          · have hle2 := hrow (i, j₂) h₂ (Prod.mk.inj heq1).1
            have hj1_eq : j₁ = s₁ := (Prod.mk.inj heq1).2
            dsimp only at hle2; omega
          · by_cases heq2 : (i, j₂) = (r₁, s₁) <;>
              [rw [ite_eq_right heq1, ite_eq_left heq2];
               rw [ite_eq_right heq1, ite_eq_right heq2]] <;> decide
        col_rel' := fun {i₁ i₂ j x y} hi hin₁ hout₂ hx hy ↦ by
          have h₁ : (i₁, j) ∈ ν.cells \ lam311.cells := Finset.mem_sdiff.mpr
            ⟨ν.up_left_mem hi.le le_rfl hout₂, hin₁⟩
          have h₂ : (i₂, j) ∈ ν.cells \ lam311.cells := Finset.mem_sdiff.mpr
            ⟨hout₂, fun hc ↦ hin₁ (lam311.up_left_mem hi.le le_rfl hc)⟩
          rw [ite_eq_left h₁, Option.some.injEq] at hx
          rw [ite_eq_left h₂, Option.some.injEq] at hy
          subst hx; subst hy
          have hne1 : (i₁, j) ≠ (r₁, s₁) := fun h ↦ by
            have hle2 := hcol (i₂, j) h₂ (Prod.mk.inj h).2
            have hi1_eq : i₁ = r₁ := (Prod.mk.inj h).1
            dsimp only at hle2; omega
          have heq2 : (i₂, j) = (r₁, s₁) := by
            by_contra hne2
            exact hi.ne (congrArg Prod.fst (hnodup (i₁, j) h₁ (i₂, j) h₂ hne1 hne2 rfl))
          rw [ite_eq_right hne1, ite_eq_left heq2]; decide }
    have hrec : rectify S = ⟨mu21, exLRRefTab⟩ := by
      rw [rectify_eq_ofWord, sigma_superTableau_eq_iff_toRows, SuperTableau.toRows_ofWord,
        toRows_exLRRefTab]
      have hcol_map : S.colReading =
          (cellsByCol lam311 ν).map (fun c ↦ if c = (r₁, s₁) then (3 : Fin 4) else 1) :=
        colReading_eq_map_cellsByCol S _ fun ⟨i, j⟩ hc ↦ ite_eq_left hc
      have hlen : (cellsByCol lam311 ν).length = 3 := (length_cellsByCol lam311 ν).trans hsdiff
      obtain ⟨c₀, hc₀_mem, hc₀_ne, hc₀_lt⟩ := hlat
      have hc₀_le : s₁ ≤ c₀.2 := by
        by_contra hlt
        exact not_both_lt_of_card_sdiff_eq_three hsdiff hc₀_mem hc₁_mem hc₀_lt (not_le.mp hlt)
      rcases hL : cellsByCol lam311 ν with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | rest⟩⟩⟩
      · simp [hL] at hlen
      · simp [hL] at hlen
      · simp [hL] at hlen
      · have hne2 : (r₁, s₁) ≠ p2 := by
          intro he; subst he
          have hc₀_in : c₀ ∈ [p0, p1] := by
            have hm : c₀ ∈ [p0, p1, (r₁, s₁)] := hL ▸ mem_cellsByCol.mpr hc₀_mem
            simpa [hc₀_ne] using hm
          have hp := hL ▸ pairwise_cellsByCol lam311 ν
          have hord : c₀.2 < s₁ ∨ (c₀.2 = s₁ ∧ r₁ < c₀.1) := by
            rcases List.mem_cons.mp hc₀_in with rfl | hc₀'
            · exact (List.pairwise_cons.mp hp).1 (r₁, s₁) (by simp)
            · rw [List.mem_singleton.mp hc₀']
              exact (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 (r₁, s₁) (by simp)
          rcases hord with hlt | ⟨_, hgt⟩
          · exact hc₀_le.not_gt hlt
          · exact hc₀_lt.not_gt hgt
        have hnd := hL ▸ nodup_cellsByCol lam311 ν
        have hc1L : (r₁, s₁) ∈ [p0, p1, p2] := hL ▸ mem_cellsByCol.mpr hc₁_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc1L
        rcases hc1L with he | he | he
        · have hp1 : p1 ≠ (r₁, s₁) := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [he, h])
          have hp2 : p2 ≠ (r₁, s₁) := hne2.symm
          rw [hcol_map, hL, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
            ite_eq_left he.symm, ite_eq_right hp1, ite_eq_right hp2]; decide
        · have hp0 : p0 ≠ (r₁, s₁) := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [he, h])
          have hp2 : p2 ≠ (r₁, s₁) := hne2.symm
          rw [hcol_map, hL, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
            ite_eq_right hp0, ite_eq_left he.symm, ite_eq_right hp2]; decide
        · exact absurd he hne2
      · simp [hL] at hlen
    exact ⟨S, mem_lrSkewFiber.mpr hrec⟩
  left_inv S := by
    classical
    apply Subtype.ext; apply SuperSkewTableau.ext; intro i j
    let h := skewFiberUniqueThree S
    obtain ⟨_, hs3, hone⟩ := h.choose_spec
    change (if (i, j) ∈ ν.cells \ lam311.cells then
      some (if (i, j) = h.choose then 3 else 1) else none) = S.1 i j
    by_cases hij : (i, j) ∈ ν.cells \ lam311.cells
    · rw [ite_eq_left hij]
      by_cases heq : (i, j) = h.choose
      · rw [ite_eq_left heq]
        exact ((congrArg (fun p : ℕ × ℕ ↦ S.1 p.1 p.2) heq).trans hs3).symm
      · rw [ite_eq_right heq, hone (i, j) hij heq]
    · rw [ite_eq_right hij, S.1.none_of_notMem_sdiff hij]
  right_inv x := by
    rcases x with ⟨⟨r₁, s₁⟩, hc₁_mem, _, _, _, _, _⟩
    apply Subtype.ext
    exact skewFiberUniqueThree_choose_eq _ hc₁_mem (by
      dsimp only
      change (if (r₁, s₁) ∈ ν.cells \ lam311.cells then
        some (if (r₁, s₁) = (r₁, s₁) then (3 : Fin 4) else 1) else none) = some 3
      simp [hc₁_mem])

/-- Exact identification of the super Littlewood--Richardson coefficients `superLRCoeff ex4Eps
lam311 mu21 (YoungDiagram.ofPartition κ)` with the classical LR tableau counts for every
partition `κ` of `8` (`Ex:SuperLRExample`, `SuperRSK.tex:4118-4212`). -/
theorem exLR_superLRCoeff_eq (κ : (8 : ℕ).Partition) :
    superLRCoeff ex4Eps lam311 mu21 (YoungDiagram.ofPartition κ) =
      Nat.card (TauCeti.LRTableau lam311 (YoungDiagram.ofPartition κ) mu21) := by
  by_cases hle : lam311 ≤ YoungDiagram.ofPartition κ
  · rw [← card_lrSkewFiber ex4Eps hle (exLR_nonempty_outer κ) exLRRefTab]
    exact Nat.card_congr ((lrSkewFiberEquivValidC1 hle (YoungDiagram.card_ofPartition κ)).trans
      (lrTableauEquivValidC1 hle (YoungDiagram.card_ofPartition κ)).symm)
  · rw [superLRCoeff_eq_zero_of_not_le ex4Eps hle,
      @Nat.card_of_isEmpty _ (TauCeti.isEmpty_lrTableau_of_not_le hle)]

/-- **Exact 10-term expansion of $S_{(3,1,1)} S_{(2,1)}$** in $R_\Sigma$ and $\mathbb{Z}[X]$
(`Ex:SuperLRExample`, `SuperRSK.tex:4210-4211`). -/
theorem exLR_expansion :
    (superSchurPlactic ex4Eps lam311 * superSchurPlactic ex4Eps mu21 =
      superSchurPlactic ex4Eps (YoungDiagram.ofPartition p431) +
      superSchurPlactic ex4Eps (YoungDiagram.ofPartition p332) +
      superSchurPlactic ex4Eps (YoungDiagram.ofPartition p3311) +
      superSchurPlactic ex4Eps (YoungDiagram.ofPartition p521) +
      superSchurPlactic ex4Eps (YoungDiagram.ofPartition p5111) +
      (2 : ℤ) • superSchurPlactic ex4Eps (YoungDiagram.ofPartition p4211) +
      superSchurPlactic ex4Eps (YoungDiagram.ofPartition p422) +
      superSchurPlactic ex4Eps (YoungDiagram.ofPartition p41111) +
      superSchurPlactic ex4Eps (YoungDiagram.ofPartition p32111) +
      superSchurPlactic ex4Eps (YoungDiagram.ofPartition p3221)) ∧
    (superSchurPoly ex4Eps lam311 * superSchurPoly ex4Eps mu21 =
      superSchurPoly ex4Eps (YoungDiagram.ofPartition p431) +
      superSchurPoly ex4Eps (YoungDiagram.ofPartition p332) +
      superSchurPoly ex4Eps (YoungDiagram.ofPartition p3311) +
      superSchurPoly ex4Eps (YoungDiagram.ofPartition p521) +
      superSchurPoly ex4Eps (YoungDiagram.ofPartition p5111) +
      (2 : ℤ) • superSchurPoly ex4Eps (YoungDiagram.ofPartition p4211) +
      superSchurPoly ex4Eps (YoungDiagram.ofPartition p422) +
      superSchurPoly ex4Eps (YoungDiagram.ofPartition p41111) +
      superSchurPoly ex4Eps (YoungDiagram.ofPartition p32111) +
      superSchurPoly ex4Eps (YoungDiagram.ofPartition p3221)) := by
  have hpl : superSchurPlactic ex4Eps lam311 * superSchurPlactic ex4Eps mu21 =
      superSchurPlactic ex4Eps (YoungDiagram.ofPartition p431) +
      superSchurPlactic ex4Eps (YoungDiagram.ofPartition p332) +
      superSchurPlactic ex4Eps (YoungDiagram.ofPartition p3311) +
      superSchurPlactic ex4Eps (YoungDiagram.ofPartition p521) +
      superSchurPlactic ex4Eps (YoungDiagram.ofPartition p5111) +
      (2 : ℤ) • superSchurPlactic ex4Eps (YoungDiagram.ofPartition p4211) +
      superSchurPlactic ex4Eps (YoungDiagram.ofPartition p422) +
      superSchurPlactic ex4Eps (YoungDiagram.ofPartition p41111) +
      superSchurPlactic ex4Eps (YoungDiagram.ofPartition p32111) +
      superSchurPlactic ex4Eps (YoungDiagram.ofPartition p3221) := by
    rw [superSchurPlactic_mul]
    have hsum : (∑ ν : (lam311.card + mu21.card).Partition,
        (superLRCoeff ex4Eps lam311 mu21 (YoungDiagram.ofPartition ν) : ℤ) •
          superSchurPlactic ex4Eps (YoungDiagram.ofPartition ν)) =
        ∑ ν : (8 : ℕ).Partition,
          (superLRCoeff ex4Eps lam311 mu21 (YoungDiagram.ofPartition ν) : ℤ) •
            superSchurPlactic ex4Eps (YoungDiagram.ofPartition ν) := by
      have h8 : lam311.card + mu21.card = 8 := by rw [lam311_card, mu21_card]
      exact (fun n (hn : n = 8) ↦ by subst hn; rfl) _ h8
    rw [hsum]
    have hsub : exLRPartitions.toFinset ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub (fun κ _ hκ ↦ by
      rw [exLR_superLRCoeff_eq, exLR_lrTableau_card]
      have hnot : κ ∉ exLRPartitions := by simpa using hκ
      have hnot' := (mem_exLRPartitions_iff κ).not.mp hnot
      rw [not_or] at hnot'; simp [hnot'.1, hnot'.2])]
    rw [List.sum_toFinset _ exLRPartitions_nodup, exLRPartitions]
    simp [exLR_superLRCoeff_eq, exLR_lrTableau_card, exLR_ne_p4211]
    abel
  refine ⟨hpl, ?_⟩
  have hpoly := congrArg (placticToMvPolynomial ex4Eps) hpl
  simpa only [superSchurPoly_def, ← map_mul, map_add, map_zsmul] using hpoly

end ExSuperLRExample


/-! ### Single-Occurrence Witness for `L:SuperplacticLargestSmallest` -/

section WorkedNotesWitness

/-- Single-occurrence witness for `L:SuperplacticLargestSmallest` (`SuperRSK.tex:1240-1252`):
removing a *single* occurrence of the largest letter (`List.erase` or last occurrence) does not
preserve super-plactic equivalence:
1. Over `(Fin 2, hookParity 2 0)`, `[1, 0, 1] ~ [1, 1, 0]` (`SuperKnuthStep.swap_yxz`), yet
   `([1, 0, 1].erase 1) = [0, 1]` and `([1, 1, 0].erase 1) = [1, 0]` have distinct insertion
   tableaux (`[[0, 1]] ≠ [[0], [1]]`), hence are not super-plactic equivalent;
2. Over `(Fin 2, hookParity 1 1)`, `[0, 1, 1] ~ [1, 0, 1]`, yet removing the last occurrence of `1`
   yields `[0, 1]` and `[1, 0]`, which are not super-plactic equivalent.
Hence "removing the $i$ largest letters" requires removing *all* occurrences of each of the $i$
largest distinct letters (as proved in `largestSmallest_invariance`). -/
theorem errata_largestSmallest_single_occ :
    (SuperPlacticRel (hookParity 2 0) [1, 0, 1] [1, 1, 0] ∧
      ¬ SuperPlacticRel (hookParity 2 0) ([1, 0, 1].erase 1) ([1, 1, 0].erase 1)) ∧
    (SuperPlacticRel (hookParity 1 1) [0, 1, 1] [1, 0, 1] ∧
      ¬ SuperPlacticRel (hookParity 1 1) [0, 1] [1, 0]) := by
  refine ⟨⟨superPlacticRel_yxz_yzx (by decide) (by decide), fun h ↦ ?_⟩,
    ⟨superPlacticRel_xzy_zxy (by decide) (by decide), fun h ↦ ?_⟩⟩
  · rw [crossSectionProperty_rows] at h; revert h; decide
  · rw [crossSectionProperty_rows] at h; revert h; decide

end WorkedNotesWitness

end Papers.arxiv_2206_15451
end
