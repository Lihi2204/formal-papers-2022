module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Bahmanian, "Ryser's Theorem for
   $\rho$-latin Rectangles", arXiv:2201.04793, https://arxiv.org/abs/2201.04793. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Completion

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Foundations for $\rho$-Latin Rectangles, Overflow Sets, and Fitting Sequences

Foundational definitions, Ryser-type necessary conditions, overflow symbol sets $P_t$, fitting
sequences $(a_\ell, b_\ell)$, and concrete positive and negative non-vacuity witnesses from
Section 1 of Amin Bahmanian's "Ryser's Theorem for $\rho$-latin Rectangles" (`arXiv:2201.04793`,
2022-01-13).

## Main declarations

- `Papers.arxiv_2201_04793.IsRhoMultiplicity`, `isRhoMultiplicity_def`, `isRhoMultiplicity_iff`,
  `IsRhoMultiplicity.le_card`, `IsRhoMultiplicity.one_le`, `IsRhoMultiplicity.le_n`,
  `IsRhoMultiplicity.sum_eq`, `isRhoMultiplicity_const`: valid symbol multiplicity vectors
  $\rho : \kappa \to \mathbb{N}$ of order $n$.
- `Papers.arxiv_2201_04793.symbolOcc`, `symbolOcc_def`, `sum_symbolOcc_eq_mul`,
  `symbolOcc_le_card_rows`, `symbolOcc_le_card_cols`, `IsRhoLatinSquare`, `isRhoLatinSquare_def`,
  `isRhoLatinSquare_iff`, `IsRhoLatinRect`, `isRhoLatinRect_def`, `isRhoLatinRect_iff`,
  `IsRhoLatinSquare.isLatinRectangle`, `IsRhoLatinSquare.symbolOcc_eq`,
  `IsRhoLatinRect.isLatinRectangle`, `IsRhoLatinRect.symbolOcc_le_rho`,
  `IsRhoLatinSquare.isRhoLatinRect`, `isLatinSquare_iff_isRhoLatinSquare_const`: $\rho$-latin
  rectangles and squares and symbol occurrence counts $e_\ell$.
- `Papers.arxiv_2201_04793.CanCompleteRhoLatin`, `canCompleteRhoLatin_def`,
  `canCompleteRhoLatin_iff`, `CanCompleteRhoLatinFin`, `canCompleteRhoLatinFin_def`,
  `canCompleteRhoLatinFin_iff`, `CanCompleteRhoLatin.isRhoLatinRect`,
  `CanCompleteRhoLatinFin.isRhoLatinRect`, `CanCompleteRhoLatin.ryser_ineq`,
  `CanCompleteRhoLatinFin.ryser_ineq`: $\rho$-latin completion predicates and Ryser necessity.
- `Papers.arxiv_2201_04793.overflowSet`, `overflowSet_def`, `mem_overflowSet_iff`,
  `overflowSet_mono`, `overflowSet_min_subset_max`, `overflowSet_min_eq_inter`,
  `overflowSet_max_eq_union`, `IsFitting`, `isFitting_def`, `isFitting_iff`,
  `IsFitting.ryser_ineq`: overflow symbol sets $P_t$, fitting sequences, and Ryser necessity.
- `Papers.arxiv_2201_04793.witnessRectFinFour`, `witnessSquareFinFour`,
  `isRhoMultiplicity_one_finFour`, `isRhoLatinRect_witnessRectFinFour`,
  `isRhoLatinSquare_witnessSquareFinFour`, `canCompleteRhoLatinFin_witnessRectFinFour`,
  `isFitting_witnessRectFinFour`, `nonempty_overflowSet_and_fitting_finThree`,
  `not_isFitting_and_not_canComplete_finFour`: concrete non-vacuity witnesses.

## Source correspondence

`Ryser_s_Theorem_and_Latinized_Rectangles.tex` (`arXiv:2201.04793`):
- Section 1 (lines 76–133): multiplicity vectors, $\rho$-latin rectangles and squares, symbol
  occurrence counts $e_\ell$, completion predicates, Ryser necessity `\eqref{mainryserineq}`,
  overflow sets $P_t$, and fitting sequences .

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_04793

open LatinSquare

/-! ### Multiplicity vectors -/

section Multiplicity

/-- A symbol multiplicity vector `ρ : κ → ℕ` is valid of order `n` when `n ≤ Fintype.card κ`,
every symbol multiplicity satisfies `1 ≤ ρ ℓ ≤ n`, and `∑ ℓ : κ, ρ ℓ = n ^ 2`. -/
def IsRhoMultiplicity (n : ℕ) {κ : Type*} [Fintype κ] (ρ : κ → ℕ) : Prop :=
  n ≤ Fintype.card κ ∧ (∀ ℓ : κ, 1 ≤ ρ ℓ ∧ ρ ℓ ≤ n) ∧ ∑ ℓ : κ, ρ ℓ = n ^ 2

/-- Definitional unfolding of `IsRhoMultiplicity`. -/
lemma isRhoMultiplicity_def (n : ℕ) {κ : Type*} [Fintype κ] (ρ : κ → ℕ) :
    IsRhoMultiplicity n ρ =
      (n ≤ Fintype.card κ ∧ (∀ ℓ : κ, 1 ≤ ρ ℓ ∧ ρ ℓ ≤ n) ∧ ∑ ℓ : κ, ρ ℓ = n ^ 2) := rfl

/-- Characterization of `IsRhoMultiplicity n ρ`. -/
@[simp, grind =]
lemma isRhoMultiplicity_iff (n : ℕ) {κ : Type*} [Fintype κ] (ρ : κ → ℕ) :
    IsRhoMultiplicity n ρ ↔
      n ≤ Fintype.card κ ∧ (∀ ℓ : κ, 1 ≤ ρ ℓ ∧ ρ ℓ ≤ n) ∧ ∑ ℓ : κ, ρ ℓ = n ^ 2 := Iff.rfl

/-- Under `IsRhoMultiplicity n ρ`, `n` is at most the cardinality of `κ`. -/
theorem IsRhoMultiplicity.le_card {n : ℕ} {κ : Type*} [Fintype κ] {ρ : κ → ℕ}
    (hρ : IsRhoMultiplicity n ρ) : n ≤ Fintype.card κ := hρ.1

/-- Under `IsRhoMultiplicity n ρ`, every symbol has multiplicity at least `1`. -/
theorem IsRhoMultiplicity.one_le {n : ℕ} {κ : Type*} [Fintype κ] {ρ : κ → ℕ}
    (hρ : IsRhoMultiplicity n ρ) (ℓ : κ) : 1 ≤ ρ ℓ := (hρ.2.1 ℓ).1

/-- Under `IsRhoMultiplicity n ρ`, every symbol has multiplicity at most `n`. -/
theorem IsRhoMultiplicity.le_n {n : ℕ} {κ : Type*} [Fintype κ] {ρ : κ → ℕ}
    (hρ : IsRhoMultiplicity n ρ) (ℓ : κ) : ρ ℓ ≤ n := (hρ.2.1 ℓ).2

/-- Under `IsRhoMultiplicity n ρ`, the multiplicities sum to `n ^ 2`. -/
theorem IsRhoMultiplicity.sum_eq {n : ℕ} {κ : Type*} [Fintype κ] {ρ : κ → ℕ}
    (hρ : IsRhoMultiplicity n ρ) : ∑ ℓ : κ, ρ ℓ = n ^ 2 := hρ.2.2

/-- The constant multiplicity vector `fun _ : Fin n ↦ n` is valid for every `n ≥ 1`. -/
theorem isRhoMultiplicity_const {n : ℕ} (hn : 1 ≤ n) :
    IsRhoMultiplicity n (fun _ : Fin n ↦ n) :=
  ⟨by simp, fun _ ↦ ⟨hn, le_rfl⟩, by simp [sq]⟩

end Multiplicity

/-! ### $\rho$-latin squares, $\rho$-latin rectangles, and symbol occurrence counts -/

section RhoLatin

/-- Total number of occurrences of symbol `ℓ` across all cells of an array `L : R → C → κ`. -/
def symbolOcc {R C κ : Type*} [Fintype R] [Fintype C] [DecidableEq κ]
    (L : R → C → κ) (ℓ : κ) : ℕ :=
  subrectSymbolCount Finset.univ Finset.univ L ℓ

/-- Definitional unfolding of `symbolOcc`. -/
lemma symbolOcc_def {R C κ : Type*} [Fintype R] [Fintype C] [DecidableEq κ]
    (L : R → C → κ) (ℓ : κ) :
    symbolOcc L ℓ = subrectSymbolCount Finset.univ Finset.univ L ℓ := rfl

/-- Summing `symbolOcc L ℓ` over all symbols `ℓ : κ` equals `Fintype.card R * Fintype.card C`. -/
theorem sum_symbolOcc_eq_mul {R C κ : Type*} [Fintype R] [Fintype C] [Fintype κ] [DecidableEq κ]
    (L : R → C → κ) :
    ∑ ℓ : κ, symbolOcc L ℓ = Fintype.card R * Fintype.card C := by
  simp_rw [symbolOcc_def]
  simpa [Finset.card_univ] using
    sum_subrectSymbolCount_eq_card_mul (Finset.univ : Finset R) (Finset.univ : Finset C) L

/-- In a Latin rectangle `L : R → C → κ`, each symbol occurs at most `Fintype.card R` times. -/
theorem symbolOcc_le_card_rows {R C κ : Type*} [Fintype R] [Fintype C] [DecidableEq κ]
    {L : R → C → κ} (hL : IsLatinRectangle L) (ℓ : κ) : symbolOcc L ℓ ≤ Fintype.card R := by
  simpa [symbolOcc_def, Finset.card_univ] using
    (hL.isSubrectLatin Finset.univ Finset.univ).subrectSymbolCount_le_card_rows ℓ

/-- In a Latin rectangle `L : R → C → κ`, each symbol occurs at most `Fintype.card C` times. -/
theorem symbolOcc_le_card_cols {R C κ : Type*} [Fintype R] [Fintype C] [DecidableEq κ]
    {L : R → C → κ} (hL : IsLatinRectangle L) (ℓ : κ) : symbolOcc L ℓ ≤ Fintype.card C := by
  simpa [symbolOcc_def, Finset.card_univ] using
    (hL.isSubrectLatin Finset.univ Finset.univ).subrectSymbolCount_le_card_cols ℓ

/-- An array `L : R → C → κ` is a `ρ`-latin square when every row and column is injective and every
symbol `ℓ` occurs exactly `ρ ℓ` times. -/
def IsRhoLatinSquare {R C κ : Type*} [Fintype R] [Fintype C] [DecidableEq κ]
    (ρ : κ → ℕ) (L : R → C → κ) : Prop :=
  IsLatinRectangle L ∧ ∀ ℓ : κ, subrectSymbolCount Finset.univ Finset.univ L ℓ = ρ ℓ

/-- Definitional unfolding of `IsRhoLatinSquare`. -/
lemma isRhoLatinSquare_def {R C κ : Type*} [Fintype R] [Fintype C] [DecidableEq κ]
    (ρ : κ → ℕ) (L : R → C → κ) :
    IsRhoLatinSquare ρ L =
      (IsLatinRectangle L ∧ ∀ ℓ : κ, subrectSymbolCount Finset.univ Finset.univ L ℓ = ρ ℓ) := rfl

/-- Characterization of `IsRhoLatinSquare ρ L` using `symbolOcc`. -/
@[simp, grind =]
lemma isRhoLatinSquare_iff {R C κ : Type*} [Fintype R] [Fintype C] [DecidableEq κ]
    {ρ : κ → ℕ} {L : R → C → κ} :
    IsRhoLatinSquare ρ L ↔ IsLatinRectangle L ∧ ∀ ℓ : κ, symbolOcc L ℓ = ρ ℓ := Iff.rfl

/-- An array `L : R → C → κ` is a `ρ`-latin rectangle when every row and column is injective and
every symbol `ℓ` occurs at most `ρ ℓ` times. -/
def IsRhoLatinRect {R C κ : Type*} [Fintype R] [Fintype C] [DecidableEq κ]
    (ρ : κ → ℕ) (L : R → C → κ) : Prop :=
  IsLatinRectangle L ∧ ∀ ℓ : κ, subrectSymbolCount Finset.univ Finset.univ L ℓ ≤ ρ ℓ

/-- Definitional unfolding of `IsRhoLatinRect`. -/
lemma isRhoLatinRect_def {R C κ : Type*} [Fintype R] [Fintype C] [DecidableEq κ]
    (ρ : κ → ℕ) (L : R → C → κ) :
    IsRhoLatinRect ρ L =
      (IsLatinRectangle L ∧ ∀ ℓ : κ, subrectSymbolCount Finset.univ Finset.univ L ℓ ≤ ρ ℓ) := rfl

/-- Characterization of `IsRhoLatinRect ρ L` using `symbolOcc`. -/
@[simp, grind =]
lemma isRhoLatinRect_iff {R C κ : Type*} [Fintype R] [Fintype C] [DecidableEq κ]
    {ρ : κ → ℕ} {L : R → C → κ} :
    IsRhoLatinRect ρ L ↔ IsLatinRectangle L ∧ ∀ ℓ : κ, symbolOcc L ℓ ≤ ρ ℓ := Iff.rfl

/-- Every `ρ`-latin square is a Latin rectangle. -/
theorem IsRhoLatinSquare.isLatinRectangle {R C κ : Type*} [Fintype R] [Fintype C] [DecidableEq κ]
    {ρ : κ → ℕ} {L : R → C → κ} (hL : IsRhoLatinSquare ρ L) : IsLatinRectangle L := hL.1

/-- In a `ρ`-latin square, every symbol `ℓ` occurs exactly `ρ ℓ` times. -/
theorem IsRhoLatinSquare.symbolOcc_eq {R C κ : Type*} [Fintype R] [Fintype C] [DecidableEq κ]
    {ρ : κ → ℕ} {L : R → C → κ} (hL : IsRhoLatinSquare ρ L) (ℓ : κ) : symbolOcc L ℓ = ρ ℓ := hL.2 ℓ

/-- Every `ρ`-latin rectangle is a Latin rectangle. -/
theorem IsRhoLatinRect.isLatinRectangle {R C κ : Type*} [Fintype R] [Fintype C] [DecidableEq κ]
    {ρ : κ → ℕ} {L : R → C → κ} (hL : IsRhoLatinRect ρ L) : IsLatinRectangle L := hL.1

/-- In a `ρ`-latin rectangle, every symbol `ℓ` occurs at most `ρ ℓ` times. -/
theorem IsRhoLatinRect.symbolOcc_le_rho {R C κ : Type*} [Fintype R] [Fintype C] [DecidableEq κ]
    {ρ : κ → ℕ} {L : R → C → κ} (hL : IsRhoLatinRect ρ L) (ℓ : κ) : symbolOcc L ℓ ≤ ρ ℓ := hL.2 ℓ

/-- Every `ρ`-latin square is also a `ρ`-latin rectangle. -/
theorem IsRhoLatinSquare.isRhoLatinRect {R C κ : Type*} [Fintype R] [Fintype C] [DecidableEq κ]
    {ρ : κ → ℕ} {L : R → C → κ} (hL : IsRhoLatinSquare ρ L) : IsRhoLatinRect ρ L :=
  ⟨hL.1, fun ℓ ↦ (hL.2 ℓ).le⟩

/-- On a finite carrier `Fin n`, a square array is a standard Latin square iff it is a
`(fun _ ↦ n)`-latin square. -/
theorem isLatinSquare_iff_isRhoLatinSquare_const {n : ℕ} {L : Fin n → Fin n → Fin n} :
    IsLatinSquare L ↔ IsRhoLatinSquare (fun _ : Fin n ↦ n) L := by
  rw [isLatinSquare_iff_isLatinRectangle, isRhoLatinSquare_iff]
  refine ⟨fun hL ↦ ⟨hL, fun ℓ ↦ ?_⟩, fun hL ↦ hL.1⟩
  simpa [symbolOcc_def] using
    (hL.isSubrectLatin Finset.univ Finset.univ).subrectSymbolCount_univ_eq ℓ

/-- An array `L : R → C → κ` can be completed to a `ρ`-latin square on `R' × C'` along embeddings
`eR : R ↪ R'` and `eC : C ↪ C'` when there exists a `ρ`-latin square `L' : R' → C' → κ` agreeing
with `L` on the image of `(eR, eC)`. -/
def CanCompleteRhoLatin {R C R' C' κ : Type*} [Fintype R'] [Fintype C'] [DecidableEq κ]
    (ρ : κ → ℕ) (L : R → C → κ) (eR : R ↪ R') (eC : C ↪ C') : Prop :=
  ∃ L' : R' → C' → κ, IsRhoLatinSquare ρ L' ∧ ∀ i j, L' (eR i) (eC j) = L i j

/-- Definitional unfolding of `CanCompleteRhoLatin`. -/
lemma canCompleteRhoLatin_def {R C R' C' κ : Type*} [Fintype R'] [Fintype C'] [DecidableEq κ]
    (ρ : κ → ℕ) (L : R → C → κ) (eR : R ↪ R') (eC : C ↪ C') :
    CanCompleteRhoLatin ρ L eR eC =
      (∃ L' : R' → C' → κ, IsRhoLatinSquare ρ L' ∧ ∀ i j, L' (eR i) (eC j) = L i j) := rfl

/-- Characterization of `CanCompleteRhoLatin`. -/
@[simp, grind =]
lemma canCompleteRhoLatin_iff {R C R' C' κ : Type*} [Fintype R'] [Fintype C'] [DecidableEq κ]
    {ρ : κ → ℕ} {L : R → C → κ} {eR : R ↪ R'} {eC : C ↪ C'} :
    CanCompleteRhoLatin ρ L eR eC ↔
      ∃ L' : R' → C' → κ, IsRhoLatinSquare ρ L' ∧ ∀ i j, L' (eR i) (eC j) = L i j := Iff.rfl

/-- An `r × s` array `L : Fin r → Fin s → Fin k` (with `r ≤ n`, `s ≤ n`) can be completed to an
`n × n` `ρ`-latin square in its top-left `r × s` subarray. -/
def CanCompleteRhoLatinFin {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n) (ρ : Fin k → ℕ)
    (L : Fin r → Fin s → Fin k) : Prop :=
  CanCompleteRhoLatin ρ L (Fin.castLEEmb hr) (Fin.castLEEmb hs)

/-- Definitional unfolding of `CanCompleteRhoLatinFin`. -/
lemma canCompleteRhoLatinFin_def {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n) (ρ : Fin k → ℕ)
    (L : Fin r → Fin s → Fin k) :
    CanCompleteRhoLatinFin hr hs ρ L =
      CanCompleteRhoLatin ρ L (Fin.castLEEmb hr) (Fin.castLEEmb hs) := rfl

/-- Characterization of `CanCompleteRhoLatinFin` as existence of an extending `n × n`
`ρ`-latin square. -/
@[simp, grind =]
lemma canCompleteRhoLatinFin_iff {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n) {ρ : Fin k → ℕ}
    {L : Fin r → Fin s → Fin k} :
    CanCompleteRhoLatinFin hr hs ρ L ↔
      ∃ L' : Fin n → Fin n → Fin k,
        IsRhoLatinSquare ρ L' ∧ ∀ (i : Fin r) (j : Fin s), L' (Fin.castLE hr i) (Fin.castLE hs j) =
          L i j := Iff.rfl

private lemma symbolOcc_eq_subrectSymbolCount_map {R C R' C' κ : Type*} [Fintype R] [Fintype C]
    [DecidableEq κ] {L : R → C → κ} {L' : R' → C' → κ} {eR : R ↪ R'} {eC : C ↪ C'}
    (hExt : ∀ i j, L' (eR i) (eC j) = L i j) (ℓ : κ) :
    symbolOcc L ℓ = subrectSymbolCount (Finset.univ.map eR) (Finset.univ.map eC) L' ℓ := by
  rw [symbolOcc_def, subrectSymbolCount_def, subrectSymbolCount_def]
  refine Finset.card_bij (fun p _ ↦ (eR p.1, eC p.2)) (fun p hp ↦ ?_)
    (fun _ _ _ _ hp ↦ Prod.ext (eR.injective (Prod.mk.inj hp).1)
      (eC.injective (Prod.mk.inj hp).2)) (fun q hq ↦ ?_)
  · rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_map.mpr ⟨p.1, Finset.mem_univ _, rfl⟩,
      Finset.mem_map.mpr ⟨p.2, Finset.mem_univ _, rfl⟩⟩, by rw [hExt, hp.2]⟩
  · rw [Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hq.1.1
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hq.1.2
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hExt, hi, hj, hq.2]⟩,
      Prod.ext hi hj⟩

/-- Any array `L` completable to a `ρ`-latin square is necessarily a `ρ`-latin rectangle. -/
theorem CanCompleteRhoLatin.isRhoLatinRect {R C R' C' κ : Type*} [Fintype R] [Fintype C]
    [Fintype R'] [Fintype C'] [DecidableEq κ] {ρ : κ → ℕ} {L : R → C → κ}
    {eR : R ↪ R'} {eC : C ↪ C'} (h : CanCompleteRhoLatin ρ L eR eC) :
    IsRhoLatinRect ρ L := by
  classical
  obtain ⟨L', hL', hExt⟩ := h
  refine ⟨⟨fun i j₁ j₂ hij ↦ eC.injective ?_, fun j i₁ i₂ hij ↦ eR.injective ?_⟩, fun ℓ ↦ ?_⟩
  · exact hL'.isLatinRectangle.row_injective (eR i)
      (by change L' (eR i) (eC j₁) = L' (eR i) (eC j₂); rw [hExt, hExt]; exact hij)
  · exact hL'.isLatinRectangle.col_injective (eC j)
      (by change L' (eR i₁) (eC j) = L' (eR i₂) (eC j); rw [hExt, hExt]; exact hij)
  · calc
      symbolOcc L ℓ = subrectSymbolCount (Finset.univ.map eR) (Finset.univ.map eC) L' ℓ :=
          symbolOcc_eq_subrectSymbolCount_map hExt ℓ
      _ ≤ subrectSymbolCount Finset.univ Finset.univ L' ℓ :=
          subrectSymbolCount_mono (Finset.subset_univ _) (Finset.subset_univ _) L' ℓ
      _ = ρ ℓ := hL'.symbolOcc_eq ℓ

/-- Any finite `r × s` array completable to an `n × n` `ρ`-latin square is a `ρ`-latin
rectangle. -/
theorem CanCompleteRhoLatinFin.isRhoLatinRect {r s n k : ℕ} {hr : r ≤ n} {hs : s ≤ n}
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k} (h : CanCompleteRhoLatinFin hr hs ρ L) :
    IsRhoLatinRect ρ L := CanCompleteRhoLatin.isRhoLatinRect h

/-- Necessary Ryser-type inequality for `ρ`-latin completion: if `L` embeds into a `ρ`-latin
square `L' : R' → C' → κ`, then
`Fintype.card R + Fintype.card C + ρ ℓ ≤ symbolOcc L ℓ + Fintype.card R' + Fintype.card C'`. -/
theorem CanCompleteRhoLatin.ryser_ineq {R C R' C' κ : Type*} [Fintype R] [Fintype C]
    [Fintype R'] [Fintype C'] [DecidableEq κ] {ρ : κ → ℕ} {L : R → C → κ}
    {eR : R ↪ R'} {eC : C ↪ C'} (h : CanCompleteRhoLatin ρ L eR eC) (ℓ : κ) :
    Fintype.card R + Fintype.card C + ρ ℓ ≤
      symbolOcc L ℓ + Fintype.card R' + Fintype.card C' := by
  classical
  obtain ⟨L', hL', hExt⟩ := h
  let R₀ : Finset R' := Finset.univ.map eR
  let C₀ : Finset C' := Finset.univ.map eC
  let F : Finset (R' × C') := (Finset.univ ×ˢ Finset.univ).filter (fun p ↦ L' p.1 p.2 = ℓ)
  have hF_card : F.card = ρ ℓ := hL'.symbolOcc_eq ℓ
  let F₀ : Finset (R' × C') := F.filter (fun p ↦ p.1 ∈ R₀ ∧ p.2 ∈ C₀)
  let F₁ : Finset (R' × C') := F.filter (fun p ↦ p.1 ∉ R₀)
  let F₂ : Finset (R' × C') := F.filter (fun p ↦ p.2 ∉ C₀)
  have hF_sub : F ⊆ (F₀ ∪ F₁) ∪ F₂ := by
    intro p hp
    by_cases h1 : p.1 ∈ R₀ <;> by_cases h2 : p.2 ∈ C₀
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h2⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h1⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h1⟩))
  have hF₀_card : F₀.card = symbolOcc L ℓ := by
    rw [symbolOcc_eq_subrectSymbolCount_map hExt ℓ, subrectSymbolCount_def]
    refine Finset.card_bij (fun p _ ↦ p) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ h) (fun q hq ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_filter] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hp.2, hp.1.2⟩
    · rw [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2⟩, hq.1⟩, rfl⟩
  have hF₁_card : F₁.card ≤ Fintype.card R' - Fintype.card R := by
    have hinj : Set.InjOn Prod.fst (F₁ : Set (R' × C')) := by
      intro p₁ hp₁ p₂ hp₂ hf
      obtain ⟨hp₁F, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)
      obtain ⟨hp₂F, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)
      refine Prod.ext hf (hL'.isLatinRectangle.row_injective p₁.1 ?_)
      rw [(Finset.mem_filter.mp hp₁F).2, ← (Finset.mem_filter.mp hp₂F).2, hf]
    have hle : F₁.card ≤ (Finset.univ \ R₀).card :=
      Finset.card_le_card_of_injOn Prod.fst (fun p hp ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hp
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp.2⟩) hinj
    simpa [R₀, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_map] using hle
  have hF₂_card : F₂.card ≤ Fintype.card C' - Fintype.card C := by
    have hinj : Set.InjOn Prod.snd (F₂ : Set (R' × C')) := by
      intro p₁ hp₁ p₂ hp₂ hs
      obtain ⟨hp₁F, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)
      obtain ⟨hp₂F, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)
      refine Prod.ext (hL'.isLatinRectangle.col_injective p₁.2 ?_) hs
      change L' p₁.1 p₁.2 = L' p₂.1 p₁.2
      rw [(Finset.mem_filter.mp hp₁F).2, ← (Finset.mem_filter.mp hp₂F).2, hs]
    have hle : F₂.card ≤ (Finset.univ \ C₀).card :=
      Finset.card_le_card_of_injOn Prod.snd (fun p hp ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hp
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp.2⟩) hinj
    simpa [C₀, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_map] using hle
  have hR_le : Fintype.card R ≤ Fintype.card R' := Fintype.card_le_of_embedding eR
  have hC_le : Fintype.card C ≤ Fintype.card C' := Fintype.card_le_of_embedding eC
  have hcard : F.card ≤ F₀.card + F₁.card + F₂.card :=
    (Finset.card_le_card hF_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

/-- Finite Ryser-type inequality for `CanCompleteRhoLatinFin`: if an `r × s` array `L` completes
to an `n × n` `ρ`-latin square, then `r + s + ρ ℓ ≤ symbolOcc L ℓ + 2 * n`. -/
theorem CanCompleteRhoLatinFin.ryser_ineq {r s n k : ℕ} {hr : r ≤ n} {hs : s ≤ n}
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k} (h : CanCompleteRhoLatinFin hr hs ρ L)
    (ℓ : Fin k) :
    r + s + ρ ℓ ≤ symbolOcc L ℓ + 2 * n := by
  have hle := CanCompleteRhoLatin.ryser_ineq h ℓ
  simp only [Fintype.card_fin] at hle
  omega

end RhoLatin

/-! ### Overflow symbol sets `P_t` and fitting sequences -/

section FittingSequences

/-- The overflow symbol set `P_t = {ℓ : κ | n - t < ρ ℓ - symbolOcc L ℓ}`. -/
def overflowSet {R C κ : Type*} [Fintype R] [Fintype C] [Fintype κ] [DecidableEq κ]
    (n t : ℕ) (ρ : κ → ℕ) (L : R → C → κ) : Finset κ :=
  Finset.univ.filter fun ℓ ↦ n - t < ρ ℓ - symbolOcc L ℓ

/-- Definitional unfolding of `overflowSet`. -/
lemma overflowSet_def {R C κ : Type*} [Fintype R] [Fintype C] [Fintype κ] [DecidableEq κ]
    (n t : ℕ) (ρ : κ → ℕ) (L : R → C → κ) :
    overflowSet n t ρ L = Finset.univ.filter fun ℓ ↦ n - t < ρ ℓ - symbolOcc L ℓ := rfl

/-- Membership characterization for `overflowSet`. -/
@[simp, grind =]
lemma mem_overflowSet_iff {R C κ : Type*} [Fintype R] [Fintype C] [Fintype κ] [DecidableEq κ]
    {n t : ℕ} {ρ : κ → ℕ} {L : R → C → κ} {ℓ : κ} :
    ℓ ∈ overflowSet n t ρ L ↔ n - t < ρ ℓ - symbolOcc L ℓ := by
  simp [overflowSet_def]

/-- `overflowSet n t ρ L` is monotone in `t`. -/
theorem overflowSet_mono {R C κ : Type*} [Fintype R] [Fintype C] [Fintype κ] [DecidableEq κ]
    (n : ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (ρ : κ → ℕ) (L : R → C → κ) :
    overflowSet n t₁ ρ L ⊆ overflowSet n t₂ ρ L := by
  intro ℓ hℓ
  rw [mem_overflowSet_iff] at hℓ ⊢
  omega

/-- `P_{min r s} ⊆ P_{max r s}`. -/
theorem overflowSet_min_subset_max {R C κ : Type*} [Fintype R] [Fintype C] [Fintype κ]
    [DecidableEq κ] (n r s : ℕ) (ρ : κ → ℕ) (L : R → C → κ) :
    overflowSet n (min r s) ρ L ⊆ overflowSet n (max r s) ρ L :=
  overflowSet_mono n (min_le_max) ρ L

/-- `P_{min r s} = P_r ∩ P_s`. -/
theorem overflowSet_min_eq_inter {R C κ : Type*} [Fintype R] [Fintype C] [Fintype κ]
    [DecidableEq κ] (n r s : ℕ) (ρ : κ → ℕ) (L : R → C → κ) :
    overflowSet n (min r s) ρ L = overflowSet n r ρ L ∩ overflowSet n s ρ L := by
  ext ℓ
  simp only [Finset.mem_inter, mem_overflowSet_iff]
  omega

/-- `P_{max r s} = P_r ∪ P_s`. -/
theorem overflowSet_max_eq_union {R C κ : Type*} [Fintype R] [Fintype C] [Fintype κ]
    [DecidableEq κ] (n r s : ℕ) (ρ : κ → ℕ) (L : R → C → κ) :
    overflowSet n (max r s) ρ L = overflowSet n r ρ L ∪ overflowSet n s ρ L := by
  ext ℓ
  simp only [Finset.mem_union, mem_overflowSet_iff]
  omega

/-- A pair of nonnegative integer sequences `(a, b : κ → ℕ)` is fitting with respect to
`(r, s, n, ρ, L)` when the total sums of `a` and `b` and the three-branch pointwise upper bound
on `a ℓ + b ℓ` hold over `overflowSet n (min r s) ρ L`,
`overflowSet n (max r s) ρ L \ overflowSet n (min r s) ρ L`, and the complement of
`overflowSet n (max r s) ρ L`. -/
def IsFitting {R C κ : Type*} [Fintype R] [Fintype C] [Fintype κ] [DecidableEq κ]
    (r s n : ℕ) (ρ : κ → ℕ) (L : R → C → κ) (a b : κ → ℕ) : Prop :=
  (∑ ℓ : κ, (a ℓ : ℤ) =
    (r : ℤ) * ((n : ℤ) - s) + ((overflowSet n r ρ L).card : ℤ) * ((n : ℤ) - r) -
      ∑ ℓ ∈ overflowSet n r ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ)) ∧
  (∑ ℓ : κ, (b ℓ : ℤ) =
    (s : ℤ) * ((n : ℤ) - r) + ((overflowSet n s ρ L).card : ℤ) * ((n : ℤ) - s) -
      ∑ ℓ ∈ overflowSet n s ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ)) ∧
  ∀ ℓ : κ,
    (ℓ ∈ overflowSet n (min r s) ρ L →
      (a ℓ : ℤ) + b ℓ ≤ 2 * (n : ℤ) - r - s + symbolOcc L ℓ - ρ ℓ) ∧
    (ℓ ∈ overflowSet n (max r s) ρ L \ overflowSet n (min r s) ρ L →
      (a ℓ : ℤ) + b ℓ ≤ (n : ℤ) - (max r s : ℕ)) ∧
    (ℓ ∉ overflowSet n (max r s) ρ L →
      (a ℓ : ℤ) + b ℓ ≤ (ρ ℓ : ℤ) - symbolOcc L ℓ)

/-- Definitional unfolding of `IsFitting`. -/
lemma isFitting_def {R C κ : Type*} [Fintype R] [Fintype C] [Fintype κ] [DecidableEq κ]
    (r s n : ℕ) (ρ : κ → ℕ) (L : R → C → κ) (a b : κ → ℕ) :
    IsFitting r s n ρ L a b =
      ((∑ ℓ : κ, (a ℓ : ℤ) =
        (r : ℤ) * ((n : ℤ) - s) + ((overflowSet n r ρ L).card : ℤ) * ((n : ℤ) - r) -
          ∑ ℓ ∈ overflowSet n r ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ)) ∧
      (∑ ℓ : κ, (b ℓ : ℤ) =
        (s : ℤ) * ((n : ℤ) - r) + ((overflowSet n s ρ L).card : ℤ) * ((n : ℤ) - s) -
          ∑ ℓ ∈ overflowSet n s ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ)) ∧
      ∀ ℓ : κ,
        (ℓ ∈ overflowSet n (min r s) ρ L →
          (a ℓ : ℤ) + b ℓ ≤ 2 * (n : ℤ) - r - s + symbolOcc L ℓ - ρ ℓ) ∧
        (ℓ ∈ overflowSet n (max r s) ρ L \ overflowSet n (min r s) ρ L →
          (a ℓ : ℤ) + b ℓ ≤ (n : ℤ) - (max r s : ℕ)) ∧
        (ℓ ∉ overflowSet n (max r s) ρ L →
          (a ℓ : ℤ) + b ℓ ≤ (ρ ℓ : ℤ) - symbolOcc L ℓ)) := rfl

/-- Characterization of `IsFitting r s n ρ L a b`. -/
@[simp, grind =]
lemma isFitting_iff {R C κ : Type*} [Fintype R] [Fintype C] [Fintype κ] [DecidableEq κ]
    {r s n : ℕ} {ρ : κ → ℕ} {L : R → C → κ} {a b : κ → ℕ} :
    IsFitting r s n ρ L a b ↔
      (∑ ℓ : κ, (a ℓ : ℤ) =
        (r : ℤ) * ((n : ℤ) - s) + ((overflowSet n r ρ L).card : ℤ) * ((n : ℤ) - r) -
          ∑ ℓ ∈ overflowSet n r ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ)) ∧
      (∑ ℓ : κ, (b ℓ : ℤ) =
        (s : ℤ) * ((n : ℤ) - r) + ((overflowSet n s ρ L).card : ℤ) * ((n : ℤ) - s) -
          ∑ ℓ ∈ overflowSet n s ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ)) ∧
      ∀ ℓ : κ,
        (ℓ ∈ overflowSet n (min r s) ρ L →
          (a ℓ : ℤ) + b ℓ ≤ 2 * (n : ℤ) - r - s + symbolOcc L ℓ - ρ ℓ) ∧
        (ℓ ∈ overflowSet n (max r s) ρ L \ overflowSet n (min r s) ρ L →
          (a ℓ : ℤ) + b ℓ ≤ (n : ℤ) - (max r s : ℕ)) ∧
        (ℓ ∉ overflowSet n (max r s) ρ L →
          (a ℓ : ℤ) + b ℓ ≤ (ρ ℓ : ℤ) - symbolOcc L ℓ) := Iff.rfl

/-- Existence of a fitting sequence for `(r, s, n, ρ, L)` with `r ≤ n` and `s ≤ n` implies the
necessary Ryser-type inequality `r + s + ρ ℓ ≤ symbolOcc L ℓ + 2 * n`. -/
theorem IsFitting.ryser_ineq {R C κ : Type*} [Fintype R] [Fintype C] [Fintype κ] [DecidableEq κ]
    {r s n : ℕ} (hr : r ≤ n) (hs : s ≤ n) {ρ : κ → ℕ} {L : R → C → κ} {a b : κ → ℕ}
    (hfit : IsFitting r s n ρ L a b) (ℓ : κ) :
    r + s + ρ ℓ ≤ symbolOcc L ℓ + 2 * n := by
  by_cases hmem : ℓ ∈ overflowSet n (min r s) ρ L
  · have hbd := (hfit.2.2 ℓ).1 hmem
    omega
  · rw [mem_overflowSet_iff] at hmem
    omega

end FittingSequences

/-! ### Concrete non-vacuity witnesses -/

section NonVacuity

/-- Concrete `1 × 1` rectangle on `Fin 4` symbols (`(0, 0) ↦ 0`). -/
def witnessRectFinFour : Fin 1 → Fin 1 → Fin 4 := fun _ _ ↦ 0

/-- Definitional unfolding of `witnessRectFinFour`. -/
lemma witnessRectFinFour_def : witnessRectFinFour = fun _ _ : Fin 1 ↦ (0 : Fin 4) := rfl

/-- Evaluating `witnessRectFinFour` at `(i, j)` returns `0`. -/
@[simp, grind =]
lemma witnessRectFinFour_apply (i j : Fin 1) : witnessRectFinFour i j = 0 := rfl

/-- Concrete `2 × 2` `1`-latin square on `Fin 4` symbols: `![![0, 1], ![2, 3]]`, extending
`witnessRectFinFour`. -/
def witnessSquareFinFour : Fin 2 → Fin 2 → Fin 4 := fun i j ↦ ⟨2 * i.1 + j.1, by omega⟩

/-- Definitional unfolding of `witnessSquareFinFour`. -/
lemma witnessSquareFinFour_def :
    witnessSquareFinFour = fun i j : Fin 2 ↦ (⟨2 * i.1 + j.1, by omega⟩ : Fin 4) := rfl

/-- Evaluating `witnessSquareFinFour` at `(i, j)` returns `⟨2 * i.1 + j.1, _⟩`. -/
@[simp, grind =]
lemma witnessSquareFinFour_apply (i j : Fin 2) :
    witnessSquareFinFour i j = ⟨2 * i.1 + j.1, by omega⟩ := rfl

/-- The all-ones multiplicity vector on `Fin 4` satisfies `IsRhoMultiplicity 2`. -/
theorem isRhoMultiplicity_one_finFour : IsRhoMultiplicity 2 (fun _ : Fin 4 ↦ 1) := by
  rw [isRhoMultiplicity_iff]; decide

/-- `witnessRectFinFour` is a valid `(fun _ : Fin 4 ↦ 1)`-latin rectangle. -/
theorem isRhoLatinRect_witnessRectFinFour :
    IsRhoLatinRect (fun _ : Fin 4 ↦ 1) witnessRectFinFour := by
  rw [isRhoLatinRect_iff]
  refine ⟨⟨fun _ _ _ _ ↦ Subsingleton.elim _ _, fun _ _ _ _ ↦ Subsingleton.elim _ _⟩, ?_⟩
  decide

/-- `witnessSquareFinFour` is a valid `(fun _ : Fin 4 ↦ 1)`-latin square. -/
theorem isRhoLatinSquare_witnessSquareFinFour :
    IsRhoLatinSquare (fun _ : Fin 4 ↦ 1) witnessSquareFinFour := by
  rw [isRhoLatinSquare_iff]; exact ⟨⟨by decide, by decide⟩, by decide⟩

/-- `witnessRectFinFour` completes to `witnessSquareFinFour` as a `(fun _ : Fin 4 ↦ 1)`-latin
square of order `2`. -/
theorem canCompleteRhoLatinFin_witnessRectFinFour :
    CanCompleteRhoLatinFin (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
      (fun _ : Fin 4 ↦ 1) witnessRectFinFour :=
  ⟨witnessSquareFinFour, isRhoLatinSquare_witnessSquareFinFour, fun i j ↦ by revert i j; decide⟩

/-- The pair `(a, b)` with `a = ![0, 1, 0, 0]` and `b = ![0, 0, 1, 0]` is a fitting sequence for
`witnessRectFinFour` with `n = 2`, `ρ = fun _ ↦ 1`. -/
theorem isFitting_witnessRectFinFour :
    IsFitting 1 1 2 (fun _ : Fin 4 ↦ 1) witnessRectFinFour ![0, 1, 0, 0] ![0, 0, 1, 0] := by
  rw [isFitting_iff]; decide

/-- Concrete `1 × 1` rectangle on `Fin 3` symbols (`(0, 0) ↦ 1`) with non-uniform multiplicity
`![2, 1, 1]`, exercising a nonempty `overflowSet` `{0}` and fitting sequence `a = b = 0`. -/
theorem nonempty_overflowSet_and_fitting_finThree :
    IsRhoMultiplicity 2 (![2, 1, 1] : Fin 3 → ℕ) ∧
      IsRhoLatinRect ![2, 1, 1] (fun (_ _ : Fin 1) ↦ (1 : Fin 3)) ∧
      (0 : Fin 3) ∈ overflowSet 2 1 ![2, 1, 1] (fun (_ _ : Fin 1) ↦ (1 : Fin 3)) ∧
      IsFitting 1 1 2 ![2, 1, 1] (fun (_ _ : Fin 1) ↦ (1 : Fin 3)) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      CanCompleteRhoLatinFin (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
        ![2, 1, 1] (fun (_ _ : Fin 1) ↦ (1 : Fin 3)) := by
  refine ⟨by rw [isRhoMultiplicity_iff]; decide, ?_, by decide, by rw [isFitting_iff]; decide, ?_⟩
  · rw [isRhoLatinRect_iff]
    refine ⟨⟨fun _ _ _ _ ↦ Subsingleton.elim _ _, fun _ _ _ _ ↦ Subsingleton.elim _ _⟩, ?_⟩
    decide
  · refine ⟨fun i j ↦ (![![1, 0], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) i j, ?_,
      fun i j ↦ by revert i j; decide⟩
    rw [isRhoLatinSquare_iff]; exact ⟨⟨by decide, by decide⟩, by decide⟩

/-- Negative benchmark: a `2 × 2` `![3, 2, 2, 2]`-latin rectangle missing symbol `0` fails
Ryser's bound `2 + 2 + 3 ≤ 0 + 2 * 3`, hence has no fitting sequence and cannot complete to
order `3`. -/
theorem not_isFitting_and_not_canComplete_finFour :
    let ρ : Fin 4 → ℕ := ![3, 2, 2, 2]
    let L : Fin 2 → Fin 2 → Fin 4 := fun i j ↦ if i = j then 1 else 2
    IsRhoMultiplicity 3 ρ ∧ IsRhoLatinRect ρ L ∧
      (∀ a b, ¬ IsFitting 2 2 3 ρ L a b) ∧
      ¬ CanCompleteRhoLatinFin (by decide : 2 ≤ 3) (by decide : 2 ≤ 3) ρ L := by
  intro ρ L
  refine ⟨by rw [isRhoMultiplicity_iff]; decide,
    by rw [isRhoLatinRect_iff]; exact ⟨⟨by decide, by decide⟩, by decide⟩, ?_, ?_⟩
  · intro a b hfit
    have h := hfit.ryser_ineq (by decide : 2 ≤ 3) (by decide : 2 ≤ 3) 0
    have h0 : symbolOcc L 0 = 0 := by decide
    have hr0 : ρ 0 = 3 := by decide
    omega
  · intro hcan
    have h := hcan.ryser_ineq 0
    have h0 : symbolOcc L 0 = 0 := by decide
    have hr0 : ρ 0 = 3 := by decide
    omega

end NonVacuity

end Papers.arxiv_2201_04793
