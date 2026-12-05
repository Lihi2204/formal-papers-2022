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

public import Papers.arxiv_2201_04793.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Missing-Count Operators and Fitting-Sequence Equivalences

Missing-count operators $\mu_K(i)$, $\mu_K(j)$, $\mu_I(\ell)$, $\mu_J(\ell)$ and double-counting
identities from Section 1, sum and minimum/truncated-difference equivalences from Section 2, and
the $P_r, P_s$-free fitting-sequence equivalences from Section 4 of Amin Bahmanian's "Ryser's
Theorem for $\rho$-latin Rectangles" (`arXiv:2201.04793`, 2022-01-13).

## Main declarations

- `Papers.arxiv_2201_04793.missingSymsInRow`, `missingSymsInRow_def`, `missingSymsInCol`,
  `missingSymsInCol_def`, `missingRowsForSym`, `missingRowsForSym_def`, `missingColsForSym`,
  `missingColsForSym_def`, `missingRowsSyms`, `missingRowsSyms_def`, `missingSymsRows`,
  `missingSymsRows_def`, `missingColsSyms`, `missingColsSyms_def`, `missingSymsCols`,
  `missingSymsCols_def`: missing-count operators $\mu_K(i)$, $\mu_K(j)$, $\mu_I(\ell)$,
  $\mu_J(\ell)$ and subset sums.
- `Papers.arxiv_2201_04793.missingRowsSyms_eq_missingSymsRows`,
  `missingColsSyms_eq_missingSymsCols`, `missingRowsForSym_le_card`, `missingColsForSym_le_card`,
  `missingSymsInRow_le_card`, `missingSymsInCol_le_card`, `missingRowsForSym_univ_eq`,
  `missingColsForSym_univ_eq`, `missingRowsForSym_add_compl`, `missingColsForSym_add_compl`,
  `missingRowsForSym_le_card_sub_symbolOcc`, `missingColsForSym_le_card_sub_symbolOcc`,
  `missingSymsInRow_univ_eq`, `missingSymsInCol_univ_eq`, `missingSymsInRow_add_compl`,
  `missingSymsInCol_add_compl`, `sum_missingRowsForSym_univ_eq`,
  `sum_missingColsForSym_univ_eq`: double-counting, cardinality bounds, and complement identities.
- `Papers.arxiv_2201_04793.sum_min_add_sub_eq`, `le_sum_min_iff_add_sum_sub_le`,
  `sum_le_sum_min_iff_sum_sub_le_sdiff`: sum and minimum/truncated-difference equivalences.
- `Papers.arxiv_2201_04793.isFitting_iff_posPart`, `isFitting_iff_nat`: $P_r, P_s$-free
  reformulations of `IsFitting` in `ℤ` and `ℕ`.

## Source correspondence

`Ryser_s_Theorem_and_Latinized_Rectangles.tex` (`arXiv:2201.04793`):
- Section 1 (lines 81–91): missing-count operators $\mu_K(i)$, $\mu_K(j)$, $\mu_I(\ell)$,
  $\mu_J(\ell)$ and double-counting/complement identities.
- Section 2, Remark  (lines 196–215): `sum_min_add_sub_eq`,
  `le_sum_min_iff_add_sum_sub_le`, `sum_le_sum_min_iff_sum_sub_le_sdiff`.
- Section 4, Remark on $P_r, P_s$-free fitting sequences (lines 542–550):
  `isFitting_iff_posPart`, `isFitting_iff_nat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_04793

open LatinSquare

/-! ### Missing-count operators -/

section MissingCounts

/-- Number of symbols in `K` missing from row `i` of `L`. -/
def missingSymsInRow {R C κ : Type*} [Fintype C] [DecidableEq κ]
    (L : R → C → κ) (K : Finset κ) (i : R) : ℕ := (K.filter fun ℓ ↦ ∀ j : C, L i j ≠ ℓ).card

/-- Definitional unfolding of `missingSymsInRow`. -/
lemma missingSymsInRow_def {R C κ : Type*} [Fintype C] [DecidableEq κ]
    (L : R → C → κ) (K : Finset κ) (i : R) :
    missingSymsInRow L K i = (K.filter fun ℓ ↦ ∀ j : C, L i j ≠ ℓ).card := rfl

/-- Number of symbols in `K` missing from column `j` of `L`. -/
def missingSymsInCol {R C κ : Type*} [Fintype R] [DecidableEq κ]
    (L : R → C → κ) (K : Finset κ) (j : C) : ℕ := (K.filter fun ℓ ↦ ∀ i : R, L i j ≠ ℓ).card

/-- Definitional unfolding of `missingSymsInCol`. -/
lemma missingSymsInCol_def {R C κ : Type*} [Fintype R] [DecidableEq κ]
    (L : R → C → κ) (K : Finset κ) (j : C) :
    missingSymsInCol L K j = (K.filter fun ℓ ↦ ∀ i : R, L i j ≠ ℓ).card := rfl

/-- Number of rows in `I` where symbol `ℓ` is missing in `L`. -/
def missingRowsForSym {R C κ : Type*} [Fintype C] [DecidableEq κ]
    (L : R → C → κ) (I : Finset R) (ℓ : κ) : ℕ := (I.filter fun i ↦ ∀ j : C, L i j ≠ ℓ).card

/-- Definitional unfolding of `missingRowsForSym`. -/
lemma missingRowsForSym_def {R C κ : Type*} [Fintype C] [DecidableEq κ]
    (L : R → C → κ) (I : Finset R) (ℓ : κ) :
    missingRowsForSym L I ℓ = (I.filter fun i ↦ ∀ j : C, L i j ≠ ℓ).card := rfl

/-- Number of columns in `J` where symbol `ℓ` is missing in `L`. -/
def missingColsForSym {R C κ : Type*} [Fintype R] [DecidableEq κ]
    (L : R → C → κ) (J : Finset C) (ℓ : κ) : ℕ := (J.filter fun j ↦ ∀ i : R, L i j ≠ ℓ).card

/-- Definitional unfolding of `missingColsForSym`. -/
lemma missingColsForSym_def {R C κ : Type*} [Fintype R] [DecidableEq κ]
    (L : R → C → κ) (J : Finset C) (ℓ : κ) :
    missingColsForSym L J ℓ = (J.filter fun j ↦ ∀ i : R, L i j ≠ ℓ).card := rfl

/-- Total missing symbol-row pairs counted by summing `missingSymsInRow L K i` over `i ∈ I`. -/
def missingRowsSyms {R C κ : Type*} [Fintype C] [DecidableEq κ]
    (L : R → C → κ) (I : Finset R) (K : Finset κ) : ℕ := ∑ i ∈ I, missingSymsInRow L K i

/-- Definitional unfolding of `missingRowsSyms`. -/
lemma missingRowsSyms_def {R C κ : Type*} [Fintype C] [DecidableEq κ]
    (L : R → C → κ) (I : Finset R) (K : Finset κ) :
    missingRowsSyms L I K = ∑ i ∈ I, missingSymsInRow L K i := rfl

/-- Total missing symbol-row pairs counted by summing `missingRowsForSym L I ℓ` over `ℓ ∈ K`. -/
def missingSymsRows {R C κ : Type*} [Fintype C] [DecidableEq κ]
    (L : R → C → κ) (I : Finset R) (K : Finset κ) : ℕ := ∑ ℓ ∈ K, missingRowsForSym L I ℓ

/-- Definitional unfolding of `missingSymsRows`. -/
lemma missingSymsRows_def {R C κ : Type*} [Fintype C] [DecidableEq κ]
    (L : R → C → κ) (I : Finset R) (K : Finset κ) :
    missingSymsRows L I K = ∑ ℓ ∈ K, missingRowsForSym L I ℓ := rfl

/-- Total missing symbol-column pairs counted by summing `missingSymsInCol L K j` over `j ∈ J`. -/
def missingColsSyms {R C κ : Type*} [Fintype R] [DecidableEq κ]
    (L : R → C → κ) (J : Finset C) (K : Finset κ) : ℕ := ∑ j ∈ J, missingSymsInCol L K j

/-- Definitional unfolding of `missingColsSyms`. -/
lemma missingColsSyms_def {R C κ : Type*} [Fintype R] [DecidableEq κ]
    (L : R → C → κ) (J : Finset C) (K : Finset κ) :
    missingColsSyms L J K = ∑ j ∈ J, missingSymsInCol L K j := rfl

/-- Total missing symbol-column pairs counted by summing `missingColsForSym L J ℓ` over
`ℓ ∈ K`. -/
def missingSymsCols {R C κ : Type*} [Fintype R] [DecidableEq κ]
    (L : R → C → κ) (J : Finset C) (K : Finset κ) : ℕ := ∑ ℓ ∈ K, missingColsForSym L J ℓ

/-- Definitional unfolding of `missingSymsCols`. -/
lemma missingSymsCols_def {R C κ : Type*} [Fintype R] [DecidableEq κ]
    (L : R → C → κ) (J : Finset C) (K : Finset κ) :
    missingSymsCols L J K = ∑ ℓ ∈ K, missingColsForSym L J ℓ := rfl

/-- Double-counting missing `(row, symbol)` incidences on `I × K`:
`missingRowsSyms L I K = missingSymsRows L I K`. -/
theorem missingRowsSyms_eq_missingSymsRows {R C κ : Type*} [Fintype C] [DecidableEq κ]
    (L : R → C → κ) (I : Finset R) (K : Finset κ) :
    missingRowsSyms L I K = missingSymsRows L I K := by
  rw [missingRowsSyms_def, missingSymsRows_def]
  simp_rw [missingSymsInRow_def, missingRowsForSym_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

/-- Double-counting missing `(column, symbol)` incidences on `J × K`:
`missingColsSyms L J K = missingSymsCols L J K`. -/
theorem missingColsSyms_eq_missingSymsCols {R C κ : Type*} [Fintype R] [DecidableEq κ]
    (L : R → C → κ) (J : Finset C) (K : Finset κ) :
    missingColsSyms L J K = missingSymsCols L J K := by
  rw [missingColsSyms_def, missingSymsCols_def]
  simp_rw [missingSymsInCol_def, missingColsForSym_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

/-- At most `I.card` rows in `I` can miss symbol `ℓ`. -/
theorem missingRowsForSym_le_card {R C κ : Type*} [Fintype C] [DecidableEq κ]
    (L : R → C → κ) (I : Finset R) (ℓ : κ) : missingRowsForSym L I ℓ ≤ I.card :=
  Finset.card_filter_le _ _

/-- At most `J.card` columns in `J` can miss symbol `ℓ`. -/
theorem missingColsForSym_le_card {R C κ : Type*} [Fintype R] [DecidableEq κ]
    (L : R → C → κ) (J : Finset C) (ℓ : κ) : missingColsForSym L J ℓ ≤ J.card :=
  Finset.card_filter_le _ _

/-- At most `K.card` symbols in `K` can be missing in row `i`. -/
theorem missingSymsInRow_le_card {R C κ : Type*} [Fintype C] [DecidableEq κ]
    (L : R → C → κ) (K : Finset κ) (i : R) : missingSymsInRow L K i ≤ K.card :=
  Finset.card_filter_le _ _

/-- At most `K.card` symbols in `K` can be missing in column `j`. -/
theorem missingSymsInCol_le_card {R C κ : Type*} [Fintype R] [DecidableEq κ]
    (L : R → C → κ) (K : Finset κ) (j : C) : missingSymsInCol L K j ≤ K.card :=
  Finset.card_filter_le _ _

/-- In a Latin rectangle `L : R → C → κ`, the total number of rows missing symbol `ℓ` equals
`Fintype.card R - symbolOcc L ℓ`. -/
theorem missingRowsForSym_univ_eq {R C κ : Type*} [Fintype R] [Fintype C] [DecidableEq κ]
    {L : R → C → κ} (hL : IsLatinRectangle L) (ℓ : κ) :
    missingRowsForSym L Finset.univ ℓ = Fintype.card R - symbolOcc L ℓ := by
  classical
  rw [missingRowsForSym_def, symbolOcc_def, subrectSymbolCount_def]
  let hit : Finset R := Finset.univ.filter fun i ↦ ∃ j : C, L i j = ℓ
  have hhit_card : hit.card =
      ((Finset.univ ×ˢ Finset.univ : Finset (R × C)).filter fun p ↦ L p.1 p.2 = ℓ).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hf ↦ ?_)
      (fun i hi ↦ ?_)
    · rw [Finset.mem_filter] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2, hp.2⟩
    · rw [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext hf (hL.row_injective p₁.1 (hp₁.2.trans (hf ▸ hp₂.2).symm))
    · obtain ⟨_, j, hj⟩ := Finset.mem_filter.mp hi
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
  have hmiss : (Finset.univ.filter fun i : R ↦ ∀ j : C, L i j ≠ ℓ) = Finset.univ \ hit := by
    ext i
    simp [hit]
  rw [hmiss, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hhit_card]

/-- In a Latin rectangle `L : R → C → κ`, the total number of columns missing symbol `ℓ` equals
`Fintype.card C - symbolOcc L ℓ`. -/
theorem missingColsForSym_univ_eq {R C κ : Type*} [Fintype R] [Fintype C] [DecidableEq κ]
    {L : R → C → κ} (hL : IsLatinRectangle L) (ℓ : κ) :
    missingColsForSym L Finset.univ ℓ = Fintype.card C - symbolOcc L ℓ := by
  classical
  have hocc : symbolOcc (fun j i ↦ L i j) ℓ = symbolOcc L ℓ := by
    rw [symbolOcc_def, symbolOcc_def, subrectSymbolCount_def, subrectSymbolCount_def]
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ hp ↦ Prod.ext (Prod.mk.inj hp).2 (Prod.mk.inj hp).1)
      (fun q hq ↦ ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hq).2⟩, rfl⟩)
  simpa [missingColsForSym_def, missingRowsForSym_def, hocc] using
    missingRowsForSym_univ_eq (L := fun j i ↦ L i j) ⟨hL.2, hL.1⟩ ℓ

/-- Complementary row-missing identity: in a Latin rectangle `L`,
`missingRowsForSym L I ℓ + missingRowsForSym L Iᶜ ℓ = Fintype.card R - symbolOcc L ℓ`. -/
theorem missingRowsForSym_add_compl {R C κ : Type*} [Fintype R] [Fintype C] [DecidableEq R]
    [DecidableEq κ] {L : R → C → κ} (hL : IsLatinRectangle L) (I : Finset R) (ℓ : κ) :
    missingRowsForSym L I ℓ + missingRowsForSym L Iᶜ ℓ = Fintype.card R - symbolOcc L ℓ := by
  rw [← missingRowsForSym_univ_eq hL ℓ]
  simp_rw [missingRowsForSym_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_add_sum_compl I (fun i ↦ if ∀ j : C, L i j ≠ ℓ then 1 else 0)

/-- Complementary column-missing identity: in a Latin rectangle `L`,
`missingColsForSym L J ℓ + missingColsForSym L Jᶜ ℓ = Fintype.card C - symbolOcc L ℓ`. -/
theorem missingColsForSym_add_compl {R C κ : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    [DecidableEq κ] {L : R → C → κ} (hL : IsLatinRectangle L) (J : Finset C) (ℓ : κ) :
    missingColsForSym L J ℓ + missingColsForSym L Jᶜ ℓ = Fintype.card C - symbolOcc L ℓ := by
  rw [← missingColsForSym_univ_eq hL ℓ]
  simp_rw [missingColsForSym_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_add_sum_compl J (fun j ↦ if ∀ i : R, L i j ≠ ℓ then 1 else 0)

/-- In a Latin rectangle `L`, any row subset `I` satisfies
`missingRowsForSym L I ℓ ≤ Fintype.card R - symbolOcc L ℓ`. -/
theorem missingRowsForSym_le_card_sub_symbolOcc {R C κ : Type*} [Fintype R] [Fintype C]
    [DecidableEq κ] {L : R → C → κ} (hL : IsLatinRectangle L) (I : Finset R) (ℓ : κ) :
    missingRowsForSym L I ℓ ≤ Fintype.card R - symbolOcc L ℓ := by
  classical
  have hsum := missingRowsForSym_add_compl hL I ℓ
  omega

/-- In a Latin rectangle `L`, any column subset `J` satisfies
`missingColsForSym L J ℓ ≤ Fintype.card C - symbolOcc L ℓ`. -/
theorem missingColsForSym_le_card_sub_symbolOcc {R C κ : Type*} [Fintype R] [Fintype C]
    [DecidableEq κ] {L : R → C → κ} (hL : IsLatinRectangle L) (J : Finset C) (ℓ : κ) :
    missingColsForSym L J ℓ ≤ Fintype.card C - symbolOcc L ℓ := by
  classical
  have hsum := missingColsForSym_add_compl hL J ℓ
  omega

/-- In a Latin rectangle `L : R → C → κ`, the number of symbols missing in row `i` is
`Fintype.card κ - Fintype.card C`. -/
theorem missingSymsInRow_univ_eq {R C κ : Type*} [Fintype C] [Fintype κ] [DecidableEq κ]
    {L : R → C → κ} (hL : IsLatinRectangle L) (i : R) :
    missingSymsInRow L Finset.univ i = Fintype.card κ - Fintype.card C := by
  rw [missingSymsInRow_def]
  have hfilt : (Finset.univ.filter fun ℓ : κ ↦ ∀ j : C, L i j ≠ ℓ) =
      Finset.univ \ Finset.univ.image (L i) := by ext ℓ; simp [eq_comm]
  have himg : (Finset.univ.image (L i)).card = Fintype.card C := by
    rw [Finset.card_image_of_injective _ (hL.row_injective i), Finset.card_univ]
  rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, himg]

/-- In a Latin rectangle `L : R → C → κ`, the number of symbols missing in column `j` is
`Fintype.card κ - Fintype.card R`. -/
theorem missingSymsInCol_univ_eq {R C κ : Type*} [Fintype R] [Fintype κ] [DecidableEq κ]
    {L : R → C → κ} (hL : IsLatinRectangle L) (j : C) :
    missingSymsInCol L Finset.univ j = Fintype.card κ - Fintype.card R :=
  missingSymsInRow_univ_eq (L := fun c r ↦ L r c) ⟨hL.2, hL.1⟩ j

/-- Complementary symbol-missing identity for a row `i`:
`missingSymsInRow L K i + missingSymsInRow L Kᶜ i = Fintype.card κ - Fintype.card C`. -/
theorem missingSymsInRow_add_compl {R C κ : Type*} [Fintype C] [Fintype κ] [DecidableEq κ]
    {L : R → C → κ} (hL : IsLatinRectangle L) (K : Finset κ) (i : R) :
    missingSymsInRow L K i + missingSymsInRow L Kᶜ i = Fintype.card κ - Fintype.card C := by
  rw [← missingSymsInRow_univ_eq hL i]
  simp_rw [missingSymsInRow_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_add_sum_compl K (fun ℓ ↦ if ∀ j : C, L i j ≠ ℓ then 1 else 0)

/-- Complementary symbol-missing identity for a column `j`:
`missingSymsInCol L K j + missingSymsInCol L Kᶜ j = Fintype.card κ - Fintype.card R`. -/
theorem missingSymsInCol_add_compl {R C κ : Type*} [Fintype R] [Fintype κ] [DecidableEq κ]
    {L : R → C → κ} (hL : IsLatinRectangle L) (K : Finset κ) (j : C) :
    missingSymsInCol L K j + missingSymsInCol L Kᶜ j = Fintype.card κ - Fintype.card R := by
  rw [← missingSymsInCol_univ_eq hL j]
  simp_rw [missingSymsInCol_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_add_sum_compl K (fun ℓ ↦ if ∀ i : R, L i j ≠ ℓ then 1 else 0)

/-- Summing `missingRowsForSym L I ℓ` over all symbols `ℓ : κ` equals
`I.card * (Fintype.card κ - Fintype.card C)`. -/
theorem sum_missingRowsForSym_univ_eq {R C κ : Type*} [Fintype C] [Fintype κ] [DecidableEq κ]
    {L : R → C → κ} (hL : IsLatinRectangle L) (I : Finset R) :
    ∑ ℓ : κ, missingRowsForSym L I ℓ = I.card * (Fintype.card κ - Fintype.card C) := by
  change missingSymsRows L I Finset.univ = _
  rw [← missingRowsSyms_eq_missingSymsRows, missingRowsSyms_def]
  calc
    ∑ i ∈ I, missingSymsInRow L Finset.univ i = ∑ _i ∈ I, (Fintype.card κ - Fintype.card C) :=
        Finset.sum_congr rfl fun i _ ↦ missingSymsInRow_univ_eq hL i
    _ = I.card * (Fintype.card κ - Fintype.card C) := by simp

/-- Summing `missingColsForSym L J ℓ` over all symbols `ℓ : κ` equals
`J.card * (Fintype.card κ - Fintype.card R)`. -/
theorem sum_missingColsForSym_univ_eq {R C κ : Type*} [Fintype R] [Fintype κ] [DecidableEq κ]
    {L : R → C → κ} (hL : IsLatinRectangle L) (J : Finset C) :
    ∑ ℓ : κ, missingColsForSym L J ℓ = J.card * (Fintype.card κ - Fintype.card R) := by
  change missingSymsCols L J Finset.univ = _
  rw [← missingColsSyms_eq_missingSymsCols, missingColsSyms_def]
  calc
    ∑ j ∈ J, missingSymsInCol L Finset.univ j = ∑ _j ∈ J, (Fintype.card κ - Fintype.card R) :=
        Finset.sum_congr rfl fun j _ ↦ missingSymsInCol_univ_eq hL j
    _ = J.card * (Fintype.card κ - Fintype.card R) := by simp

end MissingCounts

/-! ### Sum and minimum/truncated-difference identities -/

section OrderConditions

/-- Sum identity for min and truncated difference:
`∑ u ∈ Y, min (f u) (m u) + ∑ u ∈ Y, (f u - m u) = ∑ u ∈ Y, f u`. -/
theorem sum_min_add_sub_eq {α : Type*} (Y : Finset α) (f m : α → ℕ) :
    ∑ u ∈ Y, min (f u) (m u) + ∑ u ∈ Y, (f u - m u) = ∑ u ∈ Y, f u := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  omega

/-- General `min` / truncated-difference equivalence:
`t ≤ ∑ u ∈ Y, min (f u) (m u)` iff `t + ∑ u ∈ Y, (f u - m u) ≤ ∑ u ∈ Y, f u`. -/
theorem le_sum_min_iff_add_sum_sub_le {α : Type*} (Y : Finset α) (f m : α → ℕ) (t : ℕ) :
    t ≤ ∑ u ∈ Y, min (f u) (m u) ↔ t + ∑ u ∈ Y, (f u - m u) ≤ ∑ u ∈ Y, f u := by
  have hsum := sum_min_add_sub_eq Y f m
  omega

/-- Complement form of the `min` / truncated-difference equivalence for `A ⊆ X` when
`∑ x ∈ X, g x = ∑ u ∈ Y, f u`:
`∑ x ∈ A, g x ≤ ∑ u ∈ Y, min (f u) (m u)` iff `∑ u ∈ Y, (f u - m u) ≤ ∑ x ∈ X \ A, g x`. -/
theorem sum_le_sum_min_iff_sum_sub_le_sdiff {α β : Type*} [DecidableEq α] {X : Finset α}
    {Y : Finset β} {A : Finset α} (hA : A ⊆ X) (g : α → ℕ) (f m : β → ℕ)
    (hEq : ∑ x ∈ X, g x = ∑ u ∈ Y, f u) :
    ∑ x ∈ A, g x ≤ ∑ u ∈ Y, min (f u) (m u) ↔ ∑ u ∈ Y, (f u - m u) ≤ ∑ x ∈ X \ A, g x := by
  rw [le_sum_min_iff_add_sum_sub_le, ← hEq, ← Finset.sum_sdiff hA]
  omega

end OrderConditions

/-! ### Overflow-set-free fitting-sequence equivalences -/

section FittingEquiv

private lemma sum_toNat_overflow_eq {R C κ : Type*} [Fintype R] [Fintype C] [Fintype κ]
    [DecidableEq κ] {n t : ℕ} (ht : t ≤ n) {ρ : κ → ℕ} {L : R → C → κ}
    (hrect : ∀ ℓ : κ, symbolOcc L ℓ ≤ ρ ℓ) :
    ∑ ℓ : κ, ((((ρ ℓ : ℤ) + t - symbolOcc L ℓ - n).toNat : ℕ) : ℤ) =
      (∑ ℓ ∈ overflowSet n t ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ)) -
        ((overflowSet n t ρ L).card : ℤ) * ((n : ℤ) - t) := by
  have hsum :
      ∑ ℓ : κ, ((((ρ ℓ : ℤ) + t - symbolOcc L ℓ - n).toNat : ℕ) : ℤ) =
        ∑ ℓ ∈ overflowSet n t ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ - ((n : ℤ) - t)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun ℓ ↦ ℓ ∈ overflowSet n t ρ L)]
    have hfilter : Finset.univ.filter (fun ℓ ↦ ℓ ∈ overflowSet n t ρ L) = overflowSet n t ρ L := by
      ext ℓ
      simp
    have hzero :
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ ↦ ℓ ∉ overflowSet n t ρ L),
          ((((ρ ℓ : ℤ) + t - symbolOcc L ℓ - n).toNat : ℕ) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_overflowSet_iff, not_lt] at hℓ
      have hnonpos : (ρ ℓ : ℤ) + t - symbolOcc L ℓ - n ≤ 0 := by omega
      simp [Int.toNat_of_nonpos hnonpos]
    rw [hzero, add_zero, hfilter]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [mem_overflowSet_iff] at hℓ
    have hocc := hrect ℓ
    have hpos : 0 ≤ (ρ ℓ : ℤ) + t - symbolOcc L ℓ - n := by omega
    rw [Int.toNat_of_nonneg hpos]
    omega
  have hint_const : ∀ (s : Finset κ) (c : ℤ), ∑ _ ∈ s, c = (s.card : ℤ) * c := by
    intro s c
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ih, Int.natCast_add,
        Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_comm]
  rw [hsum, Finset.sum_sub_distrib, hint_const]

private lemma int_cast_sum {κ : Type*} (s : Finset κ) (f : κ → ℕ) :
    ((∑ ℓ ∈ s, f ℓ : ℕ) : ℤ) = ∑ ℓ ∈ s, (f ℓ : ℤ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Equivalence between `IsFitting` (defined via `overflowSet` for `r` and `s`) and the
overflow-set-free positive-part formulation in `ℤ` when `r ≤ n`, `s ≤ n`, and
`IsRhoLatinRect ρ L`. -/
theorem isFitting_iff_posPart {R C κ : Type*} [Fintype R] [Fintype C] [Fintype κ] [DecidableEq κ]
    {r s n : ℕ} (hr : r ≤ n) (hs : s ≤ n) {ρ : κ → ℕ} {L : R → C → κ}
    (hL : IsRhoLatinRect ρ L) {a b : κ → ℕ} :
    IsFitting r s n ρ L a b ↔
      (∑ ℓ : κ, (a ℓ : ℤ) =
        (r : ℤ) * ((n : ℤ) - s) -
          ∑ ℓ : κ, (((((ρ ℓ : ℤ) + r - symbolOcc L ℓ - n).toNat : ℕ) : ℤ))) ∧
      (∑ ℓ : κ, (b ℓ : ℤ) =
        (s : ℤ) * ((n : ℤ) - r) -
          ∑ ℓ : κ, (((((ρ ℓ : ℤ) + s - symbolOcc L ℓ - n).toNat : ℕ) : ℤ))) ∧
      ∀ ℓ : κ,
        (a ℓ : ℤ) + b ℓ ≤
          (ρ ℓ : ℤ) - symbolOcc L ℓ -
            ((((ρ ℓ : ℤ) + r - symbolOcc L ℓ - n).toNat : ℕ) : ℤ) -
            ((((ρ ℓ : ℤ) + s - symbolOcc L ℓ - n).toNat : ℕ) : ℤ) := by
  have hrect : ∀ ℓ : κ, symbolOcc L ℓ ≤ ρ ℓ := fun ℓ ↦ hL.symbolOcc_le_rho ℓ
  have hsum_r := sum_toNat_overflow_eq hr hrect
  have hsum_s := sum_toNat_overflow_eq hs hrect
  rw [isFitting_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [hsum_r]
    constructor <;> intro h <;> omega
  · rw [hsum_s]
    constructor <;> intro h <;> omega
  · refine forall_congr' fun ℓ ↦ ?_
    have hocc := hrect ℓ
    have hmin_iff : ℓ ∈ overflowSet n (min r s) ρ L ↔
        n - r < ρ ℓ - symbolOcc L ℓ ∧ n - s < ρ ℓ - symbolOcc L ℓ := by
      simp [overflowSet_min_eq_inter]
    have hsdiff_iff : ℓ ∈ overflowSet n (max r s) ρ L \ overflowSet n (min r s) ρ L ↔
        (n - r < ρ ℓ - symbolOcc L ℓ ∨ n - s < ρ ℓ - symbolOcc L ℓ) ∧
          ¬ (n - r < ρ ℓ - symbolOcc L ℓ ∧ n - s < ρ ℓ - symbolOcc L ℓ) := by
      simp [overflowSet_max_eq_union, overflowSet_min_eq_inter]
    have hnotmax_iff : ℓ ∉ overflowSet n (max r s) ρ L ↔
        ¬ (n - r < ρ ℓ - symbolOcc L ℓ ∨ n - s < ρ ℓ - symbolOcc L ℓ) := by
      simp [overflowSet_max_eq_union]
    rw [hmin_iff, hsdiff_iff, hnotmax_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hrℓ : n - r < ρ ℓ - symbolOcc L ℓ <;>
        by_cases hsℓ : n - s < ρ ℓ - symbolOcc L ℓ
      · have := h1 ⟨hrℓ, hsℓ⟩; omega
      · have := h2 ⟨Or.inl hrℓ, fun h ↦ hsℓ h.2⟩; omega
      · have := h2 ⟨Or.inr hsℓ, fun h ↦ hrℓ h.1⟩; omega
      · have := h3 (by tauto); omega
    · intro h
      exact ⟨fun h1 ↦ by omega, fun h2 ↦ by omega, fun h3 ↦ by omega⟩

private lemma int_sum_sub_iff_nat {κ : Type*} [Fintype κ] {t u n : ℕ} (hu : u ≤ n)
    (a c : κ → ℕ) :
    (∑ ℓ : κ, (a ℓ : ℤ) = (t : ℤ) * ((n : ℤ) - u) - ∑ ℓ : κ, (c ℓ : ℤ)) ↔
      ∑ ℓ : κ, a ℓ + ∑ ℓ : κ, c ℓ = t * (n - u) := by
  constructor <;> intro h
  · have h' : (↑(∑ ℓ : κ, a ℓ + ∑ ℓ : κ, c ℓ) : ℤ) = ↑(t * (n - u)) := by
      rw [Int.natCast_add, int_cast_sum, int_cast_sum, Int.natCast_mul, Int.natCast_sub hu]
      omega
    exact_mod_cast h'
  · have h' := congrArg (Nat.cast : ℕ → ℤ) h
    rw [Int.natCast_add, int_cast_sum, int_cast_sum, Int.natCast_mul, Int.natCast_sub hu] at h'
    omega

/-- Equivalence between `IsFitting` and the truncation-free `ℕ` formulation using truncated
differences `ρ ℓ - symbolOcc L ℓ + r - n` and `ρ ℓ - symbolOcc L ℓ + s - n`. -/
theorem isFitting_iff_nat {R C κ : Type*} [Fintype R] [Fintype C] [Fintype κ] [DecidableEq κ]
    {r s n : ℕ} (hr : r ≤ n) (hs : s ≤ n) {ρ : κ → ℕ} {L : R → C → κ}
    (hL : IsRhoLatinRect ρ L) {a b : κ → ℕ} :
    IsFitting r s n ρ L a b ↔
      (∑ ℓ : κ, a ℓ + ∑ ℓ : κ, (ρ ℓ - symbolOcc L ℓ + r - n) = r * (n - s)) ∧
      (∑ ℓ : κ, b ℓ + ∑ ℓ : κ, (ρ ℓ - symbolOcc L ℓ + s - n) = s * (n - r)) ∧
      ∀ ℓ : κ,
        a ℓ + b ℓ + (ρ ℓ - symbolOcc L ℓ + r - n) + (ρ ℓ - symbolOcc L ℓ + s - n) ≤
          ρ ℓ - symbolOcc L ℓ := by
  rw [isFitting_iff_posPart hr hs hL]
  have hnat_toNat : ∀ (t : ℕ) (ℓ : κ),
      ((ρ ℓ : ℤ) + t - symbolOcc L ℓ - n).toNat = ρ ℓ - symbolOcc L ℓ + t - n := by
    intro t ℓ; have hocc := hL.symbolOcc_le_rho ℓ; omega
  simp_rw [hnat_toNat]
  refine and_congr (int_sum_sub_iff_nat hs a _) (and_congr (int_sum_sub_iff_nat hr b _) ?_)
  refine forall_congr' fun ℓ ↦ ?_
  have hocc := hL.symbolOcc_le_rho ℓ
  omega

end FittingEquiv

end Papers.arxiv_2201_04793
