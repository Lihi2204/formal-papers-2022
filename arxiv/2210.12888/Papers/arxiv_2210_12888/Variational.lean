module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitya Mani, Edward Yu, "Turán problems for
   mixed graphs", arXiv:2210.12888, https://arxiv.org/abs/2210.12888, DOI:
   https://doi.org/10.1016/j.jctb.2024.02.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12888.ExtremalMatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Candidate Mixed Adjacency Matrices and the Variational Characterization of `θ`

Formalizes Sections 4.1–4.2 and Proposition A.29 of Mani and Yu, *Turán Problems for Mixed Graphs*
(`arXiv:2210.12888`), both for arbitrary indexed families `ℱ : (i : ι) → MixedGraph (U i)` with
`1 < familyTuranDensityCoeff ℱ < ⊤` and for finite single mixed graphs `F : MixedGraph W`, under
standard Lean axioms:

1. **Candidate mixed adjacency matrices and maximal matrix density**:
   `familyCandidateMatrices`, `candidateMatrices`,
   `size_le_of_isFree_of_complete`,
   `extremalMatrix_mem_familyCandidateMatrices`,
   `extremalMatrix_mem_candidateMatrices`, and
   `limsup_maxWeightedDensity_eq_sup_candidateMatrices`.
2. **Fractional simplex program and variational characterization of `θ`**:
   `MixedAdjMatrix.simplexRatio`, `MixedAdjMatrix.matrixTheta`,
   `familyTuranDensityCoeff_variational`,
   `familyTuranDensityCoeff_variational_of_collapsible`,
   `turanDensityCoeff_variational`, and
   `turanDensityCoeff_variational_iInf`.

## Main declarations

All declarations reside in `Papers.arxiv_2210_12888` (with matrix API nested in
`Papers.arxiv_2210_12888.MixedAdjMatrix`):

- `familyCandidateMatrices`, `candidateMatrices`,
  `size_le_of_isFree_of_complete`,
  `extremalMatrix_mem_familyCandidateMatrices`,
  `extremalMatrix_mem_familyCandidateMatrices_of_collapsible`,
  `extremalMatrix_mem_candidateMatrices`,
  `limsup_maxWeightedDensity_eq_sup_candidateMatrices`
- `MixedAdjMatrix.simplexRatio`, `MixedAdjMatrix.matrixTheta`,
  `familyTuranDensityCoeff_variational`,
  `familyTuranDensityCoeff_variational_of_collapsible`,
  `turanDensityCoeff_variational`, `turanDensityCoeff_variational_iInf`,
  `turanDensityCoeff_variational_witness_singleArcClique_three`

## Source correspondence

- `arxiv_submission.tex`:
  - `\label{def.mf-no-rho}` (Def. 4.9): `familyCandidateMatrices`, `candidateMatrices`.
  - `\label{thm.matrix-maximal}` (Thm. 4.11): `limsup_maxWeightedDensity_eq_sup_candidateMatrices`.
  - `\label{thm.theta-variational}` (Thm. 4.13): `MixedAdjMatrix.simplexRatio`,
    `MixedAdjMatrix.matrixTheta`, `familyTuranDensityCoeff_variational`,
    `familyTuranDensityCoeff_variational_of_collapsible`, `turanDensityCoeff_variational`,
    `turanDensityCoeff_variational_iInf`.
  - `\label{prop.ext-in-mf}` (Prop. A.29): `extremalMatrix_mem_familyCandidateMatrices`,
    `extremalMatrix_mem_familyCandidateMatrices_of_collapsible`,
    `extremalMatrix_mem_candidateMatrices`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_12888

open Combinatorics Combinatorics.MixedGraph Filter Finset Function Matrix Set
open scoped Combinatorics.MixedGraph ENNReal NNReal Topology

section CandidateMatricesAndThm410
variable {ι : Type*} {U : ι → Type*}

/-- The finite collection of `ℱ`-free, zero-diagonal, nontrivial-directed, complete-underlying
mixed adjacency matrices of size between `1` and `R`. -/
def familyCandidateMatrices (ℱ : (i : ι) → MixedGraph (U i)) (R : ℕ) :
    Set (Σ r : ℕ, MixedAdjMatrix r) :=
  {p | 1 ≤ p.1 ∧ p.1 ≤ R ∧ p.2.IsFamilyFree ℱ ∧ (∀ i, p.2.U i i = 0) ∧
    (∃ i j, p.2.D i j = 2) ∧ (∀ i j, i ≠ j → 0 < p.2.U i j + p.2.U j i + p.2.D i j + p.2.D j i)}

lemma familyCandidateMatrices_def (ℱ : (i : ι) → MixedGraph (U i)) (R : ℕ) :
    familyCandidateMatrices ℱ R =
      {p | 1 ≤ p.1 ∧ p.1 ≤ R ∧ p.2.IsFamilyFree ℱ ∧ (∀ i, p.2.U i i = 0) ∧
        (∃ i j, p.2.D i j = 2) ∧
        (∀ i j, i ≠ j → 0 < p.2.U i j + p.2.U j i + p.2.D i j + p.2.D j i)} := rfl

@[grind =] theorem mem_familyCandidateMatrices {ℱ : (i : ι) → MixedGraph (U i)} {R : ℕ}
    {p : Σ r : ℕ, MixedAdjMatrix r} :
    p ∈ familyCandidateMatrices ℱ R ↔
      1 ≤ p.1 ∧ p.1 ≤ R ∧ p.2.IsFamilyFree ℱ ∧ (∀ i, p.2.U i i = 0) ∧
        (∃ i j, p.2.D i j = 2) ∧
        (∀ i j, i ≠ j → 0 < p.2.U i j + p.2.U j i + p.2.D i j + p.2.D j i) := .rfl

/-- `familyCandidateMatrices ℱ R` is finite for every family `ℱ` and size bound `R`. -/
theorem finite_familyCandidateMatrices (ℱ : (i : ι) → MixedGraph (U i)) (R : ℕ) :
    (familyCandidateMatrices ℱ R).Finite :=
  (finite_setOf_size_le R).subset fun _ hp ↦ hp.2.1

/-- The finite candidate set of mixed adjacency matrices for a mixed graph `F`, consisting of
`⟨1, cliqueOne⟩` together with
`familyCandidateMatrices (fun _ : Unit ↦ F) ((headTailCollapse F).chromaticNumber.toNat - 1)`. -/
noncomputable def candidateMatrices {W : Type*} (F : MixedGraph W) :
    Set (Σ r : ℕ, MixedAdjMatrix r) :=
  {⟨1, MixedAdjMatrix.cliqueOne⟩} ∪
    familyCandidateMatrices (fun _ : Unit ↦ F) ((headTailCollapse F).chromaticNumber.toNat - 1)

lemma candidateMatrices_def {W : Type*} (F : MixedGraph W) :
    candidateMatrices F =
      {⟨1, MixedAdjMatrix.cliqueOne⟩} ∪
        familyCandidateMatrices (fun _ : Unit ↦ F)
          ((headTailCollapse F).chromaticNumber.toNat - 1) := rfl

@[grind =] theorem mem_candidateMatrices {W : Type*} {F : MixedGraph W}
    {p : Σ r : ℕ, MixedAdjMatrix r} :
    p ∈ candidateMatrices F ↔
      p = ⟨1, MixedAdjMatrix.cliqueOne⟩ ∨
        p ∈ familyCandidateMatrices (fun _ : Unit ↦ F)
          ((headTailCollapse F).chromaticNumber.toNat - 1) := .rfl

/-- `candidateMatrices F` is finite for every mixed graph `F`. -/
theorem finite_candidateMatrices {W : Type*} (F : MixedGraph W) :
    (candidateMatrices F).Finite :=
  (Set.finite_singleton _).union (finite_familyCandidateMatrices _ _)

/-- Removing `{⟨1, cliqueOne⟩}` from `candidateMatrices F` leaves
`familyCandidateMatrices (fun _ : Unit ↦ F) ((headTailCollapse F).chromaticNumber.toNat - 1)`. -/
theorem candidateMatrices_sdiff_cliqueOne {W : Type*} (F : MixedGraph W) :
    candidateMatrices F \ {⟨1, MixedAdjMatrix.cliqueOne⟩} =
      familyCandidateMatrices (fun _ : Unit ↦ F)
        ((headTailCollapse F).chromaticNumber.toNat - 1) := by
  ext p; rw [Set.mem_sdiff, mem_candidateMatrices, Set.mem_singleton_iff]
  refine ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun hp ↦ ⟨.inr hp, fun heq ↦ ?_⟩⟩
  have h0 := hp.2.2.2.1; rw [heq] at h0; have h1 := h0 0; simp at h1

/-- Any `F`-free complete-underlying zero-diagonal matrix `A` with a directed arc for a finite
collapsible mixed graph `F` has size at most `(headTailCollapse F).chromaticNumber.toNat - 1`. -/
theorem size_le_of_isFree_of_complete {W : Type*} [Finite W] {F : MixedGraph W}
    (hF : IsCollapsible F) {r : ℕ} {A : MixedAdjMatrix r} (hfree : A.IsFree F)
    (hdiag : ∀ i, A.U i i = 0) (hdir : ∃ i j, A.D i j = 2)
    (hcomp : ∀ i j, i ≠ j → 0 < A.U i j + A.U j i + A.D i j + A.D j i) :
    r ≤ (headTailCollapse F).chromaticNumber.toNat - 1 := by
  cases nonempty_fintype W
  have hfin_chi : (headTailCollapse F).chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card (CollapseVert F)))
      (headTailCollapse F).underlying.chromaticNumber_le_card
  have hlt : (r : ℕ∞) < (headTailCollapse F).chromaticNumber := by
    by_contra hle; push Not at hle
    have hsub := isContained_blowup_of_complete_of_chromaticNumber_headTailCollapse_le hF
      (G := A.toMixedGraph) (fun i j hij ↦ by
        have hpos := hcomp i j hij; have hUs := A.U_symm i j
        rcases A.entry_cases i j with ⟨hU, _, _⟩ | ⟨_, hD, _⟩ | ⟨_, _, hD⟩ | ⟨hU, hD₁, hD₂⟩
        exacts [.of_undir ⟨hij, hU⟩, .of_dir hD, .of_dir_symm hD, by omega])
      (by rcases hdir with ⟨i, j, hD⟩; exact ⟨i, j, hD⟩)
      (by simpa [Fintype.card_fin] using hle) (t := max (Fintype.card W) 1) (le_max_left _ _)
    exact hfree (max (Fintype.card W) 1) (le_max_right _ _)
      (hsub.trans (A.matrixGraphConstIsoBlowup hdiag _).symm.isContained)
  have hlt_nat : r < (headTailCollapse F).chromaticNumber.toNat := by
    rw [← ENat.natCast_toNat hfin_chi] at hlt; exact_mod_cast hlt
  omega

private lemma undirQuadForm_lt_one_of_diag_zero {r : ℕ} (A : MixedAdjMatrix r)
    (hdiag : ∀ i, A.U i i = 0) {y : Fin r → ℝ} (hy0 : ∀ i, 0 ≤ y i)
    (hysum : ∑ i, y i = 1) : A.undirQuadForm y < 1 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, 0 < y i₀ := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ hall i]
  have hq : A.undirQuadForm y = ∑ i : Fin r, ∑ j : Fin r, y i * (A.U i j : ℝ) * y j := by
    simp only [MixedAdjMatrix.undirQuadForm_def, dotProduct, mulVec, map_apply, Finset.mul_sum,
      mul_assoc]
  rw [hq]
  have hterm : ∀ i j : Fin r, y i * (A.U i j : ℝ) * y j ≤ y i * 1 * y j := fun i j ↦ by
    have hU : (A.U i j : ℝ) ≤ 1 := by exact_mod_cast A.U_le_one i j
    linarith [mul_le_mul_of_nonneg_left hU (mul_nonneg (hy0 i) (hy0 j))]
  have hdiag_lt : y i₀ * (A.U i₀ i₀ : ℝ) * y i₀ < y i₀ * 1 * y i₀ := by
    rw [hdiag i₀, Nat.cast_zero]; linarith [mul_pos hi₀ hi₀]
  have hlt := Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j)
    ⟨i₀, Finset.mem_univ _, Finset.sum_lt_sum (fun j _ ↦ hterm i₀ j)
      ⟨i₀, Finset.mem_univ _, hdiag_lt⟩⟩
  have hrhs : ∑ i : Fin r, ∑ j : Fin r, y i * 1 * y j = 1 := by
    simp_rw [mul_one, ← Finset.mul_sum, hysum, mul_one, hysum]
  linarith

private lemma exists_dir_of_one_le_density_of_diag_zero {r : ℕ} (hr : 0 < r)
    (A : MixedAdjMatrix r) (hdiag : ∀ i, A.U i i = 0) {ρ : ℝ} (h1 : 1 ≤ A.density ρ) :
    ∃ i j, A.D i j = 2 := by
  by_contra hno; push Not at hno
  obtain ⟨y, hy0, hysum, hy⟩ := A.exists_quadForm_eq_density hr ρ
  have hD0 : A.dirQuadForm y = 0 := by
    simp only [MixedAdjMatrix.dirQuadForm_def, dotProduct, mulVec, map_apply]
    refine Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
    simp [(A.D_mem i j).resolve_right (hno i j)]
  have hu := undirQuadForm_lt_one_of_diag_zero A hdiag hy0 hysum
  rw [A.quadForm_eq_add, hD0, mul_zero, add_zero] at hy; linarith

/-- If `1 < familyTuranDensityCoeff ℱ < ⊤`, `1 < ρ`, `1 < (extremalMatrix ρ ℱ).2.density ρ`, and
every `ℱ`-free zero-diagonal complete-underlying matrix with a directed arc has size at most `R`,
then `extremalMatrix ρ ℱ ∈ familyCandidateMatrices ℱ R`. -/
theorem extremalMatrix_mem_familyCandidateMatrices {ℱ : (i : ι) → MixedGraph (U i)}
    (hgt1 : 1 < familyTuranDensityCoeff ℱ) (hfin : familyTuranDensityCoeff ℱ ≠ ⊤)
    {ρ : ℝ} (hρ : 1 < ρ) (hdens : 1 < (extremalMatrix ρ ℱ).2.density ρ) (R : ℕ)
    (hR : ∀ (r : ℕ) (A : MixedAdjMatrix r), A.IsFamilyFree ℱ → (∀ i, A.U i i = 0) →
      (∃ i j, A.D i j = 2) →
      (∀ i j, i ≠ j → 0 < A.U i j + A.U j i + A.D i j + A.D j i) → r ≤ R) :
    extremalMatrix ρ ℱ ∈ familyCandidateMatrices ℱ R := by
  have hneK : extremalMatrix ρ ℱ ≠ ⟨1, MixedAdjMatrix.cliqueOne⟩ := fun h ↦ by
    rw [h, MixedAdjMatrix.density_cliqueOne] at hdens; exact lt_irrefl 1 hdens
  have hdiag := (extremalMatrix_eq_cliqueOne_or_diag_zero hgt1 hfin hρ).resolve_left hneK
  have hpos := pos_size_extremalMatrix hgt1 hfin hρ
  have hcond := isCondensed_extremalMatrix hgt1 hfin hρ
  have hfree := isFamilyFree_extremalMatrix hgt1 hfin hρ
  have hdir := exists_dir_of_one_le_density_of_diag_zero hpos _ hdiag hdens.le
  have hcomp : ∀ i j, i ≠ j → 0 < (extremalMatrix ρ ℱ).2.U i j +
      (extremalMatrix ρ ℱ).2.U j i + (extremalMatrix ρ ℱ).2.D i j +
      (extremalMatrix ρ ℱ).2.D j i := fun i j hij ↦
    MixedAdjMatrix.pos_sum_entries_of_diag_zero hcond hdiag hij
  exact ⟨hpos, hR _ _ hfree hdiag hdir hcomp, hfree, hdiag, hdir, hcomp⟩

/-- If `1 < familyTuranDensityCoeff ℱ < ⊤`, `1 < ρ`, `1 < (extremalMatrix ρ ℱ).2.density ρ`, and
some `ℱ i₀` is finite, collapsible, and satisfies
`(headTailCollapse (ℱ i₀)).chromaticNumber.toNat - 1 ≤ R`, then
`extremalMatrix ρ ℱ ∈ familyCandidateMatrices ℱ R`. -/
theorem extremalMatrix_mem_familyCandidateMatrices_of_collapsible
    {ℱ : (i : ι) → MixedGraph (U i)} (hgt1 : 1 < familyTuranDensityCoeff ℱ)
    (hfin : familyTuranDensityCoeff ℱ ≠ ⊤) {ρ : ℝ} (hρ : 1 < ρ)
    (hdens : 1 < (extremalMatrix ρ ℱ).2.density ρ) {R : ℕ}
    {i₀ : ι} [Finite (U i₀)] (hcol : IsCollapsible (ℱ i₀))
    (hchi : (headTailCollapse (ℱ i₀)).chromaticNumber.toNat - 1 ≤ R) :
    extremalMatrix ρ ℱ ∈ familyCandidateMatrices ℱ R :=
  extremalMatrix_mem_familyCandidateMatrices hgt1 hfin hρ hdens R fun _ _ hfree hdiag hdir hcomp ↦
    (size_le_of_isFree_of_complete hcol (fun t ht ↦ hfree t ht i₀) hdiag hdir hcomp).trans hchi

private lemma cliqueOne_isFree_of_dirEdgeCount_pos {W : Type*} [Fintype W] {F : MixedGraph W}
    (hdir : 0 < F.dirEdgeCount) : MixedAdjMatrix.cliqueOne.IsFree F := fun t _ hsub ↦ by
  have hle :=
    (hsub.trans (MixedAdjMatrix.matrixGraphCliqueOneIsoComplete t).isContained).dirEdgeCount_le
  rw [dirEdgeCount_ofSimpleGraph] at hle; omega

/-- For every finite mixed graph `F` with at least one directed arc and
`1 < turanDensityCoeff F < ⊤`, and every `1 < ρ`,
`extremalMatrix ρ (fun _ : Unit ↦ F) ∈ candidateMatrices F`. -/
theorem extremalMatrix_mem_candidateMatrices {W : Type*} [Fintype W] {F : MixedGraph W}
    (hdir : 0 < F.dirEdgeCount) (hgt1 : 1 < turanDensityCoeff F)
    (hfin : turanDensityCoeff F ≠ ⊤) {ρ : ℝ} (hρ : 1 < ρ) :
    extremalMatrix ρ (fun _ : Unit ↦ F) ∈ candidateMatrices F := by
  let ℱ : Unit → MixedGraph W := fun _ ↦ F
  have hgt1' : 1 < familyTuranDensityCoeff ℱ := by simpa [ℱ] using hgt1
  have hfin' : familyTuranDensityCoeff ℱ ≠ ⊤ := by simpa [ℱ] using hfin
  have hcol : IsCollapsible F := by
    by_contra hnot; rw [isCollapsible_def, not_not] at hnot
    rw [turanDensityCoeff_eq_one_iff_isUncollapsible.mpr hnot] at hgt1; exact lt_irrefl 1 hgt1
  rcases extremalMatrix_eq_cliqueOne_or_diag_zero hgt1' hfin' hρ with hK | hdiag
  · exact mem_candidateMatrices.mpr (.inl hK)
  · have hK_free : MixedAdjMatrix.cliqueOne.IsFamilyFree ℱ :=
      (MixedAdjMatrix.cliqueOne.isFamilyFree_unit F).mpr (cliqueOne_isFree_of_dirEdgeCount_pos hdir)
    have h1lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have h1_le_dens := le_of_tendsto_of_tendsto h1lim
      (tendsto_maxMinWeightedDegree_div_extremalMatrix hgt1' hfin' hρ)
      (one_sub_one_div_le_maxMinWeightedDegree_div hK_free ρ)
    have hpos := pos_size_extremalMatrix hgt1' hfin' hρ
    have hcond := isCondensed_extremalMatrix hgt1' hfin' hρ
    have hfree := isFamilyFree_extremalMatrix hgt1' hfin' hρ
    have hdir_mat := exists_dir_of_one_le_density_of_diag_zero hpos _ hdiag h1_le_dens
    have hcomp : ∀ i j, i ≠ j → 0 < (extremalMatrix ρ ℱ).2.U i j +
        (extremalMatrix ρ ℱ).2.U j i + (extremalMatrix ρ ℱ).2.D i j +
        (extremalMatrix ρ ℱ).2.D j i := fun i j hij ↦
      MixedAdjMatrix.pos_sum_entries_of_diag_zero hcond hdiag hij
    have hsz := size_le_of_isFree_of_complete hcol
      (fun t ht ↦ isFamilyFree_unit.mp (hfree t ht)) hdiag hdir_mat hcomp
    exact mem_candidateMatrices.mpr (.inr ⟨hpos, hsz, hfree, hdiag, hdir_mat, hcomp⟩)

/-- **Maximal matrix density theorem**: for every finite mixed graph `F` with at least one directed
arc and `1 < turanDensityCoeff F < ⊤`, and every `1 < ρ`, the asymptotic maximum `ρ`-weighted
density over `F`-free graphs is attained as the maximum `p.2.density ρ` over `candidateMatrices F`.
-/
theorem limsup_maxWeightedDensity_eq_sup_candidateMatrices {W : Type*} [Fintype W]
    {F : MixedGraph W} (hdir : 0 < F.dirEdgeCount) (hgt1 : 1 < turanDensityCoeff F)
    (hfin : turanDensityCoeff F ≠ ⊤) {ρ : ℝ} (hρ : 1 < ρ) :
    limsup (fun n : ℕ ↦ maxWeightedDensity ρ (fun _ : Unit ↦ F) n) atTop =
        sSup ((fun p : Σ r : ℕ, MixedAdjMatrix r ↦ p.2.density ρ) '' candidateMatrices F) ∧
      (∃ p ∈ candidateMatrices F,
        limsup (fun n : ℕ ↦ maxWeightedDensity ρ (fun _ : Unit ↦ F) n) atTop = p.2.density ρ) ∧
      (∀ p ∈ candidateMatrices F,
        p.2.density ρ ≤ limsup (fun n : ℕ ↦ maxWeightedDensity ρ (fun _ : Unit ↦ F) n) atTop) := by
  let ℱ : Unit → MixedGraph W := fun _ ↦ F
  have hgt1' : 1 < familyTuranDensityCoeff ℱ := by simpa [ℱ] using hgt1
  have hfin' : familyTuranDensityCoeff ℱ ≠ ⊤ := by simpa [ℱ] using hfin
  have heq := limsup_max_weightedDensity_eq_extremalMatrix hgt1' hfin' hρ
  have hmem := extremalMatrix_mem_candidateMatrices hdir hgt1 hfin hρ
  have hub : ∀ p ∈ candidateMatrices F,
      p.2.density ρ ≤ limsup (fun n : ℕ ↦ maxWeightedDensity ρ ℱ n) atTop := fun p hp ↦ by
    have hp_free : p.2.IsFamilyFree ℱ := by
      rcases mem_candidateMatrices.mp hp with rfl | hp'
      · exact (MixedAdjMatrix.isFamilyFree_unit _ F).mpr
          (cliqueOne_isFree_of_dirEdgeCount_pos hdir)
      · exact hp'.2.2.1
    rw [heq]; exact density_le_extremalMatrix_of_isFamilyFree hgt1' hfin' hρ hp_free
  have hgreat : IsGreatest
      ((fun p : Σ r : ℕ, MixedAdjMatrix r ↦ p.2.density ρ) '' candidateMatrices F)
      (limsup (fun n : ℕ ↦ maxWeightedDensity ρ ℱ n) atTop) :=
    ⟨⟨extremalMatrix ρ ℱ, hmem, heq.symm⟩, fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ hub p hp⟩
  exact ⟨hgreat.csSup_eq.symm, ⟨extremalMatrix ρ ℱ, hmem, heq⟩, hub⟩

end CandidateMatricesAndThm410

section SimplexRatioAndVariational

namespace MixedAdjMatrix
variable {r : ℕ}

/-- The fractional simplex objective `(1 - yᵀ U y) / (yᵀ D y)` in `ℝ≥0∞`, taking value `⊤`
when `yᵀ D y = 0`. -/
noncomputable def simplexRatio (A : MixedAdjMatrix r) (y : Fin r → ℝ) : ℝ≥0∞ :=
  if A.dirQuadForm y = 0 then ⊤
  else ENNReal.ofReal ((1 - A.undirQuadForm y) / A.dirQuadForm y)

lemma simplexRatio_def (A : MixedAdjMatrix r) (y : Fin r → ℝ) :
    A.simplexRatio y =
      if A.dirQuadForm y = 0 then ⊤
      else ENNReal.ofReal ((1 - A.undirQuadForm y) / A.dirQuadForm y) := rfl

/-- On the standard simplex, `A.undirQuadForm y + A.dirQuadForm y ≤ 1`. -/
theorem undirQuadForm_add_dirQuadForm_le_one (A : MixedAdjMatrix r) {y : Fin r → ℝ}
    (hy0 : ∀ i, 0 ≤ y i) (hysum : ∑ i, y i = 1) :
    A.undirQuadForm y + A.dirQuadForm y ≤ 1 := by
  have h1 := A.quadForm_eq_add 1 y
  rw [one_mul, A.quadForm_eq_sum] at h1
  calc A.undirQuadForm y + A.dirQuadForm y
        = ∑ i : Fin r, ∑ j : Fin r, y i * A.symWeightedMat 1 i j * y j := h1.symm
    _ ≤ ∑ i : Fin r, ∑ j : Fin r, y i * 1 * y j :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        linarith [mul_le_mul_of_nonneg_left (A.symWeightedMat_le le_rfl i j)
          (mul_nonneg (hy0 i) (hy0 j))]
    _ = 1 := by simp_rw [mul_one, ← Finset.mul_sum, hysum, mul_one, hysum]

/-- For every probability vector `y` and every `ρ : ℝ`, `ENNReal.ofReal ρ ≤ A.simplexRatio y` if
and only if `A.quadForm ρ y ≤ 1`. -/
theorem ofReal_le_simplexRatio_iff (A : MixedAdjMatrix r) {y : Fin r → ℝ}
    (hy0 : ∀ i, 0 ≤ y i) (hysum : ∑ i, y i = 1) (ρ : ℝ) :
    ENNReal.ofReal ρ ≤ A.simplexRatio y ↔ A.quadForm ρ y ≤ 1 := by
  have hsum := A.undirQuadForm_add_dirQuadForm_le_one hy0 hysum
  have hd0 : 0 ≤ A.dirQuadForm y := A.dirQuadForm_nonneg hy0
  rw [simplexRatio_def, A.quadForm_eq_add ρ y]
  by_cases hd : A.dirQuadForm y = 0
  · simp only [hd, ↓reduceIte, le_top, mul_zero, add_zero, true_iff]; linarith
  · have hd_pos : 0 < A.dirQuadForm y := lt_of_le_of_ne hd0 (Ne.symm hd)
    have hge1 : 1 ≤ (1 - A.undirQuadForm y) / A.dirQuadForm y :=
      (one_le_div hd_pos).mpr (by linarith)
    simp only [hd, ↓reduceIte]
    by_cases hρ : ρ ≤ 0
    · rw [ENNReal.ofReal_of_nonpos hρ]
      have : ρ * A.dirQuadForm y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hρ hd0
      exact ⟨fun _ ↦ by linarith, fun _ ↦ bot_le⟩
    · push Not at hρ
      rw [ENNReal.ofReal_le_ofReal_iff (by linarith), le_div_iff₀ hd_pos]
      constructor <;> intro h <;> linarith

/-- On the standard simplex, `1 ≤ A.simplexRatio y`. -/
theorem one_le_simplexRatio (A : MixedAdjMatrix r) {y : Fin r → ℝ}
    (hy0 : ∀ i, 0 ≤ y i) (hysum : ∑ i, y i = 1) : 1 ≤ A.simplexRatio y := by
  rw [← ENNReal.ofReal_one, A.ofReal_le_simplexRatio_iff hy0 hysum 1, A.quadForm_eq_add, one_mul]
  exact A.undirQuadForm_add_dirQuadForm_le_one hy0 hysum

/-- The **matrix Turán threshold** `θ(A) := inf_{y ∈ Δ_r} (1 - yᵀ U y) / (yᵀ D y)` in `ℝ≥0∞`. -/
noncomputable def matrixTheta (A : MixedAdjMatrix r) : ℝ≥0∞ :=
  sInf (Set.range (fun y : Convexity.StdSimplex ℝ (Fin r) ↦ A.simplexRatio y.weights))

lemma matrixTheta_def (A : MixedAdjMatrix r) :
    A.matrixTheta =
      sInf (Set.range (fun y : Convexity.StdSimplex ℝ (Fin r) ↦ A.simplexRatio y.weights)) := rfl

/-- `iInf` form of `MixedAdjMatrix.matrixTheta`. -/
theorem matrixTheta_eq_iInf (A : MixedAdjMatrix r) :
    A.matrixTheta = ⨅ y : Convexity.StdSimplex ℝ (Fin r), A.simplexRatio y.weights :=
  sInf_range

/-- Every point of the standard simplex bounds `A.matrixTheta` from above. -/
theorem matrixTheta_le_simplexRatio (A : MixedAdjMatrix r)
    (y : Convexity.StdSimplex ℝ (Fin r)) : A.matrixTheta ≤ A.simplexRatio y.weights :=
  sInf_le ⟨y, rfl⟩

/-- For `0 < r` and any `ρ : ℝ`, `ENNReal.ofReal ρ ≤ A.matrixTheta` iff `A.density ρ ≤ 1`. -/
theorem ofReal_le_matrixTheta_iff_density_le_one (hr : 0 < r) (A : MixedAdjMatrix r) (ρ : ℝ) :
    ENNReal.ofReal ρ ≤ A.matrixTheta ↔ A.density ρ ≤ 1 := by
  rw [matrixTheta_def, le_sInf_iff, A.density_le_iff hr ρ 1]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun h y hy0 hysum ↦ ?_, fun h t ↦ ?_⟩
  · obtain ⟨t, ht⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨hy0, hysum⟩
    have := (A.ofReal_le_simplexRatio_iff t.weights_nonneg t.total_of_fintype ρ).mp (h t)
    dsimp only at ht; rwa [ht] at this
  · exact (A.ofReal_le_simplexRatio_iff t.weights_nonneg t.total_of_fintype ρ).mpr
      (h t.weights t.weights_nonneg t.total_of_fintype)

/-- Every mixed adjacency matrix satisfies `1 ≤ A.matrixTheta`. -/
theorem one_le_matrixTheta (A : MixedAdjMatrix r) : 1 ≤ A.matrixTheta := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hemp : Set.range (fun y : Convexity.StdSimplex ℝ (Fin 0) ↦ A.simplexRatio y.weights) =
        ∅ := by
      ext x; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
      rintro ⟨y, _⟩; exact Fin.elim0 y.nonempty.some
    rw [matrixTheta_def, hemp, sInf_empty]; exact le_top
  · rw [← ENNReal.ofReal_one, A.ofReal_le_matrixTheta_iff_density_le_one hr 1,
      A.density_le_iff hr 1 1]
    intro y hy0 hysum; rw [A.quadForm_eq_add, one_mul]
    exact A.undirQuadForm_add_dirQuadForm_le_one hy0 hysum

/-- When `A` has zero diagonal and at least one directed arc, `A.matrixTheta ≤ 2`. -/
theorem matrixTheta_le_two_of_diag_zero_of_exists_dir (A : MixedAdjMatrix r)
    (hdiag : ∀ i, A.U i i = 0) (hdir : ∃ i j, A.D i j = 2) : A.matrixTheta ≤ 2 := by
  obtain ⟨i₀, j₀, hD⟩ := hdir
  let y : Fin r → ℝ := Pi.single i₀ (1 / 2 : ℝ) + Pi.single j₀ (1 / 2 : ℝ)
  have hy0 : ∀ k, 0 ≤ y k := fun k ↦
    add_nonneg (by by_cases h : k = i₀ <;> simp [h]) (by by_cases h : k = j₀ <;> simp [h])
  have hysum : ∑ k, y k = 1 := by
    simp only [y, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single']; norm_num
  obtain ⟨t, ht⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨hy0, hysum⟩
  have hdot : ∀ M : Matrix (Fin r) (Fin r) ℝ, dotProduct y (M *ᵥ y) =
      (M i₀ i₀ + M i₀ j₀ + M j₀ i₀ + M j₀ j₀) / 4 := fun M ↦ by
    have h2 : ∀ k : Fin r, (M *ᵥ y) k = (M k i₀ + M k j₀) / 2 := fun k ↦ by
      simp only [y, mulVec, dotProduct, Pi.add_apply, Pi.single_apply, mul_add,
        Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    simp only [y, add_dotProduct, single_dotProduct, h2 i₀, h2 j₀]; ring
  have hU0 : A.undirQuadForm y = 0 := by
    rw [undirQuadForm_def, hdot]
    simp [hdiag i₀, hdiag j₀, A.U_eq_zero_of_D_eq_two hD, A.U_symm j₀ i₀]
  have hD_half : A.dirQuadForm y = 1 / 2 := by
    rw [dirQuadForm_def, hdot]; simp [hD, A.D_asymm i₀ j₀ (by omega)]; norm_num
  have hratio : A.simplexRatio y = 2 := by
    rw [simplexRatio_def]; split_ifs with h0
    · linarith
    · rw [hU0, hD_half]; norm_num
  exact (A.matrixTheta_le_simplexRatio t).trans_eq (by dsimp only at ht; rw [ht, hratio])

/-- When `A` has zero diagonal and at least one directed arc, `A.matrixTheta ≠ ⊤`. -/
theorem matrixTheta_ne_top_of_diag_zero_of_exists_dir (A : MixedAdjMatrix r)
    (hdiag : ∀ i, A.U i i = 0) (hdir : ∃ i j, A.D i j = 2) : A.matrixTheta ≠ ⊤ :=
  ne_top_of_le_ne_top (by norm_num) (A.matrixTheta_le_two_of_diag_zero_of_exists_dir hdiag hdir)

/-- If `A` has zero diagonal and `A.density ρ = 1`, then `A.matrixTheta = ENNReal.ofReal ρ` and
some point of the standard simplex attains it. -/
theorem matrixTheta_eq_ofReal_of_density_eq_one (hr : 0 < r) (A : MixedAdjMatrix r)
    (hdiag : ∀ i, A.U i i = 0) {ρ : ℝ} (hdens : A.density ρ = 1) :
    A.matrixTheta = ENNReal.ofReal ρ ∧
      ∃ y : Convexity.StdSimplex ℝ (Fin r), A.simplexRatio y.weights = ENNReal.ofReal ρ := by
  have hge := (A.ofReal_le_matrixTheta_iff_density_le_one hr ρ).mpr hdens.le
  obtain ⟨y, hy0, hysum, hy⟩ := A.exists_quadForm_eq_density hr ρ
  rw [hdens] at hy
  have hU_lt := undirQuadForm_lt_one_of_diag_zero A hdiag hy0 hysum
  have hd_ne : A.dirQuadForm y ≠ 0 := fun h0 ↦ by
    rw [A.quadForm_eq_add, h0, mul_zero, add_zero] at hy; linarith
  have hratio : A.simplexRatio y = ENNReal.ofReal ρ := by
    rw [simplexRatio_def]; split_ifs with h0
    · exact absurd h0 hd_ne
    · congr 1; rw [div_eq_iff hd_ne]; linarith [A.quadForm_eq_add ρ y]
  obtain ⟨t, ht⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨hy0, hysum⟩
  have ht_eq : A.simplexRatio t.weights = ENNReal.ofReal ρ := by
    dsimp only at ht; rw [ht, hratio]
  exact ⟨le_antisymm ((A.matrixTheta_le_simplexRatio t).trans_eq ht_eq) hge, t, ht_eq⟩

/-- When `A` has zero diagonal and at least one directed arc, `A.density A.matrixTheta.toReal = 1`
and `A.matrixTheta` is attained on the standard simplex. -/
theorem density_matrixThetaReal_eq_one (hr : 0 < r) (A : MixedAdjMatrix r)
    (hdiag : ∀ i, A.U i i = 0) (hdir : ∃ i j, A.D i j = 2) :
    A.density A.matrixTheta.toReal = 1 ∧
      ∃ y : Convexity.StdSimplex ℝ (Fin r), A.simplexRatio y.weights = A.matrixTheta := by
  have hne : A.matrixTheta ≠ ⊤ := A.matrixTheta_ne_top_of_diag_zero_of_exists_dir hdiag hdir
  have hofReal : ENNReal.ofReal A.matrixTheta.toReal = A.matrixTheta := ENNReal.ofReal_toReal hne
  have h1 : 1 ≤ A.matrixTheta.toReal :=
    (ENNReal.toReal_le_toReal ENNReal.one_ne_top hne).mpr A.one_le_matrixTheta
  have hle : A.density A.matrixTheta.toReal ≤ 1 :=
    (A.ofReal_le_matrixTheta_iff_density_le_one hr A.matrixTheta.toReal).mp hofReal.le
  have hge : 1 ≤ A.density A.matrixTheta.toReal := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hlt_enn : A.matrixTheta < ENNReal.ofReal (A.matrixTheta.toReal + ε) := by
      nth_rw 1 [← hofReal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have hgt1 : 1 < A.density (A.matrixTheta.toReal + ε) := by
      by_contra hnot; push Not at hnot
      exact not_le_of_gt hlt_enn ((A.ofReal_le_matrixTheta_iff_density_le_one hr _).mpr hnot)
    linarith [A.density_add_le (ρ := A.matrixTheta.toReal) hε.le]
  have hdens_eq : A.density A.matrixTheta.toReal = 1 := le_antisymm hle hge
  obtain ⟨_, y, hy⟩ := A.matrixTheta_eq_ofReal_of_density_eq_one hr hdiag hdens_eq
  exact ⟨hdens_eq, y, by rwa [hofReal] at hy⟩

end MixedAdjMatrix

private lemma one_lt_density_extremalMatrix_of_not_isValid {ι : Type*} {U : ι → Type*}
    {ℱ : (i : ι) → MixedGraph (U i)} (hgt1 : 1 < familyTuranDensityCoeff ℱ)
    (hfin : familyTuranDensityCoeff ℱ ≠ ⊤) {ρ : ℝ} (hρ : 1 < ρ)
    (hnot : ¬ IsValidFamilyDensityCoeff ℱ ρ) :
    1 < (extremalMatrix ρ ℱ).2.density ρ := by
  rw [isValidFamilyDensityCoeff_iff_limsup_le_one] at hnot; push Not at hnot
  obtain ⟨v, hv_mono, G, hG_free, hlimsup_gt⟩ := hnot
  let Mlim : ℝ := (extremalMatrix ρ ℱ).2.density ρ
  have hM_tend : Tendsto (fun j ↦ maxWeightedDensity ρ ℱ (v j)) atTop (𝓝 Mlim) :=
    (tendsto_maxWeightedDensity_extremalMatrix hgt1 hfin hρ).comp hv_mono.tendsto_atTop
  let δ : ℝ := (limsup (fun j ↦ weightedDensity ρ (G j)) atTop - 1) / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hfreq : ∃ᶠ j : ℕ in atTop, 1 + 2 * δ < weightedDensity ρ (G j) := by
    refine frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop (x := 0) fun j ↦ ?_)
      (by dsimp only [δ]; linarith)
    rw [weightedDensity_eq]; have := undirDensity_nonneg (G j); have := dirDensity_nonneg (G j)
    positivity
  obtain ⟨j, hj1, hj2⟩ := (hfreq.and_eventually
    (hM_tend.eventually (Iio_mem_nhds (by linarith : Mlim < Mlim + δ)))).exists
  linarith [weightedDensity_le_maxWeightedDensity ρ (hG_free j)]

private lemma familyTuranDensityCoeff_variational_of_mem {ι : Type*} {U : ι → Type*}
    {ℱ : (i : ι) → MixedGraph (U i)} (hgt1 : 1 < familyTuranDensityCoeff ℱ)
    (hfin : familyTuranDensityCoeff ℱ ≠ ⊤) {R : ℕ}
    (hmem : ∀ ρ : ℝ, 1 < ρ → 1 < (extremalMatrix ρ ℱ).2.density ρ →
      extremalMatrix ρ ℱ ∈ familyCandidateMatrices ℱ R) :
    familyTuranDensityCoeff ℱ =
        sInf ((fun p : Σ r : ℕ, MixedAdjMatrix r ↦ p.2.matrixTheta) ''
          familyCandidateMatrices ℱ R) ∧
      (∃ p ∈ familyCandidateMatrices ℱ R,
        p.2.density (familyTuranDensityCoeffReal ℱ) = 1 ∧
        p.2.matrixTheta = familyTuranDensityCoeff ℱ ∧
        ∃ y : Convexity.StdSimplex ℝ (Fin p.1),
          p.2.simplexRatio y.weights = familyTuranDensityCoeff ℱ) ∧
      (∀ p ∈ familyCandidateMatrices ℱ R, familyTuranDensityCoeff ℱ ≤ p.2.matrixTheta) := by
  let θ : ℝ := familyTuranDensityCoeffReal ℱ
  have hθ1 : 1 ≤ θ := one_le_familyTuranDensityCoeffReal hfin
  have hofReal : ENNReal.ofReal θ = familyTuranDensityCoeff ℱ :=
    ofReal_familyTuranDensityCoeffReal hfin
  have hvalid : IsValidFamilyDensityCoeff ℱ θ := isValidFamilyDensityCoeff_self hfin
  have hlb : ∀ p ∈ familyCandidateMatrices ℱ R, familyTuranDensityCoeff ℱ ≤ p.2.matrixTheta := by
    intro ⟨r, B⟩ hp
    have hlimsup_le :
        limsup (fun n : ℕ ↦ weightedDensity θ (B.maxMatrixGraphFin θ n)) atTop ≤ 1 :=
      (isValidFamilyDensityCoeff_iff_limsup_le_one ℱ θ).mp hvalid _ strictMono_id _ fun n ↦
        (Iso.isFamilyFree_iff (B.maxMatrixGraphFinIso hp.1 θ n)).mp
          (hp.2.2.1.isFamilyFree_matrixGraph _)
    have hlim : Tendsto (fun n : ℕ ↦ weightedDensity θ (B.maxMatrixGraphFin θ n))
        atTop (𝓝 (B.density θ)) :=
      (B.tendsto_weightedDensity_maxMatrixGraph hp.1 θ).congr fun n ↦
        Iso.weightedDensity_eq (B.maxMatrixGraphFinIso hp.1 θ n) θ
    rw [hlim.limsup_eq] at hlimsup_le; rw [← hofReal]
    exact (B.ofReal_le_matrixTheta_iff_density_le_one hp.1 θ).mpr hlimsup_le
  let ρseq : ℕ → ℝ := fun k ↦ θ + 1 / ((k : ℝ) + 1)
  have h1_lt_ρ : ∀ k : ℕ, 1 < ρseq k := fun k ↦ by
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    dsimp only [ρseq]; linarith
  have h1_lt_dens : ∀ k : ℕ, 1 < (extremalMatrix (ρseq k) ℱ).2.density (ρseq k) := fun k ↦
    one_lt_density_extremalMatrix_of_not_isValid hgt1 hfin (h1_lt_ρ k)
      (not_isValidFamilyDensityCoeff_of_lt hfin (by
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        dsimp only [ρseq]; linarith))
  have hB_mem : ∀ k : ℕ, extremalMatrix (ρseq k) ℱ ∈ familyCandidateMatrices ℱ R := fun k ↦
    hmem (ρseq k) (h1_lt_ρ k) (h1_lt_dens k)
  let toSub : ℕ → familyCandidateMatrices ℱ R := fun k ↦ ⟨extremalMatrix (ρseq k) ℱ, hB_mem k⟩
  have : Finite (familyCandidateMatrices ℱ R) := (finite_familyCandidateMatrices ℱ R).to_subtype
  obtain ⟨pSub, hp_inf⟩ := Finite.exists_infinite_fiber toSub
  have hp_set : (toSub ⁻¹' {pSub}).Infinite := Set.infinite_coe_iff.mp hp_inf
  let p := pSub.1; have hp_mem : p ∈ familyCandidateMatrices ℱ R := pSub.2
  have hp_dens_le : p.2.density θ ≤ 1 :=
    (p.2.ofReal_le_matrixTheta_iff_density_le_one hp_mem.1 θ).mp (hofReal ▸ hlb p hp_mem)
  have hp_dens_ge : 1 ≤ p.2.density θ := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    obtain ⟨k, hk_eq, hk_gt⟩ := hp_set.exists_gt K
    have hp_eq : extremalMatrix (ρseq k) ℱ = p := congrArg Subtype.val hk_eq
    have hk_div : 1 / ((k : ℝ) + 1) < ε :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hk_gt.le 1)).trans_lt hK
    have h1_lt_p : 1 < p.2.density (ρseq k) := by rw [← hp_eq]; exact h1_lt_dens k
    have hstep := p.2.density_add_le (ρ := θ) (show 0 ≤ 1 / ((k : ℝ) + 1) by positivity)
    dsimp only [ρseq] at h1_lt_p; linarith
  have hp_dens_eq : p.2.density θ = 1 := le_antisymm hp_dens_le hp_dens_ge
  obtain ⟨hp_theta, y, hy⟩ := p.2.matrixTheta_eq_ofReal_of_density_eq_one hp_mem.1
    hp_mem.2.2.2.1 hp_dens_eq
  rw [hofReal] at hp_theta hy
  exact ⟨le_antisymm (le_sInf fun _ ⟨q, hq, hqe⟩ ↦ hqe ▸ hlb q hq)
    (sInf_le ⟨p, hp_mem, hp_theta⟩), ⟨p, hp_mem, hp_dens_eq, hp_theta, y, hy⟩, hlb⟩

/-- **Variational characterization of `familyTuranDensityCoeff`**: for every indexed family `ℱ`
with `1 < familyTuranDensityCoeff ℱ < ⊤` and size bound `R` over `ℱ`-free complete-underlying
zero-diagonal matrices with a directed arc, `familyTuranDensityCoeff ℱ` equals the minimum of
`p.2.matrixTheta` over `familyCandidateMatrices ℱ R`, attained by some `p` with
`p.2.density (familyTuranDensityCoeffReal ℱ) = 1`. -/
theorem familyTuranDensityCoeff_variational {ι : Type*} {U : ι → Type*}
    {ℱ : (i : ι) → MixedGraph (U i)} (hgt1 : 1 < familyTuranDensityCoeff ℱ)
    (hfin : familyTuranDensityCoeff ℱ ≠ ⊤) (R : ℕ)
    (hR : ∀ (r : ℕ) (A : MixedAdjMatrix r), A.IsFamilyFree ℱ → (∀ i, A.U i i = 0) →
      (∃ i j, A.D i j = 2) →
      (∀ i j, i ≠ j → 0 < A.U i j + A.U j i + A.D i j + A.D j i) → r ≤ R) :
    familyTuranDensityCoeff ℱ =
        sInf ((fun p : Σ r : ℕ, MixedAdjMatrix r ↦ p.2.matrixTheta) ''
          familyCandidateMatrices ℱ R) ∧
      (∃ p ∈ familyCandidateMatrices ℱ R,
        p.2.density (familyTuranDensityCoeffReal ℱ) = 1 ∧
        p.2.matrixTheta = familyTuranDensityCoeff ℱ ∧
        ∃ y : Convexity.StdSimplex ℝ (Fin p.1),
          p.2.simplexRatio y.weights = familyTuranDensityCoeff ℱ) ∧
      (∀ p ∈ familyCandidateMatrices ℱ R, familyTuranDensityCoeff ℱ ≤ p.2.matrixTheta) :=
  familyTuranDensityCoeff_variational_of_mem hgt1 hfin fun _ hρ hdens ↦
    extremalMatrix_mem_familyCandidateMatrices hgt1 hfin hρ hdens R hR

/-- Specialization of `familyTuranDensityCoeff_variational` when some `ℱ i₀` is finite,
collapsible, and satisfies `(ℱ i₀).headTailCollapse.chromaticNumber.toNat - 1 ≤ R`. -/
theorem familyTuranDensityCoeff_variational_of_collapsible {ι : Type*} {U : ι → Type*}
    {ℱ : (i : ι) → MixedGraph (U i)} (hgt1 : 1 < familyTuranDensityCoeff ℱ)
    (hfin : familyTuranDensityCoeff ℱ ≠ ⊤) {R : ℕ}
    {i₀ : ι} [Finite (U i₀)] (hcol : IsCollapsible (ℱ i₀))
    (hchi : (headTailCollapse (ℱ i₀)).chromaticNumber.toNat - 1 ≤ R) :
    familyTuranDensityCoeff ℱ =
        sInf ((fun p : Σ r : ℕ, MixedAdjMatrix r ↦ p.2.matrixTheta) ''
          familyCandidateMatrices ℱ R) ∧
      (∃ p ∈ familyCandidateMatrices ℱ R,
        p.2.density (familyTuranDensityCoeffReal ℱ) = 1 ∧
        p.2.matrixTheta = familyTuranDensityCoeff ℱ ∧
        ∃ y : Convexity.StdSimplex ℝ (Fin p.1),
          p.2.simplexRatio y.weights = familyTuranDensityCoeff ℱ) ∧
      (∀ p ∈ familyCandidateMatrices ℱ R, familyTuranDensityCoeff ℱ ≤ p.2.matrixTheta) :=
  familyTuranDensityCoeff_variational hgt1 hfin R fun _ _ hfree hdiag hdir hcomp ↦
    (size_le_of_isFree_of_complete hcol (fun t ht ↦ hfree t ht i₀) hdiag hdir hcomp).trans hchi

/-- **Variational characterization of `turanDensityCoeff`**: for every finite mixed graph `F` with
at least one directed arc and `1 < turanDensityCoeff F < ⊤`, `turanDensityCoeff F` equals the
minimum of `p.2.simplexRatio y.weights` over `p ∈ candidateMatrices F \ {⟨1, cliqueOne⟩}` and `y` in
the standard simplex, attained by some `p` satisfying
`p.2.density (turanDensityCoeffReal F) = 1`. -/
theorem turanDensityCoeff_variational {W : Type*} [Fintype W] (F : MixedGraph W)
    (hdir : 0 < F.dirEdgeCount) (hgt1 : 1 < turanDensityCoeff F)
    (hfin : turanDensityCoeff F ≠ ⊤) :
    turanDensityCoeff F =
        sInf ((fun p : Σ r : ℕ, MixedAdjMatrix r ↦ p.2.matrixTheta) ''
          (candidateMatrices F \ {⟨1, MixedAdjMatrix.cliqueOne⟩})) ∧
      (∃ p ∈ candidateMatrices F \ {⟨1, MixedAdjMatrix.cliqueOne⟩},
        p.2.density (turanDensityCoeffReal F) = 1 ∧
        p.2.matrixTheta = turanDensityCoeff F ∧
        ∃ y : Convexity.StdSimplex ℝ (Fin p.1),
          p.2.simplexRatio y.weights = turanDensityCoeff F) ∧
      (∀ p ∈ candidateMatrices F \ {⟨1, MixedAdjMatrix.cliqueOne⟩},
        ∀ y : Convexity.StdSimplex ℝ (Fin p.1),
          turanDensityCoeff F ≤ p.2.simplexRatio y.weights) := by
  obtain ⟨hsInf, hp, hlb⟩ := familyTuranDensityCoeff_variational_of_mem
    (ℱ := fun _ : Unit ↦ F) (R := (headTailCollapse F).chromaticNumber.toNat - 1)
    (by simpa using hgt1) (by simpa using hfin) fun ρ hρ hdens ↦ by
      rw [← candidateMatrices_sdiff_cliqueOne F]
      refine ⟨extremalMatrix_mem_candidateMatrices hdir hgt1 hfin hρ, fun hK ↦ ?_⟩
      rw [hK, MixedAdjMatrix.density_cliqueOne] at hdens
      exact lt_irrefl 1 hdens
  rw [familyTuranDensityCoeff_unit, ← candidateMatrices_sdiff_cliqueOne F] at hsInf hp hlb
  rw [familyTuranDensityCoeffReal_unit] at hp
  exact ⟨hsInf, hp, fun p hp_mem y ↦ (hlb p hp_mem).trans (p.2.matrixTheta_le_simplexRatio y)⟩

/-- Explicit `iInf` form of `turanDensityCoeff_variational`. -/
theorem turanDensityCoeff_variational_iInf {W : Type*} [Fintype W] (F : MixedGraph W)
    (hdir : 0 < F.dirEdgeCount) (hgt1 : 1 < turanDensityCoeff F)
    (hfin : turanDensityCoeff F ≠ ⊤) :
    turanDensityCoeff F =
      ⨅ (p : Σ r : ℕ, MixedAdjMatrix r)
        (_ : p ∈ candidateMatrices F \ {⟨1, MixedAdjMatrix.cliqueOne⟩}),
        ⨅ y : Convexity.StdSimplex ℝ (Fin p.1), p.2.simplexRatio y.weights := by
  rw [(turanDensityCoeff_variational F hdir hgt1 hfin).1, sInf_image]
  exact iInf_congr fun p ↦ iInf_congr fun _ ↦ p.2.matrixTheta_eq_iInf

/-- Non-vacuity witness for `turanDensityCoeff_variational`: `singleArcClique 3` satisfies all
hypotheses, and `⟨2, dirEdgeTwo⟩` belongs to its candidate set with
`dirEdgeTwo.matrixTheta = 2 = turanDensityCoeff (singleArcClique 3)`. -/
theorem turanDensityCoeff_variational_witness_singleArcClique_three :
    0 < (singleArcClique 3).dirEdgeCount ∧
      1 < turanDensityCoeff (singleArcClique 3) ∧
      turanDensityCoeff (singleArcClique 3) ≠ ⊤ ∧
      (⟨2, MixedAdjMatrix.dirEdgeTwo⟩ : Σ r : ℕ, MixedAdjMatrix r) ∈
        candidateMatrices (singleArcClique 3) \ {⟨1, MixedAdjMatrix.cliqueOne⟩} ∧
      MixedAdjMatrix.dirEdgeTwo.matrixTheta = 2 := by
  have hdir : 0 < (singleArcClique 3).dirEdgeCount := by
    rw [dirEdgeCount_singleArcClique (by norm_num)]; exact Nat.zero_lt_one
  have htheta : turanDensityCoeff (singleArcClique 3) = 2 := by
    rw [turanDensityCoeff_singleArcClique (by norm_num)]; norm_num
  let E := MixedAdjMatrix.dirEdgeTwo
  have hEU : ∀ i j : Fin 2, E.U i j = 0 := fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  have hED : ∀ i j : Fin 2, E.D i j = if i = 0 ∧ j = 1 then 2 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> rfl
  have hdt_free : E.IsFree (singleArcClique 3) := fun t _ hsub ↦ by
    have hcard := hsub.chromaticNumber_le
    let c : (E.matrixGraph (fun _ ↦ t)).underlying.Coloring (Fin 2) :=
      SimpleGraph.Coloring.mk (fun p ↦ p.1) fun {u v} huv ↦ by
        rcases (underlying_adj _ u v).mp huv with ⟨_, hU⟩ | hD | hD
        · rw [hEU] at hU; omega
        · rw [MixedAdjMatrix.matrixGraph_dir_adj, hED] at hD
          by_cases h01 : u.1 = 0 ∧ v.1 = 1
          exacts [h01.1 ▸ h01.2 ▸ Fin.zero_ne_one, by simp [h01] at hD]
        · rw [MixedAdjMatrix.matrixGraph_dir_adj, hED] at hD
          by_cases h01 : v.1 = 0 ∧ u.1 = 1
          exacts [h01.1 ▸ h01.2 ▸ Fin.zero_ne_one.symm, by simp [h01] at hD]
    have hle : (E.matrixGraph (fun _ ↦ t)).chromaticNumber ≤ 2 := by
      simpa [chromaticNumber_def, Fintype.card_fin] using c.colorable.chromaticNumber_le
    rw [chromaticNumber_singleArcClique] at hcard
    have h32 : ((3 : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := hcard.trans hle
    norm_num at h32
  have hcomp : ∀ i j : Fin 2, i ≠ j → 0 < E.U i j + E.U j i + E.D i j + E.D j i :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [hEU, hED] at hij ⊢
  have hmem : (⟨2, E⟩ : Σ r : ℕ, MixedAdjMatrix r) ∈
      candidateMatrices (singleArcClique 3) \ {⟨1, MixedAdjMatrix.cliqueOne⟩} := by
    rw [candidateMatrices_sdiff_cliqueOne]
    exact ⟨by norm_num, size_le_of_isFree_of_complete (isCollapsible_singleArcClique 3) hdt_free
      (fun i ↦ hEU i i) ⟨0, 1, rfl⟩ hcomp,
      (MixedAdjMatrix.isFamilyFree_unit _ _).mpr hdt_free,
      fun i ↦ hEU i i, ⟨0, 1, rfl⟩, hcomp⟩
  have hdt_theta : E.matrixTheta = 2 := by
    refine le_antisymm
      (E.matrixTheta_le_two_of_diag_zero_of_exists_dir (fun i ↦ hEU i i) ⟨0, 1, rfl⟩) ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      E.ofReal_le_matrixTheta_iff_density_le_one (by norm_num) 2,
      MixedAdjMatrix.density_le_iff (by norm_num)]
    intro y _ hysum
    rw [Fin.sum_univ_two] at hysum; rw [MixedAdjMatrix.quadForm_eq_sum, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, MixedAdjMatrix.symWeightedMat_apply, hEU, hED]
    norm_num; nlinarith [sq_nonneg (y 0 - y 1)]
  exact ⟨hdir, by rw [htheta]; norm_num, by rw [htheta]; exact ENNReal.ofNat_ne_top,
    hmem, hdt_theta⟩

end SimplexRatioAndVariational

end Papers.arxiv_2210_12888
