module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdulrahman Alajmi, Sayok Chakravarty,
   Zachary Kaplan, Jenya Soprunova, "Lattice Size in Higher Dimension", arXiv:2209.00712 (v2),
   https://arxiv.org/abs/2209.00712, DOI: https://doi.org/10.2140/involve.2024.17.153. Original
   paper copyright (c) 2022–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePolytope.LatticeSize

/-!
# Lattice Size Equivalence and Introductory Lemmas

This module recalls the equivalence between the simplex lattice size and the minimum of $l_1(L(P))$
over unimodular affine maps $L$, together with the general-dimension introductory lemmas on
directional lattice width and $l_1$-size under $\mathrm{GL}(d, \mathbb{Z})$ actions, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_00712.latticeSizeSimplex_eq_min_l1Size`: characterization of the simplex
  lattice size $\mathrm{ls}_\Delta(P)$ as the minimum of $l_1(f(P))$ over unimodular affine
  equivalences $f$.
- `Papers.arxiv_2209_00712.introLemma1_part1` through `introLemma1_part6`: transformation of
  directional lattice width under $A \in \mathrm{GL}(\iota, \mathbb{Z})$ and upper bounds by
  $l_1(P)$ and $l_1(AP)$ for coordinate vectors, $0$-$1$ vectors, rows of $A$, and sums of rows
  of $A$.
- `Papers.arxiv_2209_00712.introLemma2_part1` through `introLemma2_part3`: explicit row-wise
  formula for $l_1(AP)$ and its invariance under row permutations and replacing a row by the
  negated sum of all rows.

## Source correspondence

Corresponds to `arXiv:2209.00712v2` (`ls-dim-d.tex`):
- Section 1 Definition 1.1 and Equation (1.1) (lines 226–236):
  `latticeSizeSimplex_eq_min_l1Size`.
- Section 2 Lemma 2.1 (lines 296–327): `introLemma1_part1` through `introLemma1_part6`.
- Section 2 Lemma 2.2 (lines 330–353): `introLemma2_part1` through `introLemma2_part3`.
-/

public section

namespace Papers.arxiv_2209_00712

open LatticePolytope
open scoped Matrix Pointwise

variable {ι : Type*} [Fintype ι]

/-- For a nonempty lattice polytope $P \subset \mathbb{R}^\iota$, the simplex lattice size
$\mathrm{ls}_\Delta(P)$ is the minimum of $l_1(f(P))$ over all unimodular affine equivalences
$f : \mathbb{R}^\iota \simeq_{\mathrm{aff}} \mathbb{R}^\iota$. -/
theorem latticeSizeSimplex_eq_min_l1Size {P : Set (ι → ℝ)} (hP : IsLatticePolytope P)
    (hne : P.Nonempty) :
    (∀ f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ), IsUnimodularAffineEquiv f →
        (latticeSizeSimplex P : ℝ) ≤ l1Size (f '' P)) ∧
      (∃ f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ), IsUnimodularAffineEquiv f ∧
        l1Size (f '' P) = (latticeSizeSimplex P : ℝ)) := by
  classical
  refine ⟨fun _ hf ↦ l1Size_ge_latticeSizeSimplex_of_isLatticePolytope hP hne hf, ?_⟩
  obtain ⟨A, hA⟩ := exists_matrix_l1Size_eq_latticeSizeSimplex hP hne
  exact ⟨matrixAffineEquiv A 0, isUnimodularAffineEquiv_matrixAffineEquiv A 0, hA⟩

/-- For any direction $h \in \mathbb{Z}^\iota$ and $A \in \mathrm{GL}(\iota, \mathbb{Z})$, the
directional lattice width of $AP$ along $h$ equals that of $P$ along $A^T h$. -/
theorem introLemma1_part1 [DecidableEq ι] (h : ι → ℤ) (A : Matrix.GeneralLinearGroup ι ℤ)
    {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) :
    dirLatticeWidth h (matrixAffineEquiv A 0 '' P) =
      dirLatticeWidth ((A : Matrix ι ι ℤ)ᵀ *ᵥ h) P :=
  dirLatticeWidth_matrixAffineEquiv h A 0 hP

/-- For each coordinate $i \in \iota$ and $A \in \mathrm{GL}(\iota, \mathbb{Z})$, the directional
lattice width of $AP$ along the $i$-th standard basis vector equals the width of $P$ along the
$i$-th row of $A$. -/
theorem introLemma1_part2 [DecidableEq ι] (A : Matrix.GeneralLinearGroup ι ℤ)
    {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) (i : ι) :
    dirLatticeWidth (Pi.single i (1 : ℤ)) (matrixAffineEquiv A 0 '' P) =
      dirLatticeWidth (fun j ↦ (A : Matrix ι ι ℤ) i j) P :=
  dirLatticeWidth_pi_single_matrixAffineEquiv A 0 hP i

/-- Every standard basis directional lattice width of a bounded set $P$ is at most $l_1(P)$. -/
theorem introLemma1_part3 [DecidableEq ι] {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P)
    (i : ι) :
    dirLatticeWidth (Pi.single i (1 : ℤ)) P ≤ l1Size P :=
  dirLatticeWidth_pi_single_le_l1Size hP i

/-- Every row directional lattice width of $P$ for $A \in \mathrm{GL}(\iota, \mathbb{Z})$ is at
most $l_1(AP)$. -/
theorem introLemma1_part4 [DecidableEq ι] (A : Matrix.GeneralLinearGroup ι ℤ)
    {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) (i : ι) :
    dirLatticeWidth (fun j ↦ (A : Matrix ι ι ℤ) i j) P ≤ l1Size (matrixAffineEquiv A 0 '' P) :=
  dirLatticeWidth_row_le_l1Size A 0 hP i

/-- Every $0$-$1$ directional lattice width of a bounded set $P$ is at most $l_1(P)$. -/
theorem introLemma1_part5 {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) {e : ι → ℤ}
    (he : ∀ i, e i = 0 ∨ e i = 1) :
    dirLatticeWidth e P ≤ l1Size P :=
  dirLatticeWidth_indicator_le_l1Size hP he

/-- The directional lattice width of $P$ along the sum of any collection of rows of
$A \in \mathrm{GL}(\iota, \mathbb{Z})$ is at most $l_1(AP)$. -/
theorem introLemma1_part6 [DecidableEq ι] (A : Matrix.GeneralLinearGroup ι ℤ)
    {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) (S : Finset ι) :
    dirLatticeWidth (fun j ↦ ∑ i ∈ S, (A : Matrix ι ι ℤ) i j) P ≤
      l1Size (matrixAffineEquiv A 0 '' P) :=
  dirLatticeWidth_sum_rows_le_l1Size A 0 hP S

/-- Explicit row-wise formula for $l_1(AP)$ in terms of the rows of
$A \in \mathrm{GL}(\iota, \mathbb{Z})$. -/
theorem introLemma2_part1 [DecidableEq ι] (A : Matrix.GeneralLinearGroup ι ℤ)
    {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) :
    l1Size (matrixAffineEquiv A 0 '' P) =
      sSup ((fun x : ι → ℝ ↦ ∑ j, ((∑ i : ι, (A : Matrix ι ι ℤ) i j : ℤ) : ℝ) * x j) '' P) -
        ∑ i : ι, sInf ((fun x : ι → ℝ ↦ ∑ j, ((A : Matrix ι ι ℤ) i j : ℝ) * x j) '' P) :=
  l1Size_matrixAffineEquiv A 0 hP

/-- Permuting the rows of $A \in \mathrm{GL}(\iota, \mathbb{Z})$ leaves $l_1(AP)$ invariant. -/
theorem introLemma2_part2 [DecidableEq ι] (σ : Equiv.Perm ι) (A : Matrix.GeneralLinearGroup ι ℤ)
    {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) :
    l1Size (matrixAffineEquiv (permMatrixGL σ * A) 0 '' P) =
      l1Size (matrixAffineEquiv A 0 '' P) :=
  l1Size_permRows σ A 0 hP

/-- Replacing a row of $A \in \mathrm{GL}(\iota, \mathbb{Z})$ by the negated sum of all rows of
$A$ preserves $l_1(AP)$. -/
theorem introLemma2_part3 [DecidableEq ι] (A : Matrix.GeneralLinearGroup ι ℤ) (i₀ : ι)
    {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) :
    l1Size (matrixAffineEquiv (rowReplaceNegSum A i₀) 0 '' P) =
      l1Size (matrixAffineEquiv A 0 '' P) :=
  l1Size_rowReplaceNegSum A i₀ 0 hP

end Papers.arxiv_2209_00712
