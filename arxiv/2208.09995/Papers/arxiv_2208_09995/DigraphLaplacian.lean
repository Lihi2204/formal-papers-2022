module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushi Shi, Ting Li, Jiandong Zhu, "A
   Necessary and Sufficient Condition for Complete phase synchronization of high-dimensional
   nonidentical Kuramoto oscillators", arXiv:2208.09995, https://arxiv.org/abs/2208.09995v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yushi Shi, Ting Li, and Jiandong Zhu,
"A Necessary and Sufficient Condition for Complete phase synchronization of high-dimensional
nonidentical Kuramoto oscillators", arXiv:2208.09995 (v1), https://arxiv.org/abs/2208.09995v1.
Original paper copyright (c) 2022 Yushi Shi, Ting Li, and Jiandong Zhu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Weighted Digraph Laplacians, Perron–Frobenius, and Positive Left Eigenvectors

Algebraic graph-theoretic preliminaries for Yushi Shi, Ting Li, and Jiandong Zhu,
*A Necessary and Sufficient Condition for Complete phase synchronization of high-dimensional
nonidentical Kuramoto oscillators* (`arXiv:2208.09995v1`, Section 2, lines 157–187), formalized in
standard Lean axioms over `PaperLib.Combinatorics.Digraph.WeightedLaplacian` and
`TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible`:

1. **Communication digraph convention, out-Laplacian entries, and irreducibility bridge**:
   in the paper's convention, an information-transfer arc `(j, i)` is present iff `0 < A i j`
   (`Aᵀ.supportDigraph.Adj j i`), whose strong connectivity (`Aᵀ.IsStronglyConnected`) is
   equivalent to `A.IsStronglyConnected` via `Matrix.isStronglyConnected_transpose_iff`. We record
   the off-diagonal (`-A i j`) and punctured-row-sum diagonal (`∑ k ∈ Finset.univ.erase i, A i k`)
   entrywise formulas for `A.outLaplacian`, and prove that on a nontrivial vertex type
   `[Nontrivial V]`, `A.IsIrreducible` is equivalent to
   `A.IsNonnegWeightMatrix ∧ A.IsStronglyConnected`.
2. **Perron–Frobenius theorem on strongly connected nonnegative matrices**:
   for every nonempty finite vertex set `V` (covering both `|V| = 1`, including `A = 0`, and
   `|V| ≥ 2`), a nonnegative strongly connected matrix `A : Matrix V V ℝ` has a nonnegative real
   eigenvalue `ρ` equal to its complex spectral radius, of algebraic multiplicity `1` in
   `A.charpoly`, admitting a strictly positive right eigenvector, and such that every nonzero right
   eigenvector for `ρ` has all entries nonzero and of uniform strict sign.
3. **Simple zero eigenvalue and positive left eigenvector of the digraph Laplacian**:
   shifting `L = A.outLaplacian` to the irreducible nonnegative matrix `B = α • 1 - L` with
   `α = 1 + ∑ k, L k k` shows that for every nonempty finite vertex set `V`, `0` is a simple root
   of `A.outLaplacian.charpoly` (`rootMultiplicity 0 = 1`), `A.outLaplacian` admits a strictly
   positive left eigenvector `β` (`β ᵥ* A.outLaplacian = 0`), and the left kernel is one-dimensional
   spanned by `β`. Concrete benchmarks on `Matrix.unbalancedCycle3` (exhibiting the non-constant
   positive left eigenvector `![1, 2, 2]`) and `Fin 1` confirm non-vacuity and boundary sharpness.

## Main declarations

- `Papers.arxiv_2208_09995.supportDigraph_transpose_adj_iff`,
  `Papers.arxiv_2208_09995.outLaplacian_diag_eq_sum_erase`,
  `Papers.arxiv_2208_09995.outLaplacian_apply_eq_ite_sum_erase`,
  `Papers.arxiv_2208_09995.neg_outLaplacian_mulVec_apply`
- `Papers.arxiv_2208_09995.isNonnegWeightMatrix_of_isIrreducible`,
  `Papers.arxiv_2208_09995.isStronglyConnected_of_isIrreducible`,
  `Papers.arxiv_2208_09995.isIrreducible_of_isNonnegWeightMatrix_of_isStronglyConnected`,
  `Papers.arxiv_2208_09995.isIrreducible_iff_isNonnegWeightMatrix_and_isStronglyConnected`
- `Papers.arxiv_2208_09995.exists_perron_eigenvalue_of_isStronglyConnected`
- `Papers.arxiv_2208_09995.outLaplacian_simple_zero_and_pos_leftEigenvector_of_offDiag_nonneg`,
  `Papers.arxiv_2208_09995.outLaplacian_simple_zero_and_pos_leftEigenvector`,
  `Papers.arxiv_2208_09995.exists_pos_vecMul_outLaplacian_eq_zero`,
  `Papers.arxiv_2208_09995.eq_smul_of_vecMul_outLaplacian_eq_zero`
- `Papers.arxiv_2208_09995.unbalancedCycle3_perron_eigenvalue_witness`,
  `Papers.arxiv_2208_09995.unbalancedCycle3_outLaplacian_pos_leftEigenvector`,
  `Papers.arxiv_2208_09995.singleton_zero_perron_and_outLaplacian_witness`

## Source correspondence

- `Shi_Zhu_820.tex` (`arXiv:2208.09995v1`, Section 2):
  - Lines 158–175 (weighted communication digraph `Aᵀ.supportDigraph`, strong connectivity
    equivalence via `Matrix.isStronglyConnected_transpose_iff`, and Laplacian matrix `L` entrywise
    formula): `Papers.arxiv_2208_09995.supportDigraph_transpose_adj_iff`,
    `Papers.arxiv_2208_09995.outLaplacian_diag_eq_sum_erase`,
    `Papers.arxiv_2208_09995.outLaplacian_apply_eq_ite_sum_erase`,
    `Papers.arxiv_2208_09995.neg_outLaplacian_mulVec_apply`,
    `Papers.arxiv_2208_09995.isIrreducible_of_isNonnegWeightMatrix_of_isStronglyConnected`,
    `Papers.arxiv_2208_09995.isIrreducible_iff_isNonnegWeightMatrix_and_isStronglyConnected`.
  - `\label{lemma2000}` (Lemma 2, lines 176–179, Perron–Frobenius theorem):
    `Papers.arxiv_2208_09995.exists_perron_eigenvalue_of_isStronglyConnected`.
  - `\label{lemma201}` (Lemma 3, lines 181–187, simple zero eigenvalue and positive left
    eigenvector of the digraph Laplacian):
    `Papers.arxiv_2208_09995.outLaplacian_simple_zero_and_pos_leftEigenvector`,
    `Papers.arxiv_2208_09995.outLaplacian_simple_zero_and_pos_leftEigenvector_of_offDiag_nonneg`,
    `Papers.arxiv_2208_09995.exists_pos_vecMul_outLaplacian_eq_zero`,
    `Papers.arxiv_2208_09995.eq_smul_of_vecMul_outLaplacian_eq_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_09995

open Matrix
open scoped Matrix

/-! ### Communication digraph convention, out-Laplacian entries, and irreducibility -/

section ConventionsAndIrreducible

section DigraphConventions
variable {V R : Type*}

/-- Under the communication-digraph convention where an edge `(j, i)` indicates that agent `i`
receives information from agent `j` with positive weight `0 < A i j`, the communication arcs are
precisely the arcs of `Aᵀ.supportDigraph` (whose strong connectivity is equivalent to
`A.IsStronglyConnected` by `Matrix.isStronglyConnected_transpose_iff`). -/
theorem supportDigraph_transpose_adj_iff [Zero R] [LT R] (A : Matrix V V R) (i j : V) :
    Aᵀ.supportDigraph.Adj j i ↔ 0 < A i j := by simp

/-- Diagonal entries of `A.outLaplacian` equal the punctured row sum
`∑ k ∈ Finset.univ.erase i, A i k`, cancelling any self-loop weight `A i i`. -/
theorem outLaplacian_diag_eq_sum_erase [Fintype V] [DecidableEq V] [AddCommGroup R]
    (A : Matrix V V R) (i : V) :
    A.outLaplacian i i = ∑ k ∈ Finset.univ.erase i, A i k := by
  rw [outLaplacian_diag, outWeight_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    add_sub_cancel_left]

/-- Piecewise entrywise formula for `A.outLaplacian`: diagonal entries equal
`∑ k ∈ Finset.univ.erase i, A i k` and off-diagonal entries equal `-A i j`. -/
theorem outLaplacian_apply_eq_ite_sum_erase [Fintype V] [DecidableEq V] [AddCommGroup R]
    (A : Matrix V V R) (i j : V) :
    A.outLaplacian i j =
      if i = j then ∑ k ∈ Finset.univ.erase i, A i k else -A i j := by
  split_ifs with hij
  · subst hij; exact outLaplacian_diag_eq_sum_erase A i
  · exact outLaplacian_apply_of_ne A hij

/-- Negated action of `A.outLaplacian` on a vector `x : V → R`, expressing
`(-(A.outLaplacian *ᵥ x)) i` as the weighted difference sum `∑ j, A i j * (x j - x i)`. -/
theorem neg_outLaplacian_mulVec_apply [Fintype V] [DecidableEq V] [NonUnitalNonAssocRing R]
    (A : Matrix V V R) (x : V → R) (i : V) :
    (-(A.outLaplacian *ᵥ x)) i = ∑ j, A i j * (x j - x i) := by
  rw [Pi.neg_apply, outLaplacian_mulVec_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_neg, neg_sub]

end DigraphConventions

section IrreducibleBridge
variable {V R : Type*} [Ring R] [LinearOrder R] {A : Matrix V V R}

private lemma toQuiver_isStronglyConnected_of_isStronglyConnected
    (hconn : A.IsStronglyConnected) : @Quiver.IsStronglyConnected V A.toQuiver := by
  let _ : Quiver V := A.toQuiver
  intro i j
  induction A.isStronglyConnected_iff.mp hconn i j with
  | refl => exact ⟨Quiver.Path.nil⟩
  | tail _ hadj ih =>
    rw [supportDigraph_adj] at hadj
    exact ⟨ih.some.cons (PLift.up hadj)⟩

/-- Every irreducible matrix over a linearly ordered ring is a nonnegative weight matrix. -/
theorem isNonnegWeightMatrix_of_isIrreducible (hA : A.IsIrreducible) : A.IsNonnegWeightMatrix :=
  A.isNonnegWeightMatrix_iff.mpr hA.nonneg

/-- Every irreducible matrix over a linearly ordered ring has a strongly connected support
digraph. -/
theorem isStronglyConnected_of_isIrreducible (hA : A.IsIrreducible) : A.IsStronglyConnected := by
  let _ : Quiver V := A.toQuiver
  rw [isStronglyConnected_iff]
  intro i j
  obtain ⟨p, -⟩ := hA.connected i j
  induction p with
  | nil => exact .refl
  | cons _ e ih => exact ih.tail (by simpa using e.down)

/-- On a vertex type `V` with at least two distinct vertices, every nonnegative strongly connected
square matrix is irreducible (`Matrix.IsIrreducible`). -/
theorem isIrreducible_of_isNonnegWeightMatrix_of_isStronglyConnected [Nontrivial V]
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) : A.IsIrreducible := by
  let _ : Quiver V := A.toQuiver
  have hsc : Quiver.IsStronglyConnected V :=
    toQuiver_isStronglyConnected_of_isStronglyConnected hconn
  obtain ⟨i₀, j₀, hne⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hsc i₀ j₀
  cases p with
  | nil => exact (hne rfl).elim
  | cons _ e =>
    exact ⟨hA.apply_nonneg, Quiver.IsStronglyConnected.isSStronglyConnected_of_hom hsc e⟩

/-- On a nontrivial vertex type `V`, irreducibility of `A` is equivalent to entrywise
nonnegativity together with strong connectivity of `A.supportDigraph`. -/
theorem isIrreducible_iff_isNonnegWeightMatrix_and_isStronglyConnected [Nontrivial V] :
    A.IsIrreducible ↔ A.IsNonnegWeightMatrix ∧ A.IsStronglyConnected :=
  ⟨fun h ↦ ⟨isNonnegWeightMatrix_of_isIrreducible h, isStronglyConnected_of_isIrreducible h⟩,
    fun ⟨hA, hconn⟩ ↦ isIrreducible_of_isNonnegWeightMatrix_of_isStronglyConnected hA hconn⟩

end IrreducibleBridge

end ConventionsAndIrreducible

/-! ### Perron–Frobenius theorem on strongly connected nonnegative matrices -/

section PerronFrobenius

private lemma uniform_sign_of_eq_smul_pos {V : Type*} {v x : V → ℝ} (hv : ∀ i, 0 < v i)
    (hx0 : x ≠ 0) {c : ℝ} (hxc : x = c • v) :
    (∀ i, x i ≠ 0) ∧ ((∀ i, 0 < x i) ∨ (∀ i, x i < 0)) := by
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hxc; exact hx0 hxc
  rcases hc0.lt_or_gt with hneg | hpos
  · have hall : ∀ i, x i < 0 := fun i ↦ by
      rw [hxc, Pi.smul_apply, smul_eq_mul]; exact mul_neg_of_neg_of_pos hneg (hv i)
    exact ⟨fun i ↦ (hall i).ne, .inr hall⟩
  · have hall : ∀ i, 0 < x i := fun i ↦ by
      rw [hxc, Pi.smul_apply, smul_eq_mul]; exact mul_pos hpos (hv i)
    exact ⟨fun i ↦ (hall i).ne', .inl hall⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hasEigenvalue_of_pos_mulVec_eq_smul [Nonempty V] {A : Matrix V V ℝ} {ρ : ℝ}
    {v : V → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = ρ • v) :
    Module.End.HasEigenvalue A.toLin' ρ := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hAv),
      fun h ↦ (hv i₀).ne' (congrFun h i₀)⟩

/-- **Perron–Frobenius theorem for strongly connected nonnegative matrices**: on any nonempty
finite vertex set `V` (both `|V| = 1` and `|V| ≥ 2`), every nonnegative strongly connected real
matrix `A` admits a nonnegative eigenvalue `ρ` equal to its complex spectral radius, of algebraic
multiplicity `1` in `A.charpoly`, with a strictly positive right eigenvector, such that every
nonzero right eigenvector for `ρ` has all entries nonzero and of the same strict sign. -/
theorem exists_perron_eigenvalue_of_isStronglyConnected [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧
      spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal ρ ∧
      A.charpoly.rootMultiplicity ρ = 1 ∧
      Module.End.HasEigenvalue A.toLin' ρ ∧
      (∃ v : V → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = ρ • v) ∧
      (∀ x : V → ℝ, x ≠ 0 → A *ᵥ x = ρ • x →
        (∀ i, x i ≠ 0) ∧ ((∀ i, 0 < x i) ∨ (∀ i, x i < 0))) := by
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · obtain ⟨i₀⟩ := ‹Nonempty V›
    let _ : Unique V := ⟨⟨i₀⟩, fun y ↦ Subsingleton.elim y i₀⟩
    let v : V → ℝ := fun _ ↦ 1
    have hv : ∀ i, 0 < v i := fun _ ↦ zero_lt_one
    have hv0 : v ≠ 0 := fun h ↦ zero_ne_one (congrFun h i₀).symm
    have hAv : A *ᵥ v = A i₀ i₀ • v := by
      ext i
      rw [Subsingleton.elim i i₀, mulVec, dotProduct, Finset.univ_unique]
      simp only [Finset.sum_singleton, v, mul_one, Pi.smul_apply, smul_eq_mul]
      exact congrArg (A i₀) (Subsingleton.elim default i₀)
    have hspan_all : ∀ x : V → ℝ, x = x i₀ • v := fun x ↦ by
      ext i; rw [Subsingleton.elim i i₀]; simp [v]
    have hmaxGen : Module.End.maxGenEigenspace A.toLin' (A i₀ i₀) = ℝ ∙ v := by
      refine le_antisymm (fun x _ ↦ ?_) ?_
      · rw [hspan_all x]
        exact Submodule.smul_mem _ (x i₀) (Submodule.mem_span_singleton_self v)
      · refine (Submodule.span_singleton_le_iff_mem _ _).mpr
          (Module.End.eigenspace_le_maxGenEigenspace ?_)
        rw [Module.End.mem_eigenspace_iff, toLin'_apply, hAv]
    have hmult : A.charpoly.rootMultiplicity (A i₀ i₀) = 1 := by
      rw [← charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq, hmaxGen,
        finrank_span_singleton hv0]
    refine ⟨A i₀ i₀, hA.apply_nonneg i₀ i₀,
      spectralRadius_eq_of_mulVec_eq_smul hA.apply_nonneg hv hAv, hmult,
      hasEigenvalue_of_pos_mulVec_eq_smul hv hAv, ⟨v, hv, hAv⟩,
      fun x hx0 _ ↦ uniform_sign_of_eq_smul_pos hv hx0 (hspan_all x)⟩
  · have hirr : A.IsIrreducible :=
      isIrreducible_of_isNonnegWeightMatrix_of_isStronglyConnected hA hconn
    obtain ⟨ρ, hρ_pos, v, hv, hAv⟩ := hirr.exists_mulVec_eq_smul
    refine ⟨ρ, hρ_pos.le,
      spectralRadius_eq_of_mulVec_eq_smul hA.apply_nonneg hv hAv,
      hirr.rootMultiplicity_charpoly_eq_one hv hAv,
      hasEigenvalue_of_pos_mulVec_eq_smul hv hAv, ⟨v, hv, hAv⟩, fun x hx0 hx ↦ ?_⟩
    obtain ⟨c, hxc⟩ := hirr.exists_eq_smul_of_mulVec_eq_smul hv hAv hx
    exact uniform_sign_of_eq_smul_pos hv hx0 hxc

end PerronFrobenius

/-! ### Simple zero eigenvalue and positive left eigenvector of the digraph Laplacian -/

section DigraphLaplacianSpectrum
variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def laplacianShiftScalar (A : Matrix V V ℝ) : ℝ :=
  1 + ∑ k : V, A.outLaplacian k k

private noncomputable def shiftedOutLaplacian (A : Matrix V V ℝ) : Matrix V V ℝ :=
  laplacianShiftScalar A • (1 : Matrix V V ℝ) - A.outLaplacian

private lemma outLaplacian_diag_nonneg_of_offDiag {A : Matrix V V ℝ}
    (hA : ∀ i j, i ≠ j → 0 ≤ A i j) (i : V) : 0 ≤ A.outLaplacian i i := by
  rw [outLaplacian_diag_eq_sum_erase]
  exact Finset.sum_nonneg fun k hk ↦ hA i k (Finset.mem_erase.mp hk).1.symm

private lemma shiftedOutLaplacian_diag_pos {A : Matrix V V ℝ}
    (hA : ∀ i j, i ≠ j → 0 ≤ A i j) (i : V) : 0 < shiftedOutLaplacian A i i := by
  have hle : A.outLaplacian i i ≤ ∑ k : V, A.outLaplacian k k :=
    Finset.single_le_sum (fun k _ ↦ outLaplacian_diag_nonneg_of_offDiag hA k) (Finset.mem_univ i)
  rw [shiftedOutLaplacian, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, laplacianShiftScalar]
  linarith

private lemma shiftedOutLaplacian_apply_of_ne (A : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    shiftedOutLaplacian A i j = A i j := by simp [shiftedOutLaplacian, hij]

private lemma isIrreducible_shiftedOutLaplacian [Nonempty V] {A : Matrix V V ℝ}
    (hA : ∀ i j, i ≠ j → 0 ≤ A i j) (hconn : A.IsStronglyConnected) :
    (shiftedOutLaplacian A).IsIrreducible := by
  have hB_nn : ∀ i j, 0 ≤ shiftedOutLaplacian A i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; exact (shiftedOutLaplacian_diag_pos hA i).le
    · rw [shiftedOutLaplacian_apply_of_ne A hij]; exact hA i j hij
  let _ : Quiver V := (shiftedOutLaplacian A).toQuiver
  have hsc : Quiver.IsStronglyConnected V := fun i j ↦ by
    induction (isStronglyConnected_iff_forall_ne_reflTransGen A).mp hconn i j with
    | refl => exact ⟨Quiver.Path.nil⟩
    | @tail b c _ hstep ih =>
      have hBpos : 0 < shiftedOutLaplacian A b c :=
        (shiftedOutLaplacian_apply_of_ne A hstep.1).symm ▸ hstep.2
      exact ⟨ih.some.cons (PLift.up hBpos)⟩
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have he₀ : i₀ ⟶ i₀ := PLift.up (shiftedOutLaplacian_diag_pos hA i₀)
  exact ⟨hB_nn, Quiver.IsStronglyConnected.isSStronglyConnected_of_hom hsc he₀⟩

private lemma shiftedOutLaplacian_mulVec_one (A : Matrix V V ℝ) :
    shiftedOutLaplacian A *ᵥ (fun _ ↦ (1 : ℝ)) =
      laplacianShiftScalar A • (fun _ ↦ (1 : ℝ)) := by
  rw [shiftedOutLaplacian, sub_mulVec, smul_mulVec, one_mulVec, outLaplacian_mulVec_const,
    sub_zero]

private lemma shiftedOutLaplacian_transpose_mulVec_iff (A : Matrix V V ℝ) (γ : V → ℝ) :
    (shiftedOutLaplacian A)ᵀ *ᵥ γ = laplacianShiftScalar A • γ ↔
      γ ᵥ* A.outLaplacian = 0 := by
  rw [mulVec_transpose, shiftedOutLaplacian, vecMul_sub, vecMul_smul, vecMul_one, sub_eq_self]

/-- Left-kernel rigidity of `A.outLaplacian` under strong connectivity and nonnegative off-diagonal
weights: every vector in the left kernel of `A.outLaplacian` is a scalar multiple of any strictly
positive left-kernel vector `β`. -/
theorem eq_smul_of_vecMul_outLaplacian_eq_zero {A : Matrix V V ℝ}
    (hA : ∀ i j, i ≠ j → 0 ≤ A i j) (hconn : A.IsStronglyConnected)
    {β γ : V → ℝ} (hβ_pos : ∀ i, 0 < β i) (hβ : β ᵥ* A.outLaplacian = 0)
    (hγ : γ ᵥ* A.outLaplacian = 0) : ∃ c : ℝ, γ = c • β := by
  rcases isEmpty_or_nonempty V with hE | hN
  · exact ⟨0, funext fun i ↦ hE.elim i⟩
  · exact (isIrreducible_shiftedOutLaplacian hA hconn).transpose.exists_eq_smul_of_mulVec_eq_smul
      hβ_pos ((shiftedOutLaplacian_transpose_mulVec_iff A β).mpr hβ)
      ((shiftedOutLaplacian_transpose_mulVec_iff A γ).mpr hγ)

/-- Off-diagonal-nonnegative version of the spectral theorem for the digraph Laplacian: on any
nonempty finite vertex set `V`, if `A : Matrix V V ℝ` has nonnegative off-diagonal entries and is
strongly connected, then `0` is a simple eigenvalue of `A.outLaplacian`
(`rootMultiplicity 0 = 1`), and `A.outLaplacian` admits a strictly positive left eigenvector
spanning the entire left kernel. -/
theorem outLaplacian_simple_zero_and_pos_leftEigenvector_of_offDiag_nonneg [Nonempty V]
    {A : Matrix V V ℝ} (hA : ∀ i j, i ≠ j → 0 ≤ A i j) (hconn : A.IsStronglyConnected) :
    A.outLaplacian.charpoly.rootMultiplicity 0 = 1 ∧
      Module.End.HasEigenvalue A.outLaplacian.toLin' 0 ∧
      ∃ β : V → ℝ, (∀ i, 0 < β i) ∧ β ᵥ* A.outLaplacian = 0 ∧
        ∀ γ : V → ℝ, γ ᵥ* A.outLaplacian = 0 → ∃ c : ℝ, γ = c • β := by
  set L := A.outLaplacian
  set α := laplacianShiftScalar A
  set B := shiftedOutLaplacian A
  have hB_irr : B.IsIrreducible := isIrreducible_shiftedOutLaplacian hA hconn
  let v₁ : V → ℝ := fun _ ↦ 1
  have hv₁_pos : ∀ i, 0 < v₁ i := fun _ ↦ zero_lt_one
  have hBv₁ : B *ᵥ v₁ = α • v₁ := shiftedOutLaplacian_mulVec_one A
  have hLv₁ : L *ᵥ v₁ = (0 : ℝ) • v₁ := by rw [zero_smul]; exact outLaplacian_mulVec_const A 1
  have hzero_eig : Module.End.HasEigenvalue L.toLin' 0 :=
    hasEigenvalue_of_pos_mulVec_eq_smul hv₁_pos hLv₁
  have hlin_sub : B.toLin' - (α • (1 : Module.End ℝ (V → ℝ))) =
      (-1 : ℝ) • (L.toLin' - (0 : ℝ) • (1 : Module.End ℝ (V → ℝ))) := by
    ext x i; simp [B, shiftedOutLaplacian, α, L]
  have hmaxGen : Module.End.maxGenEigenspace L.toLin' 0 =
      Module.End.maxGenEigenspace B.toLin' α := by
    ext x
    simp only [Module.End.mem_maxGenEigenspace, hlin_sub, smul_pow]
    refine exists_congr fun k ↦ ⟨fun hk ↦ by rw [LinearMap.smul_apply, hk, smul_zero], fun hk ↦ ?_⟩
    rw [LinearMap.smul_apply, smul_eq_zero] at hk
    exact hk.resolve_left (pow_ne_zero k (by norm_num))
  have hmult : L.charpoly.rootMultiplicity 0 = 1 := by
    calc L.charpoly.rootMultiplicity 0
        = L.toLin'.charpoly.rootMultiplicity 0 := by rw [charpoly_toLin']
      _ = Module.finrank ℝ (Module.End.maxGenEigenspace L.toLin' 0) :=
            (LinearMap.finrank_maxGenEigenspace_eq L.toLin' 0).symm
      _ = Module.finrank ℝ (Module.End.maxGenEigenspace B.toLin' α) := by rw [hmaxGen]
      _ = B.toLin'.charpoly.rootMultiplicity α :=
            LinearMap.finrank_maxGenEigenspace_eq B.toLin' α
      _ = B.charpoly.rootMultiplicity α := by rw [charpoly_toLin']
      _ = 1 := hB_irr.rootMultiplicity_charpoly_eq_one hv₁_pos hBv₁
  obtain ⟨s, -, β, hβ_pos, hBTβ⟩ := hB_irr.transpose.exists_mulVec_eq_smul
  rw [mulVec_transpose] at hBTβ
  have hs_eq : s = α := by
    have hdot := dotProduct_mulVec β B v₁
    rw [hBTβ, hBv₁, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdot
    have hpos_dot : 0 < β ⬝ᵥ v₁ :=
      Finset.sum_pos (fun i _ ↦ mul_pos (hβ_pos i) (hv₁_pos i)) Finset.univ_nonempty
    exact mul_right_cancel₀ hpos_dot.ne' hdot.symm
  have hβL : β ᵥ* L = 0 := by
    refine (shiftedOutLaplacian_transpose_mulVec_iff A β).mp ?_
    rw [mulVec_transpose, hBTβ, hs_eq]
  exact ⟨hmult, hzero_eig, β, hβ_pos, hβL, fun γ hγ ↦
    eq_smul_of_vecMul_outLaplacian_eq_zero hA hconn hβ_pos hβL hγ⟩

/-- **Simple zero eigenvalue and positive left eigenvector of a strongly connected digraph
Laplacian**: for every nonempty finite vertex set `V` and every nonnegative strongly connected
weight matrix `A : Matrix V V ℝ`, `0` is a simple eigenvalue of `A.outLaplacian`
(`rootMultiplicity 0 = 1`), and `A.outLaplacian` admits a strictly positive left eigenvector `β`
spanning its left kernel. -/
theorem outLaplacian_simple_zero_and_pos_leftEigenvector [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) :
    A.outLaplacian.charpoly.rootMultiplicity 0 = 1 ∧
      Module.End.HasEigenvalue A.outLaplacian.toLin' 0 ∧
      ∃ β : V → ℝ, (∀ i, 0 < β i) ∧ β ᵥ* A.outLaplacian = 0 ∧
        ∀ γ : V → ℝ, γ ᵥ* A.outLaplacian = 0 → ∃ c : ℝ, γ = c • β :=
  outLaplacian_simple_zero_and_pos_leftEigenvector_of_offDiag_nonneg
    (fun i j _ ↦ hA.apply_nonneg i j) hconn

/-- Every nonnegative strongly connected real weight matrix on a finite vertex set admits a
strictly positive vector `β : V → ℝ` in the left kernel of `A.outLaplacian`. -/
theorem exists_pos_vecMul_outLaplacian_eq_zero {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) :
    ∃ β : V → ℝ, (∀ i, 0 < β i) ∧ β ᵥ* A.outLaplacian = 0 := by
  rcases isEmpty_or_nonempty V with hE | hN
  · exact ⟨0, fun i ↦ hE.elim i, funext fun i ↦ hE.elim i⟩
  · obtain ⟨-, -, β, hβ_pos, hβL, -⟩ :=
      outLaplacian_simple_zero_and_pos_leftEigenvector hA hconn
    exact ⟨β, hβ_pos, hβL⟩

end DigraphLaplacianSpectrum

/-! ### Concrete benchmarks: unbalanced 3-cycle and singleton boundary sharpness -/

section Benchmarks

/-- Concrete nontrivial (`|V| = 3`) non-vacuity witness for
`Papers.arxiv_2208_09995.exists_perron_eigenvalue_of_isStronglyConnected` on
`Matrix.unbalancedCycle3`: the unbalanced directed `3`-cycle admits a strictly positive Perron
eigenvalue `ρ > 0` equal to its complex spectral radius, a simple root of its characteristic
polynomial, a strictly positive right eigenvector, and uniform strict sign for every nonzero
`ρ`-eigenvector. -/
theorem unbalancedCycle3_perron_eigenvalue_witness :
    ∃ ρ : ℝ, 0 < ρ ∧
      spectralRadius ℂ (unbalancedCycle3.map Complex.ofReal) = ENNReal.ofReal ρ ∧
      unbalancedCycle3.charpoly.rootMultiplicity ρ = 1 ∧
      Module.End.HasEigenvalue unbalancedCycle3.toLin' ρ ∧
      (∃ v : Fin 3 → ℝ, (∀ i, 0 < v i) ∧ unbalancedCycle3 *ᵥ v = ρ • v) ∧
      (∀ x : Fin 3 → ℝ, x ≠ 0 → unbalancedCycle3 *ᵥ x = ρ • x →
        (∀ i, x i ≠ 0) ∧ ((∀ i, 0 < x i) ∨ (∀ i, x i < 0))) := by
  obtain ⟨hnn, hconn, -⟩ := unbalancedCycle3_properties
  obtain ⟨ρ, -, hspec, hmult, heig, ⟨v, hv, hAv⟩, hunif⟩ :=
    exists_perron_eigenvalue_of_isStronglyConnected hnn hconn
  have hρ_pos : 0 < ρ := by
    have h0 := congrFun hAv 0
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul] at h0
    have h0' : 0 < ρ * v 0 := by
      rw [← h0]
      simp [hv 1]
    nlinarith [hv 0]
  exact ⟨ρ, hρ_pos, hspec, hmult, heig, ⟨v, hv, hAv⟩, hunif⟩

/-- Concrete non-vacuity benchmark on `Matrix.unbalancedCycle3` (`Fin 3`): the unbalanced directed
`3`-cycle with arc weights `2, 1, 1` is nonnegative, strongly connected (under both `A` and `Aᵀ`),
and irreducible, fails weight balance (so the all-ones vector is not a left zero-eigenvector), has
simple zero eigenvalue in `unbalancedCycle3.outLaplacian`, and has left kernel spanned by the
explicit non-constant strictly positive left eigenvector `![1, 2, 2]`. -/
theorem unbalancedCycle3_outLaplacian_pos_leftEigenvector :
    unbalancedCycle3.IsNonnegWeightMatrix ∧
      unbalancedCycle3.IsStronglyConnected ∧
      unbalancedCycle3ᵀ.IsStronglyConnected ∧
      unbalancedCycle3.IsIrreducible ∧
      ¬ unbalancedCycle3.IsWeightBalanced ∧
      unbalancedCycle3.outLaplacian.charpoly.rootMultiplicity 0 = 1 ∧
      Module.End.HasEigenvalue unbalancedCycle3.outLaplacian.toLin' 0 ∧
      (∀ i : Fin 3, 0 < (![(1 : ℝ), 2, 2] : Fin 3 → ℝ) i) ∧
      ![(1 : ℝ), 2, 2] ᵥ* unbalancedCycle3.outLaplacian = 0 ∧
      (fun _ : Fin 3 ↦ (1 : ℝ)) ᵥ* unbalancedCycle3.outLaplacian ≠ 0 ∧
      ∀ γ : Fin 3 → ℝ, γ ᵥ* unbalancedCycle3.outLaplacian = 0 →
        ∃ c : ℝ, γ = c • ![(1 : ℝ), 2, 2] := by
  obtain ⟨hnn, hconn, hnbal, -⟩ := unbalancedCycle3_properties
  have hconnT : unbalancedCycle3ᵀ.IsStronglyConnected :=
    isStronglyConnected_transpose_iff.mpr hconn
  have hirr : unbalancedCycle3.IsIrreducible :=
    isIrreducible_of_isNonnegWeightMatrix_of_isStronglyConnected hnn hconn
  obtain ⟨hmult, heig, -⟩ := outLaplacian_simple_zero_and_pos_leftEigenvector hnn hconn
  have hβ_pos : ∀ i : Fin 3, 0 < (![(1 : ℝ), 2, 2] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hβ_ker : ![(1 : ℝ), 2, 2] ᵥ* unbalancedCycle3.outLaplacian = 0 := by
    ext j; rw [vecMul, dotProduct, Fin.sum_univ_three]
    fin_cases j <;> simp [outLaplacian_apply, outWeight_def, Fin.sum_univ_three]
  have hone_ne : (fun _ : Fin 3 ↦ (1 : ℝ)) ᵥ* unbalancedCycle3.outLaplacian ≠ 0 :=
    fun h ↦ hnbal ((isWeightBalanced_iff_vecMul_one_outLaplacian unbalancedCycle3).mpr h)
  refine ⟨hnn, hconn, hconnT, hirr, hnbal, hmult, heig, hβ_pos, hβ_ker, hone_ne, fun γ hγ ↦ ?_⟩
  exact eq_smul_of_vecMul_outLaplacian_eq_zero (fun i j _ ↦ hnn.apply_nonneg i j)
    hconn hβ_pos hβ_ker hγ

/-- Boundary sharpness on `Fin 1`: the `1 × 1` zero matrix is nonnegative and strongly connected,
and fails `Matrix.IsIrreducible` (confirming `[Nontrivial V]` in
`Papers.arxiv_2208_09995.isIrreducible_of_isNonnegWeightMatrix_of_isStronglyConnected`), while
both `Papers.arxiv_2208_09995.exists_perron_eigenvalue_of_isStronglyConnected` (with `ρ = 0`)
and `Papers.arxiv_2208_09995.outLaplacian_simple_zero_and_pos_leftEigenvector` hold
unconditionally on `Fin 1`. -/
theorem singleton_zero_perron_and_outLaplacian_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    A.IsNonnegWeightMatrix ∧ A.IsStronglyConnected ∧ ¬ A.IsIrreducible ∧
      spectralRadius ℂ (A.map Complex.ofReal) = 0 ∧
      A.outLaplacian.charpoly.rootMultiplicity 0 = 1 ∧
      ∃ β : Fin 1 → ℝ, (∀ i, 0 < β i) ∧ β ᵥ* A.outLaplacian = 0 := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 1) ℝ := 0
  have hnn : A.IsNonnegWeightMatrix := isNonnegWeightMatrix_zero
  have hconn : A.IsStronglyConnected :=
    A.isStronglyConnected_iff.mpr fun i j ↦ Subsingleton.elim i j ▸ .refl
  have hnirr : ¬ A.IsIrreducible := fun hirr ↦ by
    let _ : Quiver (Fin 1) := A.toQuiver
    obtain ⟨p, hp⟩ := hirr.connected 0 0
    cases p with
    | nil => simp at hp
    | cons _ e => exact lt_irrefl (0 : ℝ) e.down
  obtain ⟨ρ, -, hspec, -, -, ⟨v, hv, hAv⟩, -⟩ :=
    exists_perron_eigenvalue_of_isStronglyConnected hnn hconn
  have hρ0 : ρ = 0 := by
    have h0 := congrFun hAv 0
    simp only [A, zero_mulVec, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_eq_mul] at h0
    exact h0.resolve_right (hv 0).ne'
  rw [hρ0, ENNReal.ofReal_zero] at hspec
  obtain ⟨hmultL, -, β, hβ_pos, hβL, -⟩ :=
    outLaplacian_simple_zero_and_pos_leftEigenvector hnn hconn
  exact ⟨hnn, hconn, hnirr, hspec, hmultL, β, hβ_pos, hβL⟩

end Benchmarks

end Papers.arxiv_2208_09995
