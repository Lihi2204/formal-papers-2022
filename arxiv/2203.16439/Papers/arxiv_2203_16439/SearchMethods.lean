module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minjia Shi, Yaya Li, Wei Cheng, Dean
   Crnković, Denis Krotov, Patrick Solé, "Self-dual Hadamard bent sequences", arXiv:2203.16439,
   https://arxiv.org/abs/2203.16439, DOI: https://doi.org/10.1007/s11424-023-2276-8. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16439.Defs
public import TauCeti.RingTheory.MvPolynomial.Groebner.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import PaperLib.LinearAlgebra.Matrix.SubmatrixCramer
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Section 4: Search Methods for Self-Dual Hadamard Bent Sequences

Formalization of Section 4 of Shi et al., "Self-dual Hadamard bent sequences"
(`arXiv:2203.16439v2`):

1. **Section 4.1 Exhaustion**: `selfDualBentSet_eq_image_boolFilter`, `finite_selfDualBentSet`,
   exact search-space cardinality `2 ^ Fintype.card n` (`natCard_isSignVec`,
   `fintypeCard_isSignVec`), and `natCard_selfDualBentSet_le`.
2. **Section 4.2 Linear algebra search and greedy column selection**:
   `normalizedOneEigenspace`, `selfDualBentSet_eq_eigenspace_inter_isSignVec`, Remark 5
   (`remFour_selfDualBentSet_empty_of_basis_col_zero`), `linAlgCandidate` soundness, interpolation,
   completeness, uniqueness, `2 ^ k` bound (`natCard_selfDualBentSet_le_two_pow_of_basis`,
   `natCard_selfDualBentSet_le_two_pow_finrank`), and `greedyPivotCols`.
3. **Section 4.3 Gröbner bases and worked `v = 4` Magma example**:
   `selfDualBentLinearPoly`, `signQuadPoly`, `selfDualBentIdeal`, variety equivalence,
   Gröbner-basis invariance, `magmaSylvesterFourSys`, `magmaSylvesterFourGroebner`, rational
   variety, and `selfDualBentSet_sylvesterMatrix_two_eq`.

## Verification

All declarations are proved using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2203_16439

open scoped Matrix Discrepancy

/-! ### Section 4.1: Exhaustive Search -/

section SignVecCardinality

/-- Exact cardinality of the `±1` sign-vector search space `{±1}^|n|` as `Nat.card`. -/
theorem natCard_isSignVec {n : Type*} [Fintype n] :
    Nat.card (Discrepancy.SignVec n) = 2 ^ Fintype.card n := by
  rw [Nat.card_eq_fintype_card, Discrepancy.card_signVec]

/-- Exact cardinality of the `±1` sign-vector search space `{±1}^|n|` as `Fintype.card`. -/
theorem fintypeCard_isSignVec (n : Type*) [Fintype n] :
    Fintype.card (Discrepancy.SignVec n) = 2 ^ Fintype.card n :=
  Discrepancy.card_signVec n

end SignVecCardinality

section Exhaustion

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exhaustive search characterization: `selfDualBentSet H` is the image under
`Matrix.boolToSignVec` of those Boolean vectors `b` for which `H` is Hadamard and
`Matrix.dualBentSeq H (Matrix.boolToSignVec b) = Matrix.boolToSignVec b`. -/
theorem selfDualBentSet_eq_image_boolFilter (H : Matrix n n ℝ) :
    selfDualBentSet H =
      Matrix.boolToSignVec ''
        {b : n → Bool |
          H.IsHadamard ∧
            Matrix.dualBentSeq H (Matrix.boolToSignVec b) = Matrix.boolToSignVec b} := by
  ext X
  simp only [mem_selfDualBentSet, Matrix.isSelfDualBentSeq_iff, Matrix.isBentSeq_iff,
    Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hH, hX, _⟩, hdual⟩
    obtain ⟨b, rfl⟩ := Matrix.isSignVector_iff_exists_boolToSignVec.mp hX
    exact ⟨b, ⟨hH, hdual⟩, rfl⟩
  · rintro ⟨b, ⟨hH, hdual⟩, rfl⟩
    have hb := Matrix.isSignVector_boolToSignVec b; exact ⟨⟨hH, hb, hdual.symm ▸ hb⟩, hdual⟩

/-- The set of self-dual bent sequences of any real matrix `H` on a finite index type is finite. -/
theorem finite_selfDualBentSet (H : Matrix n n ℝ) : Finite (selfDualBentSet H) := by
  rw [selfDualBentSet_eq_image_boolFilter]
  exact Set.Finite.image Matrix.boolToSignVec (Set.toFinite _)

/-- Exhaustion cardinality bound: a Hadamard matrix of order `|n|` has at most `2 ^ |n|`
self-dual bent sequences. -/
theorem natCard_selfDualBentSet_le (H : Matrix n n ℝ) :
    Nat.card (selfDualBentSet H) ≤ 2 ^ Fintype.card n := by
  have : Finite (Discrepancy.SignVec n) := Discrepancy.finite_signVec
  let f : selfDualBentSet H → Discrepancy.SignVec n :=
    fun X ↦ ⟨X.1, (mem_selfDualBentSet.mp X.2).isSignVector⟩
  exact (Nat.card_le_card_of_injective f fun _ _ h ↦
    Subtype.ext (congrArg (fun p : Discrepancy.SignVec n ↦ p.1) h)).trans_eq
      natCard_isSignVec

end Exhaustion

/-! ### Section 4.2: Linear Algebra Search and Greedy Pivot Selection -/

section LinearAlgebraSearch

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The eigenspace associated to eigenvalue `1` of the normalized Hadamard matrix
`|n|^{-1/2} H`, realized as `Module.End.eigenspace (Matrix.toLin' H) √|n|`. -/
noncomputable def normalizedOneEigenspace (H : Matrix n n ℝ) : Submodule ℝ (n → ℝ) :=
  Module.End.eigenspace (Matrix.toLin' H) (Real.sqrt (Fintype.card n : ℝ))

/-- Definitional unfolding of `normalizedOneEigenspace`. -/
theorem normalizedOneEigenspace_def (H : Matrix n n ℝ) :
    normalizedOneEigenspace H =
      Module.End.eigenspace (Matrix.toLin' H) (Real.sqrt (Fintype.card n : ℝ)) := by rfl

/-- Membership characterization for `normalizedOneEigenspace`: `X` lies in the normalized
`1`-eigenspace of `H` if and only if `H *ᵥ X = √|n| • X`. -/
@[simp, grind =]
theorem mem_normalizedOneEigenspace_iff {H : Matrix n n ℝ} {X : n → ℝ} :
    X ∈ normalizedOneEigenspace H ↔ H *ᵥ X = Real.sqrt (Fintype.card n : ℝ) • X := by
  rw [normalizedOneEigenspace, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]

/-- Equivalence between `normalizedOneEigenspace H` membership and `Matrix.dualBentSeq H X = X`. -/
theorem mem_normalizedOneEigenspace_iff_dualBentSeq {H : Matrix n n ℝ} {X : n → ℝ} :
    X ∈ normalizedOneEigenspace H ↔ Matrix.dualBentSeq H X = X := by
  rw [mem_normalizedOneEigenspace_iff]
  rcases isEmpty_or_nonempty n with hE | hN
  · constructor <;> intro _ <;> ext i <;> exact isEmptyElim i
  · have hne : Real.sqrt (Fintype.card n : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
    refine ⟨fun hmv ↦ funext fun i ↦ ?_, fun hdual ↦ funext fun i ↦ ?_⟩
    · rw [Matrix.dualBentSeq_apply, congrFun hmv i, Pi.smul_apply, smul_eq_mul,
        inv_mul_cancel_left₀ hne]
    · have hi := congrFun hdual i; rw [Matrix.dualBentSeq_apply] at hi
      simpa [mul_inv_cancel_left₀ hne] using
        congrArg (fun t ↦ Real.sqrt (Fintype.card n : ℝ) * t) hi

/-- When `H` is a real Hadamard matrix, `selfDualBentSet H` is the intersection of
`normalizedOneEigenspace H` with the set of `±1` sign vectors. -/
theorem selfDualBentSet_eq_eigenspace_inter_isSignVec {H : Matrix n n ℝ} (hH : H.IsHadamard) :
    selfDualBentSet H = {X | X ∈ normalizedOneEigenspace H ∧ Discrepancy.IsSignVector X} := by
  ext X
  simp only [mem_selfDualBentSet, Matrix.isSelfDualBentSeq_iff_mulVec, hH, true_and,
    Set.mem_ofPred_eq, mem_normalizedOneEigenspace_iff, and_comm]

/-- If the rows of `B` span `normalizedOneEigenspace H` and column `i₀` of `B` is identically
zero, then every vector in `normalizedOneEigenspace H` has `i₀`-th coordinate `0`. -/
theorem apply_eq_zero_of_mem_normalizedOneEigenspace_of_col_zero {k : Type*}
    {H : Matrix n n ℝ} {B : Matrix k n ℝ}
    (hspan : Submodule.span ℝ (Set.range B.row) = normalizedOneEigenspace H)
    {i₀ : n} (hi₀ : ∀ r : k, B r i₀ = 0) {X : n → ℝ} (hX : X ∈ normalizedOneEigenspace H) :
    X i₀ = 0 := by
  rw [← hspan] at hX
  induction hX using Submodule.span_induction with
  | mem _ hy => obtain ⟨r, rfl⟩ := hy; exact hi₀ r
  | zero => rfl
  | add _ _ _ _ hx hy => simp [hx, hy]
  | smul _ _ _ hx => simp [hx]

/-- **Remark 5 (`main.tex:526–532`)**: if a spanning basis matrix `B` for
`normalizedOneEigenspace H` has an all-zero column `i₀`, then all normalized `1`-eigenvectors
vanish at `i₀` and `selfDualBentSet H = ∅`. -/
theorem remFour_selfDualBentSet_empty_of_basis_col_zero {k : Type*}
    {H : Matrix n n ℝ} {B : Matrix k n ℝ}
    (hspan : Submodule.span ℝ (Set.range B.row) = normalizedOneEigenspace H)
    {i₀ : n} (hi₀ : ∀ r : k, B r i₀ = 0) :
    (∀ X ∈ normalizedOneEigenspace H, X i₀ = 0) ∧ selfDualBentSet H = ∅ := by
  refine ⟨fun X hX ↦ apply_eq_zero_of_mem_normalizedOneEigenspace_of_col_zero hspan hi₀ hX, ?_⟩
  ext X; simp only [mem_selfDualBentSet, Set.mem_empty_iff_false, iff_false]; intro hX
  have hzero := apply_eq_zero_of_mem_normalizedOneEigenspace_of_col_zero hspan hi₀
    (mem_normalizedOneEigenspace_iff.mpr (Matrix.isSelfDualBentSeq_iff_mulVec.mp hX).2.2)
  rcases hX.isSignVector.eq_one_or_neg_one i₀ with h1 | h1 <;> linarith

/-- The reconstructed candidate vector `(Z ᵥ* (B.submatrix id J)⁻¹) ᵥ* B` of Section 4.2
Steps (4)–(5) from a sign choice `Z : k → ℝ` on the invertible pivot columns `J : k → n`. -/
noncomputable def linAlgCandidate {k m : Type*} [Fintype k] [DecidableEq k]
    (B : Matrix k m ℝ) (J : k → m) (Z : k → ℝ) : m → ℝ :=
  (Z ᵥ* (B.submatrix id J)⁻¹) ᵥ* B

/-- Definitional unfolding of `linAlgCandidate`. -/
theorem linAlgCandidate_def {k m : Type*} [Fintype k] [DecidableEq k]
    (B : Matrix k m ℝ) (J : k → m) (Z : k → ℝ) :
    linAlgCandidate B J Z = (Z ᵥ* (B.submatrix id J)⁻¹) ᵥ* B := by rfl

private lemma vecMul_eq_sum_smul_row {k m : Type*} [Fintype k] (C : k → ℝ) (B : Matrix k m ℝ) :
    C ᵥ* B = ∑ r : k, C r • B.row r := by
  ext j; simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private lemma vecMul_comp {k m r : Type*} [Fintype k] (C : k → ℝ) (B : Matrix k m ℝ)
    (J : r → m) : (C ᵥ* B) ∘ J = C ᵥ* (B.submatrix id J) := by
  ext i; simp [Matrix.vecMul, dotProduct]

/-- **Linear algebra search soundness (Step 5)**: every candidate `linAlgCandidate B J Z`
automatically belongs to `normalizedOneEigenspace H`. -/
theorem linAlgCandidate_mem_eigenspace {k : Type*} [Fintype k] [DecidableEq k]
    {H : Matrix n n ℝ} {B : Matrix k n ℝ}
    (hspan : Submodule.span ℝ (Set.range B.row) = normalizedOneEigenspace H)
    (J : k → n) (Z : k → ℝ) :
    linAlgCandidate B J Z ∈ normalizedOneEigenspace H := by
  rw [linAlgCandidate_def, vecMul_eq_sum_smul_row, ← hspan]
  exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

/-- **Pivot interpolation (Step 4)**: restricting `linAlgCandidate B J Z` to the invertible pivot
columns `J` recovers `Z`. -/
theorem linAlgCandidate_comp_pivots {k m : Type*} [Fintype k] [DecidableEq k]
    {B : Matrix k m ℝ} {J : k → m} (hdet : IsUnit (B.submatrix id J).det) (Z : k → ℝ) :
    (linAlgCandidate B J Z) ∘ J = Z := by
  rw [linAlgCandidate_def, vecMul_comp, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul (B.submatrix id J) hdet, Matrix.vecMul_one]

/-- **Steps (5)–(6) self-duality criterion**: for a Hadamard matrix `H` and sign vector `Z` on
the pivot coordinates `J`, `linAlgCandidate B J Z` is a self-dual bent sequence for `H` if and
only if its remaining entries outside `Set.range J` all lie in `{±1}`. -/
theorem isSelfDualBentSeq_linAlgCandidate_iff {k : Type*} [Fintype k] [DecidableEq k]
    {H : Matrix n n ℝ} (hH : H.IsHadamard) {B : Matrix k n ℝ}
    (hspan : Submodule.span ℝ (Set.range B.row) = normalizedOneEigenspace H)
    {J : k → n} (hdet : IsUnit (B.submatrix id J).det)
    {Z : k → ℝ} (hZ : Discrepancy.IsSignVector Z) :
    H.IsSelfDualBentSeq (linAlgCandidate B J Z) ↔
      ∀ j ∉ Set.range J, linAlgCandidate B J Z j = 1 ∨ linAlgCandidate B J Z j = -1 := by
  refine ⟨fun hbent j _ ↦ hbent.isSignVector.eq_one_or_neg_one j, fun hrem ↦ ?_⟩
  rw [Matrix.isSelfDualBentSeq_iff_mulVec, Discrepancy.isSignVector_iff]
  refine ⟨hH, fun j ↦ ?_,
    mem_normalizedOneEigenspace_iff.mp (linAlgCandidate_mem_eigenspace hspan J Z)⟩
  by_cases hj : j ∈ Set.range J
  · obtain ⟨i, rfl⟩ := hj
    have hi : linAlgCandidate B J Z (J i) = Z i := congrFun (linAlgCandidate_comp_pivots hdet Z) i
    exact hi ▸ hZ.eq_one_or_neg_one i
  · exact hrem j hj

/-- **Completeness and uniqueness of linear algebra search**: every `X ∈ selfDualBentSet H`
equals `linAlgCandidate B J (X ∘ J)` with `Discrepancy.IsSignVector (X ∘ J)`, and `Z = X ∘ J` is
the unique pivot vector reconstructing `X`. -/
theorem eq_linAlgCandidate_of_mem_selfDualBentSet {k : Type*} [Fintype k] [DecidableEq k]
    {H : Matrix n n ℝ} {B : Matrix k n ℝ}
    (hspan : Submodule.span ℝ (Set.range B.row) = normalizedOneEigenspace H)
    {J : k → n} (hdet : IsUnit (B.submatrix id J).det)
    {X : n → ℝ} (hX : X ∈ selfDualBentSet H) :
    X = linAlgCandidate B J (X ∘ J) ∧ Discrepancy.IsSignVector (X ∘ J) ∧
      ∀ Z : k → ℝ, X = linAlgCandidate B J Z → Z = X ∘ J := by
  have hXsd := mem_selfDualBentSet.mp hX
  have hXeig : X ∈ normalizedOneEigenspace H :=
    mem_normalizedOneEigenspace_iff.mpr (Matrix.isSelfDualBentSeq_iff_mulVec.mp hXsd).2.2
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan ▸ hXeig)
  have hsum : (c.sum fun r a ↦ a • B.row r) = ∑ r : k, c r • B.row r :=
    Finsupp.sum_fintype c (fun r a ↦ a • B.row r) (fun _ ↦ zero_smul ℝ _)
  have hXeq : X = (c : k → ℝ) ᵥ* B := by rw [vecMul_eq_sum_smul_row, ← hsum, hc]
  have hCeq : (c : k → ℝ) = (X ∘ J) ᵥ* (B.submatrix id J)⁻¹ := by
    rw [hXeq, vecMul_comp, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv (B.submatrix id J) hdet,
      Matrix.vecMul_one]
  exact ⟨by rw [linAlgCandidate_def, ← hCeq, hXeq], hXsd.isSignVector.comp J,
    fun Z hZ ↦ by rw [hZ, linAlgCandidate_comp_pivots hdet Z]⟩

/-- **Section 4.2 complexity bound**: if the rows of `B : Matrix k n ℝ` span
`normalizedOneEigenspace H` and `B.submatrix id J` is invertible, then
`Nat.card (selfDualBentSet H) ≤ 2 ^ Fintype.card k`. -/
theorem natCard_selfDualBentSet_le_two_pow_of_basis {k : Type*} [Fintype k] [DecidableEq k]
    {H : Matrix n n ℝ} {B : Matrix k n ℝ}
    (hspan : Submodule.span ℝ (Set.range B.row) = normalizedOneEigenspace H)
    {J : k → n} (hdet : IsUnit (B.submatrix id J).det) :
    Nat.card (selfDualBentSet H) ≤ 2 ^ Fintype.card k := by
  have : Finite (Discrepancy.SignVec k) := Discrepancy.finite_signVec
  let f : selfDualBentSet H → Discrepancy.SignVec k :=
    fun X ↦ ⟨X.1 ∘ J, (mem_selfDualBentSet.mp X.2).isSignVector.comp J⟩
  have hf : Function.Injective f := fun X Y hXY ↦ by
    have hcomp : X.1 ∘ J = Y.1 ∘ J :=
      congrArg (fun p : Discrepancy.SignVec k ↦ p.1) hXY
    exact Subtype.ext ((eq_linAlgCandidate_of_mem_selfDualBentSet hspan hdet X.2).1.trans
      (by rw [hcomp]; exact (eq_linAlgCandidate_of_mem_selfDualBentSet hspan hdet Y.2).1.symm))
  exact (Nat.card_le_card_of_injective f hf).trans_eq natCard_isSignVec

/-- Dimension-form complexity bound: `Nat.card (selfDualBentSet H) ≤ 2 ^ finrank ℝ (E₁(H))`. -/
theorem natCard_selfDualBentSet_le_two_pow_finrank (H : Matrix n n ℝ) :
    Nat.card (selfDualBentSet H) ≤ 2 ^ Module.finrank ℝ (normalizedOneEigenspace H) := by
  classical
  let b := Module.finBasis ℝ (normalizedOneEigenspace H)
  let B : Matrix (Fin (Module.finrank ℝ (normalizedOneEigenspace H))) n ℝ :=
    Matrix.of fun r j ↦ (b r : n → ℝ) j
  have hrow : ∀ r, B.row r = (b r : n → ℝ) := fun r ↦ by ext j; rfl
  have hspan : Submodule.span ℝ (Set.range B.row) = normalizedOneEigenspace H := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
    · rintro _ ⟨r, rfl⟩; exact hrow r ▸ (b r).2
    · have himg : (normalizedOneEigenspace H).subtype ⟨x, hx⟩ ∈
          Submodule.map (normalizedOneEigenspace H).subtype (Submodule.span ℝ (Set.range b)) :=
        Submodule.mem_map_of_mem (by rw [b.span_eq]; trivial)
      rw [Submodule.map_span] at himg
      exact Submodule.span_mono (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, hrow i⟩) himg
  have hli : LinearIndependent ℝ B.row := by
    convert b.linearIndependent.map' (normalizedOneEigenspace H).subtype
      (Submodule.ker_subtype _) using 1
    ext r j; exact congrFun (hrow r) j
  have hSrank : (B.submatrix (id : Fin _ → Fin _) id).rank =
      Fintype.card (Fin (Module.finrank ℝ (normalizedOneEigenspace H))) := by
    simpa [Matrix.submatrix_id_id] using hli.rank_matrix
  obtain ⟨J, hdet⟩ := Matrix.exists_col_submatrix_isUnit_det_of_row_rank_eq hSrank
  simpa using natCard_selfDualBentSet_le_two_pow_of_basis hspan hdet

end LinearAlgebraSearch

section GreedyPivotAlgorithm

private noncomputable def greedyPivotStep {k v : ℕ} (B : Matrix (Fin k) (Fin v) ℝ)
    (acc : List (Fin v)) (ℓ : Fin v) : List (Fin v) :=
  if (B.submatrix id (acc ++ [ℓ]).get).rank > (B.submatrix id acc.get).rank
  then acc ++ [ℓ] else acc

/-- Greedy column-selection algorithm of Section 4.2 Steps (i)–(iv): scans `List.finRange v`
from `[]`, appending `ℓ` whenever doing so strictly increases the rank of `B` restricted to
the selected columns. -/
noncomputable def greedyPivotCols {k v : ℕ} (B : Matrix (Fin k) (Fin v) ℝ) : List (Fin v) :=
  (List.finRange v).foldl
    (fun acc ℓ ↦
      if (B.submatrix id (acc ++ [ℓ]).get).rank > (B.submatrix id acc.get).rank
      then acc ++ [ℓ] else acc)
    []

/-- Definitional unfolding of `greedyPivotCols`. -/
theorem greedyPivotCols_def {k v : ℕ} (B : Matrix (Fin k) (Fin v) ℝ) :
    greedyPivotCols B = (List.finRange v).foldl
      (fun acc ℓ ↦
        if (B.submatrix id (acc ++ [ℓ]).get).rank > (B.submatrix id acc.get).rank
        then acc ++ [ℓ] else acc) [] := by rfl

private lemma greedyPivotCols_eq_foldl_step {k v : ℕ} (B : Matrix (Fin k) (Fin v) ℝ) :
    greedyPivotCols B = (List.finRange v).foldl (greedyPivotStep B) [] := by rfl

private lemma rank_submatrix_get_eq_finrank {k v : ℕ} (B : Matrix (Fin k) (Fin v) ℝ)
    (L : List (Fin v)) :
    (B.submatrix id L.get).rank =
      Module.finrank ℝ (Submodule.span ℝ (B.col '' {x | x ∈ L})) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  refine congrArg (fun S ↦ Module.finrank ℝ (Submodule.span ℝ S)) (Set.ext fun y ↦ ?_)
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨L.get i, List.get_mem L i, hi⟩, fun ⟨x, hx, hxy⟩ ↦
    let ⟨i, hi⟩ := List.mem_iff_get.mp hx
    ⟨i, show (B.submatrix id L.get).col i = y from (congrArg B.col hi).trans hxy⟩⟩

private lemma greedyPivotStep_invariant {k v : ℕ} (B : Matrix (Fin k) (Fin v) ℝ)
    (acc : List (Fin v)) (ℓ : Fin v)
    (hnodup : acc.Nodup) (hrank : (B.submatrix id acc.get).rank = acc.length) :
    (greedyPivotStep B acc ℓ).Nodup ∧
      (B.submatrix id (greedyPivotStep B acc ℓ).get).rank =
        (greedyPivotStep B acc ℓ).length ∧
      Submodule.span ℝ (B.col '' {x | x ∈ acc}) ≤
        Submodule.span ℝ (B.col '' {x | x ∈ greedyPivotStep B acc ℓ}) ∧
      B.col ℓ ∈ Submodule.span ℝ (B.col '' {x | x ∈ greedyPivotStep B acc ℓ}) := by
  let S := Submodule.span ℝ (B.col '' {x | x ∈ acc})
  let S' := Submodule.span ℝ (B.col '' {x | x ∈ acc ++ [ℓ]})
  have hSS' : S ≤ S' := Submodule.span_mono (Set.image_mono fun _ h ↦ List.mem_append_left [ℓ] h)
  have hℓS' : B.col ℓ ∈ S' :=
    Submodule.subset_span ⟨ℓ, List.mem_append_right acc (by simp), rfl⟩
  by_cases hmem : B.col ℓ ∈ S
  · have hS'S : S' ≤ S := Submodule.span_le.mpr fun y ⟨x, hx, hxy⟩ ↦ by
      rcases List.mem_append.mp hx with hxa | hxl
      · exact hxy ▸ Submodule.subset_span ⟨x, hxa, rfl⟩
      · rw [← hxy, List.mem_singleton.mp hxl]; exact hmem
    have heq : (B.submatrix id (acc ++ [ℓ]).get).rank = (B.submatrix id acc.get).rank := by
      rw [rank_submatrix_get_eq_finrank, rank_submatrix_get_eq_finrank]
      exact congrArg (fun M : Submodule ℝ (Fin k → ℝ) ↦ Module.finrank ℝ M) (le_antisymm hS'S hSS')
    rw [show greedyPivotStep B acc ℓ = acc by simp [greedyPivotStep, heq]]
    exact ⟨hnodup, hrank, le_rfl, hmem⟩
  · have hlt_rank : (B.submatrix id acc.get).rank <
        (B.submatrix id (acc ++ [ℓ]).get).rank := by
      rw [rank_submatrix_get_eq_finrank, rank_submatrix_get_eq_finrank]
      exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hSS' fun heq : S = S' ↦
        hmem (heq ▸ hℓS'))
    rw [show greedyPivotStep B acc ℓ = acc ++ [ℓ] by simp [greedyPivotStep, hlt_rank]]
    have hℓnot : ℓ ∉ acc := fun h ↦ hmem (Submodule.subset_span ⟨ℓ, h, rfl⟩)
    have hnodup' : (acc ++ [ℓ]).Nodup :=
      List.nodup_append.mpr ⟨hnodup, List.nodup_singleton ℓ, fun a ha b hb ↦ by
        simp only [List.mem_singleton] at hb; subst hb; exact ne_of_mem_of_not_mem ha hℓnot⟩
    have hle : (B.submatrix id (acc ++ [ℓ]).get).rank ≤ (acc ++ [ℓ]).length := by
      simpa using (B.submatrix id (acc ++ [ℓ]).get).rank_le_card_width
    have hlen : (acc ++ [ℓ]).length = acc.length + 1 := by simp
    exact ⟨hnodup', by omega, hSS', hℓS'⟩

private lemma foldl_greedyPivotStep_invariant {k v : ℕ} (B : Matrix (Fin k) (Fin v) ℝ)
    (L acc : List (Fin v))
    (hnodup : acc.Nodup) (hrank : (B.submatrix id acc.get).rank = acc.length) :
    (L.foldl (greedyPivotStep B) acc).Nodup ∧
      (B.submatrix id (L.foldl (greedyPivotStep B) acc).get).rank =
        (L.foldl (greedyPivotStep B) acc).length ∧
      Submodule.span ℝ (B.col '' {x | x ∈ acc}) ≤
        Submodule.span ℝ (B.col '' {x | x ∈ L.foldl (greedyPivotStep B) acc}) ∧
      ∀ x ∈ L, B.col x ∈
        Submodule.span ℝ (B.col '' {x | x ∈ L.foldl (greedyPivotStep B) acc}) := by
  induction L generalizing acc with
  | nil => exact ⟨hnodup, hrank, le_rfl, fun x hx ↦ by simp at hx⟩
  | cons ℓ rest ih =>
    have h1 := greedyPivotStep_invariant B acc ℓ hnodup hrank
    have h2 := ih (greedyPivotStep B acc ℓ) h1.1 h1.2.1
    refine ⟨h2.1, h2.2.1, h1.2.2.1.trans h2.2.2.1, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact h2.2.2.1 h1.2.2.2
    · exact h2.2.2.2 x hrest

private lemma rank_submatrix_nil {k v : ℕ} (B : Matrix (Fin k) (Fin v) ℝ) :
    (B.submatrix id ([] : List (Fin v)).get).rank = 0 :=
  Nat.le_zero.mp ((B.submatrix id ([] : List (Fin v)).get).rank_le_card_width.trans_eq (by simp))

/-- **Greedy first step (Step i vs. Remark 5)**: whenever `0 < v` and column `0` of `B` is
nonzero, the first step of `greedyPivotCols` updates `[]` to `[⟨0, hv⟩]`, so the fold over the
remaining indices starts from `[⟨0, hv⟩]` and the resulting list begins with `⟨0, hv⟩`. -/
theorem greedyPivotCols_first_step_nonzero {k v : ℕ} (B : Matrix (Fin k) (Fin v) ℝ)
    (hv : 0 < v) (hcol : ∃ r : Fin k, B r ⟨0, hv⟩ ≠ 0) :
    (greedyPivotCols B = ((List.finRange v).tail).foldl
      (fun acc ℓ ↦
        if (B.submatrix id (acc ++ [ℓ]).get).rank > (B.submatrix id acc.get).rank
        then acc ++ [ℓ] else acc) [⟨0, hv⟩]) ∧
    (greedyPivotCols B).head? = some ⟨0, hv⟩ := by
  obtain ⟨r₀, hr₀⟩ := hcol
  have hpos : 0 < (B.submatrix id ([⟨0, hv⟩]).get).rank := by
    by_contra h0
    have hrank0 : (B.submatrix id ([⟨0, hv⟩]).get).rank = 0 := Nat.eq_zero_of_not_pos h0
    rw [Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero] at hrank0
    have hcol0 : (B.submatrix id ([⟨0, hv⟩]).get).col 0 ∈ (⊥ : Submodule ℝ (Fin k → ℝ)) := by
      rw [← hrank0]; exact Submodule.subset_span ⟨0, rfl⟩
    exact hr₀ (congrFun ((Submodule.mem_bot ℝ).mp hcol0) r₀)
  have hstep0 : greedyPivotStep B [] ⟨0, hv⟩ = [⟨0, hv⟩] := by
    simp [greedyPivotStep, rank_submatrix_nil B, hpos]
  have hfin : List.finRange v = ⟨0, hv⟩ :: (List.finRange v).tail := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'; rw [List.finRange_succ]; rfl
  have hfold : greedyPivotCols B =
      ((List.finRange v).tail).foldl (greedyPivotStep B) [⟨0, hv⟩] := by
    rw [greedyPivotCols_eq_foldl_step]; conv_lhs => rw [hfin, List.foldl_cons, hstep0]
  have hhead : ∀ (L acc : List (Fin v)), acc.head? = some ⟨0, hv⟩ →
      (L.foldl (greedyPivotStep B) acc).head? = some ⟨0, hv⟩ := by
    intro L; induction L with
    | nil => exact fun _ h ↦ h
    | cons ℓ rest ih =>
      intro acc hacc; rw [List.foldl_cons]; refine ih _ ?_
      dsimp only [greedyPivotStep]; split_ifs
      · cases acc with | nil => simp at hacc | cons _ _ => simpa using hacc
      · exact hacc
  exact ⟨hfold, hfold ▸ hhead _ [⟨0, hv⟩] rfl⟩

/-- The list of column indices selected by `greedyPivotCols B` has no duplicates. -/
theorem greedyPivotCols_nodup {k v : ℕ} (B : Matrix (Fin k) (Fin v) ℝ) :
    (greedyPivotCols B).Nodup :=
  (foldl_greedyPivotStep_invariant B (List.finRange v) [] List.nodup_nil
    (rank_submatrix_nil B)).1

/-- The greedy pivot submatrix has full column rank equal to `B.rank`, and
`(greedyPivotCols B).length = B.rank`. -/
theorem rank_submatrix_greedyPivotCols {k v : ℕ} (B : Matrix (Fin k) (Fin v) ℝ) :
    (B.submatrix id (greedyPivotCols B).get).rank = B.rank ∧
      (greedyPivotCols B).length = B.rank := by
  have hinv := foldl_greedyPivotStep_invariant B (List.finRange v) [] List.nodup_nil
    (rank_submatrix_nil B)
  have hspan_eq : Submodule.span ℝ (B.col '' {x | x ∈ greedyPivotCols B}) =
      Submodule.span ℝ (Set.range B.col) := by
    refine le_antisymm (Submodule.span_mono fun _ ⟨x, _, h⟩ ↦ ⟨x, h⟩) (Submodule.span_le.mpr ?_)
    rintro _ ⟨x, rfl⟩; rw [greedyPivotCols_eq_foldl_step]
    exact hinv.2.2.2 x (List.mem_finRange x)
  have hrank_eq : (B.submatrix id (greedyPivotCols B).get).rank = B.rank := by
    rw [rank_submatrix_get_eq_finrank, hspan_eq, Matrix.rank_eq_finrank_span_cols]
  exact ⟨hrank_eq, hinv.2.1.symm.trans hrank_eq⟩

/-- When the rows of `B : Matrix (Fin k) (Fin v) ℝ` are linearly independent, `greedyPivotCols B`
selects exactly `k` columns. -/
theorem greedyPivotCols_length {k v : ℕ} {B : Matrix (Fin k) (Fin v) ℝ}
    (hli : LinearIndependent ℝ B.row) : (greedyPivotCols B).length = k := by
  rw [(rank_submatrix_greedyPivotCols B).2, hli.rank_matrix, Fintype.card_fin]

/-- When the rows of `B : Matrix (Fin k) (Fin v) ℝ` are linearly independent, the `k × k`
submatrix of `B` on the columns `greedyPivotCols B` has unit determinant (is invertible). -/
theorem isUnit_det_submatrix_greedyPivotCols {k v : ℕ} {B : Matrix (Fin k) (Fin v) ℝ}
    (hli : LinearIndependent ℝ B.row) :
    IsUnit (B.submatrix id (fun i : Fin k ↦
      (greedyPivotCols B).get (i.cast (greedyPivotCols_length hli).symm))).det := by
  let hlen := greedyPivotCols_length hli
  rw [Matrix.isUnit_det_submatrix_iff_rank_eq (by rw [hli.rank_matrix])]
  have heq : B.submatrix id (fun i : Fin k ↦ (greedyPivotCols B).get (i.cast hlen.symm)) =
      (B.submatrix id (greedyPivotCols B).get).submatrix
        (Equiv.refl (Fin k)) (finCongr hlen.symm) := by ext r i; rfl
  rw [heq, Matrix.rank_submatrix]
  exact (rank_submatrix_greedyPivotCols B).1

/-- **Greedy termination criterion (Step iv)**: once the selected column list `acc` attains
length `B.rank` (with `(B.submatrix id acc.get).rank = acc.length`), no subsequent step appends
further columns. -/
theorem greedyPivotStep_eq_self_of_rank_eq {k v : ℕ} (B : Matrix (Fin k) (Fin v) ℝ)
    (acc : List (Fin v)) (hfull : (B.submatrix id acc.get).rank = B.rank) (ℓ : Fin v) :
    (if (B.submatrix id (acc ++ [ℓ]).get).rank > (B.submatrix id acc.get).rank
      then acc ++ [ℓ] else acc) = acc := by
  have hle : (B.submatrix id (acc ++ [ℓ]).get).rank ≤ B.rank := by
    rw [rank_submatrix_get_eq_finrank, Matrix.rank_eq_finrank_span_cols]
    exact Submodule.finrank_mono (Submodule.span_mono fun _ ⟨x, _, hx⟩ ↦ ⟨x, hx⟩)
  exact ite_eq_right_iff.mpr fun h ↦ by omega

end GreedyPivotAlgorithm

/-! ### Section 4.3: Gröbner Bases and Worked `v = 4` Example -/

section GroebnerSearch

open MvPolynomial (X C)

/-- Linear constraint polynomial `(H X - √|n| X)_i` of Section 4.3 Step (ii). -/
noncomputable def selfDualBentLinearPoly {n : Type*} [Fintype n]
    (H : Matrix n n ℝ) (i : n) : MvPolynomial n ℝ :=
  ∑ j : n, C (H i j) * X j - C (Real.sqrt (Fintype.card n : ℝ)) * X i

/-- Definitional unfolding of `selfDualBentLinearPoly`. -/
theorem selfDualBentLinearPoly_def {n : Type*} [Fintype n] (H : Matrix n n ℝ) (i : n) :
    selfDualBentLinearPoly H i =
      ∑ j : n, C (H i j) * X j - C (Real.sqrt (Fintype.card n : ℝ)) * X i := by rfl

/-- Evaluation of `selfDualBentLinearPoly H i` at `x : n → ℝ`. -/
@[simp]
theorem eval_selfDualBentLinearPoly {n : Type*} [Fintype n]
    (x : n → ℝ) (H : Matrix n n ℝ) (i : n) :
    MvPolynomial.eval x (selfDualBentLinearPoly H i) =
      (H *ᵥ x) i - Real.sqrt (Fintype.card n : ℝ) * x i := by
  simp [selfDualBentLinearPoly, Matrix.mulVec, dotProduct]

/-- Quadratic sign constraint polynomial `X_i ^ 2 - 1` of Section 4.3 Step (iii). -/
noncomputable def signQuadPoly {n : Type*} (R : Type*) [CommRing R] (i : n) :
    MvPolynomial n R :=
  X i ^ 2 - 1

/-- Definitional unfolding of `signQuadPoly`. -/
theorem signQuadPoly_def {n : Type*} (R : Type*) [CommRing R] (i : n) :
    signQuadPoly R i = X i ^ 2 - 1 := by rfl

/-- Evaluation of `signQuadPoly R i` at `x : n → R`. -/
@[simp]
theorem eval_signQuadPoly {n : Type*} {R : Type*} [CommRing R] (x : n → R) (i : n) :
    MvPolynomial.eval x (signQuadPoly R i) = x i ^ 2 - 1 := by simp [signQuadPoly]

/-- The polynomial ideal generated by the linear eigenspace constraints and quadratic `±1`
constraints for a real matrix `H`. -/
noncomputable def selfDualBentIdeal {n : Type*} [Fintype n] (H : Matrix n n ℝ) :
    Ideal (MvPolynomial n ℝ) :=
  Ideal.span (Set.range (selfDualBentLinearPoly H) ∪ Set.range (signQuadPoly ℝ))

/-- Definitional unfolding of `selfDualBentIdeal`. -/
theorem selfDualBentIdeal_def {n : Type*} [Fintype n] (H : Matrix n n ℝ) :
    selfDualBentIdeal H =
      Ideal.span (Set.range (selfDualBentLinearPoly H) ∪ Set.range (signQuadPoly ℝ)) := by rfl

private lemma forall_mem_span_eval_eq_zero_iff {n R : Type*} [CommRing R]
    (S : Set (MvPolynomial n R)) (x : n → R) :
    (∀ p ∈ Ideal.span S, MvPolynomial.eval x p = 0) ↔
      ∀ p ∈ S, MvPolynomial.eval x p = 0 :=
  @Ideal.span_le _ _ S (RingHom.ker (MvPolynomial.eval x : MvPolynomial n R →+* R))

/-- **Section 4.3 zero-locus equivalence**: for a real Hadamard matrix `H`, the real variety of
`selfDualBentIdeal H` is `selfDualBentSet H`. -/
theorem zeroLocus_selfDualBentIdeal_eq {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHadamard) :
    {x : n → ℝ | ∀ p ∈ selfDualBentIdeal H, MvPolynomial.eval x p = 0} =
      selfDualBentSet H := by
  ext x
  rw [Set.mem_ofPred_eq, selfDualBentIdeal_def, forall_mem_span_eval_eq_zero_iff,
    Set.forall_mem_union, Set.forall_mem_range, Set.forall_mem_range, mem_selfDualBentSet,
    Matrix.isSelfDualBentSeq_iff_mulVec]
  simp only [eval_selfDualBentLinearPoly, eval_signQuadPoly, sub_eq_zero, sq_eq_one_iff,
    hH, true_and, Discrepancy.isSignVector_iff, funext_iff, Pi.smul_apply, smul_eq_mul, and_comm]

/-- **Section 4.3 Gröbner-basis correctness (Steps iv–v)**: the zero locus of any Gröbner basis
of `selfDualBentIdeal H` equals `selfDualBentSet H`. -/
theorem zeroLocus_groebnerBasis_eq_selfDualBentSet {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHadamard) (m : MonomialOrder n)
    {G : Set (MvPolynomial n ℝ)} (hG : m.IsGroebnerBasis G (selfDualBentIdeal H)) :
    {x : n → ℝ | ∀ g ∈ G, MvPolynomial.eval x g = 0} = selfDualBentSet H := by
  rw [← zeroLocus_selfDualBentIdeal_eq hH]; ext x
  simp only [Set.mem_ofPred_eq, hG.ideal_eq_span, forall_mem_span_eval_eq_zero_iff]

/-- The 8 rational polynomials of the worked `v = 4` Magma example (lines 555–563) in variables
`(w, x, y, z) = (X 0, X 1, X 2, X 3)`. -/
noncomputable def magmaSylvesterFourSys : Set (MvPolynomial (Fin 4) ℚ) :=
  { X 0 + X 1 + X 2 + X 3 - 2 * X 0, X 0 - X 1 + X 2 - X 3 - 2 * X 1,
    X 0 + X 1 - X 2 - X 3 - 2 * X 2, X 0 - X 1 - X 2 + X 3 - 2 * X 3,
    X 0 ^ 2 - 1, X 1 ^ 2 - 1, X 2 ^ 2 - 1, X 3 ^ 2 - 1 }

/-- Definitional unfolding of `magmaSylvesterFourSys`. -/
theorem magmaSylvesterFourSys_def :
    magmaSylvesterFourSys =
      { X 0 + X 1 + X 2 + X 3 - 2 * X 0, X 0 - X 1 + X 2 - X 3 - 2 * X 1,
        X 0 + X 1 - X 2 - X 3 - 2 * X 2, X 0 - X 1 - X 2 + X 3 - 2 * X 3,
        X 0 ^ 2 - 1, X 1 ^ 2 - 1, X 2 ^ 2 - 1, X 3 ^ 2 - 1 } := by rfl

/-- The reduced lexicographic Gröbner basis `{w + z, x + z, y + z, z^2 - 1}` for the worked
`v = 4` Magma system. -/
noncomputable def magmaSylvesterFourGroebner : Set (MvPolynomial (Fin 4) ℚ) :=
  { X 0 + X 3, X 1 + X 3, X 2 + X 3, X 3 ^ 2 - 1 }

/-- Definitional unfolding of `magmaSylvesterFourGroebner`. -/
theorem magmaSylvesterFourGroebner_def :
    magmaSylvesterFourGroebner =
      { X 0 + X 3, X 1 + X 3, X 2 + X 3, X 3 ^ 2 - 1 } := by rfl

private lemma mem_ideal_of_eq {R : Type*} [CommRing R] {I : Ideal R} {a b : R}
    (hb : b ∈ I) (hab : a = b) : a ∈ I :=
  hab ▸ hb

/-- Ideal equality between `magmaSylvesterFourSys` and its lexicographic Gröbner basis
`magmaSylvesterFourGroebner`. -/
theorem span_magmaSylvesterFourSys_eq :
    Ideal.span magmaSylvesterFourSys = Ideal.span magmaSylvesterFourGroebner := by
  let I := Ideal.span magmaSylvesterFourSys
  have hl0 : X 0 + X 1 + X 2 + X 3 - 2 * X 0 ∈ I :=
    Ideal.subset_span (by simp [magmaSylvesterFourSys])
  have hl1 : X 0 - X 1 + X 2 - X 3 - 2 * X 1 ∈ I :=
    Ideal.subset_span (by simp [magmaSylvesterFourSys])
  have hl3 : X 0 - X 1 - X 2 + X 3 - 2 * X 3 ∈ I :=
    Ideal.subset_span (by simp [magmaSylvesterFourSys])
  have hq0 : X 0 ^ 2 - 1 ∈ I := Ideal.subset_span (by simp [magmaSylvesterFourSys])
  have hq1 : X 1 ^ 2 - 1 ∈ I := Ideal.subset_span (by simp [magmaSylvesterFourSys])
  have hq3 : X 3 ^ 2 - 1 ∈ I := Ideal.subset_span (by simp [magmaSylvesterFourSys])
  have h12 : X 1 - X 2 ∈ I := by
    have h2 : (X 0 + X 1 + X 2 + X 3 - 2 * X 0) + (X 0 - X 1 + X 2 - X 3 - 2 * X 1) =
        C (-2 : ℚ) * (X 1 - X 2 : MvPolynomial (Fin 4) ℚ) := by
      rw [map_neg, map_ofNat]; ring
    exact mem_ideal_of_eq (I.mul_mem_left (C (-1 / 2 : ℚ)) (I.add_mem hl0 hl1)) <| by
      rw [h2, ← mul_assoc, ← map_mul, show (-1 / 2 : ℚ) * -2 = 1 by norm_num, map_one, one_mul]
  have hd : X 0 - 2 * X 1 - X 3 ∈ I := mem_ideal_of_eq (I.sub_mem hl3 h12) (by ring)
  have hprod : X 1 * X 3 + 1 ∈ I := by
    have h4 : ((X 0 ^ 2 - 1) - 4 * (X 1 ^ 2 - 1) - (X 3 ^ 2 - 1)) -
        (X 0 + 2 * X 1 + X 3) * (X 0 - 2 * X 1 - X 3) =
        C (4 : ℚ) * (X 1 * X 3 + 1 : MvPolynomial (Fin 4) ℚ) := by rw [map_ofNat]; ring
    exact mem_ideal_of_eq (I.mul_mem_left (C (1 / 4 : ℚ))
        (I.sub_mem (I.sub_mem (I.sub_mem hq0 (I.mul_mem_left 4 hq1)) hq3)
          (I.mul_mem_left (X 0 + 2 * X 1 + X 3) hd))) <| by
      rw [h4, ← mul_assoc, ← map_mul, show (1 / 4 : ℚ) * 4 = 1 by norm_num, map_one, one_mul]
  have hg1 : X 1 + X 3 ∈ I :=
    mem_ideal_of_eq (I.sub_mem (I.mul_mem_left (X 3) hprod) (I.mul_mem_left (X 1) hq3)) (by ring)
  have hg2 : X 2 + X 3 ∈ I := mem_ideal_of_eq (I.sub_mem hg1 h12) (by ring)
  have hg0 : X 0 + X 3 ∈ I := mem_ideal_of_eq (I.add_mem (I.add_mem hl3 hg1) hg2) (by ring)
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · let J := Ideal.span magmaSylvesterFourGroebner
    have h0 : X 0 + X 3 ∈ J := Ideal.subset_span (by simp [magmaSylvesterFourGroebner])
    have h1 : X 1 + X 3 ∈ J := Ideal.subset_span (by simp [magmaSylvesterFourGroebner])
    have h2 : X 2 + X 3 ∈ J := Ideal.subset_span (by simp [magmaSylvesterFourGroebner])
    have h3 : X 3 ^ 2 - 1 ∈ J := Ideal.subset_span (by simp [magmaSylvesterFourGroebner])
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact mem_ideal_of_eq (J.add_mem (J.add_mem (J.neg_mem h0) h1) h2) (by ring)
    · exact mem_ideal_of_eq (J.add_mem (J.sub_mem h0 (J.mul_mem_left 3 h1)) h2) (by ring)
    · exact mem_ideal_of_eq (J.sub_mem (J.add_mem h0 h1) (J.mul_mem_left 3 h2)) (by ring)
    · exact mem_ideal_of_eq (J.sub_mem (J.sub_mem h0 h1) h2) (by ring)
    · exact mem_ideal_of_eq (J.add_mem (J.mul_mem_left (X 0 - X 3) h0) h3) (by ring)
    · exact mem_ideal_of_eq (J.add_mem (J.mul_mem_left (X 1 - X 3) h1) h3) (by ring)
    · exact mem_ideal_of_eq (J.add_mem (J.mul_mem_left (X 2 - X 3) h2) h3) (by ring)
    · exact h3
  · rintro p (rfl | rfl | rfl | rfl) <;> assumption

private lemma lex_degree_X_add_X_three {i : Fin 4} (hi : i < 3) :
    MonomialOrder.lex.degree (X i + X 3 : MvPolynomial (Fin 4) ℚ) = Finsupp.single i 1 := by
  have hlt : MonomialOrder.lex.toSyn (MonomialOrder.lex.degree (X 3 : MvPolynomial (Fin 4) ℚ)) <
      MonomialOrder.lex.toSyn (MonomialOrder.lex.degree (X i : MvPolynomial (Fin 4) ℚ)) := by
    rw [MonomialOrder.degree_X, MonomialOrder.degree_X, MonomialOrder.lex_lt_iff,
      Finsupp.Lex.lt_iff]
    exact ⟨i, fun j hj ↦ by simp [hj.ne, (hj.trans hi).ne], by simp [hi.ne']⟩
  rw [MonomialOrder.degree_add_of_lt hlt, MonomialOrder.degree_X]

private lemma lex_degree_X_three_sq_sub_one :
    MonomialOrder.lex.degree (X 3 ^ 2 - 1 : MvPolynomial (Fin 4) ℚ) = Finsupp.single 3 2 := by
  have hpow : MonomialOrder.lex.degree (X 3 ^ 2 : MvPolynomial (Fin 4) ℚ) =
      Finsupp.single 3 2 := by
    rw [MvPolynomial.X_pow_eq_monomial, MonomialOrder.degree_monomial]; simp
  have hlt : MonomialOrder.lex.toSyn (MonomialOrder.lex.degree (1 : MvPolynomial (Fin 4) ℚ)) <
      MonomialOrder.lex.toSyn (MonomialOrder.lex.degree (X 3 ^ 2 : MvPolynomial (Fin 4) ℚ)) := by
    rw [show (1 : MvPolynomial (Fin 4) ℚ) = C 1 by simp, MonomialOrder.degree_C, hpow,
      MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
    exact ⟨3, fun j _ ↦ by simp [Finsupp.single_apply]; omega, by simp⟩
  rw [MonomialOrder.degree_sub_of_lt hlt, hpow]

private lemma monomial_le_of_not_groebner_degree_le {c d : Fin 4 →₀ ℕ}
    (hc : MonomialOrder.lex.toSyn c ≤ MonomialOrder.lex.toSyn d)
    (hd : ∀ i : Fin 3, ¬ Finsupp.single i.castSucc 1 ≤ d) (hd3 : ¬ Finsupp.single 3 2 ≤ d) :
    c = 0 ∨ c = Finsupp.single 3 1 := by
  have hdi : ∀ i : Fin 3, d i.castSucc = 0 := fun i ↦
    by_contra fun h ↦ hd i (Finsupp.single_le_iff.mpr (by omega))
  have hd0 : d 0 = 0 := hdi 0; have hd1 : d 1 = 0 := hdi 1; have hd2 : d 2 = 0 := hdi 2
  have hd3' : d 3 ≤ 1 := by_contra fun h ↦ hd3 (Finsupp.single_le_iff.mpr (by omega))
  have hcb : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 ≤ 1 := by
    rcases lt_or_eq_of_le (MonomialOrder.lex_le_iff.mp hc) with hlt | heq
    · obtain ⟨i, heq', hi⟩ := Finsupp.Lex.lt_iff.mp hlt
      simp only [ofLex_toLex] at heq' hi
      fin_cases i
      · change c 0 < d 0 at hi; omega
      · have h0 : c 0 = d 0 := heq' 0 (by decide); change c 1 < d 1 at hi; omega
      · have h0 : c 0 = d 0 := heq' 0 (by decide); have h1 : c 1 = d 1 := heq' 1 (by decide)
        change c 2 < d 2 at hi; omega
      · have h0 : c 0 = d 0 := heq' 0 (by decide); have h1 : c 1 = d 1 := heq' 1 (by decide)
        have h2 : c 2 = d 2 := heq' 2 (by decide); change c 3 < d 3 at hi; omega
    · rw [show c = d from congrArg ofLex heq]; exact ⟨hd0, hd1, hd2, hd3'⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcb.2.2.2 with h3 | h3
  · left; ext j; fin_cases j <;> simp [hcb.1, hcb.2.1, hcb.2.2.1, h3]
  · right; ext j; fin_cases j <;> simp [hcb.1, hcb.2.1, hcb.2.2.1, h3]

/-- `magmaSylvesterFourGroebner` is a Gröbner basis of `Ideal.span magmaSylvesterFourSys` with
respect to `MonomialOrder.lex`. -/
theorem isGroebnerBasis_magmaSylvesterFourGroebner :
    MonomialOrder.lex.IsGroebnerBasis magmaSylvesterFourGroebner
      (Ideal.span magmaSylvesterFourSys) := by
  rw [span_magmaSylvesterFourSys_eq,
    MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree
      (fun g _ hg ↦ MonomialOrder.isUnit_leadingCoeff.mpr hg)]
  refine ⟨Ideal.subset_span, fun p hp hp0 ↦ ?_⟩
  by_contra hnone; push Not at hnone
  have hd : ∀ i : Fin 3, ¬ Finsupp.single i.castSucc 1 ≤ MonomialOrder.lex.degree p := by
    intro i
    have hne : (X i.castSucc + X 3 : MvPolynomial (Fin 4) ℚ) ≠ 0 := fun h ↦ by
      have hc := congrArg (fun q : MvPolynomial (Fin 4) ℚ ↦
        q.coeff (Finsupp.single i.castSucc 1)) h
      have hne3 : (3 : Fin 4) ≠ i.castSucc := by
        have := i.isLt; intro heq; simp [Fin.ext_iff] at heq; omega
      simp [MvPolynomial.coeff_X, Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0), hne3] at hc
    rw [← lex_degree_X_add_X_three i.isLt]
    exact hnone _ (by fin_cases i <;> simp [magmaSylvesterFourGroebner]) hne
  have hd3 : ¬ Finsupp.single 3 2 ≤ MonomialOrder.lex.degree p := by
    have h3_ne : (X 3 ^ 2 - 1 : MvPolynomial (Fin 4) ℚ) ≠ 0 := fun h ↦ by
      have hc := congrArg (fun q : MvPolynomial (Fin 4) ℚ ↦ q.coeff 0) h
      simp [MvPolynomial.X_pow_eq_monomial] at hc
    rw [← lex_degree_X_three_sq_sub_one]
    exact hnone _ (by simp [magmaSylvesterFourGroebner]) h3_ne
  have hn0 : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single 3 1 := fun h ↦ by
    have := congrArg (fun f ↦ f 3) h; simp at this
  have hp_eq : p = C (p.coeff 0) + C (p.coeff (Finsupp.single 3 1)) * X 3 := by
    apply MvPolynomial.ext; intro c
    by_cases h0 : c = 0
    · subst h0; simp [MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    · by_cases h1 : c = Finsupp.single 3 1
      · subst h1; simp [MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hn0]
      · have hnot : c ∉ p.support := fun hm ↦ by
          rcases monomial_le_of_not_groebner_degree_le
              (MonomialOrder.le_degree_of_mem_support hm) hd hd3 with rfl | rfl
          · exact h0 rfl
          · exact h1 rfl
        rw [MvPolynomial.notMem_support_iff.mp hnot]
        simp [MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          Ne.symm h0, Ne.symm h1]
  have heval : ∀ x : Fin 4 → ℚ,
      (∀ g ∈ magmaSylvesterFourGroebner, MvPolynomial.eval x g = 0) →
      MvPolynomial.eval x p = 0 := fun x hx ↦
    (forall_mem_span_eval_eq_zero_iff magmaSylvesterFourGroebner x).mpr hx p hp
  have hp1 : MvPolynomial.eval (![-1, -1, -1, 1] : Fin 4 → ℚ) p = 0 :=
    heval _ fun g hg ↦ by rcases hg with rfl | rfl | rfl | rfl <;> norm_num
  have hp2 : MvPolynomial.eval (![1, 1, 1, -1] : Fin 4 → ℚ) p = 0 :=
    heval _ fun g hg ↦ by rcases hg with rfl | rfl | rfl | rfl <;> norm_num
  rw [hp_eq] at hp1 hp2
  simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hp1 hp2
  norm_num at hp1 hp2
  exact hp0 (by rw [hp_eq, show p.coeff 0 = 0 by linarith,
    show p.coeff (Finsupp.single 3 1) = 0 by linarith, map_zero, zero_mul, add_zero])

/-- The rational zero locus of `Ideal.span magmaSylvesterFourSys` is
`{![1, 1, 1, -1], ![-1, -1, -1, 1]}`. -/
theorem zeroLocus_magmaSylvesterFourSys_eq :
    {x : Fin 4 → ℚ | ∀ p ∈ Ideal.span magmaSylvesterFourSys, MvPolynomial.eval x p = 0} =
      {![1, 1, 1, -1], ![-1, -1, -1, 1]} := by
  ext x
  rw [Set.mem_ofPred_eq, span_magmaSylvesterFourSys_eq, forall_mem_span_eval_eq_zero_iff]
  simp only [magmaSylvesterFourGroebner, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, map_add, map_sub, map_pow, map_one, MvPolynomial.eval_X,
    add_eq_zero_iff_eq_neg, sub_eq_zero, sq_eq_one_iff]
  refine ⟨?_, by rintro (rfl | rfl) <;> norm_num⟩
  rintro ⟨hx0, hx1, hx2, hx3 | hx3⟩
  · right; ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3]
  · left; ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3]

/-- Over `ℝ`, the self-dual bent sequences of `Matrix.sylvesterMatrix 2` are exactly
`![1, 1, 1, -1]` and `![-1, -1, -1, 1]`. -/
theorem selfDualBentSet_sylvesterMatrix_two_eq :
    selfDualBentSet (Matrix.sylvesterMatrix 2) = {![1, 1, 1, -1], ![-1, -1, -1, 1]} := by
  ext X
  simp only [mem_selfDualBentSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hX
    have hmv := (Matrix.isSelfDualBentSeq_iff_mulVec.mp hX).2.2
    have hsq : Real.sqrt (Fintype.card (Fin (2 ^ 2)) : ℝ) = 2 := by
      rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_sq (by norm_num)]
    rw [hsq] at hmv
    have hmv4 : ∀ i : Fin 4,
        (∑ j : Fin 4, Matrix.sylvesterMatrix 2 i j * X j) = 2 * X i :=
      fun i ↦ by simpa [Matrix.mulVec, dotProduct] using congrFun hmv i
    have h0 := hmv4 0; have h1 := hmv4 1
    simp_rw [Fin.sum_univ_four, Matrix.sylvesterMatrix_succ_apply 1] at h0 h1
    simp only [finProdFinEquiv_symm_apply, Matrix.sylvesterMatrix_one_apply,
      Fin.divNat, Fin.modNat, Fin.ext_iff, Fin.val_one] at h0 h1
    norm_num at h0 h1
    rcases hX.isSignVector.eq_one_or_neg_one (0 : Fin 4) with hx0 | hx0 <;>
      rcases hX.isSignVector.eq_one_or_neg_one (1 : Fin 4) with hx1 | hx1 <;>
      rcases hX.isSignVector.eq_one_or_neg_one (3 : Fin 4) with hx3 | hx3 <;>
      try (exfalso; linarith)
    · left; ext i; fin_cases i <;> dsimp <;> linarith
    · right; ext i; fin_cases i <;> dsimp <;> linarith
  · rintro (rfl | rfl)
    · simpa [show (fun i : Fin 4 ↦ if i = 3 then (-1 : ℝ) else 1) = ![1, 1, 1, -1] by
        ext i; fin_cases i <;> rfl] using Matrix.isSelfDualBentSeq_sylvesterMatrix_two
    · simpa [show -(fun i : Fin 4 ↦ if i = 3 then (-1 : ℝ) else 1) = ![-1, -1, -1, 1] by
        ext i; fin_cases i <;> norm_num] using Matrix.isSelfDualBentSeq_sylvesterMatrix_two.neg

end GroebnerSearch

end Papers.arxiv_2203_16439
