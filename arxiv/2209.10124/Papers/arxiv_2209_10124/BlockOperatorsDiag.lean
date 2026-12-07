module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyin Chen and Marjan Sheibani,
   "Pseudo core invertibility in Banach *-algebras and its applications", arXiv:2209.10124,
   https://arxiv.org/abs/2209.10124. Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import Papers.arxiv_2209_10124.CornerCalculus

import Papers.arxiv_2209_10124.Basic
import Papers.arxiv_2209_10124.HilbertDrazin

/-!
# Diagonal and Off-Diagonal Block-Operator Calculus on Hilbert Spaces

Lean 4 formalization under standard Lean axioms of the `2 × 2` block-diagonal Peirce corner
isomorphisms, Drazin and spectral-idempotent formulas, and diagonal and off-diagonal pseudo-core
invertibility reductions on orthogonal direct sums `WithLp 2 (X × Y)` of complex Hilbert spaces,
built on top of `ContinuousLinearMap.blockOp` from
`PaperLib.Analysis.InnerProductSpace.BlockOperator` in support of Section 4 of Huanyin Chen and
Marjan Sheibani, *Pseudo core invertibility in Banach \*-algebras and its applications*
(`arXiv:2209.10124v1`, `main.tex`).

## Main declarations

- `Papers.arxiv_2209_10124.blockOp_diag_pow`,
  `Papers.arxiv_2209_10124.blockOp_offDiag_sq`,
  `Papers.arxiv_2209_10124.star_blockOp`: power, off-diagonal square, and `Star` formulas for
  `ContinuousLinearMap.blockOp`.
- `Papers.arxiv_2209_10124.blockProjLeft`,
  `Papers.arxiv_2209_10124.blockProjRight`,
  `Papers.arxiv_2209_10124.blockLeftCornerEquiv`,
  `Papers.arxiv_2209_10124.blockRightCornerEquiv`: coordinate block projections on
  `WithLp 2 (X × Y)` and `StarRingEquiv` identifications of their Peirce corners with `X →L[ℂ] X`
  and `Y →L[ℂ] Y`.
- `Papers.arxiv_2209_10124.isDrazinInverseOf_blockDiag`,
  `Papers.arxiv_2209_10124.isDrazinInvertible_blockDiag_iff`,
  `Papers.arxiv_2209_10124.drazinInverse_blockDiag`,
  `Papers.arxiv_2209_10124.drazinSpectralIdempotent_blockDiag`: diagonal block-operator Drazin
  and spectral-idempotent formulas.
- `Papers.arxiv_2209_10124.isPseudoCoreInverseOf_blockDiag`,
  `Papers.arxiv_2209_10124.isPseudoCoreInvertible_blockDiag_iff`,
  `Papers.arxiv_2209_10124.pseudoCoreInverse_blockDiag`: diagonal block-operator pseudo-core
  invertibility characterization and inverse formula.
- `Papers.arxiv_2209_10124.isPseudoCoreInvertible_blockOffDiag_of_sq`,
  `Papers.arxiv_2209_10124.pseudoCoreInverse_blockOffDiag`: off-diagonal block-operator
  square-reduction criterion and explicit pseudo-core inverse formula.

## Source correspondence

- `main.tex`:
  - Section 4 block decomposition `M = P + Q` with `P = diag(A, D)` and `Q = offdiag(B, C)`
    (lines 455–475, 518–569, 616–645): `blockOp_diag_pow`, `blockOp_offDiag_sq`, `star_blockOp`,
    `isPseudoCoreInvertible_blockDiag_iff`, `pseudoCoreInverse_blockDiag`,
    `isPseudoCoreInvertible_blockOffDiag_of_sq`, `pseudoCoreInverse_blockOffDiag`,
    `drazinSpectralIdempotent_blockDiag_left`.

## Formalization Notes

- Section 4 (`arXiv:2209.10124v1`, line 448) swaps the domains and codomains of `B` and `C`
  (`B ∈ B(X, Y), C ∈ B(Y, X)` instead of `B ∈ B(Y, X), C ∈ B(X, Y)`) and states the section on
  general Banach spaces even though the involution on `B(X ⊕ Y)` requires Hilbert-space adjoints;
  formalized on complex Hilbert spaces `X`, `Y` via `WithLp 2 (X × Y)` and
  `ContinuousLinearMap.blockOp`.
-/

public section

namespace Papers.arxiv_2209_10124

open scoped InnerProductSpace
open StarRing StarProjectionCorner ContinuousLinearMap

section BlockAlgebra

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Powers of a diagonal `2 × 2` block operator `blockOp A 0 0 D` act entrywise on the diagonal. -/
theorem blockOp_diag_pow (A : X →L[ℂ] X) (D : Y →L[ℂ] Y) :
    ∀ n : ℕ, blockOp A (0 : Y →L[ℂ] X) (0 : X →L[ℂ] Y) D ^ n = blockOp (A ^ n) 0 0 (D ^ n)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, blockOp_diag_pow A D n, blockOp_mul_blockOp, pow_succ A n, pow_succ D n]
    simp [mul_def]

/-- The square of an off-diagonal `2 × 2` block operator `blockOp 0 B C 0` is the diagonal block
operator `blockOp (B ∘L C) 0 0 (C ∘L B)`. -/
theorem blockOp_offDiag_sq (B : Y →L[ℂ] X) (C : X →L[ℂ] Y) :
    blockOp (0 : X →L[ℂ] X) B C (0 : Y →L[ℂ] Y) ^ 2 = blockOp (B ∘L C) 0 0 (C ∘L B) := by
  rw [sq, blockOp_mul_blockOp]
  simp

/-- Index-`k` Drazin inverse witness for `blockOp A 0 0 D` from simultaneous index-`k` witnesses
for `A` and `D`. -/
theorem isDrazinInverseOf_blockDiag {A U : X →L[ℂ] X} {D V : Y →L[ℂ] Y} {k : ℕ}
    (hA : IsDrazinInverseOf A U k) (hD : IsDrazinInverseOf D V k) :
    IsDrazinInverseOf (blockOp A 0 0 D) (blockOp U 0 0 V) k := by
  refine ⟨?_, ?_, ?_⟩
  · change blockOp A 0 0 D * blockOp U 0 0 V = blockOp U 0 0 V * blockOp A 0 0 D
    rw [blockOp_mul_blockOp, blockOp_mul_blockOp]
    simp [← mul_def, hA.1.eq, hD.1.eq]
  · rw [blockOp_mul_blockOp, blockOp_mul_blockOp]
    simp [← mul_def, hA.2.1, hD.2.1]
  · rw [blockOp_diag_pow, blockOp_mul_blockOp, blockOp_mul_blockOp]
    simp [← mul_def, hA.2.2, hD.2.2]

end BlockAlgebra

section BlockProjDefs

variable (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Canonical projection onto the first factor `X` of `WithLp 2 (X × Y)` as a `2 × 2` block
operator `blockOp 1 0 0 0`. -/
noncomputable def blockProjLeft : WithLp 2 (X × Y) →L[ℂ] WithLp 2 (X × Y) :=
  blockOp (1 : X →L[ℂ] X) 0 0 (0 : Y →L[ℂ] Y)

/-- Definitional unfolding of `blockProjLeft`. -/
theorem blockProjLeft_def :
    blockProjLeft X Y = blockOp (1 : X →L[ℂ] X) 0 0 (0 : Y →L[ℂ] Y) := by rfl

/-- Canonical projection onto the second factor `Y` of `WithLp 2 (X × Y)` as a `2 × 2` block
operator `blockOp 0 0 0 1`. -/
noncomputable def blockProjRight : WithLp 2 (X × Y) →L[ℂ] WithLp 2 (X × Y) :=
  blockOp (0 : X →L[ℂ] X) 0 0 (1 : Y →L[ℂ] Y)

/-- Definitional unfolding of `blockProjRight`. -/
theorem blockProjRight_def :
    blockProjRight X Y = blockOp (0 : X →L[ℂ] X) 0 0 (1 : Y →L[ℂ] Y) := by rfl

end BlockProjDefs

section BlockDiagDrazin

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Pointwise evaluation of `blockProjLeft`. -/
@[simp, grind =]
theorem blockProjLeft_apply (z : WithLp 2 (X × Y)) :
    blockProjLeft X Y z = WithLp.toLp 2 (z.fst, 0) := by
  simp [blockProjLeft_def]

/-- Pointwise evaluation of `blockProjRight`. -/
@[simp, grind =]
theorem blockProjRight_apply (z : WithLp 2 (X × Y)) :
    blockProjRight X Y z = WithLp.toLp 2 (0, z.snd) := by
  simp [blockProjRight_def]

/-- Complementary relation `1 - blockProjLeft X Y = blockProjRight X Y`. -/
theorem one_sub_blockProjLeft : 1 - blockProjLeft X Y = blockProjRight X Y := by
  rw [blockProjLeft_def, blockProjRight_def, ← blockOp_one, ← blockOp_sub]
  simp

/-- A diagonal block operator `blockOp A 0 0 D` is Drazin invertible if and only if both diagonal
entries `A` and `D` are Drazin invertible. -/
theorem isDrazinInvertible_blockDiag_iff {A : X →L[ℂ] X} {D : Y →L[ℂ] Y} :
    IsDrazinInvertible (blockOp A (0 : Y →L[ℂ] X) (0 : X →L[ℂ] Y) D) ↔
      IsDrazinInvertible A ∧ IsDrazinInvertible D := by
  refine ⟨fun ⟨Z, k, hZ⟩ ↦ ?_, fun ⟨⟨U, k₁, hU⟩, ⟨V, k₂, hV⟩⟩ ↦ ?_⟩
  · have hMp : Commute (blockOp A (0 : Y →L[ℂ] X) (0 : X →L[ℂ] Y) D) (blockProjLeft X Y) := by
      change blockOp A 0 0 D * blockProjLeft X Y = blockProjLeft X Y * blockOp A 0 0 D
      rw [blockProjLeft_def, blockOp_mul_blockOp, blockOp_mul_blockOp]
      simp [one_def]
    have hZp : Z * blockProjLeft X Y = blockProjLeft X Y * Z :=
      (hZ.commute_of_commute hMp).eq
    conv_lhs at hZp => rw [← blockOp_blockEntries Z]
    conv_rhs at hZp => rw [← blockOp_blockEntries Z]
    rw [blockProjLeft_def, blockOp_mul_blockOp, blockOp_mul_blockOp] at hZp
    simp only [one_def, comp_id, id_comp, comp_zero, zero_comp, add_zero, blockOp_eq_iff] at hZp
    have hZ_eq : Z = blockOp Z.blockEntry11 0 0 Z.blockEntry22 := by
      conv_lhs => rw [← blockOp_blockEntries Z]
      rw [← hZp.2.1, hZp.2.2.1]
    rw [hZ_eq] at hZ
    have hcomm := hZ.1.eq
    rw [blockOp_mul_blockOp, blockOp_mul_blockOp] at hcomm
    simp only [← mul_def, zero_comp, comp_zero, add_zero, zero_add, blockOp_eq_iff] at hcomm
    have hmul := hZ.2.1
    rw [blockOp_mul_blockOp, blockOp_mul_blockOp] at hmul
    simp only [← mul_def, zero_comp, comp_zero, add_zero, zero_add, blockOp_eq_iff] at hmul
    have hpow := hZ.2.2
    rw [blockOp_diag_pow, blockOp_mul_blockOp, blockOp_mul_blockOp] at hpow
    simp only [← mul_def, zero_comp, comp_zero, add_zero, zero_add, blockOp_eq_iff] at hpow
    exact ⟨⟨Z.blockEntry11, k, hcomm.1, hmul.1, hpow.1⟩,
      ⟨Z.blockEntry22, k, hcomm.2.2.2, hmul.2.2.2, hpow.2.2.2⟩⟩
  · exact ⟨blockOp U 0 0 V, max k₁ k₂,
      isDrazinInverseOf_blockDiag (hU.mono (le_max_left _ _)) (hV.mono (le_max_right _ _))⟩

/-- Entrywise Drazin inverse formula for a diagonal block operator `blockOp A 0 0 D` when both
diagonal entries are Drazin invertible. -/
theorem drazinInverse_blockDiag {A : X →L[ℂ] X} {D : Y →L[ℂ] Y}
    (hA : IsDrazinInvertible A) (hD : IsDrazinInvertible D) :
    drazinInverse (blockOp A (0 : Y →L[ℂ] X) (0 : X →L[ℂ] Y) D) =
      blockOp (drazinInverse A) 0 0 (drazinInverse D) := by
  set k := max (posDrazinIndex A) (posDrazinIndex D)
  exact (isDrazinInverseOf_blockDiag
    (hA.isDrazinInverseOf_posDrazinIndex.mono (le_max_left _ _))
    (hD.isDrazinInverseOf_posDrazinIndex.mono (le_max_right _ _))).eq_drazinInverse.symm

/-- Entrywise Drazin spectral-idempotent formula for a diagonal block operator `blockOp A 0 0 D`
when both diagonal entries are Drazin invertible. -/
theorem drazinSpectralIdempotent_blockDiag {A : X →L[ℂ] X} {D : Y →L[ℂ] Y}
    (hA : IsDrazinInvertible A) (hD : IsDrazinInvertible D) :
    drazinSpectralIdempotent (blockOp A (0 : Y →L[ℂ] X) (0 : X →L[ℂ] Y) D) =
      blockOp (drazinSpectralIdempotent A) 0 0 (drazinSpectralIdempotent D) := by
  rw [drazinSpectralIdempotent_def, drazinSpectralIdempotent_def, drazinSpectralIdempotent_def,
    drazinInverse_blockDiag hA hD, ← blockOp_one (E₁ := X) (E₂ := Y), blockOp_mul_blockOp,
    ← blockOp_sub]
  simp [← mul_def]

end BlockDiagDrazin

section BlockCornersAndInverses

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- On orthogonal direct sums of complex Hilbert spaces, `star (blockOp A B C D)` acts by taking
blockwise Hilbert-space adjoints across the transpose. -/
theorem star_blockOp (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (C : X →L[ℂ] Y) (D : Y →L[ℂ] Y) :
    star (blockOp A B C D) = blockOp (star A) C.adjoint B.adjoint (star D) := by
  simp only [star_eq_adjoint, adjoint_blockOp]

/-- The first-coordinate projection `blockProjLeft X Y` is a star projection. -/
theorem isStarProjection_blockProjLeft : IsStarProjection (blockProjLeft X Y) where
  isIdempotentElem := by
    rw [IsIdempotentElem, blockProjLeft_def, blockOp_mul_blockOp]
    simp [← mul_def]
  isSelfAdjoint := by
    rw [IsSelfAdjoint, blockProjLeft_def, star_blockOp]
    simp

/-- The second-coordinate projection `blockProjRight X Y` is a star projection. -/
theorem isStarProjection_blockProjRight : IsStarProjection (blockProjRight X Y) := by
  rw [← one_sub_blockProjLeft]
  exact isStarProjection_blockProjLeft.one_sub

private lemma val_eq_blockOp_blockEntry11
    (m : StarProjectionCorner (isStarProjection_blockProjLeft (X := X) (Y := Y))) :
    m.val = blockOp m.val.blockEntry11 0 0 0 := by
  set M := m.val
  have hm1 : blockOp (1 : X →L[ℂ] X) 0 0 (0 : Y →L[ℂ] Y) * M = M := by
    rw [← blockProjLeft_def]; exact m.mul_val
  have hm2 : M * blockOp (1 : X →L[ℂ] X) 0 0 (0 : Y →L[ℂ] Y) = M := by
    rw [← blockProjLeft_def]; exact m.val_mul_proj
  conv_lhs at hm1 => rw [← blockOp_blockEntries M]
  conv_rhs at hm1 => rw [← blockOp_blockEntries M]
  rw [blockOp_mul_blockOp] at hm1
  simp only [one_def, id_comp, zero_comp, add_zero, blockOp_eq_iff] at hm1
  conv_lhs at hm2 => rw [← blockOp_blockEntries M]
  conv_rhs at hm2 => rw [← blockOp_blockEntries M]
  rw [blockOp_mul_blockOp] at hm2
  simp only [one_def, comp_id, comp_zero, add_zero, blockOp_eq_iff] at hm2
  conv_lhs => rw [← blockOp_blockEntries M]
  rw [← hm2.2.1, ← hm1.2.2.1, ← hm1.2.2.2]

private lemma val_eq_blockOp_blockEntry22
    (m : StarProjectionCorner (isStarProjection_blockProjLeft (X := X) (Y := Y)).one_sub) :
    m.val = blockOp 0 0 0 m.val.blockEntry22 := by
  set M := m.val
  have hm1 : blockOp (0 : X →L[ℂ] X) 0 0 (1 : Y →L[ℂ] Y) * M = M := by
    rw [← blockProjRight_def, ← one_sub_blockProjLeft]; exact m.mul_val
  have hm2 : M * blockOp (0 : X →L[ℂ] X) 0 0 (1 : Y →L[ℂ] Y) = M := by
    rw [← blockProjRight_def, ← one_sub_blockProjLeft]; exact m.val_mul_proj
  conv_lhs at hm1 => rw [← blockOp_blockEntries M]
  conv_rhs at hm1 => rw [← blockOp_blockEntries M]
  rw [blockOp_mul_blockOp] at hm1
  simp only [one_def, id_comp, zero_comp, zero_add, add_zero, blockOp_eq_iff] at hm1
  conv_lhs at hm2 => rw [← blockOp_blockEntries M]
  conv_rhs at hm2 => rw [← blockOp_blockEntries M]
  rw [blockOp_mul_blockOp] at hm2
  simp only [one_def, comp_id, comp_zero, zero_add, add_zero, blockOp_eq_iff] at hm2
  conv_lhs => rw [← blockOp_blockEntries M]
  rw [← hm1.1, ← hm1.2.1, ← hm2.2.2.1]

/-- Canonical `StarRingEquiv` identifying the upper-left Peirce corner of `blockProjLeft X Y` with
`X →L[ℂ] X`. -/
noncomputable def blockLeftCornerEquiv :
    StarProjectionCorner (isStarProjection_blockProjLeft (X := X) (Y := Y)) ≃⋆+* (X →L[ℂ] X) where
  toFun m := m.val.blockEntry11
  invFun A := compress (isStarProjection_blockProjLeft (X := X) (Y := Y)) (blockOp A 0 0 0)
  left_inv m := by
    change compress _ (blockOp m.val.blockEntry11 0 0 0) = m
    rw [← val_eq_blockOp_blockEntry11 m, compress_val]
  right_inv A := by
    change (compress (isStarProjection_blockProjLeft (X := X) (Y := Y))
      (blockOp A 0 0 0)).val.blockEntry11 = A
    rw [val_compress, blockProjLeft_def, blockOp_mul_blockOp, blockOp_mul_blockOp]
    simp [← mul_def]
  map_mul' m n := by
    rw [val_mul, val_eq_blockOp_blockEntry11 m, val_eq_blockOp_blockEntry11 n, blockOp_mul_blockOp]
    simp [← mul_def]
  map_add' m n := by
    rw [val_add, val_eq_blockOp_blockEntry11 m, val_eq_blockOp_blockEntry11 n, ← blockOp_add]
    simp
  map_star' m := by
    rw [val_star, val_eq_blockOp_blockEntry11 m, star_blockOp]
    simp

/-- Evaluation of `blockLeftCornerEquiv` extracts `(1, 1)` block entries. -/
@[simp]
theorem blockLeftCornerEquiv_apply
    (m : StarProjectionCorner (isStarProjection_blockProjLeft (X := X) (Y := Y))) :
    blockLeftCornerEquiv m = m.val.blockEntry11 := by rfl

/-- Embedding `A : X →L[ℂ] X` into the upper-left Peirce corner yields `blockOp A 0 0 0`. -/
@[simp]
theorem val_blockLeftCornerEquiv_symm (A : X →L[ℂ] X) :
    ((blockLeftCornerEquiv (X := X) (Y := Y)).symm A).val = blockOp A 0 0 0 := by
  change (compress (isStarProjection_blockProjLeft (X := X) (Y := Y)) (blockOp A 0 0 0)).val = _
  rw [val_compress, blockProjLeft_def, blockOp_mul_blockOp, blockOp_mul_blockOp]
  simp [← mul_def]

/-- Canonical `StarRingEquiv` identifying the lower-right Peirce corner of `1 - blockProjLeft X Y`
with `Y →L[ℂ] Y`. -/
noncomputable def blockRightCornerEquiv :
    StarProjectionCorner (isStarProjection_blockProjLeft (X := X) (Y := Y)).one_sub ≃⋆+*
      (Y →L[ℂ] Y) where
  toFun m := m.val.blockEntry22
  invFun D := compress (isStarProjection_blockProjLeft (X := X) (Y := Y)).one_sub (blockOp 0 0 0 D)
  left_inv m := by
    change compress _ (blockOp 0 0 0 m.val.blockEntry22) = m
    rw [← val_eq_blockOp_blockEntry22 m, compress_val]
  right_inv D := by
    change (compress (isStarProjection_blockProjLeft (X := X) (Y := Y)).one_sub
      (blockOp 0 0 0 D)).val.blockEntry22 = D
    rw [val_compress, one_sub_blockProjLeft, blockProjRight_def, blockOp_mul_blockOp,
      blockOp_mul_blockOp]
    simp [← mul_def]
  map_mul' m n := by
    rw [val_mul, val_eq_blockOp_blockEntry22 m, val_eq_blockOp_blockEntry22 n, blockOp_mul_blockOp]
    simp [← mul_def]
  map_add' m n := by
    rw [val_add, val_eq_blockOp_blockEntry22 m, val_eq_blockOp_blockEntry22 n, ← blockOp_add]
    simp
  map_star' m := by
    rw [val_star, val_eq_blockOp_blockEntry22 m, star_blockOp]
    simp

/-- Evaluation of `blockRightCornerEquiv` extracts `(2, 2)` block entries. -/
@[simp]
theorem blockRightCornerEquiv_apply
    (m : StarProjectionCorner (isStarProjection_blockProjLeft (X := X) (Y := Y)).one_sub) :
    blockRightCornerEquiv m = m.val.blockEntry22 := by rfl

/-- Embedding `D : Y →L[ℂ] Y` into the lower-right Peirce corner yields `blockOp 0 0 0 D`. -/
@[simp]
theorem val_blockRightCornerEquiv_symm (D : Y →L[ℂ] Y) :
    ((blockRightCornerEquiv (X := X) (Y := Y)).symm D).val = blockOp 0 0 0 D := by
  change (compress (isStarProjection_blockProjLeft (X := X) (Y := Y)).one_sub
    (blockOp 0 0 0 D)).val = _
  rw [val_compress, one_sub_blockProjLeft, blockProjRight_def, blockOp_mul_blockOp,
    blockOp_mul_blockOp]
  simp [← mul_def]

/-- Compressing `blockOp A B C D` to the upper-left Peirce corner yields the corner image of `A`. -/
theorem compress_blockOp_left (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (C : X →L[ℂ] Y) (D : Y →L[ℂ] Y) :
    compress (isStarProjection_blockProjLeft (X := X) (Y := Y)) (blockOp A B C D) =
      (blockLeftCornerEquiv (X := X) (Y := Y)).symm A := by
  apply val_injective
  rw [val_compress, val_blockLeftCornerEquiv_symm, blockProjLeft_def, blockOp_mul_blockOp,
    blockOp_mul_blockOp]
  simp [one_def]

/-- Compressing `blockOp A B C D` to the lower-right Peirce corner yields the corner image
of `D`. -/
theorem compress_blockOp_right (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (C : X →L[ℂ] Y) (D : Y →L[ℂ] Y) :
    compress (isStarProjection_blockProjLeft (X := X) (Y := Y)).one_sub (blockOp A B C D) =
      (blockRightCornerEquiv (X := X) (Y := Y)).symm D := by
  apply val_injective
  rw [val_compress, val_blockRightCornerEquiv_symm, one_sub_blockProjLeft, blockProjRight_def,
    blockOp_mul_blockOp, blockOp_mul_blockOp]
  simp [one_def]

/-- Drazin inverse of an upper-left padded block operator `blockOp A 0 0 0`. -/
theorem drazinInverse_blockDiag_left (A : X →L[ℂ] X) :
    drazinInverse (blockOp A (0 : Y →L[ℂ] X) (0 : X →L[ℂ] Y) (0 : Y →L[ℂ] Y)) =
      blockOp (drazinInverse A) 0 0 0 := by
  let hp := isStarProjection_blockProjLeft (X := X) (Y := Y)
  have hcomp : (compress hp (blockOp A (0 : Y →L[ℂ] X) 0 (0 : Y →L[ℂ] Y))).val =
      blockOp A 0 0 0 := by
    rw [compress_blockOp_left, val_blockLeftCornerEquiv_symm]
  have hmap : (blockLeftCornerEquiv (X := X) (Y := Y)).symm (drazinInverse A) =
      drazinInverse (compress hp (blockOp A (0 : Y →L[ℂ] X) 0 (0 : Y →L[ℂ] Y))) := by
    rw [compress_blockOp_left]
    exact (blockLeftCornerEquiv (X := X) (Y := Y)).symm.toRingEquiv.map_drazinInverse A
  calc drazinInverse (blockOp A (0 : Y →L[ℂ] X) 0 (0 : Y →L[ℂ] Y))
      = drazinInverse (compress hp (blockOp A 0 0 0)).val := by rw [hcomp]
    _ = (drazinInverse (compress hp (blockOp A 0 0 0))).val :=
        (val_drazinInverse_corner hp _).symm
    _ = ((blockLeftCornerEquiv (X := X) (Y := Y)).symm (drazinInverse A)).val :=
        congrArg StarProjectionCorner.val hmap.symm
    _ = blockOp (drazinInverse A) 0 0 0 := by rw [val_blockLeftCornerEquiv_symm]

/-- Drazin spectral idempotent of an upper-left padded block operator `blockOp A 0 0 0`. -/
theorem drazinSpectralIdempotent_blockDiag_left (A : X →L[ℂ] X) :
    drazinSpectralIdempotent (blockOp A (0 : Y →L[ℂ] X) (0 : X →L[ℂ] Y) (0 : Y →L[ℂ] Y)) =
      blockOp (drazinSpectralIdempotent A) 0 0 1 := by
  rw [drazinSpectralIdempotent_def, drazinSpectralIdempotent_def, drazinInverse_blockDiag_left,
    ← blockOp_one (E₁ := X) (E₂ := Y), blockOp_mul_blockOp, ← blockOp_sub]
  simp [← mul_def]

/-- Index-`m` pseudo-core inverse witness for a diagonal block operator `blockOp A 0 0 D` from
simultaneous index-`m` witnesses for `A` and `D`. -/
theorem isPseudoCoreInverseOf_blockDiag {A U : X →L[ℂ] X} {D V : Y →L[ℂ] Y} {m : ℕ}
    (hA : IsPseudoCoreInverseOf A U m) (hD : IsPseudoCoreInverseOf D V m) :
    IsPseudoCoreInverseOf (blockOp A 0 0 D) (blockOp U 0 0 V) m := by
  refine ⟨hA.1, ?_, ?_, ?_⟩
  · rw [blockOp_diag_pow, blockOp_diag_pow, blockOp_mul_blockOp]
    simp [← mul_def, hA.2.1, hD.2.1]
  · rw [blockOp_diag_pow, blockOp_mul_blockOp]
    simp [← mul_def, hA.2.2.1, hD.2.2.1]
  · rw [blockOp_mul_blockOp, star_blockOp]
    simp [← mul_def, hA.2.2.2, hD.2.2.2]

/-- A diagonal block operator `blockOp A 0 0 D` is pseudo-core invertible if and only if both
diagonal entries `A` and `D` are pseudo-core invertible. -/
theorem isPseudoCoreInvertible_blockDiag_iff {A : X →L[ℂ] X} {D : Y →L[ℂ] Y} :
    IsPseudoCoreInvertible (blockOp A (0 : Y →L[ℂ] X) (0 : X →L[ℂ] Y) D) ↔
      IsPseudoCoreInvertible A ∧ IsPseudoCoreInvertible D := by
  rw [← isDrazinInvertible_iff_isPseudoCoreInvertible,
    ← isDrazinInvertible_iff_isPseudoCoreInvertible,
    ← isDrazinInvertible_iff_isPseudoCoreInvertible]
  exact isDrazinInvertible_blockDiag_iff

/-- Entrywise pseudo-core inverse formula for a diagonal block operator `blockOp A 0 0 D` when both
diagonal entries are pseudo-core invertible. -/
theorem pseudoCoreInverse_blockDiag {A : X →L[ℂ] X} {D : Y →L[ℂ] Y}
    (hA : IsPseudoCoreInvertible A) (hD : IsPseudoCoreInvertible D) :
    pseudoCoreInverse (blockOp A (0 : Y →L[ℂ] X) (0 : X →L[ℂ] Y) D) =
      blockOp (pseudoCoreInverse A) 0 0 (pseudoCoreInverse D) := by
  set m := max (pseudoCoreIndex A) (pseudoCoreIndex D)
  exact (isPseudoCoreInverseOf_blockDiag
    (hA.isPseudoCoreInverseOf_pseudoCoreInverse.mono (le_max_left _ _))
    (hD.isPseudoCoreInverseOf_pseudoCoreInverse.mono (le_max_right _ _))).eq_pseudoCoreInverse.symm

/-- An off-diagonal block operator `blockOp 0 B C 0` is pseudo-core invertible whenever `B ∘L C` and
`C ∘L B` are pseudo-core invertible. -/
theorem isPseudoCoreInvertible_blockOffDiag_of_sq {B : Y →L[ℂ] X} {C : X →L[ℂ] Y}
    (hBC : IsPseudoCoreInvertible (B ∘L C)) (hCB : IsPseudoCoreInvertible (C ∘L B)) :
    IsPseudoCoreInvertible (blockOp (0 : X →L[ℂ] X) B C (0 : Y →L[ℂ] Y)) := by
  refine isPseudoCoreInvertible_of_sq ?_
  rw [blockOp_offDiag_sq]
  exact isPseudoCoreInvertible_blockDiag_iff.mpr ⟨hBC, hCB⟩

/-- Explicit off-diagonal pseudo-core inverse formula
`pseudoCoreInverse (blockOp 0 B C 0) =
  blockOp 0 (B ∘L pseudoCoreInverse (C ∘L B)) (C ∘L pseudoCoreInverse (B ∘L C)) 0`
when `B ∘L C` and `C ∘L B` are pseudo-core invertible. -/
theorem pseudoCoreInverse_blockOffDiag {B : Y →L[ℂ] X} {C : X →L[ℂ] Y}
    (hBC : IsPseudoCoreInvertible (B ∘L C)) (hCB : IsPseudoCoreInvertible (C ∘L B)) :
    pseudoCoreInverse (blockOp (0 : X →L[ℂ] X) B C (0 : Y →L[ℂ] Y)) =
      blockOp 0 (B ∘L pseudoCoreInverse (C ∘L B)) (C ∘L pseudoCoreInverse (B ∘L C)) 0 := by
  have hsq : IsPseudoCoreInvertible ((blockOp (0 : X →L[ℂ] X) B C 0) ^ 2) := by
    rw [blockOp_offDiag_sq]
    exact isPseudoCoreInvertible_blockDiag_iff.mpr ⟨hBC, hCB⟩
  rw [pseudoCoreInverse_of_sq hsq, blockOp_offDiag_sq, pseudoCoreInverse_blockDiag hBC hCB,
    blockOp_mul_blockOp]
  simp

end BlockCornersAndInverses

end Papers.arxiv_2209_10124
