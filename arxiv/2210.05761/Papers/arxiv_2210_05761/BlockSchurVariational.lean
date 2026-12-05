module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Beard, A. Stefan, R. Viator, A. Welters,
   "Effective operators and their variational principles for discrete electrical network
   problems", arXiv:2210.05761, https://arxiv.org/abs/2210.05761, DOI:
   https://doi.org/10.1063/5.0130429. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Analysis.InnerProductSpace.OrthogonalSum

import PaperLib.Analysis.InnerProductSpace.BlockPositivity

/-!
# Block Schur Complements and Unified Variational Principles

Formalization of the `2 × 2` block operator, classical and generalized Schur complement,
Banachiewicz block inversion, infinite-dimensional Loewner inversion and block-positivity
kernel/range inclusions, finite-dimensional Moore–Penrose pseudoinverse API, and unified UDL
constrained variational principles of Beard, Stefan, Viator Jr., and Welters (2023),
*"Effective operators and their variational principles for discrete electrical network problems"*
(`arXiv:2210.05761`), formalized under standard Lean axioms.

## Main declarations

* **Section 1 (Classical `2 × 2` Block Operators, Schur Minimization & Banachiewicz Inversion)**:
  `isUnit_blockOp_upperShear`, `isUnit_blockOp_lowerShear`,
  `ringInverse_blockOp_upperShear`, `ringInverse_blockOp_lowerShear`,
  `blockOp_eq_aitken_udl_of_isUnit`, `eq_aitken_udl_of_isUnit_blockEntry22`,
  `isUnit_iff_isUnit_opSchurComplement22`, `ringInverse_eq_opSchurInv22`,
  `opSchurComplement22_eq_ringInverse_blockEntry11`,
  `opSchurComplement11_ringInverse_eq_ringInverse_blockEntry22`,
  `isUnit_blockEntry22_iff_isUnit_ringInverse_blockEntry11`,
  `isSelfAdjoint_opSchurComplement22`, `inner_apply_toLp_eq_opSchurComplement22_add`,
  `isLeast_inner_opSchurComplement22`, `isLeast_re_inner_opSchurComplement22`,
  `inner_apply_toLp_eq_opSchurComplement22_iff`,
  `re_inner_apply_toLp_eq_opSchurComplement22_iff`,
  `existsUnique_isSelfAdjoint_isLeast_opSchurComplement22`,
  `opSchurComplement22_le_blockEntry11`,
  `ker_le_ker_of_nonneg_of_le`, `isUnit_and_ringInverse_le_of_nonneg_of_le`.
* **Section 2 (Block Positivity Kernel and Range Inclusion)**:
  `ker_blockEntry22_le_ker_blockEntry12_of_nonneg`,
  `topologicalClosure_range_blockEntry21_le_of_nonneg`,
  `range_blockEntry21_le_range_blockEntry22_of_nonneg`.
* **Section 3 (Finite-Dimensional Moore–Penrose, Unified Variational Framework & Generalized
  Schur Complement)**:
  `pinv`, `pinv_def`, `isMoorePenroseInverse_pinv`, `eq_pinv_iff_isMoorePenroseInverse`,
  `pinv_adjoint`, `isSelfAdjoint_pinv_of_isSelfAdjoint`,
  `comp_pinv_eq_starProjection_range`,
  `one_sub_comp_pinv_eq_starProjection_ker_adjoint`,
  `pinv_comp_eq_starProjection_range_adjoint`,
  `one_sub_pinv_comp_eq_starProjection_ker`,
  `pinv_comp_eq_comp_pinv_of_isSelfAdjoint`,
  `ringInverse_eq_pinv_of_isUnit`, `coe_symm_eq_pinv`, `pinv_pinv`,
  `apply_toLp_eq_toLp_zero_iff_of_udl`, `inner_apply_toLp_eq_add_of_udl`,
  `isLeast_inner_of_udl`, `isLeast_re_inner_of_udl`,
  `inner_apply_toLp_eq_iff_of_udl`, `existsUnique_isSelfAdjoint_isLeast_of_udl`,
  `genSchurComp11`, `genSchurComp11_def`, `genSchurComp11_apply`,
  `eq_aitken_udl_pinv_iff`, `eq_aitken_udl_pinv_of_nonneg`,
  `isLeast_inner_genSchurComp11`, `isLeast_re_inner_genSchurComp11`,
  `inner_apply_toLp_eq_genSchurComp11_iff`,
  `existsUnique_isSelfAdjoint_isLeast_genSchurComp11`,
  `genSchurComp11_le_blockEntry11`, `nonneg_genSchurComp11_of_nonneg`.

## Source correspondence

Cites `aipsamp.tex` (`arXiv:2210.05761`):
* `\label{LemAitkenBlockDiag}`: `ringInverse_blockOp_upperShear`, `ringInverse_blockOp_lowerShear`,
  `blockOp_eq_aitken_udl_of_isUnit`, `eq_aitken_udl_of_isUnit_blockEntry22`.
* `\label{ThmSchurComplConstrMinPrinc}`: `isLeast_inner_opSchurComplement22`,
  `isLeast_re_inner_opSchurComplement22`, `inner_apply_toLp_eq_opSchurComplement22_iff`,
  `existsUnique_isSelfAdjoint_isLeast_opSchurComplement22`,
  `opSchurComplement22_le_blockEntry11`.
* `\label{LemBabachiewiczInversionFormula}`: `isUnit_iff_isUnit_opSchurComplement22`,
  `isUnit_blockEntry22_iff_isUnit_ringInverse_blockEntry11`,
  `ringInverse_eq_opSchurInv22`, `opSchurComplement22_eq_ringInverse_blockEntry11`,
  `opSchurComplement11_ringInverse_eq_ringInverse_blockEntry22`.
* `\label{LemThomPrelim}`(d),(e): `ker_le_ker_of_nonneg_of_le`,
  `isUnit_and_ringInverse_le_of_nonneg_of_le`.
* `\label{LemFundPosSemiDefImpliesKerRanBlockOpInclusion}`:
  `ker_blockEntry22_le_ker_blockEntry12_of_nonneg`,
  `topologicalClosure_range_blockEntry21_le_of_nonneg`,
  `range_blockEntry21_le_range_blockEntry22_of_nonneg`.
* `\label{DefMP}`, `\label{LemMPProp}`: `pinv` and `pinv_adjoint` through `pinv_pinv`.
* `\label{LemGenConstEq}`, `\label{ThmgscMinPrinc}`: unified UDL constrained equation,
  minimization principle, `genSchurComp11`, Aitken factorization equivalence, and generalized
  Schur complement minimization principle.

## Formalization Notes

* `\label{LemThomPrelim}`(d) (`aipsamp.tex`, line 1594) prints `0 ≤ X ≤ Y → ker X ⊆ ker Y`,
  whereas Loewner positivity reverses kernel inclusion (`0 ≤ X ≤ Y → ker Y ≤ ker X`), proved in
  `ker_le_ker_of_nonneg_of_le`.
-/

public section
noncomputable section

open scoped ComplexOrder ContinuousLinearMap ENNReal InnerProduct InnerProductSpace

/-! ### Section 1: Classical `2 × 2` Block Operators, Schur Minimization & Banachiewicz Inversion -/

namespace Papers.arxiv_2210_05761

open ContinuousLinearMap

section BlockShearRing
variable {𝕜 H₀ H₁ : Type*} [Ring 𝕜]
  [SeminormedAddCommGroup H₀] [SeminormedAddCommGroup H₁] [Module 𝕜 H₀] [Module 𝕜 H₁]

/-- Upper unipotent block operator `blockOp 1 X 0 1` is a unit in the endomorphism ring. -/
theorem isUnit_blockOp_upperShear (X : H₁ →L[𝕜] H₀) :
    IsUnit (blockOp (1 : H₀ →L[𝕜] H₀) X 0 (1 : H₁ →L[𝕜] H₁)) :=
  ⟨(upperBlockShear X).toUnit, rfl⟩

/-- Lower unipotent block operator `blockOp 1 0 Y 1` is a unit in the endomorphism ring. -/
theorem isUnit_blockOp_lowerShear (Y : H₀ →L[𝕜] H₁) :
    IsUnit (blockOp (1 : H₀ →L[𝕜] H₀) 0 Y (1 : H₁ →L[𝕜] H₁)) :=
  ⟨(lowerBlockShear Y).toUnit, rfl⟩

/-- Explicit ring inverse of an upper unipotent `2 × 2` block shear. -/
@[simp, grind =]
theorem ringInverse_blockOp_upperShear (X : H₁ →L[𝕜] H₀) :
    Ring.inverse (blockOp (1 : H₀ →L[𝕜] H₀) X 0 (1 : H₁ →L[𝕜] H₁)) =
      blockOp (1 : H₀ →L[𝕜] H₀) (-X) 0 (1 : H₁ →L[𝕜] H₁) := by
  change Ring.inverse ((upperBlockShear X).toUnit :
      WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)) = _
  rw [Ring.inverse_unit]
  change (upperBlockShear X).symm.toContinuousLinearMap = _
  rw [upperBlockShear_symm]
  rfl

/-- Explicit ring inverse of a lower unipotent `2 × 2` block shear. -/
@[simp, grind =]
theorem ringInverse_blockOp_lowerShear (Y : H₀ →L[𝕜] H₁) :
    Ring.inverse (blockOp (1 : H₀ →L[𝕜] H₀) 0 Y (1 : H₁ →L[𝕜] H₁)) =
      blockOp (1 : H₀ →L[𝕜] H₀) 0 (-Y) (1 : H₁ →L[𝕜] H₁) := by
  change Ring.inverse ((lowerBlockShear Y).toUnit :
      WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)) = _
  rw [Ring.inverse_unit]
  change (lowerBlockShear Y).symm.toContinuousLinearMap = _
  rw [lowerBlockShear_symm]
  rfl

/-- Aitken UDL block-diagonalization formula for `blockOp A₀₀ A₀₁ A₁₀ A₁₁` when `A₁₁` is a unit. -/
theorem blockOp_eq_aitken_udl_of_isUnit (A₀₀ : H₀ →L[𝕜] H₀) (A₀₁ : H₁ →L[𝕜] H₀)
    (A₁₀ : H₀ →L[𝕜] H₁) {A₁₁ : H₁ →L[𝕜] H₁} (hA₁₁ : IsUnit A₁₁) :
    blockOp A₀₀ A₀₁ A₁₀ A₁₁ =
      (upperBlockShear (A₀₁ ∘L Ring.inverse A₁₁)).toContinuousLinearMap ∘L
        blockOp (opSchurComplement22 A₀₀ A₀₁ A₁₀ (Ring.inverse A₁₁)) 0 0 A₁₁ ∘L
        (lowerBlockShear (Ring.inverse A₁₁ ∘L A₁₀)).toContinuousLinearMap :=
  blockOp_eq_aitken_udl A₀₀ A₀₁ A₁₀ (Ring.mul_inverse_cancel A₁₁ hA₁₁)
    (Ring.inverse_mul_cancel A₁₁ hA₁₁)

/-- Aitken UDL block-diagonalization formula for a general `2 × 2` operator `A` on
`WithLp 2 (H₀ × H₁)` when `A.blockEntry22` is a unit. -/
theorem eq_aitken_udl_of_isUnit_blockEntry22
    {A : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)} (hA₂₂ : IsUnit A.blockEntry22) :
    A = (upperBlockShear (A.blockEntry12 ∘L Ring.inverse A.blockEntry22)).toContinuousLinearMap ∘L
      blockOp (opSchurComplement22 A.blockEntry11 A.blockEntry12 A.blockEntry21
        (Ring.inverse A.blockEntry22)) 0 0 A.blockEntry22 ∘L
      (lowerBlockShear (Ring.inverse A.blockEntry22 ∘L A.blockEntry21)).toContinuousLinearMap := by
  conv_lhs => rw [← blockOp_blockEntries A]
  exact blockOp_eq_aitken_udl_of_isUnit _ _ _ hA₂₂

/-! #### Banachiewicz Inversion Formula -/

private lemma isUnit_ringInverse_of_isUnit {R : Type*} [Ring R] {x : R} (hx : IsUnit x) :
    IsUnit (Ring.inverse x) := by
  obtain ⟨u, rfl⟩ := hx
  rw [Ring.inverse_unit]
  exact u⁻¹.isUnit

private lemma ringInverse_ringInverse_of_isUnit {R : Type*} [Ring R] {x : R} (hx : IsUnit x) :
    Ring.inverse (Ring.inverse x) = x := by
  obtain ⟨u, rfl⟩ := hx
  rw [Ring.inverse_unit, Ring.inverse_unit, inv_inv]

/-- Banachiewicz inversion criterion: if the `(2, 2)` block `A.blockEntry22` is invertible, then
`A` is invertible if and only if its Schur complement `A / A₁₁` is invertible. -/
theorem isUnit_iff_isUnit_opSchurComplement22
    {A : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)} (hA₂₂ : IsUnit A.blockEntry22) :
    IsUnit A ↔ IsUnit (opSchurComplement22 A.blockEntry11 A.blockEntry12 A.blockEntry21
      (Ring.inverse A.blockEntry22)) := by
  conv_lhs => rw [← blockOp_blockEntries A]
  exact isUnit_blockOp_iff_of_inverse22 A.blockEntry11 A.blockEntry12 A.blockEntry21
    (Ring.mul_inverse_cancel _ hA₂₂) (Ring.inverse_mul_cancel _ hA₂₂)

/-- Explicit `2 × 2` Banachiewicz block representation of `Ring.inverse A` when `A` and
`A.blockEntry22` are invertible. -/
theorem ringInverse_eq_opSchurInv22
    {A : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)}
    (hA : IsUnit A) (hA₂₂ : IsUnit A.blockEntry22) :
    Ring.inverse A = opSchurInv22 A.blockEntry12 A.blockEntry21 (Ring.inverse A.blockEntry22)
      (Ring.inverse (opSchurComplement22 A.blockEntry11 A.blockEntry12 A.blockEntry21
        (Ring.inverse A.blockEntry22))) := by
  have hS : IsUnit (opSchurComplement22 A.blockEntry11 A.blockEntry12 A.blockEntry21
      (Ring.inverse A.blockEntry22)) :=
    (isUnit_iff_isUnit_opSchurComplement22 hA₂₂).mp hA
  set B := opSchurInv22 A.blockEntry12 A.blockEntry21 (Ring.inverse A.blockEntry22)
    (Ring.inverse (opSchurComplement22 A.blockEntry11 A.blockEntry12 A.blockEntry21
      (Ring.inverse A.blockEntry22)))
  have hAB : A * B = 1 := by
    rw [← blockOp_blockEntries A, mul_def]
    exact blockOp_comp_opSchurInv22 (Ring.mul_inverse_cancel _ hA₂₂) (Ring.mul_inverse_cancel _ hS)
  calc Ring.inverse A
      = Ring.inverse A * (A * B) := by rw [hAB, mul_one]
    _ = (Ring.inverse A * A) * B := (mul_assoc _ _ _).symm
    _ = B := by rw [Ring.inverse_mul_cancel A hA, one_mul]

/-- Banachiewicz `(0, 0)` block identity: when `A` and `A.blockEntry22` are invertible,
`A / A₁₁ = Ring.inverse (Ring.inverse A).blockEntry11`. -/
theorem opSchurComplement22_eq_ringInverse_blockEntry11
    {A : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)}
    (hA : IsUnit A) (hA₂₂ : IsUnit A.blockEntry22) :
    opSchurComplement22 A.blockEntry11 A.blockEntry12 A.blockEntry21
        (Ring.inverse A.blockEntry22) =
      Ring.inverse (Ring.inverse A).blockEntry11 := by
  have hS : IsUnit (opSchurComplement22 A.blockEntry11 A.blockEntry12 A.blockEntry21
      (Ring.inverse A.blockEntry22)) :=
    (isUnit_iff_isUnit_opSchurComplement22 hA₂₂).mp hA
  have h11 : (Ring.inverse A).blockEntry11 =
      Ring.inverse (opSchurComplement22 A.blockEntry11 A.blockEntry12 A.blockEntry21
        (Ring.inverse A.blockEntry22)) := by
    rw [ringInverse_eq_opSchurInv22 hA hA₂₂, opSchurInv22_def, blockEntry11_blockOp]
  rw [h11, ringInverse_ringInverse_of_isUnit hS]

/-- Banachiewicz dual Schur identity: when `A` and `A.blockEntry22` are invertible, the Schur
complement of `(Ring.inverse A).blockEntry11` in `Ring.inverse A` equals
`Ring.inverse A.blockEntry22`. -/
theorem opSchurComplement11_ringInverse_eq_ringInverse_blockEntry22
    {A : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)}
    (hA : IsUnit A) (hA₂₂ : IsUnit A.blockEntry22) :
    opSchurComplement11 (Ring.inverse (Ring.inverse A).blockEntry11)
        (Ring.inverse A).blockEntry12 (Ring.inverse A).blockEntry21
        (Ring.inverse A).blockEntry22 =
      Ring.inverse A.blockEntry22 := by
  set S := opSchurComplement22 A.blockEntry11 A.blockEntry12 A.blockEntry21
    (Ring.inverse A.blockEntry22)
  have hS : IsUnit S := (isUnit_iff_isUnit_opSchurComplement22 hA₂₂).mp hA
  have hS_eq : Ring.inverse (Ring.inverse A).blockEntry11 = S :=
    (opSchurComplement22_eq_ringInverse_blockEntry11 hA hA₂₂).symm
  rw [hS_eq, ringInverse_eq_opSchurInv22 hA hA₂₂, opSchurInv22_def,
    blockEntry12_blockOp, blockEntry21_blockOp, blockEntry22_blockOp, opSchurComplement11_def]
  have hSS : Ring.inverse S ∘L S = 1 := Ring.inverse_mul_cancel S hS
  ext y
  simp only [sub_apply, add_apply, comp_apply, neg_apply, map_neg, neg_neg]
  have hcancel : Ring.inverse S
      (S (Ring.inverse S (A.blockEntry12 (Ring.inverse A.blockEntry22 y)))) =
      Ring.inverse S (A.blockEntry12 (Ring.inverse A.blockEntry22 y)) :=
    DFunLike.congr_fun hSS _
  rw [hcancel, add_sub_cancel_right]

/-- Banachiewicz diagonal-block invertibility equivalence: if `A` is invertible, then
`A.blockEntry22` is invertible if and only if `(Ring.inverse A).blockEntry11` is invertible. -/
theorem isUnit_blockEntry22_iff_isUnit_ringInverse_blockEntry11
    {A : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)} (hA : IsUnit A) :
    IsUnit A.blockEntry22 ↔ IsUnit (Ring.inverse A).blockEntry11 := by
  constructor
  · intro hA₂₂
    have hS : IsUnit (opSchurComplement22 A.blockEntry11 A.blockEntry12 A.blockEntry21
        (Ring.inverse A.blockEntry22)) :=
      (isUnit_iff_isUnit_opSchurComplement22 hA₂₂).mp hA
    rw [ringInverse_eq_opSchurInv22 hA hA₂₂, opSchurInv22_def, blockEntry11_blockOp]
    exact isUnit_ringInverse_of_isUnit hS
  · intro hB₁₁
    set B := Ring.inverse A
    have hB : IsUnit B := isUnit_ringInverse_of_isUnit hA
    have hT : IsUnit (opSchurComplement11 (Ring.inverse B.blockEntry11) B.blockEntry12
        B.blockEntry21 B.blockEntry22) := by
      have hiff := isUnit_blockOp_iff_of_inverse11 B.blockEntry12 B.blockEntry21 B.blockEntry22
        (Ring.mul_inverse_cancel _ hB₁₁) (Ring.inverse_mul_cancel _ hB₁₁)
      rw [blockOp_blockEntries] at hiff
      exact hiff.mp hB
    set C := opSchurInv11 (Ring.inverse B.blockEntry11) B.blockEntry12 B.blockEntry21
      (Ring.inverse (opSchurComplement11 (Ring.inverse B.blockEntry11) B.blockEntry12
        B.blockEntry21 B.blockEntry22))
    have hBC : B * C = 1 := by
      rw [← blockOp_blockEntries B, mul_def]
      exact blockOp_comp_opSchurInv11 (Ring.mul_inverse_cancel _ hB₁₁)
        (Ring.mul_inverse_cancel _ hT)
    have hA_eq : A = C := by
      calc A = Ring.inverse B := (ringInverse_ringInverse_of_isUnit hA).symm
        _ = Ring.inverse B * (B * C) := by rw [hBC, mul_one]
        _ = (Ring.inverse B * B) * C := (mul_assoc _ _ _).symm
        _ = C := by rw [Ring.inverse_mul_cancel B hB, one_mul]
    rw [hA_eq]
    dsimp only [C]
    rw [opSchurInv11_def, blockEntry22_blockOp]
    exact isUnit_ringInverse_of_isUnit hT

end BlockShearRing

section SchurVariationalAndLoewner
variable {𝕜 H H₀ H₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]

/-- The Hilbert-space adjoint of `upperBlockShear X` is `lowerBlockShear (X†)`. -/
@[simp, grind =]
theorem adjoint_upperBlockShear (X : H₁ →L[𝕜] H₀) :
    (upperBlockShear X).toContinuousLinearMap† =
      (lowerBlockShear (X†)).toContinuousLinearMap := by
  rw [toContinuousLinearMap_upperBlockShear, toContinuousLinearMap_lowerBlockShear,
    adjoint_blockOp, adjoint_id, adjoint_id, map_zero]

/-- The Hilbert-space adjoint of `lowerBlockShear Y` is `upperBlockShear (Y†)`. -/
@[simp, grind =]
theorem adjoint_lowerBlockShear (Y : H₀ →L[𝕜] H₁) :
    (lowerBlockShear Y).toContinuousLinearMap† =
      (upperBlockShear (Y†)).toContinuousLinearMap := by
  rw [toContinuousLinearMap_lowerBlockShear, toContinuousLinearMap_upperBlockShear,
    adjoint_blockOp, adjoint_id, adjoint_id, map_zero]

/-- Two self-adjoint bounded operators on a Hilbert space over `𝕜` (`[RCLike 𝕜]`) with identical
real quadratic forms are equal, proved via Loewner order antisymmetry. -/
theorem eq_of_isSelfAdjoint_of_forall_re_inner_eq {T₁ T₂ : H →L[𝕜] H}
    (h₁ : IsSelfAdjoint T₁) (h₂ : IsSelfAdjoint T₂)
    (h : ∀ x : H, RCLike.re ⟪x, T₁ x⟫_𝕜 = RCLike.re ⟪x, T₂ x⟫_𝕜) : T₁ = T₂ := by
  have hle {A B : H →L[𝕜] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
      (hab : ∀ x : H, RCLike.re ⟪x, A x⟫_𝕜 ≤ RCLike.re ⟪x, B x⟫_𝕜) : A ≤ B := by
    refine le_def.mpr (isPositive_def'.mpr ⟨hB.sub hA, fun x ↦ ?_⟩)
    rw [reApplyInnerSelf, inner_re_symm, sub_apply, inner_sub_right, map_sub, sub_nonneg]
    exact hab x
  exact le_antisymm (hle h₁ h₂ fun x ↦ (h x).le) (hle h₂ h₁ fun x ↦ (h x).ge)

/-- Two self-adjoint bounded operators on a Hilbert space over `𝕜` (`[RCLike 𝕜]`) with identical
quadratic forms `x ↦ ⟪x, T x⟫_𝕜` are equal. -/
theorem eq_of_isSelfAdjoint_of_forall_inner_eq {T₁ T₂ : H →L[𝕜] H}
    (h₁ : IsSelfAdjoint T₁) (h₂ : IsSelfAdjoint T₂)
    (h : ∀ x : H, ⟪x, T₁ x⟫_𝕜 = ⟪x, T₂ x⟫_𝕜) : T₁ = T₂ :=
  eq_of_isSelfAdjoint_of_forall_re_inner_eq h₁ h₂ fun x ↦ congrArg RCLike.re (h x)

private lemma coe_re_inner_self_of_isSelfAdjoint {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) (x : H) :
    (RCLike.re ⟪x, T x⟫_𝕜 : 𝕜) = ⟪x, T x⟫_𝕜 := by
  have hsym : T.IsSymmetric := isSelfAdjoint_iff_isSymmetric.mp hT
  rw [inner_re_symm]
  exact (hsym.coe_re_inner_apply_self x).trans (by simpa using hsym x x)

omit [CompleteSpace H] in
/-- For a positive operator `0 ≤ Z`, `RCLike.re ⟪w, Z w⟫_𝕜 = 0` if and only if `Z w = 0`. -/
theorem re_inner_eq_zero_iff_of_nonneg {Z : H →L[𝕜] H} (hZ : 0 ≤ Z) (w : H) :
    RCLike.re ⟪w, Z w⟫_𝕜 = 0 ↔ Z w = 0 := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ by rw [hw, inner_zero_right, map_zero]⟩
  have hpos := nonneg_iff_isPositive.mp hZ
  set y : H := Z w
  have hwy : RCLike.re ⟪w, Z y⟫_𝕜 = ‖y‖ ^ 2 := by
    rw [← hpos.inner_left_eq_inner_right w y, inner_self_eq_norm_sq]
  have hquad (t : ℝ) : 0 ≤ 2 * t * ‖y‖ ^ 2 + t ^ 2 * RCLike.re ⟪y, Z y⟫_𝕜 := by
    have ht := hpos.re_inner_nonneg_right (w + (t : 𝕜) • y)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_ofReal, RCLike.re_ofReal_mul, hwy] at ht
    rw [inner_self_eq_norm_sq, hw] at ht
    linarith
  set a : ℝ := RCLike.re ⟪y, Z y⟫_𝕜
  have ha : 0 ≤ a := hpos.re_inner_nonneg_right y
  have hapos : 0 < a + 1 := by linarith
  have hspec := hquad (-(‖y‖ ^ 2) / (a + 1))
  have halg : 2 * (-(‖y‖ ^ 2) / (a + 1)) * ‖y‖ ^ 2 + (-(‖y‖ ^ 2) / (a + 1)) ^ 2 * a =
      -((‖y‖ ^ 2) ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
    field_simp [hapos.ne']
    ring
  rw [halg] at hspec
  have hsq : 0 < (a + 1) ^ 2 := sq_pos_of_pos hapos
  have hmul := mul_nonneg hspec hsq.le
  rw [div_mul_cancel₀ _ hsq.ne'] at hmul
  have hy2 : ‖y‖ ^ 2 = 0 := by nlinarith [sq_nonneg (‖y‖ ^ 2)]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy2)

/-- For a positive operator `0 ≤ Z`, `⟪w, Z w⟫_𝕜 = 0` if and only if `Z w = 0`. -/
theorem inner_eq_zero_iff_of_nonneg {Z : H →L[𝕜] H} (hZ : 0 ≤ Z) (w : H) :
    ⟪w, Z w⟫_𝕜 = 0 ↔ Z w = 0 := by
  have hsa := (nonneg_iff_isPositive.mp hZ).isSelfAdjoint
  rw [← coe_re_inner_self_of_isSelfAdjoint hsa w, RCLike.ofReal_eq_zero]
  exact re_inner_eq_zero_iff_of_nonneg hZ w

omit [CompleteSpace H] in
/-- Loewner kernel anti-monotonicity: if `0 ≤ X` and `X ≤ Y`, then `ker Y ≤ ker X`. -/
theorem ker_le_ker_of_nonneg_of_le {X Y : H →L[𝕜] H} (hX : 0 ≤ X) (hXY : X ≤ Y) :
    LinearMap.ker Y.toLinearMap ≤ LinearMap.ker X.toLinearMap := by
  intro v hv
  rw [LinearMap.mem_ker, coe_coe] at hv ⊢
  have hle : RCLike.re ⟪v, X v⟫_𝕜 ≤ RCLike.re ⟪v, Y v⟫_𝕜 := re_inner_right_le_of_le hXY v
  rw [hv, inner_zero_right, map_zero] at hle
  have h0 : RCLike.re ⟪v, X v⟫_𝕜 = 0 :=
    le_antisymm hle ((nonneg_iff_isPositive.mp hX).re_inner_nonneg_right v)
  exact (re_inner_eq_zero_iff_of_nonneg hX v).mp h0

/-- Infinite-dimensional positive invertible Loewner inversion: if `0 ≤ X`, `X ≤ Y`, and
`IsUnit X`, then `IsUnit Y` and `Ring.inverse Y ≤ Ring.inverse X`. -/
theorem isUnit_and_ringInverse_le_of_nonneg_of_le {X Y : H →L[𝕜] H}
    (hX : 0 ≤ X) (hXY : X ≤ Y) (hXu : IsUnit X) :
    IsUnit Y ∧ Ring.inverse Y ≤ Ring.inverse X := by
  have hXsp : IsStrictlyPositive X := IsStrictlyPositive.iff_of_unital.mpr ⟨hX, hXu⟩
  obtain ⟨_, c, hc, hXcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hXsp
  have hY0 : 0 ≤ Y := hX.trans hXY
  have hYsa : IsSelfAdjoint Y := (nonneg_iff_isPositive.mp hY0).isSelfAdjoint
  have hYsp : IsStrictlyPositive Y := isStrictlyPositive_iff_exists_coercive.mpr
    ⟨hYsa, c, hc, fun x ↦ (hXcoer x).trans (re_inner_right_le_of_le hXY x)⟩
  have hYu : IsUnit Y := hYsp.isUnit
  refine ⟨hYu, ?_⟩
  set X_inv := Ring.inverse X
  set Y_inv := Ring.inverse Y
  have hXinv_pos : X_inv.IsPositive :=
    nonneg_iff_isPositive.mp (ContinuousLinearMap.IsStrictlyPositive.ringInverse hXsp).nonneg
  have hYinv_sa : IsSelfAdjoint Y_inv :=
    (nonneg_iff_isPositive.mp
      (ContinuousLinearMap.IsStrictlyPositive.ringInverse hYsp).nonneg).isSelfAdjoint
  have hXsa : IsSelfAdjoint X := (nonneg_iff_isPositive.mp hX).isSelfAdjoint
  set P : H →L[𝕜] H := 1 - X ∘L Y_inv
  have hPadj : P† = 1 - Y_inv ∘L X := by
    change star (1 - X ∘L Y_inv) = 1 - Y_inv ∘L X
    rw [star_sub, star_one, ← mul_def, star_mul, hYinv_sa.star_eq, hXsa.star_eq, mul_def]
  have hident : X_inv - Y_inv = P† ∘L X_inv ∘L P + Y_inv† ∘L (Y - X) ∘L Y_inv := by
    have hXP : X_inv ∘L P = X_inv - Y_inv := by
      ext z
      have h1 := DFunLike.congr_fun (Ring.inverse_mul_cancel X hXu) (Y_inv z)
      simp only [P, comp_apply, sub_apply, one_apply_eq_self, map_sub]
      have h2 : X_inv (X (Y_inv z)) = Y_inv z := by
        simpa only [X_inv, mul_apply_eq_comp, comp_apply, one_apply_eq_self] using h1
      rw [h2]
    have hYY : Y_inv ∘L Y = 1 := Ring.inverse_mul_cancel Y hYu
    have hXX : X ∘L X_inv = 1 := Ring.mul_inverse_cancel X hXu
    rw [← comp_assoc (P†) X_inv P, hPadj, hYinv_sa.adjoint_eq]
    ext z
    have hXPz := DFunLike.congr_fun hXP z
    have hXz := DFunLike.congr_fun hXX z
    have hYz := DFunLike.congr_fun hYY (Y_inv z)
    simp only [sub_apply, add_apply, comp_apply, one_apply_eq_self, map_sub] at hXPz ⊢
    simp only [X_inv, Y_inv, comp_apply, one_apply_eq_self] at hXz hYz
    have hXPz' : X_inv (P z) = X_inv z - Y_inv z := hXPz
    rw [hXPz', map_sub, hXz, map_sub, hYz]
    abel
  rw [le_def, hident]
  exact (hXinv_pos.adjoint_conj P).add ((le_def.mp hXY).adjoint_conj Y_inv)

/-! #### Classical Schur Complement -/

/-- Self-adjointness of the classical Schur complement `A / A₁₁` when `A` is self-adjoint,
`A.blockEntry22` is invertible, and `0 ≤ A.blockEntry22`. -/
theorem isSelfAdjoint_opSchurComplement22
    {A : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)}
    (hAsa : IsSelfAdjoint A) (hA₂₂_unit : IsUnit A.blockEntry22)
    (hA₂₂_nonneg : 0 ≤ A.blockEntry22) :
    IsSelfAdjoint (opSchurComplement22 A.blockEntry11 A.blockEntry12 A.blockEntry21
      (Ring.inverse A.blockEntry22)) := by
  have hblk : IsSelfAdjoint (blockOp A.blockEntry11 A.blockEntry12 A.blockEntry21 A.blockEntry22) :=
    by rwa [blockOp_blockEntries]
  obtain ⟨h00, _, h01⟩ := isSelfAdjoint_blockOp_iff.mp hblk
  have hsp : IsStrictlyPositive A.blockEntry22 :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨hA₂₂_nonneg, hA₂₂_unit⟩
  have hinv_sa : IsSelfAdjoint (Ring.inverse A.blockEntry22) :=
    (nonneg_iff_isPositive.mp
      (ContinuousLinearMap.IsStrictlyPositive.ringInverse hsp).nonneg).isSelfAdjoint
  rw [isSelfAdjoint_iff', adjoint_opSchurComplement22, h00.adjoint_eq, hinv_sa.adjoint_eq,
    h01, adjoint_adjoint]

/-- Quadratic-form completion of the square for a self-adjoint `2 × 2` block operator `A` with
invertible `(2, 2)` block. -/
theorem inner_apply_toLp_eq_opSchurComplement22_add
    {A : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)}
    (hAsa : IsSelfAdjoint A) (hA₂₂_unit : IsUnit A.blockEntry22)
    (hA₂₂_nonneg : 0 ≤ A.blockEntry22) (x : H₀) (y : H₁) :
    ⟪WithLp.toLp 2 (x, y), A (WithLp.toLp 2 (x, y))⟫_𝕜 =
      ⟪x, opSchurComplement22 A.blockEntry11 A.blockEntry12 A.blockEntry21
          (Ring.inverse A.blockEntry22) x⟫_𝕜 +
        ⟪Ring.inverse A.blockEntry22 (A.blockEntry21 x) + y,
          A.blockEntry22 (Ring.inverse A.blockEntry22 (A.blockEntry21 x) + y)⟫_𝕜 := by
  have hblk : IsSelfAdjoint (blockOp A.blockEntry11 A.blockEntry12 A.blockEntry21 A.blockEntry22) :=
    by rwa [blockOp_blockEntries]
  obtain ⟨_, _, h01⟩ := isSelfAdjoint_blockOp_iff.mp hblk
  have hsp : IsStrictlyPositive A.blockEntry22 :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨hA₂₂_nonneg, hA₂₂_unit⟩
  have hinv_sa : IsSelfAdjoint (Ring.inverse A.blockEntry22) :=
    (nonneg_iff_isPositive.mp
      (ContinuousLinearMap.IsStrictlyPositive.ringInverse hsp).nonneg).isSelfAdjoint
  have hadj_shear : (A.blockEntry12 ∘L Ring.inverse A.blockEntry22)† =
      Ring.inverse A.blockEntry22 ∘L A.blockEntry21 := by
    rw [adjoint_comp, hinv_sa.adjoint_eq, h01, adjoint_adjoint]
  conv_lhs => rw [eq_aitken_udl_of_isUnit_blockEntry22 hA₂₂_unit]
  rw [comp_apply, comp_apply, ← adjoint_inner_left, adjoint_upperBlockShear, hadj_shear]
  simp [lowerBlockShear_apply]

/-- Classical Schur complement minimization principle in the `RCLike` order (`ComplexOrder`). -/
theorem isLeast_inner_opSchurComplement22
    {A : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)}
    (hAsa : IsSelfAdjoint A) (hA₂₂_unit : IsUnit A.blockEntry22)
    (hA₂₂_nonneg : 0 ≤ A.blockEntry22) (x : H₀) :
    IsLeast (Set.range fun y : H₁ ↦ ⟪WithLp.toLp 2 (x, y), A (WithLp.toLp 2 (x, y))⟫_𝕜)
      ⟪x, opSchurComplement22 A.blockEntry11 A.blockEntry12 A.blockEntry21
        (Ring.inverse A.blockEntry22) x⟫_𝕜 := by
  refine ⟨⟨-Ring.inverse A.blockEntry22 (A.blockEntry21 x), ?_⟩, ?_⟩
  · dsimp only
    rw [inner_apply_toLp_eq_opSchurComplement22_add hAsa hA₂₂_unit hA₂₂_nonneg]
    simp
  · rintro _ ⟨y, rfl⟩
    dsimp only
    rw [inner_apply_toLp_eq_opSchurComplement22_add hAsa hA₂₂_unit hA₂₂_nonneg]
    exact le_add_of_nonneg_right ((nonneg_iff_isPositive.mp hA₂₂_nonneg).inner_nonneg_right _)

/-- Classical Schur complement minimization principle for the real quadratic form `RCLike.re`. -/
theorem isLeast_re_inner_opSchurComplement22
    {A : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)}
    (hAsa : IsSelfAdjoint A) (hA₂₂_unit : IsUnit A.blockEntry22)
    (hA₂₂_nonneg : 0 ≤ A.blockEntry22) (x : H₀) :
    IsLeast (Set.range fun y : H₁ ↦ RCLike.re ⟪WithLp.toLp 2 (x, y), A (WithLp.toLp 2 (x, y))⟫_𝕜)
      (RCLike.re ⟪x, opSchurComplement22 A.blockEntry11 A.blockEntry12 A.blockEntry21
        (Ring.inverse A.blockEntry22) x⟫_𝕜) := by
  refine ⟨⟨-Ring.inverse A.blockEntry22 (A.blockEntry21 x), ?_⟩, ?_⟩
  · dsimp only
    rw [inner_apply_toLp_eq_opSchurComplement22_add hAsa hA₂₂_unit hA₂₂_nonneg]
    simp
  · rintro _ ⟨y, rfl⟩
    dsimp only
    rw [inner_apply_toLp_eq_opSchurComplement22_add hAsa hA₂₂_unit hA₂₂_nonneg, map_add]
    exact le_add_of_nonneg_right ((nonneg_iff_isPositive.mp hA₂₂_nonneg).re_inner_nonneg_right _)

/-- Uniqueness of the classical Schur-complement minimizer
`y = -Ring.inverse A.blockEntry22 (A.blockEntry21 x)`. -/
theorem inner_apply_toLp_eq_opSchurComplement22_iff
    {A : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)}
    (hAsa : IsSelfAdjoint A) (hA₂₂_unit : IsUnit A.blockEntry22)
    (hA₂₂_nonneg : 0 ≤ A.blockEntry22) (x : H₀) (y : H₁) :
    ⟪WithLp.toLp 2 (x, y), A (WithLp.toLp 2 (x, y))⟫_𝕜 =
      ⟪x, opSchurComplement22 A.blockEntry11 A.blockEntry12 A.blockEntry21
        (Ring.inverse A.blockEntry22) x⟫_𝕜 ↔
      y = -Ring.inverse A.blockEntry22 (A.blockEntry21 x) := by
  rw [inner_apply_toLp_eq_opSchurComplement22_add hAsa hA₂₂_unit hA₂₂_nonneg, add_eq_left,
    inner_eq_zero_iff_of_nonneg hA₂₂_nonneg]
  constructor
  · intro h0
    have hz : Ring.inverse A.blockEntry22 (A.blockEntry21 x) + y = 0 := by
      simpa only [mul_apply_eq_comp, comp_apply, h0, map_zero, one_apply_eq_self] using
        (DFunLike.congr_fun (Ring.inverse_mul_cancel A.blockEntry22 hA₂₂_unit)
          (Ring.inverse A.blockEntry22 (A.blockEntry21 x) + y)).symm
    exact eq_neg_of_add_eq_zero_right hz
  · rintro rfl
    simp only [add_neg_cancel, map_zero]

/-- Real-part uniqueness of the classical Schur-complement minimizer
`y = -Ring.inverse A.blockEntry22 (A.blockEntry21 x)`. -/
theorem re_inner_apply_toLp_eq_opSchurComplement22_iff
    {A : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)}
    (hAsa : IsSelfAdjoint A) (hA₂₂_unit : IsUnit A.blockEntry22)
    (hA₂₂_nonneg : 0 ≤ A.blockEntry22) (x : H₀) (y : H₁) :
    RCLike.re ⟪WithLp.toLp 2 (x, y), A (WithLp.toLp 2 (x, y))⟫_𝕜 =
      RCLike.re ⟪x, opSchurComplement22 A.blockEntry11 A.blockEntry12 A.blockEntry21
        (Ring.inverse A.blockEntry22) x⟫_𝕜 ↔
      y = -Ring.inverse A.blockEntry22 (A.blockEntry21 x) := by
  have hSsa := isSelfAdjoint_opSchurComplement22 hAsa hA₂₂_unit hA₂₂_nonneg
  rw [← RCLike.ofReal_inj (K := 𝕜), coe_re_inner_self_of_isSelfAdjoint hAsa,
    coe_re_inner_self_of_isSelfAdjoint hSsa]
  exact inner_apply_toLp_eq_opSchurComplement22_iff hAsa hA₂₂_unit hA₂₂_nonneg x y

/-- The classical Schur complement `A / A₁₁` is the unique self-adjoint operator on `H₀`
satisfying the constrained minimization principle. -/
theorem existsUnique_isSelfAdjoint_isLeast_opSchurComplement22
    {A : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)}
    (hAsa : IsSelfAdjoint A) (hA₂₂_unit : IsUnit A.blockEntry22)
    (hA₂₂_nonneg : 0 ≤ A.blockEntry22) :
    ∃! T : H₀ →L[𝕜] H₀, IsSelfAdjoint T ∧
      ∀ x : H₀, IsLeast (Set.range fun y : H₁ ↦ ⟪WithLp.toLp 2 (x, y), A (WithLp.toLp 2 (x, y))⟫_𝕜)
        ⟪x, T x⟫_𝕜 := by
  set S := opSchurComplement22 A.blockEntry11 A.blockEntry12 A.blockEntry21
    (Ring.inverse A.blockEntry22)
  have hSsa := isSelfAdjoint_opSchurComplement22 hAsa hA₂₂_unit hA₂₂_nonneg
  refine ⟨S, ⟨hSsa, isLeast_inner_opSchurComplement22 hAsa hA₂₂_unit hA₂₂_nonneg⟩, ?_⟩
  rintro T ⟨hTsa, hTmin⟩
  exact eq_of_isSelfAdjoint_of_forall_inner_eq hTsa hSsa fun x ↦
    (hTmin x).unique (isLeast_inner_opSchurComplement22 hAsa hA₂₂_unit hA₂₂_nonneg x)

/-- Loewner upper bound `A / A₁₁ ≤ A₀₀` for the classical Schur complement. -/
theorem opSchurComplement22_le_blockEntry11
    {A : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)}
    (hAsa : IsSelfAdjoint A) (hA₂₂_unit : IsUnit A.blockEntry22)
    (hA₂₂_nonneg : 0 ≤ A.blockEntry22) :
    opSchurComplement22 A.blockEntry11 A.blockEntry12 A.blockEntry21
      (Ring.inverse A.blockEntry22) ≤ A.blockEntry11 := by
  have hblk : IsSelfAdjoint (blockOp A.blockEntry11 A.blockEntry12 A.blockEntry21 A.blockEntry22) :=
    by rwa [blockOp_blockEntries]
  have h00sa := (isSelfAdjoint_blockOp_iff.mp hblk).1
  have hSsa := isSelfAdjoint_opSchurComplement22 hAsa hA₂₂_unit hA₂₂_nonneg
  refine le_def.mpr (isPositive_def'.mpr ⟨h00sa.sub hSsa, fun x ↦ ?_⟩)
  rw [reApplyInnerSelf, inner_re_symm, sub_apply, inner_sub_right, map_sub, sub_nonneg]
  have hmin : RCLike.re ⟪x, opSchurComplement22 A.blockEntry11 A.blockEntry12 A.blockEntry21
      (Ring.inverse A.blockEntry22) x⟫_𝕜 ≤
      RCLike.re ⟪WithLp.toLp 2 (x, (0 : H₁)), A (WithLp.toLp 2 (x, 0))⟫_𝕜 :=
    (isLeast_re_inner_opSchurComplement22 hAsa hA₂₂_unit hA₂₂_nonneg x).2 ⟨0, rfl⟩
  have h0 : ⟪WithLp.toLp 2 (x, (0 : H₁)), A (WithLp.toLp 2 (x, 0))⟫_𝕜 =
      ⟪x, A.blockEntry11 x⟫_𝕜 := by
    conv_lhs => rw [← blockOp_blockEntries A]
    simp
  rwa [h0] at hmin

/-! ### Section 2: Block Positivity Kernel & Range -/

/-- For a positive `2 × 2` block operator `0 ≤ A` on `WithLp 2 (H₀ × H₁)`, `ker A₁₁ ≤ ker A₀₁`. -/
theorem ker_blockEntry22_le_ker_blockEntry12_of_nonneg
    {A : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)} (hA : 0 ≤ A) :
    LinearMap.ker A.blockEntry22.toLinearMap ≤ LinearMap.ker A.blockEntry12.toLinearMap := by
  have hAsa : IsSelfAdjoint (blockOp A.blockEntry11 A.blockEntry12 A.blockEntry21 A.blockEntry22) :=
    by rw [blockOp_blockEntries]; exact (nonneg_iff_isPositive.mp hA).isSelfAdjoint
  obtain ⟨_, _, h01⟩ := isSelfAdjoint_blockOp_iff.mp hAsa
  have hblk : 0 ≤ blockOp A.blockEntry11 (A.blockEntry21†) A.blockEntry21 A.blockEntry22 := by
    rw [← h01, blockOp_blockEntries]; exact hA
  have h00 : 0 ≤ A.blockEntry11 := nonneg_left_of_blockOp_nonneg hblk
  have h22 : 0 ≤ A.blockEntry22 := nonneg_right_of_blockOp_nonneg hblk
  have hsq := (blockOp_nonneg_iff_norm_inner_sq_le h00 h22 A.blockEntry21).mp hblk
  intro y hy
  rw [LinearMap.mem_ker, coe_coe] at hy ⊢
  have hnorm := hsq (A.blockEntry12 y) y
  rw [hy, inner_zero_left, map_zero, mul_zero, ← adjoint_inner_right, ← h01,
    inner_self_eq_norm_sq_to_K] at hnorm
  have h0 : ‖(‖A.blockEntry12 y‖ : 𝕜) ^ 2‖ = 0 := by
    nlinarith [sq_nonneg ‖(‖A.blockEntry12 y‖ : 𝕜) ^ 2‖, norm_nonneg ((‖A.blockEntry12 y‖ : 𝕜) ^ 2)]
  have h1 : ‖A.blockEntry12 y‖ = 0 := by
    rw [norm_pow, RCLike.norm_ofReal, abs_norm, sq_eq_zero_iff] at h0
    exact h0
  exact norm_eq_zero.mp h1

/-- For a positive `2 × 2` block operator `0 ≤ A` on `WithLp 2 (H₀ × H₁)`,
`closure (range A₁₀) ≤ closure (range A₁₁)`. -/
theorem topologicalClosure_range_blockEntry21_le_of_nonneg
    {A : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)} (hA : 0 ≤ A) :
    (LinearMap.range A.blockEntry21.toLinearMap).topologicalClosure ≤
      (LinearMap.range A.blockEntry22.toLinearMap).topologicalClosure := by
  have hAsa : IsSelfAdjoint (blockOp A.blockEntry11 A.blockEntry12 A.blockEntry21 A.blockEntry22) :=
    by rw [blockOp_blockEntries]; exact (nonneg_iff_isPositive.mp hA).isSelfAdjoint
  obtain ⟨_, h22sa, h01⟩ := isSelfAdjoint_blockOp_iff.mp hAsa
  rw [← Submodule.orthogonal_orthogonal_eq_closure, ← Submodule.orthogonal_orthogonal_eq_closure,
    A.blockEntry21.orthogonal_range, A.blockEntry22.orthogonal_range, ← h01, h22sa.adjoint_eq]
  exact Submodule.orthogonal_le (ker_blockEntry22_le_ker_blockEntry12_of_nonneg hA)

end SchurVariationalAndLoewner

section BlockPositivityFiniteDim
variable {𝕜 H₀ H₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [FiniteDimensional 𝕜 H₁]

/-- When `H₁` is finite-dimensional and `0 ≤ A`, `range A₁₀ ≤ range A₁₁`. -/
theorem range_blockEntry21_le_range_blockEntry22_of_nonneg
    {A : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)} (hA : 0 ≤ A) :
    LinearMap.range A.blockEntry21.toLinearMap ≤ LinearMap.range A.blockEntry22.toLinearMap := by
  have := FiniteDimensional.completeSpace 𝕜 H₁
  have hcl := topologicalClosure_range_blockEntry21_le_of_nonneg hA
  rwa [(Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq,
    (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq] at hcl

end BlockPositivityFiniteDim

/-! ### Section 3: Finite-Dimensional Moore–Penrose, Unified Variational Framework & GSC -/

section FiniteDimMoorePenrose
variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [FiniteDimensional 𝕜 K]

omit [FiniteDimensional 𝕜 H] in
private lemma isClosed_range_fd (X : H →L[𝕜] K) :
    IsClosed (LinearMap.range X.toLinearMap : Set K) :=
  Submodule.isClosed_of_finiteDimensional _

/-- Finite-dimensional Moore–Penrose pseudoinverse, defined via
`ContinuousLinearMap.moorePenrose` using finite-dimensional closedness of the range. -/
def pinv (X : H →L[𝕜] K) : K →L[𝕜] H :=
  have := FiniteDimensional.completeSpace 𝕜 H
  have := FiniteDimensional.completeSpace 𝕜 K
  X.moorePenrose (Submodule.isClosed_of_finiteDimensional _)

/-- Definitional characterization of `pinv` via `ContinuousLinearMap.moorePenrose`. -/
theorem pinv_def (X : H →L[𝕜] K) :
    pinv X =
      have := FiniteDimensional.completeSpace 𝕜 H
      have := FiniteDimensional.completeSpace 𝕜 K
      X.moorePenrose (Submodule.isClosed_of_finiteDimensional _) := by rfl

@[simp, grind =]
theorem pinv_zero : pinv (0 : H →L[𝕜] K) = 0 := by
  have := FiniteDimensional.completeSpace 𝕜 H
  have := FiniteDimensional.completeSpace 𝕜 K
  rw [pinv_def]
  exact ((eq_moorePenrose_iff_isMoorePenroseInverse 0 (isClosed_range_fd 0) 0).mp
    LinearMap.isMoorePenroseInverse_zero).symm

@[simp, grind =]
theorem pinv_one : pinv (1 : H →L[𝕜] H) = 1 := by
  have := FiniteDimensional.completeSpace 𝕜 H
  rw [pinv_def]
  exact ((eq_moorePenrose_iff_isMoorePenroseInverse 1 (isClosed_range_fd 1) 1).mp
    (LinearMap.IsMoorePenroseInverse.of_comp_eq_id rfl rfl)).symm

/-- `pinv X` satisfies the four Penrose equations in `LinearMap.IsMoorePenroseInverse`. -/
theorem isMoorePenroseInverse_pinv (X : H →L[𝕜] K) :
    LinearMap.IsMoorePenroseInverse (X : H →ₗ[𝕜] K) (pinv X : K →ₗ[𝕜] H) := by
  have := FiniteDimensional.completeSpace 𝕜 H
  have := FiniteDimensional.completeSpace 𝕜 K
  exact X.isMoorePenroseInverse_moorePenrose (isClosed_range_fd X)

/-- Uniqueness characterization of `pinv X` by the four Penrose equations. -/
theorem eq_pinv_iff_isMoorePenroseInverse (X : H →L[𝕜] K) (B : K →L[𝕜] H) :
    LinearMap.IsMoorePenroseInverse (X : H →ₗ[𝕜] K) (B : K →ₗ[𝕜] H) ↔ B = pinv X := by
  have := FiniteDimensional.completeSpace 𝕜 H
  have := FiniteDimensional.completeSpace 𝕜 K
  exact X.eq_moorePenrose_iff_isMoorePenroseInverse (isClosed_range_fd X) B

@[simp, grind =]
theorem comp_pinv_comp (X : H →L[𝕜] K) : X ∘L pinv X ∘L X = X :=
  coe_injective (isMoorePenroseInverse_pinv X).comp_comp_self

@[grind =]
theorem pinv_comp_pinv (X : H →L[𝕜] K) : pinv X ∘L X ∘L pinv X = pinv X :=
  coe_injective (isMoorePenroseInverse_pinv X).comp_comp_self'

@[simp]
theorem range_pinv (X : H →L[𝕜] K) :
    LinearMap.range (pinv X).toLinearMap = (LinearMap.ker X.toLinearMap)ᗮ := by
  have := FiniteDimensional.completeSpace 𝕜 H
  have := FiniteDimensional.completeSpace 𝕜 K
  rw [pinv_def]
  exact X.range_moorePenrose (isClosed_range_fd X)

@[simp]
theorem ker_pinv (X : H →L[𝕜] K) :
    LinearMap.ker (pinv X).toLinearMap = (LinearMap.range X.toLinearMap)ᗮ := by
  have := FiniteDimensional.completeSpace 𝕜 H
  have := FiniteDimensional.completeSpace 𝕜 K
  rw [pinv_def]
  exact X.ker_moorePenrose (isClosed_range_fd X)

/-- Adjoint equivariance of the Moore–Penrose pseudoinverse: `pinv (X†) = (pinv X)†`. -/
@[simp, grind =]
theorem pinv_adjoint (X : H →L[𝕜] K) [CompleteSpace H] [CompleteSpace K] :
    pinv (X†) = (pinv X)† := by
  rw [pinv_def, pinv_def, X.moorePenrose_adjoint (isClosed_range_fd X)]

/-- Self-adjointness is preserved by the finite-dimensional Moore–Penrose pseudoinverse. -/
theorem isSelfAdjoint_pinv_of_isSelfAdjoint {X : H →L[𝕜] H} [CompleteSpace H]
    (hX : IsSelfAdjoint X) : IsSelfAdjoint (pinv X) := by
  rw [isSelfAdjoint_iff', ← pinv_adjoint, hX.adjoint_eq]

/-- `X ∘L pinv X` is the orthogonal projection onto `range X`. -/
@[simp, grind =]
theorem comp_pinv_eq_starProjection_range (X : H →L[𝕜] K) :
    X ∘L pinv X = (LinearMap.range X.toLinearMap).starProjection := by
  have := FiniteDimensional.completeSpace 𝕜 H
  have := FiniteDimensional.completeSpace 𝕜 K
  rw [pinv_def]
  exact X.comp_moorePenrose_eq_starProjection_range (isClosed_range_fd X)

/-- `1 - X ∘L pinv X` is the orthogonal projection onto `ker (X†)`. -/
@[grind =]
theorem one_sub_comp_pinv_eq_starProjection_ker_adjoint (X : H →L[𝕜] K)
    [CompleteSpace H] [CompleteSpace K] :
    1 - X ∘L pinv X = (LinearMap.ker (X†).toLinearMap).starProjection := by
  rw [comp_pinv_eq_starProjection_range, ← Submodule.starProjection_orthogonal']
  congr 1
  exact X.orthogonal_range

/-- `pinv X ∘L X` is the orthogonal projection onto `range (X†)`. -/
@[simp, grind =]
theorem pinv_comp_eq_starProjection_range_adjoint (X : H →L[𝕜] K)
    [CompleteSpace H] [CompleteSpace K] :
    pinv X ∘L X = (LinearMap.range (X†).toLinearMap).starProjection := by
  rw [pinv_def, X.moorePenrose_comp_eq_starProjection_ker_orthogonal (isClosed_range_fd X)]
  congr 1
  exact (X.range_adjoint_eq_orthogonal_ker_of_isClosed_range (isClosed_range_fd X)).symm

/-- `1 - pinv X ∘L X` is the orthogonal projection onto `ker X`. -/
@[simp, grind =]
theorem one_sub_pinv_comp_eq_starProjection_ker (X : H →L[𝕜] K) :
    1 - pinv X ∘L X = (LinearMap.ker X.toLinearMap).starProjection := by
  have := FiniteDimensional.completeSpace 𝕜 H
  have := FiniteDimensional.completeSpace 𝕜 K
  rw [pinv_def, X.moorePenrose_comp_eq_starProjection_ker_orthogonal (isClosed_range_fd X),
    Submodule.starProjection_orthogonal', sub_sub_cancel]

/-- For self-adjoint `X`, `pinv X ∘L X = X ∘L pinv X`. -/
theorem pinv_comp_eq_comp_pinv_of_isSelfAdjoint {X : H →L[𝕜] H} [CompleteSpace H]
    (hX : IsSelfAdjoint X) : pinv X ∘L X = X ∘L pinv X := by
  rw [pinv_comp_eq_starProjection_range_adjoint, comp_pinv_eq_starProjection_range, hX.adjoint_eq]

/-- If `X` is a unit, then `Ring.inverse X = pinv X`. -/
theorem ringInverse_eq_pinv_of_isUnit {X : H →L[𝕜] H} (hX : IsUnit X) :
    Ring.inverse X = pinv X := by
  refine (eq_pinv_iff_isMoorePenroseInverse X (Ring.inverse X)).mp ?_
  exact LinearMap.IsMoorePenroseInverse.of_comp_eq_id
    (congrArg toLinearMap (Ring.inverse_mul_cancel X hX))
    (congrArg toLinearMap (Ring.mul_inverse_cancel X hX))

/-- For a continuous linear equivalence `e`, `(e.symm : K →L[𝕜] H) = pinv (e : H →L[𝕜] K)`. -/
theorem coe_symm_eq_pinv (e : H ≃L[𝕜] K) :
    (e.symm : K →L[𝕜] H) = pinv (e : H →L[𝕜] K) := by
  refine (eq_pinv_iff_isMoorePenroseInverse (e : H →L[𝕜] K) (e.symm : K →L[𝕜] H)).mp ?_
  exact e.toLinearEquiv.isMoorePenroseInverse

/-- Involution property of the Moore–Penrose pseudoinverse: `pinv (pinv X) = X`. -/
@[simp, grind =]
theorem pinv_pinv (X : H →L[𝕜] K) : pinv (pinv X) = X := by
  have := FiniteDimensional.completeSpace 𝕜 H
  have := FiniteDimensional.completeSpace 𝕜 K
  simpa only [pinv_def] using X.moorePenrose_moorePenrose (isClosed_range_fd X)

/-- Preimage membership criterion via pseudoinverse: `Z v = -Z z₀` iff `v` decomposes as
`-(pinv Z (Z z₀)) + v₁` for some `v₁ ∈ ker Z`. -/
private lemma apply_eq_neg_apply_iff_exists_mem_ker (Z : K →L[𝕜] K) (z₀ v : K) :
    Z v = -Z z₀ ↔ ∃ v₁ ∈ LinearMap.ker Z.toLinearMap, v = -(pinv Z (Z z₀)) + v₁ := by
  constructor
  · intro hv
    refine ⟨v + pinv Z (Z z₀), ?_, by abel⟩
    rw [LinearMap.mem_ker, coe_coe, map_add, hv, ← comp_apply, ← comp_apply, comp_assoc,
      comp_pinv_comp, neg_add_cancel]
  · rintro ⟨v₁, hv₁, rfl⟩
    rw [LinearMap.mem_ker, coe_coe] at hv₁
    rw [map_add, hv₁, add_zero, map_neg, ← comp_apply, ← comp_apply, comp_assoc, comp_pinv_comp]

end FiniteDimMoorePenrose

/-! #### Unified Variational Framework & Generalized Schur Complement -/

section UnifiedVariational
variable {𝕜 H₀ H₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [FiniteDimensional 𝕜 H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [FiniteDimensional 𝕜 H₁]

omit [FiniteDimensional 𝕜 H₀] in
/-- Exact solution set of the constrained linear equation `X (toLp 2 (u, v)) = toLp 2 (w, 0)`
under the UDL factorization `X = upperBlockShear Y† ∘L blockOp W 0 0 Z ∘L lowerBlockShear Y`. -/
theorem apply_toLp_eq_toLp_zero_iff_of_udl [CompleteSpace H₀] [CompleteSpace H₁]
    {X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)}
    {W : H₀ →L[𝕜] H₀} {Y : H₀ →L[𝕜] H₁} {Z : H₁ →L[𝕜] H₁}
    (hX : X = (upperBlockShear (Y†)).toContinuousLinearMap ∘L
      blockOp W 0 0 Z ∘L (lowerBlockShear Y).toContinuousLinearMap)
    (u w : H₀) (v : H₁) :
    X (WithLp.toLp 2 (u, v)) = WithLp.toLp 2 (w, 0) ↔
      w = W u ∧ ∃ v₁ ∈ LinearMap.ker Z.toLinearMap, v = -(pinv Z ∘L Z ∘L Y) u + v₁ := by
  have heq : X (WithLp.toLp 2 (u, v)) = WithLp.toLp 2 (w, 0) ↔
      blockOp W 0 0 Z ((lowerBlockShear Y) (WithLp.toLp 2 (u, v))) =
        (upperBlockShear (-(Y†))) (WithLp.toLp 2 (w, 0)) := by
    rw [hX, comp_apply, comp_apply]
    constructor
    · intro h
      have h' := congrArg (upperBlockShear (-(Y†))) h
      rw [← upperBlockShear_symm] at h'
      change (upperBlockShear (Y†)).symm ((upperBlockShear (Y†)) _) = _ at h'
      rwa [ContinuousLinearEquiv.symm_apply_apply] at h'
    · intro h
      have h' := congrArg (upperBlockShear (Y†)) h
      rw [← upperBlockShear_symm] at h'
      change (upperBlockShear (Y†)) _ = (upperBlockShear (Y†)) ((upperBlockShear (Y†)).symm _) at h'
      rwa [ContinuousLinearEquiv.apply_symm_apply] at h'
  rw [heq]
  simp only [lowerBlockShear_apply, WithLp.toLp_fst, WithLp.toLp_snd, blockOp_apply, zero_apply,
    add_zero, zero_add, upperBlockShear_apply, map_zero]
  have hpair : WithLp.toLp 2 (W u, Z (Y u + v)) = WithLp.toLp 2 (w, (0 : H₁)) ↔
      W u = w ∧ Z (Y u + v) = 0 := by
    constructor
    · intro h
      have hp := congrArg WithLp.ofLp h
      exact Prod.mk.inj hp
    · rintro ⟨h1, h2⟩
      exact WithLp.ofLp_injective 2 (Prod.ext h1 h2)
  rw [hpair]
  refine and_congr eq_comm ?_
  have hZ : Z (Y u + v) = 0 ↔ Z v = -Z (Y u) := by
    rw [map_add, add_eq_zero_iff_eq_neg']
  rw [hZ]
  exact apply_eq_neg_apply_iff_exists_mem_ker Z (Y u) v

omit [FiniteDimensional 𝕜 H₀] [FiniteDimensional 𝕜 H₁] in
/-- Quadratic-form expansion under the UDL factorization
`X = upperBlockShear Y† ∘L blockOp W 0 0 Z ∘L lowerBlockShear Y`. -/
theorem inner_apply_toLp_eq_add_of_udl [CompleteSpace H₀] [CompleteSpace H₁]
    {X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)}
    {W : H₀ →L[𝕜] H₀} {Y : H₀ →L[𝕜] H₁} {Z : H₁ →L[𝕜] H₁}
    (hX : X = (upperBlockShear (Y†)).toContinuousLinearMap ∘L
      blockOp W 0 0 Z ∘L (lowerBlockShear Y).toContinuousLinearMap)
    (u : H₀) (v : H₁) :
    ⟪WithLp.toLp 2 (u, v), X (WithLp.toLp 2 (u, v))⟫_𝕜 =
      ⟪u, W u⟫_𝕜 + ⟪Y u + v, Z (Y u + v)⟫_𝕜 := by
  rw [hX, comp_apply, comp_apply, ← adjoint_inner_left, adjoint_upperBlockShear, adjoint_adjoint]
  simp [lowerBlockShear_apply]

omit [FiniteDimensional 𝕜 H₀] in
/-- Fundamental minimization principle in the `RCLike` order (`ComplexOrder`) under UDL
factorization and `0 ≤ Z`. -/
theorem isLeast_inner_of_udl [CompleteSpace H₀] [CompleteSpace H₁]
    {X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)}
    {W : H₀ →L[𝕜] H₀} {Y : H₀ →L[𝕜] H₁} {Z : H₁ →L[𝕜] H₁}
    (hX : X = (upperBlockShear (Y†)).toContinuousLinearMap ∘L
      blockOp W 0 0 Z ∘L (lowerBlockShear Y).toContinuousLinearMap)
    (hZ : 0 ≤ Z) (u : H₀) :
    IsLeast (Set.range fun v : H₁ ↦ ⟪WithLp.toLp 2 (u, v), X (WithLp.toLp 2 (u, v))⟫_𝕜)
      ⟪u, W u⟫_𝕜 := by
  refine ⟨⟨-(pinv Z (Z (Y u))), ?_⟩, ?_⟩
  · dsimp only
    rw [inner_apply_toLp_eq_add_of_udl hX]
    have hZ0 : Z (Y u + -(pinv Z (Z (Y u)))) = 0 := by
      have hpinv := DFunLike.congr_fun (comp_pinv_comp Z) (Y u)
      simp only [comp_apply] at hpinv
      rw [map_add, map_neg, hpinv, add_neg_cancel]
    rw [hZ0, inner_zero_right, add_zero]
  · rintro _ ⟨v, rfl⟩
    dsimp only
    rw [inner_apply_toLp_eq_add_of_udl hX]
    exact le_add_of_nonneg_right ((nonneg_iff_isPositive.mp hZ).inner_nonneg_right _)

omit [FiniteDimensional 𝕜 H₀] in
/-- Real-part fundamental minimization principle under UDL factorization and `0 ≤ Z`. -/
theorem isLeast_re_inner_of_udl [CompleteSpace H₀] [CompleteSpace H₁]
    {X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)}
    {W : H₀ →L[𝕜] H₀} {Y : H₀ →L[𝕜] H₁} {Z : H₁ →L[𝕜] H₁}
    (hX : X = (upperBlockShear (Y†)).toContinuousLinearMap ∘L
      blockOp W 0 0 Z ∘L (lowerBlockShear Y).toContinuousLinearMap)
    (hZ : 0 ≤ Z) (u : H₀) :
    IsLeast (Set.range fun v : H₁ ↦ RCLike.re ⟪WithLp.toLp 2 (u, v), X (WithLp.toLp 2 (u, v))⟫_𝕜)
      (RCLike.re ⟪u, W u⟫_𝕜) := by
  refine ⟨⟨-(pinv Z (Z (Y u))), ?_⟩, ?_⟩
  · dsimp only
    rw [inner_apply_toLp_eq_add_of_udl hX]
    have hZ0 : Z (Y u + -(pinv Z (Z (Y u)))) = 0 := by
      have hpinv := DFunLike.congr_fun (comp_pinv_comp Z) (Y u)
      simp only [comp_apply] at hpinv
      rw [map_add, map_neg, hpinv, add_neg_cancel]
    rw [hZ0, inner_zero_right, add_zero]
  · rintro _ ⟨v, rfl⟩
    dsimp only
    rw [inner_apply_toLp_eq_add_of_udl hX, map_add]
    exact le_add_of_nonneg_right ((nonneg_iff_isPositive.mp hZ).re_inner_nonneg_right _)

omit [FiniteDimensional 𝕜 H₀] in
/-- Exact characterization of the minimizer set `{v | ⟪(u, v), X (u, v)⟫ = ⟪u, W u⟫}` under
UDL factorization and `0 ≤ Z`. -/
theorem inner_apply_toLp_eq_iff_of_udl [CompleteSpace H₀] [CompleteSpace H₁]
    {X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)}
    {W : H₀ →L[𝕜] H₀} {Y : H₀ →L[𝕜] H₁} {Z : H₁ →L[𝕜] H₁}
    (hX : X = (upperBlockShear (Y†)).toContinuousLinearMap ∘L
      blockOp W 0 0 Z ∘L (lowerBlockShear Y).toContinuousLinearMap)
    (hZ : 0 ≤ Z) (u : H₀) (v : H₁) :
    ⟪WithLp.toLp 2 (u, v), X (WithLp.toLp 2 (u, v))⟫_𝕜 = ⟪u, W u⟫_𝕜 ↔
      ∃ v₁ ∈ LinearMap.ker Z.toLinearMap, v = -(pinv Z ∘L Z ∘L Y) u + v₁ := by
  rw [inner_apply_toLp_eq_add_of_udl hX, add_eq_left, inner_eq_zero_iff_of_nonneg hZ,
    map_add, add_eq_zero_iff_eq_neg']
  exact apply_eq_neg_apply_iff_exists_mem_ker Z (Y u) v

omit [FiniteDimensional 𝕜 H₀] in
/-- Uniqueness of the self-adjoint operator `W` satisfying the fundamental minimization
principle. -/
theorem existsUnique_isSelfAdjoint_isLeast_of_udl [CompleteSpace H₀] [CompleteSpace H₁]
    {X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)}
    {W : H₀ →L[𝕜] H₀} {Y : H₀ →L[𝕜] H₁} {Z : H₁ →L[𝕜] H₁}
    (hX : X = (upperBlockShear (Y†)).toContinuousLinearMap ∘L
      blockOp W 0 0 Z ∘L (lowerBlockShear Y).toContinuousLinearMap)
    (hW : IsSelfAdjoint W) (hZ : 0 ≤ Z) :
    ∃! T : H₀ →L[𝕜] H₀, IsSelfAdjoint T ∧
      ∀ u : H₀, IsLeast (Set.range fun v : H₁ ↦ ⟪WithLp.toLp 2 (u, v), X (WithLp.toLp 2 (u, v))⟫_𝕜)
        ⟪u, T u⟫_𝕜 := by
  refine ⟨W, ⟨hW, isLeast_inner_of_udl hX hZ⟩, ?_⟩
  rintro T ⟨hTsa, hTmin⟩
  exact eq_of_isSelfAdjoint_of_forall_inner_eq hTsa hW fun u ↦
    (hTmin u).unique (isLeast_inner_of_udl hX hZ u)

/-! #### Generalized Schur Complement -/

/-- Generalized Schur complement `X / X₁₁ := X₀₀ - X₀₁ ∘L pinv X₁₁ ∘L X₁₀` of a `2 × 2` block
operator `X` on `WithLp 2 (H₀ × H₁)`. -/
def genSchurComp11 (X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)) : H₀ →L[𝕜] H₀ :=
  X.blockEntry11 - X.blockEntry12 ∘L pinv X.blockEntry22 ∘L X.blockEntry21

omit [FiniteDimensional 𝕜 H₀] in
theorem genSchurComp11_def (X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)) :
    genSchurComp11 X = X.blockEntry11 - X.blockEntry12 ∘L pinv X.blockEntry22 ∘L X.blockEntry21 :=
  by rfl

omit [FiniteDimensional 𝕜 H₀] in
@[simp, grind =]
theorem genSchurComp11_apply (X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)) (u : H₀) :
    genSchurComp11 X u =
      X.blockEntry11 u - X.blockEntry12 (pinv X.blockEntry22 (X.blockEntry21 u)) :=
  by rfl

omit [FiniteDimensional 𝕜 H₀] in
@[simp, grind =]
theorem genSchurComp11_blockOp (A : H₀ →L[𝕜] H₀) (B : H₁ →L[𝕜] H₀)
    (C : H₀ →L[𝕜] H₁) (D : H₁ →L[𝕜] H₁) :
    genSchurComp11 (blockOp A B C D) = A - B ∘L pinv D ∘L C := by
  simp [genSchurComp11_def]

omit [FiniteDimensional 𝕜 H₀] in
/-- Relationship between `genSchurComp11` and `opSchurComplement22`. -/
theorem genSchurComp11_eq_opSchurComplement22
    (X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)) :
    genSchurComp11 X = opSchurComplement22 X.blockEntry11 X.blockEntry12 X.blockEntry21
      (pinv X.blockEntry22) := by rfl

omit [FiniteDimensional 𝕜 H₀] in
/-- When `X.blockEntry22` is invertible, `genSchurComp11 X` coincides with the classical Schur
complement using `Ring.inverse X.blockEntry22`. -/
theorem genSchurComp11_eq_classical_of_isUnit
    {X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)} (hX₂₂ : IsUnit X.blockEntry22) :
    genSchurComp11 X = opSchurComplement22 X.blockEntry11 X.blockEntry12 X.blockEntry21
      (Ring.inverse X.blockEntry22) := by
  rw [genSchurComp11_eq_opSchurComplement22, ringInverse_eq_pinv_of_isUnit hX₂₂]

omit [FiniteDimensional 𝕜 H₀] in
/-- Self-adjointness of `genSchurComp11 X` when `X` is self-adjoint. -/
theorem isSelfAdjoint_genSchurComp11 [CompleteSpace H₀] [CompleteSpace H₁]
    {X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)} (hXsa : IsSelfAdjoint X) :
    IsSelfAdjoint (genSchurComp11 X) := by
  have hblk : IsSelfAdjoint (blockOp X.blockEntry11 X.blockEntry12 X.blockEntry21 X.blockEntry22) :=
    by rwa [blockOp_blockEntries]
  obtain ⟨h00, h22, h01⟩ := isSelfAdjoint_blockOp_iff.mp hblk
  rw [isSelfAdjoint_iff', genSchurComp11_def, map_sub, adjoint_comp, adjoint_comp,
    h00.adjoint_eq, ← pinv_adjoint, h22.adjoint_eq, h01, adjoint_adjoint, comp_assoc]

/-- On finite-dimensional spaces, for self-adjoint `X`, `ker X₁₁ ≤ ker X₀₁` is equivalent to
`range X₁₀ ≤ range X₁₁`. -/
theorem ker_blockEntry22_le_ker_blockEntry12_iff_range_le_of_isSelfAdjoint
    [CompleteSpace H₀] [CompleteSpace H₁]
    {X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)} (hXsa : IsSelfAdjoint X) :
    LinearMap.ker X.blockEntry22.toLinearMap ≤ LinearMap.ker X.blockEntry12.toLinearMap ↔
      LinearMap.range X.blockEntry21.toLinearMap ≤ LinearMap.range X.blockEntry22.toLinearMap := by
  have hblk : IsSelfAdjoint (blockOp X.blockEntry11 X.blockEntry12 X.blockEntry21 X.blockEntry22) :=
    by rwa [blockOp_blockEntries]
  obtain ⟨_, h22, h01⟩ := isSelfAdjoint_blockOp_iff.mp hblk
  have heq : (LinearMap.ker X.blockEntry22.toLinearMap ≤ LinearMap.ker X.blockEntry12.toLinearMap) ↔
      (LinearMap.ker X.blockEntry12.toLinearMap)ᗮ ≤ (LinearMap.ker X.blockEntry22.toLinearMap)ᗮ :=
    ⟨fun h ↦ Submodule.orthogonal_le h, fun h ↦ by
      simpa only [Submodule.orthogonal_orthogonal] using Submodule.orthogonal_le h⟩
  rw [heq, X.blockEntry12.orthogonal_ker, X.blockEntry22.orthogonal_ker,
    Submodule.topologicalClosure_eq_self, Submodule.topologicalClosure_eq_self,
    h01, adjoint_adjoint, h22.adjoint_eq]

omit [FiniteDimensional 𝕜 H₀] in
private lemma blockEntry12_comp_pinv_comp_blockEntry22_eq_iff
    [CompleteSpace H₀] [CompleteSpace H₁]
    {X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)} (hXsa : IsSelfAdjoint X) :
    X.blockEntry12 ∘L pinv X.blockEntry22 ∘L X.blockEntry22 = X.blockEntry12 ↔
      LinearMap.ker X.blockEntry22.toLinearMap ≤ LinearMap.ker X.blockEntry12.toLinearMap := by
  have hblk : IsSelfAdjoint (blockOp X.blockEntry11 X.blockEntry12 X.blockEntry21 X.blockEntry22) :=
    by rwa [blockOp_blockEntries]
  obtain ⟨_, h22, _⟩ := isSelfAdjoint_blockOp_iff.mp hblk
  rw [pinv_comp_eq_comp_pinv_of_isSelfAdjoint h22, comp_pinv_eq_starProjection_range,
    ← h22.adjoint_eq]
  have hproj : X.blockEntry12 ∘L (LinearMap.range (X.blockEntry22†).toLinearMap).starProjection =
      X.blockEntry12 ↔
      ∀ v : H₁, X.blockEntry12
        ((1 - (LinearMap.range (X.blockEntry22†).toLinearMap).starProjection) v) = 0 := by
    constructor
    · intro h v
      have hv := DFunLike.congr_fun h v
      simp only [comp_apply] at hv
      simp only [sub_apply, one_apply_eq_self, map_sub, hv, sub_self]
    · intro h
      ext v
      have hv := h v
      simp only [sub_apply, one_apply_eq_self, map_sub, sub_eq_zero] at hv
      exact hv.symm
  rw [hproj, ← Submodule.starProjection_orthogonal', h22.adjoint_eq]
  have horth : (LinearMap.range X.blockEntry22.toLinearMap)ᗮ =
      LinearMap.ker X.blockEntry22.toLinearMap := by
    rw [X.blockEntry22.orthogonal_range, h22.adjoint_eq]
  have hproj_eq : (LinearMap.range X.blockEntry22.toLinearMap)ᗮ.starProjection =
      (LinearMap.ker X.blockEntry22.toLinearMap).starProjection := by
    congr 1
  rw [hproj_eq]
  constructor
  · intro h v hv
    have hv' := h v
    rwa [Submodule.starProjection_eq_self_iff.mpr hv] at hv'
  · intro h v
    have hv_mem : (LinearMap.ker X.blockEntry22.toLinearMap).starProjection v ∈
        LinearMap.ker X.blockEntry22.toLinearMap :=
      Submodule.starProjection_apply_mem _ v
    have h1 := h hv_mem
    rwa [LinearMap.mem_ker, coe_coe] at h1

omit [FiniteDimensional 𝕜 H₀] in
private lemma blockEntry22_comp_pinv_comp_blockEntry21_eq_iff
    {X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)} :
    X.blockEntry22 ∘L pinv X.blockEntry22 ∘L X.blockEntry21 = X.blockEntry21 ↔
      LinearMap.range X.blockEntry21.toLinearMap ≤ LinearMap.range X.blockEntry22.toLinearMap := by
  rw [← comp_assoc, comp_pinv_eq_starProjection_range]
  constructor
  · intro h y hy
    rcases hy with ⟨x, rfl⟩
    have hx := DFunLike.congr_fun h x
    simp only [comp_apply] at hx
    change X.blockEntry21 x ∈ LinearMap.range X.blockEntry22.toLinearMap
    rw [← hx]
    exact Submodule.starProjection_apply_mem _ _
  · intro h
    ext x
    simp only [comp_apply]
    exact Submodule.starProjection_eq_self_iff.mpr (h ⟨x, rfl⟩)

/-- Generalized Aitken UDL factorization characterization: for self-adjoint `X` on
finite-dimensional `WithLp 2 (H₀ × H₁)`, `X` admits the generalized Aitken UDL factorization iff
`ker X₁₁ ≤ ker X₀₁` (equivalently `range X₁₀ ≤ range X₁₁`). -/
theorem eq_aitken_udl_pinv_iff [CompleteSpace H₀] [CompleteSpace H₁]
    {X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)} (hXsa : IsSelfAdjoint X) :
    X = (upperBlockShear ((pinv X.blockEntry22 ∘L X.blockEntry21)†)).toContinuousLinearMap ∘L
        blockOp (genSchurComp11 X) 0 0 X.blockEntry22 ∘L
        (lowerBlockShear (pinv X.blockEntry22 ∘L X.blockEntry21)).toContinuousLinearMap ↔
      LinearMap.ker X.blockEntry22.toLinearMap ≤ LinearMap.ker X.blockEntry12.toLinearMap := by
  have hblk : IsSelfAdjoint (blockOp X.blockEntry11 X.blockEntry12 X.blockEntry21 X.blockEntry22) :=
    by rwa [blockOp_blockEntries]
  obtain ⟨_, h22, h01⟩ := isSelfAdjoint_blockOp_iff.mp hblk
  have hadj : (pinv X.blockEntry22 ∘L X.blockEntry21)† =
      X.blockEntry12 ∘L pinv X.blockEntry22 := by
    rw [adjoint_comp, ← pinv_adjoint, h22.adjoint_eq, h01]
  rw [hadj, toContinuousLinearMap_upperBlockShear, toContinuousLinearMap_lowerBlockShear,
    blockOp_comp_blockOp, blockOp_comp_blockOp]
  conv_lhs => rw [← blockOp_blockEntries X]
  rw [blockOp_eq_iff]
  have h11_id : genSchurComp11 X +
      (X.blockEntry12 ∘L pinv X.blockEntry22) ∘L X.blockEntry22 ∘L
        (pinv X.blockEntry22 ∘L X.blockEntry21) = X.blockEntry11 := by
    ext u
    simp only [add_apply, genSchurComp11_apply, comp_apply]
    have hmp : pinv X.blockEntry22 (X.blockEntry22 (pinv X.blockEntry22 (X.blockEntry21 u))) =
        pinv X.blockEntry22 (X.blockEntry21 u) :=
      DFunLike.congr_fun (pinv_comp_pinv X.blockEntry22) (X.blockEntry21 u)
    rw [hmp]
    abel
  simp only [zero_comp, comp_zero, add_zero, zero_add, comp_id, id_comp,
    blockEntry12_blockOp, blockEntry21_blockOp, blockEntry22_blockOp, genSchurComp11_blockOp]
  constructor
  · rintro ⟨_, h12, _, _⟩
    have h12' : X.blockEntry12 ∘L pinv X.blockEntry22 ∘L X.blockEntry22 = X.blockEntry12 := by
      rw [← comp_assoc]
      exact h12.symm
    exact (blockEntry12_comp_pinv_comp_blockEntry22_eq_iff hXsa).mp h12'
  · intro hker
    have h12 : (X.blockEntry12 ∘L pinv X.blockEntry22) ∘L X.blockEntry22 = X.blockEntry12 := by
      rw [comp_assoc]
      exact (blockEntry12_comp_pinv_comp_blockEntry22_eq_iff hXsa).mpr hker
    have h21 : X.blockEntry22 ∘L (pinv X.blockEntry22 ∘L X.blockEntry21) = X.blockEntry21 := by
      rw [← comp_assoc]
      exact blockEntry22_comp_pinv_comp_blockEntry21_eq_iff.mpr
        ((ker_blockEntry22_le_ker_blockEntry12_iff_range_le_of_isSelfAdjoint hXsa).mp hker)
    exact ⟨by simpa [genSchurComp11_def] using h11_id.symm, h12.symm, h21.symm, trivial⟩

/-- Under `0 ≤ X`, the generalized Aitken UDL factorization holds automatically. -/
theorem eq_aitken_udl_pinv_of_nonneg [CompleteSpace H₀] [CompleteSpace H₁]
    {X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)} (hX : 0 ≤ X) :
    X = (upperBlockShear ((pinv X.blockEntry22 ∘L X.blockEntry21)†)).toContinuousLinearMap ∘L
      blockOp (genSchurComp11 X) 0 0 X.blockEntry22 ∘L
      (lowerBlockShear (pinv X.blockEntry22 ∘L X.blockEntry21)).toContinuousLinearMap :=
  (eq_aitken_udl_pinv_iff (nonneg_iff_isPositive.mp hX).isSelfAdjoint).mpr
    (ker_blockEntry22_le_ker_blockEntry12_of_nonneg hX)

/-- Generalized Schur complement minimization principle in the `RCLike` order (`ComplexOrder`). -/
theorem isLeast_inner_genSchurComp11 [CompleteSpace H₀] [CompleteSpace H₁]
    {X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)}
    (hXsa : IsSelfAdjoint X) (hX₂₂ : 0 ≤ X.blockEntry22)
    (hker : LinearMap.ker X.blockEntry22.toLinearMap ≤ LinearMap.ker X.blockEntry12.toLinearMap)
    (u : H₀) :
    IsLeast (Set.range fun v : H₁ ↦ ⟪WithLp.toLp 2 (u, v), X (WithLp.toLp 2 (u, v))⟫_𝕜)
      ⟪u, genSchurComp11 X u⟫_𝕜 :=
  isLeast_inner_of_udl ((eq_aitken_udl_pinv_iff hXsa).mpr hker) hX₂₂ u

/-- Real-part generalized Schur complement minimization principle. -/
theorem isLeast_re_inner_genSchurComp11 [CompleteSpace H₀] [CompleteSpace H₁]
    {X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)}
    (hXsa : IsSelfAdjoint X) (hX₂₂ : 0 ≤ X.blockEntry22)
    (hker : LinearMap.ker X.blockEntry22.toLinearMap ≤ LinearMap.ker X.blockEntry12.toLinearMap)
    (u : H₀) :
    IsLeast (Set.range fun v : H₁ ↦ RCLike.re ⟪WithLp.toLp 2 (u, v), X (WithLp.toLp 2 (u, v))⟫_𝕜)
      (RCLike.re ⟪u, genSchurComp11 X u⟫_𝕜) :=
  isLeast_re_inner_of_udl ((eq_aitken_udl_pinv_iff hXsa).mpr hker) hX₂₂ u

/-- Exact minimizer set `{v | ∃ v₁ ∈ ker X₁₁, v = -pinv X₁₁ (X₁₀ u) + v₁}` for the generalized
Schur complement minimization principle. -/
theorem inner_apply_toLp_eq_genSchurComp11_iff [CompleteSpace H₀] [CompleteSpace H₁]
    {X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)}
    (hXsa : IsSelfAdjoint X) (hX₂₂ : 0 ≤ X.blockEntry22)
    (hker : LinearMap.ker X.blockEntry22.toLinearMap ≤ LinearMap.ker X.blockEntry12.toLinearMap)
    (u : H₀) (v : H₁) :
    ⟪WithLp.toLp 2 (u, v), X (WithLp.toLp 2 (u, v))⟫_𝕜 = ⟪u, genSchurComp11 X u⟫_𝕜 ↔
      ∃ v₁ ∈ LinearMap.ker X.blockEntry22.toLinearMap,
        v = -pinv X.blockEntry22 (X.blockEntry21 u) + v₁ := by
  rw [inner_apply_toLp_eq_iff_of_udl ((eq_aitken_udl_pinv_iff hXsa).mpr hker) hX₂₂ u v]
  have hmp (w : H₀) : (pinv X.blockEntry22 ∘L X.blockEntry22 ∘L
      (pinv X.blockEntry22 ∘L X.blockEntry21)) w =
      pinv X.blockEntry22 (X.blockEntry21 w) := by
    simpa only [comp_apply] using
      DFunLike.congr_fun (pinv_comp_pinv X.blockEntry22) (X.blockEntry21 w)
  simp_rw [hmp]

/-- Uniqueness of the self-adjoint operator `X / X₁₁` satisfying the generalized Schur
complement minimization principle. -/
theorem existsUnique_isSelfAdjoint_isLeast_genSchurComp11 [CompleteSpace H₀] [CompleteSpace H₁]
    {X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)}
    (hXsa : IsSelfAdjoint X) (hX₂₂ : 0 ≤ X.blockEntry22)
    (hker : LinearMap.ker X.blockEntry22.toLinearMap ≤ LinearMap.ker X.blockEntry12.toLinearMap) :
    ∃! T : H₀ →L[𝕜] H₀, IsSelfAdjoint T ∧
      ∀ u : H₀, IsLeast (Set.range fun v : H₁ ↦ ⟪WithLp.toLp 2 (u, v), X (WithLp.toLp 2 (u, v))⟫_𝕜)
        ⟪u, T u⟫_𝕜 :=
  existsUnique_isSelfAdjoint_isLeast_of_udl ((eq_aitken_udl_pinv_iff hXsa).mpr hker)
    (isSelfAdjoint_genSchurComp11 hXsa) hX₂₂

/-- Loewner upper bound `X / X₁₁ ≤ X₀₀` for the generalized Schur complement. -/
theorem genSchurComp11_le_blockEntry11 [CompleteSpace H₀] [CompleteSpace H₁]
    {X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)}
    (hXsa : IsSelfAdjoint X) (hX₂₂ : 0 ≤ X.blockEntry22)
    (hker : LinearMap.ker X.blockEntry22.toLinearMap ≤ LinearMap.ker X.blockEntry12.toLinearMap) :
    genSchurComp11 X ≤ X.blockEntry11 := by
  have hblk : IsSelfAdjoint (blockOp X.blockEntry11 X.blockEntry12 X.blockEntry21 X.blockEntry22) :=
    by rwa [blockOp_blockEntries]
  have h00sa := (isSelfAdjoint_blockOp_iff.mp hblk).1
  have hSsa := isSelfAdjoint_genSchurComp11 hXsa
  refine le_def.mpr (isPositive_def'.mpr ⟨h00sa.sub hSsa, fun u ↦ ?_⟩)
  rw [reApplyInnerSelf, inner_re_symm, sub_apply, inner_sub_right, map_sub, sub_nonneg]
  have hmin : RCLike.re ⟪u, genSchurComp11 X u⟫_𝕜 ≤
      RCLike.re ⟪WithLp.toLp 2 (u, (0 : H₁)), X (WithLp.toLp 2 (u, 0))⟫_𝕜 :=
    (isLeast_re_inner_genSchurComp11 hXsa hX₂₂ hker u).2 ⟨0, rfl⟩
  have h0 : ⟪WithLp.toLp 2 (u, (0 : H₁)), X (WithLp.toLp 2 (u, 0))⟫_𝕜 =
      ⟪u, X.blockEntry11 u⟫_𝕜 := by
    conv_lhs => rw [← blockOp_blockEntries X]
    simp
  rwa [h0] at hmin

/-- Under `0 ≤ X`, `0 ≤ X / X₁₁ ≤ X₀₀`. -/
theorem nonneg_genSchurComp11_of_nonneg [CompleteSpace H₀] [CompleteSpace H₁]
    {X : WithLp 2 (H₀ × H₁) →L[𝕜] WithLp 2 (H₀ × H₁)} (hX : 0 ≤ X) :
    0 ≤ genSchurComp11 X ∧ genSchurComp11 X ≤ X.blockEntry11 := by
  have hXsa := (nonneg_iff_isPositive.mp hX).isSelfAdjoint
  have hblk : 0 ≤ blockOp X.blockEntry11 (X.blockEntry21†) X.blockEntry21 X.blockEntry22 := by
    have hblk_sa : IsSelfAdjoint
        (blockOp X.blockEntry11 X.blockEntry12 X.blockEntry21 X.blockEntry22) := by
      rwa [blockOp_blockEntries]
    have h01 := (isSelfAdjoint_blockOp_iff.mp hblk_sa).2.2
    rwa [← h01, blockOp_blockEntries]
  have hX₂₂ : 0 ≤ X.blockEntry22 := nonneg_right_of_blockOp_nonneg hblk
  have hker := ker_blockEntry22_le_ker_blockEntry12_of_nonneg hX
  have hS0 : 0 ≤ genSchurComp11 X := by
    refine nonneg_iff_isPositive.mpr
      (isPositive_def'.mpr ⟨isSelfAdjoint_genSchurComp11 hXsa, fun u ↦ ?_⟩)
    rw [reApplyInnerSelf, inner_re_symm]
    obtain ⟨v, hv⟩ := (isLeast_re_inner_genSchurComp11 hXsa hX₂₂ hker u).1
    rw [← hv]
    exact (nonneg_iff_isPositive.mp hX).re_inner_nonneg_right _
  exact ⟨hS0, genSchurComp11_le_blockEntry11 hXsa hX₂₂ hker⟩

end UnifiedVariational

end Papers.arxiv_2210_05761
