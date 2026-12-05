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

public import Papers.arxiv_2210_05761.BlockSchurVariational
public import Papers.arxiv_2210_05761.HilbertZProblem

/-!
# Classical Hilbert-Space Z-Problems and the Dirichlet Minimization Principle

Formalization of the classical Hilbert-space `Z`-problem solvability and Schur-complement
effective operator formula, adjoint and self-adjointness equivariance, the classical Dirichlet
minimization principle (under both self-adjointness of `σ` and the relaxed `2 × 2` upper-left
compression self-adjointness condition), Loewner positivity and invertibility transfer, and the
hypothesis hierarchy `(H1) → (H2) → (H3)` from Sections II and III of Beard, Stefan, Viator Jr.,
and Welters (2023), *"Effective operators and their variational principles for discrete electrical
network problems"* (`arXiv:2210.05761`), formalized in full infinite-dimensional generality under
standard Lean axioms.

## Main declarations

* **Section 1 (Classical Schur-Complement Effective Operator and Solution)**:
  `classicalEffectiveOp`, `classicalEffectiveOp_def`, `classicalEffectiveOp_eq_sub`,
  `classicalEffectiveOp_apply`, `classicalZSol`, `classicalZSol_def`, `classicalZSol_fst`,
  `classicalZSol_snd_fst`, `classicalZSol_snd_snd`, `isZSolution_classicalZSol`,
  `isZSolution_iff_eq_classicalZSol`, `existsUnique_zSolution_of_isUnit`,
  `isEffectiveOp_classicalEffectiveOp`, `isEffectiveOp_iff_eq_classicalEffectiveOp`,
  `existsUnique_effectiveOp_of_isUnit`.
* **Section 2 (Adjoint Equivariance and Self-Adjointness)**:
  `isUnit_adjoint`, `adjoint_ringInverse`, `isUnit_zBlock11_adjoint`,
  `classicalEffectiveOp_adjoint`, `isSymmetric_classicalEffectiveOp`,
  `isSymmetric_classicalEffectiveOp_of_isSelfAdjoint`.
* **Section 3 (Dirichlet Minimization Principle and Upper-Left Compression Equivalence)**:
  `isSymmetric_zBlockUpperLeft_iff_zCompressionUpperLeft`,
  `inner_apply_add_coe_eq_zBlockUpperLeft`,
  `isLeast_inner_classicalEffectiveOp`, `isLeast_re_inner_classicalEffectiveOp`,
  `inner_add_eq_classicalEffectiveOp_iff`, `re_inner_add_eq_classicalEffectiveOp_iff`,
  `existsUnique_isSymmetric_dirichletMin`, `classicalEffectiveOp_le_zBlock00`,
  `isLeast_inner_classicalEffectiveOp_of_isSelfAdjoint`,
  `inner_add_eq_classicalEffectiveOp_iff_of_isSelfAdjoint`,
  `existsUnique_isSymmetric_dirichletMin_of_isSelfAdjoint`,
  `classicalEffectiveOp_le_zBlock00_of_isSelfAdjoint`.
* **Section 4 (Loewner Positivity and Coercive Invertibility Transfer)**:
  `zBlock00_nonneg`, `zBlock11_nonneg`, `zBlock22_nonneg`,
  `classicalEffectiveOp_nonneg`, `isSymmetric_and_nonneg_classicalEffectiveOp`,
  `isUnit_zBlock00_of_nonneg_of_isUnit`, `isUnit_zBlock11_of_nonneg_of_isUnit`,
  `isUnit_zBlock22_of_nonneg_of_isUnit`,
  `zBlock00_nonneg_and_isUnit`, `zBlock11_nonneg_and_isUnit`, `zBlock22_nonneg_and_isUnit`,
  `isUnit_classicalEffectiveOp_of_nonneg_of_isUnit`,
  `nonneg_and_isUnit_blocks_and_classicalEffectiveOp`.
* **Section 5 (Classical and Relaxed Hypothesis Hierarchy)**:
  `IsClassicalHypH1`, `IsClassicalHypH2`, `IsRelaxedHypH3`,
  `ker_zBlock11_le_ker_zBlock01_of_nonneg`,
  `topologicalClosure_range_zBlock10_le_of_nonneg`,
  `isClassicalHypH1_imp_isClassicalHypH2_and_isRelaxedHypH3`,
  `isClassicalHypH2_imp_isRelaxedHypH3`,
  `isClassicalHypH2_imp_isRelaxedHypH3_of_nonneg`.

## Source correspondence

Cites `aipsamp.tex` (`arXiv:2210.05761`):
* `\label{ClassicSolnZProb}`,
  `\label{ThmMainClassicalZProbEffOp}` (`aipsamp.tex`, lines 267--281):
  `classicalEffectiveOp`, `classicalZSol`, `isZSolution_iff_eq_classicalZSol`,
  `existsUnique_zSolution_of_isUnit`, `isEffectiveOp_classicalEffectiveOp`,
  `isEffectiveOp_iff_eq_classicalEffectiveOp`, `existsUnique_effectiveOp_of_isUnit`.
* `\label{CorClassicalBasicPropEffOp}` (`aipsamp.tex`, lines 283--302):
  `isUnit_zBlock11_adjoint`, `classicalEffectiveOp_adjoint`,
  `isSymmetric_classicalEffectiveOp`, `isSymmetric_classicalEffectiveOp_of_isSelfAdjoint`.
* `\label{ThmClassicalDiriMinPrin}`,
  `\label{Weaker2x2BlockSelfAdjCondOnSigma}` (`aipsamp.tex`, lines 305--341):
  `isSymmetric_zBlockUpperLeft_iff_zCompressionUpperLeft`,
  `inner_apply_add_coe_eq_zBlockUpperLeft`, `isLeast_inner_classicalEffectiveOp`,
  `isLeast_re_inner_classicalEffectiveOp`, `inner_add_eq_classicalEffectiveOp_iff`,
  `re_inner_add_eq_classicalEffectiveOp_iff`, `existsUnique_isSymmetric_dirichletMin`,
  `classicalEffectiveOp_le_zBlock00`, and `_of_isSelfAdjoint` specializations.
* `\label{CorClassicalBasicInvPosPropEffOp}` (`aipsamp.tex`, lines 343--348):
  `isSymmetric_and_nonneg_classicalEffectiveOp`, `zBlock00_nonneg_and_isUnit`,
  `zBlock11_nonneg_and_isUnit`, `zBlock22_nonneg_and_isUnit`,
  `isUnit_classicalEffectiveOp_of_nonneg_of_isUnit`,
  `nonneg_and_isUnit_blocks_and_classicalEffectiveOp`.
* `\label{sec:RelaxingHyps}`, hypotheses `(H1)`--`(H3)` and the unlabelled corollary at
  `aipsamp.tex`, lines 749--831:
  `IsClassicalHypH1`, `IsClassicalHypH2`, `IsRelaxedHypH3`,
  `isClassicalHypH1_imp_isClassicalHypH2_and_isRelaxedHypH3`,
  `isClassicalHypH2_imp_isRelaxedHypH3`, `isClassicalHypH2_imp_isRelaxedHypH3_of_nonneg`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped ComplexOrder ContinuousLinearMap ENNReal InnerProduct InnerProductSpace

namespace Papers.arxiv_2210_05761

open ContinuousLinearMap Submodule

section ClassicalZProblem

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {U E J : Submodule 𝕜 H}

/-! ### Section 1: Classical Schur-Complement Effective Operator and Solution -/

@[simp, grind =]
theorem blockEntry11_zBlockUpperLeft (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    (zBlockUpperLeft hH σ).blockEntry11 = zBlock00 hH σ := by
  rw [zBlockUpperLeft_def, blockEntry11_blockOp]

@[simp, grind =]
theorem blockEntry12_zBlockUpperLeft (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    (zBlockUpperLeft hH σ).blockEntry12 = zBlock01 hH σ := by
  rw [zBlockUpperLeft_def, blockEntry12_blockOp]

@[simp, grind =]
theorem blockEntry21_zBlockUpperLeft (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    (zBlockUpperLeft hH σ).blockEntry21 = zBlock10 hH σ := by
  rw [zBlockUpperLeft_def, blockEntry21_blockOp]

@[simp, grind =]
theorem blockEntry22_zBlockUpperLeft (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    (zBlockUpperLeft hH σ).blockEntry22 = zBlock11 hH σ := by
  rw [zBlockUpperLeft_def, blockEntry22_blockOp]

/-- Classical Schur-complement effective operator
`σ_* = σ₀₀ - σ₀₁ ∘L σ₁₁⁻¹ ∘L σ₁₀ : ↥U →L[𝕜] ↥U` of a Hilbert-space `Z`-problem. -/
def classicalEffectiveOp (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) : ↥U →L[𝕜] ↥U :=
  opSchurComplement22 (zBlock00 hH σ) (zBlock01 hH σ) (zBlock10 hH σ)
    (Ring.inverse (zBlock11 hH σ))

theorem classicalEffectiveOp_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    classicalEffectiveOp hH σ =
      opSchurComplement22 (zBlock00 hH σ) (zBlock01 hH σ) (zBlock10 hH σ)
        (Ring.inverse (zBlock11 hH σ)) := by
  rw [classicalEffectiveOp]

theorem classicalEffectiveOp_eq_sub (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    classicalEffectiveOp hH σ =
      zBlock00 hH σ - zBlock01 hH σ ∘L Ring.inverse (zBlock11 hH σ) ∘L zBlock10 hH σ := by
  rw [classicalEffectiveOp, opSchurComplement22_def]

@[simp, grind =]
theorem classicalEffectiveOp_apply (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) (E₀ : ↥U) :
    classicalEffectiveOp hH σ E₀ =
      zBlock00 hH σ E₀ - zBlock01 hH σ (Ring.inverse (zBlock11 hH σ) (zBlock10 hH σ E₀)) := by
  rw [classicalEffectiveOp_eq_sub]; rfl

theorem classicalEffectiveOp_eq_zBlockUpperLeft (hH : IsOrthogonalTriple U E J)
    (σ : H →L[𝕜] H) :
    classicalEffectiveOp hH σ =
      opSchurComplement22 (zBlockUpperLeft hH σ).blockEntry11
        (zBlockUpperLeft hH σ).blockEntry12 (zBlockUpperLeft hH σ).blockEntry21
        (Ring.inverse (zBlockUpperLeft hH σ).blockEntry22) := by
  simp [classicalEffectiveOp_def]

/-- Classical solution triple `(J₀, E', J') ∈ ↥U × ↥E × ↥J` of the Hilbert-space `Z`-problem at
`E₀ ∈ ↥U`, given by `J₀ = σ_* E₀`, `E' = -σ₁₁⁻¹ (σ₁₀ E₀)`, and `J' = σ₂₀ E₀ + σ₂₁ E'`. -/
def classicalZSol (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) (E₀ : ↥U) : ↥U × ↥E × ↥J :=
  let E' : ↥E := -Ring.inverse (zBlock11 hH σ) (zBlock10 hH σ E₀)
  (classicalEffectiveOp hH σ E₀, E', zBlock20 hH σ E₀ + zBlock21 hH σ E')

theorem classicalZSol_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) (E₀ : ↥U) :
    classicalZSol hH σ E₀ =
      (classicalEffectiveOp hH σ E₀,
        -Ring.inverse (zBlock11 hH σ) (zBlock10 hH σ E₀),
        zBlock20 hH σ E₀ + zBlock21 hH σ (-Ring.inverse (zBlock11 hH σ) (zBlock10 hH σ E₀))) := by
  rw [classicalZSol]

@[simp, grind =]
theorem classicalZSol_fst (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) (E₀ : ↥U) :
    (classicalZSol hH σ E₀).1 = classicalEffectiveOp hH σ E₀ := by
  rw [classicalZSol]

@[simp, grind =]
theorem classicalZSol_snd_fst (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) (E₀ : ↥U) :
    (classicalZSol hH σ E₀).2.1 = -Ring.inverse (zBlock11 hH σ) (zBlock10 hH σ E₀) := by
  rw [classicalZSol]

@[simp, grind =]
theorem classicalZSol_snd_snd (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) (E₀ : ↥U) :
    (classicalZSol hH σ E₀).2.2 =
      zBlock20 hH σ E₀ - zBlock21 hH σ (Ring.inverse (zBlock11 hH σ) (zBlock10 hH σ E₀)) := by
  rw [classicalZSol_def, map_neg, sub_eq_add_neg]

/-- When `zBlock11 hH σ` is invertible, `classicalZSol hH σ E₀` solves the `Z`-problem at `E₀`. -/
theorem isZSolution_classicalZSol (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (h₁₁ : IsUnit (zBlock11 hH σ)) (E₀ : ↥U) :
    IsZSolution hH σ E₀ (classicalZSol hH σ E₀) := by
  rw [isZSolution_iff_blocks, classicalZSol_fst, classicalZSol_snd_fst, classicalZSol_snd_snd]
  have hmul : zBlock11 hH σ (Ring.inverse (zBlock11 hH σ) (zBlock10 hH σ E₀)) =
      zBlock10 hH σ E₀ :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel (zBlock11 hH σ) h₁₁) (zBlock10 hH σ E₀)
  refine ⟨?_, ?_, ?_⟩
  · rw [map_neg, ← sub_eq_add_neg, classicalEffectiveOp_apply]
  · rw [map_neg, hmul, add_neg_cancel]
  · rw [map_neg, sub_eq_add_neg]

/-- When `zBlock11 hH σ` is invertible, a triple `sol` solves the `Z`-problem at `E₀` if and only
if `sol = classicalZSol hH σ E₀`. -/
theorem isZSolution_iff_eq_classicalZSol (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (h₁₁ : IsUnit (zBlock11 hH σ)) (E₀ : ↥U) (sol : ↥U × ↥E × ↥J) :
    IsZSolution hH σ E₀ sol ↔ sol = classicalZSol hH σ E₀ := by
  refine ⟨fun hsol ↦ ?_, fun h ↦ h ▸ isZSolution_classicalZSol hH h₁₁ E₀⟩
  obtain ⟨h0, h1, h2⟩ := (isZSolution_iff_blocks hH σ E₀ sol).mp hsol
  have hE_eq : zBlock11 hH σ sol.2.1 = -zBlock10 hH σ E₀ := eq_neg_of_add_eq_zero_right h1
  have hsol21 : sol.2.1 = -Ring.inverse (zBlock11 hH σ) (zBlock10 hH σ E₀) := by
    have hinv := DFunLike.congr_fun (Ring.inverse_mul_cancel (zBlock11 hH σ) h₁₁) sol.2.1
    calc sol.2.1
        = Ring.inverse (zBlock11 hH σ) (zBlock11 hH σ sol.2.1) := hinv.symm
      _ = Ring.inverse (zBlock11 hH σ) (-zBlock10 hH σ E₀) := by rw [hE_eq]
      _ = -Ring.inverse (zBlock11 hH σ) (zBlock10 hH σ E₀) := map_neg _ _
  have hsol1 : sol.1 = classicalEffectiveOp hH σ E₀ := by
    rw [← h0, hsol21, map_neg, ← sub_eq_add_neg, classicalEffectiveOp_apply]
  have hsol22 : sol.2.2 = (classicalZSol hH σ E₀).2.2 := by
    rw [← h2, hsol21, map_neg, ← sub_eq_add_neg, classicalZSol_snd_snd]
  exact Prod.ext hsol1 (Prod.ext hsol21 hsol22)

/-- Unique solvability of the Hilbert-space `Z`-problem at every `E₀ ∈ ↥U` when `zBlock11 hH σ`
is invertible. -/
theorem existsUnique_zSolution_of_isUnit (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (h₁₁ : IsUnit (zBlock11 hH σ)) (E₀ : ↥U) :
    ∃! sol : ↥U × ↥E × ↥J, IsZSolution hH σ E₀ sol := by
  refine ⟨classicalZSol hH σ E₀, isZSolution_classicalZSol hH h₁₁ E₀, fun sol hsol ↦ ?_⟩
  exact (isZSolution_iff_eq_classicalZSol hH h₁₁ E₀ sol).mp hsol

/-- When `zBlock11 hH σ` is invertible, `classicalEffectiveOp hH σ` is an effective operator of
the `Z`-problem `(H, U, E, J, σ)`. -/
theorem isEffectiveOp_classicalEffectiveOp (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (h₁₁ : IsUnit (zBlock11 hH σ)) :
    IsEffectiveOp hH σ (classicalEffectiveOp hH σ) := by
  intro E₀ J₀ E' J' hsol
  have heq := (isZSolution_iff_eq_classicalZSol hH h₁₁ E₀ (J₀, E', J')).mp hsol
  exact congrArg Prod.fst heq

/-- Characterization of the effective operator as `classicalEffectiveOp hH σ` when `zBlock11 hH σ`
is invertible. -/
theorem isEffectiveOp_iff_eq_classicalEffectiveOp (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (h₁₁ : IsUnit (zBlock11 hH σ)) (σ_star : ↥U →L[𝕜] ↥U) :
    IsEffectiveOp hH σ σ_star ↔ σ_star = classicalEffectiveOp hH σ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isEffectiveOp_classicalEffectiveOp hH h₁₁⟩
  ext E₀
  have hsol := isZSolution_classicalZSol hH h₁₁ E₀
  have hj := h E₀ (classicalZSol hH σ E₀).1 (classicalZSol hH σ E₀).2.1
    (classicalZSol hH σ E₀).2.2 hsol
  exact congrArg Subtype.val hj.symm

/-- Existence and uniqueness of the bounded linear effective operator when `zBlock11 hH σ` is
invertible. -/
theorem existsUnique_effectiveOp_of_isUnit (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (h₁₁ : IsUnit (zBlock11 hH σ)) :
    ∃! σ_star : ↥U →L[𝕜] ↥U, IsEffectiveOp hH σ σ_star := by
  refine ⟨classicalEffectiveOp hH σ, isEffectiveOp_classicalEffectiveOp hH h₁₁, fun σ' hσ' ↦ ?_⟩
  exact (isEffectiveOp_iff_eq_classicalEffectiveOp hH h₁₁ σ').mp hσ'

/-! ### Section 2: Adjoint Equivariance and Self-Adjointness -/

/-- Invertibility of a bounded Hilbert-space endomorphism is preserved under taking adjoints. -/
theorem isUnit_adjoint {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [CompleteSpace E₁] {T : E₁ →L[𝕜] E₁} (hT : IsUnit T) : IsUnit (adjoint T) := by
  refine isUnit_iff_exists.mpr ⟨adjoint (Ring.inverse T), ?_, ?_⟩
  · rw [ContinuousLinearMap.mul_def, ← adjoint_comp, ← ContinuousLinearMap.mul_def,
      Ring.inverse_mul_cancel T hT, ContinuousLinearMap.one_def, adjoint_id]
  · rw [ContinuousLinearMap.mul_def, ← adjoint_comp, ← ContinuousLinearMap.mul_def,
      Ring.mul_inverse_cancel T hT, ContinuousLinearMap.one_def, adjoint_id]

/-- Adjoint commutes with `Ring.inverse` for invertible bounded Hilbert-space endomorphisms. -/
theorem adjoint_ringInverse {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [CompleteSpace E₁] {T : E₁ →L[𝕜] E₁} (hT : IsUnit T) :
    adjoint (Ring.inverse T) = Ring.inverse (adjoint T) := by
  have hTadj : IsUnit (adjoint T) := isUnit_adjoint hT
  have hR : adjoint T * adjoint (Ring.inverse T) = 1 := by
    rw [ContinuousLinearMap.mul_def, ← adjoint_comp, ← ContinuousLinearMap.mul_def,
      Ring.inverse_mul_cancel T hT, ContinuousLinearMap.one_def, adjoint_id]
  calc adjoint (Ring.inverse T)
      = 1 * adjoint (Ring.inverse T) := (one_mul _).symm
    _ = (Ring.inverse (adjoint T) * adjoint T) * adjoint (Ring.inverse T) := by
        rw [Ring.inverse_mul_cancel (adjoint T) hTadj]
    _ = Ring.inverse (adjoint T) * (adjoint T * adjoint (Ring.inverse T)) := mul_assoc _ _ _
    _ = Ring.inverse (adjoint T) := by rw [hR, mul_one]

/-- Invertibility of `zBlock11 hH σ` transfers to the adjoint `Z`-problem block
`zBlock11 hH (adjoint σ)`. -/
theorem isUnit_zBlock11_adjoint (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (h₁₁ : IsUnit (zBlock11 hH σ)) : IsUnit (zBlock11 hH (adjoint σ)) := by
  have := hH.completeSpace₁
  rw [zBlock11_adjoint hH σ]
  exact isUnit_adjoint h₁₁

/-- Adjoint equivariance `(σ^*)_* = (σ_*)^*` of the classical Schur-complement effective operator
when `zBlock11 hH σ` is invertible. -/
theorem classicalEffectiveOp_adjoint (hH : IsOrthogonalTriple U E J) [CompleteSpace ↥U]
    {σ : H →L[𝕜] H} (h₁₁ : IsUnit (zBlock11 hH σ)) :
    classicalEffectiveOp hH (adjoint σ) = adjoint (classicalEffectiveOp hH σ) := by
  have := hH.completeSpace₁
  rw [classicalEffectiveOp_def, classicalEffectiveOp_def, adjoint_opSchurComplement22,
    zBlock00_adjoint hH σ, zBlock01_adjoint hH σ, zBlock10_adjoint hH σ, zBlock11_adjoint hH σ,
    adjoint_ringInverse h₁₁]

/-- Self-adjointness (`IsSymmetric`) of `classicalEffectiveOp hH σ` under invertibility of
`zBlock11 hH σ` and symmetry of the upper-left `2 × 2` block `zBlockUpperLeft hH σ`. -/
theorem isSymmetric_classicalEffectiveOp (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (h₁₁ : IsUnit (zBlock11 hH σ))
    (hsa : (zBlockUpperLeft hH σ : WithLp 2 (↥U × ↥E) →ₗ[𝕜] WithLp 2 (↥U × ↥E)).IsSymmetric) :
    (classicalEffectiveOp hH σ : ↥U →ₗ[𝕜] ↥U).IsSymmetric := by
  have := hH.completeSpace₀
  have := hH.completeSpace₁
  rw [← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hsa ⊢
  obtain ⟨h00, h11sa, h01⟩ :=
    isSelfAdjoint_blockOp_iff.mp (by rwa [zBlockUpperLeft_def] at hsa)
  rw [isSelfAdjoint_iff', classicalEffectiveOp_def, adjoint_opSchurComplement22, h00.adjoint_eq,
    adjoint_ringInverse h₁₁, h11sa.adjoint_eq, h01, adjoint_adjoint]

/-- Self-adjointness (`IsSymmetric`) of `classicalEffectiveOp hH σ` when `σ` is self-adjoint and
`zBlock11 hH σ` is invertible. -/
theorem isSymmetric_classicalEffectiveOp_of_isSelfAdjoint (hH : IsOrthogonalTriple U E J)
    {σ : H →L[𝕜] H} (h₁₁ : IsUnit (zBlock11 hH σ)) (hσ : IsSelfAdjoint σ) :
    (classicalEffectiveOp hH σ : ↥U →ₗ[𝕜] ↥U).IsSymmetric :=
  isSymmetric_classicalEffectiveOp hH h₁₁ (isSymmetric_zBlockUpperLeft_of_isSelfAdjoint hH hσ)

/-! ### Section 3: Dirichlet Minimization Principle -/

/-- Symmetry (self-adjointness) of the `2 × 2` upper-left block `zBlockUpperLeft hH σ` on
`WithLp 2 (↥U × ↥E)` is equivalent to symmetry of the compression `zCompressionUpperLeft hH σ` on
`↥(U ⊔ E)`. -/
theorem isSymmetric_zBlockUpperLeft_iff_zCompressionUpperLeft (hH : IsOrthogonalTriple U E J)
    (σ : H →L[𝕜] H) :
    (zBlockUpperLeft hH σ : WithLp 2 (↥U × ↥E) →ₗ[𝕜] WithLp 2 (↥U × ↥E)).IsSymmetric ↔
      (zCompressionUpperLeft hH σ : ↥(U ⊔ E) →ₗ[𝕜] ↥(U ⊔ E)).IsSymmetric := by
  let e := hH.sup₀₁EquivWithLp
  have hconj := conj_sup₀₁EquivWithLp_zCompressionUpperLeft hH σ
  constructor
  · intro h x y
    calc ⟪zCompressionUpperLeft hH σ x, y⟫_𝕜
        = ⟪e (zCompressionUpperLeft hH σ (e.symm (e x))), e y⟫_𝕜 := by
          rw [e.symm_apply_apply, e.inner_map_map]
      _ = ⟪zBlockUpperLeft hH σ (e x), e y⟫_𝕜 := by rw [← hconj]; rfl
      _ = ⟪e x, zBlockUpperLeft hH σ (e y)⟫_𝕜 := h (e x) (e y)
      _ = ⟪e x, e (zCompressionUpperLeft hH σ (e.symm (e y)))⟫_𝕜 := by rw [← hconj]; rfl
      _ = ⟪x, zCompressionUpperLeft hH σ y⟫_𝕜 := by
          rw [e.symm_apply_apply, e.inner_map_map]
  · intro h p q
    calc ⟪zBlockUpperLeft hH σ p, q⟫_𝕜
        = ⟪e (zCompressionUpperLeft hH σ (e.symm p)), e (e.symm q)⟫_𝕜 := by
          rw [e.apply_symm_apply, ← hconj]; rfl
      _ = ⟪zCompressionUpperLeft hH σ (e.symm p), e.symm q⟫_𝕜 := e.inner_map_map _ _
      _ = ⟪e.symm p, zCompressionUpperLeft hH σ (e.symm q)⟫_𝕜 := h (e.symm p) (e.symm q)
      _ = ⟪e (e.symm p), e (zCompressionUpperLeft hH σ (e.symm q))⟫_𝕜 :=
          (e.inner_map_map _ _).symm
      _ = ⟪p, zBlockUpperLeft hH σ q⟫_𝕜 := by
          rw [e.apply_symm_apply, ← hconj]; rfl

/-- Quadratic-form bridge identifying `⟪E₀ + E', σ (E₀ + E')⟫_𝕜` on `H` with the `2 × 2` block
quadratic form of `zBlockUpperLeft hH σ` on `WithLp 2 (↥U × ↥E)`. -/
theorem inner_apply_add_coe_eq_zBlockUpperLeft (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (E₀ : ↥U) (E' : ↥E) :
    ⟪(E₀ : H) + (E' : H), σ ((E₀ : H) + (E' : H))⟫_𝕜 =
      ⟪WithLp.toLp 2 (E₀, E'), zBlockUpperLeft hH σ (WithLp.toLp 2 (E₀, E'))⟫_𝕜 := by
  have := hH.completeSpace₀
  have := hH.completeSpace₁
  have := hH.completeSpace_sup₀₁
  let p : WithLp 2 (↥U × ↥E) := WithLp.toLp 2 (E₀, E')
  have hp : ((hH.sup₀₁EquivWithLp.symm p : ↥(U ⊔ E)) : H) = (E₀ : H) + (E' : H) :=
    hH.sup₀₁EquivWithLp_symm_apply p
  calc ⟪(E₀ : H) + (E' : H), σ ((E₀ : H) + (E' : H))⟫_𝕜
      = ⟪(U ⊔ E).subtypeL (hH.sup₀₁EquivWithLp.symm p),
          σ ((U ⊔ E).subtypeL (hH.sup₀₁EquivWithLp.symm p))⟫_𝕜 := by
        simp only [Submodule.coe_subtypeL, Submodule.coe_subtype, hp]
    _ = ⟪hH.sup₀₁EquivWithLp.symm p,
          zCompressionUpperLeft hH σ (hH.sup₀₁EquivWithLp.symm p)⟫_𝕜 := by
        rw [zCompressionUpperLeft_def, comp_apply, comp_apply, adjoint_inner_right]
    _ = ⟪hH.sup₀₁EquivWithLp (hH.sup₀₁EquivWithLp.symm p),
          hH.sup₀₁EquivWithLp (zCompressionUpperLeft hH σ (hH.sup₀₁EquivWithLp.symm p))⟫_𝕜 :=
        (hH.sup₀₁EquivWithLp.inner_map_map _ _).symm
    _ = ⟪p, zBlockUpperLeft hH σ p⟫_𝕜 := by
        rw [hH.sup₀₁EquivWithLp.apply_symm_apply,
          ← conj_sup₀₁EquivWithLp_zCompressionUpperLeft hH σ]
        rfl

/-- Dirichlet minimization principle (`ComplexOrder`) under symmetry of `zBlockUpperLeft hH σ`,
`0 ≤ zBlock11 hH σ`, and `IsUnit (zBlock11 hH σ)`. -/
theorem isLeast_inner_classicalEffectiveOp (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hsa : (zBlockUpperLeft hH σ : WithLp 2 (↥U × ↥E) →ₗ[𝕜] WithLp 2 (↥U × ↥E)).IsSymmetric)
    (h₁₁_pos : 0 ≤ zBlock11 hH σ) (h₁₁_unit : IsUnit (zBlock11 hH σ)) (E₀ : ↥U) :
    IsLeast (Set.range fun E' : ↥E ↦ ⟪(E₀ : H) + (E' : H), σ ((E₀ : H) + (E' : H))⟫_𝕜)
      ⟪E₀, classicalEffectiveOp hH σ E₀⟫_𝕜 := by
  have := hH.completeSpace₀
  have := hH.completeSpace₁
  have hsa' : IsSelfAdjoint (zBlockUpperLeft hH σ) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hsa
  have h := isLeast_inner_opSchurComplement22 (A := zBlockUpperLeft hH σ) hsa'
    (by simpa using h₁₁_unit) (by simpa using h₁₁_pos) E₀
  simp only [blockEntry11_zBlockUpperLeft, blockEntry12_zBlockUpperLeft,
    blockEntry21_zBlockUpperLeft, blockEntry22_zBlockUpperLeft, ← classicalEffectiveOp_def] at h
  simpa only [inner_apply_add_coe_eq_zBlockUpperLeft hH σ E₀] using h

/-- Real-part (`RCLike.re`) Dirichlet minimization principle under symmetry of
`zBlockUpperLeft hH σ`, `0 ≤ zBlock11 hH σ`, and `IsUnit (zBlock11 hH σ)`. -/
theorem isLeast_re_inner_classicalEffectiveOp (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hsa : (zBlockUpperLeft hH σ : WithLp 2 (↥U × ↥E) →ₗ[𝕜] WithLp 2 (↥U × ↥E)).IsSymmetric)
    (h₁₁_pos : 0 ≤ zBlock11 hH σ) (h₁₁_unit : IsUnit (zBlock11 hH σ)) (E₀ : ↥U) :
    IsLeast (Set.range fun E' : ↥E ↦ RCLike.re ⟪(E₀ : H) + (E' : H), σ ((E₀ : H) + (E' : H))⟫_𝕜)
      (RCLike.re ⟪E₀, classicalEffectiveOp hH σ E₀⟫_𝕜) := by
  have := hH.completeSpace₀
  have := hH.completeSpace₁
  have hsa' : IsSelfAdjoint (zBlockUpperLeft hH σ) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hsa
  have h := isLeast_re_inner_opSchurComplement22 (A := zBlockUpperLeft hH σ) hsa'
    (by simpa using h₁₁_unit) (by simpa using h₁₁_pos) E₀
  simp only [blockEntry11_zBlockUpperLeft, blockEntry12_zBlockUpperLeft,
    blockEntry21_zBlockUpperLeft, blockEntry22_zBlockUpperLeft, ← classicalEffectiveOp_def] at h
  simpa only [inner_apply_add_coe_eq_zBlockUpperLeft hH σ E₀] using h

/-- Unique minimizer characterization `E' = -σ₁₁⁻¹ (σ₁₀ E₀)` in the Dirichlet minimization
principle (`ComplexOrder`). -/
theorem inner_add_eq_classicalEffectiveOp_iff (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hsa : (zBlockUpperLeft hH σ : WithLp 2 (↥U × ↥E) →ₗ[𝕜] WithLp 2 (↥U × ↥E)).IsSymmetric)
    (h₁₁_pos : 0 ≤ zBlock11 hH σ) (h₁₁_unit : IsUnit (zBlock11 hH σ)) (E₀ : ↥U) (E' : ↥E) :
    ⟪(E₀ : H) + (E' : H), σ ((E₀ : H) + (E' : H))⟫_𝕜 =
      ⟪E₀, classicalEffectiveOp hH σ E₀⟫_𝕜 ↔
      E' = -Ring.inverse (zBlock11 hH σ) (zBlock10 hH σ E₀) := by
  have := hH.completeSpace₀
  have := hH.completeSpace₁
  have hsa' : IsSelfAdjoint (zBlockUpperLeft hH σ) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hsa
  have h := inner_apply_toLp_eq_opSchurComplement22_iff (A := zBlockUpperLeft hH σ) hsa'
    (by simpa using h₁₁_unit) (by simpa using h₁₁_pos) E₀ E'
  simp only [blockEntry11_zBlockUpperLeft, blockEntry12_zBlockUpperLeft,
    blockEntry21_zBlockUpperLeft, blockEntry22_zBlockUpperLeft, ← classicalEffectiveOp_def] at h
  simpa only [inner_apply_add_coe_eq_zBlockUpperLeft hH σ E₀ E'] using h

/-- Real-part (`RCLike.re`) unique minimizer characterization `E' = -σ₁₁⁻¹ (σ₁₀ E₀)` in the
Dirichlet minimization principle. -/
theorem re_inner_add_eq_classicalEffectiveOp_iff (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hsa : (zBlockUpperLeft hH σ : WithLp 2 (↥U × ↥E) →ₗ[𝕜] WithLp 2 (↥U × ↥E)).IsSymmetric)
    (h₁₁_pos : 0 ≤ zBlock11 hH σ) (h₁₁_unit : IsUnit (zBlock11 hH σ)) (E₀ : ↥U) (E' : ↥E) :
    RCLike.re ⟪(E₀ : H) + (E' : H), σ ((E₀ : H) + (E' : H))⟫_𝕜 =
      RCLike.re ⟪E₀, classicalEffectiveOp hH σ E₀⟫_𝕜 ↔
      E' = -Ring.inverse (zBlock11 hH σ) (zBlock10 hH σ E₀) := by
  have := hH.completeSpace₀
  have := hH.completeSpace₁
  have hsa' : IsSelfAdjoint (zBlockUpperLeft hH σ) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hsa
  have h := re_inner_apply_toLp_eq_opSchurComplement22_iff (A := zBlockUpperLeft hH σ) hsa'
    (by simpa using h₁₁_unit) (by simpa using h₁₁_pos) E₀ E'
  simp only [blockEntry11_zBlockUpperLeft, blockEntry12_zBlockUpperLeft,
    blockEntry21_zBlockUpperLeft, blockEntry22_zBlockUpperLeft, ← classicalEffectiveOp_def] at h
  simpa only [inner_apply_add_coe_eq_zBlockUpperLeft hH σ E₀ E'] using h

/-- `classicalEffectiveOp hH σ` is the unique self-adjoint (`IsSymmetric`) operator on `↥U`
satisfying the Dirichlet minimization principle. -/
theorem existsUnique_isSymmetric_dirichletMin (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hsa : (zBlockUpperLeft hH σ : WithLp 2 (↥U × ↥E) →ₗ[𝕜] WithLp 2 (↥U × ↥E)).IsSymmetric)
    (h₁₁_pos : 0 ≤ zBlock11 hH σ) (h₁₁_unit : IsUnit (zBlock11 hH σ)) :
    ∃! T : ↥U →L[𝕜] ↥U, (T : ↥U →ₗ[𝕜] ↥U).IsSymmetric ∧
      ∀ E₀ : ↥U, IsLeast
        (Set.range fun E' : ↥E ↦ ⟪(E₀ : H) + (E' : H), σ ((E₀ : H) + (E' : H))⟫_𝕜)
        ⟪E₀, T E₀⟫_𝕜 := by
  have := hH.completeSpace₀
  have := hH.completeSpace₁
  have hsa' : IsSelfAdjoint (zBlockUpperLeft hH σ) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hsa
  have h := existsUnique_isSelfAdjoint_isLeast_opSchurComplement22 (A := zBlockUpperLeft hH σ) hsa'
    (by simpa using h₁₁_unit) (by simpa using h₁₁_pos)
  simp_rw [← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric,
    inner_apply_add_coe_eq_zBlockUpperLeft hH σ]
  exact h

/-- Loewner upper bound `σ_* ≤ σ₀₀` for the classical effective operator under symmetry of
`zBlockUpperLeft hH σ`, `0 ≤ zBlock11 hH σ`, and `IsUnit (zBlock11 hH σ)`. -/
theorem classicalEffectiveOp_le_zBlock00 (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hsa : (zBlockUpperLeft hH σ : WithLp 2 (↥U × ↥E) →ₗ[𝕜] WithLp 2 (↥U × ↥E)).IsSymmetric)
    (h₁₁_pos : 0 ≤ zBlock11 hH σ) (h₁₁_unit : IsUnit (zBlock11 hH σ)) :
    classicalEffectiveOp hH σ ≤ zBlock00 hH σ := by
  have := hH.completeSpace₀
  have := hH.completeSpace₁
  have hsa' : IsSelfAdjoint (zBlockUpperLeft hH σ) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hsa
  have h := opSchurComplement22_le_blockEntry11 (A := zBlockUpperLeft hH σ) hsa'
    (by simpa using h₁₁_unit) (by simpa using h₁₁_pos)
  simpa only [blockEntry11_zBlockUpperLeft, blockEntry12_zBlockUpperLeft,
    blockEntry21_zBlockUpperLeft, blockEntry22_zBlockUpperLeft, ← classicalEffectiveOp_def] using h

/-- Verbatim classical Dirichlet minimization principle under `IsSelfAdjoint σ`,
`0 ≤ zBlock11 hH σ`, and `IsUnit (zBlock11 hH σ)`. -/
theorem isLeast_inner_classicalEffectiveOp_of_isSelfAdjoint (hH : IsOrthogonalTriple U E J)
    {σ : H →L[𝕜] H} (hσ : IsSelfAdjoint σ) (h₁₁_pos : 0 ≤ zBlock11 hH σ)
    (h₁₁_unit : IsUnit (zBlock11 hH σ)) (E₀ : ↥U) :
    IsLeast (Set.range fun E' : ↥E ↦ ⟪(E₀ : H) + (E' : H), σ ((E₀ : H) + (E' : H))⟫_𝕜)
      ⟪E₀, classicalEffectiveOp hH σ E₀⟫_𝕜 :=
  isLeast_inner_classicalEffectiveOp hH (isSymmetric_zBlockUpperLeft_of_isSelfAdjoint hH hσ)
    h₁₁_pos h₁₁_unit E₀

/-- Verbatim unique minimizer characterization under `IsSelfAdjoint σ`, `0 ≤ zBlock11 hH σ`, and
`IsUnit (zBlock11 hH σ)`. -/
theorem inner_add_eq_classicalEffectiveOp_iff_of_isSelfAdjoint (hH : IsOrthogonalTriple U E J)
    {σ : H →L[𝕜] H} (hσ : IsSelfAdjoint σ) (h₁₁_pos : 0 ≤ zBlock11 hH σ)
    (h₁₁_unit : IsUnit (zBlock11 hH σ)) (E₀ : ↥U) (E' : ↥E) :
    ⟪(E₀ : H) + (E' : H), σ ((E₀ : H) + (E' : H))⟫_𝕜 =
      ⟪E₀, classicalEffectiveOp hH σ E₀⟫_𝕜 ↔
      E' = -Ring.inverse (zBlock11 hH σ) (zBlock10 hH σ E₀) :=
  inner_add_eq_classicalEffectiveOp_iff hH (isSymmetric_zBlockUpperLeft_of_isSelfAdjoint hH hσ)
    h₁₁_pos h₁₁_unit E₀ E'

/-- Verbatim unique self-adjoint (`IsSymmetric`) operator characterization of
`classicalEffectiveOp hH σ` under `IsSelfAdjoint σ`, `0 ≤ zBlock11 hH σ`, and
`IsUnit (zBlock11 hH σ)`. -/
theorem existsUnique_isSymmetric_dirichletMin_of_isSelfAdjoint (hH : IsOrthogonalTriple U E J)
    {σ : H →L[𝕜] H} (hσ : IsSelfAdjoint σ) (h₁₁_pos : 0 ≤ zBlock11 hH σ)
    (h₁₁_unit : IsUnit (zBlock11 hH σ)) :
    ∃! T : ↥U →L[𝕜] ↥U, (T : ↥U →ₗ[𝕜] ↥U).IsSymmetric ∧
      ∀ E₀ : ↥U, IsLeast
        (Set.range fun E' : ↥E ↦ ⟪(E₀ : H) + (E' : H), σ ((E₀ : H) + (E' : H))⟫_𝕜)
        ⟪E₀, T E₀⟫_𝕜 :=
  existsUnique_isSymmetric_dirichletMin hH (isSymmetric_zBlockUpperLeft_of_isSelfAdjoint hH hσ)
    h₁₁_pos h₁₁_unit

/-- Verbatim Loewner upper bound `σ_* ≤ σ₀₀` under `IsSelfAdjoint σ`, `0 ≤ zBlock11 hH σ`, and
`IsUnit (zBlock11 hH σ)`. -/
theorem classicalEffectiveOp_le_zBlock00_of_isSelfAdjoint (hH : IsOrthogonalTriple U E J)
    {σ : H →L[𝕜] H} (hσ : IsSelfAdjoint σ) (h₁₁_pos : 0 ≤ zBlock11 hH σ)
    (h₁₁_unit : IsUnit (zBlock11 hH σ)) :
    classicalEffectiveOp hH σ ≤ zBlock00 hH σ :=
  classicalEffectiveOp_le_zBlock00 hH (isSymmetric_zBlockUpperLeft_of_isSelfAdjoint hH hσ)
    h₁₁_pos h₁₁_unit

/-! ### Section 4: Loewner Positivity and Coercive Invertibility Transfer -/

private lemma compression_nonneg {M : Submodule 𝕜 H} [CompleteSpace ↥M] {σ : H →L[𝕜] H}
    (hσ : 0 ≤ σ) : 0 ≤ M.subtypeL.adjoint ∘L σ ∘L M.subtypeL :=
  nonneg_iff_isPositive.mpr ((nonneg_iff_isPositive.mp hσ).adjoint_conj M.subtypeL)

private lemma compression_isUnit_of_nonneg_of_isUnit {M : Submodule 𝕜 H} [CompleteSpace ↥M]
    {σ : H →L[𝕜] H} (hσ : 0 ≤ σ) (hσ_unit : IsUnit σ) :
    IsUnit (M.subtypeL.adjoint ∘L σ ∘L M.subtypeL) := by
  have hsp : IsStrictlyPositive σ := IsStrictlyPositive.iff_of_unital.mpr ⟨hσ, hσ_unit⟩
  obtain ⟨_, c, hc, hcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hsp
  have hcomp_pos : 0 ≤ M.subtypeL.adjoint ∘L σ ∘L M.subtypeL := compression_nonneg hσ
  have hcomp_sa : IsSelfAdjoint (M.subtypeL.adjoint ∘L σ ∘L M.subtypeL) :=
    (nonneg_iff_isPositive.mp hcomp_pos).isSelfAdjoint
  have hcomp_sp : IsStrictlyPositive (M.subtypeL.adjoint ∘L σ ∘L M.subtypeL) := by
    refine isStrictlyPositive_iff_exists_coercive.mpr ⟨hcomp_sa, c, hc, fun m ↦ ?_⟩
    have hm := hcoer (m : H)
    rw [Submodule.norm_coe] at hm
    simpa only [comp_apply, adjoint_inner_right, Submodule.coe_subtypeL,
      Submodule.coe_subtype] using hm
  exact hcomp_sp.isUnit

/-- Positivity `0 ≤ σ` transfers to the `(0, 0)` diagonal block `zBlock00 hH σ`. -/
theorem zBlock00_nonneg (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H} (hσ : 0 ≤ σ) :
    0 ≤ zBlock00 hH σ := by
  have := hH.completeSpace₀
  exact compression_nonneg hσ

/-- Positivity `0 ≤ σ` transfers to the `(1, 1)` diagonal block `zBlock11 hH σ`. -/
theorem zBlock11_nonneg (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H} (hσ : 0 ≤ σ) :
    0 ≤ zBlock11 hH σ := by
  have := hH.completeSpace₁
  exact compression_nonneg hσ

/-- Positivity `0 ≤ σ` transfers to the `(2, 2)` diagonal block `zBlock22 hH σ`. -/
theorem zBlock22_nonneg (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H} (hσ : 0 ≤ σ) :
    0 ≤ zBlock22 hH σ := by
  have := hH.completeSpace₂
  exact compression_nonneg hσ

/-- When `0 ≤ σ` and `zBlock11 hH σ` is invertible, `0 ≤ classicalEffectiveOp hH σ`. -/
theorem classicalEffectiveOp_nonneg (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hσ : 0 ≤ σ) (h₁₁ : IsUnit (zBlock11 hH σ)) :
    0 ≤ classicalEffectiveOp hH σ := by
  have := hH.completeSpace₀
  have hσ_pos : σ.IsPositive := nonneg_iff_isPositive.mp hσ
  have hsa : IsSelfAdjoint (classicalEffectiveOp hH σ) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (isSymmetric_classicalEffectiveOp_of_isSelfAdjoint hH h₁₁ hσ_pos.isSelfAdjoint)
  refine nonneg_iff_isPositive.mpr (isPositive_def'.mpr ⟨hsa, fun E₀ ↦ ?_⟩)
  rw [reApplyInnerSelf, inner_re_symm]
  obtain ⟨E', hE'⟩ := (isLeast_re_inner_classicalEffectiveOp hH
    (isSymmetric_zBlockUpperLeft_of_isSelfAdjoint hH hσ_pos.isSelfAdjoint)
    (zBlock11_nonneg hH hσ) h₁₁ E₀).1
  rw [← hE']
  exact hσ_pos.re_inner_nonneg_right _

/-- When `0 ≤ σ` and `zBlock11 hH σ` is invertible, `classicalEffectiveOp hH σ` is symmetric
(self-adjoint) and positive semidefinite. -/
theorem isSymmetric_and_nonneg_classicalEffectiveOp (hH : IsOrthogonalTriple U E J)
    {σ : H →L[𝕜] H} (hσ : 0 ≤ σ) (h₁₁ : IsUnit (zBlock11 hH σ)) :
    (classicalEffectiveOp hH σ : ↥U →ₗ[𝕜] ↥U).IsSymmetric ∧ 0 ≤ classicalEffectiveOp hH σ :=
  ⟨isSymmetric_classicalEffectiveOp_of_isSelfAdjoint hH h₁₁
    (nonneg_iff_isPositive.mp hσ).isSelfAdjoint,
    classicalEffectiveOp_nonneg hH hσ h₁₁⟩

/-- When `0 ≤ σ` and `σ` is invertible, `zBlock00 hH σ` is invertible. -/
theorem isUnit_zBlock00_of_nonneg_of_isUnit (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hσ : 0 ≤ σ) (hσ_unit : IsUnit σ) : IsUnit (zBlock00 hH σ) := by
  have := hH.completeSpace₀
  exact compression_isUnit_of_nonneg_of_isUnit hσ hσ_unit

/-- When `0 ≤ σ` and `σ` is invertible, `zBlock11 hH σ` is invertible. -/
theorem isUnit_zBlock11_of_nonneg_of_isUnit (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hσ : 0 ≤ σ) (hσ_unit : IsUnit σ) : IsUnit (zBlock11 hH σ) := by
  have := hH.completeSpace₁
  exact compression_isUnit_of_nonneg_of_isUnit hσ hσ_unit

/-- When `0 ≤ σ` and `σ` is invertible, `zBlock22 hH σ` is invertible. -/
theorem isUnit_zBlock22_of_nonneg_of_isUnit (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hσ : 0 ≤ σ) (hσ_unit : IsUnit σ) : IsUnit (zBlock22 hH σ) := by
  have := hH.completeSpace₂
  exact compression_isUnit_of_nonneg_of_isUnit hσ hσ_unit

/-- When `0 ≤ σ` and `σ` is invertible, `0 ≤ zBlock00 hH σ` and `IsUnit (zBlock00 hH σ)`. -/
theorem zBlock00_nonneg_and_isUnit (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hσ : 0 ≤ σ) (hσ_unit : IsUnit σ) : 0 ≤ zBlock00 hH σ ∧ IsUnit (zBlock00 hH σ) :=
  ⟨zBlock00_nonneg hH hσ, isUnit_zBlock00_of_nonneg_of_isUnit hH hσ hσ_unit⟩

/-- When `0 ≤ σ` and `σ` is invertible, `0 ≤ zBlock11 hH σ` and `IsUnit (zBlock11 hH σ)`. -/
theorem zBlock11_nonneg_and_isUnit (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hσ : 0 ≤ σ) (hσ_unit : IsUnit σ) : 0 ≤ zBlock11 hH σ ∧ IsUnit (zBlock11 hH σ) :=
  ⟨zBlock11_nonneg hH hσ, isUnit_zBlock11_of_nonneg_of_isUnit hH hσ hσ_unit⟩

/-- When `0 ≤ σ` and `σ` is invertible, `0 ≤ zBlock22 hH σ` and `IsUnit (zBlock22 hH σ)`. -/
theorem zBlock22_nonneg_and_isUnit (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hσ : 0 ≤ σ) (hσ_unit : IsUnit σ) : 0 ≤ zBlock22 hH σ ∧ IsUnit (zBlock22 hH σ) :=
  ⟨zBlock22_nonneg hH hσ, isUnit_zBlock22_of_nonneg_of_isUnit hH hσ hσ_unit⟩

/-- When `0 ≤ σ` and `σ` is invertible, `classicalEffectiveOp hH σ` is invertible. -/
theorem isUnit_classicalEffectiveOp_of_nonneg_of_isUnit (hH : IsOrthogonalTriple U E J)
    {σ : H →L[𝕜] H} (hσ : 0 ≤ σ) (hσ_unit : IsUnit σ) :
    IsUnit (classicalEffectiveOp hH σ) := by
  have := hH.completeSpace₀
  have h₁₁ : IsUnit (zBlock11 hH σ) := isUnit_zBlock11_of_nonneg_of_isUnit hH hσ hσ_unit
  have hsp : IsStrictlyPositive σ := IsStrictlyPositive.iff_of_unital.mpr ⟨hσ, hσ_unit⟩
  obtain ⟨hσ_sa, c, hc, hcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hsp
  have hsa_eff : IsSelfAdjoint (classicalEffectiveOp hH σ) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (isSymmetric_classicalEffectiveOp_of_isSelfAdjoint hH h₁₁ hσ_sa)
  have hsp_eff : IsStrictlyPositive (classicalEffectiveOp hH σ) := by
    refine isStrictlyPositive_iff_exists_coercive.mpr ⟨hsa_eff, c, hc, fun E₀ ↦ ?_⟩
    obtain ⟨E', hE'⟩ := (isLeast_re_inner_classicalEffectiveOp hH
      (isSymmetric_zBlockUpperLeft_of_isSelfAdjoint hH hσ_sa)
      (zBlock11_nonneg hH hσ) h₁₁ E₀).1
    dsimp only at hE'
    rw [← hE']
    have horth : ⟪(E₀ : H), (E' : H)⟫_𝕜 = 0 := hH.isOrtho₀₁.inner_eq E₀.2 E'.2
    have hpyth : ‖(E₀ : H)‖ ^ 2 ≤ ‖(E₀ : H) + (E' : H)‖ ^ 2 := by
      rw [sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
      linarith [mul_self_nonneg ‖(E' : H)‖]
    have hle : c * ‖E₀‖ ^ 2 ≤ c * ‖(E₀ : H) + (E' : H)‖ ^ 2 := by
      rw [← Submodule.norm_coe]
      exact mul_le_mul_of_nonneg_left hpyth hc.le
    exact hle.trans (hcoer ((E₀ : H) + (E' : H)))
  exact hsp_eff.isUnit

/-- Combined positivity and invertibility transfer for `zBlock00`, `zBlock11`, `zBlock22`, and
`classicalEffectiveOp` when `0 ≤ σ` and `IsUnit σ`. -/
theorem nonneg_and_isUnit_blocks_and_classicalEffectiveOp (hH : IsOrthogonalTriple U E J)
    {σ : H →L[𝕜] H} (hσ : 0 ≤ σ) (hσ_unit : IsUnit σ) :
    (0 ≤ zBlock00 hH σ ∧ IsUnit (zBlock00 hH σ)) ∧
    (0 ≤ zBlock11 hH σ ∧ IsUnit (zBlock11 hH σ)) ∧
    (0 ≤ zBlock22 hH σ ∧ IsUnit (zBlock22 hH σ)) ∧
    (0 ≤ classicalEffectiveOp hH σ ∧ IsUnit (classicalEffectiveOp hH σ)) :=
  ⟨zBlock00_nonneg_and_isUnit hH hσ hσ_unit,
    zBlock11_nonneg_and_isUnit hH hσ hσ_unit,
    zBlock22_nonneg_and_isUnit hH hσ hσ_unit,
    ⟨classicalEffectiveOp_nonneg hH hσ (isUnit_zBlock11_of_nonneg_of_isUnit hH hσ hσ_unit),
      isUnit_classicalEffectiveOp_of_nonneg_of_isUnit hH hσ hσ_unit⟩⟩

/-! ### Section 5: Classical and Relaxed Hypothesis Hierarchy -/

/-- Strong classical hypothesis `(H1)`: `0 ≤ σ` and `σ` is invertible. -/
def IsClassicalHypH1 (_hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) : Prop :=
  0 ≤ σ ∧ IsUnit σ

omit [CompleteSpace H] in
theorem isClassicalHypH1_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    IsClassicalHypH1 hH σ = (0 ≤ σ ∧ IsUnit σ) := by
  rw [IsClassicalHypH1]

omit [CompleteSpace H] in
@[simp, grind =]
theorem isClassicalHypH1_iff (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    IsClassicalHypH1 hH σ ↔ 0 ≤ σ ∧ IsUnit σ := by
  rw [IsClassicalHypH1]

/-- Classical block-invertibility hypothesis `(H2)`: `σ` is self-adjoint, `0 ≤ σ₁₁`, and `σ₁₁` is
invertible. -/
def IsClassicalHypH2 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) : Prop :=
  IsSelfAdjoint σ ∧ 0 ≤ zBlock11 hH σ ∧ IsUnit (zBlock11 hH σ)

theorem isClassicalHypH2_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    IsClassicalHypH2 hH σ = (IsSelfAdjoint σ ∧ 0 ≤ zBlock11 hH σ ∧ IsUnit (zBlock11 hH σ)) := by
  rw [IsClassicalHypH2]

@[simp, grind =]
theorem isClassicalHypH2_iff (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    IsClassicalHypH2 hH σ ↔ IsSelfAdjoint σ ∧ 0 ≤ zBlock11 hH σ ∧ IsUnit (zBlock11 hH σ) := by
  rw [IsClassicalHypH2]

/-- Relaxed upper-left block hypothesis `(H3)`: `zBlockUpperLeft hH σ` is symmetric
(self-adjoint), `0 ≤ σ₁₁`, and `ker σ₁₁ ≤ ker σ₀₁`. -/
def IsRelaxedHypH3 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) : Prop :=
  (zBlockUpperLeft hH σ : WithLp 2 (↥U × ↥E) →ₗ[𝕜] WithLp 2 (↥U × ↥E)).IsSymmetric ∧
    0 ≤ zBlock11 hH σ ∧
    LinearMap.ker (zBlock11 hH σ).toLinearMap ≤ LinearMap.ker (zBlock01 hH σ).toLinearMap

theorem isRelaxedHypH3_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    IsRelaxedHypH3 hH σ =
      ((zBlockUpperLeft hH σ : WithLp 2 (↥U × ↥E) →ₗ[𝕜] WithLp 2 (↥U × ↥E)).IsSymmetric ∧
        0 ≤ zBlock11 hH σ ∧
        LinearMap.ker (zBlock11 hH σ).toLinearMap ≤ LinearMap.ker (zBlock01 hH σ).toLinearMap) := by
  rw [IsRelaxedHypH3]

@[simp, grind =]
theorem isRelaxedHypH3_iff (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    IsRelaxedHypH3 hH σ ↔
      (zBlockUpperLeft hH σ : WithLp 2 (↥U × ↥E) →ₗ[𝕜] WithLp 2 (↥U × ↥E)).IsSymmetric ∧
        0 ≤ zBlock11 hH σ ∧
        LinearMap.ker (zBlock11 hH σ).toLinearMap ≤ LinearMap.ker (zBlock01 hH σ).toLinearMap := by
  rw [IsRelaxedHypH3]

/-- When `0 ≤ σ`, block positivity implies `ker σ₁₁ ≤ ker σ₀₁` without assuming invertibility of
`σ₁₁`. -/
theorem ker_zBlock11_le_ker_zBlock01_of_nonneg (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (hσ : 0 ≤ σ) :
    LinearMap.ker (zBlock11 hH σ).toLinearMap ≤ LinearMap.ker (zBlock01 hH σ).toLinearMap := by
  have := hH.completeSpace₀
  have := hH.completeSpace₁
  have h := ker_blockEntry22_le_ker_blockEntry12_of_nonneg (zBlockUpperLeft_nonneg hH hσ)
  rwa [blockEntry22_zBlockUpperLeft, blockEntry12_zBlockUpperLeft] at h

/-- When `0 ≤ σ`, block positivity implies `closure (range σ₁₀) ≤ closure (range σ₁₁)`. -/
theorem topologicalClosure_range_zBlock10_le_of_nonneg (hH : IsOrthogonalTriple U E J)
    {σ : H →L[𝕜] H} (hσ : 0 ≤ σ) :
    (LinearMap.range (zBlock10 hH σ).toLinearMap).topologicalClosure ≤
      (LinearMap.range (zBlock11 hH σ).toLinearMap).topologicalClosure := by
  have := hH.completeSpace₀
  have := hH.completeSpace₁
  have h := topologicalClosure_range_blockEntry21_le_of_nonneg (zBlockUpperLeft_nonneg hH hσ)
  rwa [blockEntry21_zBlockUpperLeft, blockEntry22_zBlockUpperLeft] at h

/-- Unconditional implication `(H2) → (H3)`: invertibility of `σ₁₁` implies `ker σ₁₁ = ⊥`. -/
theorem isClassicalHypH2_imp_isRelaxedHypH3 (hH : IsOrthogonalTriple U E J) {σ : H →L[𝕜] H}
    (h2 : IsClassicalHypH2 hH σ) : IsRelaxedHypH3 hH σ := by
  obtain ⟨hσ_sa, h11_pos, h11_unit⟩ := (isClassicalHypH2_iff hH σ).mp h2
  rw [isRelaxedHypH3_iff]
  refine ⟨isSymmetric_zBlockUpperLeft_of_isSelfAdjoint hH hσ_sa, h11_pos, ?_⟩
  intro e he
  rw [LinearMap.mem_ker, coe_coe] at he
  have he0 : e = 0 := by
    simpa only [mul_apply_eq_comp, comp_apply, he, map_zero, one_apply_eq_self] using
      (DFunLike.congr_fun (Ring.inverse_mul_cancel (zBlock11 hH σ) h11_unit) e).symm
  rw [he0]
  exact Submodule.zero_mem _

/-- Implication `(H1) → (H2) ∧ (H3)`. -/
theorem isClassicalHypH1_imp_isClassicalHypH2_and_isRelaxedHypH3 (hH : IsOrthogonalTriple U E J)
    {σ : H →L[𝕜] H} (h1 : IsClassicalHypH1 hH σ) :
    IsClassicalHypH2 hH σ ∧ IsRelaxedHypH3 hH σ := by
  obtain ⟨hσ, hσ_unit⟩ := (isClassicalHypH1_iff hH σ).mp h1
  have h2 : IsClassicalHypH2 hH σ := (isClassicalHypH2_iff hH σ).mpr
    ⟨(nonneg_iff_isPositive.mp hσ).isSelfAdjoint, zBlock11_nonneg hH hσ,
      isUnit_zBlock11_of_nonneg_of_isUnit hH hσ hσ_unit⟩
  exact ⟨h2, isClassicalHypH2_imp_isRelaxedHypH3 hH h2⟩

/-- Under `0 ≤ σ`, `(H1) → (H2)` and `(H2) → (H3)` (also provable directly via block-positivity
kernel inclusion `ker_zBlock11_le_ker_zBlock01_of_nonneg`). -/
theorem isClassicalHypH2_imp_isRelaxedHypH3_of_nonneg (hH : IsOrthogonalTriple U E J)
    {σ : H →L[𝕜] H} (hσ : 0 ≤ σ) :
    (IsClassicalHypH1 hH σ → IsClassicalHypH2 hH σ) ∧
      (IsClassicalHypH2 hH σ → IsRelaxedHypH3 hH σ) :=
  ⟨fun h1 ↦ (isClassicalHypH1_imp_isClassicalHypH2_and_isRelaxedHypH3 hH h1).1,
    fun h2 ↦ by
      obtain ⟨hσ_sa, h11_pos, _⟩ := (isClassicalHypH2_iff hH σ).mp h2
      exact (isRelaxedHypH3_iff hH σ).mpr
        ⟨isSymmetric_zBlockUpperLeft_of_isSelfAdjoint hH hσ_sa, h11_pos,
          ker_zBlock11_le_ker_zBlock01_of_nonneg hH hσ⟩⟩

end ClassicalZProblem

end Papers.arxiv_2210_05761
