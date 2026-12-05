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

public import PaperLib.Analysis.InnerProductSpace.OrthogonalSum
public import Papers.arxiv_2210_05761.VectorSpaceZProblem

import Mathlib.Analysis.Matrix.Hermitian

/-!
# Hilbert-Space Orthogonal Triple Z-Problems and Effective Operators

Orthogonal triple decompositions `H = U ⊕⊥ E ⊕⊥ J` of Hilbert spaces, bounded `3 × 3` and `2 × 2`
upper-left block operator compressions, adjoint transposition and Loewner positivity transfer, the
Hilbert-space `Z`-problem and effective operators, the finite-dimensional four-way characterization
under self-adjointness of the upper-left `2 × 2` block, and concrete non-vacuity witnesses on
`EuclideanSpace ℂ (Fin 3)` and `EuclideanSpace ℂ (Fin 4)`, formalized under standard Lean axioms.

## Main declarations

* `IsOrthogonalTriple`, `IsOrthogonalTriple.orthoTo₀`--`orthoTo₂`,
  `IsOrthogonalTriple.orthoProj₀`--`orthoProj₂`,
  `IsOrthogonalTriple.equivWithLp`, `IsOrthogonalTriple.sup₀₁EquivWithLp`:
  Hilbert-space orthogonal triple decompositions `H = U ⊕⊥ E ⊕⊥ J` and unitary equivalences.
* `zBlock00`--`zBlock22`,
  `zBlockUpperLeft`, `zCompressionUpperLeft`,
  `isSymmetric_zBlockUpperLeft_iff`,
  `zBlockUpperLeft_nonneg`: bounded `3 × 3` and `2 × 2` upper-left Hilbert
  blocks, compression equivalence on `↥(U ⊔ E)`, adjoint transposition, and positivity transfer.
* `IsZSolution`, `IsEffectiveOp`,
  `effectiveOp_finiteDimensional_tfae`,
  `effectiveOpOfKerLeKer`,
  `existsUnique_effectiveOp_of_ker_le_ker`: Hilbert-space `Z`-problem,
  effective operators, and the finite-dimensional four-way characterization under self-adjointness
  of the upper-left `2 × 2` block.
* `exists_hilbertZProblem_fin3_witness`,
  `exists_singularZBlock11_fin4_witness`: joint non-vacuity witnesses on
  `EuclideanSpace ℂ (Fin 3)` and `EuclideanSpace ℂ (Fin 4)`, formalized under standard Lean axioms.

## Source correspondence

Cites `aipsamp.tex` (`arXiv:2210.05761`):
* `DefZProbMain` (`DefZProb`, `DefZProbHOrthTri`, `DefZProbEq`, `DefZProbEffOp`),
  `3b3BlockOpReprOfSigma`, `DefOfSigmaSubblocks`, `DefAltSigma11Subblock`,
  `ZProbEquivFormPart1`--`ZProbEquivFormPart3`, and `def:HilbertSpaceOrthoZProb`:
  `IsOrthogonalTriple`, `zBlock00`--`zBlock22`,
  `zBlockUpperLeft`, `IsZSolution`,
  `isZSolution_iff_blocks`, `IsEffectiveOp`.
* `cor:KeyResultAppendixComposites` (`WeakAssumpKeyResultAppendixComposites`):
  `ker_zBlock11_le_ker_zBlock01_iff_range_zBlock10_le_range_zBlock11`,
  `effectiveOp_finiteDimensional_tfae`,
  `ContinuousvecZDomain_eq_top_of_ker_le_ker`,
  `effectiveOpOfKerLeKer`,
  `existsUnique_effectiveOp_of_ker_le_ker`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
open scoped ENNReal InnerProductSpace

/-! ### Section 1: Hilbert-Space Orthogonal Triple Decompositions -/

namespace Papers.arxiv_2210_05761
open Submodule ContinuousLinearMap

section OrthogonalTriple
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Three closed submodules `U, E, J` of a Hilbert space `H` form an orthogonal triple
decomposition `H = U ⊕⊥ E ⊕⊥ J` when they are closed, pairwise orthogonal, and span `H`. -/
def IsOrthogonalTriple (U E J : Submodule 𝕜 H) : Prop :=
  IsClosed (U : Set H) ∧ IsClosed (E : Set H) ∧ IsClosed (J : Set H) ∧
    U ⟂ E ∧ U ⟂ J ∧ E ⟂ J ∧ U ⊔ E ⊔ J = ⊤

theorem isOrthogonalTriple_def (U E J : Submodule 𝕜 H) :
    IsOrthogonalTriple U E J =
      (IsClosed (U : Set H) ∧ IsClosed (E : Set H) ∧ IsClosed (J : Set H) ∧
        U ⟂ E ∧ U ⟂ J ∧ E ⟂ J ∧ U ⊔ E ⊔ J = ⊤) := rfl

@[grind =]
theorem isOrthogonalTriple_iff {U E J : Submodule 𝕜 H} :
    IsOrthogonalTriple U E J ↔
      IsClosed (U : Set H) ∧ IsClosed (E : Set H) ∧ IsClosed (J : Set H) ∧
        U ⟂ E ∧ U ⟂ J ∧ E ⟂ J ∧ U ⊔ E ⊔ J = ⊤ := Iff.rfl

namespace IsOrthogonalTriple
variable {U E J : Submodule 𝕜 H}

theorem isClosed₀ (hH : IsOrthogonalTriple U E J) : IsClosed (U : Set H) := hH.1
theorem isClosed₁ (hH : IsOrthogonalTriple U E J) : IsClosed (E : Set H) := hH.2.1
theorem isClosed₂ (hH : IsOrthogonalTriple U E J) : IsClosed (J : Set H) := hH.2.2.1
theorem isOrtho₀₁ (hH : IsOrthogonalTriple U E J) : U ⟂ E := hH.2.2.2.1
theorem isOrtho₀₂ (hH : IsOrthogonalTriple U E J) : U ⟂ J := hH.2.2.2.2.1
theorem isOrtho₁₂ (hH : IsOrthogonalTriple U E J) : E ⟂ J := hH.2.2.2.2.2.1
theorem sup_eq_top (hH : IsOrthogonalTriple U E J) : U ⊔ E ⊔ J = ⊤ := hH.2.2.2.2.2.2

/-- Swapping the second and third summands preserves `IsOrthogonalTriple`. -/
theorem swap23 (hH : IsOrthogonalTriple U E J) : IsOrthogonalTriple U J E :=
  ⟨hH.isClosed₀, hH.isClosed₂, hH.isClosed₁, hH.isOrtho₀₂, hH.isOrtho₀₁, hH.isOrtho₁₂.symm,
    by rw [sup_assoc, sup_comm J E, ← sup_assoc]; exact hH.sup_eq_top⟩

/-- Swapping the first and second summands preserves `IsOrthogonalTriple`. -/
theorem swap12 (hH : IsOrthogonalTriple U E J) : IsOrthogonalTriple E U J :=
  ⟨hH.isClosed₁, hH.isClosed₀, hH.isClosed₂, hH.isOrtho₀₁.symm, hH.isOrtho₁₂, hH.isOrtho₀₂,
    by rw [sup_comm E U]; exact hH.sup_eq_top⟩

/-- Swapping the first and third summands preserves `IsOrthogonalTriple`. -/
theorem swap13 (hH : IsOrthogonalTriple U E J) : IsOrthogonalTriple J E U :=
  hH.swap23.swap12.swap23

/-- Cyclic left rotation `(U, E, J) ↦ (E, J, U)` preserves `IsOrthogonalTriple`. -/
theorem rotateLeft (hH : IsOrthogonalTriple U E J) : IsOrthogonalTriple E J U :=
  hH.swap12.swap23

/-- Cyclic right rotation `(U, E, J) ↦ (J, U, E)` preserves `IsOrthogonalTriple`. -/
theorem rotateRight (hH : IsOrthogonalTriple U E J) : IsOrthogonalTriple J U E :=
  hH.swap23.swap12

/-- `U ⊔ E` is orthogonal to `J`. -/
theorem isOrtho_sup₀₁_two (hH : IsOrthogonalTriple U E J) : (U ⊔ E) ⟂ J :=
  Submodule.isOrtho_iff_le.mpr
    (sup_le (Submodule.isOrtho_iff_le.mp hH.isOrtho₀₂) (Submodule.isOrtho_iff_le.mp hH.isOrtho₁₂))

/-- `U` is orthogonal to `E ⊔ J`. -/
theorem isOrtho_zero_sup₁₂ (hH : IsOrthogonalTriple U E J) : U ⟂ (E ⊔ J) :=
  hH.rotateLeft.isOrtho_sup₀₁_two.symm

/-- `E` is orthogonal to `U ⊔ J`. -/
theorem isOrtho_one_sup₀₂ (hH : IsOrthogonalTriple U E J) : E ⟂ (U ⊔ J) :=
  hH.swap12.isOrtho_zero_sup₁₂

variable [CompleteSpace H]

theorem completeSpace₀ (hH : IsOrthogonalTriple U E J) : CompleteSpace ↥U :=
  hH.isClosed₀.completeSpace_coe

theorem completeSpace₁ (hH : IsOrthogonalTriple U E J) : CompleteSpace ↥E :=
  hH.isClosed₁.completeSpace_coe

theorem completeSpace₂ (hH : IsOrthogonalTriple U E J) : CompleteSpace ↥J :=
  hH.isClosed₂.completeSpace_coe

theorem hasOrthogonalProjection₀ (hH : IsOrthogonalTriple U E J) : U.HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 H _ _ _ U hH.completeSpace₀

theorem hasOrthogonalProjection₁ (hH : IsOrthogonalTriple U E J) : E.HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 H _ _ _ E hH.completeSpace₁

theorem hasOrthogonalProjection₂ (hH : IsOrthogonalTriple U E J) : J.HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 H _ _ _ J hH.completeSpace₂

/-- Closedness of `U ⊔ E` in an orthogonal triple. -/
theorem isClosed_sup₀₁ (hH : IsOrthogonalTriple U E J) :
    IsClosed ((U ⊔ E : Submodule 𝕜 H) : Set H) :=
  Submodule.isClosed_sup_of_isOrtho hH.isClosed₀ hH.isClosed₁ hH.isOrtho₀₁

/-- Closedness of `U ⊔ J` in an orthogonal triple. -/
theorem isClosed_sup₀₂ (hH : IsOrthogonalTriple U E J) :
    IsClosed ((U ⊔ J : Submodule 𝕜 H) : Set H) :=
  hH.swap23.isClosed_sup₀₁

/-- Closedness of `E ⊔ J` in an orthogonal triple. -/
theorem isClosed_sup₁₂ (hH : IsOrthogonalTriple U E J) :
    IsClosed ((E ⊔ J : Submodule 𝕜 H) : Set H) :=
  hH.rotateLeft.isClosed_sup₀₁

/-- Completeness of `↥(U ⊔ E)` in an orthogonal triple. -/
theorem completeSpace_sup₀₁ (hH : IsOrthogonalTriple U E J) : CompleteSpace ↥(U ⊔ E) :=
  hH.isClosed_sup₀₁.completeSpace_coe

/-- Completeness of `↥(U ⊔ J)` in an orthogonal triple. -/
theorem completeSpace_sup₀₂ (hH : IsOrthogonalTriple U E J) : CompleteSpace ↥(U ⊔ J) :=
  hH.isClosed_sup₀₂.completeSpace_coe

/-- Completeness of `↥(E ⊔ J)` in an orthogonal triple. -/
theorem completeSpace_sup₁₂ (hH : IsOrthogonalTriple U E J) : CompleteSpace ↥(E ⊔ J) :=
  hH.isClosed_sup₁₂.completeSpace_coe

/-- In an orthogonal triple `H = U ⊕⊥ E ⊕⊥ J`, `(U ⊔ E)ᗮ = J`. -/
theorem orthogonal_sup₀₁ (hH : IsOrthogonalTriple U E J) : (U ⊔ E)ᗮ = J := by
  have : (U ⊔ E).HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 H _ _ _ (U ⊔ E) hH.completeSpace_sup₀₁
  have hle : J ≤ (U ⊔ E)ᗮ := Submodule.isOrtho_iff_le.mp hH.isOrtho_sup₀₁_two.symm
  refine le_antisymm (fun x hx ↦ ?_) hle
  have hxtop : x ∈ (U ⊔ E) ⊔ J := hH.sup_eq_top.symm ▸ trivial
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hxtop
  have hy_orth : y ∈ (U ⊔ E)ᗮ := by
    simpa only [add_sub_cancel_right] using (U ⊔ E)ᗮ.sub_mem hx (hle hz)
  have hy0 : y = 0 := Submodule.disjoint_def.mp (U ⊔ E).orthogonal_disjoint y hy hy_orth
  simpa only [hy0, zero_add] using hz

/-- In an orthogonal triple `H = U ⊕⊥ E ⊕⊥ J`, `(U ⊔ J)ᗮ = E`. -/
theorem orthogonal_sup₀₂ (hH : IsOrthogonalTriple U E J) : (U ⊔ J)ᗮ = E :=
  hH.swap23.orthogonal_sup₀₁

/-- In an orthogonal triple `H = U ⊕⊥ E ⊕⊥ J`, `(E ⊔ J)ᗮ = U`. -/
theorem orthogonal_sup₁₂ (hH : IsOrthogonalTriple U E J) : (E ⊔ J)ᗮ = U :=
  hH.rotateLeft.orthogonal_sup₀₁

/-- In an orthogonal triple `H = U ⊕⊥ E ⊕⊥ J`, `Uᗮ = E ⊔ J`. -/
theorem orthogonal₀ (hH : IsOrthogonalTriple U E J) : Uᗮ = E ⊔ J := by
  have : (E ⊔ J).HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 H _ _ _ (E ⊔ J) hH.completeSpace_sup₁₂
  rw [← hH.orthogonal_sup₁₂, Submodule.orthogonal_orthogonal]

/-- In an orthogonal triple `H = U ⊕⊥ E ⊕⊥ J`, `Eᗮ = U ⊔ J`. -/
theorem orthogonal₁ (hH : IsOrthogonalTriple U E J) : Eᗮ = U ⊔ J :=
  hH.swap12.orthogonal₀

/-- In an orthogonal triple `H = U ⊕⊥ E ⊕⊥ J`, `Jᗮ = U ⊔ E`. -/
theorem orthogonal₂ (hH : IsOrthogonalTriple U E J) : Jᗮ = U ⊔ E := by
  rw [hH.swap13.orthogonal₀, sup_comm]

/-- Every orthogonal triple in a complete Hilbert space is a ternary vector-space direct sum. -/
theorem isTernaryDirectSum (hH : IsOrthogonalTriple U E J) : IsTernaryDirectSum U E J := by
  have : U.HasOrthogonalProjection := hH.hasOrthogonalProjection₀
  refine ⟨hH.orthogonal₀ ▸ U.isCompl_orthogonal, Submodule.disjoint_def.mpr fun x hxE hxJ ↦ ?_⟩
  exact inner_self_eq_zero.mp (hH.isOrtho₁₂.inner_eq hxE hxJ)

/-- Typed orthogonal projection `H →L[𝕜] ↥U` derived from `IsOrthogonalTriple`. -/
def orthoTo₀ (hH : IsOrthogonalTriple U E J) : H →L[𝕜] ↥U :=
  @Submodule.orthogonalProjectionOnto 𝕜 H _ _ _ U hH.hasOrthogonalProjection₀

/-- Typed orthogonal projection `H →L[𝕜] ↥E` derived from `IsOrthogonalTriple`. -/
def orthoTo₁ (hH : IsOrthogonalTriple U E J) : H →L[𝕜] ↥E :=
  @Submodule.orthogonalProjectionOnto 𝕜 H _ _ _ E hH.hasOrthogonalProjection₁

/-- Typed orthogonal projection `H →L[𝕜] ↥J` derived from `IsOrthogonalTriple`. -/
def orthoTo₂ (hH : IsOrthogonalTriple U E J) : H →L[𝕜] ↥J :=
  @Submodule.orthogonalProjectionOnto 𝕜 H _ _ _ J hH.hasOrthogonalProjection₂

/-- Endomorphism orthogonal projection `Γ₀ : H →L[𝕜] H` onto `U`. -/
def orthoProj₀ (hH : IsOrthogonalTriple U E J) : H →L[𝕜] H :=
  @Submodule.starProjection 𝕜 H _ _ _ U hH.hasOrthogonalProjection₀

/-- Endomorphism orthogonal projection `Γ₁ : H →L[𝕜] H` onto `E`. -/
def orthoProj₁ (hH : IsOrthogonalTriple U E J) : H →L[𝕜] H :=
  @Submodule.starProjection 𝕜 H _ _ _ E hH.hasOrthogonalProjection₁

/-- Endomorphism orthogonal projection `Γ₂ : H →L[𝕜] H` onto `J`. -/
def orthoProj₂ (hH : IsOrthogonalTriple U E J) : H →L[𝕜] H :=
  @Submodule.starProjection 𝕜 H _ _ _ J hH.hasOrthogonalProjection₂

theorem orthoTo₀_def (hH : IsOrthogonalTriple U E J) :
    hH.orthoTo₀ = @Submodule.orthogonalProjectionOnto 𝕜 H _ _ _ U hH.hasOrthogonalProjection₀ :=
  rfl

theorem orthoTo₁_def (hH : IsOrthogonalTriple U E J) :
    hH.orthoTo₁ = @Submodule.orthogonalProjectionOnto 𝕜 H _ _ _ E hH.hasOrthogonalProjection₁ :=
  rfl

theorem orthoTo₂_def (hH : IsOrthogonalTriple U E J) :
    hH.orthoTo₂ = @Submodule.orthogonalProjectionOnto 𝕜 H _ _ _ J hH.hasOrthogonalProjection₂ :=
  rfl

theorem orthoProj₀_def (hH : IsOrthogonalTriple U E J) :
    hH.orthoProj₀ = @Submodule.starProjection 𝕜 H _ _ _ U hH.hasOrthogonalProjection₀ := rfl

theorem orthoProj₁_def (hH : IsOrthogonalTriple U E J) :
    hH.orthoProj₁ = @Submodule.starProjection 𝕜 H _ _ _ E hH.hasOrthogonalProjection₁ := rfl

theorem orthoProj₂_def (hH : IsOrthogonalTriple U E J) :
    hH.orthoProj₂ = @Submodule.starProjection 𝕜 H _ _ _ J hH.hasOrthogonalProjection₂ := rfl

@[simp, grind =]
theorem coe_orthoTo₀_apply (hH : IsOrthogonalTriple U E J) (x : H) :
    (hH.orthoTo₀ x : H) = hH.orthoProj₀ x := rfl

@[simp, grind =]
theorem coe_orthoTo₁_apply (hH : IsOrthogonalTriple U E J) (x : H) :
    (hH.orthoTo₁ x : H) = hH.orthoProj₁ x := rfl

@[simp, grind =]
theorem coe_orthoTo₂_apply (hH : IsOrthogonalTriple U E J) (x : H) :
    (hH.orthoTo₂ x : H) = hH.orthoProj₂ x := rfl

@[simp, grind =]
theorem orthoTo₀_apply_coe₀ (hH : IsOrthogonalTriple U E J) (u : ↥U) :
    hH.orthoTo₀ (u : H) = u := by
  have := hH.hasOrthogonalProjection₀; exact U.orthogonalProjectionOnto_mem_subspace_eq_self u

@[simp, grind =]
theorem orthoTo₀_apply_coe₁ (hH : IsOrthogonalTriple U E J) (e : ↥E) :
    hH.orthoTo₀ (e : H) = 0 := by
  have := hH.hasOrthogonalProjection₀
  exact U.orthogonalProjectionOnto_eq_zero_iff.mpr (hH.isOrtho₀₁.symm e.2)

@[simp, grind =]
theorem orthoTo₀_apply_coe₂ (hH : IsOrthogonalTriple U E J) (j : ↥J) :
    hH.orthoTo₀ (j : H) = 0 := by
  have := hH.hasOrthogonalProjection₀
  exact U.orthogonalProjectionOnto_eq_zero_iff.mpr (hH.isOrtho₀₂.symm j.2)

@[simp, grind =]
theorem orthoTo₁_apply_coe₀ (hH : IsOrthogonalTriple U E J) (u : ↥U) :
    hH.orthoTo₁ (u : H) = 0 := by
  have := hH.hasOrthogonalProjection₁
  exact E.orthogonalProjectionOnto_eq_zero_iff.mpr (hH.isOrtho₀₁ u.2)

@[simp, grind =]
theorem orthoTo₁_apply_coe₁ (hH : IsOrthogonalTriple U E J) (e : ↥E) :
    hH.orthoTo₁ (e : H) = e := by
  have := hH.hasOrthogonalProjection₁; exact E.orthogonalProjectionOnto_mem_subspace_eq_self e

@[simp, grind =]
theorem orthoTo₁_apply_coe₂ (hH : IsOrthogonalTriple U E J) (j : ↥J) :
    hH.orthoTo₁ (j : H) = 0 := by
  have := hH.hasOrthogonalProjection₁
  exact E.orthogonalProjectionOnto_eq_zero_iff.mpr (hH.isOrtho₁₂.symm j.2)

@[simp, grind =]
theorem orthoTo₂_apply_coe₀ (hH : IsOrthogonalTriple U E J) (u : ↥U) :
    hH.orthoTo₂ (u : H) = 0 := by
  have := hH.hasOrthogonalProjection₂
  exact J.orthogonalProjectionOnto_eq_zero_iff.mpr (hH.isOrtho₀₂ u.2)

@[simp, grind =]
theorem orthoTo₂_apply_coe₁ (hH : IsOrthogonalTriple U E J) (e : ↥E) :
    hH.orthoTo₂ (e : H) = 0 := by
  have := hH.hasOrthogonalProjection₂
  exact J.orthogonalProjectionOnto_eq_zero_iff.mpr (hH.isOrtho₁₂ e.2)

@[simp, grind =]
theorem orthoTo₂_apply_coe₂ (hH : IsOrthogonalTriple U E J) (j : ↥J) :
    hH.orthoTo₂ (j : H) = j := by
  have := hH.hasOrthogonalProjection₂; exact J.orthogonalProjectionOnto_mem_subspace_eq_self j

omit [CompleteSpace H] in
private lemma projectionOnto_congr_right {K M N : Submodule 𝕜 H} (hMN : M = N)
    (h1 : IsCompl K M) (h2 : IsCompl K N) :
    K.projectionOnto M h1 = K.projectionOnto N h2 := by
  subst hMN; rfl

/-- The orthogonal projection `Γ₀` agrees algebraically with `ternaryProj₀`. -/
theorem toLinearMap_orthoTo₀ (hH : IsOrthogonalTriple U E J) :
    (hH.orthoTo₀ : H →ₗ[𝕜] ↥U) = ternaryTo₀ hH.isTernaryDirectSum := by
  have := hH.hasOrthogonalProjection₀
  rw [orthoTo₀_def, toLinearMap_orthogonalProjectionOnto_eq_projectionOnto, ternaryTo₀_def]
  exact projectionOnto_congr_right hH.orthogonal₀ _ _

/-- The orthogonal projection `Γ₁` agrees algebraically with `ternaryProj₁`. -/
theorem toLinearMap_orthoTo₁ (hH : IsOrthogonalTriple U E J) :
    (hH.orthoTo₁ : H →ₗ[𝕜] ↥E) = ternaryTo₁ hH.isTernaryDirectSum := by
  have := hH.hasOrthogonalProjection₁
  rw [orthoTo₁_def, toLinearMap_orthogonalProjectionOnto_eq_projectionOnto, ternaryTo₁_def]
  exact projectionOnto_congr_right hH.orthogonal₁ _ _

/-- The orthogonal projection `Γ₂` agrees algebraically with `ternaryProj₂`. -/
theorem toLinearMap_orthoTo₂ (hH : IsOrthogonalTriple U E J) :
    (hH.orthoTo₂ : H →ₗ[𝕜] ↥J) = ternaryTo₂ hH.isTernaryDirectSum := by
  have := hH.hasOrthogonalProjection₂
  rw [orthoTo₂_def, toLinearMap_orthogonalProjectionOnto_eq_projectionOnto, ternaryTo₂_def]
  exact projectionOnto_congr_right hH.orthogonal₂ _ _

/-- The three orthogonal projections of an orthogonal triple sum to `1 : H →L[𝕜] H`. -/
@[simp, grind =]
theorem orthoProj_sum_eq_one (hH : IsOrthogonalTriple U E J) :
    hH.orthoProj₀ + hH.orthoProj₁ + hH.orthoProj₂ = 1 := by
  have := hH.hasOrthogonalProjection₀; have := hH.hasOrthogonalProjection₁
  have := hH.hasOrthogonalProjection₂
  have : (U ⊔ E).HasOrthogonalProjection :=
    Submodule.hasOrthogonalProjection_sup_of_isOrtho hH.isOrtho₀₁
  have : (U ⊔ E ⊔ J).HasOrthogonalProjection :=
    Submodule.hasOrthogonalProjection_sup_of_isOrtho hH.isOrtho_sup₀₁_two
  ext x
  change U.starProjection x + E.starProjection x + J.starProjection x = x
  have hsum1 : (U ⊔ E).starProjection x = U.starProjection x + E.starProjection x := by
    simpa only [add_apply] using
      congrArg (fun f : H →L[𝕜] H ↦ f x) (Submodule.starProjection_sup_of_isOrtho hH.isOrtho₀₁)
  have hsum2 : (U ⊔ E ⊔ J).starProjection x = (U ⊔ E).starProjection x + J.starProjection x := by
    simpa only [add_apply] using congrArg (fun f : H →L[𝕜] H ↦ f x)
      (Submodule.starProjection_sup_of_isOrtho hH.isOrtho_sup₀₁_two)
  rw [← hsum1, ← hsum2, Submodule.starProjection_eq_self_iff.mpr (hH.sup_eq_top.symm ▸ trivial)]

/-- Pairwise vanishing compositions of orthogonal projections in an orthogonal triple. -/
@[simp] theorem orthoProj₀_comp_orthoProj₁ (hH : IsOrthogonalTriple U E J) :
    hH.orthoProj₀ ∘L hH.orthoProj₁ = 0 := by
  have := hH.hasOrthogonalProjection₀; have := hH.hasOrthogonalProjection₁; ext x
  exact U.starProjection_apply_eq_zero_iff.mpr (hH.isOrtho₀₁.symm (E.starProjection_apply_mem x))

@[simp] theorem orthoProj₁_comp_orthoProj₀ (hH : IsOrthogonalTriple U E J) :
    hH.orthoProj₁ ∘L hH.orthoProj₀ = 0 := by
  have := hH.hasOrthogonalProjection₀; have := hH.hasOrthogonalProjection₁; ext x
  exact E.starProjection_apply_eq_zero_iff.mpr (hH.isOrtho₀₁ (U.starProjection_apply_mem x))

@[simp] theorem orthoProj₀_comp_orthoProj₂ (hH : IsOrthogonalTriple U E J) :
    hH.orthoProj₀ ∘L hH.orthoProj₂ = 0 := by
  have := hH.hasOrthogonalProjection₀; have := hH.hasOrthogonalProjection₂; ext x
  exact U.starProjection_apply_eq_zero_iff.mpr (hH.isOrtho₀₂.symm (J.starProjection_apply_mem x))

@[simp] theorem orthoProj₂_comp_orthoProj₀ (hH : IsOrthogonalTriple U E J) :
    hH.orthoProj₂ ∘L hH.orthoProj₀ = 0 := by
  have := hH.hasOrthogonalProjection₀; have := hH.hasOrthogonalProjection₂; ext x
  exact J.starProjection_apply_eq_zero_iff.mpr (hH.isOrtho₀₂ (U.starProjection_apply_mem x))

@[simp] theorem orthoProj₁_comp_orthoProj₂ (hH : IsOrthogonalTriple U E J) :
    hH.orthoProj₁ ∘L hH.orthoProj₂ = 0 := by
  have := hH.hasOrthogonalProjection₁; have := hH.hasOrthogonalProjection₂; ext x
  exact E.starProjection_apply_eq_zero_iff.mpr (hH.isOrtho₁₂.symm (J.starProjection_apply_mem x))

@[simp] theorem orthoProj₂_comp_orthoProj₁ (hH : IsOrthogonalTriple U E J) :
    hH.orthoProj₂ ∘L hH.orthoProj₁ = 0 := by
  have := hH.hasOrthogonalProjection₁; have := hH.hasOrthogonalProjection₂; ext x
  exact J.starProjection_apply_eq_zero_iff.mpr (hH.isOrtho₁₂ (E.starProjection_apply_mem x))

/-- Unitary equivalence `H ≃ₗᵢ[𝕜] WithLp 2 (↥U × WithLp 2 (↥E × ↥J))` built from
`Submodule.orthogonalSumThreeEquiv`. -/
def equivWithLp (hH : IsOrthogonalTriple U E J) :
    H ≃ₗᵢ[𝕜] WithLp 2 (↥U × WithLp 2 (↥E × ↥J)) :=
  @Submodule.orthogonalSumThreeEquiv 𝕜 H _ _ _ U E J
    hH.hasOrthogonalProjection₀ hH.hasOrthogonalProjection₁ hH.hasOrthogonalProjection₂
    hH.isOrtho₀₁ hH.isOrtho₀₂ hH.isOrtho₁₂ hH.sup_eq_top

theorem equivWithLp_def (hH : IsOrthogonalTriple U E J) (x : H) :
    hH.equivWithLp x =
      WithLp.toLp 2 (hH.orthoTo₀ x, WithLp.toLp 2 (hH.orthoTo₁ x, hH.orthoTo₂ x)) := rfl

@[simp, grind =]
theorem equivWithLp_apply_fst (hH : IsOrthogonalTriple U E J) (x : H) :
    (hH.equivWithLp x).fst = hH.orthoTo₀ x := rfl

@[simp, grind =]
theorem equivWithLp_apply_snd_fst (hH : IsOrthogonalTriple U E J) (x : H) :
    (hH.equivWithLp x).snd.fst = hH.orthoTo₁ x := rfl

@[simp, grind =]
theorem equivWithLp_apply_snd_snd (hH : IsOrthogonalTriple U E J) (x : H) :
    (hH.equivWithLp x).snd.snd = hH.orthoTo₂ x := rfl

@[simp, grind =]
theorem equivWithLp_symm_apply (hH : IsOrthogonalTriple U E J)
    (p : WithLp 2 (↥U × WithLp 2 (↥E × ↥J))) :
    hH.equivWithLp.symm p = (p.fst : H) + (p.snd.fst : H) + (p.snd.snd : H) := rfl

private lemma coe_orthoTo₀_add_orthoTo₁_of_mem_sup (hH : IsOrthogonalTriple U E J)
    (z : ↥(U ⊔ E)) : (hH.orthoTo₀ (z : H) : H) + (hH.orthoTo₁ (z : H) : H) = z := by
  obtain ⟨u, hu, e, he, hzu⟩ := Submodule.mem_sup.mp z.2
  have hz_eq : (z : H) = (⟨u, hu⟩ : ↥U) + (⟨e, he⟩ : ↥E) := hzu.symm
  rw [hz_eq, map_add, map_add, hH.orthoTo₀_apply_coe₀ ⟨u, hu⟩, hH.orthoTo₀_apply_coe₁ ⟨e, he⟩,
    hH.orthoTo₁_apply_coe₀ ⟨u, hu⟩, hH.orthoTo₁_apply_coe₁ ⟨e, he⟩, add_zero, zero_add]

/-- Unitary equivalence `↥(U ⊔ E) ≃ₗᵢ[𝕜] WithLp 2 (↥U × ↥E)` identifying the orthogonal sum
`U ⊕⊥ E` with the `L²` product `WithLp 2 (↥U × ↥E)`. -/
def sup₀₁EquivWithLp (hH : IsOrthogonalTriple U E J) :
    ↥(U ⊔ E) ≃ₗᵢ[𝕜] WithLp 2 (↥U × ↥E) where
  toFun z := WithLp.toLp 2 (hH.orthoTo₀ z.1, hH.orthoTo₁ z.1)
  invFun p := ⟨(p.fst : H) + (p.snd : H), Submodule.add_mem_sup p.fst.2 p.snd.2⟩
  map_add' x y := WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  map_smul' c x := WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  left_inv z := by exact Subtype.ext (coe_orthoTo₀_add_orthoTo₁_of_mem_sup hH z)
  right_inv p := WithLp.ofLp_injective 2 <| Prod.ext (by simp [map_add]) (by simp [map_add])
  norm_map' z := by
    have horth : ⟪(hH.orthoTo₀ (z : H) : H), (hH.orthoTo₁ (z : H) : H)⟫_𝕜 = 0 :=
      hH.isOrtho₀₁.inner_eq (hH.orthoTo₀ (z : H)).2 (hH.orthoTo₁ (z : H)).2
    rw [← sq_eq_sq₀ (by positivity) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
    change ‖hH.orthoTo₀ (z : H)‖ ^ 2 + ‖hH.orthoTo₁ (z : H)‖ ^ 2 = ‖(z : H)‖ ^ 2
    simp only [← Submodule.norm_coe]
    conv_rhs => rw [← coe_orthoTo₀_add_orthoTo₁_of_mem_sup hH z]
    simpa only [sq] using (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth).symm

@[simp, grind =]
theorem sup₀₁EquivWithLp_apply_fst (hH : IsOrthogonalTriple U E J) (z : ↥(U ⊔ E)) :
    (hH.sup₀₁EquivWithLp z).fst = hH.orthoTo₀ (z : H) := rfl

@[simp, grind =]
theorem sup₀₁EquivWithLp_apply_snd (hH : IsOrthogonalTriple U E J) (z : ↥(U ⊔ E)) :
    (hH.sup₀₁EquivWithLp z).snd = hH.orthoTo₁ (z : H) := rfl

@[simp, grind =]
theorem sup₀₁EquivWithLp_symm_apply (hH : IsOrthogonalTriple U E J) (p : WithLp 2 (↥U × ↥E)) :
    ((hH.sup₀₁EquivWithLp.symm p : ↥(U ⊔ E)) : H) = (p.fst : H) + (p.snd : H) := rfl

end IsOrthogonalTriple

end OrthogonalTriple


/-! ### Section 2: Hilbert `3 × 3` and `2 × 2` Blocks, `Z`-Problem, and Corollary 87 -/


section HilbertZProblem
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {U E J : Submodule 𝕜 H}

/-- `(0, 0)` Hilbert block `σ₀₀ : ↥U →L[𝕜] ↥U` given by `(U.subtypeL)† ∘L σ ∘L U.subtypeL`. -/
def zBlock00 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) : ↥U →L[𝕜] ↥U :=
  have := hH.completeSpace₀; U.subtypeL.adjoint ∘L σ ∘L U.subtypeL

/-- `(0, 1)` Hilbert block `σ₀₁ : ↥E →L[𝕜] ↥U` given by `(U.subtypeL)† ∘L σ ∘L E.subtypeL`. -/
def zBlock01 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) : ↥E →L[𝕜] ↥U :=
  have := hH.completeSpace₀; U.subtypeL.adjoint ∘L σ ∘L E.subtypeL

/-- `(0, 2)` Hilbert block `σ₀₂ : ↥J →L[𝕜] ↥U` given by `(U.subtypeL)† ∘L σ ∘L J.subtypeL`. -/
def zBlock02 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) : ↥J →L[𝕜] ↥U :=
  have := hH.completeSpace₀; U.subtypeL.adjoint ∘L σ ∘L J.subtypeL

/-- `(1, 0)` Hilbert block `σ₁₀ : ↥U →L[𝕜] ↥E` given by `(E.subtypeL)† ∘L σ ∘L U.subtypeL`. -/
def zBlock10 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) : ↥U →L[𝕜] ↥E :=
  have := hH.completeSpace₁; E.subtypeL.adjoint ∘L σ ∘L U.subtypeL

/-- `(1, 1)` Hilbert block `σ₁₁ : ↥E →L[𝕜] ↥E` given by `(E.subtypeL)† ∘L σ ∘L E.subtypeL`. -/
def zBlock11 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) : ↥E →L[𝕜] ↥E :=
  have := hH.completeSpace₁; E.subtypeL.adjoint ∘L σ ∘L E.subtypeL

/-- `(1, 2)` Hilbert block `σ₁₂ : ↥J →L[𝕜] ↥E` given by `(E.subtypeL)† ∘L σ ∘L J.subtypeL`. -/
def zBlock12 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) : ↥J →L[𝕜] ↥E :=
  have := hH.completeSpace₁; E.subtypeL.adjoint ∘L σ ∘L J.subtypeL

/-- `(2, 0)` Hilbert block `σ₂₀ : ↥U →L[𝕜] ↥J` given by `(J.subtypeL)† ∘L σ ∘L U.subtypeL`. -/
def zBlock20 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) : ↥U →L[𝕜] ↥J :=
  have := hH.completeSpace₂; J.subtypeL.adjoint ∘L σ ∘L U.subtypeL

/-- `(2, 1)` Hilbert block `σ₂₁ : ↥E →L[𝕜] ↥J` given by `(J.subtypeL)† ∘L σ ∘L E.subtypeL`. -/
def zBlock21 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) : ↥E →L[𝕜] ↥J :=
  have := hH.completeSpace₂; J.subtypeL.adjoint ∘L σ ∘L E.subtypeL

/-- `(2, 2)` Hilbert block `σ₂₂ : ↥J →L[𝕜] ↥J` given by `(J.subtypeL)† ∘L σ ∘L J.subtypeL`. -/
def zBlock22 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) : ↥J →L[𝕜] ↥J :=
  have := hH.completeSpace₂; J.subtypeL.adjoint ∘L σ ∘L J.subtypeL

theorem zBlock00_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    zBlock00 hH σ = hH.orthoTo₀ ∘L σ ∘L U.subtypeL := by
  have := hH.completeSpace₀; rw [zBlock00, Submodule.adjoint_subtypeL]; rfl

theorem zBlock01_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    zBlock01 hH σ = hH.orthoTo₀ ∘L σ ∘L E.subtypeL := by
  have := hH.completeSpace₀; rw [zBlock01, Submodule.adjoint_subtypeL]; rfl

theorem zBlock02_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    zBlock02 hH σ = hH.orthoTo₀ ∘L σ ∘L J.subtypeL := by
  have := hH.completeSpace₀; rw [zBlock02, Submodule.adjoint_subtypeL]; rfl

theorem zBlock10_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    zBlock10 hH σ = hH.orthoTo₁ ∘L σ ∘L U.subtypeL := by
  have := hH.completeSpace₁; rw [zBlock10, Submodule.adjoint_subtypeL]; rfl

theorem zBlock11_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    zBlock11 hH σ = hH.orthoTo₁ ∘L σ ∘L E.subtypeL := by
  have := hH.completeSpace₁; rw [zBlock11, Submodule.adjoint_subtypeL]; rfl

theorem zBlock12_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    zBlock12 hH σ = hH.orthoTo₁ ∘L σ ∘L J.subtypeL := by
  have := hH.completeSpace₁; rw [zBlock12, Submodule.adjoint_subtypeL]; rfl

theorem zBlock20_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    zBlock20 hH σ = hH.orthoTo₂ ∘L σ ∘L U.subtypeL := by
  have := hH.completeSpace₂; rw [zBlock20, Submodule.adjoint_subtypeL]; rfl

theorem zBlock21_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    zBlock21 hH σ = hH.orthoTo₂ ∘L σ ∘L E.subtypeL := by
  have := hH.completeSpace₂; rw [zBlock21, Submodule.adjoint_subtypeL]; rfl

theorem zBlock22_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    zBlock22 hH σ = hH.orthoTo₂ ∘L σ ∘L J.subtypeL := by
  have := hH.completeSpace₂; rw [zBlock22, Submodule.adjoint_subtypeL]; rfl

@[simp, grind =]
theorem zBlock00_apply (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) (u : ↥U) :
    zBlock00 hH σ u = hH.orthoTo₀ (σ u) := by rw [zBlock00_def]; rfl

@[simp, grind =]
theorem zBlock01_apply (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) (e : ↥E) :
    zBlock01 hH σ e = hH.orthoTo₀ (σ e) := by rw [zBlock01_def]; rfl

@[simp, grind =]
theorem zBlock02_apply (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) (j : ↥J) :
    zBlock02 hH σ j = hH.orthoTo₀ (σ j) := by rw [zBlock02_def]; rfl

@[simp, grind =]
theorem zBlock10_apply (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) (u : ↥U) :
    zBlock10 hH σ u = hH.orthoTo₁ (σ u) := by rw [zBlock10_def]; rfl

@[simp, grind =]
theorem zBlock11_apply (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) (e : ↥E) :
    zBlock11 hH σ e = hH.orthoTo₁ (σ e) := by rw [zBlock11_def]; rfl

@[simp, grind =]
theorem zBlock12_apply (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) (j : ↥J) :
    zBlock12 hH σ j = hH.orthoTo₁ (σ j) := by rw [zBlock12_def]; rfl

@[simp, grind =]
theorem zBlock20_apply (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) (u : ↥U) :
    zBlock20 hH σ u = hH.orthoTo₂ (σ u) := by rw [zBlock20_def]; rfl

@[simp, grind =]
theorem zBlock21_apply (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) (e : ↥E) :
    zBlock21 hH σ e = hH.orthoTo₂ (σ e) := by rw [zBlock21_def]; rfl

@[simp, grind =]
theorem zBlock22_apply (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) (j : ↥J) :
    zBlock22 hH σ j = hH.orthoTo₂ (σ j) := by rw [zBlock22_def]; rfl

/-- The algebraic linear map underlying `zBlock00` equals `vecZBlock00`. -/
theorem toLinearMap_zBlock00 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    (zBlock00 hH σ : ↥U →ₗ[𝕜] ↥U) =
      vecZBlock00 hH.isTernaryDirectSum hH.isTernaryDirectSum (σ : H →ₗ[𝕜] H) :=
  LinearMap.ext fun u ↦ by simp [← DFunLike.congr_fun hH.toLinearMap_orthoTo₀ (σ u)]

theorem toLinearMap_zBlock01 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    (zBlock01 hH σ : ↥E →ₗ[𝕜] ↥U) =
      vecZBlock01 hH.isTernaryDirectSum hH.isTernaryDirectSum (σ : H →ₗ[𝕜] H) :=
  LinearMap.ext fun e ↦ by simp [← DFunLike.congr_fun hH.toLinearMap_orthoTo₀ (σ e)]

theorem toLinearMap_zBlock02 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    (zBlock02 hH σ : ↥J →ₗ[𝕜] ↥U) =
      vecZBlock02 hH.isTernaryDirectSum hH.isTernaryDirectSum (σ : H →ₗ[𝕜] H) :=
  LinearMap.ext fun j ↦ by simp [← DFunLike.congr_fun hH.toLinearMap_orthoTo₀ (σ j)]

theorem toLinearMap_zBlock10 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    (zBlock10 hH σ : ↥U →ₗ[𝕜] ↥E) =
      vecZBlock10 hH.isTernaryDirectSum hH.isTernaryDirectSum (σ : H →ₗ[𝕜] H) :=
  LinearMap.ext fun u ↦ by simp [← DFunLike.congr_fun hH.toLinearMap_orthoTo₁ (σ u)]

theorem toLinearMap_zBlock11 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    (zBlock11 hH σ : ↥E →ₗ[𝕜] ↥E) =
      vecZBlock11 hH.isTernaryDirectSum hH.isTernaryDirectSum (σ : H →ₗ[𝕜] H) :=
  LinearMap.ext fun e ↦ by simp [← DFunLike.congr_fun hH.toLinearMap_orthoTo₁ (σ e)]

theorem toLinearMap_zBlock12 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    (zBlock12 hH σ : ↥J →ₗ[𝕜] ↥E) =
      vecZBlock12 hH.isTernaryDirectSum hH.isTernaryDirectSum (σ : H →ₗ[𝕜] H) :=
  LinearMap.ext fun j ↦ by simp [← DFunLike.congr_fun hH.toLinearMap_orthoTo₁ (σ j)]

theorem toLinearMap_zBlock20 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    (zBlock20 hH σ : ↥U →ₗ[𝕜] ↥J) =
      vecZBlock20 hH.isTernaryDirectSum hH.isTernaryDirectSum (σ : H →ₗ[𝕜] H) :=
  LinearMap.ext fun u ↦ by simp [← DFunLike.congr_fun hH.toLinearMap_orthoTo₂ (σ u)]

theorem toLinearMap_zBlock21 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    (zBlock21 hH σ : ↥E →ₗ[𝕜] ↥J) =
      vecZBlock21 hH.isTernaryDirectSum hH.isTernaryDirectSum (σ : H →ₗ[𝕜] H) :=
  LinearMap.ext fun e ↦ by simp [← DFunLike.congr_fun hH.toLinearMap_orthoTo₂ (σ e)]

theorem toLinearMap_zBlock22 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    (zBlock22 hH σ : ↥J →ₗ[𝕜] ↥J) =
      vecZBlock22 hH.isTernaryDirectSum hH.isTernaryDirectSum (σ : H →ₗ[𝕜] H) :=
  LinearMap.ext fun j ↦ by simp [← DFunLike.congr_fun hH.toLinearMap_orthoTo₂ (σ j)]

/-- Conjugating `σ : H →L[𝕜] H` by `hH.equivWithLp` yields the `3 × 3` block operator `blockOp3`
of the nine `zBlock` entries. -/
theorem conj_equivWithLp_eq_blockOp3 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    (hH.equivWithLp : H →L[𝕜] WithLp 2 (↥U × WithLp 2 (↥E × ↥J))) ∘L σ ∘L
        (hH.equivWithLp.symm : WithLp 2 (↥U × WithLp 2 (↥E × ↥J)) →L[𝕜] H) =
      blockOp3
        (zBlock00 hH σ) (zBlock01 hH σ) (zBlock02 hH σ)
        (zBlock10 hH σ) (zBlock11 hH σ) (zBlock12 hH σ)
        (zBlock20 hH σ) (zBlock21 hH σ) (zBlock22 hH σ) := by
  have := hH.completeSpace₀; have := hH.completeSpace₁; have := hH.completeSpace₂
  exact conj_orthogonalSumThreeEquiv_eq_blockOp3 σ U E J
    hH.isOrtho₀₁ hH.isOrtho₀₂ hH.isOrtho₁₂ hH.sup_eq_top

/-! #### Adjoint Block Identities and `2 × 2` Upper-Left Compression -/

/-- Dual inner-product relation between `zBlock00 hH σ` and `zBlock00 hH (adjoint σ)`. -/
theorem inner_zBlock00 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) (u₁ u₂ : ↥U) :
    ⟪u₁, zBlock00 hH σ u₂⟫_𝕜 = ⟪zBlock00 hH (adjoint σ) u₁, u₂⟫_𝕜 := by
  have := hH.completeSpace₀; simp [zBlock00, adjoint_inner_left, adjoint_inner_right]

/-- Dual inner-product relation between `zBlock01 hH σ` and `zBlock10 hH (adjoint σ)`. -/
theorem inner_zBlock01 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (u : ↥U) (e : ↥E) :
    ⟪u, zBlock01 hH σ e⟫_𝕜 = ⟪zBlock10 hH (adjoint σ) u, e⟫_𝕜 := by
  have := hH.completeSpace₀; have := hH.completeSpace₁
  simp [zBlock01, zBlock10, adjoint_inner_left, adjoint_inner_right]

/-- Dual inner-product relation between `zBlock02 hH σ` and `zBlock20 hH (adjoint σ)`. -/
theorem inner_zBlock02 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (u : ↥U) (j : ↥J) :
    ⟪u, zBlock02 hH σ j⟫_𝕜 = ⟪zBlock20 hH (adjoint σ) u, j⟫_𝕜 := by
  have := hH.completeSpace₀; have := hH.completeSpace₂
  simp [zBlock02, zBlock20, adjoint_inner_left, adjoint_inner_right]

/-- Dual inner-product relation between `zBlock11 hH σ` and `zBlock11 hH (adjoint σ)`. -/
theorem inner_zBlock11 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) (e₁ e₂ : ↥E) :
    ⟪e₁, zBlock11 hH σ e₂⟫_𝕜 = ⟪zBlock11 hH (adjoint σ) e₁, e₂⟫_𝕜 := by
  have := hH.completeSpace₁; simp [zBlock11, adjoint_inner_left, adjoint_inner_right]

/-- Dual inner-product relation between `zBlock12 hH σ` and `zBlock21 hH (adjoint σ)`. -/
theorem inner_zBlock12 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (e : ↥E) (j : ↥J) :
    ⟪e, zBlock12 hH σ j⟫_𝕜 = ⟪zBlock21 hH (adjoint σ) e, j⟫_𝕜 := by
  have := hH.completeSpace₁; have := hH.completeSpace₂
  simp [zBlock12, zBlock21, adjoint_inner_left, adjoint_inner_right]

/-- Dual inner-product relation between `zBlock22 hH σ` and `zBlock22 hH (adjoint σ)`. -/
theorem inner_zBlock22 (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) (j₁ j₂ : ↥J) :
    ⟪j₁, zBlock22 hH σ j₂⟫_𝕜 = ⟪zBlock22 hH (adjoint σ) j₁, j₂⟫_𝕜 := by
  have := hH.completeSpace₂; simp [zBlock22, adjoint_inner_left, adjoint_inner_right]

@[simp, grind =]
theorem zBlock00_adjoint (hH : IsOrthogonalTriple U E J) [CompleteSpace ↥U]
    (σ : H →L[𝕜] H) : zBlock00 hH (adjoint σ) = adjoint (zBlock00 hH σ) := by
  rw [eq_adjoint_iff]; intro u₁ u₂; exact (inner_zBlock00 hH σ u₁ u₂).symm

@[simp, grind =]
theorem zBlock01_adjoint (hH : IsOrthogonalTriple U E J)
    [CompleteSpace ↥U] [CompleteSpace ↥E] (σ : H →L[𝕜] H) :
    zBlock01 hH (adjoint σ) = adjoint (zBlock10 hH σ) := by
  rw [eq_adjoint_iff]; intro e u
  simp [zBlock01, zBlock10, adjoint_inner_left, adjoint_inner_right]

@[simp, grind =]
theorem zBlock02_adjoint (hH : IsOrthogonalTriple U E J)
    [CompleteSpace ↥U] [CompleteSpace ↥J] (σ : H →L[𝕜] H) :
    zBlock02 hH (adjoint σ) = adjoint (zBlock20 hH σ) := by
  rw [eq_adjoint_iff]; intro j u
  simp [zBlock02, zBlock20, adjoint_inner_left, adjoint_inner_right]

@[simp, grind =]
theorem zBlock10_adjoint (hH : IsOrthogonalTriple U E J)
    [CompleteSpace ↥U] [CompleteSpace ↥E] (σ : H →L[𝕜] H) :
    zBlock10 hH (adjoint σ) = adjoint (zBlock01 hH σ) := by
  rw [eq_adjoint_iff]; intro u e; exact (inner_zBlock01 hH σ u e).symm

@[simp, grind =]
theorem zBlock11_adjoint (hH : IsOrthogonalTriple U E J) [CompleteSpace ↥E]
    (σ : H →L[𝕜] H) : zBlock11 hH (adjoint σ) = adjoint (zBlock11 hH σ) := by
  rw [eq_adjoint_iff]; intro e₁ e₂; exact (inner_zBlock11 hH σ e₁ e₂).symm

@[simp, grind =]
theorem zBlock12_adjoint (hH : IsOrthogonalTriple U E J)
    [CompleteSpace ↥E] [CompleteSpace ↥J] (σ : H →L[𝕜] H) :
    zBlock12 hH (adjoint σ) = adjoint (zBlock21 hH σ) := by
  rw [eq_adjoint_iff]; intro j e
  simp [zBlock12, zBlock21, adjoint_inner_left, adjoint_inner_right]

@[simp, grind =]
theorem zBlock20_adjoint (hH : IsOrthogonalTriple U E J)
    [CompleteSpace ↥U] [CompleteSpace ↥J] (σ : H →L[𝕜] H) :
    zBlock20 hH (adjoint σ) = adjoint (zBlock02 hH σ) := by
  rw [eq_adjoint_iff]; intro u j; exact (inner_zBlock02 hH σ u j).symm

@[simp, grind =]
theorem zBlock21_adjoint (hH : IsOrthogonalTriple U E J)
    [CompleteSpace ↥E] [CompleteSpace ↥J] (σ : H →L[𝕜] H) :
    zBlock21 hH (adjoint σ) = adjoint (zBlock12 hH σ) := by
  rw [eq_adjoint_iff]; intro e j; exact (inner_zBlock12 hH σ e j).symm

@[simp, grind =]
theorem zBlock22_adjoint (hH : IsOrthogonalTriple U E J) [CompleteSpace ↥J]
    (σ : H →L[𝕜] H) : zBlock22 hH (adjoint σ) = adjoint (zBlock22 hH σ) := by
  rw [eq_adjoint_iff]; intro j₁ j₂; exact (inner_zBlock22 hH σ j₁ j₂).symm

/-- The `2 × 2` upper-left block operator `[[σ₀₀, σ₀₁], [σ₁₀, σ₁₁]]` on `WithLp 2 (↥U × ↥E)`. -/
def zBlockUpperLeft (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    WithLp 2 (↥U × ↥E) →L[𝕜] WithLp 2 (↥U × ↥E) :=
  blockOp (zBlock00 hH σ) (zBlock01 hH σ) (zBlock10 hH σ) (zBlock11 hH σ)

theorem zBlockUpperLeft_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    zBlockUpperLeft hH σ =
      blockOp (zBlock00 hH σ) (zBlock01 hH σ) (zBlock10 hH σ) (zBlock11 hH σ) := rfl

@[simp, grind =]
theorem zBlockUpperLeft_apply (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (p : WithLp 2 (↥U × ↥E)) :
    zBlockUpperLeft hH σ p =
      WithLp.toLp 2 (zBlock00 hH σ p.fst + zBlock01 hH σ p.snd,
        zBlock10 hH σ p.fst + zBlock11 hH σ p.snd) := rfl

/-- The compression `(U ⊔ E).subtypeL† ∘L σ ∘L (U ⊔ E).subtypeL` of `σ` onto `↥(U ⊔ E)`. -/
def zCompressionUpperLeft (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H) :
    ↥(U ⊔ E) →L[𝕜] ↥(U ⊔ E) :=
  have := hH.completeSpace_sup₀₁
  (U ⊔ E).subtypeL.adjoint ∘L σ ∘L (U ⊔ E).subtypeL

theorem zCompressionUpperLeft_def (hH : IsOrthogonalTriple U E J)
    [CompleteSpace ↥(U ⊔ E)] (σ : H →L[𝕜] H) :
    zCompressionUpperLeft hH σ = adjoint (U ⊔ E).subtypeL ∘L σ ∘L (U ⊔ E).subtypeL := by
  unfold zCompressionUpperLeft; congr 1

/-- Conjugating the compression of `σ` onto `↥(U ⊔ E)` by `hH.sup₀₁EquivWithLp` produces
`zBlockUpperLeft hH σ`. -/
theorem conj_sup₀₁EquivWithLp_zCompressionUpperLeft (hH : IsOrthogonalTriple U E J)
    (σ : H →L[𝕜] H) :
    (hH.sup₀₁EquivWithLp : ↥(U ⊔ E) →L[𝕜] WithLp 2 (↥U × ↥E)) ∘L
        zCompressionUpperLeft hH σ ∘L
        (hH.sup₀₁EquivWithLp.symm : WithLp 2 (↥U × ↥E) →L[𝕜] ↥(U ⊔ E)) =
      zBlockUpperLeft hH σ := by
  have := hH.completeSpace₀; have := hH.completeSpace₁; have := hH.completeSpace_sup₀₁
  ext p
  apply WithLp.ofLp_injective 2
  have hz : ((zCompressionUpperLeft hH σ) (hH.sup₀₁EquivWithLp.symm p) : H) =
      (U ⊔ E).starProjection (σ ((p.fst : H) + (p.snd : H))) := by
    rw [zCompressionUpperLeft_def]; simp [Submodule.adjoint_subtypeL]
  refine Prod.ext ?_ ?_
  · change hH.orthoTo₀ ((zCompressionUpperLeft hH σ) (hH.sup₀₁EquivWithLp.symm p) : H) =
      zBlock00 hH σ p.fst + zBlock01 hH σ p.snd
    rw [hz, IsOrthogonalTriple.orthoTo₀_def,
      Submodule.orthogonalProjectionOnto_starProjection_of_le (le_sup_left : U ≤ U ⊔ E),
      map_add, zBlock00_apply, zBlock01_apply, IsOrthogonalTriple.orthoTo₀_def]
    simp [map_add]
  · change hH.orthoTo₁ ((zCompressionUpperLeft hH σ) (hH.sup₀₁EquivWithLp.symm p) : H) =
      zBlock10 hH σ p.fst + zBlock11 hH σ p.snd
    rw [hz, IsOrthogonalTriple.orthoTo₁_def,
      Submodule.orthogonalProjectionOnto_starProjection_of_le (le_sup_right : E ≤ U ⊔ E),
      map_add, zBlock10_apply, zBlock11_apply, IsOrthogonalTriple.orthoTo₁_def]
    simp [map_add]

/-- Adjoint of `zBlockUpperLeft hH σ` is `zBlockUpperLeft hH (adjoint σ)`. -/
@[simp, grind =]
theorem adjoint_zBlockUpperLeft (hH : IsOrthogonalTriple U E J)
    [CompleteSpace ↥U] [CompleteSpace ↥E] (σ : H →L[𝕜] H) :
    adjoint (zBlockUpperLeft hH σ) = zBlockUpperLeft hH (adjoint σ) := by
  rw [zBlockUpperLeft_def, adjoint_blockOp, zBlockUpperLeft_def,
    ← zBlock00_adjoint hH σ, ← zBlock01_adjoint hH σ,
    ← zBlock10_adjoint hH σ, ← zBlock11_adjoint hH σ]

/-- Symmetry characterization of the upper-left `2 × 2` block: `zBlockUpperLeft hH σ` is
symmetric (`IsSymmetric`) if and only if `σ₀₀` and `σ₁₁` are symmetric and `σ₁₀` is the
inner-product adjoint of `σ₀₁`. -/
theorem isSymmetric_zBlockUpperLeft_iff (hH : IsOrthogonalTriple U E J)
    (σ : H →L[𝕜] H) :
    (zBlockUpperLeft hH σ : WithLp 2 (↥U × ↥E) →ₗ[𝕜] WithLp 2 (↥U × ↥E)).IsSymmetric ↔
      (zBlock00 hH σ : ↥U →ₗ[𝕜] ↥U).IsSymmetric ∧
      (zBlock11 hH σ : ↥E →ₗ[𝕜] ↥E).IsSymmetric ∧
      ∀ (u : ↥U) (e : ↥E), ⟪u, zBlock01 hH σ e⟫_𝕜 = ⟪zBlock10 hH σ u, e⟫_𝕜 := by
  have := hH.completeSpace₀; have := hH.completeSpace₁
  rw [← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric,
    ← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric,
    ← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric,
    zBlockUpperLeft_def, isSelfAdjoint_blockOp_iff]
  refine ⟨fun ⟨h0, h1, h01⟩ ↦ ⟨h0, h1, fun u e ↦ ?_⟩, fun ⟨h0, h1, h01⟩ ↦ ⟨h0, h1, ?_⟩⟩
  · rw [h01, adjoint_inner_right]
  · rw [eq_adjoint_iff]; intro e u; rw [← inner_conj_symm, h01 u e, inner_conj_symm]

/-- Self-adjointness of `σ` implies symmetry of `zBlockUpperLeft hH σ`. -/
theorem isSymmetric_zBlockUpperLeft_of_isSelfAdjoint (hH : IsOrthogonalTriple U E J)
    {σ : H →L[𝕜] H} (hσ : IsSelfAdjoint σ) :
    (zBlockUpperLeft hH σ : WithLp 2 (↥U × ↥E) →ₗ[𝕜] WithLp 2 (↥U × ↥E)).IsSymmetric := by
  have := hH.completeSpace₀; have := hH.completeSpace₁
  rw [← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, isSelfAdjoint_iff',
    adjoint_zBlockUpperLeft, hσ.adjoint_eq]

/-- Positivity `0 ≤ σ` transfers to `0 ≤ zBlockUpperLeft hH σ`. -/
theorem zBlockUpperLeft_nonneg (hH : IsOrthogonalTriple U E J)
    {σ : H →L[𝕜] H} (hσ : 0 ≤ σ) : 0 ≤ zBlockUpperLeft hH σ := by
  have := hH.completeSpace₀; have := hH.completeSpace₁; have := hH.completeSpace_sup₀₁
  have hpos : σ.IsPositive := nonneg_iff_isPositive.mp hσ
  have hcomp_pos : (zCompressionUpperLeft hH σ).IsPositive := by
    rw [zCompressionUpperLeft_def]
    simpa only [Submodule.adjoint_subtypeL] using hpos.orthogonalProjectionOnto_comp (U ⊔ E)
  rw [← conj_sup₀₁EquivWithLp_zCompressionUpperLeft hH σ, nonneg_iff_isPositive,
    ← isPositive_toLinearMap_iff]
  exact (LinearMap.isPositive_linearIsometryEquiv_conj_iff hH.sup₀₁EquivWithLp).mpr hcomp_pos

/-- A triple `(J₀, E', J') ∈ ↥U × ↥E × ↥J` solves the Hilbert `Z`-problem `(H, U, E, J, σ)` at
`E₀ ∈ ↥U` when `(J₀ : H) + J' = σ (E₀ + E')`. -/
def IsZSolution (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (E₀ : ↥U) (sol : ↥U × ↥E × ↥J) : Prop :=
  IsVecZSolution hH.isTernaryDirectSum hH.isTernaryDirectSum (σ : H →ₗ[𝕜] H) E₀ sol

theorem isZSolution_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (E₀ : ↥U) (sol : ↥U × ↥E × ↥J) :
    IsZSolution hH σ E₀ sol =
      IsVecZSolution hH.isTernaryDirectSum hH.isTernaryDirectSum
        (σ : H →ₗ[𝕜] H) E₀ sol := rfl

/-- Explicit Hilbert `Z`-problem equation `(J₀ : H) + J' = σ (E₀ + E')`. -/
@[grind =]
theorem isZSolution_iff (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (E₀ : ↥U) (sol : ↥U × ↥E × ↥J) :
    IsZSolution hH σ E₀ sol ↔
      (sol.1 : H) + (sol.2.2 : H) = σ ((E₀ : H) + (sol.2.1 : H)) :=
  isVecZSolution_iff hH.isTernaryDirectSum hH.isTernaryDirectSum (σ : H →ₗ[𝕜] H) E₀ sol

/-- Equivalence of the Hilbert `Z`-problem equation with the bounded block system
`σ₀₀ E₀ + σ₀₁ E' = J₀`, `σ₁₀ E₀ + σ₁₁ E' = 0`, `σ₂₀ E₀ + σ₂₁ E' = J'`. -/
@[grind =]
theorem isZSolution_iff_blocks (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (E₀ : ↥U) (sol : ↥U × ↥E × ↥J) :
    IsZSolution hH σ E₀ sol ↔
      zBlock00 hH σ E₀ + zBlock01 hH σ sol.2.1 = sol.1 ∧
      zBlock10 hH σ E₀ + zBlock11 hH σ sol.2.1 = 0 ∧
      zBlock20 hH σ E₀ + zBlock21 hH σ sol.2.1 = sol.2.2 := by
  rw [isZSolution_def, isVecZSolution_iff_blocks, ← toLinearMap_zBlock00 hH σ,
    ← toLinearMap_zBlock01 hH σ, ← toLinearMap_zBlock10 hH σ, ← toLinearMap_zBlock11 hH σ,
    ← toLinearMap_zBlock20 hH σ, ← toLinearMap_zBlock21 hH σ]
  rfl

/-- A bounded linear operator `σ_* : ↥U →L[𝕜] ↥U` is an effective operator of the Hilbert-space
`Z`-problem `(H, U, E, J, σ)` if `J₀ = σ_* E₀` whenever `(J₀, E', J')` solves the `Z`-problem at
`E₀`. -/
def IsEffectiveOp (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (σ_star : ↥U →L[𝕜] ↥U) : Prop :=
  ∀ (E₀ J₀ : ↥U) (E' : ↥E) (J' : ↥J), IsZSolution hH σ E₀ (J₀, E', J') → J₀ = σ_star E₀

theorem isEffectiveOp_def (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (σ_star : ↥U →L[𝕜] ↥U) :
    IsEffectiveOp hH σ σ_star =
      (∀ (E₀ J₀ : ↥U) (E' : ↥E) (J' : ↥J), IsZSolution hH σ E₀ (J₀, E', J') → J₀ = σ_star E₀) :=
  rfl

@[grind =]
theorem isEffectiveOp_iff (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (σ_star : ↥U →L[𝕜] ↥U) :
    IsEffectiveOp hH σ σ_star ↔
      ∀ (E₀ J₀ : ↥U) (E' : ↥E) (J' : ↥J), IsZSolution hH σ E₀ (J₀, E', J') → J₀ = σ_star E₀ :=
  Iff.rfl

/-- A bounded operator `σ_* : ↥U →L[𝕜] ↥U` is a Hilbert effective operator if and only if its
underlying linear map is a full-`U` vector-space effective operator. -/
theorem isEffectiveOp_iff_isFullVecEffectiveOp (hH : IsOrthogonalTriple U E J)
    (σ : H →L[𝕜] H) (σ_star : ↥U →L[𝕜] ↥U) :
    IsEffectiveOp hH σ σ_star ↔
      IsFullVecEffectiveOp hH.isTernaryDirectSum hH.isTernaryDirectSum
        (σ : H →ₗ[𝕜] H) ⇑σ_star :=
  ⟨fun h E₀ sol hsol ↦ h E₀ sol.1 sol.2.1 sol.2.2 hsol,
    fun h E₀ J₀ E' J' hsol ↦ h E₀ (J₀, E', J') hsol⟩

/-! #### Corollary 87 (`cor:KeyResultAppendixComposites`): Upper-Left Self-Adjoint Case -/

section FiniteDimensionalUpperLeftSelfAdjoint

/-- On a finite-dimensional Hilbert space, if the upper-left `2 × 2` block
`[[σ₀₀, σ₀₁], [σ₁₀, σ₁₁]]` is symmetric (equivalently self-adjoint), then `ker σ₁₁ ≤ ker σ₀₁` is
equivalent to `ran σ₁₀ ≤ ran σ₁₁`. -/
theorem ker_zBlock11_le_ker_zBlock01_iff_range_zBlock10_le_range_zBlock11
    [FiniteDimensional 𝕜 H] (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (hsa : (zBlockUpperLeft hH σ : WithLp 2 (↥U × ↥E) →ₗ[𝕜] WithLp 2 (↥U × ↥E)).IsSymmetric) :
    LinearMap.ker (zBlock11 hH σ : ↥E →ₗ[𝕜] ↥E) ≤ LinearMap.ker (zBlock01 hH σ : ↥E →ₗ[𝕜] ↥U) ↔
      LinearMap.range (zBlock10 hH σ : ↥U →ₗ[𝕜] ↥E) ≤
        LinearMap.range (zBlock11 hH σ : ↥E →ₗ[𝕜] ↥E) := by
  have := hH.completeSpace₀; have := hH.completeSpace₁
  obtain ⟨_, h11sym, h01inner⟩ := (isSymmetric_zBlockUpperLeft_iff hH σ).mp hsa
  have h11adj : ContinuousLinearMap.adjoint (zBlock11 hH σ) = zBlock11 hH σ :=
    LinearMap.IsSymmetric.clm_adjoint_eq h11sym
  have h01adj : ContinuousLinearMap.adjoint (zBlock01 hH σ) = zBlock10 hH σ := by
    rw [eq_comm, eq_adjoint_iff]; intro u e; exact (h01inner u e).symm
  have hker11 : (LinearMap.ker (zBlock11 hH σ : ↥E →ₗ[𝕜] ↥E))ᗮ =
      LinearMap.range (zBlock11 hH σ : ↥E →ₗ[𝕜] ↥E) := by
    rw [LinearMap.orthogonal_ker, ContinuousLinearMap.adjoint_toLinearMap, h11adj]
  have hker01 : (LinearMap.ker (zBlock01 hH σ : ↥E →ₗ[𝕜] ↥U))ᗮ =
      LinearMap.range (zBlock10 hH σ : ↥U →ₗ[𝕜] ↥E) := by
    rw [LinearMap.orthogonal_ker, ContinuousLinearMap.adjoint_toLinearMap, h01adj]
  refine ⟨fun h ↦ hker01 ▸ hker11 ▸ Submodule.orthogonal_le h, fun h ↦ ?_⟩
  have h_orth : (LinearMap.ker (zBlock01 hH σ : ↥E →ₗ[𝕜] ↥U))ᗮ ≤
      (LinearMap.ker (zBlock11 hH σ : ↥E →ₗ[𝕜] ↥E))ᗮ := by rwa [hker01, hker11]
  simpa only [Submodule.orthogonal_orthogonal] using Submodule.orthogonal_le h_orth

/-- Four-way `List.TFAE` characterization for finite-dimensional Hilbert `Z`-problems with
self-adjoint (symmetric) upper-left `2 × 2` block:
`(a)` `ker σ₁₁ ≤ ker σ₀₁`, `(b)` existence of a vector-space effective operator on `D_*(σ)`,
`(c)` `J₀ = 0` for every solution at `0`, and `(d)` `ran σ₁₀ ≤ ran σ₁₁`. -/
theorem effectiveOp_finiteDimensional_tfae [FiniteDimensional 𝕜 H]
    (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (hsa : (zBlockUpperLeft hH σ : WithLp 2 (↥U × ↥E) →ₗ[𝕜] WithLp 2 (↥U × ↥E)).IsSymmetric) :
    [LinearMap.ker (zBlock11 hH σ : ↥E →ₗ[𝕜] ↥E) ≤ LinearMap.ker (zBlock01 hH σ : ↥E →ₗ[𝕜] ↥U),
     ∃ f : ↥(vecZDomain hH.isTernaryDirectSum hH.isTernaryDirectSum
       (σ : H →ₗ[𝕜] H)) → ↥U,
       IsVecEffectiveOp hH.isTernaryDirectSum hH.isTernaryDirectSum
         (σ : H →ₗ[𝕜] H) f,
     ∀ sol : ↥U × ↥E × ↥J, IsZSolution hH σ 0 sol → sol.1 = 0,
     LinearMap.range (zBlock10 hH σ : ↥U →ₗ[𝕜] ↥E) ≤
       LinearMap.range (zBlock11 hH σ : ↥E →ₗ[𝕜] ↥E)].TFAE := by
  have htfae := vecEffectiveOp_tfae hH.isTernaryDirectSum hH.isTernaryDirectSum
    (σ : H →ₗ[𝕜] H)
  tfae_have 1 ↔ 2 := by
    rw [toLinearMap_zBlock11, toLinearMap_zBlock01]; exact htfae _ (by simp) _ (by simp)
  tfae_have 2 ↔ 3 := by
    simpa only [isZSolution_def] using htfae _ (by simp) _ (by simp)
  tfae_have 1 ↔ 4 :=
    ker_zBlock11_le_ker_zBlock01_iff_range_zBlock10_le_range_zBlock11 hH σ hsa
  tfae_finish

/-- Under upper-left `2 × 2` self-adjointness in finite dimension, `ker σ₁₁ ≤ ker σ₀₁` implies
`D_*(σ) = ⊤` (solutions exist at every `E₀ ∈ U`). -/
theorem vecZDomain_eq_top_of_ker_le_ker [FiniteDimensional 𝕜 H]
    (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (hsa : (zBlockUpperLeft hH σ : WithLp 2 (↥U × ↥E) →ₗ[𝕜] WithLp 2 (↥U × ↥E)).IsSymmetric)
    (hker : LinearMap.ker (zBlock11 hH σ : ↥E →ₗ[𝕜] ↥E) ≤
      LinearMap.ker (zBlock01 hH σ : ↥E →ₗ[𝕜] ↥U)) :
    vecZDomain hH.isTernaryDirectSum hH.isTernaryDirectSum (σ : H →ₗ[𝕜] H) = ⊤ := by
  rw [vecZDomain_eq_top_iff, ← toLinearMap_zBlock10, ← toLinearMap_zBlock11]
  exact (ker_zBlock11_le_ker_zBlock01_iff_range_zBlock10_le_range_zBlock11 hH σ hsa).mp hker

/-- In finite dimension, when `zBlockUpperLeft hH σ` is symmetric (self-adjoint) and
`ker σ₁₁ ≤ ker σ₀₁`, the unique bounded linear effective operator `σ_* : ↥U →L[𝕜] ↥U`. -/
def effectiveOpOfKerLeKer [FiniteDimensional 𝕜 H]
    (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (hsa : (zBlockUpperLeft hH σ : WithLp 2 (↥U × ↥E) →ₗ[𝕜] WithLp 2 (↥U × ↥E)).IsSymmetric)
    (hker : LinearMap.ker (zBlock11 hH σ : ↥E →ₗ[𝕜] ↥E) ≤
      LinearMap.ker (zBlock01 hH σ : ↥E →ₗ[𝕜] ↥U)) :
    ↥U →L[𝕜] ↥U :=
  have hker_vec :
      LinearMap.ker (vecZBlock11 hH.isTernaryDirectSum hH.isTernaryDirectSum
        (σ : H →ₗ[𝕜] H)) ≤
      LinearMap.ker (vecZBlock01 hH.isTernaryDirectSum hH.isTernaryDirectSum
        (σ : H →ₗ[𝕜] H)) := by
    rwa [← toLinearMap_zBlock11 hH σ, ← toLinearMap_zBlock01 hH σ]
  have htop :
      vecZDomain hH.isTernaryDirectSum hH.isTernaryDirectSum (σ : H →ₗ[𝕜] H) = ⊤ :=
    vecZDomain_eq_top_of_ker_le_ker hH σ hsa hker
  let incl : ↥U →ₗ[𝕜] ↥(vecZDomain hH.isTernaryDirectSum hH.isTernaryDirectSum
      (σ : H →ₗ[𝕜] H)) :=
    { toFun := fun u ↦ ⟨u, htop.symm ▸ trivial⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  LinearMap.toContinuousLinearMap <|
    (vecEffectiveOp hH.isTernaryDirectSum hH.isTernaryDirectSum
      (σ : H →ₗ[𝕜] H) hker_vec).comp incl

theorem effectiveOpOfKerLeKer_apply [FiniteDimensional 𝕜 H]
    (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (hsa : (zBlockUpperLeft hH σ : WithLp 2 (↥U × ↥E) →ₗ[𝕜] WithLp 2 (↥U × ↥E)).IsSymmetric)
    (hker : LinearMap.ker (zBlock11 hH σ : ↥E →ₗ[𝕜] ↥E) ≤
      LinearMap.ker (zBlock01 hH σ : ↥E →ₗ[𝕜] ↥U))
    (E₀ : ↥U) :
    effectiveOpOfKerLeKer hH σ hsa hker E₀ =
      vecEffectiveOp hH.isTernaryDirectSum hH.isTernaryDirectSum
        (σ : H →ₗ[𝕜] H) (by rwa [← toLinearMap_zBlock11 hH σ, ← toLinearMap_zBlock01 hH σ])
        ⟨E₀, (vecZDomain_eq_top_of_ker_le_ker hH σ hsa hker).symm ▸ trivial⟩ :=
  rfl

/-- `effectiveOpOfKerLeKer` satisfies `IsEffectiveOp`. -/
theorem isEffectiveOp_effectiveOpOfKerLeKer [FiniteDimensional 𝕜 H]
    (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (hsa : (zBlockUpperLeft hH σ : WithLp 2 (↥U × ↥E) →ₗ[𝕜] WithLp 2 (↥U × ↥E)).IsSymmetric)
    (hker : LinearMap.ker (zBlock11 hH σ : ↥E →ₗ[𝕜] ↥E) ≤
      LinearMap.ker (zBlock01 hH σ : ↥E →ₗ[𝕜] ↥U)) :
    IsEffectiveOp hH σ (effectiveOpOfKerLeKer hH σ hsa hker) := by
  intro E₀ J₀ E' J' hsol
  rw [effectiveOpOfKerLeKer_apply]
  have hker_vec :
      LinearMap.ker (vecZBlock11 hH.isTernaryDirectSum hH.isTernaryDirectSum
        (σ : H →ₗ[𝕜] H)) ≤
      LinearMap.ker (vecZBlock01 hH.isTernaryDirectSum hH.isTernaryDirectSum
        (σ : H →ₗ[𝕜] H)) := by
    rwa [← toLinearMap_zBlock11 hH σ, ← toLinearMap_zBlock01 hH σ]
  exact (vecEffectiveOp_apply_of_isVecZSolution hH.isTernaryDirectSum
    hH.isTernaryDirectSum (σ : H →ₗ[𝕜] H) hker_vec
    ⟨E₀, (vecZDomain_eq_top_of_ker_le_ker hH σ hsa hker).symm ▸ trivial⟩
    (J₀, E', J') hsol).symm

/-- Existence and uniqueness of the bounded linear effective operator `σ_* : ↥U →L[𝕜] ↥U` in
finite dimension under upper-left `2 × 2` self-adjointness and `ker σ₁₁ ≤ ker σ₀₁`
(agreeing with the vector-space effective operator on `D_*(σ) = U`). -/
theorem existsUnique_effectiveOp_of_ker_le_ker [FiniteDimensional 𝕜 H]
    (hH : IsOrthogonalTriple U E J) (σ : H →L[𝕜] H)
    (hsa : (zBlockUpperLeft hH σ : WithLp 2 (↥U × ↥E) →ₗ[𝕜] WithLp 2 (↥U × ↥E)).IsSymmetric)
    (hker : LinearMap.ker (zBlock11 hH σ : ↥E →ₗ[𝕜] ↥E) ≤
      LinearMap.ker (zBlock01 hH σ : ↥E →ₗ[𝕜] ↥U)) :
    ∃! σ_star : ↥U →L[𝕜] ↥U, IsEffectiveOp hH σ σ_star := by
  refine ⟨effectiveOpOfKerLeKer hH σ hsa hker,
    isEffectiveOp_effectiveOpOfKerLeKer hH σ hsa hker, fun σ' hσ' ↦ ?_⟩
  ext E₀
  have hE₀ : E₀ ∈ vecZDomain hH.isTernaryDirectSum hH.isTernaryDirectSum
      (σ : H →ₗ[𝕜] H) :=
    (vecZDomain_eq_top_of_ker_le_ker hH σ hsa hker).symm ▸ trivial
  obtain ⟨sol, hsol⟩ := mem_vecZDomain_iff.mp hE₀
  have h1 := isEffectiveOp_effectiveOpOfKerLeKer hH σ hsa hker E₀ sol.1 sol.2.1 sol.2.2 hsol
  have h2 := hσ' E₀ sol.1 sol.2.1 sol.2.2 hsol
  exact congrArg Subtype.val (h2.symm.trans h1)

end FiniteDimensionalUpperLeftSelfAdjoint

end HilbertZProblem

/-! ### Section 3: Joint Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

private lemma isOrtho_span_basisFun {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (ℂ ∙ EuclideanSpace.basisFun (Fin n) ℂ i).IsOrtho
      (ℂ ∙ EuclideanSpace.basisFun (Fin n) ℂ j) := by
  rw [Submodule.isOrtho_span]
  rintro _ ⟨rfl⟩ _ ⟨rfl⟩
  exact (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal.2 hij

private noncomputable def fin3WitnessMat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 3
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
    else if i = 1 ∧ j = 1 then 2
    else if i = 2 ∧ j = 2 then 4
    else 0

private noncomputable def fin3WitnessOp :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  fin3WitnessMat.toEuclideanLin.toContinuousLinearMap

private lemma fin3WitnessOp_isSelfAdjoint : IsSelfAdjoint fin3WitnessOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  refine Matrix.isSymmetric_toEuclideanLin_iff.mpr ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [fin3WitnessMat]

private lemma fin3WitnessOp_apply_basis (i : Fin 3) :
    fin3WitnessOp (EuclideanSpace.basisFun (Fin 3) ℂ i) =
      match i with
      | 0 => (3 : ℂ) • EuclideanSpace.basisFun (Fin 3) ℂ 0 +
          EuclideanSpace.basisFun (Fin 3) ℂ 1
      | 1 => EuclideanSpace.basisFun (Fin 3) ℂ 0 +
          (2 : ℂ) • EuclideanSpace.basisFun (Fin 3) ℂ 1
      | 2 => (4 : ℂ) • EuclideanSpace.basisFun (Fin 3) ℂ 2 := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [fin3WitnessOp, fin3WitnessMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      EuclideanSpace.basisFun_apply]

private noncomputable def fin3WitnessU : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) :=
  ℂ ∙ EuclideanSpace.basisFun (Fin 3) ℂ 0

private noncomputable def fin3WitnessE : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) :=
  ℂ ∙ EuclideanSpace.basisFun (Fin 3) ℂ 1

private noncomputable def fin3WitnessJ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) :=
  ℂ ∙ EuclideanSpace.basisFun (Fin 3) ℂ 2

private lemma fin3WitnessTriple :
    IsOrthogonalTriple fin3WitnessU fin3WitnessE fin3WitnessJ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  refine ⟨fin3WitnessU.isClosed_of_finiteDimensional, fin3WitnessE.isClosed_of_finiteDimensional,
    fin3WitnessJ.isClosed_of_finiteDimensional, isOrtho_span_basisFun (by decide),
    isOrtho_span_basisFun (by decide), isOrtho_span_basisFun (by decide), eq_top_iff.mpr ?_⟩
  intro x _
  rw [← b.sum_repr' x, Fin.sum_univ_three]
  exact Submodule.add_mem_sup
    (Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

private lemma fin3Witness_zBlock01_ne :
    zBlock01 fin3WitnessTriple fin3WitnessOp ≠ 0 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  let u₀ : ↥fin3WitnessU := ⟨b 0, Submodule.mem_span_singleton_self _⟩
  let e₁ : ↥fin3WitnessE := ⟨b 1, Submodule.mem_span_singleton_self _⟩
  have h01 : zBlock01 fin3WitnessTriple fin3WitnessOp e₁ = u₀ := by
    rw [zBlock01_apply, show fin3WitnessOp e₁ = (u₀ : _) + (2 : ℂ) • (e₁ : _) from
      fin3WitnessOp_apply_basis 1, map_add, map_smul]; simp
  intro h0
  have h1 := congrArg Subtype.val (DFunLike.congr_fun h0 e₁)
  rw [h01, zero_apply, Submodule.coe_zero] at h1
  exact b.orthonormal.ne_zero 0 h1

private lemma fin3Witness_zBlock11_bijective :
    Function.Bijective (zBlock11 fin3WitnessTriple fin3WitnessOp) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  let u₀ : ↥fin3WitnessU := ⟨b 0, Submodule.mem_span_singleton_self _⟩
  let e₁ : ↥fin3WitnessE := ⟨b 1, Submodule.mem_span_singleton_self _⟩
  have h11_e₁ : zBlock11 fin3WitnessTriple fin3WitnessOp e₁ = (2 : ℂ) • e₁ := by
    rw [zBlock11_apply, show fin3WitnessOp e₁ = (u₀ : _) + (2 : ℂ) • (e₁ : _) from
      fin3WitnessOp_apply_basis 1, map_add, map_smul]; simp
  have h11_eq : zBlock11 fin3WitnessTriple fin3WitnessOp =
      (2 : ℂ) • ContinuousLinearMap.id ℂ ↥fin3WitnessE := by
    ext e
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp e.2
    have he : e = c • e₁ := Subtype.ext hc.symm
    rw [he, map_smul, h11_e₁, smul_apply, id_apply, smul_comm]
  rw [h11_eq]
  refine ⟨fun x y hxy ↦ smul_right_injective ↥fin3WitnessE (by norm_num : (2 : ℂ) ≠ 0) hxy,
    fun y ↦ ⟨(2 : ℂ)⁻¹ • y, by simp [smul_smul]⟩⟩

private lemma fin3Witness_effectiveOp_ne_zero
    (hker : LinearMap.ker (zBlock11 fin3WitnessTriple fin3WitnessOp :
        ↥fin3WitnessE →ₗ[ℂ] ↥fin3WitnessE) ≤
      LinearMap.ker (zBlock01 fin3WitnessTriple fin3WitnessOp :
        ↥fin3WitnessE →ₗ[ℂ] ↥fin3WitnessU)) :
    effectiveOpOfKerLeKer fin3WitnessTriple fin3WitnessOp
      (isSymmetric_zBlockUpperLeft_of_isSelfAdjoint fin3WitnessTriple
        fin3WitnessOp_isSelfAdjoint) hker ≠ 0 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  let u₀ : ↥fin3WitnessU := ⟨b 0, Submodule.mem_span_singleton_self _⟩
  let e₁ : ↥fin3WitnessE :=
    ⟨-(2 : ℂ)⁻¹ • b 1, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
  let j₀ : ↥fin3WitnessU :=
    ⟨(5 / 2 : ℂ) • b 0, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
  have hsol : IsZSolution fin3WitnessTriple fin3WitnessOp u₀ (j₀, e₁, 0) := by
    rw [isZSolution_iff]
    change (5 / 2 : ℂ) • b 0 + 0 = fin3WitnessOp (b 0 + -(2 : ℂ)⁻¹ • b 1)
    rw [add_zero, map_add, map_smul, fin3WitnessOp_apply_basis 0, fin3WitnessOp_apply_basis 1]
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]; norm_num
  intro h0
  have hj0 := isEffectiveOp_effectiveOpOfKerLeKer fin3WitnessTriple fin3WitnessOp
    (isSymmetric_zBlockUpperLeft_of_isSelfAdjoint fin3WitnessTriple fin3WitnessOp_isSelfAdjoint)
    hker u₀ j₀ e₁ 0 hsol
  rw [h0, zero_apply] at hj0
  have hval := congrArg (fun x : ↥fin3WitnessU ↦ (x : EuclideanSpace ℂ (Fin 3)).ofLp 0) hj0
  simp [j₀, b, EuclideanSpace.basisFun_apply] at hval

/-- Concrete joint non-vacuity witness on `EuclideanSpace ℂ (Fin 3)` exercising an orthogonal
triple `U ⊕⊥ E ⊕⊥ J`, a non-diagonal self-adjoint operator `σ`, invertible `σ₁₁`, unique
`Z`-problem solutions, and the exact Schur-complement effective operator. -/
theorem exists_hilbertZProblem_fin3_witness :
    ∃ (U E J : Submodule ℂ (EuclideanSpace ℂ (Fin 3)))
      (hH : IsOrthogonalTriple U E J)
      (σ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))
      (σ_star : ↥U →L[ℂ] ↥U),
      IsSelfAdjoint σ ∧
      zBlock01 hH σ ≠ 0 ∧
      Function.Bijective (zBlock11 hH σ) ∧
      IsEffectiveOp hH σ σ_star ∧
      σ_star ≠ 0 ∧
      (∀ u : ↥U, ∃! sol : ↥U × ↥E × ↥J, IsZSolution hH σ u sol) := by
  have h11_bij_vec : Function.Bijective (vecZBlock11 fin3WitnessTriple.isTernaryDirectSum
      fin3WitnessTriple.isTernaryDirectSum
      (fin3WitnessOp : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))) := by
    rw [← toLinearMap_zBlock11 fin3WitnessTriple fin3WitnessOp]
    exact fin3Witness_zBlock11_bijective
  have hsa_ul := isSymmetric_zBlockUpperLeft_of_isSelfAdjoint fin3WitnessTriple
    fin3WitnessOp_isSelfAdjoint
  have hker : LinearMap.ker (zBlock11 fin3WitnessTriple fin3WitnessOp :
      ↥fin3WitnessE →ₗ[ℂ] ↥fin3WitnessE) ≤
      LinearMap.ker (zBlock01 fin3WitnessTriple fin3WitnessOp :
        ↥fin3WitnessE →ₗ[ℂ] ↥fin3WitnessU) := by
    rw [toLinearMap_zBlock11 fin3WitnessTriple fin3WitnessOp,
      LinearMap.ker_eq_bot.mpr h11_bij_vec.injective]
    exact bot_le
  exact ⟨fin3WitnessU, fin3WitnessE, fin3WitnessJ, fin3WitnessTriple, fin3WitnessOp,
    effectiveOpOfKerLeKer fin3WitnessTriple fin3WitnessOp hsa_ul hker,
    fin3WitnessOp_isSelfAdjoint, fin3Witness_zBlock01_ne, fin3Witness_zBlock11_bijective,
    isEffectiveOp_effectiveOpOfKerLeKer fin3WitnessTriple fin3WitnessOp hsa_ul hker,
    fin3Witness_effectiveOp_ne_zero hker, fun u ↦
      existsUnique_vecZSolution_of_bijective fin3WitnessTriple.isTernaryDirectSum
        fin3WitnessTriple.isTernaryDirectSum _ h11_bij_vec u⟩

/-- Concrete singular-`σ₁₁` witness on `EuclideanSpace ℂ (Fin 4)` with `IsSelfAdjoint σ`,
`σ₁₁ ≠ 0` yet `¬ Function.Bijective (zBlock11 hH σ)`, `ker σ₁₁ ≤ ker σ₀₁`, and a unique
effective operator `σ_star` while solutions at `E₀` are non-unique. -/
theorem exists_singularZBlock11_fin4_witness :
    ∃ (U E J : Submodule ℂ (EuclideanSpace ℂ (Fin 4)))
      (hH : IsOrthogonalTriple U E J)
      (σ : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4))
      (σ_star : ↥U →L[ℂ] ↥U),
      IsSelfAdjoint σ ∧
      zBlock11 hH σ ≠ 0 ∧
      ¬ Function.Bijective (zBlock11 hH σ) ∧
      LinearMap.ker (zBlock11 hH σ : ↥E →ₗ[ℂ] ↥E) ≤
        LinearMap.ker (zBlock01 hH σ : ↥E →ₗ[ℂ] ↥U) ∧
      IsEffectiveOp hH σ σ_star ∧
      (∃ sol₁ sol₂ : ↥U × ↥E × ↥J,
        sol₁ ≠ sol₂ ∧ IsZSolution hH σ 0 sol₁ ∧ IsZSolution hH σ 0 sol₂) := by
  let b := EuclideanSpace.basisFun (Fin 4) ℂ
  let U : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) := ℂ ∙ b 0
  let E : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) := (ℂ ∙ b 1) ⊔ (ℂ ∙ b 2)
  let J : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) := ℂ ∙ b 3
  have h01 : U ⟂ E := by
    rw [Submodule.isOrtho_iff_le, show E = (ℂ ∙ b 1) ⊔ (ℂ ∙ b 2) from rfl,
      ← Submodule.inf_orthogonal]
    exact le_inf (Submodule.isOrtho_iff_le.mp (isOrtho_span_basisFun (by decide)))
      (Submodule.isOrtho_iff_le.mp (isOrtho_span_basisFun (by decide)))
  have h12 : E ⟂ J := Submodule.isOrtho_iff_le.mpr <|
    sup_le (Submodule.isOrtho_iff_le.mp (isOrtho_span_basisFun (by decide)))
      (Submodule.isOrtho_iff_le.mp (isOrtho_span_basisFun (by decide)))
  have htop : U ⊔ E ⊔ J = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hx : x = x.ofLp 0 • b 0 + (x.ofLp 1 • b 1 + x.ofLp 2 • b 2) + x.ofLp 3 • b 3 := by
      ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
    rw [hx]
    exact Submodule.add_mem_sup
      (Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        (Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hH : IsOrthogonalTriple U E J :=
    ⟨U.isClosed_of_finiteDimensional, E.isClosed_of_finiteDimensional,
      J.isClosed_of_finiteDimensional,
      h01, isOrtho_span_basisFun (by decide), h12, htop⟩
  let A : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 3
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
      else if i = 1 ∧ j = 1 then 2
      else if i = 3 ∧ j = 3 then 4
      else 0
  let σ : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
    A.toEuclideanLin.toContinuousLinearMap
  have hsa : IsSelfAdjoint σ := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    refine Matrix.isSymmetric_toEuclideanLin_iff.mpr ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hσb1 : σ (b 1) = b 0 + (2 : ℂ) • b 1 := by
    ext i
    fin_cases i <;>
      simp [σ, A, Matrix.mulVec, dotProduct, Fin.sum_univ_four, b, EuclideanSpace.basisFun_apply]
  have hσb2 : σ (b 2) = 0 := by
    ext i
    fin_cases i <;>
      simp [σ, A, Matrix.mulVec, dotProduct, Fin.sum_univ_four, b, EuclideanSpace.basisFun_apply]
  let u0 : ↥U := ⟨b 0, Submodule.mem_span_singleton_self _⟩
  let eb1 : ↥E := ⟨b 1, Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)⟩
  let eb2 : ↥E := ⟨b 2, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩
  have h11_eb1 : zBlock11 hH σ eb1 = (2 : ℂ) • eb1 := by
    rw [zBlock11_apply, show σ eb1 = (u0 : _) + (2 : ℂ) • (eb1 : _) from hσb1, map_add, map_smul]
    simp
  have h11_ne : zBlock11 hH σ ≠ 0 := fun h0 ↦ by
    have h0_eb1 : ((2 : ℂ) • eb1 : ↥E) = 0 := h11_eb1.symm.trans (DFunLike.congr_fun h0 eb1)
    have hval := congrArg (fun x : ↥E ↦ (x : EuclideanSpace ℂ (Fin 4)).ofLp 1) h0_eb1
    simp [eb1, b, EuclideanSpace.basisFun_apply] at hval
  have heb2_ker : zBlock11 hH σ eb2 = 0 := by
    rw [zBlock11_apply, show σ eb2 = 0 from hσb2, map_zero]
  have h11_not_bij : ¬ Function.Bijective (zBlock11 hH σ) := fun hbij ↦ by
    have hval := congrArg (fun x : ↥E ↦ (x : EuclideanSpace ℂ (Fin 4)).ofLp 2)
      (hbij.injective (heb2_ker.trans (map_zero _).symm))
    simp [eb2, b, EuclideanSpace.basisFun_apply] at hval
  have h01_eb2 : zBlock01 hH σ eb2 = 0 := by
    rw [zBlock01_apply, show σ eb2 = 0 from hσb2, map_zero]
  have hker : LinearMap.ker (zBlock11 hH σ : ↥E →ₗ[ℂ] ↥E) ≤
      LinearMap.ker (zBlock01 hH σ : ↥E →ₗ[ℂ] ↥U) := by
    intro e he
    rw [LinearMap.mem_ker] at he ⊢
    obtain ⟨c1, hc1, c2, hc2, hce⟩ := Submodule.mem_sup.mp e.2
    obtain ⟨a1, ha1⟩ := Submodule.mem_span_singleton.mp hc1
    obtain ⟨a2, ha2⟩ := Submodule.mem_span_singleton.mp hc2
    have he_eq : e = a1 • eb1 + a2 • eb2 := Subtype.ext <| by
      rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, ← hce,
        ← ha1, ← ha2]
    have ha1_eq : (a1 • ((2 : ℂ) • eb1) : ↥E) = 0 := by
      have hhe : zBlock11 hH σ (a1 • eb1 + a2 • eb2) = 0 := he_eq ▸ he
      simpa only [map_add, map_smul, h11_eb1, heb2_ker, smul_zero, add_zero] using hhe
    have ha1_zero : a1 = 0 := by
      have hcoord := congrArg (fun x : ↥E ↦ (x : EuclideanSpace ℂ (Fin 4)).ofLp 1) ha1_eq
      have hcoord' : a1 * 2 = 0 := by
        simpa [eb1, b, EuclideanSpace.basisFun_apply, mul_comm] using hcoord
      exact (mul_eq_zero.mp hcoord').resolve_right (by norm_num)
    rw [he_eq, ha1_zero, zero_smul, zero_add, map_smul, ContinuousLinearMap.coe_coe, h01_eb2,
      smul_zero]
  have hsa_ul := isSymmetric_zBlockUpperLeft_of_isSelfAdjoint hH hsa
  let σ_star := effectiveOpOfKerLeKer hH σ hsa_ul hker
  have hsol_eb2 : IsZSolution hH σ 0 (0, eb2, 0) := by
    rw [isZSolution_iff]; simp only [Submodule.coe_zero, add_zero, zero_add]; exact hσb2.symm
  have hne_sol : ((0 : ↥U), (0 : ↥E), (0 : ↥J)) ≠ ((0 : ↥U), eb2, (0 : ↥J)) := fun h0 ↦ by
    have hval := congrArg (fun t : ↥U × ↥E × ↥J ↦ (t.2.1 : EuclideanSpace ℂ (Fin 4)).ofLp 2) h0
    simp [eb2, b, EuclideanSpace.basisFun_apply] at hval
  exact ⟨U, E, J, hH, σ, σ_star, hsa, h11_ne, h11_not_bij, hker,
    isEffectiveOp_effectiveOpOfKerLeKer hH σ hsa_ul hker,
    ⟨(0, 0, 0), (0, eb2, 0), hne_sol,
      isVecZSolution_zero hH.isTernaryDirectSum hH.isTernaryDirectSum _, hsol_eb2⟩⟩

end Witnesses

end Papers.arxiv_2210_05761
