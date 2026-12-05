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

public import Mathlib.LinearAlgebra.Projection

import Mathlib.Tactic.Abel

/-!
# Abstract Vector-Space Z-Problems and Effective Operators

Ternary internal direct-sum decompositions of vector spaces over a field, `3 × 3` operator block
decompositions, the abstract vector-space `Z`-problem and its solvability domain `D_*(σ)`, the
Schur-complement solution in the invertible-`(1, 1)`-block regime, and the fundamental existence,
uniqueness, and automatic linearity theorem for effective operators, formalized under standard
Lean axioms.

## Main declarations

* `IsTernaryDirectSum`, `ternaryTo₀`--`ternaryTo₂`,
  `ternaryProj₀`--`ternaryProj₂`, `ternaryEquivProd`: ternary
  internal direct-sum decompositions `V = V₀ ⊕ V₁ ⊕ V₂`, projections, and product equivalence.
* `vecZBlock00`--`vecZBlock22`: `3 × 3` linear block entries of `σ : V →ₗ[𝕜] W`
  with respect to ternary direct-sum decompositions of `V` and `W`.
* `IsVecZSolution`, `isVecZSolution_iff_blocks`, `vecZDomain`,
  `vecZDomain_eq_comap_range`, `IsVecEffectiveOp`,
  `IsFullVecEffectiveOp`: vector-space `Z`-problem solutions, solvability domain
  `D_*(σ) = σ₁₀⁻¹(ran σ₁₁)`, and effective operators.
* `vecSchurEffectiveOp`, `vecClassicalSol`,
  `existsUnique_vecZSolution_of_bijective`,
  `existsUnique_fullVecEffectiveOp_of_bijective`: unique classical `Z`-problem solution
  and Schur-complement effective operator `σ₀₀ - σ₀₁ σ₁₁⁻¹ σ₁₀` when `σ₁₁` is bijective.
* `vecEffectiveOp_tfae`, `linearMapOfIsVecEffectiveOp`,
  `vecEffectiveOp`, `existsUnique_vecEffectiveOp_of_ker_le_ker`: fundamental
  `List.TFAE` characterization, uniqueness, and automatic linearity of vector-space effective
  operators.

## Source correspondence

Cites `aipsamp.tex` (`arXiv:2210.05761`):
* `SectAbsTheoryCompositesVecSpFramework` (`VDecompAbsTheoryCompositesVecSpFramework`,
  `WDecompAbsTheoryCompositesVecSpFramework`, `DefOfSigmaSubblocksAppendix`):
  `IsTernaryDirectSum`, `ternaryProj₀`--`ternaryProj₂`,
  `ternaryTo₀`--`ternaryTo₂`, `ternaryEquivProd`,
  `vecZBlock00`--`vecZBlock22`.
* `DefZProbMainAppendix` (`DefZProbAppendix`, `DefZProbTriDecomppAppendix`, `DefZProbEqAppendix`,
  `DefZProbEffOpAppendix`) and `ZProbEquivFormPart1Appendix`--`ZProbEquivFormPart3Appendix`:
  `IsVecZSolution`, `isVecZSolution_iff_blocks`,
  `IsVecEffectiveOp`, `IsFullVecEffectiveOp`.
* `thm:AppendixThmMainClassicalZProbEffOp` (`ClassicSolnZProbAppendix`,
  `ClassicEffOperFormulaAppendix`): `vecSchurEffectiveOp`, `vecClassicalSol`,
  `isVecZSolution_iff_eq_vecClassicalSol`,
  `existsUnique_vecZSolution_of_bijective`,
  `vecZDomain_eq_top_of_bijective`,
  `existsUnique_fullVecEffectiveOp_of_bijective`.
* `thm:FundThmExistenceUniquenessSolvabilityZProbEffOpVecSp`
  (`ThmPartialAnswerQuestioniiPart1Appendix`, `FundFormulaForDStarSigma`,
  `PropPartialAnswerQuestioniiPart3Appendix`): `vecZDomain`,
  `vecZDomain_eq_comap_range`, `vecEffectiveOp_tfae`,
  `linearMapOfIsVecEffectiveOp`, `vecEffectiveOp`,
  `existsUnique_vecEffectiveOp_of_ker_le_ker`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

/-! ### Section 1: Ternary Internal Direct-Sum Decompositions of Vector Spaces -/

namespace Papers.arxiv_2210_05761
open Submodule LinearMap

section TernaryDirectSum
variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- Three submodules `V₀, V₁, V₂` of `V` form an internal ternary direct sum `V = V₀ ⊕ V₁ ⊕ V₂`
when `V₀` is complementary to `V₁ ⊔ V₂` and `V₁` is disjoint from `V₂`. -/
def IsTernaryDirectSum (V₀ V₁ V₂ : Submodule 𝕜 V) : Prop :=
  IsCompl V₀ (V₁ ⊔ V₂) ∧ Disjoint V₁ V₂

theorem isTernaryDirectSum_def (V₀ V₁ V₂ : Submodule 𝕜 V) :
    IsTernaryDirectSum V₀ V₁ V₂ = (IsCompl V₀ (V₁ ⊔ V₂) ∧ Disjoint V₁ V₂) := rfl

@[grind =]
theorem isTernaryDirectSum_iff {V₀ V₁ V₂ : Submodule 𝕜 V} :
    IsTernaryDirectSum V₀ V₁ V₂ ↔ IsCompl V₀ (V₁ ⊔ V₂) ∧ Disjoint V₁ V₂ := Iff.rfl

namespace IsTernaryDirectSum
variable {V₀ V₁ V₂ : Submodule 𝕜 V}

/-- Complementarity `IsCompl V₀ (V₁ ⊔ V₂)` from a ternary direct sum. -/
theorem isCompl₀ (hV : IsTernaryDirectSum V₀ V₁ V₂) : IsCompl V₀ (V₁ ⊔ V₂) := hV.1

/-- Disjointness of the second and third summands `V₁` and `V₂`. -/
theorem disjoint₁₂ (hV : IsTernaryDirectSum V₀ V₁ V₂) : Disjoint V₁ V₂ := hV.2

/-- Disjointness of the first and second summands `V₀` and `V₁`. -/
theorem disjoint₀₁ (hV : IsTernaryDirectSum V₀ V₁ V₂) : Disjoint V₀ V₁ :=
  hV.1.disjoint.mono_right le_sup_left

/-- Disjointness of the first and third summands `V₀` and `V₂`. -/
theorem disjoint₀₂ (hV : IsTernaryDirectSum V₀ V₁ V₂) : Disjoint V₀ V₂ :=
  hV.1.disjoint.mono_right le_sup_right

/-- The three summands span the ambient vector space: `V₀ ⊔ V₁ ⊔ V₂ = ⊤`. -/
theorem sup_eq_top (hV : IsTernaryDirectSum V₀ V₁ V₂) : V₀ ⊔ V₁ ⊔ V₂ = ⊤ := by
  rw [sup_assoc]; exact hV.1.sup_eq_top

/-- Swapping the second and third summands preserves `IsTernaryDirectSum`. -/
theorem swap23 (hV : IsTernaryDirectSum V₀ V₁ V₂) : IsTernaryDirectSum V₀ V₂ V₁ :=
  ⟨by simpa only [sup_comm] using hV.1, hV.2.symm⟩

/-- Swapping the first and second summands preserves `IsTernaryDirectSum`. -/
theorem swap12 (hV : IsTernaryDirectSum V₀ V₁ V₂) : IsTernaryDirectSum V₁ V₀ V₂ := by
  refine ⟨⟨?_, ?_⟩, hV.disjoint₀₂⟩
  · rw [Submodule.disjoint_def]
    intro x hx₁ hx₀₂
    obtain ⟨v₀, hv₀, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hx₀₂
    have hv₀_mem : v₀ ∈ V₁ ⊔ V₂ := by
      have heq : v₀ = (v₀ + v₂) - v₂ := (add_sub_cancel_right v₀ v₂).symm
      rw [heq]
      exact (V₁ ⊔ V₂).sub_mem (mem_sup_left hx₁) (mem_sup_right hv₂)
    have hv₀0 : v₀ = 0 := Submodule.disjoint_def.mp hV.1.disjoint v₀ hv₀ hv₀_mem
    have hv₂0 : v₂ = 0 :=
      Submodule.disjoint_def.mp hV.2 v₂ (by simpa only [hv₀0, zero_add] using hx₁) hv₂
    simp [hv₀0, hv₂0]
  · rw [codisjoint_iff, ← sup_assoc, sup_comm V₁ V₀, sup_assoc]
    exact hV.1.sup_eq_top

/-- Swapping the first and third summands preserves `IsTernaryDirectSum`. -/
theorem swap13 (hV : IsTernaryDirectSum V₀ V₁ V₂) : IsTernaryDirectSum V₂ V₁ V₀ :=
  hV.swap23.swap12.swap23

/-- Cyclic left rotation `(V₀, V₁, V₂) ↦ (V₁, V₂, V₀)` preserves `IsTernaryDirectSum`. -/
theorem rotateLeft (hV : IsTernaryDirectSum V₀ V₁ V₂) : IsTernaryDirectSum V₁ V₂ V₀ :=
  hV.swap12.swap23

/-- Cyclic right rotation `(V₀, V₁, V₂) ↦ (V₂, V₀, V₁)` preserves `IsTernaryDirectSum`. -/
theorem rotateRight (hV : IsTernaryDirectSum V₀ V₁ V₂) : IsTernaryDirectSum V₂ V₀ V₁ :=
  hV.swap23.swap12

/-- Complementarity `IsCompl V₁ (V₀ ⊔ V₂)` from a ternary direct sum. -/
theorem isCompl₁ (hV : IsTernaryDirectSum V₀ V₁ V₂) : IsCompl V₁ (V₀ ⊔ V₂) :=
  hV.swap12.isCompl₀

/-- Complementarity `IsCompl V₂ (V₀ ⊔ V₁)` from a ternary direct sum. -/
theorem isCompl₂ (hV : IsTernaryDirectSum V₀ V₁ V₂) : IsCompl V₂ (V₀ ⊔ V₁) :=
  hV.rotateRight.isCompl₀

/-- Zero-sum independence: if `v₀ + v₁ + v₂ = 0` with `vᵢ ∈ Vᵢ`, then each component is `0`. -/
theorem eq_zero_of_add_eq_zero (hV : IsTernaryDirectSum V₀ V₁ V₂)
    {v₀ : ↥V₀} {v₁ : ↥V₁} {v₂ : ↥V₂}
    (hsum : (v₀ : V) + (v₁ : V) + (v₂ : V) = 0) :
    v₀ = 0 ∧ v₁ = 0 ∧ v₂ = 0 := by
  have hv₀_eq : (v₀ : V) = -((v₁ : V) + (v₂ : V)) :=
    eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hsum)
  have hv₀_mem : (v₀ : V) ∈ V₁ ⊔ V₂ := by
    rw [hv₀_eq]
    exact (V₁ ⊔ V₂).neg_mem (Submodule.add_mem_sup v₁.2 v₂.2)
  have hv₀0 : (v₀ : V) = 0 := Submodule.disjoint_def.mp hV.1.disjoint v₀ v₀.2 hv₀_mem
  have hv₁₂ : (v₁ : V) + (v₂ : V) = 0 := by simpa only [hv₀0, zero_add] using hsum
  have hv₁0 : (v₁ : V) = 0 :=
    Submodule.disjoint_def.mp hV.2 v₁ v₁.2
      (by rw [eq_neg_of_add_eq_zero_left hv₁₂]; exact V₂.neg_mem v₂.2)
  have hv₂0 : (v₂ : V) = 0 := by simpa only [hv₁0, zero_add] using hv₁₂
  exact ⟨Subtype.ext hv₀0, Subtype.ext hv₁0, Subtype.ext hv₂0⟩

/-- Two ternary sums `v₀ + v₁ + v₂` and `v₀' + v₁' + v₂'` coincide if and only if all three
components coincide. -/
theorem add_eq_add_iff (hV : IsTernaryDirectSum V₀ V₁ V₂)
    {v₀ v₀' : ↥V₀} {v₁ v₁' : ↥V₁} {v₂ v₂' : ↥V₂} :
    (v₀ : V) + (v₁ : V) + (v₂ : V) = (v₀' : V) + (v₁' : V) + (v₂' : V) ↔
      v₀ = v₀' ∧ v₁ = v₁' ∧ v₂ = v₂' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hsub : ((v₀ - v₀' : ↥V₀) : V) + ((v₁ - v₁' : ↥V₁) : V) + ((v₂ - v₂' : ↥V₂) : V) = 0 := by
      simp only [Submodule.coe_sub]
      calc ((v₀ : V) - v₀') + ((v₁ : V) - v₁') + ((v₂ : V) - v₂')
          = ((v₀ : V) + v₁ + v₂) - ((v₀' : V) + v₁' + v₂') := by abel
        _ = 0 := sub_eq_zero.mpr h
    obtain ⟨h0, h1, h2⟩ := hV.eq_zero_of_add_eq_zero hsub
    exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

end IsTernaryDirectSum

section TernaryProjections
variable {V₀ V₁ V₂ : Submodule 𝕜 V}

/-- Typed linear projection `V →ₗ[𝕜] ↥V₀` onto `V₀` along `V₁ ⊔ V₂`. -/
def ternaryTo₀ (hV : IsTernaryDirectSum V₀ V₁ V₂) : V →ₗ[𝕜] ↥V₀ :=
  V₀.projectionOnto (V₁ ⊔ V₂) hV.isCompl₀

/-- Typed linear projection `V →ₗ[𝕜] ↥V₁` onto `V₁` along `V₀ ⊔ V₂`. -/
def ternaryTo₁ (hV : IsTernaryDirectSum V₀ V₁ V₂) : V →ₗ[𝕜] ↥V₁ :=
  V₁.projectionOnto (V₀ ⊔ V₂) hV.isCompl₁

/-- Typed linear projection `V →ₗ[𝕜] ↥V₂` onto `V₂` along `V₀ ⊔ V₁`. -/
def ternaryTo₂ (hV : IsTernaryDirectSum V₀ V₁ V₂) : V →ₗ[𝕜] ↥V₂ :=
  V₂.projectionOnto (V₀ ⊔ V₁) hV.isCompl₂

/-- Linear endomorphism projection `Γ_{V₀} : V →ₗ[𝕜] V` onto `V₀` along `V₁ ⊔ V₂`. -/
def ternaryProj₀ (hV : IsTernaryDirectSum V₀ V₁ V₂) : V →ₗ[𝕜] V :=
  V₀.projection (V₁ ⊔ V₂) hV.isCompl₀

/-- Linear endomorphism projection `Γ_{V₁} : V →ₗ[𝕜] V` onto `V₁` along `V₀ ⊔ V₂`. -/
def ternaryProj₁ (hV : IsTernaryDirectSum V₀ V₁ V₂) : V →ₗ[𝕜] V :=
  V₁.projection (V₀ ⊔ V₂) hV.isCompl₁

/-- Linear endomorphism projection `Γ_{V₂} : V →ₗ[𝕜] V` onto `V₂` along `V₀ ⊔ V₁`. -/
def ternaryProj₂ (hV : IsTernaryDirectSum V₀ V₁ V₂) : V →ₗ[𝕜] V :=
  V₂.projection (V₀ ⊔ V₁) hV.isCompl₂

theorem ternaryTo₀_def (hV : IsTernaryDirectSum V₀ V₁ V₂) :
    ternaryTo₀ hV = V₀.projectionOnto (V₁ ⊔ V₂) hV.isCompl₀ := rfl

theorem ternaryTo₁_def (hV : IsTernaryDirectSum V₀ V₁ V₂) :
    ternaryTo₁ hV = V₁.projectionOnto (V₀ ⊔ V₂) hV.isCompl₁ := rfl

theorem ternaryTo₂_def (hV : IsTernaryDirectSum V₀ V₁ V₂) :
    ternaryTo₂ hV = V₂.projectionOnto (V₀ ⊔ V₁) hV.isCompl₂ := rfl

theorem ternaryProj₀_def (hV : IsTernaryDirectSum V₀ V₁ V₂) :
    ternaryProj₀ hV = V₀.projection (V₁ ⊔ V₂) hV.isCompl₀ := rfl

theorem ternaryProj₁_def (hV : IsTernaryDirectSum V₀ V₁ V₂) :
    ternaryProj₁ hV = V₁.projection (V₀ ⊔ V₂) hV.isCompl₁ := rfl

theorem ternaryProj₂_def (hV : IsTernaryDirectSum V₀ V₁ V₂) :
    ternaryProj₂ hV = V₂.projection (V₀ ⊔ V₁) hV.isCompl₂ := rfl

@[simp, grind =]
theorem coe_ternaryTo₀_apply (hV : IsTernaryDirectSum V₀ V₁ V₂) (x : V) :
    (ternaryTo₀ hV x : V) = ternaryProj₀ hV x := rfl

@[simp, grind =]
theorem coe_ternaryTo₁_apply (hV : IsTernaryDirectSum V₀ V₁ V₂) (x : V) :
    (ternaryTo₁ hV x : V) = ternaryProj₁ hV x := rfl

@[simp, grind =]
theorem coe_ternaryTo₂_apply (hV : IsTernaryDirectSum V₀ V₁ V₂) (x : V) :
    (ternaryTo₂ hV x : V) = ternaryProj₂ hV x := rfl

@[simp]
theorem ternaryProj₀_apply_mem (hV : IsTernaryDirectSum V₀ V₁ V₂) (x : V) :
    ternaryProj₀ hV x ∈ V₀ := V₀.projection_apply_mem hV.isCompl₀ x

@[simp]
theorem ternaryProj₁_apply_mem (hV : IsTernaryDirectSum V₀ V₁ V₂) (x : V) :
    ternaryProj₁ hV x ∈ V₁ := V₁.projection_apply_mem hV.isCompl₁ x

@[simp]
theorem ternaryProj₂_apply_mem (hV : IsTernaryDirectSum V₀ V₁ V₂) (x : V) :
    ternaryProj₂ hV x ∈ V₂ := V₂.projection_apply_mem hV.isCompl₂ x

@[simp, grind =]
theorem ternaryTo₀_apply_coe₀ (hV : IsTernaryDirectSum V₀ V₁ V₂) (v₀ : ↥V₀) :
    ternaryTo₀ hV (v₀ : V) = v₀ := projectionOnto_apply_left hV.isCompl₀ v₀

@[simp, grind =]
theorem ternaryTo₀_apply_coe₁ (hV : IsTernaryDirectSum V₀ V₁ V₂) (v₁ : ↥V₁) :
    ternaryTo₀ hV (v₁ : V) = 0 :=
  projectionOnto_apply_of_mem_right hV.isCompl₀ (mem_sup_left v₁.2)

@[simp, grind =]
theorem ternaryTo₀_apply_coe₂ (hV : IsTernaryDirectSum V₀ V₁ V₂) (v₂ : ↥V₂) :
    ternaryTo₀ hV (v₂ : V) = 0 :=
  projectionOnto_apply_of_mem_right hV.isCompl₀ (mem_sup_right v₂.2)

@[simp, grind =]
theorem ternaryTo₁_apply_coe₀ (hV : IsTernaryDirectSum V₀ V₁ V₂) (v₀ : ↥V₀) :
    ternaryTo₁ hV (v₀ : V) = 0 :=
  projectionOnto_apply_of_mem_right hV.isCompl₁ (mem_sup_left v₀.2)

@[simp, grind =]
theorem ternaryTo₁_apply_coe₁ (hV : IsTernaryDirectSum V₀ V₁ V₂) (v₁ : ↥V₁) :
    ternaryTo₁ hV (v₁ : V) = v₁ := projectionOnto_apply_left hV.isCompl₁ v₁

@[simp, grind =]
theorem ternaryTo₁_apply_coe₂ (hV : IsTernaryDirectSum V₀ V₁ V₂) (v₂ : ↥V₂) :
    ternaryTo₁ hV (v₂ : V) = 0 :=
  projectionOnto_apply_of_mem_right hV.isCompl₁ (mem_sup_right v₂.2)

@[simp, grind =]
theorem ternaryTo₂_apply_coe₀ (hV : IsTernaryDirectSum V₀ V₁ V₂) (v₀ : ↥V₀) :
    ternaryTo₂ hV (v₀ : V) = 0 :=
  projectionOnto_apply_of_mem_right hV.isCompl₂ (mem_sup_left v₀.2)

@[simp, grind =]
theorem ternaryTo₂_apply_coe₁ (hV : IsTernaryDirectSum V₀ V₁ V₂) (v₁ : ↥V₁) :
    ternaryTo₂ hV (v₁ : V) = 0 :=
  projectionOnto_apply_of_mem_right hV.isCompl₂ (mem_sup_right v₁.2)

@[simp, grind =]
theorem ternaryTo₂_apply_coe₂ (hV : IsTernaryDirectSum V₀ V₁ V₂) (v₂ : ↥V₂) :
    ternaryTo₂ hV (v₂ : V) = v₂ := projectionOnto_apply_left hV.isCompl₂ v₂

@[simp, grind =]
theorem ternaryProj₀_apply_coe₀ (hV : IsTernaryDirectSum V₀ V₁ V₂) (v₀ : ↥V₀) :
    ternaryProj₀ hV (v₀ : V) = v₀ := projection_apply_left hV.isCompl₀ v₀

@[simp, grind =]
theorem ternaryProj₀_apply_coe₁ (hV : IsTernaryDirectSum V₀ V₁ V₂) (v₁ : ↥V₁) :
    ternaryProj₀ hV (v₁ : V) = 0 :=
  projection_apply_of_mem_right hV.isCompl₀ (mem_sup_left v₁.2)

@[simp, grind =]
theorem ternaryProj₀_apply_coe₂ (hV : IsTernaryDirectSum V₀ V₁ V₂) (v₂ : ↥V₂) :
    ternaryProj₀ hV (v₂ : V) = 0 :=
  projection_apply_of_mem_right hV.isCompl₀ (mem_sup_right v₂.2)

@[simp, grind =]
theorem ternaryProj₁_apply_coe₀ (hV : IsTernaryDirectSum V₀ V₁ V₂) (v₀ : ↥V₀) :
    ternaryProj₁ hV (v₀ : V) = 0 :=
  projection_apply_of_mem_right hV.isCompl₁ (mem_sup_left v₀.2)

@[simp, grind =]
theorem ternaryProj₁_apply_coe₁ (hV : IsTernaryDirectSum V₀ V₁ V₂) (v₁ : ↥V₁) :
    ternaryProj₁ hV (v₁ : V) = v₁ := projection_apply_left hV.isCompl₁ v₁

@[simp, grind =]
theorem ternaryProj₁_apply_coe₂ (hV : IsTernaryDirectSum V₀ V₁ V₂) (v₂ : ↥V₂) :
    ternaryProj₁ hV (v₂ : V) = 0 :=
  projection_apply_of_mem_right hV.isCompl₁ (mem_sup_right v₂.2)

@[simp, grind =]
theorem ternaryProj₂_apply_coe₀ (hV : IsTernaryDirectSum V₀ V₁ V₂) (v₀ : ↥V₀) :
    ternaryProj₂ hV (v₀ : V) = 0 :=
  projection_apply_of_mem_right hV.isCompl₂ (mem_sup_left v₀.2)

@[simp, grind =]
theorem ternaryProj₂_apply_coe₁ (hV : IsTernaryDirectSum V₀ V₁ V₂) (v₁ : ↥V₁) :
    ternaryProj₂ hV (v₁ : V) = 0 :=
  projection_apply_of_mem_right hV.isCompl₂ (mem_sup_right v₁.2)

@[simp, grind =]
theorem ternaryProj₂_apply_coe₂ (hV : IsTernaryDirectSum V₀ V₁ V₂) (v₂ : ↥V₂) :
    ternaryProj₂ hV (v₂ : V) = v₂ := projection_apply_left hV.isCompl₂ v₂

theorem ternaryProj₀_apply_of_mem₀ (hV : IsTernaryDirectSum V₀ V₁ V₂) {x : V} (hx : x ∈ V₀) :
    ternaryProj₀ hV x = x := ternaryProj₀_apply_coe₀ hV ⟨x, hx⟩

theorem ternaryProj₁_apply_of_mem₁ (hV : IsTernaryDirectSum V₀ V₁ V₂) {x : V} (hx : x ∈ V₁) :
    ternaryProj₁ hV x = x := ternaryProj₁_apply_coe₁ hV ⟨x, hx⟩

theorem ternaryProj₂_apply_of_mem₂ (hV : IsTernaryDirectSum V₀ V₁ V₂) {x : V} (hx : x ∈ V₂) :
    ternaryProj₂ hV x = x := ternaryProj₂_apply_coe₂ hV ⟨x, hx⟩

/-- Every vector `x : V` decomposes as the sum of its three ternary projections. -/
theorem ternaryProj_sum_apply (hV : IsTernaryDirectSum V₀ V₁ V₂) (x : V) :
    ternaryProj₀ hV x + ternaryProj₁ hV x + ternaryProj₂ hV x = x := by
  have hx : x ∈ V₀ ⊔ (V₁ ⊔ V₂) := hV.isCompl₀.sup_eq_top.symm ▸ trivial
  obtain ⟨v₀, hv₀, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hw
  let u₀ : ↥V₀ := ⟨v₀, hv₀⟩
  let u₁ : ↥V₁ := ⟨v₁, hv₁⟩
  let u₂ : ↥V₂ := ⟨v₂, hv₂⟩
  change ternaryProj₀ hV ((u₀ : V) + ((u₁ : V) + (u₂ : V))) +
      ternaryProj₁ hV ((u₀ : V) + ((u₁ : V) + (u₂ : V))) +
      ternaryProj₂ hV ((u₀ : V) + ((u₁ : V) + (u₂ : V))) =
    (u₀ : V) + ((u₁ : V) + (u₂ : V))
  simp [map_add, add_assoc]

/-- The three ternary direct-sum projections sum to the identity map `LinearMap.id`. -/
@[simp, grind =]
theorem ternaryProj_sum_eq_id (hV : IsTernaryDirectSum V₀ V₁ V₂) :
    ternaryProj₀ hV + ternaryProj₁ hV + ternaryProj₂ hV = LinearMap.id := by
  ext x; exact ternaryProj_sum_apply hV x

/-- Canonical linear equivalence `V ≃ₗ[𝕜] ↥V₀ × ↥V₁ × ↥V₂` associated to a ternary direct sum. -/
def ternaryEquivProd (hV : IsTernaryDirectSum V₀ V₁ V₂) :
    V ≃ₗ[𝕜] ↥V₀ × ↥V₁ × ↥V₂ where
  toFun x := (ternaryTo₀ hV x, ternaryTo₁ hV x, ternaryTo₂ hV x)
  invFun t := (t.1 : V) + (t.2.1 : V) + (t.2.2 : V)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp
  left_inv x := ternaryProj_sum_apply hV x
  right_inv t := by ext <;> simp [map_add]

theorem ternaryEquivProd_def (hV : IsTernaryDirectSum V₀ V₁ V₂) (x : V) :
    ternaryEquivProd hV x = (ternaryTo₀ hV x, ternaryTo₁ hV x, ternaryTo₂ hV x) := rfl

@[simp, grind =]
theorem ternaryEquivProd_apply_fst (hV : IsTernaryDirectSum V₀ V₁ V₂) (x : V) :
    (ternaryEquivProd hV x).1 = ternaryTo₀ hV x := rfl

@[simp, grind =]
theorem ternaryEquivProd_apply_snd_fst (hV : IsTernaryDirectSum V₀ V₁ V₂) (x : V) :
    (ternaryEquivProd hV x).2.1 = ternaryTo₁ hV x := rfl

@[simp, grind =]
theorem ternaryEquivProd_apply_snd_snd (hV : IsTernaryDirectSum V₀ V₁ V₂) (x : V) :
    (ternaryEquivProd hV x).2.2 = ternaryTo₂ hV x := rfl

@[simp, grind =]
theorem ternaryEquivProd_symm_apply (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (t : ↥V₀ × ↥V₁ × ↥V₂) :
    (ternaryEquivProd hV).symm t = (t.1 : V) + (t.2.1 : V) + (t.2.2 : V) := rfl

/-- Unique ternary direct-sum decomposition of every vector `v : V` as `v₀ + v₁ + v₂`. -/
theorem IsTernaryDirectSum.existsUnique_add (hV : IsTernaryDirectSum V₀ V₁ V₂) (v : V) :
    ∃! t : ↥V₀ × ↥V₁ × ↥V₂, (t.1 : V) + (t.2.1 : V) + (t.2.2 : V) = v :=
  (ternaryEquivProd hV).symm.toEquiv.bijective.existsUnique v

end TernaryProjections

end TernaryDirectSum


/-! ### Section 2: Vector-Space `3 × 3` Blocks, `Z`-Problem, and Effective Operators -/


section VecZProblem
variable {𝕜 V W : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
  {V₀ V₁ V₂ : Submodule 𝕜 V} {W₀ W₁ W₂ : Submodule 𝕜 W}

/-- `(0, 0)` linear block entry `σ₀₀ = Γ_{W₀} σ Γ_{V₀}|_{V₀} : ↥V₀ →ₗ[𝕜] ↥W₀`. -/
def vecZBlock00 (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) : ↥V₀ →ₗ[𝕜] ↥W₀ :=
  ternaryTo₀ hW ∘ₗ σ ∘ₗ ternaryProj₀ hV ∘ₗ V₀.subtype

/-- `(0, 1)` linear block entry `σ₀₁ = Γ_{W₀} σ Γ_{V₁}|_{V₁} : ↥V₁ →ₗ[𝕜] ↥W₀`. -/
def vecZBlock01 (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) : ↥V₁ →ₗ[𝕜] ↥W₀ :=
  ternaryTo₀ hW ∘ₗ σ ∘ₗ ternaryProj₁ hV ∘ₗ V₁.subtype

/-- `(0, 2)` linear block entry `σ₀₂ = Γ_{W₀} σ Γ_{V₂}|_{V₂} : ↥V₂ →ₗ[𝕜] ↥W₀`. -/
def vecZBlock02 (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) : ↥V₂ →ₗ[𝕜] ↥W₀ :=
  ternaryTo₀ hW ∘ₗ σ ∘ₗ ternaryProj₂ hV ∘ₗ V₂.subtype

/-- `(1, 0)` linear block entry `σ₁₀ = Γ_{W₁} σ Γ_{V₀}|_{V₀} : ↥V₀ →ₗ[𝕜] ↥W₁`. -/
def vecZBlock10 (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) : ↥V₀ →ₗ[𝕜] ↥W₁ :=
  ternaryTo₁ hW ∘ₗ σ ∘ₗ ternaryProj₀ hV ∘ₗ V₀.subtype

/-- `(1, 1)` linear block entry `σ₁₁ = Γ_{W₁} σ Γ_{V₁}|_{V₁} : ↥V₁ →ₗ[𝕜] ↥W₁`. -/
def vecZBlock11 (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) : ↥V₁ →ₗ[𝕜] ↥W₁ :=
  ternaryTo₁ hW ∘ₗ σ ∘ₗ ternaryProj₁ hV ∘ₗ V₁.subtype

/-- `(1, 2)` linear block entry `σ₁₂ = Γ_{W₁} σ Γ_{V₂}|_{V₂} : ↥V₂ →ₗ[𝕜] ↥W₁`. -/
def vecZBlock12 (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) : ↥V₂ →ₗ[𝕜] ↥W₁ :=
  ternaryTo₁ hW ∘ₗ σ ∘ₗ ternaryProj₂ hV ∘ₗ V₂.subtype

/-- `(2, 0)` linear block entry `σ₂₀ = Γ_{W₂} σ Γ_{V₀}|_{V₀} : ↥V₀ →ₗ[𝕜] ↥W₂`. -/
def vecZBlock20 (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) : ↥V₀ →ₗ[𝕜] ↥W₂ :=
  ternaryTo₂ hW ∘ₗ σ ∘ₗ ternaryProj₀ hV ∘ₗ V₀.subtype

/-- `(2, 1)` linear block entry `σ₂₁ = Γ_{W₂} σ Γ_{V₁}|_{V₁} : ↥V₁ →ₗ[𝕜] ↥W₂`. -/
def vecZBlock21 (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) : ↥V₁ →ₗ[𝕜] ↥W₂ :=
  ternaryTo₂ hW ∘ₗ σ ∘ₗ ternaryProj₁ hV ∘ₗ V₁.subtype

/-- `(2, 2)` linear block entry `σ₂₂ = Γ_{W₂} σ Γ_{V₂}|_{V₂} : ↥V₂ →ₗ[𝕜] ↥W₂`. -/
def vecZBlock22 (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) : ↥V₂ →ₗ[𝕜] ↥W₂ :=
  ternaryTo₂ hW ∘ₗ σ ∘ₗ ternaryProj₂ hV ∘ₗ V₂.subtype

theorem vecZBlock00_def (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) :
    vecZBlock00 hV hW σ =
      ternaryTo₀ hW ∘ₗ σ ∘ₗ ternaryProj₀ hV ∘ₗ V₀.subtype := rfl

theorem vecZBlock01_def (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) :
    vecZBlock01 hV hW σ =
      ternaryTo₀ hW ∘ₗ σ ∘ₗ ternaryProj₁ hV ∘ₗ V₁.subtype := rfl

theorem vecZBlock02_def (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) :
    vecZBlock02 hV hW σ =
      ternaryTo₀ hW ∘ₗ σ ∘ₗ ternaryProj₂ hV ∘ₗ V₂.subtype := rfl

theorem vecZBlock10_def (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) :
    vecZBlock10 hV hW σ =
      ternaryTo₁ hW ∘ₗ σ ∘ₗ ternaryProj₀ hV ∘ₗ V₀.subtype := rfl

theorem vecZBlock11_def (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) :
    vecZBlock11 hV hW σ =
      ternaryTo₁ hW ∘ₗ σ ∘ₗ ternaryProj₁ hV ∘ₗ V₁.subtype := rfl

theorem vecZBlock12_def (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) :
    vecZBlock12 hV hW σ =
      ternaryTo₁ hW ∘ₗ σ ∘ₗ ternaryProj₂ hV ∘ₗ V₂.subtype := rfl

theorem vecZBlock20_def (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) :
    vecZBlock20 hV hW σ =
      ternaryTo₂ hW ∘ₗ σ ∘ₗ ternaryProj₀ hV ∘ₗ V₀.subtype := rfl

theorem vecZBlock21_def (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) :
    vecZBlock21 hV hW σ =
      ternaryTo₂ hW ∘ₗ σ ∘ₗ ternaryProj₁ hV ∘ₗ V₁.subtype := rfl

theorem vecZBlock22_def (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) :
    vecZBlock22 hV hW σ =
      ternaryTo₂ hW ∘ₗ σ ∘ₗ ternaryProj₂ hV ∘ₗ V₂.subtype := rfl

@[simp, grind =]
theorem vecZBlock00_apply (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) (v₀ : ↥V₀) :
    vecZBlock00 hV hW σ v₀ = ternaryTo₀ hW (σ v₀) := by simp [vecZBlock00]

@[simp, grind =]
theorem vecZBlock01_apply (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) (v₁ : ↥V₁) :
    vecZBlock01 hV hW σ v₁ = ternaryTo₀ hW (σ v₁) := by simp [vecZBlock01]

@[simp, grind =]
theorem vecZBlock02_apply (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) (v₂ : ↥V₂) :
    vecZBlock02 hV hW σ v₂ = ternaryTo₀ hW (σ v₂) := by simp [vecZBlock02]

@[simp, grind =]
theorem vecZBlock10_apply (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) (v₀ : ↥V₀) :
    vecZBlock10 hV hW σ v₀ = ternaryTo₁ hW (σ v₀) := by simp [vecZBlock10]

@[simp, grind =]
theorem vecZBlock11_apply (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) (v₁ : ↥V₁) :
    vecZBlock11 hV hW σ v₁ = ternaryTo₁ hW (σ v₁) := by simp [vecZBlock11]

@[simp, grind =]
theorem vecZBlock12_apply (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) (v₂ : ↥V₂) :
    vecZBlock12 hV hW σ v₂ = ternaryTo₁ hW (σ v₂) := by simp [vecZBlock12]

@[simp, grind =]
theorem vecZBlock20_apply (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) (v₀ : ↥V₀) :
    vecZBlock20 hV hW σ v₀ = ternaryTo₂ hW (σ v₀) := by simp [vecZBlock20]

@[simp, grind =]
theorem vecZBlock21_apply (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) (v₁ : ↥V₁) :
    vecZBlock21 hV hW σ v₁ = ternaryTo₂ hW (σ v₁) := by simp [vecZBlock21]

@[simp, grind =]
theorem vecZBlock22_apply (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) (v₂ : ↥V₂) :
    vecZBlock22 hV hW σ v₂ = ternaryTo₂ hW (σ v₂) := by simp [vecZBlock22]

/-- A triple `sol = (w₀, v₁, w₂) ∈ ↥W₀ × ↥V₁ × ↥W₂` is a solution of the vector-space `Z`-problem
`(V, V₀, V₁, V₂, W, W₀, W₁, W₂, σ)` at `v₀ ∈ ↥V₀` when `w₀ + w₂ = σ (v₀ + v₁)`. -/
def IsVecZSolution (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂)
    (σ : V →ₗ[𝕜] W) (v₀ : ↥V₀) (sol : ↥W₀ × ↥V₁ × ↥W₂) : Prop :=
  (ternaryEquivProd hW).symm (sol.1, 0, sol.2.2) =
    σ ((ternaryEquivProd hV).symm (v₀, sol.2.1, 0))

theorem isVecZSolution_def (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂)
    (σ : V →ₗ[𝕜] W) (v₀ : ↥V₀) (sol : ↥W₀ × ↥V₁ × ↥W₂) :
    IsVecZSolution hV hW σ v₀ sol =
      ((ternaryEquivProd hW).symm (sol.1, 0, sol.2.2) =
        σ ((ternaryEquivProd hV).symm (v₀, sol.2.1, 0))) := rfl

/-- Explicit defining equation `(w₀ : W) + w₂ = σ (v₀ + v₁)` for `IsVecZSolution`. -/
@[grind =]
theorem isVecZSolution_iff (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂)
    (σ : V →ₗ[𝕜] W) (v₀ : ↥V₀) (sol : ↥W₀ × ↥V₁ × ↥W₂) :
    IsVecZSolution hV hW σ v₀ sol ↔
      (sol.1 : W) + (sol.2.2 : W) = σ ((v₀ : V) + (sol.2.1 : V)) := by
  simp [IsVecZSolution]

/-- Equivalence of the vector-space `Z`-problem equation with the `3 × 3` block system
`σ₀₀ v₀ + σ₀₁ v₁ = w₀`, `σ₁₀ v₀ + σ₁₁ v₁ = 0`, `σ₂₀ v₀ + σ₂₁ v₁ = w₂`. -/
@[grind =]
theorem isVecZSolution_iff_blocks (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂)
    (σ : V →ₗ[𝕜] W) (v₀ : ↥V₀) (sol : ↥W₀ × ↥V₁ × ↥W₂) :
    IsVecZSolution hV hW σ v₀ sol ↔
      vecZBlock00 hV hW σ v₀ + vecZBlock01 hV hW σ sol.2.1 = sol.1 ∧
      vecZBlock10 hV hW σ v₀ + vecZBlock11 hV hW σ sol.2.1 = 0 ∧
      vecZBlock20 hV hW σ v₀ + vecZBlock21 hV hW σ sol.2.1 = sol.2.2 := by
  rw [IsVecZSolution, LinearEquiv.symm_apply_eq, Prod.ext_iff, Prod.ext_iff]
  simp only [ternaryEquivProd_symm_apply, Submodule.coe_zero, add_zero, map_add,
    Prod.fst_add, Prod.snd_add, ternaryEquivProd_apply_fst,
    ternaryEquivProd_apply_snd_fst, ternaryEquivProd_apply_snd_snd,
    ← vecZBlock00_apply hV hW σ, ← vecZBlock01_apply hV hW σ,
    ← vecZBlock10_apply hV hW σ, ← vecZBlock11_apply hV hW σ,
    ← vecZBlock20_apply hV hW σ, ← vecZBlock21_apply hV hW σ]
  exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨h0.symm, h1.symm, h2.symm⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨h0.symm, h1.symm, h2.symm⟩⟩

/-- `(0, 0, 0)` is a solution of the vector-space `Z`-problem at `0`. -/
@[simp]
theorem isVecZSolution_zero (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) :
    IsVecZSolution hV hW σ 0 (0, 0, 0) := by
  simp [isVecZSolution_iff]

/-- Solutions of the vector-space `Z`-problem are closed under addition. -/
theorem IsVecZSolution.add {hV : IsTernaryDirectSum V₀ V₁ V₂}
    {hW : IsTernaryDirectSum W₀ W₁ W₂} {σ : V →ₗ[𝕜] W}
    {v₀ v₀' : ↥V₀} {sol sol' : ↥W₀ × ↥V₁ × ↥W₂}
    (h : IsVecZSolution hV hW σ v₀ sol) (h' : IsVecZSolution hV hW σ v₀' sol') :
    IsVecZSolution hV hW σ (v₀ + v₀') (sol + sol') := by
  rw [isVecZSolution_iff] at h h' ⊢
  calc ((sol + sol').1 : W) + ((sol + sol').2.2 : W)
      = ((sol.1 : W) + (sol.2.2 : W)) + ((sol'.1 : W) + (sol'.2.2 : W)) := by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
    _ = σ ((v₀ : V) + (sol.2.1 : V)) + σ ((v₀' : V) + (sol'.2.1 : V)) := by rw [h, h']
    _ = σ (((v₀ + v₀' : ↥V₀) : V) + ((sol + sol').2.1 : V)) := by
        rw [← map_add]; congr 1; simp only [Prod.snd_add, Prod.fst_add, Submodule.coe_add]; abel

/-- Solutions of the vector-space `Z`-problem are closed under scalar multiplication. -/
theorem IsVecZSolution.smul {hV : IsTernaryDirectSum V₀ V₁ V₂}
    {hW : IsTernaryDirectSum W₀ W₁ W₂} {σ : V →ₗ[𝕜] W}
    {v₀ : ↥V₀} {sol : ↥W₀ × ↥V₁ × ↥W₂} (c : 𝕜) (h : IsVecZSolution hV hW σ v₀ sol) :
    IsVecZSolution hV hW σ (c • v₀) (c • sol) := by
  rw [isVecZSolution_iff] at h ⊢
  calc ((c • sol).1 : W) + ((c • sol).2.2 : W)
      = c • ((sol.1 : W) + (sol.2.2 : W)) := by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, smul_add]
    _ = c • σ ((v₀ : V) + (sol.2.1 : V)) := by rw [h]
    _ = σ (((c • v₀ : ↥V₀) : V) + ((c • sol).2.1 : V)) := by
        rw [← map_smul]; congr 1
        simp only [Prod.smul_snd, Prod.smul_fst, Submodule.coe_smul_of_tower, smul_add]

/-- Solutions of the vector-space `Z`-problem are closed under subtraction. -/
theorem IsVecZSolution.sub {hV : IsTernaryDirectSum V₀ V₁ V₂}
    {hW : IsTernaryDirectSum W₀ W₁ W₂} {σ : V →ₗ[𝕜] W}
    {v₀ v₀' : ↥V₀} {sol sol' : ↥W₀ × ↥V₁ × ↥W₂}
    (h : IsVecZSolution hV hW σ v₀ sol) (h' : IsVecZSolution hV hW σ v₀' sol') :
    IsVecZSolution hV hW σ (v₀ - v₀') (sol - sol') := by
  simpa only [sub_eq_add_neg, neg_one_smul] using h.add (h'.smul (-1))

/-- The solvability domain `D_*(σ) ≤ V₀` consisting of all `v₀ ∈ ↥V₀` at which a solution of the
vector-space `Z`-problem exists. -/
def vecZDomain (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) : Submodule 𝕜 ↥V₀ where
  carrier := {v₀ : ↥V₀ | ∃ sol : ↥W₀ × ↥V₁ × ↥W₂, IsVecZSolution hV hW σ v₀ sol}
  zero_mem' := ⟨(0, 0, 0), isVecZSolution_zero hV hW σ⟩
  add_mem' := fun ⟨_, hs⟩ ⟨_, hs'⟩ ↦ ⟨_, hs.add hs'⟩
  smul_mem' := fun c _ ⟨_, hs⟩ ↦ ⟨_, hs.smul c⟩

theorem vecZDomain_def (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) :
    (vecZDomain hV hW σ : Set ↥V₀) =
      {v₀ : ↥V₀ | ∃ sol : ↥W₀ × ↥V₁ × ↥W₂, IsVecZSolution hV hW σ v₀ sol} := rfl

@[simp, grind =]
theorem mem_vecZDomain_iff {hV : IsTernaryDirectSum V₀ V₁ V₂}
    {hW : IsTernaryDirectSum W₀ W₁ W₂} {σ : V →ₗ[𝕜] W} {v₀ : ↥V₀} :
    v₀ ∈ vecZDomain hV hW σ ↔ ∃ sol : ↥W₀ × ↥V₁ × ↥W₂, IsVecZSolution hV hW σ v₀ sol := Iff.rfl

/-- Fundamental range-preimage formula `D_*(σ) = σ₁₀⁻¹(ran σ₁₁)`. -/
theorem vecZDomain_eq_comap_range (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) :
    vecZDomain hV hW σ = (LinearMap.range (vecZBlock11 hV hW σ)).comap (vecZBlock10 hV hW σ) := by
  ext v₀
  simp only [mem_vecZDomain_iff, Submodule.mem_comap, LinearMap.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨sol, hsol⟩
    obtain ⟨_, h1, _⟩ := (isVecZSolution_iff_blocks hV hW σ v₀ sol).mp hsol
    exact ⟨-sol.2.1, by rw [map_neg, neg_eq_iff_add_eq_zero, add_comm]; exact h1⟩
  · rintro ⟨u₁, hu₁⟩
    refine ⟨(vecZBlock00 hV hW σ v₀ + vecZBlock01 hV hW σ (-u₁), -u₁,
        vecZBlock20 hV hW σ v₀ + vecZBlock21 hV hW σ (-u₁)), ?_⟩
    rw [isVecZSolution_iff_blocks]
    exact ⟨rfl, by rw [map_neg, hu₁, add_neg_cancel], rfl⟩

/-- `D_*(σ)` is all of `↥V₀` if and only if `ran σ₁₀ ≤ ran σ₁₁`. -/
theorem vecZDomain_eq_top_iff (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) :
    vecZDomain hV hW σ = ⊤ ↔
      LinearMap.range (vecZBlock10 hV hW σ) ≤ LinearMap.range (vecZBlock11 hV hW σ) := by
  rw [vecZDomain_eq_comap_range, eq_top_iff]
  refine ⟨fun h _ ⟨v₀, hv₀⟩ ↦ ?_, fun h v₀ _ ↦ h ⟨v₀, rfl⟩⟩
  rw [← hv₀]
  exact h trivial

/-- A map `f : ↥(vecZDomain hV hW σ) → ↥W₀` is an effective operator of the vector-space `Z`-problem
if `sol.1 = f v₀` for every `v₀ ∈ D_*(σ)` and every solution `sol` at `v₀`. -/
def IsVecEffectiveOp (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W)
    (f : ↥(vecZDomain hV hW σ) → ↥W₀) : Prop :=
  ∀ (v₀ : ↥(vecZDomain hV hW σ)) (sol : ↥W₀ × ↥V₁ × ↥W₂),
    IsVecZSolution hV hW σ v₀.1 sol → sol.1 = f v₀

theorem isVecEffectiveOp_def (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W)
    (f : ↥(vecZDomain hV hW σ) → ↥W₀) :
    IsVecEffectiveOp hV hW σ f =
      (∀ (v₀ : ↥(vecZDomain hV hW σ)) (sol : ↥W₀ × ↥V₁ × ↥W₂),
        IsVecZSolution hV hW σ v₀.1 sol → sol.1 = f v₀) := rfl

@[grind =]
theorem isVecEffectiveOp_iff (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W)
    (f : ↥(vecZDomain hV hW σ) → ↥W₀) :
    IsVecEffectiveOp hV hW σ f ↔
      ∀ (v₀ : ↥(vecZDomain hV hW σ)) (sol : ↥W₀ × ↥V₁ × ↥W₂),
        IsVecZSolution hV hW σ v₀.1 sol → sol.1 = f v₀ := Iff.rfl

/-- Equivalent formulation of `IsVecEffectiveOp` quantifying directly over all `v₀ : ↥V₀`
and solutions `sol` at `v₀`. -/
theorem isVecEffectiveOp_iff_forall_mem (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W)
    (f : ↥(vecZDomain hV hW σ) → ↥W₀) :
    IsVecEffectiveOp hV hW σ f ↔
      ∀ (v₀ : ↥V₀) (sol : ↥W₀ × ↥V₁ × ↥W₂) (hsol : IsVecZSolution hV hW σ v₀ sol),
        sol.1 = f ⟨v₀, ⟨sol, hsol⟩⟩ :=
  ⟨fun hf v₀ sol hsol ↦ hf ⟨v₀, ⟨sol, hsol⟩⟩ sol hsol,
    fun hf ⟨v₀, _⟩ sol hsol ↦ hf v₀ sol hsol⟩

/-- Full-`V₀` effective operator predicate for a map `g : ↥V₀ → ↥W₀`. -/
def IsFullVecEffectiveOp (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) (g : ↥V₀ → ↥W₀) : Prop :=
  ∀ (v₀ : ↥V₀) (sol : ↥W₀ × ↥V₁ × ↥W₂), IsVecZSolution hV hW σ v₀ sol → sol.1 = g v₀

theorem isFullVecEffectiveOp_def (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) (g : ↥V₀ → ↥W₀) :
    IsFullVecEffectiveOp hV hW σ g =
      (∀ (v₀ : ↥V₀) (sol : ↥W₀ × ↥V₁ × ↥W₂), IsVecZSolution hV hW σ v₀ sol → sol.1 = g v₀) := rfl

@[grind =]
theorem isFullVecEffectiveOp_iff (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) (g : ↥V₀ → ↥W₀) :
    IsFullVecEffectiveOp hV hW σ g ↔
      ∀ (v₀ : ↥V₀) (sol : ↥W₀ × ↥V₁ × ↥W₂), IsVecZSolution hV hW σ v₀ sol → sol.1 = g v₀ :=
  Iff.rfl

/-- Restricting a full-`V₀` effective operator to `D_*(σ)` yields an `IsVecEffectiveOp` iff `g` is
a full-`V₀` effective operator. -/
theorem isFullVecEffectiveOp_iff_isVecEffectiveOp_comp (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) (g : ↥V₀ → ↥W₀) :
    IsFullVecEffectiveOp hV hW σ g ↔
      IsVecEffectiveOp hV hW σ (fun v₀ ↦ g v₀.1) := by
  rw [isFullVecEffectiveOp_iff, isVecEffectiveOp_iff_forall_mem]

/-- Any two effective operators on `D_*(σ)` are equal. -/
theorem IsVecEffectiveOp.unique {hV : IsTernaryDirectSum V₀ V₁ V₂}
    {hW : IsTernaryDirectSum W₀ W₁ W₂} {σ : V →ₗ[𝕜] W}
    {f g : ↥(vecZDomain hV hW σ) → ↥W₀}
    (hf : IsVecEffectiveOp hV hW σ f) (hg : IsVecEffectiveOp hV hW σ g) : f = g := by
  ext v₀
  obtain ⟨sol, hsol⟩ := v₀.2
  exact congrArg Subtype.val ((hf v₀ sol hsol).symm.trans (hg v₀ sol hsol))

/-! #### Classical Invertible-`σ₁₁` Schur-Complement Solution -/

/-- Classical Schur-complement effective operator `σ₀₀ - σ₀₁ ∘ₗ e₁₁⁻¹ ∘ₗ σ₁₀ : ↥V₀ →ₗ[𝕜] ↥W₀`
associated to an isomorphism `e₁₁ : ↥V₁ ≃ₗ[𝕜] ↥W₁`. -/
def vecSchurEffectiveOp (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W)
    (e₁₁ : ↥V₁ ≃ₗ[𝕜] ↥W₁) : ↥V₀ →ₗ[𝕜] ↥W₀ :=
  vecZBlock00 hV hW σ - vecZBlock01 hV hW σ ∘ₗ e₁₁.symm.toLinearMap ∘ₗ vecZBlock10 hV hW σ

theorem vecSchurEffectiveOp_def (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) (e₁₁ : ↥V₁ ≃ₗ[𝕜] ↥W₁) :
    vecSchurEffectiveOp hV hW σ e₁₁ =
      vecZBlock00 hV hW σ - vecZBlock01 hV hW σ ∘ₗ e₁₁.symm.toLinearMap ∘ₗ vecZBlock10 hV hW σ :=
  rfl

@[simp, grind =]
theorem vecSchurEffectiveOp_apply (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W)
    (e₁₁ : ↥V₁ ≃ₗ[𝕜] ↥W₁) (v₀ : ↥V₀) :
    vecSchurEffectiveOp hV hW σ e₁₁ v₀ =
      vecZBlock00 hV hW σ v₀ - vecZBlock01 hV hW σ (e₁₁.symm (vecZBlock10 hV hW σ v₀)) := rfl

/-- Classical solution triple `(σ_* v₀, -e₁₁⁻¹ (σ₁₀ v₀), σ₂₀ v₀ + σ₂₁ (-e₁₁⁻¹ (σ₁₀ v₀)))` of the
vector-space `Z`-problem at `v₀`. -/
def vecClassicalSol (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W)
    (e₁₁ : ↥V₁ ≃ₗ[𝕜] ↥W₁) (v₀ : ↥V₀) : ↥W₀ × ↥V₁ × ↥W₂ :=
  let v₁ : ↥V₁ := -e₁₁.symm (vecZBlock10 hV hW σ v₀)
  (vecSchurEffectiveOp hV hW σ e₁₁ v₀, v₁, vecZBlock20 hV hW σ v₀ + vecZBlock21 hV hW σ v₁)

theorem vecClassicalSol_def (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W)
    (e₁₁ : ↥V₁ ≃ₗ[𝕜] ↥W₁) (v₀ : ↥V₀) :
    vecClassicalSol hV hW σ e₁₁ v₀ =
      (vecSchurEffectiveOp hV hW σ e₁₁ v₀, -e₁₁.symm (vecZBlock10 hV hW σ v₀),
        vecZBlock20 hV hW σ v₀ + vecZBlock21 hV hW σ (-e₁₁.symm (vecZBlock10 hV hW σ v₀))) := rfl

@[simp, grind =]
theorem vecClassicalSol_fst (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W)
    (e₁₁ : ↥V₁ ≃ₗ[𝕜] ↥W₁) (v₀ : ↥V₀) :
    (vecClassicalSol hV hW σ e₁₁ v₀).1 = vecSchurEffectiveOp hV hW σ e₁₁ v₀ := rfl

@[simp, grind =]
theorem vecClassicalSol_snd_fst (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W)
    (e₁₁ : ↥V₁ ≃ₗ[𝕜] ↥W₁) (v₀ : ↥V₀) :
    (vecClassicalSol hV hW σ e₁₁ v₀).2.1 = -e₁₁.symm (vecZBlock10 hV hW σ v₀) := rfl

@[simp, grind =]
theorem vecClassicalSol_snd_snd (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W)
    (e₁₁ : ↥V₁ ≃ₗ[𝕜] ↥W₁) (v₀ : ↥V₀) :
    (vecClassicalSol hV hW σ e₁₁ v₀).2.2 =
      vecZBlock20 hV hW σ v₀ + vecZBlock21 hV hW σ (-e₁₁.symm (vecZBlock10 hV hW σ v₀)) := rfl

/-- When `e₁₁ : ↥V₁ ≃ₗ[𝕜] ↥W₁` represents `σ₁₁`, `sol` solves the vector-space `Z`-problem at `v₀`
if and only if `sol = vecClassicalSol hV hW σ e₁₁ v₀`. -/
theorem isVecZSolution_iff_eq_vecClassicalSol (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W)
    (e₁₁ : ↥V₁ ≃ₗ[𝕜] ↥W₁) (he₁₁ : e₁₁.toLinearMap = vecZBlock11 hV hW σ)
    (v₀ : ↥V₀) (sol : ↥W₀ × ↥V₁ × ↥W₂) :
    IsVecZSolution hV hW σ v₀ sol ↔ sol = vecClassicalSol hV hW σ e₁₁ v₀ := by
  have he (v₁ : ↥V₁) : vecZBlock11 hV hW σ v₁ = e₁₁ v₁ := by rw [← he₁₁]; rfl
  rw [isVecZSolution_iff_blocks]
  refine ⟨fun ⟨h0, h1, h2⟩ ↦ ?_, ?_⟩
  · have hv₁ : sol.2.1 = -e₁₁.symm (vecZBlock10 hV hW σ v₀) := by
      apply e₁₁.injective
      rw [map_neg, e₁₁.apply_symm_apply, ← he]
      exact eq_neg_of_add_eq_zero_right h1
    have hw₀ : sol.1 = vecSchurEffectiveOp hV hW σ e₁₁ v₀ := by
      rw [← h0, hv₁, map_neg, vecSchurEffectiveOp_apply, sub_eq_add_neg]
    have hw₂ : sol.2.2 =
        vecZBlock20 hV hW σ v₀ + vecZBlock21 hV hW σ (-e₁₁.symm (vecZBlock10 hV hW σ v₀)) := by
      rw [← h2, hv₁]
    exact Prod.ext hw₀ (Prod.ext hv₁ hw₂)
  · rintro rfl
    refine ⟨?_, ?_, rfl⟩
    · simp [vecClassicalSol_def, vecSchurEffectiveOp_apply, sub_eq_add_neg]
    · simp [vecClassicalSol_def, he]

/-- When `σ₁₁` is bijective, the vector-space `Z`-problem has a unique solution at every `v₀ : ↥V₀`,
given explicitly by `vecClassicalSol` for `LinearEquiv.ofBijective σ₁₁ h₁₁`. -/
theorem existsUnique_vecZSolution_of_bijective (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W)
    (h₁₁ : Function.Bijective (vecZBlock11 hV hW σ)) (v₀ : ↥V₀) :
    ∃! sol : ↥W₀ × ↥V₁ × ↥W₂, IsVecZSolution hV hW σ v₀ sol := by
  let e₁₁ := LinearEquiv.ofBijective (vecZBlock11 hV hW σ) h₁₁
  have he₁₁ : e₁₁.toLinearMap = vecZBlock11 hV hW σ := by ext; rfl
  exact ⟨vecClassicalSol hV hW σ e₁₁ v₀,
    (isVecZSolution_iff_eq_vecClassicalSol hV hW σ e₁₁ he₁₁ v₀ _).mpr rfl,
    fun sol hsol ↦ (isVecZSolution_iff_eq_vecClassicalSol hV hW σ e₁₁ he₁₁ v₀ sol).mp hsol⟩

/-- When `σ₁₁` is bijective, the solvability domain `D_*(σ)` equals `⊤` (all of `↥V₀`). -/
theorem vecZDomain_eq_top_of_bijective (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W)
    (h₁₁ : Function.Bijective (vecZBlock11 hV hW σ)) :
    vecZDomain hV hW σ = ⊤ := by
  rw [eq_top_iff]
  intro v₀ _
  exact ⟨_, (existsUnique_vecZSolution_of_bijective hV hW σ h₁₁ v₀).exists.choose_spec⟩

/-- When `e₁₁ : ↥V₁ ≃ₗ[𝕜] ↥W₁` represents `σ₁₁`, the Schur complement `vecSchurEffectiveOp` is a
full-`V₀` effective operator. -/
theorem isFullVecEffectiveOp_vecSchurEffectiveOp (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W)
    (e₁₁ : ↥V₁ ≃ₗ[𝕜] ↥W₁) (he₁₁ : e₁₁.toLinearMap = vecZBlock11 hV hW σ) :
    IsFullVecEffectiveOp hV hW σ ⇑(vecSchurEffectiveOp hV hW σ e₁₁) := by
  intro v₀ sol hsol
  rw [(isVecZSolution_iff_eq_vecClassicalSol hV hW σ e₁₁ he₁₁ v₀ sol).mp hsol]
  rfl

/-- Classical existence, uniqueness, and Schur-complement formula for the full-`V₀` effective
operator when `σ₁₁` is bijective. -/
theorem existsUnique_fullVecEffectiveOp_of_bijective (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W)
    (h₁₁ : Function.Bijective (vecZBlock11 hV hW σ)) :
    ∃! g : ↥V₀ → ↥W₀, IsFullVecEffectiveOp hV hW σ g := by
  let e₁₁ := LinearEquiv.ofBijective (vecZBlock11 hV hW σ) h₁₁
  have he₁₁ : e₁₁.toLinearMap = vecZBlock11 hV hW σ := by ext; rfl
  refine ⟨⇑(vecSchurEffectiveOp hV hW σ e₁₁),
    isFullVecEffectiveOp_vecSchurEffectiveOp hV hW σ e₁₁ he₁₁, fun g hg ↦ ?_⟩
  ext v₀
  exact congrArg Subtype.val ((hg v₀ (vecClassicalSol hV hW σ e₁₁ v₀)
    ((isVecZSolution_iff_eq_vecClassicalSol hV hW σ e₁₁ he₁₁ v₀ _).mpr rfl)).symm)

/-! #### Fundamental Theorem of Vector-Space Effective Operators -/

/-- Three-way characterization of when an effective operator exists on `D_*(σ)`:
`(a)` `ker σ₁₁ ≤ ker σ₀₁`, `(b)` existence of `f : ↥(D_*(σ)) → ↥W₀` satisfying `IsVecEffectiveOp`,
and `(c)` every solution at `0` has `w₀ = 0`. -/
theorem vecEffectiveOp_tfae (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W) :
    [LinearMap.ker (vecZBlock11 hV hW σ) ≤ LinearMap.ker (vecZBlock01 hV hW σ),
     ∃ f : ↥(vecZDomain hV hW σ) → ↥W₀, IsVecEffectiveOp hV hW σ f,
     ∀ sol : ↥W₀ × ↥V₁ × ↥W₂, IsVecZSolution hV hW σ 0 sol → sol.1 = 0].TFAE := by
  tfae_have 1 → 2 := by
    intro hker
    refine ⟨fun v₀ ↦ (Classical.choose v₀.2).1, fun v₀ sol hsol ↦ ?_⟩
    have hsol₀ : IsVecZSolution hV hW σ v₀.1 (Classical.choose v₀.2) := Classical.choose_spec v₀.2
    have hdiff : IsVecZSolution hV hW σ 0 (sol - Classical.choose v₀.2) := by
      simpa only [sub_self] using hsol.sub hsol₀
    obtain ⟨h0, h1, _⟩ := (isVecZSolution_iff_blocks hV hW σ 0 _).mp hdiff
    simp only [map_zero, zero_add, Prod.fst_sub, Prod.snd_sub] at h0 h1
    have hv₁ : sol.2.1 - (Classical.choose v₀.2).2.1 ∈ LinearMap.ker (vecZBlock01 hV hW σ) :=
      hker (LinearMap.mem_ker.mpr h1)
    exact sub_eq_zero.mp (h0.symm.trans (LinearMap.mem_ker.mp hv₁))
  tfae_have 2 → 3 := by
    rintro ⟨f, hf⟩ sol hsol
    have h0 : (0 : ↥V₀) ∈ vecZDomain hV hW σ := zero_mem _
    have hf0 : (0 : ↥W₀) = f ⟨0, h0⟩ :=
      hf ⟨0, h0⟩ (0, 0, 0) (isVecZSolution_zero hV hW σ)
    exact (hf ⟨0, h0⟩ sol hsol).trans hf0.symm
  tfae_have 3 → 1 := by
    intro hzero v₁ hv₁
    rw [LinearMap.mem_ker] at hv₁ ⊢
    have hsol : IsVecZSolution hV hW σ 0
        (vecZBlock01 hV hW σ v₁, v₁, vecZBlock21 hV hW σ v₁) := by
      rw [isVecZSolution_iff_blocks]
      simp [hv₁]
    exact hzero _ hsol
  tfae_finish

/-- Every function `f : ↥(D_*(σ)) → ↥W₀` satisfying `IsVecEffectiveOp` is automatically linear. -/
def linearMapOfIsVecEffectiveOp {hV : IsTernaryDirectSum V₀ V₁ V₂}
    {hW : IsTernaryDirectSum W₀ W₁ W₂} {σ : V →ₗ[𝕜] W}
    {f : ↥(vecZDomain hV hW σ) → ↥W₀} (hf : IsVecEffectiveOp hV hW σ f) :
    ↥(vecZDomain hV hW σ) →ₗ[𝕜] ↥W₀ where
  toFun := f
  map_add' x y := by
    obtain ⟨solx, hx⟩ := x.2
    obtain ⟨soly, hy⟩ := y.2
    have hxy : IsVecZSolution hV hW σ (x + y).1 (solx + soly) := hx.add hy
    rw [← hf (x + y) (solx + soly) hxy, ← hf x solx hx, ← hf y soly hy, Prod.fst_add]
  map_smul' c x := by
    obtain ⟨solx, hx⟩ := x.2
    have hcx : IsVecZSolution hV hW σ (c • x).1 (c • solx) := hx.smul c
    simpa only [RingHom.id_apply, Prod.smul_fst] using
      (hf (c • x) (c • solx) hcx).symm.trans (congrArg (c • ·) (hf x solx hx))

theorem linearMapOfIsVecEffectiveOp_def {hV : IsTernaryDirectSum V₀ V₁ V₂}
    {hW : IsTernaryDirectSum W₀ W₁ W₂} {σ : V →ₗ[𝕜] W}
    {f : ↥(vecZDomain hV hW σ) → ↥W₀} (hf : IsVecEffectiveOp hV hW σ f)
    (v₀ : ↥(vecZDomain hV hW σ)) :
    linearMapOfIsVecEffectiveOp hf v₀ = f v₀ := rfl

@[simp, grind =]
theorem coe_linearMapOfIsVecEffectiveOp {hV : IsTernaryDirectSum V₀ V₁ V₂}
    {hW : IsTernaryDirectSum W₀ W₁ W₂} {σ : V →ₗ[𝕜] W}
    {f : ↥(vecZDomain hV hW σ) → ↥W₀} (hf : IsVecEffectiveOp hV hW σ f) :
    ⇑(linearMapOfIsVecEffectiveOp hf) = f := rfl

/-- The canonical linear effective operator `σ_* : ↥(D_*(σ)) →ₗ[𝕜] ↥W₀` constructed when
`ker σ₁₁ ≤ ker σ₀₁`. -/
def vecEffectiveOp (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W)
    (hker : LinearMap.ker (vecZBlock11 hV hW σ) ≤ LinearMap.ker (vecZBlock01 hV hW σ)) :
    ↥(vecZDomain hV hW σ) →ₗ[𝕜] ↥W₀ :=
  linearMapOfIsVecEffectiveOp
    (Classical.choose_spec
      ((vecEffectiveOp_tfae hV hW σ _ (by simp) _ (by simp)).mp hker))

theorem vecEffectiveOp_def (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W)
    (hker : LinearMap.ker (vecZBlock11 hV hW σ) ≤ LinearMap.ker (vecZBlock01 hV hW σ)) :
    vecEffectiveOp hV hW σ hker =
      linearMapOfIsVecEffectiveOp
        (Classical.choose_spec
          ((vecEffectiveOp_tfae hV hW σ _ (by simp) _ (by simp)).mp hker)) := rfl

/-- `vecEffectiveOp` satisfies `IsVecEffectiveOp`. -/
theorem isVecEffectiveOp_vecEffectiveOp (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W)
    (hker : LinearMap.ker (vecZBlock11 hV hW σ) ≤ LinearMap.ker (vecZBlock01 hV hW σ)) :
    IsVecEffectiveOp hV hW σ ⇑(vecEffectiveOp hV hW σ hker) := by
  rw [vecEffectiveOp_def, coe_linearMapOfIsVecEffectiveOp]
  exact Classical.choose_spec ((vecEffectiveOp_tfae hV hW σ _ (by simp) _ (by simp)).mp hker)

/-- Evaluation of `vecEffectiveOp` on any solution `sol` at `v₀ ∈ D_*(σ)`. -/
theorem vecEffectiveOp_apply_of_isVecZSolution (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W)
    (hker : LinearMap.ker (vecZBlock11 hV hW σ) ≤ LinearMap.ker (vecZBlock01 hV hW σ))
    (v₀ : ↥(vecZDomain hV hW σ)) (sol : ↥W₀ × ↥V₁ × ↥W₂)
    (hsol : IsVecZSolution hV hW σ v₀.1 sol) :
    vecEffectiveOp hV hW σ hker v₀ = sol.1 :=
  (isVecEffectiveOp_vecEffectiveOp hV hW σ hker v₀ sol hsol).symm

/-- Every function `f : ↥(vecZDomain hV hW σ) → ↥W₀` satisfying `IsVecEffectiveOp` equals
`vecEffectiveOp`. -/
theorem eq_vecEffectiveOp_of_isVecEffectiveOp (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W)
    (hker : LinearMap.ker (vecZBlock11 hV hW σ) ≤ LinearMap.ker (vecZBlock01 hV hW σ))
    {f : ↥(vecZDomain hV hW σ) → ↥W₀} (hf : IsVecEffectiveOp hV hW σ f) :
    f = ⇑(vecEffectiveOp hV hW σ hker) :=
  hf.unique (isVecEffectiveOp_vecEffectiveOp hV hW σ hker)

/-- Existence and uniqueness of the linear effective operator `σ_* ∈ L(D_*(σ), W₀)` when
`ker σ₁₁ ≤ ker σ₀₁`. -/
theorem existsUnique_vecEffectiveOp_of_ker_le_ker (hV : IsTernaryDirectSum V₀ V₁ V₂)
    (hW : IsTernaryDirectSum W₀ W₁ W₂) (σ : V →ₗ[𝕜] W)
    (hker : LinearMap.ker (vecZBlock11 hV hW σ) ≤ LinearMap.ker (vecZBlock01 hV hW σ)) :
    ∃! L : ↥(vecZDomain hV hW σ) →ₗ[𝕜] ↥W₀, IsVecEffectiveOp hV hW σ ⇑L := by
  refine ⟨vecEffectiveOp hV hW σ hker, isVecEffectiveOp_vecEffectiveOp hV hW σ hker, fun L hL ↦ ?_⟩
  exact LinearMap.coe_injective (eq_vecEffectiveOp_of_isVecEffectiveOp hV hW σ hker hL)

end VecZProblem

end Papers.arxiv_2210_05761
