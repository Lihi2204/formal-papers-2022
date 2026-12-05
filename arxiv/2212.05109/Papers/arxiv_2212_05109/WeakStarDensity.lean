module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taduri Srinivasa Siva Rama Krishna Rao,
   "Orthogonality for biadjoints of operators", arXiv:2212.05109,
   https://arxiv.org/abs/2212.05109v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.WeakDual
public import TauCeti.Analysis.Normed.Module.TensorProduct.ProjectiveSeminorm
public import Papers.arxiv_2212_05109.Defs

import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Weak*-Operator Closedness, Projective Tensor Duality, and Weak* Density of Biadjoints

This module formalizes Lemma 5 of T. S. S. R. K. Rao,
*Orthogonality for biadjoints of operators* (`arXiv:2212.05109`, Section 2, `lines 172–179`),
together with the projective tensor duality identifications and weak*-operator closedness and
smallest-closed-subspace statements in Section 1 (`lines 85–87`):

1. **Weak*-operator closedness (`isClosed_rangeSubmodule_bidualAnnihilator_weakStarOperator`)**:
   $\mathcal{L}(X^{**}, Z^{\bot\bot})$ is closed in the weak*-operator topology of
   $\mathcal{L}(X^{**}, Y^{**})$.
2. **Projective tensor duality (`clmBidualEquivProjectiveTensorDual`,
   `bidualRangeEquivProjectiveTensorDual`)**:
   canonical isometric isomorphisms $\mathcal{L}(X, Y^{**}) \simeq (X \otimes_\pi Y^*)^*$ and
   $\mathcal{L}(X^{**}, Z^{\bot\bot}) \simeq (X^{**} \otimes_\pi (Y^* / Z^\bot))^*$.
3. **Elementary tensor separation
   (`elementaryTensorFunctional_eq_zero_of_forall_biadjoint_eq_zero`)**:
   if $(\Lambda \otimes \pi(y^*))(T^{**}) = 0$ for all $T \in \mathcal{L}(X, Z)$, then either
   $\Lambda = 0$ or $\pi(y^*) = 0$ (i.e. $y^* \in Z^\bot$).
4. **Lemma 5 & weak*-operator closure (`lemma_5_dense_weakStarOperator`,
   `lemma_5_dense_weakDual_projectiveTensor`, `closure_biadjointImage_weakStarOperator_eq`,
   `rangeSubmodule_bidualAnnihilator_le_of_isClosed_weakStarOperator`)**:
   for a subspace $Z \subseteq Y$, $M = \{T^{**} : T \in \mathcal{L}(X, Z)\}$ is weak*-dense in
   $(X^{**} \otimes_\pi (Y^* / Z^\bot))^*$ and its weak*-operator closure (and smallest
   weak*-operator closed subspace) in $\mathcal{L}(X^{**}, Y^{**})$ is
   $\mathcal{L}(X^{**}, Z^{\bot\bot})$. The quotient dual $Y^* / Z^\bot$ and rank-one operators
   are formalized directly via `Submodule.Quotient.mk` and `rankOneOperator`.

## Main declarations

* `Papers.arxiv_2212_05109.weakStarOperatorPairing`,
  `Papers.arxiv_2212_05109.isClosed_rangeSubmodule_bidualAnnihilator_weakStarOperator`.
* `Papers.arxiv_2212_05109.clmBidualEquivProjectiveTensorDual`,
  `Papers.arxiv_2212_05109.bidualRangeEquivProjectiveTensorDual`.
* `Papers.arxiv_2212_05109.biadjointToBidualRange`,
  `Papers.arxiv_2212_05109.biadjointImageSubmodule`.
* `Papers.arxiv_2212_05109.quotientTensorWeakStarBilin`,
  `Papers.arxiv_2212_05109.quotientTensorWeakStarPairing`.
* `Papers.arxiv_2212_05109.elementaryTensorFunctional_eq_zero_of_forall_biadjoint_eq_zero`,
  `Papers.arxiv_2212_05109.lemma_5_dense_weakStarOperator`,
  `Papers.arxiv_2212_05109.lemma_5_dense_weakDual_projectiveTensor`.
* `Papers.arxiv_2212_05109.closure_biadjointImage_weakStarOperator_eq`,
  `Papers.arxiv_2212_05109.rangeSubmodule_bidualAnnihilator_le_of_isClosed_weakStarOperator`.

## Source correspondence

* `main.tex` Section 1 (`lines 85–87`) and Section 2
  (`lines 172–179`, Lemma 5).
-/

public section

open Filter Metric Set Topology
open scoped TensorProduct Topology

namespace Papers.arxiv_2212_05109

section WeakStarTopologies

attribute [local instance] isClosed_strongDualAnnihilator

variable (𝕜 : Type*) {X Y : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Bilinear pairing inducing the weak*-operator topology on `ℒ(X**, Y**)`, sending
`(S, Λ ⊗ₜ y')` to `S Λ y'`. -/
noncomputable def weakStarOperatorPairing :
    (StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)) →ₗ[𝕜]
      (StrongDual 𝕜 (StrongDual 𝕜 X) ⊗[𝕜] StrongDual 𝕜 Y) →ₗ[𝕜] 𝕜 where
  toFun S :=
    TensorProduct.lift
      { toFun := fun Λ ↦
          { toFun := fun y' ↦ S Λ y'
            map_add' := fun a b ↦ map_add (S Λ) a b
            map_smul' := fun c a ↦ map_smul (S Λ) c a }
        map_add' := fun Λ₁ Λ₂ ↦ by
          ext y'
          simp
        map_smul' := fun c Λ ↦ by
          ext y'
          simp }
  map_add' S₁ S₂ := by
    ext ⟨Λ, y'⟩
    simp
  map_smul' c S := by
    ext ⟨Λ, y'⟩
    simp

@[simp]
theorem weakStarOperatorPairing_tmul
    (S : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))
    (Λ : StrongDual 𝕜 (StrongDual 𝕜 X)) (y' : StrongDual 𝕜 Y) :
    weakStarOperatorPairing 𝕜 S (Λ ⊗ₜ[𝕜] y') = S Λ y' := by
  simp [weakStarOperatorPairing]

/-- `ℒ(X**, Z⊥⊥)` is closed in the weak*-operator topology of `ℒ(X**, Y**)` (`main.tex`
line 86). -/
theorem isClosed_rangeSubmodule_bidualAnnihilator_weakStarOperator (Z : Submodule 𝕜 Y) :
    @IsClosed (WeakBilin (weakStarOperatorPairing 𝕜 (X := X) (Y := Y))) _
      ((rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z) :
        Set (StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))) :
        Set (WeakBilin (weakStarOperatorPairing 𝕜 (X := X) (Y := Y)))) := by
  let B := weakStarOperatorPairing 𝕜 (X := X) (Y := Y)
  let S_target : Set (WeakBilin B) :=
    ((rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z) :
      Set (StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))) :
      Set (WeakBilin B))
  change @IsClosed (WeakBilin B) _ S_target
  have heq : S_target =
      ⋂ (Λ : StrongDual 𝕜 (StrongDual 𝕜 X)) (y' : StrongDual 𝕜 Y)
        (_ : y' ∈ strongDualAnnihilator 𝕜 Z),
        { S : WeakBilin B | B S (Λ ⊗ₜ[𝕜] y') = 0 } := by
    ext S
    simp only [S_target, mem_iInter, mem_ofPred_eq, B]
    let S' : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) := S
    change S' ∈ rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z) ↔ _
    rw [mem_rangeSubmodule_iff]
    refine ⟨fun h Λ y' hy' ↦ ?_, fun h Λ ↦ (mem_bidualAnnihilator_iff 𝕜).mpr fun y' hy' ↦ ?_⟩
    · change weakStarOperatorPairing 𝕜 S' (Λ ⊗ₜ[𝕜] y') = 0
      rw [weakStarOperatorPairing_tmul]
      exact (mem_bidualAnnihilator_iff 𝕜).mp (h Λ) y' hy'
    · have h1 := h Λ y' hy'
      change weakStarOperatorPairing 𝕜 S' (Λ ⊗ₜ[𝕜] y') = 0 at h1
      rwa [weakStarOperatorPairing_tmul] at h1
  rw [heq]
  refine isClosed_iInter fun Λ ↦ isClosed_iInter fun y' ↦ isClosed_iInter fun _ ↦ ?_
  have hcont : Continuous fun S : WeakBilin B ↦ B S (Λ ⊗ₜ[𝕜] y') :=
    WeakBilin.eval_continuous B (Λ ⊗ₜ[𝕜] y')
  exact isClosed_singleton (x := (0 : 𝕜)).preimage hcont

/-- The linear map `T ↦ T**` embedding `ℒ(X, Z)` into `ℒ(X**, Z⊥⊥)`. -/
noncomputable def biadjointToBidualRange (Z : Submodule 𝕜 Y) :
    rangeSubmodule 𝕜 (X := X) Z →ₗ[𝕜]
      rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z) where
  toFun T :=
    ⟨biadjoint T.1, (mem_rangeSubmodule_iff 𝕜).mpr (biadjoint_mem_bidualAnnihilator 𝕜 T.2)⟩
  map_add' S T := Subtype.ext (biadjoint_add S.1 T.1)
  map_smul' c T := Subtype.ext (biadjoint_smul c T.1)

/-- The image submodule `M = {T** : T ∈ ℒ(X, Z)}` inside `ℒ(X**, Z⊥⊥)` (`main.tex` line 174). -/
noncomputable def biadjointImageSubmodule (Z : Submodule 𝕜 Y) :
    Submodule 𝕜 (rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z)) :=
  LinearMap.range (biadjointToBidualRange 𝕜 (X := X) Z)

@[simp]
theorem mem_biadjointImageSubmodule_iff {Z : Submodule 𝕜 Y}
    {S : rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z)} :
    S ∈ biadjointImageSubmodule 𝕜 Z ↔ ∃ T ∈ rangeSubmodule 𝕜 (X := X) Z, biadjoint T = S.1 := by
  simp only [biadjointImageSubmodule, LinearMap.mem_range, Subtype.exists]
  exact ⟨fun ⟨T, hT, heq⟩ ↦ ⟨T, hT, congrArg Subtype.val heq⟩,
    fun ⟨T, hT, heq⟩ ↦ ⟨T, hT, Subtype.ext heq⟩⟩

/-- Bilinear map `(Λ, π(y*)) ↦ S(Λ)(y*)` underlying `quotientTensorWeakStarPairing`. -/
noncomputable def quotientTensorWeakStarBilin (Z : Submodule 𝕜 Y)
    (S : rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z)) :
    StrongDual 𝕜 (StrongDual 𝕜 X) →ₗ[𝕜]
      (StrongDual 𝕜 Y ⧸ strongDualAnnihilator 𝕜 Z) →ₗ[𝕜] 𝕜 where
  toFun Λ :=
    (strongDualAnnihilator 𝕜 Z).liftQ
      { toFun := fun y' ↦ S.1 Λ y'
        map_add' := fun a b ↦ map_add (S.1 Λ) a b
        map_smul' := fun c a ↦ map_smul (S.1 Λ) c a }
      fun y' hy' ↦ (mem_bidualAnnihilator_iff 𝕜).mp ((mem_rangeSubmodule_iff 𝕜).mp S.2 Λ) y' hy'
  map_add' Λ₁ Λ₂ := by
    refine LinearMap.ext fun q ↦ ?_
    rcases Submodule.Quotient.mk_surjective _ q with ⟨y', rfl⟩
    simp only [LinearMap.add_apply, Submodule.liftQ_apply, map_add, add_apply]
    rfl
  map_smul' c Λ := by
    refine LinearMap.ext fun q ↦ ?_
    rcases Submodule.Quotient.mk_surjective _ q with ⟨y', rfl⟩
    simp only [LinearMap.smul_apply, Submodule.liftQ_apply, map_smul, smul_apply, RingHom.id_apply]
    rfl

/-- Canonical pairing between `ℒ(X**, Z⊥⊥)` and `X** ⊗ (Y* / Z⊥)` sending
`(S, Λ ⊗ₜ π(y*))` to `S(Λ)(y*)` (`main.tex` line 172). -/
noncomputable def quotientTensorWeakStarPairing (Z : Submodule 𝕜 Y) :
    rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z) →ₗ[𝕜]
      (StrongDual 𝕜 (StrongDual 𝕜 X) ⊗[𝕜]
        (StrongDual 𝕜 Y ⧸ strongDualAnnihilator 𝕜 Z)) →ₗ[𝕜] 𝕜 where
  toFun S := TensorProduct.lift (quotientTensorWeakStarBilin 𝕜 Z S)
  map_add' S₁ S₂ := by
    refine TensorProduct.ext' fun Λ q ↦ ?_
    rcases Submodule.Quotient.mk_surjective _ q with ⟨y', rfl⟩
    simp only [LinearMap.add_apply, TensorProduct.lift.tmul, quotientTensorWeakStarBilin,
      Submodule.coe_add, add_apply]
    rfl
  map_smul' c S := by
    refine TensorProduct.ext' fun Λ q ↦ ?_
    rcases Submodule.Quotient.mk_surjective _ q with ⟨y', rfl⟩
    simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, quotientTensorWeakStarBilin,
      SetLike.val_smul, smul_apply, RingHom.id_apply]
    rfl

@[simp]
theorem quotientTensorWeakStarPairing_tmul_mk (Z : Submodule 𝕜 Y)
    (S : rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z))
    (Λ : StrongDual 𝕜 (StrongDual 𝕜 X)) (y' : StrongDual 𝕜 Y) :
    quotientTensorWeakStarPairing 𝕜 Z S
        (Λ ⊗ₜ[𝕜] Submodule.Quotient.mk y') = S.1 Λ y' := by
  rfl

/-- Canonical isometric isomorphism `ℒ(X, Y**) ≃ₗᵢ[𝕜] (X ⊗_π Y*)*` (`main.tex` line 172). -/
noncomputable def clmBidualEquivProjectiveTensorDual :
    (X →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)) ≃ₗᵢ[𝕜]
      StrongDual 𝕜 (TauCeti.ProjectiveTensor 𝕜 X (StrongDual 𝕜 Y)) :=
  TauCeti.ProjectiveTensor.liftIsometry 𝕜 X (StrongDual 𝕜 Y) 𝕜

@[simp]
theorem clmBidualEquivProjectiveTensorDual_apply_tmul
    (T : X →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)) (x : X) (y' : StrongDual 𝕜 Y) :
    clmBidualEquivProjectiveTensorDual 𝕜 T ⟨x ⊗ₜ[𝕜] y'⟩ = T x y' :=
  TauCeti.ProjectiveTensor.liftIsometry_apply_tmul T x y'

private noncomputable def bidualAnnihilatorEquiv (Z : Submodule 𝕜 Y) :
    bidualAnnihilator 𝕜 Z ≃ₗᵢ[𝕜] strongDualAnnihilator 𝕜 (strongDualAnnihilator 𝕜 Z) where
  toFun η := ⟨η.1, (mem_strongDualAnnihilator_iff 𝕜).mpr ((mem_bidualAnnihilator_iff 𝕜).mp η.2)⟩
  invFun η := ⟨η.1, (mem_bidualAnnihilator_iff 𝕜).mpr ((mem_strongDualAnnihilator_iff 𝕜).mp η.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

private noncomputable def bidualAnnihilatorToQuotientDual (Z : Submodule 𝕜 Y) :
    bidualAnnihilator 𝕜 Z ≃ₗᵢ[𝕜]
      StrongDual 𝕜 (StrongDual 𝕜 Y ⧸ strongDualAnnihilator 𝕜 Z) :=
  (bidualAnnihilatorEquiv 𝕜 Z).trans
    (quotientStrongDualEquivAnnihilator 𝕜 (strongDualAnnihilator 𝕜 Z)).symm

private noncomputable def bidualRangeToQuotientDual (Z : Submodule 𝕜 Y)
    (S : rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z)) :
    StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜]
      StrongDual 𝕜 (StrongDual 𝕜 Y ⧸ strongDualAnnihilator 𝕜 Z) :=
  LinearMap.mkContinuous
    { toFun := fun Λ ↦
        bidualAnnihilatorToQuotientDual 𝕜 Z ⟨S.1 Λ, (mem_rangeSubmodule_iff 𝕜).mp S.2 Λ⟩
      map_add' := fun Λ₁ Λ₂ ↦ by
        rw [show (⟨S.1 (Λ₁ + Λ₂), (mem_rangeSubmodule_iff 𝕜).mp S.2 (Λ₁ + Λ₂)⟩ :
            bidualAnnihilator 𝕜 Z) =
            ⟨S.1 Λ₁, (mem_rangeSubmodule_iff 𝕜).mp S.2 Λ₁⟩ +
              ⟨S.1 Λ₂, (mem_rangeSubmodule_iff 𝕜).mp S.2 Λ₂⟩ from
          Subtype.ext (map_add S.1 Λ₁ Λ₂), map_add]
      map_smul' := fun c Λ ↦ by
        rw [show (⟨S.1 (c • Λ), (mem_rangeSubmodule_iff 𝕜).mp S.2 (c • Λ)⟩ :
            bidualAnnihilator 𝕜 Z) =
            c • ⟨S.1 Λ, (mem_rangeSubmodule_iff 𝕜).mp S.2 Λ⟩ from
          Subtype.ext (map_smul S.1 c Λ), map_smul, RingHom.id_apply] }
    ‖S‖ fun Λ ↦ by
      change ‖bidualAnnihilatorToQuotientDual 𝕜 Z ⟨S.1 Λ, _⟩‖ ≤ ‖S‖ * ‖Λ‖
      rw [(bidualAnnihilatorToQuotientDual 𝕜 Z).norm_map]
      exact S.1.le_opNorm Λ

private lemma bidualRangeToQuotientDual_apply (Z : Submodule 𝕜 Y)
    (S : rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z))
    (Λ : StrongDual 𝕜 (StrongDual 𝕜 X)) :
    bidualRangeToQuotientDual 𝕜 Z S Λ =
      bidualAnnihilatorToQuotientDual 𝕜 Z ⟨S.1 Λ, (mem_rangeSubmodule_iff 𝕜).mp S.2 Λ⟩ :=
  rfl

private noncomputable def quotientDualToBidualRange (Z : Submodule 𝕜 Y)
    (B : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜]
      StrongDual 𝕜 (StrongDual 𝕜 Y ⧸ strongDualAnnihilator 𝕜 Z)) :
    rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z) :=
  ⟨LinearMap.mkContinuous
    { toFun := fun Λ ↦ ((bidualAnnihilatorToQuotientDual 𝕜 Z).symm (B Λ)).1
      map_add' := fun Λ₁ Λ₂ ↦ by simp [map_add]
      map_smul' := fun c Λ ↦ by simp [map_smul] }
    ‖B‖ fun Λ ↦ by
      change ‖((bidualAnnihilatorToQuotientDual 𝕜 Z).symm (B Λ)).1‖ ≤ ‖B‖ * ‖Λ‖
      have hnorm : ‖((bidualAnnihilatorToQuotientDual 𝕜 Z).symm (B Λ)).1‖ =
          ‖(bidualAnnihilatorToQuotientDual 𝕜 Z).symm (B Λ)‖ := rfl
      rw [hnorm, (bidualAnnihilatorToQuotientDual 𝕜 Z).symm.norm_map]
      exact B.le_opNorm Λ,
  (mem_rangeSubmodule_iff 𝕜).mpr fun Λ ↦
    ((bidualAnnihilatorToQuotientDual 𝕜 Z).symm (B Λ)).2⟩

private lemma bidualRangeToQuotientDual_norm (Z : Submodule 𝕜 Y)
    (S : rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z)) :
    ‖bidualRangeToQuotientDual 𝕜 Z S‖ = ‖S‖ := by
  have hpt : ∀ Λ, ‖bidualRangeToQuotientDual 𝕜 Z S Λ‖ = ‖S.1 Λ‖ := fun Λ ↦
    (bidualAnnihilatorToQuotientDual 𝕜 Z).norm_map
      ⟨S.1 Λ, (mem_rangeSubmodule_iff 𝕜).mp S.2 Λ⟩
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun Λ ↦ ?_
    rw [hpt Λ]
    exact S.1.le_opNorm Λ
  · refine ContinuousLinearMap.opNorm_le_bound _
      (norm_nonneg (bidualRangeToQuotientDual 𝕜 Z S)) fun Λ ↦ ?_
    change ‖S.1 Λ‖ ≤ _
    rw [← hpt Λ]
    exact (bidualRangeToQuotientDual 𝕜 Z S).le_opNorm Λ

private noncomputable def bidualRangeEquivQuotientDualCLM (Z : Submodule 𝕜 Y) :
    rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z) ≃ₗᵢ[𝕜]
      (StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜]
        StrongDual 𝕜 (StrongDual 𝕜 Y ⧸ strongDualAnnihilator 𝕜 Z)) where
  toFun := bidualRangeToQuotientDual 𝕜 Z
  invFun := quotientDualToBidualRange 𝕜 Z
  left_inv S := by ext Λ y'; simp [bidualRangeToQuotientDual, quotientDualToBidualRange]
  right_inv B := by ext Λ q; simp [bidualRangeToQuotientDual, quotientDualToBidualRange]
  map_add' S₁ S₂ := by
    ext Λ q
    simp only [add_apply, bidualRangeToQuotientDual_apply]
    rw [show (⟨(S₁ + S₂).1 Λ, (mem_rangeSubmodule_iff 𝕜).mp (S₁ + S₂).2 Λ⟩ :
        bidualAnnihilator 𝕜 Z) =
        ⟨S₁.1 Λ, (mem_rangeSubmodule_iff 𝕜).mp S₁.2 Λ⟩ +
          ⟨S₂.1 Λ, (mem_rangeSubmodule_iff 𝕜).mp S₂.2 Λ⟩ from Subtype.ext rfl, map_add,
      add_apply]
  map_smul' c S := by
    ext Λ q
    simp only [smul_apply, RingHom.id_apply, bidualRangeToQuotientDual_apply]
    rw [show (⟨(c • S).1 Λ, (mem_rangeSubmodule_iff 𝕜).mp (c • S).2 Λ⟩ :
        bidualAnnihilator 𝕜 Z) =
        c • ⟨S.1 Λ, (mem_rangeSubmodule_iff 𝕜).mp S.2 Λ⟩ from Subtype.ext rfl, map_smul,
      smul_apply]
  norm_map' := bidualRangeToQuotientDual_norm 𝕜 Z

/-- Canonical isometric isomorphism `ℒ(X**, Z⊥⊥) ≃ₗᵢ[𝕜] (X** ⊗_π (Y* / Z⊥))*`
(`main.tex` line 175). -/
noncomputable def bidualRangeEquivProjectiveTensorDual (Z : Submodule 𝕜 Y) :
    rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z) ≃ₗᵢ[𝕜]
      StrongDual 𝕜 (TauCeti.ProjectiveTensor 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X))
        (StrongDual 𝕜 Y ⧸ strongDualAnnihilator 𝕜 Z)) :=
  (bidualRangeEquivQuotientDualCLM 𝕜 Z).trans
    (TauCeti.ProjectiveTensor.liftIsometry 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X))
      (StrongDual 𝕜 Y ⧸ strongDualAnnihilator 𝕜 Z) 𝕜)

@[simp]
theorem bidualRangeEquivProjectiveTensorDual_apply_tmul_mk (Z : Submodule 𝕜 Y)
    (S : rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z))
    (Λ : StrongDual 𝕜 (StrongDual 𝕜 X)) (y' : StrongDual 𝕜 Y) :
    bidualRangeEquivProjectiveTensorDual 𝕜 Z S ⟨Λ ⊗ₜ[𝕜] Submodule.Quotient.mk y'⟩ =
      S.1 Λ y' := by
  rw [bidualRangeEquivProjectiveTensorDual, LinearIsometryEquiv.trans_apply,
    TauCeti.ProjectiveTensor.liftIsometry_apply_tmul]
  change (bidualRangeEquivQuotientDualCLM 𝕜 Z S Λ) (Submodule.Quotient.mk y') = S.1 Λ y'
  change (quotientStrongDualEquivAnnihilator 𝕜 (strongDualAnnihilator 𝕜 Z)).symm
      ⟨S.1 Λ, (mem_strongDualAnnihilator_iff 𝕜).mpr
        ((mem_bidualAnnihilator_iff 𝕜).mp ((mem_rangeSubmodule_iff 𝕜).mp S.2 Λ))⟩
      (Submodule.Quotient.mk y') = S.1 Λ y'
  exact quotientStrongDualEquivAnnihilator_symm_apply_mk 𝕜 (strongDualAnnihilator 𝕜 Z) _ y'

end WeakStarTopologies

/-! ### Lemma 5: Weak*-Operator Density of Biadjoints -/

section Lemma5

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Rank-one bounded linear operator `x ↦ x' x • z` from `X` to `Y`. -/
noncomputable def rankOneOperator (x' : StrongDual 𝕜 X) (z : Y) : X →L[𝕜] Y :=
  x'.smulRight z

@[simp]
theorem rankOneOperator_apply (x' : StrongDual 𝕜 X) (z : Y) (x : X) :
    rankOneOperator x' z x = x' x • z := by
  rfl

theorem rankOneOperator_mem_rangeSubmodule {Z : Submodule 𝕜 Y}
    (x' : StrongDual 𝕜 X) {z : Y} (hz : z ∈ Z) :
    rankOneOperator x' z ∈ rangeSubmodule 𝕜 (X := X) Z :=
  (mem_rangeSubmodule_iff 𝕜).mpr fun x ↦ Z.smul_mem (x' x) hz

theorem biadjoint_rankOneOperator_apply (x' : StrongDual 𝕜 X) (z : Y)
    (Λ : StrongDual 𝕜 (StrongDual 𝕜 X)) (y' : StrongDual 𝕜 Y) :
    biadjoint (rankOneOperator x' z) Λ y' = Λ x' * y' z := by
  have hdual : dualMap (rankOneOperator x' z) y' = y' z • x' := by
    ext x
    simp [mul_comm]
  simp [hdual, mul_comm]

/-- **Elementary tensor separation in Lemma 5** (`arXiv:2212.05109`, `main.tex:177`): if
`(Λ ⊗ π(y*))(T**) = 0` for all `T ∈ ℒ(X, Z)`, then either `Λ = 0` or `π(y*) = 0` (i.e.
`y* ∈ Z⊥`). -/
theorem elementaryTensorFunctional_eq_zero_of_forall_biadjoint_eq_zero (Z : Submodule 𝕜 Y)
    {Λ : StrongDual 𝕜 (StrongDual 𝕜 X)} {y' : StrongDual 𝕜 Y}
    (hzero : ∀ T ∈ rangeSubmodule 𝕜 (X := X) Z, (biadjoint T Λ) y' = 0) :
    Λ = 0 ∨ y' ∈ strongDualAnnihilator 𝕜 Z := by
  by_cases hy' : y' ∈ strongDualAnnihilator 𝕜 Z
  · exact Or.inr hy'
  · left
    rw [mem_strongDualAnnihilator_iff, not_forall] at hy'
    obtain ⟨z, hz⟩ := hy'
    rw [not_imp] at hz
    obtain ⟨hz_mem, hz_ne⟩ := hz
    ext x'
    have h1 := hzero (rankOneOperator x' z) (rankOneOperator_mem_rangeSubmodule x' hz_mem)
    rw [biadjoint_rankOneOperator_apply] at h1
    exact (mul_eq_zero.mp h1).resolve_right hz_ne

private lemma dense_weakBilin_of_forall_pairing_eq_zero {E F : Type*}
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (M : Submodule 𝕜 E)
    (hsep : ∀ f : F, (∀ m ∈ M, B m f = 0) → ∀ e : E, B e f = 0) :
    Dense { x : WeakBilin B | (x : E) ∈ M } := by
  let _ : Module ℝ (WeakBilin B) := Module.compHom (WeakBilin B) (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 (WeakBilin B) :=
    ⟨fun r c x ↦ by
      change (r • c) • x = (algebraMap ℝ 𝕜 r) • (c • x)
      rw [Algebra.smul_def, mul_smul]⟩
  have : ContinuousSMul ℝ (WeakBilin B) :=
    ⟨(RCLike.continuous_ofReal.comp continuous_fst).smul
      (continuous_snd : Continuous fun p : ℝ × WeakBilin B ↦ p.2)⟩
  have : LocallyConvexSpace ℝ (WeakBilin B) := B.weakBilin_withSeminorms.toLocallyConvexSpace
  let Msub : Submodule 𝕜 (WeakBilin B) := M
  let Mset : Set (WeakBilin B) := Msub
  change Dense Mset
  rw [dense_iff_closure_eq]
  ext x₀
  simp only [mem_univ, iff_true]
  by_contra hx₀
  have hconv : Convex ℝ (closure Mset) := (Msub.restrictScalars ℝ).convex.closure
  have hsep_ex : ∃ (φ : StrongDual 𝕜 (WeakBilin B)) (u : ℝ),
      (∀ a ∈ closure Mset, RCLike.re (φ a) < u) ∧ u < RCLike.re (φ x₀) :=
    RCLike.geometric_hahn_banach_closed_point hconv isClosed_closure hx₀
  obtain ⟨φ, u, hφ_lt, hφ_gt⟩ := hsep_ex
  obtain ⟨f, rfl⟩ := LinearMap.dualEmbedding_surjective B φ
  have hM_zero : ∀ m ∈ M, B m f = 0 := by
    intro m hm
    by_contra hm_ne
    let c : 𝕜 := algebraMap ℝ 𝕜 ((u + 1) / ‖B m f‖ ^ 2) * star (B m f)
    let cm : WeakBilin B := (c • m : E)
    have hcm : cm ∈ closure Mset :=
      subset_closure (M.smul_mem c hm)
    have hval : RCLike.re (WeakBilin.eval B f cm) = u + 1 := by
      change RCLike.re (B (c • m) f) = u + 1
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      dsimp only [c]
      rw [mul_assoc, RCLike.star_def, RCLike.conj_mul,
        ← RCLike.algebraMap_eq_ofReal, ← map_pow, ← map_mul,
        RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re]
      have hpos : 0 < ‖B m f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hm_ne)
      exact div_mul_cancel₀ _ hpos.ne'
    linarith [hφ_lt _ hcm]
  have hx₀_zero : WeakBilin.eval B f x₀ = 0 := hsep f hM_zero x₀
  have h0_mem : (0 : WeakBilin B) ∈ closure Mset :=
    subset_closure M.zero_mem
  have h0_val : RCLike.re (WeakBilin.eval B f 0) = 0 := by
    change RCLike.re (B 0 f) = 0
    simp
  have hx₀_val : RCLike.re (WeakBilin.eval B f x₀) = 0 := by
    rw [hx₀_zero, map_zero]
  linarith [hφ_lt _ h0_mem, hφ_gt]

private lemma exists_dual_eq_of_separating {V W : Type*}
    [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    [FiniteDimensional 𝕜 W] (ev : V →ₗ[𝕜] Module.Dual 𝕜 W)
    (hsep : ∀ w : W, (∀ v : V, ev v w = 0) → w = 0)
    (φ : Module.Dual 𝕜 W) :
    ∃ v : V, ev v = φ := by
  have hann : (LinearMap.range ev).dualAnnihilator = ⊥ := by
    rw [eq_bot_iff]
    intro ψ hψ
    rw [Submodule.mem_bot]
    have hw : (Module.evalEquiv 𝕜 W).symm ψ = 0 := by
      refine hsep _ fun v ↦ ?_
      have h1 := (Submodule.mem_dualAnnihilator _).mp hψ (ev v) ⟨v, rfl⟩
      simpa using h1
    exact (Module.evalEquiv 𝕜 W).symm.injective (by simpa using hw)
  have hrange : LinearMap.range ev = ⊤ := Submodule.dualAnnihilator_eq_bot_iff.mp hann
  exact LinearMap.mem_range.mp (hrange ▸ Submodule.mem_top)

private lemma exists_bidual_finite_expansion {n : ℕ}
    (Λ : Fin n → StrongDual 𝕜 (StrongDual 𝕜 X)) :
    ∃ (m : ℕ) (e : Fin m → StrongDual 𝕜 (StrongDual 𝕜 X))
      (c : Fin n → Fin m → 𝕜) (x' : Fin m → StrongDual 𝕜 X),
      (∀ i : Fin n, Λ i = ∑ r : Fin m, c i r • e r) ∧
      (∀ r s : Fin m, e r (x' s) = if s = r then 1 else 0) := by
  let E₀ : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)) := Submodule.span 𝕜 (Set.range Λ)
  have hE₀_fin : Module.Finite 𝕜 E₀ := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range Λ)
  let b := Module.finBasis 𝕜 E₀
  let m := Module.finrank 𝕜 E₀
  let evX : StrongDual 𝕜 X →ₗ[𝕜] Module.Dual 𝕜 E₀ :=
    { toFun := fun x' ↦
        { toFun := fun e ↦ e.1 x'
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_add' := fun _ _ ↦ by ext e; simp
      map_smul' := fun _ _ ↦ by ext e; simp }
  have hsepX : ∀ e : E₀, (∀ x' : StrongDual 𝕜 X, evX x' e = 0) → e = 0 :=
    fun e he ↦ Subtype.ext (DFunLike.ext _ _ he)
  have hx'_dual : ∀ r : Fin m, ∃ x' : StrongDual 𝕜 X, evX x' = b.coord r :=
    fun r ↦ exists_dual_eq_of_separating evX hsepX (b.coord r)
  choose x' hx' using hx'_dual
  refine ⟨m, fun r ↦ (b r).1, fun i r ↦ b.coord r ⟨Λ i, Submodule.subset_span ⟨i, rfl⟩⟩, x', ?_, ?_⟩
  · intro i
    have h1 := b.sum_repr ⟨Λ i, Submodule.subset_span ⟨i, rfl⟩⟩
    have h2 : (∑ r : Fin m, b.coord r ⟨Λ i, Submodule.subset_span ⟨i, rfl⟩⟩ • b r : E₀).1 = Λ i :=
      congrArg Subtype.val h1
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using h2.symm
  · intro r s
    have hcoord : (b r).1 (x' s) = evX (x' s) (b r) := rfl
    rw [hcoord, hx' s, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [eq_comm]

private noncomputable def evalQuotAtZ (Z : Submodule 𝕜 Y) (z : Z) :
    (StrongDual 𝕜 Y ⧸ strongDualAnnihilator 𝕜 Z) →ₗ[𝕜] 𝕜 :=
  (strongDualAnnihilator 𝕜 Z).liftQ
    ({ toFun := fun y' ↦ y' z.1
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : StrongDual 𝕜 Y →ₗ[𝕜] 𝕜)
    (fun _ hy' ↦ (mem_strongDualAnnihilator_iff 𝕜).mp hy' z.1 z.2)

private lemma exists_z_eval_eq_quotientTensorWeakStarPairing (Z : Submodule 𝕜 Y)
    (S : rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z))
    {m : ℕ} (w : Fin m → StrongDual 𝕜 Y ⧸ strongDualAnnihilator 𝕜 Z)
    (e : StrongDual 𝕜 (StrongDual 𝕜 X)) :
    ∃ z : Z, ∀ r : Fin m,
      quotientTensorWeakStarPairing 𝕜 Z S (e ⊗ₜ[𝕜] w r) = evalQuotAtZ Z z (w r) := by
  let F₀ : Submodule 𝕜 (StrongDual 𝕜 Y ⧸ strongDualAnnihilator 𝕜 Z) :=
    Submodule.span 𝕜 (Set.range w)
  have hF₀_fd : FiniteDimensional 𝕜 F₀ :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range w)
  let evZ : Z →ₗ[𝕜] Module.Dual 𝕜 F₀ :=
    { toFun := fun z ↦ (evalQuotAtZ Z z).comp F₀.subtype
      map_add' := fun z₁ z₂ ↦ by
        ext ⟨f, _⟩; rcases Submodule.Quotient.mk_surjective _ f with ⟨y', rfl⟩
        exact map_add y' z₁.1 z₂.1
      map_smul' := fun c z ↦ by
        ext ⟨f, _⟩; rcases Submodule.Quotient.mk_surjective _ f with ⟨y', rfl⟩
        exact map_smul y' c z.1 }
  have hsepZ : ∀ f : F₀, (∀ z : Z, evZ z f = 0) → f = 0 := by
    intro ⟨f, _⟩ hzero
    apply Subtype.ext
    rcases Submodule.Quotient.mk_surjective _ f with ⟨y', rfl⟩
    change Submodule.Quotient.mk y' = (0 : StrongDual 𝕜 Y ⧸ strongDualAnnihilator 𝕜 Z)
    rw [Submodule.Quotient.mk_eq_zero]
    exact (mem_strongDualAnnihilator_iff 𝕜).mpr fun z hz ↦ hzero ⟨z, hz⟩
  obtain ⟨z, hz⟩ := exists_dual_eq_of_separating evZ hsepZ
    { toFun := fun f : F₀ ↦ quotientTensorWeakStarPairing 𝕜 Z S (e ⊗ₜ[𝕜] f.1)
      map_add' := fun a b' ↦ by
        change quotientTensorWeakStarPairing 𝕜 Z S (e ⊗ₜ[𝕜] (a.1 + b'.1)) = _
        rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun c' a ↦ by
        change quotientTensorWeakStarPairing 𝕜 Z S (e ⊗ₜ[𝕜] (c' • a.1)) = _
        rw [TensorProduct.tmul_smul, map_smul, smul_eq_mul]
        rfl }
  exact ⟨z, fun r ↦ (DFunLike.congr_fun hz ⟨w r, Submodule.subset_span ⟨r, rfl⟩⟩).symm⟩

private lemma tensor_expansion_pairing_eq {V W : Type*}
    [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    (P : (V ⊗[𝕜] W) →ₗ[𝕜] 𝕜)
    {n m : ℕ} (Λ : Fin n → V) (q : Fin n → W)
    (e : Fin m → V) (c : Fin n → Fin m → 𝕜)
    (hΛ_decomp : ∀ i : Fin n, Λ i = ∑ r : Fin m, c i r • e r)
    (w : Fin m → W) (hw_def : ∀ r : Fin m, w r = ∑ i : Fin n, c i r • q i) :
    P (∑ i : Fin n, Λ i ⊗ₜ[𝕜] q i) = ∑ r : Fin m, P (e r ⊗ₜ[𝕜] w r) := by
  rw [map_sum]
  calc
    ∑ i : Fin n, P (Λ i ⊗ₜ[𝕜] q i) =
        ∑ i : Fin n, ∑ r : Fin m, c i r * P (e r ⊗ₜ[𝕜] q i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [hΛ_decomp i]
      rw [TensorProduct.sum_tmul, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsmul1 : (c i r • e r) ⊗ₜ[𝕜] q i = c i r • (e r ⊗ₜ[𝕜] q i) :=
        TensorProduct.smul_tmul' _ _ _
      rw [hsmul1, map_smul, smul_eq_mul]
    _ = ∑ r : Fin m, ∑ i : Fin n, c i r * P (e r ⊗ₜ[𝕜] q i) :=
      Finset.sum_comm
    _ = ∑ r : Fin m, P (e r ⊗ₜ[𝕜] w r) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [hw_def r, TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul,
        smul_eq_mul]

private lemma biadjoint_sum_rankOne_apply {m : ℕ}
    (x' : Fin m → StrongDual 𝕜 X) (z : Fin m → Y)
    (μ : StrongDual 𝕜 (StrongDual 𝕜 X)) (y' : StrongDual 𝕜 Y) :
    biadjoint (∑ s : Fin m, rankOneOperator (x' s) (z s)) μ y' =
      ∑ s : Fin m, μ (x' s) * y' (z s) := by
  have hdual_sum : ∀ w' : StrongDual 𝕜 Y,
      dualMap (∑ s : Fin m, rankOneOperator (x' s) (z s)) w' =
        ∑ s : Fin m, dualMap (rankOneOperator (x' s) (z s)) w' :=
    fun w' ↦ by ext x; simp only [dualMap_apply, sum_apply, map_sum]
  rw [biadjoint_apply, hdual_sum, map_sum]
  simp only [← biadjoint_apply, biadjoint_rankOneOperator_apply]

private lemma exists_biadjoint_eq_on_tensor (Z : Submodule 𝕜 Y)
    (S : rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z))
    (u : StrongDual 𝕜 (StrongDual 𝕜 X) ⊗[𝕜] (StrongDual 𝕜 Y ⧸ strongDualAnnihilator 𝕜 Z)) :
    ∃ (T : X →L[𝕜] Y) (hT : T ∈ rangeSubmodule 𝕜 (X := X) Z),
      quotientTensorWeakStarPairing 𝕜 Z
          ⟨biadjoint T, (mem_rangeSubmodule_iff 𝕜).mpr (biadjoint_mem_bidualAnnihilator 𝕜 hT)⟩ u =
        quotientTensorWeakStarPairing 𝕜 Z S u := by
  have hexp : ∃ (n : ℕ) (Λ : Fin n → StrongDual 𝕜 (StrongDual 𝕜 X))
      (q : Fin n → StrongDual 𝕜 Y ⧸ strongDualAnnihilator 𝕜 Z),
      u = ∑ i : Fin n, Λ i ⊗ₜ[𝕜] q i := by
    induction u using TensorProduct.inductionOn with
    | tmul Λ q => exact ⟨1, fun _ ↦ Λ, fun _ ↦ q, by simp⟩
    | add u₁ u₂ ih₁ ih₂ =>
      obtain ⟨n₁, Λ₁, q₁, rfl⟩ := ih₁
      obtain ⟨n₂, Λ₂, q₂, rfl⟩ := ih₂
      exact ⟨n₁ + n₂, Fin.append Λ₁ Λ₂, Fin.append q₁ q₂, by
        rw [Fin.sum_univ_add]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> simp⟩
  obtain ⟨n, Λ, q, rfl⟩ := hexp
  obtain ⟨m, e, c, x', hΛ_decomp, hdual_delta⟩ := exists_bidual_finite_expansion Λ
  let w : Fin m → StrongDual 𝕜 Y ⧸ strongDualAnnihilator 𝕜 Z :=
    fun r ↦ ∑ i : Fin n, c i r • q i
  have hz_dual : ∀ r : Fin m, ∃ z : Z, ∀ s : Fin m,
      quotientTensorWeakStarPairing 𝕜 Z S (e r ⊗ₜ[𝕜] w s) = evalQuotAtZ Z z (w s) :=
    fun r ↦ exists_z_eval_eq_quotientTensorWeakStarPairing Z S w (e r)
  choose z hz using hz_dual
  let T : X →L[𝕜] Y := ∑ r : Fin m, rankOneOperator (x' r) (z r).1
  have hT_mem : T ∈ rangeSubmodule 𝕜 (X := X) Z :=
    sum_mem fun r _ ↦ rankOneOperator_mem_rangeSubmodule (x' r) (z r).2
  refine ⟨T, hT_mem, ?_⟩
  rw [tensor_expansion_pairing_eq (quotientTensorWeakStarPairing 𝕜 Z _) Λ q e c hΛ_decomp w
      (fun _ ↦ rfl),
    tensor_expansion_pairing_eq (quotientTensorWeakStarPairing 𝕜 Z S) Λ q e c hΛ_decomp w
      (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hz r r]
  rcases Submodule.Quotient.mk_surjective _ (w r) with ⟨y', hy'⟩
  rw [← hy']
  change biadjoint (∑ s : Fin m, rankOneOperator (x' s) (z s).1) (e r) y' = y' (z r).1
  rw [biadjoint_sum_rankOne_apply]
  have hterm : ∀ s : Fin m, e r (x' s) * y' (z s).1 = if s = r then y' (z r).1 else 0 :=
    fun s ↦ by rw [hdual_delta r s]; split_ifs with hsr <;> simp [hsr]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Lemma 5 (weak*-operator topology)** (`arXiv:2212.05109`, `main.tex:174–179`): for every
subspace `Z ⊆ Y`, `M = {T** : T ∈ ℒ(X, Z)}` is weak*-operator dense in `ℒ(X**, Z⊥⊥)`. -/
theorem lemma_5_dense_weakStarOperator (Z : Submodule 𝕜 Y) :
    Dense { S : WeakBilin (quotientTensorWeakStarPairing 𝕜 (X := X) Z) |
      (S : rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z)) ∈
        biadjointImageSubmodule 𝕜 (X := X) Z } :=
  dense_weakBilin_of_forall_pairing_eq_zero (quotientTensorWeakStarPairing 𝕜 (X := X) Z)
    (biadjointImageSubmodule 𝕜 (X := X) Z) fun u hM S ↦ by
      obtain ⟨T, hT, hTeq⟩ := exists_biadjoint_eq_on_tensor Z S u
      rw [← hTeq]
      exact hM _ ((mem_biadjointImageSubmodule_iff 𝕜).mpr ⟨T, hT, rfl⟩)

private lemma bidualRangeEquivProjectiveTensorDual_apply_eq (Z : Submodule 𝕜 Y)
    (S : rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z))
    (u : TauCeti.ProjectiveTensor 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X))
      (StrongDual 𝕜 Y ⧸ strongDualAnnihilator 𝕜 Z)) :
    bidualRangeEquivProjectiveTensorDual 𝕜 Z S u =
      quotientTensorWeakStarPairing 𝕜 Z S u.toTensorProduct := by
  have hl : (bidualRangeEquivQuotientDualCLM 𝕜 Z S).toLinearMap₁₂ =
      quotientTensorWeakStarBilin 𝕜 Z S := by
    ext Λ y'
    have h1 := bidualRangeEquivProjectiveTensorDual_apply_tmul_mk 𝕜 Z S Λ y'
    rw [bidualRangeEquivProjectiveTensorDual, LinearIsometryEquiv.trans_apply,
      TauCeti.ProjectiveTensor.liftIsometry_apply_tmul] at h1
    exact h1
  rw [bidualRangeEquivProjectiveTensorDual, LinearIsometryEquiv.trans_apply,
    TauCeti.ProjectiveTensor.liftIsometry_apply, hl]
  rfl

/-- **Lemma 5 (weak*-dual of projective tensor product)** (`arXiv:2212.05109`, `main.tex:174–179`):
for every subspace `Z ⊆ Y`, the image of `M = {T** : T ∈ ℒ(X, Z)}` under
`bidualRangeEquivProjectiveTensorDual 𝕜 Z` is weak*-dense in
`(X** ⊗_π (Y* / Z⊥))*`. -/
theorem lemma_5_dense_weakDual_projectiveTensor (Z : Submodule 𝕜 Y) :
    Dense ((StrongDual.toWeakDual ∘ bidualRangeEquivProjectiveTensorDual 𝕜 (X := X) Z) ''
      (biadjointImageSubmodule 𝕜 (X := X) Z :
        Set (rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X))
          (bidualAnnihilator 𝕜 Z)))) := by
  let P := TauCeti.ProjectiveTensor 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X))
    (StrongDual 𝕜 Y ⧸ strongDualAnnihilator 𝕜 Z)
  let e := bidualRangeEquivProjectiveTensorDual 𝕜 (X := X) Z
  let M : Submodule 𝕜 (StrongDual 𝕜 P) :=
    (biadjointImageSubmodule 𝕜 (X := X) Z).map e.toLinearMap
  have hM_coe : ((StrongDual.toWeakDual ∘ e) ''
      (biadjointImageSubmodule 𝕜 (X := X) Z :
        Set (rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X))
          (bidualAnnihilator 𝕜 Z)))) =
      { φ : WeakDual 𝕜 P | WeakDual.toStrongDual φ ∈ M } := by
    ext φ
    simp only [Set.mem_image, Function.comp_apply, SetLike.mem_coe]
    constructor
    · rintro ⟨S, hS, rfl⟩
      exact ⟨S, hS, rfl⟩
    · rintro ⟨S, hS, hEq⟩
      exact ⟨S, hS, StrongDual.toWeakDual.eq_symm_apply.mpr hEq⟩
  rw [hM_coe]
  refine dense_weakBilin_of_forall_pairing_eq_zero (topDualPairing 𝕜 P) M fun u hM φ ↦ ?_
  let S₀ := e.symm (WeakDual.toStrongDual φ)
  obtain ⟨T, hT, hTeq⟩ := exists_biadjoint_eq_on_tensor Z S₀ u.toTensorProduct
  let S_T : rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z) :=
    ⟨biadjoint T, (mem_rangeSubmodule_iff 𝕜).mpr (biadjoint_mem_bidualAnnihilator 𝕜 hT)⟩
  have hST_mem : e S_T ∈ M :=
    ⟨S_T, (mem_biadjointImageSubmodule_iff 𝕜).mpr ⟨T, hT, rfl⟩, rfl⟩
  change φ u = 0
  calc
    φ u = WeakDual.toStrongDual φ u := rfl
    _ = e S₀ u := by rw [e.apply_symm_apply]
    _ = quotientTensorWeakStarPairing 𝕜 Z S₀ u.toTensorProduct :=
      bidualRangeEquivProjectiveTensorDual_apply_eq Z S₀ u
    _ = quotientTensorWeakStarPairing 𝕜 Z S_T u.toTensorProduct := hTeq.symm
    _ = e S_T u := (bidualRangeEquivProjectiveTensorDual_apply_eq Z S_T u).symm
    _ = 0 := hM (e S_T) hST_mem

/-- The weak*-operator closure of `{T** : T ∈ ℒ(X, Z)}` in `ℒ(X**, Y**)` is `ℒ(X**, Z⊥⊥)`
(`main.tex` lines 85–87). -/
theorem closure_biadjointImage_weakStarOperator_eq (Z : Submodule 𝕜 Y) :
    closure ({ S : WeakBilin (weakStarOperatorPairing 𝕜 (X := X) (Y := Y)) |
      ∃ T ∈ rangeSubmodule 𝕜 (X := X) Z, biadjoint T = S }) =
      ((rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z) :
        Set (StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))) :
        Set (WeakBilin (weakStarOperatorPairing 𝕜 (X := X) (Y := Y)))) := by
  let B := weakStarOperatorPairing 𝕜 (X := X) (Y := Y)
  let Q := quotientTensorWeakStarPairing 𝕜 (X := X) Z
  let R := rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z)
  let M_B : Set (WeakBilin B) :=
    { S : WeakBilin B | ∃ T ∈ rangeSubmodule 𝕜 (X := X) Z, biadjoint T = S }
  change closure M_B = _
  apply le_antisymm
  · refine (isClosed_rangeSubmodule_bidualAnnihilator_weakStarOperator 𝕜 Z).closure_subset_iff.mpr
      fun S ⟨T, hT, hEq⟩ ↦
        hEq ▸ (mem_rangeSubmodule_iff 𝕜).mpr (biadjoint_mem_bidualAnnihilator 𝕜 hT)
  · intro S₀ hS₀
    let ι : WeakBilin Q → WeakBilin B := fun S ↦ S.1
    have hι_cont : Continuous ι := by
      refine WeakBilin.continuous_of_continuous_eval B fun u ↦ ?_
      let πQ := TensorProduct.map (LinearMap.id : StrongDual 𝕜 (StrongDual 𝕜 X) →ₗ[𝕜] _)
        (strongDualAnnihilator 𝕜 Z).mkQ
      have heval_eq : (fun S : WeakBilin Q ↦ B (ι S) u) =
          (fun S : WeakBilin Q ↦ Q S (πQ u)) := by
        ext S
        induction u using TensorProduct.inductionOn with
        | tmul Λ y' =>
          let S' : R := S
          change weakStarOperatorPairing 𝕜 S'.1 (Λ ⊗ₜ[𝕜] y') =
            quotientTensorWeakStarPairing 𝕜 Z S' (Λ ⊗ₜ[𝕜] Submodule.Quotient.mk y')
          rw [weakStarOperatorPairing_tmul, quotientTensorWeakStarPairing_tmul_mk]
        | add u₁ u₂ ih₁ ih₂ =>
          simp only [map_add] at ih₁ ih₂ ⊢
          rw [ih₁, ih₂]
      rw [heval_eq]
      exact WeakBilin.eval_continuous Q (πQ u)
    let M_Q : Set (WeakBilin Q) :=
      { S : WeakBilin Q | (S : R) ∈ biadjointImageSubmodule 𝕜 (X := X) Z }
    let S_sub : WeakBilin Q := (⟨S₀, hS₀⟩ : R)
    have hmem_cl : S_sub ∈ closure M_Q := by
      rw [(lemma_5_dense_weakStarOperator Z).closure_eq]
      exact mem_univ S_sub
    have himg_sub : ι '' M_Q ⊆ M_B := by
      rintro _ ⟨S, hS, rfl⟩
      exact (mem_biadjointImageSubmodule_iff 𝕜).mp hS
    exact closure_mono himg_sub (image_closure_subset_closure_image hι_cont ⟨S_sub, hmem_cl, rfl⟩)

/-- Any weak*-operator closed subspace `W` of `ℒ(X**, Y**)` containing `{T** : T ∈ ℒ(X, Z)}`
contains `ℒ(X**, Z⊥⊥)` (`main.tex` lines 85–87). -/
theorem rangeSubmodule_bidualAnnihilator_le_of_isClosed_weakStarOperator
    (Z : Submodule 𝕜 Y)
    (W : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)))
    (hW_closed : @IsClosed (WeakBilin (weakStarOperatorPairing 𝕜 (X := X) (Y := Y))) _
      ((W : Set (StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))) :
        Set (WeakBilin (weakStarOperatorPairing 𝕜 (X := X) (Y := Y)))))
    (hW_mem : ∀ T ∈ rangeSubmodule 𝕜 (X := X) Z, biadjoint T ∈ W) :
    rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z) ≤ W := by
  intro S hS
  have hS_cl : S ∈ closure ({ S' : WeakBilin (weakStarOperatorPairing 𝕜 (X := X) (Y := Y)) |
      ∃ T ∈ rangeSubmodule 𝕜 (X := X) Z, biadjoint T = S' }) := by
    rw [closure_biadjointImage_weakStarOperator_eq Z]
    exact hS
  have hsub : { S' : WeakBilin (weakStarOperatorPairing 𝕜 (X := X) (Y := Y)) |
      ∃ T ∈ rangeSubmodule 𝕜 (X := X) Z, biadjoint T = S' } ⊆
      ((W : Set (StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))) :
        Set (WeakBilin (weakStarOperatorPairing 𝕜 (X := X) (Y := Y)))) := by
    rintro _ ⟨T, hT, rfl⟩
    exact hW_mem T hT
  exact hW_closed.closure_subset_iff.mpr hsub hS_cl

end Lemma5

end Papers.arxiv_2212_05109
