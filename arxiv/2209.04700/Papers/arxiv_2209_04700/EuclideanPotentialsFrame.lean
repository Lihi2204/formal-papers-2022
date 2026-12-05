module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Mitsopoulos, Michael Tsamparlis,
   "Quadratic first integrals of constrained autonomous conservative dynamical systems with
   fixed energy", arXiv:2209.04700 (v1), https://arxiv.org/abs/2209.04700, DOI:
   https://doi.org/10.3390/sym14091870. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04700.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction

import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.LocalIsometry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.ModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Euclidean 2D Coordinate Frame and Zero-Order Type-Two QFI Specialization

Coordinate differential calculus for open domains `U : Opens (EuclideanSpace ℝ (Fin 2))` equipped
with the restricted canonical Euclidean metric `eucMetric2On U`, Cartesian equations of motion
(`eq.cons.pot0`), and the specialization of `qfiTypeTwo` at `ℓ = 0` (`eq.cons.pot1`--`eq.cons.pot2`)
from Mitsopoulos and Tsamparlis (`arXiv:2209.04700v1`, Section 4 `sec.example1`), formalized under
standard Lean axioms.

## Main declarations
- `eucMetric2`, `eucMetric2On`, `eucPuncturedOpen`, `eucXNeZeroOpen`, `eucCoord`, `eucVecField`,
  `eucPartialX`, `eucPartialY`, `eucOneForm`, `eucPartialDerivX`, `eucPartialDerivY`: canonical 2D
  Euclidean metric, restricted metrics on open domains, and coordinate differential calculus.
- `eucCoord_lorentzGrad`, `eucCoord_leviCivitaConnection_eucVecField`,
  `symmCovDerivOneForm_eucOneForm`, `eucCoord_curveVelocityWithin`, `eucCoord_accelerationWithin`,
  `isConservativeTrajectoryOn_eucMetric2On_iff`, `totalEnergyAt_eucMetric2On_zero_iff`:
  coordinate Levi-Civita connection, equations of motion, and zero-energy constraint
  (`eq.cons.pot0`).
- `qfiTypeTwo_zero_apply`, `isTypeTwoQFICondition_zero_iff`, `isConstrainedQFI_qfiTypeTwo_zero`:
  specialization of `qfiTypeTwo` at `ℓ = 0` (`eq.cons.pot1`--`eq.cons.pot2`) and conservation via
  `IsDirectQFISolution.isConstrainedQFI`.

## Source correspondence
`main.tex`, Section 4 (, lines 333--351):
`eq.cons.pot0`--`eq.cons.pot2`.

## Formalization Notes
None.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Set TopologicalSpace
open TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2209_04700

/-! ### 1. Euclidean 2D Metric, Coordinate Frame, and Equations of Motion -/

section EuclideanSetup

/-- The standard Euclidean metric `δ_{ab}` on `EuclideanSpace ℝ (Fin 2)` packaged as a smooth
nondegenerate metric. -/
def eucMetric2 :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (M := EuclideanSpace ℝ (Fin 2)) :=
  ContMDiffNondegenerateMetric.ofRiemannianBundle
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))

theorem eucMetric2_def :
    eucMetric2 =
      ContMDiffNondegenerateMetric.ofRiemannianBundle
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) := by rfl

@[simp, grind =] theorem eucMetric2_apply (x : EuclideanSpace ℝ (Fin 2))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    eucMetric2 x v w = inner ℝ v w := by
  simp only [eucMetric2_def, ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]

/-- Restriction of the canonical 2D Euclidean metric `eucMetric2` to an open domain
`U : Opens (EuclideanSpace ℝ (Fin 2))`. -/
def eucMetric2On (U : Opens (EuclideanSpace ℝ (Fin 2))) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := U) :=
  eucMetric2.restrictOpenTangentSpace U

theorem eucMetric2On_def (U : Opens (EuclideanSpace ℝ (Fin 2))) :
    eucMetric2On U = eucMetric2.restrictOpenTangentSpace U := by rfl

@[simp, grind =] theorem eucMetric2On_apply (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    eucMetric2On U p v w =
      eucMetric2 p.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p v)
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p w) := by
  simp only [eucMetric2On_def, ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply]

/-- The punctured Euclidean plane `E² \ {0}`. -/
def eucPuncturedOpen : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{p : EuclideanSpace ℝ (Fin 2) | p ≠ 0}, isOpen_ne⟩

@[simp] theorem mem_eucPuncturedOpen_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ eucPuncturedOpen ↔ p ≠ 0 := Iff.rfl

theorem eucPuncturedOpen_sum_sq_pos (p : eucPuncturedOpen) :
    0 < p.1 0 ^ 2 + p.1 1 ^ 2 := by
  have hne : p.1 0 ≠ 0 ∨ p.1 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply p.2
    ext i; fin_cases i <;> simp [h.1, h.2]
  rcases hne with h0 | h1
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)

/-- The open subset `{ (x, y) ∈ E² | x ≠ 0 }`. -/
def eucXNeZeroOpen : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{p : EuclideanSpace ℝ (Fin 2) | p 0 ≠ 0},
    isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous⟩

@[simp] theorem mem_eucXNeZeroOpen_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ eucXNeZeroOpen ↔ p 0 ≠ 0 := Iff.rfl

theorem eucXNeZeroOpen_sum_sq_pos (p : eucXNeZeroOpen) :
    0 < p.1 0 ^ 2 + p.1 1 ^ 2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero p.2) (sq_nonneg _)

/-- Canonical coordinate identification `T_p U ≃L[ℝ] EuclideanSpace ℝ (Fin 2)` on an open domain
`U ⊆ EuclideanSpace ℝ (Fin 2)`. -/
def eucCoord {U : Opens (EuclideanSpace ℝ (Fin 2))} (p : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p).trans
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : EuclideanSpace ℝ (Fin 2)))

theorem eucCoord_def {U : Opens (EuclideanSpace ℝ (Fin 2))} (p : U) :
    eucCoord p =
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p).trans
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : EuclideanSpace ℝ (Fin 2))) := by rfl

theorem eucCoord_apply {U : Opens (EuclideanSpace ℝ (Fin 2))} (p : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    eucCoord p v =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : EuclideanSpace ℝ (Fin 2))
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p v) := by rfl

theorem eucCoord_symm_apply {U : Opens (EuclideanSpace ℝ (Fin 2))} (p : U)
    (v : EuclideanSpace ℝ (Fin 2)) :
    eucCoord p ((eucCoord p).symm v) = v := (eucCoord p).apply_symm_apply v

theorem eucMetric2On_eq_inner_eucCoord (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    eucMetric2On U p v w = inner ℝ (eucCoord p v) (eucCoord p w) := by
  rw [eucMetric2On_apply, eucMetric2_apply, eucCoord_apply, eucCoord_apply]
  rfl

theorem eucMetric2On_apply_coord (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    eucMetric2On U p v w =
      (eucCoord p v) 0 * (eucCoord p w) 0 + (eucCoord p v) 1 * (eucCoord p w) 1 := by
  rw [eucMetric2On_eq_inner_eucCoord, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Construct a tangent vector field on `U` from coordinate values
`X : U → EuclideanSpace ℝ (Fin 2)`. -/
def eucVecField (U : Opens (EuclideanSpace ℝ (Fin 2))) (X : U → EuclideanSpace ℝ (Fin 2))
    (p : U) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p :=
  (eucCoord p).symm (X p)

theorem eucVecField_def (U : Opens (EuclideanSpace ℝ (Fin 2))) (X : U → EuclideanSpace ℝ (Fin 2))
    (p : U) : eucVecField U X p = (eucCoord p).symm (X p) := by rfl

@[simp, grind =] theorem eucCoord_eucVecField (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (X : U → EuclideanSpace ℝ (Fin 2)) (p : U) :
    eucCoord p (eucVecField U X p) = X p := by
  rw [eucVecField_def, eucCoord_symm_apply]

/-- The coordinate vector field `∂_x` on `U : Opens (EuclideanSpace ℝ (Fin 2))`. -/
def eucPartialX (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p :=
  eucVecField U (fun _ ↦ EuclideanSpace.basisFun (Fin 2) ℝ 0) p

theorem eucPartialX_def (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    eucPartialX U p = eucVecField U (fun _ ↦ EuclideanSpace.basisFun (Fin 2) ℝ 0) p := by rfl

@[simp, grind =] theorem eucCoord_eucPartialX (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    eucCoord p (eucPartialX U p) = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
  rw [eucPartialX_def, eucCoord_eucVecField]

/-- The coordinate vector field `∂_y` on `U : Opens (EuclideanSpace ℝ (Fin 2))`. -/
def eucPartialY (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p :=
  eucVecField U (fun _ ↦ EuclideanSpace.basisFun (Fin 2) ℝ 1) p

theorem eucPartialY_def (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    eucPartialY U p = eucVecField U (fun _ ↦ EuclideanSpace.basisFun (Fin 2) ℝ 1) p := by rfl

@[simp, grind =] theorem eucCoord_eucPartialY (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    eucCoord p (eucPartialY U p) = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  rw [eucPartialY_def, eucCoord_eucVecField]

theorem eucVec_decomp {U : Opens (EuclideanSpace ℝ (Fin 2))} (p : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    v = (eucCoord p v) 0 • eucPartialX U p + (eucCoord p v) 1 • eucPartialY U p := by
  apply (eucCoord p).injective
  rw [map_add, map_smul, map_smul, eucCoord_eucPartialX, eucCoord_eucPartialY]
  ext i
  fin_cases i <;> simp

/-- Construct a 1-form on `U` from coordinate components `α : U → EuclideanSpace ℝ (Fin 2)`. -/
def eucOneForm (U : Opens (EuclideanSpace ℝ (Fin 2))) (α : U → EuclideanSpace ℝ (Fin 2))
    (p : U) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p →L[ℝ] ℝ :=
  (innerSL ℝ (α p)).comp (eucCoord p).toContinuousLinearMap

theorem eucOneForm_def (U : Opens (EuclideanSpace ℝ (Fin 2))) (α : U → EuclideanSpace ℝ (Fin 2))
    (p : U) :
    eucOneForm U α p = (innerSL ℝ (α p)).comp (eucCoord p).toContinuousLinearMap := by rfl

@[simp, grind =] theorem eucOneForm_apply (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (α : U → EuclideanSpace ℝ (Fin 2)) (p : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    eucOneForm U α p v = inner ℝ (α p) (eucCoord p v) := by
  rw [eucOneForm_def]; rfl

theorem eucOneForm_apply_coord (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (α : U → EuclideanSpace ℝ (Fin 2)) (p : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    eucOneForm U α p v = α p 0 * (eucCoord p v) 0 + α p 1 * (eucCoord p v) 1 := by
  rw [eucOneForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

theorem eucMetric2On_eucVecField (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (α : U → EuclideanSpace ℝ (Fin 2)) (p : U) :
    eucMetric2On U p (eucVecField U α p) = eucOneForm U α p := by
  ext w
  rw [eucMetric2On_eq_inner_eucCoord, eucCoord_eucVecField, eucOneForm_apply]

theorem sharp_eucOneForm (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (α : U → EuclideanSpace ℝ (Fin 2)) (p : U) :
    (eucMetric2On U).sharp p (eucOneForm U α p) = eucVecField U α p := by
  symm
  rw [ContMDiffNondegenerateMetric.eq_sharp_iff]
  intro w
  rw [← eucMetric2On_eucVecField U α p]; rfl

private theorem extChartAt_euc_opens_apply {U : Opens (EuclideanSpace ℝ (Fin 2))} (p q : U) :
    extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p q = (q : EuclideanSpace ℝ (Fin 2)) := by
  simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]

private theorem hasMFDerivAt_subtypeVal_euc {U : Opens (EuclideanSpace ℝ (Fin 2))} (q : U) :
    HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) q
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hev : writtenInExtChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) =ᶠ[
        𝓝 (q : EuclideanSpace ℝ (Fin 2))] id := by
    filter_upwards [U.isOpen.mem_nhds q.2] with z hz
    have hzt : z ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).target := by
      rwa [Opens.extChartAt_opens_target U q]
    rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply,
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
      Opens.coe_extChartAt_symm_apply U q hzt]
    rfl
  rw [extChartAt_euc_opens_apply, modelWithCornersSelf_coe, Set.range_id]
  exact ((hasFDerivAt_id q.1).congr_of_eventuallyEq hev).hasFDerivWithinAt

private theorem eucCoord_apply_eq_self {U : Opens (EuclideanSpace ℝ (Fin 2))} (q : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :
    eucCoord q v = v := by
  have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) q =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (hasMFDerivAt_subtypeVal_euc q).mfderiv
  have htg : (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) q v :
      EuclideanSpace ℝ (Fin 2)) = v := by
    have := congrArg (fun φ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q.1 ↦ φ v) (mfderiv_subtype_val q)
    rw [hmf] at this
    exact this.symm
  rw [eucCoord_apply, NormedSpace.fromTangentSpace_apply, htg]

private theorem trivializationAt_euc_opens_apply {U : Opens (EuclideanSpace ℝ (Fin 2))} (p q : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :
    (trivializationAt (EuclideanSpace ℝ (Fin 2))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p ⟨q, v⟩).2 = eucCoord q v := by
  have hev : (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p ∘
      (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm) =ᶠ[𝓝 (q : EuclideanSpace ℝ (Fin 2))]
      id := by
    filter_upwards [U.isOpen.mem_nhds q.2] with z hz
    have hzt : z ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).target := by
      rwa [Opens.extChartAt_opens_target U q]
    rw [Function.comp_apply, id_eq, extChartAt_euc_opens_apply,
      Opens.coe_extChartAt_symm_apply U q hzt]
    rfl
  rw [TangentBundle.trivializationAt_apply_tangentCoordChange, tangentCoordChange_def,
    modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, extChartAt_euc_opens_apply,
    hev.fderiv_eq, fderiv_id]
  exact (eucCoord_apply_eq_self q v).symm

theorem contMDiff_eucVecField_iff {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {X : U → EuclideanSpace ℝ (Fin 2)} :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞
        (fun p : U ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p (eucVecField U X p)) ↔
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ X := by
  constructor
  · intro h p
    exact ((contMDiffAt_section_iff p).1 (h p)).congr_of_eventuallyEq <|
      Filter.Eventually.of_forall fun q ↦ by
        dsimp only
        rw [trivializationAt_euc_opens_apply, eucCoord_eucVecField]
  · intro h p
    exact (contMDiffAt_section_iff p).2 <| (h p).congr_of_eventuallyEq <|
      Filter.Eventually.of_forall fun q ↦ by
        dsimp only
        rw [trivializationAt_euc_opens_apply, eucCoord_eucVecField]

theorem contMDiff_eucOneForm_iff {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {α : U → EuclideanSpace ℝ (Fin 2)} :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) ∞
        (fun p : U ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (E := fun q : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q →L[ℝ] ℝ)
          p (eucOneForm U α p)) ↔
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ α := by
  constructor
  · intro h
    have hs := (eucMetric2On U).contMDiff_sharp le_rfl h
    have heq : (fun p : U ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p
        ((eucMetric2On U).sharp p (eucOneForm U α p))) =
        fun p : U ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p (eucVecField U α p) := by
      funext p
      rw [sharp_eucOneForm]
    rw [heq] at hs
    exact contMDiff_eucVecField_iff.1 hs
  · intro h
    have hf := (eucMetric2On U).contMDiff.clm_bundle_apply (contMDiff_eucVecField_iff.2 h)
    have heq : (fun p : U ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (E := fun q : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q →L[ℝ] ℝ)
        p (eucMetric2On U p (eucVecField U α p))) =
        fun p : U ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (E := fun q : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q →L[ℝ] ℝ)
          p (eucOneForm U α p) := by
      funext p
      rw [eucMetric2On_eucVecField]
    rwa [heq] at hf

theorem mdifferentiableAt_subtypeVal_euc {U : Opens (EuclideanSpace ℝ (Fin 2))} (p : U) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) p :=
  (contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (U := U) (n := ∞)).mdifferentiable
    (by simp) p

theorem mvfderiv_subtypeVal_euc {U : Opens (EuclideanSpace ℝ (Fin 2))} (p : U)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) p u =
      eucCoord p u := by
  rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_subtype_val]; rfl

/-- Partial derivative `∂_x f` on an open domain `U ⊆ EuclideanSpace ℝ (Fin 2)`. -/
def eucPartialDerivX (U : Opens (EuclideanSpace ℝ (Fin 2))) (f : U → ℝ) (p : U) : ℝ :=
  mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f p (eucPartialX U p)

theorem eucPartialDerivX_def (U : Opens (EuclideanSpace ℝ (Fin 2))) (f : U → ℝ) (p : U) :
    eucPartialDerivX U f p = mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f p (eucPartialX U p) := by
  rfl

@[simp, grind =] theorem eucPartialDerivX_apply (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (f : U → ℝ) (p : U) :
    eucPartialDerivX U f p = mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f p (eucPartialX U p) := by
  rfl

/-- Partial derivative `∂_y f` on an open domain `U ⊆ EuclideanSpace ℝ (Fin 2)`. -/
def eucPartialDerivY (U : Opens (EuclideanSpace ℝ (Fin 2))) (f : U → ℝ) (p : U) : ℝ :=
  mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f p (eucPartialY U p)

theorem eucPartialDerivY_def (U : Opens (EuclideanSpace ℝ (Fin 2))) (f : U → ℝ) (p : U) :
    eucPartialDerivY U f p = mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f p (eucPartialY U p) := by
  rfl

@[simp, grind =] theorem eucPartialDerivY_apply (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (f : U → ℝ) (p : U) :
    eucPartialDerivY U f p = mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f p (eucPartialY U p) := by
  rfl

theorem mvfderiv_euc_apply {U : Opens (EuclideanSpace ℝ (Fin 2))} (f : U → ℝ) (p : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f p v =
      (eucCoord p v) 0 * eucPartialDerivX U f p + (eucCoord p v) 1 * eucPartialDerivY U f p := by
  conv_lhs => rw [eucVec_decomp p v]
  simp only [map_add, map_smul, smul_eq_mul, eucPartialDerivX_apply, eucPartialDerivY_apply]

theorem mvfderiv_euc_comp_val {U : Opens (EuclideanSpace ℝ (Fin 2))} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : EuclideanSpace ℝ (Fin 2) → F} {p : U}
    (hg : DifferentiableAt ℝ g p.1) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (g ∘ Subtype.val : U → F) p v =
      fderiv ℝ g p.1 (eucCoord p v) := by
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hg (mdifferentiableAt_subtypeVal_euc p) v,
    mvfderiv_apply_eq_mfderiv_apply, mfderiv_subtype_val]
  rfl

theorem eucPartialDerivX_comp_val {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {p : U} (hg : DifferentiableAt ℝ g p.1) :
    eucPartialDerivX U (g ∘ Subtype.val) p =
      fderiv ℝ g p.1 (EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
  rw [eucPartialDerivX_apply, mvfderiv_euc_comp_val hg, eucCoord_eucPartialX]

theorem eucPartialDerivY_comp_val {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {p : U} (hg : DifferentiableAt ℝ g p.1) :
    eucPartialDerivY U (g ∘ Subtype.val) p =
      fderiv ℝ g p.1 (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
  rw [eucPartialDerivY_apply, mvfderiv_euc_comp_val hg, eucCoord_eucPartialY]

theorem eucPartialDerivX_comp_val_of_hasFDerivAt {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {g' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {p : U}
    (hg : HasFDerivAt g g' p.1) :
    eucPartialDerivX U (g ∘ Subtype.val) p = g' (EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
  rw [eucPartialDerivX_comp_val hg.differentiableAt, hg.fderiv]

theorem eucPartialDerivY_comp_val_of_hasFDerivAt {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {g' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {p : U}
    (hg : HasFDerivAt g g' p.1) :
    eucPartialDerivY U (g ∘ Subtype.val) p = g' (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
  rw [eucPartialDerivY_comp_val hg.differentiableAt, hg.fderiv]

theorem eucCoord_lorentzGrad (U : Opens (EuclideanSpace ℝ (Fin 2))) (V : U → ℝ) (p : U) :
    eucCoord p (lorentzGrad (eucMetric2On U) V p) 0 = eucPartialDerivX U V p ∧
      eucCoord p (lorentzGrad (eucMetric2On U) V p) 1 = eucPartialDerivY U V p := by
  constructor
  · have h := apply_lorentzGrad_apply (eucMetric2On U) V p (eucPartialX U p)
    rw [eucMetric2On_apply_coord, eucCoord_eucPartialX] at h
    simpa [eucPartialDerivX_apply] using h
  · have h := apply_lorentzGrad_apply (eucMetric2On U) V p (eucPartialY U p)
    rw [eucMetric2On_apply_coord, eucCoord_eucPartialY] at h
    simpa [eucPartialDerivY_apply] using h

private theorem differentiableAt_extend_of_mdifferentiableAt
    {U : Opens (EuclideanSpace ℝ (Fin 2))} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : U → F} {p : U}
    (hX : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, F) X p) :
    DifferentiableAt ℝ (Subtype.val.extend X (fun _ ↦ 0)) p.1 := by
  let s := (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p).symm
  have hmem : p.1 ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p).target := by
    rw [Opens.extChartAt_opens_target U p]; exact p.2
  have hopen : IsOpen (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p).target := by
    rw [Opens.extChartAt_opens_target U p]; exact U.isOpen
  have hs : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      s (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p p) :=
    ((contMDiffOn_extChartAt_symm (n := (1 : ℕ∞ω)) p _ hmem).mdifferentiableWithinAt
      one_ne_zero).mdifferentiableAt (hopen.mem_nhds hmem)
  have hs_p : s (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p p) = p :=
    (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p).left_inv (by simp)
  have hcomp : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, F) (X ∘ s) p.1 := by
    have hX' : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, F) X
        (s (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p p)) := by rwa [hs_p]
    simpa [extChartAt_euc_opens_apply] using hX'.comp p.1 hs
  have hev : Subtype.val.extend X (fun _ ↦ 0) =ᶠ[𝓝 p.1] X ∘ s := by
    filter_upwards [U.isOpen.mem_nhds p.2] with z hz
    have hzt : z ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p).target := by
      rwa [Opens.extChartAt_opens_target U p]
    have hsz : (s z : EuclideanSpace ℝ (Fin 2)) = z := Opens.coe_extChartAt_symm_apply U p hzt
    have hsub : s z = ⟨z, hz⟩ := Subtype.ext hsz
    rw [Function.comp_apply, hsub]
    exact Subtype.val_injective.extend_apply X (fun _ ↦ 0) ⟨z, hz⟩
  exact hcomp.differentiableAt.congr_of_eventuallyEq hev

theorem eucCoord_leviCivitaConnection_eucVecField {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {X : U → EuclideanSpace ℝ (Fin 2)} {p : U}
    (hX : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) X p)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    eucCoord p ((eucMetric2On U).leviCivitaConnection (eucVecField U X) p u) =
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) X p u := by
  let X_ext : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    Subtype.val.extend X (fun _ ↦ 0)
  let W : Π y : EuclideanSpace ℝ (Fin 2),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y := fun y ↦ X_ext y
  have hX_ext_diff : DifferentiableAt ℝ X_ext p.1 :=
    differentiableAt_extend_of_mdifferentiableAt hX
  have hW_md : MDiffAt (T% W) p.1 := by
    rw [mdifferentiableAt_section]
    simpa [trivializationAt_model_space_apply, W] using hX_ext_diff.mdifferentiableAt
  have hmpull : mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) W = eucVecField U X := by
    funext q
    apply (eucCoord q).injective
    rw [eucCoord_eucVecField, eucCoord_apply, mpullback_apply]
    have hinv := (ContMDiffNondegenerateMetric.isLocalIsometry_subtype_val eucMetric2 U
      |>.isInvertible_mfderiv q).self_apply_inverse (W q.1)
    have hsub : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) q) =
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) q).toContinuousLinearMap :=
      mfderiv_subtype_val q
    have heq : (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) q)
        ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) q).inverse (W q.1)) = W q.1 := by
      simpa [hsub] using hinv
    rw [heq, NormedSpace.fromTangentSpace_apply]
    exact Subtype.val_injective.extend_apply X _ q
  have hnat :=
    ContMDiffNondegenerateMetric.IsLeviCivitaConnection.tangentSpaceOpenEquiv_apply_mpullback
      (g := eucMetric2) (U := U) (eucMetric2On U).isLeviCivitaConnection_leviCivitaConnection
      eucMetric2.isLeviCivitaConnection_leviCivitaConnection hW_md u
  rw [hmpull] at hnat
  have heq : eucCoord p ((eucMetric2On U).leviCivitaConnection (eucVecField U X) p u) =
      tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p.1
        (eucMetric2.leviCivitaConnection W p.1
          ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p.1).symm (eucCoord p u))) := by
    rw [eucCoord_apply, hnat]; rfl
  rw [heq, eucMetric2_def,
    ContMDiffNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner _
      (fun x v w ↦ by rw [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]) hW_md,
    leviCivitaConnection_eq_fderiv_model_space hX_ext_diff]
  have hmv : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (X_ext ∘ Subtype.val : U → _) p u =
      fderiv ℝ X_ext p.1 (eucCoord p u) := mvfderiv_euc_comp_val hX_ext_diff u
  have hcomp_eq : (X_ext ∘ Subtype.val : U → EuclideanSpace ℝ (Fin 2)) = X := by
    funext q; exact Subtype.val_injective.extend_apply X (fun _ ↦ 0) q
  rw [hcomp_eq] at hmv
  exact hmv.symm

theorem symmCovDerivOneForm_eucOneForm {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {α : U → EuclideanSpace ℝ (Fin 2)} {p : U}
    (hα : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) α p)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    (eucMetric2On U).symmCovDerivOneForm (eucOneForm U α) p u v =
      (1 / 2 : ℝ) * (inner ℝ (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) α p u) (eucCoord p v) +
        inner ℝ (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) α p v) (eucCoord p u)) := by
  have hL : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      (fun q : U ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (E := fun y : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y →L[ℝ] ℝ)
        q (eucOneForm U α q)) p := by
    have hV : MDiffAt (T% (eucVecField U α)) p := by
      rw [mdifferentiableAt_section]
      exact hα.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun q ↦ by
        dsimp only; rw [trivializationAt_euc_opens_apply, eucCoord_eucVecField]
    have hf := ((eucMetric2On U).contMDiff p).mdifferentiableAt (by simp) |>.clm_bundle_apply hV
    have heq : (fun q : U ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (E := fun y : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y →L[ℝ] ℝ)
        q (eucMetric2On U q (eucVecField U α q))) =
        fun q : U ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (E := fun y : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y →L[ℝ] ℝ)
          q (eucOneForm U α q) := by
      funext q; rw [eucMetric2On_eucVecField]
    rwa [heq] at hf
  rw [(eucMetric2On U).symmCovDerivOneForm_apply,
    (eucMetric2On U).hom_trivial_eq_apply_leviCivitaConnection_sharp hL u v,
    (eucMetric2On U).hom_trivial_eq_apply_leviCivitaConnection_sharp hL v u]
  have hsh : (fun y : U ↦ (eucMetric2On U).sharp y (eucOneForm U α y)) = eucVecField U α :=
    funext (sharp_eucOneForm U α)
  rw [hsh, eucMetric2On_eq_inner_eucCoord, eucMetric2On_eq_inner_eucCoord,
    eucCoord_leviCivitaConnection_eucVecField hα u,
    eucCoord_leviCivitaConnection_eucVecField hα v]

theorem derivWithin_euc_coord {α : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (hα : DifferentiableWithinAt ℝ α s t) (hs : UniqueDiffWithinAt ℝ s t) (i : Fin 2) :
    (derivWithin α s t) i = derivWithin (fun r ↦ α r i) s t := by
  have hi : HasDerivWithinAt (fun r ↦ α r i) ((derivWithin α s t) i) s t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hα.hasDerivWithinAt
  exact (hi.derivWithin hs).symm

theorem eucCoord_curveVelocityWithin {U : Opens (EuclideanSpace ℝ (Fin 2))} {γ : ℝ → U}
    {s : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t)
    (ht : UniqueDiffWithinAt ℝ s t) :
    eucCoord (γ t) (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t) =
      derivWithin (fun r ↦ (γ r).1) s t := by
  have hcomp := curveVelocityWithin_map (mdifferentiableAt_subtypeVal_euc (γ t)) ht hγ
  simp only [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hcomp
  rw [eucCoord_apply]
  change NormedSpace.fromTangentSpace (γ t).1
      ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (γ t))
        (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t)) = _
  rw [← hcomp, curveVelocityWithin_eq_derivWithin]
  rfl

theorem eucCoord_curveVelocityWithin_zero {U : Opens (EuclideanSpace ℝ (Fin 2))} {γ : ℝ → U}
    {s : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t)
    (ht : UniqueDiffWithinAt ℝ s t) :
    (eucCoord (γ t) (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t)) 0 =
      derivWithin (fun r ↦ (γ r).1 0) s t := by
  have hval : DifferentiableWithinAt ℝ (fun r ↦ (γ r).1) s t :=
    ((mdifferentiableAt_subtypeVal_euc (γ t)).comp_mdifferentiableWithinAt t
      hγ).differentiableWithinAt
  rw [eucCoord_curveVelocityWithin hγ ht, derivWithin_euc_coord hval ht 0]

theorem eucCoord_curveVelocityWithin_one {U : Opens (EuclideanSpace ℝ (Fin 2))} {γ : ℝ → U}
    {s : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t)
    (ht : UniqueDiffWithinAt ℝ s t) :
    (eucCoord (γ t) (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t)) 1 =
      derivWithin (fun r ↦ (γ r).1 1) s t := by
  have hval : DifferentiableWithinAt ℝ (fun r ↦ (γ r).1) s t :=
    ((mdifferentiableAt_subtypeVal_euc (γ t)).comp_mdifferentiableWithinAt t
      hγ).differentiableWithinAt
  rw [eucCoord_curveVelocityWithin hγ ht, derivWithin_euc_coord hval ht 1]

theorem eucCoord_accelerationWithin {U : Opens (EuclideanSpace ℝ (Fin 2))} {γ : ℝ → U}
    {s : Set ℝ} {t : ℝ} (hs : UniqueDiffOn ℝ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2 γ s) (ht : t ∈ s) :
    eucCoord (γ t)
        (accelerationWithin (eucMetric2On U).leviCivitaConnection γ s t) =
      derivWithin (derivWithin (fun r ↦ (γ r).1) s) s t := by
  have hnat := (ContMDiffNondegenerateMetric.isLocalIsometry_subtype_val eucMetric2 U
    |>.mfderiv_accelerationWithin
    (eucMetric2On U).isLeviCivitaConnection_leviCivitaConnection
    eucMetric2.isLeviCivitaConnection_leviCivitaConnection hs hγ ht)
  simp only [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hnat
  have heq : eucCoord (γ t) (accelerationWithin (eucMetric2On U).leviCivitaConnection γ s t) =
      NormedSpace.fromTangentSpace (γ t).1
        (accelerationWithin eucMetric2.leviCivitaConnection (Subtype.val ∘ γ) s t) := by
    rw [eucCoord_apply, hnat]
  rw [heq]
  have hγ_val : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2 (Subtype.val ∘ γ) s :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (U := U) (n := ∞)).of_le
      (by simp) |>.comp_contMDiffOn hγ
  have hmem : (Subtype.val ∘ γ) t ∈ (trivializationAt (EuclideanSpace ℝ (Fin 2))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ((Subtype.val ∘ γ) t)).baseSet :=
    mem_baseSet_trivializationAt _ _ _
  have hG (v u : EuclideanSpace ℝ (Fin 2)) :
      eucMetric2.leviCivitaConnection
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y))
        ((Subtype.val ∘ γ) t) u =
        (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((Subtype.val ∘ γ) t)) := by
    let C : Π y : EuclideanSpace ℝ (Fin 2),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y := fun _ ↦ v
    let u' : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((Subtype.val ∘ γ) t) := u
    have hC : MDiffAt (T% C) ((Subtype.val ∘ γ) t) :=
      ((contMDiff_vectorSpace_iff_contDiff (n := (1 : ℕ∞ω))).2
        (contDiff_const (c := v))).mdifferentiableAt one_ne_zero
    change eucMetric2.leviCivitaConnection C ((Subtype.val ∘ γ) t) u' = _
    rw [eucMetric2_def, ContMDiffNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
      (ContMDiffNondegenerateMetric.ofRiemannianBundle
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      (fun x a b ↦ by rw [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]) hC u',
      leviCivitaConnection_const_model_space]
    rfl
  have hzero : (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((Subtype.val ∘ γ) t)) =
      (0 : EuclideanSpace ℝ (Fin 2)) := rfl
  rw [accelerationWithin_eq_symmL eucMetric2.leviCivitaConnection (Subtype.val ∘ γ) hs hγ_val ht
      hmem,
    christoffelMap_model_space, hG, hzero, add_zero, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_comp, symmL_trivializationAt_self]
  rfl

/-- Coordinate form of `IsConservativeTrajectoryOn` on an open domain `U ⊆ E²`:
`x'' = -V_x`, `y'' = -V_y` (`eq.cons1`). -/
theorem isConservativeTrajectoryOn_eucMetric2On_iff {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {V : U → ℝ} {γ : ℝ → U} {s : Set ℝ} :
    IsConservativeTrajectoryOn (eucMetric2On U) V γ s ↔
      UniqueDiffOn ℝ s ∧ ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2 γ s ∧
        ∀ t ∈ s,
          derivWithin (derivWithin (fun r ↦ (γ r).1 0) s) s t = -eucPartialDerivX U V (γ t) ∧
          derivWithin (derivWithin (fun r ↦ (γ r).1 1) s) s t = -eucPartialDerivY U V (γ t) := by
  rw [isConservativeTrajectoryOn_iff]
  refine and_congr_right fun hs ↦ and_congr_right fun hγ ↦ ?_
  have hval : ContDiffOn ℝ 2 (fun r ↦ (γ r).1) s :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (U := U) (n := 2)).comp_contMDiffOn hγ)
  have hdiff1 := hval.differentiableOn (by decide)
  have hdiff2 := (hval.derivWithin hs (m := 1) (by decide)).differentiableOn one_ne_zero
  refine forall₂_congr fun t ht ↦ ?_
  have hacc := eucCoord_accelerationWithin hs hγ ht
  have hgrad := eucCoord_lorentzGrad U V (γ t)
  have h0 : derivWithin (derivWithin (fun r ↦ (γ r).1 0) s) s t =
      (derivWithin (derivWithin (fun r ↦ (γ r).1) s) s t) 0 := by
    rw [derivWithin_euc_coord (hdiff2 t ht) (hs t ht) 0]
    refine derivWithin_congr (fun r hr ↦ (derivWithin_euc_coord (hdiff1 r hr) (hs r hr) 0).symm)
      (derivWithin_euc_coord (hdiff1 t ht) (hs t ht) 0).symm
  have h1 : derivWithin (derivWithin (fun r ↦ (γ r).1 1) s) s t =
      (derivWithin (derivWithin (fun r ↦ (γ r).1) s) s t) 1 := by
    rw [derivWithin_euc_coord (hdiff2 t ht) (hs t ht) 1]
    refine derivWithin_congr (fun r hr ↦ (derivWithin_euc_coord (hdiff1 r hr) (hs r hr) 1).symm)
      (derivWithin_euc_coord (hdiff1 t ht) (hs t ht) 1).symm
  constructor
  · intro heq
    have hc := congrArg (eucCoord (γ t)) heq
    rw [hacc, map_neg] at hc
    rw [h0, h1, hc]; exact ⟨by simp [hgrad.1], by simp [hgrad.2]⟩
  · rintro ⟨hx, hy⟩
    apply (eucCoord (γ t)).injective
    rw [hacc, map_neg]
    ext i
    fin_cases i
    · change (derivWithin (derivWithin (fun r ↦ (γ r).1) s) s t) 0 =
        (-(eucCoord (γ t)) (lorentzGrad (eucMetric2On U) V (γ t))) 0
      rw [← h0, hx]; simp [hgrad.1]
    · change (derivWithin (derivWithin (fun r ↦ (γ r).1) s) s t) 1 =
        (-(eucCoord (γ t)) (lorentzGrad (eucMetric2On U) V (γ t))) 1
      rw [← h1, hy]; simp [hgrad.2]

/-- Zero-energy constraint in Cartesian coordinates (`eq.cons.pot0`): `x'² + y'² + 2 V = 0`. -/
theorem totalEnergyAt_eucMetric2On_zero_iff {U : Opens (EuclideanSpace ℝ (Fin 2))} {V : U → ℝ}
    {γ : ℝ → U} {s : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t)
    (ht : UniqueDiffWithinAt ℝ s t) :
    totalEnergyAt (eucMetric2On U) V (γ t)
        (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t) = 0 ↔
      (derivWithin (fun r ↦ (γ r).1 0) s t) ^ 2 +
        (derivWithin (fun r ↦ (γ r).1 1) s t) ^ 2 + 2 * V (γ t) = 0 := by
  have hval : DifferentiableWithinAt ℝ (fun r ↦ (γ r).1) s t :=
    ((mdifferentiableAt_subtypeVal_euc (γ t)).comp_mdifferentiableWithinAt t
      hγ).differentiableWithinAt
  rw [← energyConstraintResidual_eq_zero_iff, energyConstraintResidual_apply, sub_zero,
    eucMetric2On_apply_coord, eucCoord_curveVelocityWithin hγ ht,
    derivWithin_euc_coord hval ht 0, derivWithin_euc_coord hval ht 1]
  simp only [sq]

end EuclideanSetup

/-! ### 2. Specialization of `qfiTypeTwo` at `ℓ = 0` and `E₀ = 0` (`eq.cons.pot1`–`eq.cons.pot2`) -/

section TypeTwoZero

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Specialization of `qfiTypeTwo` at `ℓ = 0` (`eq.cons.pot1`):
`I_{(0)2} = -t L_{(a;b)} v^a v^b + L_a v^a + t L_a V^{,a}`. -/
theorem qfiTypeTwo_zero_apply (V : M → ℝ) (L : Fin 1 → (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (t : ℝ) (x : M) (v : TangentSpace I x) :
    qfiTypeTwo g V 0 L t x v =
      -t * g.symmCovDerivOneForm (L 0) x v v + L 0 x v + t * L 0 x (lorentzGrad g V x) := by
  rw [qfiTypeTwo_apply, Fin.sum_univ_one]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, mul_zero, zero_add,
    Nat.cast_zero, pow_one, div_one, pow_zero, one_mul]

/-- Characterization of `IsTypeTwoQFICondition` at `ℓ = 0` and `E₀ = 0` (`eq.cons.pot2`). -/
theorem isTypeTwoQFICondition_zero_iff (V : M → ℝ)
    (L Y : Fin 1 → (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsTypeTwoQFICondition g V 0 0 L Y ↔
      ContMDiff I 𝓘(ℝ) ∞ V ∧
        ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L 0 x)) ∧
        g.IsConformalKillingTensor2With (Y 0) (g.symmCovDerivOneForm (L 0)) ∧
        ∀ (x : M) (u : TangentSpace I x),
          mvfderiv I (fun y ↦ L 0 y (lorentzGrad g V y)) x u =
            -2 * g.symmCovDerivOneForm (L 0) x u (lorentzGrad g V x) - 2 * V x * Y 0 x u := by
  constructor
  · intro h
    refine ⟨h.smoothV, h.smoothL 0, h.ckt_L 0, fun x u ↦ ?_⟩
    simpa [sub_zero] using h.cond_top x u
  · rintro ⟨hV, hL, hckt, htop⟩
    refine ⟨hV, fun k ↦ ?_, fun k ↦ ?_, fun x u ↦ ?_,
      fun k hk ↦ False.elim (Nat.not_lt_zero k.1 hk)⟩
    · fin_cases k; exact hL
    · fin_cases k; exact hckt
    · simpa [sub_zero] using htop x u

/-- Every `IsTypeTwoQFICondition` at `ℓ = 0` yields a constrained first integral `qfiTypeTwo`
via `IsDirectQFISolution.isConstrainedQFI`. -/
theorem isConstrainedQFI_qfiTypeTwo_zero {V : M → ℝ} {E₀ : ℝ}
    {L Y : Fin 1 → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsTypeTwoQFICondition g V E₀ 0 L Y) :
    IsConstrainedQFI g V E₀ (qfiTypeTwo g V 0 L) := by
  let B := g.symmCovDerivOneForm (L 0)
  let K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    fun t x ↦ (-t) • B x
  let K₁ : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ := fun _ x ↦ L 0 x
  let K₀ : ℝ → M → ℝ := fun t x ↦ t * L 0 x (lorentzGrad g V x)
  let ψ : ℝ → M → ℝ := fun _ _ ↦ 0
  let X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ := fun t x ↦ (-t) • Y 0 x
  have hB_smooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (B x)) :=
    g.contMDiff_symmCovDerivOneForm (h.smoothL 0)
  have hLG_smooth : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ L 0 x (lorentzGrad g V x)) := by
    have hgrad := TauCeti.Manifold.contMDiff_lorentzGrad g h.smoothV
    intro x
    simpa [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply] using
      (contMDiffAt_totalSpace_iff.mp (((h.smoothL 0) x).clm_bundle_apply (hgrad x))).2
  have hK₂_smooth : IsSmoothTimeDepBilin (I := I) K₂ :=
    IsSmoothTimeDepBilin.smul_time (contDiff_id.neg) hB_smooth
  have hK₁_smooth : IsSmoothTimeDepOneForm (I := I) K₁ :=
    IsSmoothTimeDepOneForm.const (h.smoothL 0)
  have hK₀_smooth : IsSmoothTimeDepScalar (I := I) K₀ :=
    IsSmoothTimeDepScalar.smul_time contDiff_id hLG_smooth
  have hY_smooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (Y 0 x)) :=
    (h.ckt_L 0).contMDiff_associated
  have hsol : IsDirectQFISolution g V E₀ K₂ K₁ K₀ ψ X := {
    smooth₂ := hK₂_smooth
    smooth₁ := hK₁_smooth
    smooth₀ := hK₀_smooth
    smoothψ := IsSmoothTimeDepScalar.zero
    smoothX := IsSmoothTimeDepOneForm.smul_time (contDiff_id.neg) hY_smooth
    symm₂ := fun t x u v ↦ by simp only [K₂, _root_.smul_apply, B, g.symmCovDerivOneForm_comm]
    eq_ckt := fun t ↦ ((h.ckt_L 0).const_smul (-t)).congr fun x ↦ by
      simp only [X, Pi.smul_apply]
    eq_symm_deriv := fun t x u v ↦ by
      rw [hK₂_smooth.timeDeriv_apply t x u v]
      have hderiv : deriv (fun τ : ℝ ↦ (-τ) * B x u v) t = -B x u v := by
        simp
      change B x u v = 0 * g x u v - deriv (fun τ ↦ K₂ τ x u v) t
      simp only [K₂, _root_.smul_apply, smul_eq_mul] at hderiv ⊢
      rw [hderiv]; ring
    eq_grad_scalar := fun t x u ↦ by
      have ht := h.cond_top x u
      simp only [Fin.last_zero] at ht
      have hdiff : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ L 0 y (lorentzGrad g V y)) x :=
        (hLG_smooth x).mdifferentiableAt (by simp)
      have hmv : mvfderiv I (fun y ↦ t * L 0 y (lorentzGrad g V y)) x u =
          t * mvfderiv I (fun y ↦ L 0 y (lorentzGrad g V y)) x u := by
        have := TauCeti.mvfderiv_const_smul (I := I) hdiff t
        exact congrArg (fun φ : TangentSpace I x →L[ℝ] ℝ ↦ φ u) this
      rw [hK₁_smooth.timeDeriv_apply t x u]
      have hdt : deriv (fun _ : ℝ ↦ L 0 x u) t = 0 := deriv_const t (L 0 x u)
      change mvfderiv I (fun y ↦ t * L 0 y (lorentzGrad g V y)) x u =
        2 * ((-t) * B x u (lorentzGrad g V x)) + 2 * (V x - E₀) * ((-t) * Y 0 x u) -
          deriv (fun _ ↦ L 0 x u) t
      rw [hmv, ht, hdt]
      simp only [B]; ring
    eq_time_scalar := fun t x ↦ by
      have hd : deriv (fun τ ↦ τ * L 0 x (lorentzGrad g V x)) t = L 0 x (lorentzGrad g V x) := by
        simp
      change deriv (fun τ ↦ τ * L 0 x (lorentzGrad g V x)) t =
        L 0 x (lorentzGrad g V x) + 2 * (V x - E₀) * 0
      rw [hd]; ring }
  have hqfi := hsol.isConstrainedQFI
  have heq : qfiTypeTwo g V 0 L = evalQuadraticForm (I := I) K₂ K₁ K₀ := by
    funext t x v
    rw [qfiTypeTwo_zero_apply, evalQuadraticForm_apply]
    simp only [K₂, K₁, K₀, B, _root_.smul_apply, smul_eq_mul]
  rwa [heq]

end TypeTwoZero

end Papers.arxiv_2209_04700
