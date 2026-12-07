module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Pal, P. Kumar, "Characterization of
   Einstein Poisson warped product space", arXiv:2201.13134v3, https://arxiv.org/abs/2201.13134v3.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.LieAlgebroid.Connection
public import PaperLib.Geometry.Manifold.PoissonManifold.Basic
public import PaperLib.Geometry.Manifold.PoissonManifold.Cometric
public import PaperLib.Geometry.Manifold.PoissonManifold.CotangentAlgebroid

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Contravariant Connections, Levi-Civita Conditions, and Curvature on Poisson Manifolds

This module formalizes the foundational definitions and identities from Section 2 of B. Pal and
P. Kumar, *Characterization of Einstein Poisson warped product space* (`arXiv:2201.13134v3`):

1. **Contravariant connections, torsion, and curvature**: `ContravariantConnection`, `covDeriv`,
   `anchorDeriv`, `torsion`, `IsTorsionFree`, `curvature`, `IsFlat`, and pointwise curvature
   `curvatureAt` via `C^∞(M, ℝ)`-multilinearity.
2. **Cometric endomorphism `J` and contravariant Levi-Civita connection**: `fieldEndomorphism`,
   `fieldEndomorphismForm`, `IsMetricCompatible`, `IsLeviCivita`, the Koszul identity
   `IsLeviCivita.koszul_formula`, and uniqueness `IsLeviCivita.unique`.

(Contravariant Ricci curvature, scalar curvature, Hessian, Laplacian, and Casimir functions are
formalized in `Papers/arxiv_2201_13134/RicciLaplacian.lean`.)

## Main declarations

- `Papers.arxiv_2201_13134.ContravariantConnection`, `Papers.arxiv_2201_13134.covDeriv`,
  `Papers.arxiv_2201_13134.anchorDeriv`, `Papers.arxiv_2201_13134.torsion`,
  `Papers.arxiv_2201_13134.IsTorsionFree`, `Papers.arxiv_2201_13134.curvature`,
  `Papers.arxiv_2201_13134.curvatureAt`, `Papers.arxiv_2201_13134.IsFlat`.
- `Papers.arxiv_2201_13134.fieldEndomorphism`, `Papers.arxiv_2201_13134.fieldEndomorphismForm`,
  `Papers.arxiv_2201_13134.IsMetricCompatible`, `Papers.arxiv_2201_13134.IsLeviCivita`,
  `Papers.arxiv_2201_13134.IsLeviCivita.koszul_formula`,
  `Papers.arxiv_2201_13134.IsLeviCivita.unique`.

## Source correspondence

- `main.tex` (`arXiv:2201.13134v3`, Section 2):
  - Equation `(2.1)` (`\label{e250}`): `torsion`, `IsTorsionFree`.
  - Equation `(2.2)` (`\label{e251}`): `curvature`, `IsFlat`.
  - Equation `(2.3)` (`\label{e25}`): `IsLeviCivita`, `IsLeviCivita.koszul_formula`,
    `IsLeviCivita.unique`.
  - In Equation `(2.1)` (`\label{e250}`), the source writes `\mathcal{D}_\beta\gamma` for the
    second term of torsion `\mathcal{T}(\alpha, \beta)`; the torsion-freeness identity immediately
    following Equation `(2.3)` writes `\mathcal{D}_\alpha\beta - \mathcal{D}_\beta\alpha =
    [\alpha, \beta]_\Pi`. `torsion` formalizes the standard definition `\mathcal{D}_\alpha\beta -
    \mathcal{D}_\beta\alpha - [\alpha, \beta]_\Pi`.
-/

public section

noncomputable section

open Bundle Filter Manifold VectorField TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2201_13134

section ContravariantCalculus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- A contravariant connection on a Poisson manifold `(M, B)` is a Lie algebroid connection on the
cotangent Lie algebroid `T^*_π M` (`hB.cotangentLieAlgebroid`). -/
abbrev ContravariantConnection (hB : B.IsPoissonBracket) : Type _ :=
  hB.cotangentLieAlgebroid.Connection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)

/-- Anchor derivation `♯_Π(α)(f) = df(♯_Π(α))` acting on smooth functions. -/
def anchorDeriv (hB : B.IsPoissonBracket) (α : SmoothForm I M ℝ 1)
    (f : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  hB.cotangentLieAlgebroid.anchorDeriv (SmoothForm.degreeOneEquiv α) f

/-- Pointwise evaluation formula `anchorDeriv hB α f x = mvfderiv I f x (hB.oneFormField α x)`. -/
@[simp, grind =]
theorem anchorDeriv_apply (hB : B.IsPoissonBracket) (α : SmoothForm I M ℝ 1)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    anchorDeriv hB α f x = mvfderiv I f x (hB.oneFormField α x) := by
  rw [anchorDeriv, LieAlgebroid.anchorDeriv_apply, hB.cotangentLieAlgebroid_anchor,
    hB.sharpSection_apply, hB.oneFormField_apply]

/-- `anchorDeriv hB α f` agrees with the bivector pairing `hB.oneFormPairing α (df)`. -/
theorem anchorDeriv_eq_oneFormPairing (hB : B.IsPoissonBracket) (α : SmoothForm I M ℝ 1)
    (f : C^∞⟮I, M; ℝ⟯) :
    anchorDeriv hB α f = hB.oneFormPairing α (mextDerivₗ I 0 (SmoothForm.ofFunction f)) := by
  ext x
  rw [anchorDeriv_apply, hB.oneFormPairing_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]

/-- On an exact differential `dg`, `anchorDeriv hB (dg) f = B g f`. -/
@[simp]
theorem anchorDeriv_mextDeriv_ofFunction (hB : B.IsPoissonBracket) (g f : C^∞⟮I, M; ℝ⟯) :
    anchorDeriv hB (mextDerivₗ I 0 (SmoothForm.ofFunction g)) f = B g f := by
  rw [anchorDeriv_eq_oneFormPairing, hB.oneFormPairing_mextDeriv_ofFunction]

/-- Additivity of `anchorDeriv` in the one-form argument. -/
@[simp]
theorem anchorDeriv_add_left (hB : B.IsPoissonBracket) (α β : SmoothForm I M ℝ 1)
    (f : C^∞⟮I, M; ℝ⟯) :
    anchorDeriv hB (α + β) f = anchorDeriv hB α f + anchorDeriv hB β f := by
  rw [anchorDeriv, map_add, hB.cotangentLieAlgebroid.anchorDeriv_add_left]; rfl

/-- `C^∞(M, ℝ)`-linearity of `anchorDeriv` in the one-form argument. -/
@[simp]
theorem anchorDeriv_smul_left (hB : B.IsPoissonBracket) (g : C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℝ 1) (f : C^∞⟮I, M; ℝ⟯) :
    anchorDeriv hB (g • α) f = g * anchorDeriv hB α f := by
  rw [anchorDeriv, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    hB.cotangentLieAlgebroid.anchorDeriv_smul_left]; rfl

/-- Leibniz rule `♯_Π(α)(f * g) = f * ♯_Π(α)(g) + g * ♯_Π(α)(f)` for `anchorDeriv`. -/
theorem anchorDeriv_mul_right (hB : B.IsPoissonBracket) (α : SmoothForm I M ℝ 1)
    (f g : C^∞⟮I, M; ℝ⟯) :
    anchorDeriv hB α (f * g) = f * anchorDeriv hB α g + g * anchorDeriv hB α f := by
  rw [anchorDeriv, hB.cotangentLieAlgebroid.anchorDeriv_mul_right,
    mul_comm (hB.cotangentLieAlgebroid.anchorDeriv (SmoothForm.degreeOneEquiv α) f) g]
  rfl

/-- Contravariant derivative `D_α β` of smooth one-forms associated with a contravariant
connection `conn`. -/
def covDeriv {hB : B.IsPoissonBracket} (conn : ContravariantConnection hB)
    (α β : SmoothForm I M ℝ 1) : SmoothForm I M ℝ 1 :=
  SmoothForm.degreeOneEquiv.symm
    (conn.nabla (SmoothForm.degreeOneEquiv α) (SmoothForm.degreeOneEquiv β))

/-- Additivity of `covDeriv` in the first one-form argument. -/
@[simp]
theorem covDeriv_add_left {hB : B.IsPoissonBracket} (conn : ContravariantConnection hB)
    (α₁ α₂ β : SmoothForm I M ℝ 1) :
    covDeriv conn (α₁ + α₂) β = covDeriv conn α₁ β + covDeriv conn α₂ β := by
  simp only [covDeriv, map_add, LinearMap.add_apply]

/-- `C^∞(M, ℝ)`-linearity of `covDeriv` in the first one-form argument. -/
@[simp]
theorem covDeriv_smul_left {hB : B.IsPoissonBracket} (conn : ContravariantConnection hB)
    (f : C^∞⟮I, M; ℝ⟯) (α β : SmoothForm I M ℝ 1) :
    covDeriv conn (f • α) β = f • covDeriv conn α β := by
  apply SmoothForm.degreeOneEquiv.injective
  simp only [covDeriv, SmoothForm.degreeOneEquiv_smul_contMDiffMap, map_smul,
    LinearMap.smul_apply, LinearEquiv.apply_symm_apply]

/-- Real scalar linearity of `covDeriv` in the first one-form argument. -/
@[simp]
theorem covDeriv_real_smul_left {hB : B.IsPoissonBracket} (conn : ContravariantConnection hB)
    (c : ℝ) (α β : SmoothForm I M ℝ 1) :
    covDeriv conn (c • α) β = c • covDeriv conn α β := by
  rw [← algebraMap_smul C^∞⟮I, M; ℝ⟯ c α, covDeriv_smul_left, algebraMap_smul]

/-- Vanishing of `covDeriv` when the second one-form argument is `0`. -/
@[simp]
theorem covDeriv_zero_right {hB : B.IsPoissonBracket} (conn : ContravariantConnection hB)
    (α : SmoothForm I M ℝ 1) :
    covDeriv conn α 0 = 0 := by
  simp only [covDeriv, map_zero]

/-- Additivity of `covDeriv` in the differentiated one-form argument. -/
@[simp]
theorem covDeriv_add_right {hB : B.IsPoissonBracket} (conn : ContravariantConnection hB)
    (α β₁ β₂ : SmoothForm I M ℝ 1) :
    covDeriv conn α (β₁ + β₂) = covDeriv conn α β₁ + covDeriv conn α β₂ := by
  simp only [covDeriv, map_add]

/-- Real scalar linearity of `covDeriv` in the differentiated one-form argument. -/
@[simp]
theorem covDeriv_real_smul_right {hB : B.IsPoissonBracket} (conn : ContravariantConnection hB)
    (c : ℝ) (α β : SmoothForm I M ℝ 1) :
    covDeriv conn α (c • β) = c • covDeriv conn α β := by
  simp only [covDeriv, map_smul]

/-- Leibniz rule `D_α (f • β) = f • D_α β + (♯_Π(α)(f)) • β` for `covDeriv`. -/
theorem covDeriv_smul_right {hB : B.IsPoissonBracket} (conn : ContravariantConnection hB)
    (α : SmoothForm I M ℝ 1) (f : C^∞⟮I, M; ℝ⟯) (β : SmoothForm I M ℝ 1) :
    covDeriv conn α (f • β) = f • covDeriv conn α β + anchorDeriv hB α f • β := by
  apply SmoothForm.degreeOneEquiv.injective
  simp only [covDeriv, SmoothForm.degreeOneEquiv_smul_contMDiffMap, conn.nabla_smul, map_add,
    LinearEquiv.apply_symm_apply, anchorDeriv]

/-- Contravariant torsion `T(α, β) = D_α β - D_β α - [α, β]_Π` (`\label{e250}`). -/
def torsion (hB : B.IsPoissonBracket) (conn : ContravariantConnection hB)
    (α β : SmoothForm I M ℝ 1) : SmoothForm I M ℝ 1 :=
  covDeriv conn α β - covDeriv conn β α - hB.oneFormKoszulBracket α β

/-- A contravariant connection `conn` is torsion-free if `T(α, β) = 0` for all `α, β`. -/
def IsTorsionFree (hB : B.IsPoissonBracket) (conn : ContravariantConnection hB) : Prop :=
  ∀ α β : SmoothForm I M ℝ 1, torsion hB conn α β = 0

/-- For a torsion-free contravariant connection, `D_α β - D_β α = [α, β]_Π`. -/
theorem IsTorsionFree.sub_eq_koszul {hB : B.IsPoissonBracket} {conn : ContravariantConnection hB}
    (ht : IsTorsionFree hB conn) (α β : SmoothForm I M ℝ 1) :
    covDeriv conn α β - covDeriv conn β α = hB.oneFormKoszulBracket α β :=
  sub_eq_zero.mp (ht α β)

/-- Contravariant curvature `R(α, β) γ = D_α D_β γ - D_β D_α γ - D_{[α, β]_Π} γ`
(`\label{e251}`). -/
def curvature (hB : B.IsPoissonBracket) (conn : ContravariantConnection hB)
    (α β γ : SmoothForm I M ℝ 1) : SmoothForm I M ℝ 1 :=
  covDeriv conn α (covDeriv conn β γ) - covDeriv conn β (covDeriv conn α γ) -
    covDeriv conn (hB.oneFormKoszulBracket α β) γ

/-- Unfolding equation for `curvature`. -/
theorem curvature_def (hB : B.IsPoissonBracket) (conn : ContravariantConnection hB)
    (α β γ : SmoothForm I M ℝ 1) :
    curvature hB conn α β γ =
      covDeriv conn α (covDeriv conn β γ) - covDeriv conn β (covDeriv conn α γ) -
        covDeriv conn (hB.oneFormKoszulBracket α β) γ := by
  simp [curvature]

/-- Relation between `curvature` on `SmoothForm I M ℝ 1` and `LieAlgebroid.Connection.curvature`. -/
theorem curvature_eq_algebroid_curvature (hB : B.IsPoissonBracket)
    (conn : ContravariantConnection hB) (α β γ : SmoothForm I M ℝ 1) :
    curvature hB conn α β γ = SmoothForm.degreeOneEquiv.symm
      (conn.curvature (SmoothForm.degreeOneEquiv α) (SmoothForm.degreeOneEquiv β)
        (SmoothForm.degreeOneEquiv γ)) := by
  simp only [curvature, covDeriv, LieAlgebroid.Connection.curvature_apply,
    LinearEquiv.apply_symm_apply, hB.cotangentLieAlgebroid_bracket_degreeOneEquiv, map_sub]

/-- A contravariant connection `conn` is flat if its curvature vanishes identically. -/
def IsFlat (hB : B.IsPoissonBracket) (conn : ContravariantConnection hB) : Prop :=
  ∀ α β γ : SmoothForm I M ℝ 1, curvature hB conn α β γ = 0

/-- Alternation `R(α, α) γ = 0` of contravariant curvature. -/
@[simp]
theorem curvature_self (hB : B.IsPoissonBracket) (conn : ContravariantConnection hB)
    (α γ : SmoothForm I M ℝ 1) :
    curvature hB conn α α γ = 0 := by
  simp only [curvature, hB.oneFormKoszulBracket_self, covDeriv, map_zero, LinearMap.zero_apply,
    sub_self]

/-- Skew-symmetry `R(α, β) γ = -R(β, α) γ` of contravariant curvature. -/
theorem curvature_swap (hB : B.IsPoissonBracket) (conn : ContravariantConnection hB)
    (α β γ : SmoothForm I M ℝ 1) :
    curvature hB conn α β γ = -curvature hB conn β α γ := by
  simp only [curvature, hB.oneFormKoszulBracket_skew α β, covDeriv, map_neg, LinearMap.neg_apply]
  abel

/-- `C^∞(M, ℝ)`-linearity of `curvature` in the first slot. -/
@[simp]
theorem curvature_smul_left (hB : B.IsPoissonBracket) (conn : ContravariantConnection hB)
    (f : C^∞⟮I, M; ℝ⟯) (α β γ : SmoothForm I M ℝ 1) :
    curvature hB conn (f • α) β γ = f • curvature hB conn α β γ := by
  apply SmoothForm.degreeOneEquiv.injective
  simp only [curvature_eq_algebroid_curvature, LinearEquiv.apply_symm_apply,
    SmoothForm.degreeOneEquiv_smul_contMDiffMap, conn.curvature_smul_left, LinearMap.smul_apply]

/-- `C^∞(M, ℝ)`-linearity of `curvature` in the second slot. -/
@[simp]
theorem curvature_smul_right (hB : B.IsPoissonBracket) (conn : ContravariantConnection hB)
    (α : SmoothForm I M ℝ 1) (f : C^∞⟮I, M; ℝ⟯) (β γ : SmoothForm I M ℝ 1) :
    curvature hB conn α (f • β) γ = f • curvature hB conn α β γ := by
  apply SmoothForm.degreeOneEquiv.injective
  simp only [curvature_eq_algebroid_curvature, LinearEquiv.apply_symm_apply,
    SmoothForm.degreeOneEquiv_smul_contMDiffMap, conn.curvature_smul_right,
    LinearMap.smul_apply]

/-- `C^∞(M, ℝ)`-linearity of `curvature` in the third slot. -/
@[simp]
theorem curvature_smul_section (hB : B.IsPoissonBracket) (conn : ContravariantConnection hB)
    (α β : SmoothForm I M ℝ 1) (f : C^∞⟮I, M; ℝ⟯) (γ : SmoothForm I M ℝ 1) :
    curvature hB conn α β (f • γ) = f • curvature hB conn α β γ := by
  apply SmoothForm.degreeOneEquiv.injective
  simp only [curvature_eq_algebroid_curvature, LinearEquiv.apply_symm_apply,
    SmoothForm.degreeOneEquiv_smul_contMDiffMap, conn.curvature_smul_section]

/-- Additivity of `curvature` in the first slot. -/
@[simp]
theorem curvature_add_left (hB : B.IsPoissonBracket) (conn : ContravariantConnection hB)
    (α₁ α₂ β γ : SmoothForm I M ℝ 1) :
    curvature hB conn (α₁ + α₂) β γ = curvature hB conn α₁ β γ + curvature hB conn α₂ β γ := by
  apply SmoothForm.degreeOneEquiv.injective
  simp only [curvature_eq_algebroid_curvature, LinearEquiv.apply_symm_apply, map_add,
    LinearMap.add_apply]

/-- Additivity of `curvature` in the second slot. -/
@[simp]
theorem curvature_add_right (hB : B.IsPoissonBracket) (conn : ContravariantConnection hB)
    (α β₁ β₂ γ : SmoothForm I M ℝ 1) :
    curvature hB conn α (β₁ + β₂) γ = curvature hB conn α β₁ γ + curvature hB conn α β₂ γ := by
  apply SmoothForm.degreeOneEquiv.injective
  simp only [curvature_eq_algebroid_curvature, LinearEquiv.apply_symm_apply, map_add,
    LinearMap.add_apply]

/-- Additivity of `curvature` in the third slot. -/
@[simp]
theorem curvature_add_section (hB : B.IsPoissonBracket) (conn : ContravariantConnection hB)
    (α β γ₁ γ₂ : SmoothForm I M ℝ 1) :
    curvature hB conn α β (γ₁ + γ₂) = curvature hB conn α β γ₁ + curvature hB conn α β γ₂ := by
  apply SmoothForm.degreeOneEquiv.injective
  simp only [curvature_eq_algebroid_curvature, LinearEquiv.apply_symm_apply, map_add]

omit [BoundarylessManifold I M] in
private lemma smoothOneForm_bump_frame_smooth
    {x₀ : M}
    {ρ₁ : SmoothBumpFunction I x₀}
    (hρ₁ : tsupport ρ₁ ⊆
      (trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀).baseSet)
    (v : E →L[ℝ] ℝ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
        (ρ₁ x •
          (trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀).symmL ℝ
            x v)) := by
  refine ρ₁.contMDiff.contMDiffOn.smul_section_of_tsupport
    (trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀).open_baseSet hρ₁
    fun z hz ↦ ?_
  rw [contMDiffWithinAt_section_iff]
  let eZ := trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) z
  have h := ((trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)
    x₀).contMDiffOn_symmL (IB := I) (𝕜 := ℝ) (n := ∞) z hz)
  simp only [contMDiffWithinAt_hom_bundle] at h
  have happ := h.2.clm_apply (contMDiffWithinAt_const (c := v))
  refine happ.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (eZ.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) z))]
      with m hm
    simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply,
      Trivialization.linearMapAt_apply]
    split_ifs
    · congr 3
      congr 1
      simp
    · exact absurd hm ‹_›
  · have hzz : z ∈ eZ.baseSet :=
      mem_baseSet_trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) z
    simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply,
      Trivialization.linearMapAt_apply]
    split_ifs
    · congr 3
      congr 1
      simp
    · exact absurd hzz ‹_›

omit [BoundarylessManifold I M] in
private lemma smoothOneForm_coord_smooth
    {x₀ : M}
    {eC : Trivialization (E →L[ℝ] ℝ) TotalSpace.proj}
    [eC.IsLinear ℝ] [MemTrivializationAtlas eC]
    {ρ₁ ρ₂ : SmoothBumpFunction I x₀}
    (hρ₁ : tsupport ρ₁ ⊆ eC.baseSet) (hρ₂ : tsupport ρ₂ ⊆ {x | ρ₁ x = 1})
    (b : Module.Basis (Fin (Module.finrank ℝ (E →L[ℝ] ℝ))) ℝ (E →L[ℝ] ℝ))
    (α : SmoothForm I M ℝ 1) (i : Fin (Module.finrank ℝ (E →L[ℝ] ℝ))) :
    ContMDiff I 𝓘(ℝ) ∞
      (fun x ↦
        ρ₂ x * b.repr (eC.continuousLinearMapAt ℝ x (SmoothForm.degreeOneEquiv α x)) i) := by
  intro z
  by_cases hz : z ∈ tsupport ρ₂
  · have hze : z ∈ eC.baseSet := hρ₁ (by
      have h1 : ρ₁ z = 1 := hρ₂ hz
      by_contra hnot
      have := image_eq_zero_of_notMem_tsupport hnot
      linarith)
    have hsec := (SmoothForm.degreeOneEquiv α).contMDiff z
    have heC_sec : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞
        (fun y ↦ (eC ⟨y, SmoothForm.degreeOneEquiv α y⟩).2) z :=
      contMDiffAt_snd.comp z
        ((eC.contMDiffOn.contMDiffAt
          (eC.open_source.mem_nhds (eC.mem_source.mpr hze))).comp z hsec)
    let φi : (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ((Finsupp.lapply i).comp b.repr.toLinearMap).toContinuousLinearMap
    have hlin : ContMDiffAt I 𝓘(ℝ) ∞
        (fun y ↦ φi (eC ⟨y, SmoothForm.degreeOneEquiv α y⟩).2) z :=
      φi.contDiff.contMDiff.contMDiffAt.comp z heC_sec
    have hmul := (ρ₂.contMDiff z).mul hlin
    refine hmul.congr_of_eventuallyEq ?_
    filter_upwards [eC.open_baseSet.mem_nhds hze] with y hy
    rw [Trivialization.continuousLinearMapAt_apply ℝ eC y, Trivialization.linearMapAt_apply]
    simp only [hy, ↓reduceIte]
    rfl
  · have hnhds : (tsupport ρ₂)ᶜ ∈ 𝓝 z := (isClosed_tsupport ρ₂).isOpen_compl.mem_nhds hz
    exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (by filter_upwards [hnhds] with y hy; simp [image_eq_zero_of_notMem_tsupport hy])

omit [BoundarylessManifold I M] in
/-- Any `C^∞(M, ℝ)`-linear map from smooth one-forms to smooth one-forms vanishes at `x₀`
whenever its input vanishes at `x₀`. -/
theorem smoothOneForm_cinftyLinear_apply_eq_zero_of_apply_eq_zero
    (L : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1)
    {α : SmoothForm I M ℝ 1} {x₀ : M} (hα : SmoothForm.degreeOneEquiv α x₀ = 0) :
    SmoothForm.degreeOneEquiv (L α) x₀ = 0 := by
  let b := Module.finBasis ℝ (E →L[ℝ] ℝ)
  have hx₀ : x₀ ∈
      (trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀).baseSet :=
    mem_baseSet_trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀
  obtain ⟨ρ₁, -, hρ₁⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp
    ((trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)
      x₀).open_baseSet.mem_nhds hx₀)
  obtain ⟨ρ₂, -, hρ₂⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp
    ρ₁.eventuallyEq_one
  let c (i : Fin (Module.finrank ℝ (E →L[ℝ] ℝ))) :
      Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯ :=
    ⟨fun x ↦ ρ₁ x •
      (trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀).symmL ℝ x (b i),
      smoothOneForm_bump_frame_smooth hρ₁ (b i)⟩
  let eC := trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀
  let fρ₂ : C^∞⟮I, M; ℝ⟯ := ⟨ρ₂, ρ₂.contMDiff⟩
  let u (i : Fin (Module.finrank ℝ (E →L[ℝ] ℝ))) : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x ↦ ρ₂ x * b.repr (eC.continuousLinearMapAt ℝ x (SmoothForm.degreeOneEquiv α x)) i,
      smoothOneForm_coord_smooth hρ₁ hρ₂ b α i⟩
  have hsum_eval : ∀ (s : Finset (Fin (Module.finrank ℝ (E →L[ℝ] ℝ))))
      (g : Fin (Module.finrank ℝ (E →L[ℝ] ℝ)) → SmoothForm I M ℝ 1) (x : M),
      SmoothForm.degreeOneEquiv (∑ i ∈ s, g i) x = ∑ i ∈ s, SmoothForm.degreeOneEquiv (g i) x := by
    intro s g x
    induction s using Finset.cons_induction_on with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, map_add, ContMDiffSection.coe_add, Pi.add_apply, ih, Finset.sum_cons]
  have hfρ2 : ∀ y, fρ₂ y = ρ₂ y := fun _ ↦ rfl
  have hu : ∀ i y, u i y =
      ρ₂ y * b.repr (eC.continuousLinearMapAt ℝ y (SmoothForm.degreeOneEquiv α y)) i :=
    fun _ _ ↦ rfl
  have heq : fρ₂ • α = ∑ i, u i • SmoothForm.degreeOneEquiv.symm (c i) := by
    refine SmoothForm.degreeOneEquiv.injective (ContMDiffSection.ext fun x ↦ ?_)
    rw [SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply, hsum_eval,
      hfρ2 x]
    by_cases hx : x ∈ tsupport ρ₂
    · have hρ1x : ρ₁ x = 1 := hρ₂ hx
      have hxe : x ∈ eC.baseSet := by
        refine hρ₁ ?_
        by_contra hnot
        have := image_eq_zero_of_notMem_tsupport hnot
        linarith
      symm
      calc ∑ i, SmoothForm.degreeOneEquiv (u i • SmoothForm.degreeOneEquiv.symm (c i)) x
          = ∑ i, ρ₂ x • (b.repr
              (eC.continuousLinearMapAt ℝ x (SmoothForm.degreeOneEquiv α x)) i •
              eC.symmL ℝ x (b i)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply,
                LinearEquiv.apply_symm_apply, hu i x, mul_smul]
              have hci : c i x = eC.symmL ℝ x (b i) := by
                change ρ₁ x • eC.symmL ℝ x (b i) = eC.symmL ℝ x (b i)
                rw [hρ1x, one_smul]
              rw [hci]
        _ = ρ₂ x • ∑ i, b.repr
              (eC.continuousLinearMapAt ℝ x (SmoothForm.degreeOneEquiv α x)) i •
              eC.symmL ℝ x (b i) := by
              rw [← Finset.smul_sum]
        _ = ρ₂ x • eC.symmL ℝ x (∑ i, b.repr
              (eC.continuousLinearMapAt ℝ x (SmoothForm.degreeOneEquiv α x)) i • b i) := by
              simp only [map_sum, map_smul]
        _ = ρ₂ x • SmoothForm.degreeOneEquiv α x := by
              rw [b.sum_repr, eC.symmL_continuousLinearMapAt hxe]
    · have hρ20 : ρ₂ x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hρ20, zero_smul ℝ (SmoothForm.degreeOneEquiv α x)]
      symm
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply,
          LinearEquiv.apply_symm_apply, hu i x, hρ20, zero_mul, zero_smul ℝ (c i x)]
  have hL : SmoothForm.degreeOneEquiv (L (fρ₂ • α)) x₀ =
      SmoothForm.degreeOneEquiv (L (∑ i, u i • SmoothForm.degreeOneEquiv.symm (c i))) x₀ := by
    rw [heq]
  rw [LinearMap.map_smul, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    ContMDiffSection.smul_apply, map_sum, hsum_eval] at hL
  have hρ20 : fρ₂ x₀ = 1 := ρ₂.eventuallyEq_one.self_of_nhds
  have hu0 : ∀ i, u i x₀ = 0 := fun i ↦ by
    rw [hu i x₀, hα, ContinuousLinearMap.map_zero, LinearEquiv.map_zero,
      Finsupp.coe_zero, Pi.zero_apply, mul_zero]
  have hsum0 : ∑ i, SmoothForm.degreeOneEquiv
      (L (u i • SmoothForm.degreeOneEquiv.symm (c i))) x₀ = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [LinearMap.map_smul, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
      ContMDiffSection.smul_apply, hu0 i,
      zero_smul ℝ (SmoothForm.degreeOneEquiv (L (SmoothForm.degreeOneEquiv.symm (c i))) x₀)]
  rw [hρ20, one_smul ℝ (SmoothForm.degreeOneEquiv (L α) x₀), hsum0] at hL
  exact hL

/-- Pointwise extension of a cotangent vector `v ∈ T^*_x M` to a smooth one-form. -/
def extendOneForm (x : M) (v : TangentSpace I x →L[ℝ] ℝ) : SmoothForm I M ℝ 1 :=
  SmoothForm.degreeOneEquiv.symm
    (Classical.choose (ContMDiffSection.evalLinearMap_surjective (I := I) (F := E →L[ℝ] ℝ)
      (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) ∞ x v))

omit [BoundarylessManifold I M] in
/-- Evaluating `extendOneForm x v` at `x` recovers `v`. -/
@[simp]
theorem extendOneForm_apply_self (x : M) (v : TangentSpace I x →L[ℝ] ℝ) :
    SmoothForm.degreeOneEquiv (extendOneForm x v) x = v := by
  rw [extendOneForm, LinearEquiv.apply_symm_apply]
  simpa [ContMDiffSection.evalLinearMap_apply] using
    Classical.choose_spec (ContMDiffSection.evalLinearMap_surjective (I := I) (F := E →L[ℝ] ℝ)
      (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) ∞ x v)

/-- Pointwise contravariant curvature tensor `R_x(v₁, v₂) v₃` on `T^*_x M`. -/
def curvatureAt (hB : B.IsPoissonBracket) (conn : ContravariantConnection hB) (x : M)
    (v₁ v₂ v₃ : TangentSpace I x →L[ℝ] ℝ) : TangentSpace I x →L[ℝ] ℝ :=
  SmoothForm.degreeOneEquiv
    (curvature hB conn (extendOneForm x v₁) (extendOneForm x v₂) (extendOneForm x v₃)) x

/-- Evaluating `curvature hB conn α β γ` at `x` agrees with
`curvatureAt hB conn x (α_x) (β_x) (γ_x)`. -/
theorem curvature_apply_eq_curvatureAt (hB : B.IsPoissonBracket)
    (conn : ContravariantConnection hB) (α β γ : SmoothForm I M ℝ 1) (x : M) :
    SmoothForm.degreeOneEquiv (curvature hB conn α β γ) x =
      curvatureAt hB conn x (SmoothForm.degreeOneEquiv α x) (SmoothForm.degreeOneEquiv β x)
        (SmoothForm.degreeOneEquiv γ x) := by
  let α' := extendOneForm x (SmoothForm.degreeOneEquiv α x)
  let β' := extendOneForm x (SmoothForm.degreeOneEquiv β x)
  let γ' := extendOneForm x (SmoothForm.degreeOneEquiv γ x)
  have h1 : SmoothForm.degreeOneEquiv
      (curvature hB conn (α - α') β γ) x = 0 := by
    let L : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1 :=
      { toFun := fun ξ ↦ curvature hB conn ξ β γ
        map_add' := fun ξ₁ ξ₂ ↦ curvature_add_left hB conn ξ₁ ξ₂ β γ
        map_smul' := fun f ξ ↦ curvature_smul_left hB conn f ξ β γ }
    exact smoothOneForm_cinftyLinear_apply_eq_zero_of_apply_eq_zero L (by simp [α'])
  have h2 : SmoothForm.degreeOneEquiv
      (curvature hB conn α' (β - β') γ) x = 0 := by
    let L : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1 :=
      { toFun := fun ξ ↦ curvature hB conn α' ξ γ
        map_add' := fun ξ₁ ξ₂ ↦ curvature_add_right hB conn α' ξ₁ ξ₂ γ
        map_smul' := fun f ξ ↦ curvature_smul_right hB conn α' f ξ γ }
    exact smoothOneForm_cinftyLinear_apply_eq_zero_of_apply_eq_zero L (by simp [β'])
  have h3 : SmoothForm.degreeOneEquiv
      (curvature hB conn α' β' (γ - γ')) x = 0 := by
    let L : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1 :=
      { toFun := fun ξ ↦ curvature hB conn α' β' ξ
        map_add' := fun ξ₁ ξ₂ ↦ curvature_add_section hB conn α' β' ξ₁ ξ₂
        map_smul' := fun f ξ ↦ curvature_smul_section hB conn α' β' f ξ }
    exact smoothOneForm_cinftyLinear_apply_eq_zero_of_apply_eq_zero L (by simp [γ'])
  have hd1 : SmoothForm.degreeOneEquiv (curvature hB conn α β γ) x =
      SmoothForm.degreeOneEquiv (curvature hB conn α' β γ) x := by
    have : curvature hB conn α β γ =
        curvature hB conn (α - α') β γ + curvature hB conn α' β γ := by
      rw [← curvature_add_left, sub_add_cancel]
    rw [this, map_add, ContMDiffSection.coe_add, Pi.add_apply, h1, zero_add]
  have hd2 : SmoothForm.degreeOneEquiv (curvature hB conn α' β γ) x =
      SmoothForm.degreeOneEquiv (curvature hB conn α' β' γ) x := by
    have : curvature hB conn α' β γ =
        curvature hB conn α' (β - β') γ + curvature hB conn α' β' γ := by
      rw [← curvature_add_right, sub_add_cancel]
    rw [this, map_add, ContMDiffSection.coe_add, Pi.add_apply, h2, zero_add]
  have hd3 : SmoothForm.degreeOneEquiv (curvature hB conn α' β' γ) x =
      SmoothForm.degreeOneEquiv (curvature hB conn α' β' γ') x := by
    have : curvature hB conn α' β' γ =
        curvature hB conn α' β' (γ - γ') + curvature hB conn α' β' γ' := by
      rw [← curvature_add_section, sub_add_cancel]
    rw [this, map_add, ContMDiffSection.coe_add, Pi.add_apply, h3, zero_add]
  exact hd1.trans (hd2.trans hd3)

/-- Additivity of `curvatureAt` in the first cotangent argument. -/
theorem curvatureAt_add_left (hB : B.IsPoissonBracket) (conn : ContravariantConnection hB)
    (x : M) (u₁ u₂ v w : TangentSpace I x →L[ℝ] ℝ) :
    curvatureAt hB conn x (u₁ + u₂) v w =
      curvatureAt hB conn x u₁ v w + curvatureAt hB conn x u₂ v w := by
  calc curvatureAt hB conn x (u₁ + u₂) v w
      = SmoothForm.degreeOneEquiv
          (curvature hB conn (extendOneForm x (u₁ + u₂)) (extendOneForm x v)
            (extendOneForm x w)) x := rfl
    _ = SmoothForm.degreeOneEquiv
          (curvature hB conn (extendOneForm x u₁ + extendOneForm x u₂) (extendOneForm x v)
            (extendOneForm x w)) x := by
        rw [curvature_apply_eq_curvatureAt, curvature_apply_eq_curvatureAt]; simp
    _ = curvatureAt hB conn x u₁ v w + curvatureAt hB conn x u₂ v w := by
        rw [curvature_add_left, map_add, ContMDiffSection.coe_add, Pi.add_apply]
        rfl

/-- Real scalar homogeneity of `curvatureAt` in the first cotangent argument. -/
theorem curvatureAt_smul_left (hB : B.IsPoissonBracket) (conn : ContravariantConnection hB)
    (x : M) (c : ℝ) (u v w : TangentSpace I x →L[ℝ] ℝ) :
    curvatureAt hB conn x (c • u) v w = c • curvatureAt hB conn x u v w := by
  calc curvatureAt hB conn x (c • u) v w
      = SmoothForm.degreeOneEquiv
          (curvature hB conn (extendOneForm x (c • u)) (extendOneForm x v)
            (extendOneForm x w)) x := rfl
    _ = SmoothForm.degreeOneEquiv
          (curvature hB conn ((algebraMap ℝ C^∞⟮I, M; ℝ⟯ c) • extendOneForm x u)
            (extendOneForm x v) (extendOneForm x w)) x := by
        rw [curvature_apply_eq_curvatureAt, curvature_apply_eq_curvatureAt]
        simp
    _ = c • curvatureAt hB conn x u v w := by
        rw [curvature_smul_left, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
          ContMDiffSection.smul_apply]
        rfl

/-- Additivity of `curvatureAt` in the second cotangent argument. -/
theorem curvatureAt_add_right (hB : B.IsPoissonBracket) (conn : ContravariantConnection hB)
    (x : M) (u v₁ v₂ w : TangentSpace I x →L[ℝ] ℝ) :
    curvatureAt hB conn x u (v₁ + v₂) w =
      curvatureAt hB conn x u v₁ w + curvatureAt hB conn x u v₂ w := by
  calc curvatureAt hB conn x u (v₁ + v₂) w
      = SmoothForm.degreeOneEquiv
          (curvature hB conn (extendOneForm x u) (extendOneForm x (v₁ + v₂))
            (extendOneForm x w)) x := rfl
    _ = SmoothForm.degreeOneEquiv
          (curvature hB conn (extendOneForm x u) (extendOneForm x v₁ + extendOneForm x v₂)
            (extendOneForm x w)) x := by
        rw [curvature_apply_eq_curvatureAt, curvature_apply_eq_curvatureAt]; simp
    _ = curvatureAt hB conn x u v₁ w + curvatureAt hB conn x u v₂ w := by
        rw [curvature_add_right, map_add, ContMDiffSection.coe_add, Pi.add_apply]
        rfl

/-- Real scalar homogeneity of `curvatureAt` in the second cotangent argument. -/
theorem curvatureAt_smul_right (hB : B.IsPoissonBracket) (conn : ContravariantConnection hB)
    (x : M) (u : TangentSpace I x →L[ℝ] ℝ) (c : ℝ) (v w : TangentSpace I x →L[ℝ] ℝ) :
    curvatureAt hB conn x u (c • v) w = c • curvatureAt hB conn x u v w := by
  calc curvatureAt hB conn x u (c • v) w
      = SmoothForm.degreeOneEquiv
          (curvature hB conn (extendOneForm x u) (extendOneForm x (c • v))
            (extendOneForm x w)) x := rfl
    _ = SmoothForm.degreeOneEquiv
          (curvature hB conn (extendOneForm x u)
            ((algebraMap ℝ C^∞⟮I, M; ℝ⟯ c) • extendOneForm x v) (extendOneForm x w)) x := by
        rw [curvature_apply_eq_curvatureAt, curvature_apply_eq_curvatureAt]
        simp
    _ = c • curvatureAt hB conn x u v w := by
        rw [curvature_smul_right, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
          ContMDiffSection.smul_apply]
        rfl

/-- Additivity of `curvatureAt` in the third cotangent argument. -/
theorem curvatureAt_add_section (hB : B.IsPoissonBracket) (conn : ContravariantConnection hB)
    (x : M) (u v w₁ w₂ : TangentSpace I x →L[ℝ] ℝ) :
    curvatureAt hB conn x u v (w₁ + w₂) =
      curvatureAt hB conn x u v w₁ + curvatureAt hB conn x u v w₂ := by
  calc curvatureAt hB conn x u v (w₁ + w₂)
      = SmoothForm.degreeOneEquiv
          (curvature hB conn (extendOneForm x u) (extendOneForm x v)
            (extendOneForm x (w₁ + w₂))) x := rfl
    _ = SmoothForm.degreeOneEquiv
          (curvature hB conn (extendOneForm x u) (extendOneForm x v)
            (extendOneForm x w₁ + extendOneForm x w₂)) x := by
        rw [curvature_apply_eq_curvatureAt, curvature_apply_eq_curvatureAt]; simp
    _ = curvatureAt hB conn x u v w₁ + curvatureAt hB conn x u v w₂ := by
        rw [curvature_add_section, map_add, ContMDiffSection.coe_add, Pi.add_apply]
        rfl

/-- Real scalar homogeneity of `curvatureAt` in the third cotangent argument. -/
theorem curvatureAt_smul_section (hB : B.IsPoissonBracket) (conn : ContravariantConnection hB)
    (x : M) (u v : TangentSpace I x →L[ℝ] ℝ) (c : ℝ) (w : TangentSpace I x →L[ℝ] ℝ) :
    curvatureAt hB conn x u v (c • w) = c • curvatureAt hB conn x u v w := by
  calc curvatureAt hB conn x u v (c • w)
      = SmoothForm.degreeOneEquiv
          (curvature hB conn (extendOneForm x u) (extendOneForm x v)
            (extendOneForm x (c • w))) x := rfl
    _ = SmoothForm.degreeOneEquiv
          (curvature hB conn (extendOneForm x u) (extendOneForm x v)
            ((algebraMap ℝ C^∞⟮I, M; ℝ⟯ c) • extendOneForm x w)) x := by
        rw [curvature_apply_eq_curvatureAt, curvature_apply_eq_curvatureAt]
        simp
    _ = c • curvatureAt hB conn x u v w := by
        rw [curvature_smul_section, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
          ContMDiffSection.smul_apply]
        rfl

/-- Skew-symmetry `R_x(u, v) w = -R_x(v, u) w` of `curvatureAt`. -/
theorem curvatureAt_swap (hB : B.IsPoissonBracket) (conn : ContravariantConnection hB)
    (x : M) (u v w : TangentSpace I x →L[ℝ] ℝ) :
    curvatureAt hB conn x u v w = -curvatureAt hB conn x v u w := by
  rw [curvatureAt, curvatureAt, curvature_swap, map_neg, ContMDiffSection.coe_neg, Pi.neg_apply]

/-- Alternation `R_x(u, u) w = 0` of `curvatureAt`. -/
@[simp]
theorem curvatureAt_self (hB : B.IsPoissonBracket) (conn : ContravariantConnection hB)
    (x : M) (u w : TangentSpace I x →L[ℝ] ℝ) :
    curvatureAt hB conn x u u w = 0 := by
  rw [curvatureAt, curvature_self, map_zero, ContMDiffSection.coe_zero, Pi.zero_apply]

/-- Pointwise field endomorphism `J_x : T^*_x M →ₗ[ℝ] T^*_x M` defined by
`g_x(J_x α, β) = Π_x(α, β)`. -/
def fieldEndomorphism (hB : B.IsPoissonBracket) (g : CotangentNondegenerateMetric I M) (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) where
  toFun α := g.sharp x
    { toFun := fun β ↦ hB.bivectorAt x α β
      map_add' := fun β₁ β₂ ↦ map_add _ _ _
      map_smul' := fun c β ↦ map_smul _ _ _ }
  map_add' α₁ α₂ := by
    rw [← map_add (g.sharp x)]
    congr 1
    ext β
    simp [map_add]
  map_smul' c α := by
    rw [← map_smul (g.sharp x)]
    congr 1
    ext β
    simp [map_smul]

/-- Defining pairing identity `g_x(J_x α, β) = Π_x(α, β)`. -/
@[simp]
theorem cometric_fieldEndomorphism_left (hB : B.IsPoissonBracket)
    (g : CotangentNondegenerateMetric I M) (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    g x (fieldEndomorphism hB g x α) β = hB.bivectorAt x α β :=
  g.apply_sharp_apply x _ β

/-- Skew-adjointness identity `g_x(α, J_x β) = -Π_x(α, β)` of `fieldEndomorphism`. -/
@[simp]
theorem cometric_fieldEndomorphism_right (hB : B.IsPoissonBracket)
    (g : CotangentNondegenerateMetric I M) (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    g x α (fieldEndomorphism hB g x β) = -hB.bivectorAt x α β := by
  rw [g.apply_comm, cometric_fieldEndomorphism_left, hB.bivectorAt_skew]

/-- Pairing `g_x(J_x(df_x), α)` equals `-(♯_Π(α)(f))(x)`. -/
theorem cometric_fieldEndomorphism_mvfderiv (hB : B.IsPoissonBracket)
    (g : CotangentNondegenerateMetric I M) (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    g x (fieldEndomorphism hB g x (mvfderiv I f x)) α = -mvfderiv I f x (hB.sharpAt x α) := by
  rw [cometric_fieldEndomorphism_left, hB.bivectorAt_skew, hB.bivectorAt_apply,
    mvfderiv_apply_eq_mfderiv_apply]

private lemma contMDiff_fieldEndomorphismForm_pairing (hB : B.IsPoissonBracket)
    (α : SmoothForm I M ℝ 1) :
    ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] ℝ)
        (E := fun y : M ↦ (TangentSpace I y →L[ℝ] ℝ) →L[ℝ] ℝ) x
        { toFun := fun β ↦ hB.bivectorAt x (SmoothForm.degreeOneEquiv α x) β
          map_add' := fun _ _ ↦ map_add _ _ _
          map_smul' := fun _ _ ↦ map_smul _ _ _ }) := by
  intro z
  rw [contMDiffAt_section_iff]
  let eT := trivializationAt E (TangentSpace I : M → Type _) z
  let eC := trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) z
  let eR := trivializationAt ℝ (Bundle.Trivial M ℝ) z
  have hS := hB.contMDiff_sharpAt z
  have hα := (SmoothForm.degreeOneEquiv α).contMDiff z
  rw [contMDiffAt_section_iff] at hS hα
  have hcomp := (hα.clm_comp hS).neg
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [eT.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) z)] with y hy
  have hyc : y ∈ eC.baseSet := ⟨hy, Set.mem_univ y⟩
  ext β
  change ContinuousLinearMap.inCoordinates (E →L[ℝ] ℝ)
      (fun w : M ↦ TangentSpace I w →L[ℝ] ℝ) ℝ (fun _ : M ↦ ℝ) z y z y _ β =
    -(((eC ⟨y, SmoothForm.degreeOneEquiv α y⟩).2)
      (ContinuousLinearMap.inCoordinates (E →L[ℝ] ℝ)
        (fun w : M ↦ TangentSpace I w →L[ℝ] ℝ) E (TangentSpace I : M → Type _) z y z y
        (hB.sharpAt y) β))
  rw [ContinuousLinearMap.inCoordinates_eq hyc (Set.mem_univ y),
    ContinuousLinearMap.inCoordinates_eq hyc hy,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have heR : (eR.continuousLinearEquivAt ℝ y (Set.mem_univ y)) =
      ContinuousLinearEquiv.refl ℝ ℝ := by
    ext; simp [eR, Trivial.fiberBundle_trivializationAt']
  rw [heR]
  change (hB.bivectorAt y (SmoothForm.degreeOneEquiv α y))
      ((eC.continuousLinearEquivAt ℝ y hyc).symm β) =
    -(((eC ⟨y, SmoothForm.degreeOneEquiv α y⟩).2)
      ((eT.continuousLinearEquivAt ℝ y hy)
        ((hB.sharpAt y) ((eC.continuousLinearEquivAt ℝ y hyc).symm β))))
  rw [hB.bivectorAt_skew, hB.bivectorAt_apply]
  have heC_symm : ((eC.continuousLinearEquivAt ℝ y hyc).symm β) = eC.symmL ℝ y β := by
    rw [eC.symmL_apply (R := ℝ) hyc]
    rfl
  have heC_app : (eC ⟨y, SmoothForm.degreeOneEquiv α y⟩).2 =
      eC.continuousLinearMapAt ℝ y (SmoothForm.degreeOneEquiv α y) := by
    rw [Trivialization.continuousLinearMapAt_apply ℝ eC y, Trivialization.linearMapAt_apply]
    simp only [hyc, ↓reduceIte]
  have heT_app : (eT.continuousLinearEquivAt ℝ y hy)
      ((hB.sharpAt y) (eC.symmL ℝ y β)) =
      eT.continuousLinearMapAt ℝ y ((hB.sharpAt y) (eC.symmL ℝ y β)) := by
    rw [Trivialization.continuousLinearMapAt_apply ℝ eT y, Trivialization.linearMapAt_apply]
    simp only [hy, ↓reduceIte]
    rfl
  rw [heC_symm, heC_app, heT_app]
  have hpair_triv : (eC.continuousLinearMapAt ℝ y (SmoothForm.degreeOneEquiv α y))
      (eT.continuousLinearMapAt ℝ y ((hB.sharpAt y) (eC.symmL ℝ y β))) =
      (SmoothForm.degreeOneEquiv α y) ((hB.sharpAt y) (eC.symmL ℝ y β)) := by
    rw [Trivialization.continuousLinearMapAt_apply ℝ eC y, Trivialization.linearMapAt_apply]
    simp only [hyc, ↓reduceIte]
    change (eR.linearMapAt ℝ y) ((SmoothForm.degreeOneEquiv α y)
      (eT.symmL ℝ y (eT.continuousLinearMapAt ℝ y ((hB.sharpAt y) (eC.symmL ℝ y β))))) = _
    rw [eT.symmL_continuousLinearMapAt hy]
    simp [eR, Trivial.fiberBundle_trivializationAt']
  exact congrArg Neg.neg hpair_triv.symm

/-- Smooth bundle action `J : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1` of the
field endomorphism `J`. -/
def fieldEndomorphismForm (hB : B.IsPoissonBracket) (g : CotangentNondegenerateMetric I M) :
    SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1 where
  toFun α := SmoothForm.degreeOneEquiv.symm
    (⟨fun x ↦ fieldEndomorphism hB g x (SmoothForm.degreeOneEquiv α x),
      g.contMDiff_sharp (contMDiff_fieldEndomorphismForm_pairing hB α)⟩ :
      Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯)
  map_add' α₁ α₂ := by
    rw [← map_add SmoothForm.degreeOneEquiv.symm]
    congr 1
    refine ContMDiffSection.ext fun x ↦ ?_
    rw [ContMDiffSection.coe_add, Pi.add_apply]
    change fieldEndomorphism hB g x (SmoothForm.degreeOneEquiv (α₁ + α₂) x) =
      fieldEndomorphism hB g x (SmoothForm.degreeOneEquiv α₁ x) +
        fieldEndomorphism hB g x (SmoothForm.degreeOneEquiv α₂ x)
    rw [map_add, ContMDiffSection.coe_add, Pi.add_apply, map_add]
  map_smul' f α := by
    rw [← SmoothForm.degreeOneEquiv_symm_smul_contMDiffMap]
    congr 1
    refine ContMDiffSection.ext fun x ↦ ?_
    rw [RingHom.id_apply, ContMDiffSection.smul_apply]
    change fieldEndomorphism hB g x (SmoothForm.degreeOneEquiv (f • α) x) =
      f x • fieldEndomorphism hB g x (SmoothForm.degreeOneEquiv α x)
    rw [SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply, map_smul]

/-- Pointwise evaluation formula for `fieldEndomorphismForm`. -/
@[simp, grind =]
theorem fieldEndomorphismForm_apply (hB : B.IsPoissonBracket)
    (g : CotangentNondegenerateMetric I M) (α : SmoothForm I M ℝ 1) (x : M) :
    SmoothForm.degreeOneEquiv (fieldEndomorphismForm hB g α) x =
      fieldEndomorphism hB g x (SmoothForm.degreeOneEquiv α x) := by
  dsimp only [fieldEndomorphismForm, LinearMap.coe_mk, AddHom.coe_mk]
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Global cometric pairing identity `g(J α, β) = Π(α, β)`. -/
@[simp]
theorem eval_fieldEndomorphismForm_left (hB : B.IsPoissonBracket)
    (g : CotangentNondegenerateMetric I M) (α β : SmoothForm I M ℝ 1) :
    g.eval (fieldEndomorphismForm hB g α) β = hB.oneFormPairing α β :=
  ContMDiffMap.ext fun x ↦ by
    rw [CotangentNondegenerateMetric.eval_apply, fieldEndomorphismForm_apply,
      cometric_fieldEndomorphism_left, hB.oneFormPairing_eq_bivectorAt]

/-- Global cometric skew-adjointness `g(α, J β) = -Π(α, β)`. -/
@[simp]
theorem eval_fieldEndomorphismForm_right (hB : B.IsPoissonBracket)
    (g : CotangentNondegenerateMetric I M) (α β : SmoothForm I M ℝ 1) :
    g.eval α (fieldEndomorphismForm hB g β) = -hB.oneFormPairing α β := by
  rw [g.eval_comm, eval_fieldEndomorphismForm_left, hB.oneFormPairing_skew]

/-- Relation `g(J df, α) = -♯_Π(α)(f)` for smooth functions `f`. -/
theorem eval_fieldEndomorphismForm_mextDeriv (hB : B.IsPoissonBracket)
    (g : CotangentNondegenerateMetric I M) (f : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ 1) :
    g.eval (fieldEndomorphismForm hB g (mextDerivₗ I 0 (SmoothForm.ofFunction f))) α =
      -anchorDeriv hB α f := by
  rw [eval_fieldEndomorphismForm_left, hB.oneFormPairing_skew, anchorDeriv_eq_oneFormPairing]

/-- Metric compatibility `♯_Π(α)(g(β, γ)) = g(D_α β, γ) + g(β, D_α γ)` of a contravariant
connection with respect to a cometric `g`. -/
@[expose]
def IsMetricCompatible (hB : B.IsPoissonBracket) (g : CotangentNondegenerateMetric I M)
    (conn : ContravariantConnection hB) : Prop :=
  ∀ α β γ : SmoothForm I M ℝ 1,
    anchorDeriv hB α (g.eval β γ) =
      g.eval (covDeriv conn α β) γ + g.eval β (covDeriv conn α γ)

/-- A contravariant connection `conn` is the contravariant Levi-Civita connection of `(B, g)`
if it is both torsion-free and metric-compatible. -/
@[expose]
def IsLeviCivita (hB : B.IsPoissonBracket) (g : CotangentNondegenerateMetric I M)
    (conn : ContravariantConnection hB) : Prop :=
  IsTorsionFree hB conn ∧ IsMetricCompatible hB g conn

/-- **Contravariant Koszul formula** (Equation `(2.3)` / `\label{e25}`):
for any contravariant Levi-Civita connection `D` of `(B, g)`,
`2 g(D_α β, γ) = ♯_Π(α) g(β, γ) + ♯_Π(β) g(α, γ) - ♯_Π(γ) g(α, β) + g([α, β]_Π, γ)
- g([β, γ]_Π, α) + g([γ, α]_Π, β)`. -/
theorem IsLeviCivita.koszul_formula {hB : B.IsPoissonBracket}
    {g : CotangentNondegenerateMetric I M} {conn : ContravariantConnection hB}
    (hlc : IsLeviCivita hB g conn) (α β γ : SmoothForm I M ℝ 1) :
    (2 : ℝ) • g.eval (covDeriv conn α β) γ =
      anchorDeriv hB α (g.eval β γ) + anchorDeriv hB β (g.eval α γ) -
        anchorDeriv hB γ (g.eval α β) +
      g.eval (hB.oneFormKoszulBracket α β) γ -
      g.eval (hB.oneFormKoszulBracket β γ) α +
      g.eval (hB.oneFormKoszulBracket γ α) β := by
  obtain ⟨ht, hm⟩ := hlc
  have h1 := hm α β γ
  have h2 := hm β α γ
  have h3 := hm γ α β
  have ht1 : g.eval (covDeriv conn α β - covDeriv conn β α) γ =
      g.eval (hB.oneFormKoszulBracket α β) γ := by rw [ht.sub_eq_koszul]
  have ht2 : g.eval (covDeriv conn β γ - covDeriv conn γ β) α =
      g.eval (hB.oneFormKoszulBracket β γ) α := by rw [ht.sub_eq_koszul]
  have ht3 : g.eval (covDeriv conn γ α - covDeriv conn α γ) β =
      g.eval (hB.oneFormKoszulBracket γ α) β := by rw [ht.sub_eq_koszul]
  have hev_sub (u v w : SmoothForm I M ℝ 1) :
      g.eval (u - v) w = g.eval u w - g.eval v w := by
    ext x; simp [map_sub]
  rw [hev_sub] at ht1 ht2 ht3
  have hs1 : g.eval β (covDeriv conn γ α) = g.eval (covDeriv conn γ α) β := g.eval_comm _ _
  have hs2 : g.eval α (covDeriv conn β γ) = g.eval (covDeriv conn β γ) α := g.eval_comm _ _
  have hs3 : g.eval γ (covDeriv conn α β) = g.eval (covDeriv conn α β) γ := g.eval_comm _ _
  have hs4 : g.eval α (covDeriv conn γ β) = g.eval (covDeriv conn γ β) α := g.eval_comm _ _
  have hs5 : g.eval β (covDeriv conn α γ) = g.eval (covDeriv conn α γ) β := g.eval_comm _ _
  ext x
  have h1x := congrArg (· x) h1
  have h2x := congrArg (· x) h2
  have h3x := congrArg (· x) h3
  have ht1x := congrArg (· x) ht1
  have ht2x := congrArg (· x) ht2
  have ht3x := congrArg (· x) ht3
  have hs1x := congrArg (· x) hs1
  have hs2x := congrArg (· x) hs2
  have hs3x := congrArg (· x) hs3
  have hs4x := congrArg (· x) hs4
  have hs5x := congrArg (· x) hs5
  simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at *
  linarith

/-- **Uniqueness of the contravariant Levi-Civita connection**: two contravariant Levi-Civita
connections for `(B, g)` are equal. -/
theorem IsLeviCivita.unique {hB : B.IsPoissonBracket}
    {g : CotangentNondegenerateMetric I M} {conn₁ conn₂ : ContravariantConnection hB}
    (hlc₁ : IsLeviCivita hB g conn₁) (hlc₂ : IsLeviCivita hB g conn₂) :
    conn₁ = conn₂ := by
  ext a s x
  let α := SmoothForm.degreeOneEquiv.symm a
  let β := SmoothForm.degreeOneEquiv.symm s
  have h_eq : ∀ γ : SmoothForm I M ℝ 1,
      g.eval (covDeriv conn₁ α β) γ = g.eval (covDeriv conn₂ α β) γ := by
    intro γ
    have hk := (hlc₁.koszul_formula α β γ).trans (hlc₂.koszul_formula α β γ).symm
    ext y
    have hky := congrArg (· y) hk
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul] at hky
    linarith
  have h_nondeg : SmoothForm.degreeOneEquiv (covDeriv conn₁ α β) x =
      SmoothForm.degreeOneEquiv (covDeriv conn₂ α β) x := by
    refine sub_eq_zero.mp ((g.nondegenerate x).1 _ fun v ↦ ?_)
    rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply, sub_eq_zero]
    have hγ := congrArg (· x) (h_eq (extendOneForm x v))
    simpa [CotangentNondegenerateMetric.eval_apply, extendOneForm_apply_self] using hγ
  have happ : ((conn₁.nabla a) s) x = ((conn₂.nabla a) s) x := by
    simpa [covDeriv, α, β] using h_nondeg
  exact DFunLike.congr_fun happ _

end ContravariantCalculus

end Papers.arxiv_2201_13134

end
