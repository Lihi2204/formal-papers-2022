module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marián Fecko, "Galilean and Carrollian
   Hodge star operators", arXiv:2206.09788 (v1), https://arxiv.org/abs/2206.09788, DOI:
   https://doi.org/10.1016/S0034-4877(24)00007-7. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2206_09788.ElectrodynamicsTables
public import Papers.arxiv_2206_09788.FlatSpacetimeInvariance
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Galilean and Carrollian Electrodynamics in `(1 + 3)` Dimensions

Formalization of Section 4 (, equations
`\eqref{d*F=0Mina}`–`\eqref{d*F=0}`) of Fecko (2024):
1. Action of `*_M`, `*_G`, and `*_C` on the electromagnetic `2`-form
   `F = e⁰ ∧ (E · dr) - B · dS` (`\eqref{F2formelmagMink}`,
   `\eqref{MinstaronF}`–`\eqref{CarstaronF}`), using the genuine Hodge star operators
   `flatMinkowskiHodgeStar 3`, `flatGalilean4.hodgeStar`, and `flatCarrollian4.hodgeStar`.
2. Flat `(1 + 3)`-spacetime Maxwell systems `(dF = 0, d(*F) = 0)` vs 3D vector calculus
   (`\eqref{d*F=0Mina}`–`\eqref{nomonopoleall3}`) for Minkowski, Galilean, and Carrollian stars.
3. Poincaré, Galilei, and Carroll symmetry invariance, explicit Galilei/Carroll boost field
   transformations for `(E, B)`, and smooth non-vacuous separating solution witnesses.
-/

public section

noncomputable section

open Bundle Module Set TauCeti
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2206_09788

/-! ### 4. Electromagnetic 2-Form `F` and Hodge Star Action (`*_M`, `*_G`, `*_C`) -/

section EMFieldPointwise

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The electromagnetic field `2`-form `F = e⁰ ∧ (E · dr) - B · dS` (`\eqref{F2formelmagMink}`). -/
def emFieldTwoFormAt (e : Basis (Fin 4) ℝ V) (E_vec B_vec : Fin 3 → ℝ) : V [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (vecDotDr e E_vec) -
    vecDotDS e B_vec

theorem emFieldTwoFormAt_def (e : Basis (Fin 4) ℝ V) (E_vec B_vec : Fin 3 → ℝ) :
    emFieldTwoFormAt e E_vec B_vec =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (vecDotDr e E_vec) -
        vecDotDS e B_vec :=
  emFieldTwoFormAt.eq_def e E_vec B_vec

/-- `\eqref{MinstaronF}`: `*_M(dt ∧ E · dr - B · dS) = dt ∧ (-B) · dr - E · dS`. -/
theorem minkowskiHodgeStarAt_emFieldTwoFormAt (e : Basis (Fin 4) ℝ V) (E_vec B_vec : Fin 3 → ℝ) :
    minkowskiHodgeStarAt e (by decide : 2 + 2 = 4) (emFieldTwoFormAt e E_vec B_vec) =
      emFieldTwoFormAt e (-B_vec) E_vec := by
  rw [show emFieldTwoFormAt e E_vec B_vec =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (vecDotDr e E_vec) +
        vecDotDS e (-B_vec) by rw [emFieldTwoFormAt_def, vecDotDS_neg, sub_eq_add_neg],
    minkowskiHodgeStarAt_deg2, emFieldTwoFormAt_def]

end EMFieldPointwise

section EMFieldGalileiCarroll

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] {o : Manifold.Orientation I M (Fin 4)}

/-- `\eqref{GalstaronF}`: `*_G(dt ∧ E · dr - B · dS) = dt ∧ (-B) · dr`. -/
theorem galileanHodgeStar_emFieldTwoFormAt (G : GalileanManifold I M o) {x : M}
    {e : Basis (Fin 4) ℝ (TangentSpace I x)} (he : IsGalileanAdaptedBasisAt G.xi G.h o x e)
    (F : SmoothForm I M ℝ 2) (E_vec B_vec : Fin 3 → ℝ)
    (hF : F.1 x = emFieldTwoFormAt e E_vec B_vec) :
    (G.hodgeStar (by decide : 2 + 2 = 4) F).1 x =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (vecDotDr e (-B_vec)) := by
  apply galileanHodgeStar_deg2 G he F E_vec (-B_vec)
  rw [hF, emFieldTwoFormAt_def, vecDotDS_neg, sub_eq_add_neg]

/-- `\eqref{CarstaronF}`: `*_C(dt ∧ E · dr - B · dS) = -E · dS`. -/
theorem carrollianHodgeStar_emFieldTwoFormAt (C : CarrollianManifold I M o) {x : M}
    {e : Basis (Fin 4) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) (F : SmoothForm I M ℝ 2)
    (E_vec B_vec : Fin 3 → ℝ) (hF : F.1 x = emFieldTwoFormAt e E_vec B_vec) :
    (C.hodgeStar (by decide : 2 + 2 = 4) F).1 x = -vecDotDS e E_vec := by
  apply carrollianHodgeStar_deg2 C he F E_vec (-B_vec)
  rw [hF, emFieldTwoFormAt_def, vecDotDS_neg, sub_eq_add_neg]

end EMFieldGalileiCarroll

/-! ### 5. Flat `(1 + 3)`-Spacetime Maxwell Equations vs 3D Vector Calculus -/

section FlatMaxwell3Plus1

private abbrev Spacetime4 := EuclideanSpace ℝ (Fin 4)

/-- The standard Cartesian coordinate basis `(e₀, e₁, e₂, e₃) = (∂_t, ∂_x, ∂_y, ∂_z)` of
`EuclideanSpace ℝ (Fin 4)` (`\eqref{adaptedcoordframe}`). -/
def spacetimeBasis4 : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

theorem spacetimeBasis4_apply (a : Fin 4) : spacetimeBasis4 a = EuclideanSpace.single a 1 := by
  simp [spacetimeBasis4, EuclideanSpace.basisFun_apply]

private def spacetimeBasis4At (x : Spacetime4) :
    Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Spacetime4) x) := spacetimeBasis4

/-- Spatial divergence `div F = ∂_x F_x + ∂_y F_y + ∂_z F_z` of a time-dependent 3-vector field on
`EuclideanSpace ℝ (Fin 4)`. -/
def spatialDiv3 (F_vec : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y ↦ F_vec y i) x (EuclideanSpace.single (Fin.succ i) 1)

theorem spatialDiv3_def (F_vec : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : spatialDiv3 F_vec x =
      ∑ i : Fin 3, fderiv ℝ (fun y ↦ F_vec y i) x (EuclideanSpace.single (Fin.succ i) 1) :=
  spatialDiv3.eq_def F_vec x

/-- Spatial curl `curl F = (∂_y F_z - ∂_z F_y, ∂_z F_x - ∂_x F_z, ∂_x F_y - ∂_y F_x)` of a
time-dependent 3-vector field on `EuclideanSpace ℝ (Fin 4)`. -/
def spatialCurl3 (F_vec : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : Fin 3 → ℝ
  | 0 => fderiv ℝ (fun y ↦ F_vec y 2) x (EuclideanSpace.single 2 1) -
           fderiv ℝ (fun y ↦ F_vec y 1) x (EuclideanSpace.single 3 1)
  | 1 => fderiv ℝ (fun y ↦ F_vec y 0) x (EuclideanSpace.single 3 1) -
           fderiv ℝ (fun y ↦ F_vec y 2) x (EuclideanSpace.single 1 1)
  | 2 => fderiv ℝ (fun y ↦ F_vec y 1) x (EuclideanSpace.single 1 1) -
           fderiv ℝ (fun y ↦ F_vec y 0) x (EuclideanSpace.single 2 1)

/-- Temporal partial derivative `∂_t F` of a time-dependent 3-vector field on
`EuclideanSpace ℝ (Fin 4)`. -/
def temporalDeriv3 (F_vec : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) : ℝ :=
  fderiv ℝ (fun y ↦ F_vec y i) x (EuclideanSpace.single 0 1)

theorem temporalDeriv3_def (F_vec : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    temporalDeriv3 F_vec x i = fderiv ℝ (fun y ↦ F_vec y i) x (EuclideanSpace.single 0 1) :=
  temporalDeriv3.eq_def F_vec x i

@[simp] theorem spatialDiv3_zero (x : EuclideanSpace ℝ (Fin 4)) :
    spatialDiv3 (0 : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ) x = 0 := by simp [spatialDiv3_def]

@[simp] theorem spatialCurl3_zero (x : EuclideanSpace ℝ (Fin 4)) :
    spatialCurl3 (0 : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ) x = 0 := by
  ext i; fin_cases i <;> simp [spatialCurl3]

@[simp] theorem temporalDeriv3_zero (x : EuclideanSpace ℝ (Fin 4)) :
    temporalDeriv3 (0 : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ) x = 0 := by
  ext i; simp [temporalDeriv3_def]

theorem spatialCurl3_neg {F_vec : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ}
    (hF : ContDiff ℝ ∞ F_vec) (x : EuclideanSpace ℝ (Fin 4)) :
    spatialCurl3 (-F_vec) x = -spatialCurl3 F_vec x := by
  have hd (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ F_vec y i) x :=
    ((contDiff_pi.mp hF i).differentiable (by simp)) x
  have hneg (i : Fin 3) : fderiv ℝ (fun y ↦ -F_vec y i) x = -fderiv ℝ (fun y ↦ F_vec y i) x :=
    (hd i).hasFDerivAt.neg.fderiv
  ext i; fin_cases i <;> simp only [spatialCurl3, Pi.neg_apply, hneg, neg_apply] <;> ring

private def smoothModelSmulConst {k : ℕ} (g : Spacetime4 → ℝ) (hg : ContDiff ℝ ∞ g)
    (α0 : Spacetime4 [⋀^Fin k]→L[ℝ] ℝ) : SmoothForm 𝓘(ℝ, Spacetime4) Spacetime4 ℝ k :=
  ⟨fun y ↦ g y • α0, (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mpr fun x v ↦
    ((hg.mul contDiff_const).contMDiff.contMDiffAt :
      ContMDiffAt 𝓘(ℝ, Spacetime4) 𝓘(ℝ, ℝ) ∞ (fun y ↦ g y * α0 v) x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        let e₀ := trivializationAt Spacetime4 (TangentSpace 𝓘(ℝ, Spacetime4)) x
        have hy : y ∈ e₀.baseSet := by simp [e₀, chartAt_self_eq]
        have hv : (⇑(e₀.symmL ℝ y) ∘ v) = v := funext fun i ↦ by
          have hproj : (e₀ ⟨y, v i⟩).2 = v i := by
            rw [TangentBundle.trivializationAt_apply]
            simp [chartAt_self_eq, fderivWithin_id (uniqueDiffWithinAt_univ (𝕜 := ℝ)), id_eq]
          simp only [Function.comp_apply, Trivialization.symmL_apply, hy]
          rw [← hproj, e₀.symm_apply_apply_mk (by simpa using hy : y ∈ e₀.baseSet) (v i)]
          exact hproj.symm
        dsimp only; rw [hv]; rfl)).mem_smoothBundleForms⟩

private def eBasisCovector4 (a b : Fin 4) : Spacetime4 [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.wedgeCovector (continuousDualBasis spacetimeBasis4 a)
    (oneFormOfCovector (continuousDualBasis spacetimeBasis4 b))

private lemma emFieldTwoFormAt_expand (E_vec B_vec : Fin 3 → ℝ) :
    emFieldTwoFormAt spacetimeBasis4 E_vec B_vec =
      E_vec 0 • eBasisCovector4 0 1 + E_vec 1 • eBasisCovector4 0 2 +
      E_vec 2 • eBasisCovector4 0 3 - B_vec 0 • eBasisCovector4 2 3 -
      B_vec 1 • eBasisCovector4 3 1 - B_vec 2 • eBasisCovector4 1 2 := by
  rw [emFieldTwoFormAt_def, vecDotDr_def, vecDotDS_def]
  simp only [eBasisCovector4, ContinuousAlternatingMap.wedgeCovector_add_right,
    ContinuousAlternatingMap.wedgeCovector_smul_right]; abel

/-- The smooth electromagnetic `2`-form `F = dt ∧ E · dr - B · dS` on flat `(1 + 3)`-dimensional
spacetime `EuclideanSpace ℝ (Fin 4)` (`\eqref{F2formelmagMink}`). -/
def emFieldTwoForm (E_field B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ)
    (hE : ContDiff ℝ ∞ E_field) (hB : ContDiff ℝ ∞ B_field) :
    SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) ℝ 2 :=
  smoothModelSmulConst (fun x ↦ E_field x 0) ((contDiff_pi.mp hE) 0) (eBasisCovector4 0 1) +
    smoothModelSmulConst (fun x ↦ E_field x 1) ((contDiff_pi.mp hE) 1) (eBasisCovector4 0 2) +
    smoothModelSmulConst (fun x ↦ E_field x 2) ((contDiff_pi.mp hE) 2) (eBasisCovector4 0 3) -
    smoothModelSmulConst (fun x ↦ B_field x 0) ((contDiff_pi.mp hB) 0) (eBasisCovector4 2 3) -
    smoothModelSmulConst (fun x ↦ B_field x 1) ((contDiff_pi.mp hB) 1) (eBasisCovector4 3 1) -
    smoothModelSmulConst (fun x ↦ B_field x 2) ((contDiff_pi.mp hB) 2) (eBasisCovector4 1 2)

@[simp] theorem emFieldTwoForm_apply_at (E_field B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ)
    (hE : ContDiff ℝ ∞ E_field) (hB : ContDiff ℝ ∞ B_field) (x : EuclideanSpace ℝ (Fin 4)) :
    (emFieldTwoForm E_field B_field hE hB).1 x =
      emFieldTwoFormAt spacetimeBasis4 (E_field x) (B_field x) := by
  rw [emFieldTwoFormAt_expand (E_field x) (B_field x)]; rfl

private lemma emFieldTwoForm_eq_of_pointwise
    (form2 : SmoothForm 𝓘(ℝ, Spacetime4) Spacetime4 ℝ 2) (E' B' : Spacetime4 → Fin 3 → ℝ)
    (hE' : ContDiff ℝ ∞ E') (hB' : ContDiff ℝ ∞ B')
    (hpt : ∀ x, form2.1 x = emFieldTwoFormAt spacetimeBasis4 (E' x) (B' x)) :
    form2 = emFieldTwoForm E' B' hE' hB' := by
  ext x v; rw [hpt x, emFieldTwoForm_apply_at]

/-- Genuine smooth Minkowski Hodge star on flat `(1 + 3)`-dimensional spacetime
`EuclideanSpace ℝ (Fin 4)`, defined via `flatMinkowskiHodgeStar 3` (`SmoothForm.hodgeRaiseLinear`).
-/
abbrev flatMinkowskiHodgeStar4 {p q : ℕ} (hpq : p + q = 4) :
    SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) ℝ p →ₗ[ℝ]
      SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) ℝ q :=
  flatMinkowskiHodgeStar 3 hpq

/-- `\eqref{MinstaronF}` for smooth `(1 + 3)`-forms:
`*_M(dt ∧ E · dr - B · dS) = dt ∧ (-B) · dr - E · dS`, proved from
`flatMinkowskiHodgeStar 3`. -/
theorem flatMinkowskiHodgeStar_emFieldTwoForm
    (E_field B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ)
    (hE : ContDiff ℝ ∞ E_field) (hB : ContDiff ℝ ∞ B_field) :
    flatMinkowskiHodgeStar 3 (by decide : 2 + 2 = 4)
        (emFieldTwoForm E_field B_field hE hB) =
      emFieldTwoForm (-B_field) E_field hB.neg hE := by
  refine emFieldTwoForm_eq_of_pointwise _ (-B_field) E_field hB.neg hE fun x ↦ ?_
  rw [flatMinkowskiHodgeStar_apply_at, emFieldTwoForm_apply_at]
  exact minkowskiHodgeStarAt_emFieldTwoFormAt (flatBasis 3 x) (E_field x) (B_field x)

/-- Canonical orientation on flat `(1 + 3)`-dimensional spacetime `EuclideanSpace ℝ (Fin 4)`
selected by `dt ∧ dx ∧ dy ∧ dz`. -/
abbrev flatGalileanOrientation4 :
    Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) (Fin 4) :=
  flatOrientation 3

/-- Flat `(1 + 3)`-dimensional Galilei spacetime `(ℝ^{1,3}, dt, δ^{ij}, o)`
(`\eqref{adaptedcoordframe}`). -/
abbrev flatGalilean4 :
    GalileanManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))
      flatGalileanOrientation4 :=
  flatGalileanManifold 3

private lemma flatGalilean4_adaptedBasis (x : Spacetime4) :
    IsGalileanAdaptedBasisAt flatGalilean4.xi flatGalilean4.h
      flatGalileanOrientation4 x (spacetimeBasis4At x) :=
  flatBasis_galileanAdapted 3 x

/-- Flat `(1 + 3)`-dimensional Carroll spacetime `(ℝ^{1,3}, ∂_t, δ_{ij}, o)`
(`\eqref{adaptedcoordframe}`). -/
abbrev flatCarrollian4 :
    CarrollianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))
      flatGalileanOrientation4 :=
  flatCarrollianManifold 3

private lemma flatCarrollian4_adaptedBasis (x : Spacetime4) :
    IsCarrollianAdaptedBasisAt flatCarrollian4.xiTilde flatCarrollian4.hTilde
      flatGalileanOrientation4 x (spacetimeBasis4At x) :=
  flatBasis_carrollianAdapted 3 x

private lemma eBasisCovector4_apply_basis (a b p q : Fin 4) :
    eBasisCovector4 a b ![spacetimeBasis4 p, spacetimeBasis4 q] =
      (if a = p then (1 : ℝ) else 0) * (if b = q then (1 : ℝ) else 0) -
      (if a = q then (1 : ℝ) else 0) * (if b = p then (1 : ℝ) else 0) := by
  rw [eBasisCovector4, ContinuousAlternatingMap.wedgeCovector_apply, Fin.sum_univ_two]
  have hrm0 : (0 : Fin 2).removeNth ![spacetimeBasis4 p, spacetimeBasis4 q] =
      ![spacetimeBasis4 q] := funext fun i ↦ by fin_cases i; rfl
  have hrm1 : (1 : Fin 2).removeNth ![spacetimeBasis4 p, spacetimeBasis4 q] =
      ![spacetimeBasis4 p] := funext fun i ↦ by fin_cases i; rfl
  simp only [Fin.val_zero, pow_zero, smul_eq_mul, one_mul, hrm0, hrm1, Fin.val_one, pow_one,
    neg_one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, oneFormOfCovector_apply,
    continuousDualBasis_apply, Basis.repr_self, Finsupp.single_apply, eq_comm]
  ring

private lemma wedgeCovector_eBasisCovector4_apply_basis
    (α : Spacetime4 →L[ℝ] ℝ) (a b p q r : Fin 4) :
    ContinuousAlternatingMap.wedgeCovector α (eBasisCovector4 a b)
        ![spacetimeBasis4 p, spacetimeBasis4 q, spacetimeBasis4 r] =
      α (spacetimeBasis4 p) * eBasisCovector4 a b ![spacetimeBasis4 q, spacetimeBasis4 r] -
      α (spacetimeBasis4 q) * eBasisCovector4 a b ![spacetimeBasis4 p, spacetimeBasis4 r] +
      α (spacetimeBasis4 r) * eBasisCovector4 a b ![spacetimeBasis4 p, spacetimeBasis4 q] := by
  rw [ContinuousAlternatingMap.wedgeCovector_apply, Fin.sum_univ_three]
  have hrm : (0 : Fin 3).removeNth ![spacetimeBasis4 p, spacetimeBasis4 q, spacetimeBasis4 r] =
      ![spacetimeBasis4 q, spacetimeBasis4 r] ∧
    (1 : Fin 3).removeNth ![spacetimeBasis4 p, spacetimeBasis4 q, spacetimeBasis4 r] =
      ![spacetimeBasis4 p, spacetimeBasis4 r] ∧
    (2 : Fin 3).removeNth ![spacetimeBasis4 p, spacetimeBasis4 q, spacetimeBasis4 r] =
      ![spacetimeBasis4 p, spacetimeBasis4 q] :=
    ⟨by ext k; fin_cases k <;> rfl, by ext k; fin_cases k <;> rfl,
      by ext k; fin_cases k <;> rfl⟩
  simp only [Fin.val_zero, pow_zero, smul_eq_mul, hrm.1, Fin.val_one, pow_one, hrm.2.1,
    Fin.val_two, hrm.2.2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num; ring

private lemma extDeriv_fun_smul_const_add {x : Spacetime4}
    {φ : Spacetime4 → Spacetime4 [⋀^Fin 2]→L[ℝ] ℝ} (hφ : DifferentiableAt ℝ φ x)
    {g : Spacetime4 → ℝ} (hg : DifferentiableAt ℝ g x) (form2 : Spacetime4 [⋀^Fin 2]→L[ℝ] ℝ) :
    extDeriv (φ + fun y ↦ g y • form2) x =
      extDeriv φ x + ContinuousAlternatingMap.wedgeCovector (fderiv ℝ g x) form2 := by
  change extDeriv (φ + g • fun _ : Spacetime4 ↦ form2) x = _
  rw [extDeriv_add hφ (hg.smul (differentiableAt_const _))]
  exact congrArg (extDeriv φ x + ·) (ContinuousAlternatingMap.extDeriv_fun_smul_const hg form2)

private lemma extDeriv_fun_smul_const_sub {x : Spacetime4}
    {φ : Spacetime4 → Spacetime4 [⋀^Fin 2]→L[ℝ] ℝ} (hφ : DifferentiableAt ℝ φ x)
    {g : Spacetime4 → ℝ} (hg : DifferentiableAt ℝ g x) (form2 : Spacetime4 [⋀^Fin 2]→L[ℝ] ℝ) :
    extDeriv (φ - fun y ↦ g y • form2) x =
      extDeriv φ x - ContinuousAlternatingMap.wedgeCovector (fderiv ℝ g x) form2 := by
  have hneg : extDeriv (-(g • fun _ : Spacetime4 ↦ form2)) x =
      -extDeriv (g • fun _ : Spacetime4 ↦ form2) x := by
    rw [← neg_one_smul ℝ (g • fun _ : Spacetime4 ↦ form2), extDeriv_smul, neg_one_smul]
  change extDeriv (φ - g • fun _ : Spacetime4 ↦ form2) x = _
  rw [sub_eq_add_neg, extDeriv_add hφ (hg.smul (differentiableAt_const _)).neg, hneg,
    sub_eq_add_neg]
  exact congrArg (extDeriv φ x + -·) (ContinuousAlternatingMap.extDeriv_fun_smul_const hg form2)

private lemma extDeriv_emFieldTwoForm_eq (E_field B_field : Spacetime4 → Fin 3 → ℝ)
    (hE : ContDiff ℝ ∞ E_field) (hB : ContDiff ℝ ∞ B_field) (x : Spacetime4) :
    extDeriv (emFieldTwoForm E_field B_field hE hB).1 x =
      ContinuousAlternatingMap.wedgeCovector (fderiv ℝ (fun y ↦ E_field y 0) x)
        (eBasisCovector4 0 1) +
      ContinuousAlternatingMap.wedgeCovector (fderiv ℝ (fun y ↦ E_field y 1) x)
        (eBasisCovector4 0 2) +
      ContinuousAlternatingMap.wedgeCovector (fderiv ℝ (fun y ↦ E_field y 2) x)
        (eBasisCovector4 0 3) -
      ContinuousAlternatingMap.wedgeCovector (fderiv ℝ (fun y ↦ B_field y 0) x)
        (eBasisCovector4 2 3) -
      ContinuousAlternatingMap.wedgeCovector (fderiv ℝ (fun y ↦ B_field y 1) x)
        (eBasisCovector4 3 1) -
      ContinuousAlternatingMap.wedgeCovector (fderiv ℝ (fun y ↦ B_field y 2) x)
        (eBasisCovector4 1 2) := by
  have hdE (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ E_field y i) x :=
    ((contDiff_pi.mp hE i).differentiable (by simp)) x
  have hdB (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ B_field y i) x :=
    ((contDiff_pi.mp hB i).differentiable (by simp)) x
  have hf (g : Spacetime4 → ℝ) (hg : DifferentiableAt ℝ g x) (a b : Fin 4) :
      DifferentiableAt ℝ (fun y ↦ g y • eBasisCovector4 a b) x := hg.smul (differentiableAt_const _)
  have h1 := ((hf _ (hdE 0) 0 1).add (hf _ (hdE 1) 0 2)).add (hf _ (hdE 2) 0 3)
  rw [show (emFieldTwoForm E_field B_field hE hB).1 =
      (((((fun y ↦ E_field y 0 • eBasisCovector4 0 1) +
        (fun y ↦ E_field y 1 • eBasisCovector4 0 2)) +
        (fun y ↦ E_field y 2 • eBasisCovector4 0 3)) -
        (fun y ↦ B_field y 0 • eBasisCovector4 2 3)) -
        (fun y ↦ B_field y 1 • eBasisCovector4 3 1)) -
        (fun y ↦ B_field y 2 • eBasisCovector4 1 2) by
      ext y u; rw [emFieldTwoForm_apply_at, emFieldTwoFormAt_expand]; rfl,
    extDeriv_fun_smul_const_sub ((h1.sub (hf _ (hdB 0) 2 3)).sub (hf _ (hdB 1) 3 1)) (hdB 2),
    extDeriv_fun_smul_const_sub (h1.sub (hf _ (hdB 0) 2 3)) (hdB 1),
    extDeriv_fun_smul_const_sub h1 (hdB 0),
    extDeriv_fun_smul_const_add ((hf _ (hdE 0) 0 1).add (hf _ (hdE 1) 0 2)) (hdE 2),
    extDeriv_fun_smul_const_add (hf _ (hdE 0) 0 1) (hdE 1),
    ContinuousAlternatingMap.extDeriv_fun_smul_const (hdE 0)]

private lemma extDeriv_emFieldTwoForm_eval_123 (E_field B_field : Spacetime4 → Fin 3 → ℝ)
    (hE : ContDiff ℝ ∞ E_field) (hB : ContDiff ℝ ∞ B_field) (x : Spacetime4) :
    extDeriv (emFieldTwoForm E_field B_field hE hB).1 x
        ![spacetimeBasis4 1, spacetimeBasis4 2, spacetimeBasis4 3] = -spatialDiv3 B_field x := by
  rw [extDeriv_emFieldTwoForm_eq]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply]
  simp_rw [wedgeCovector_eBasisCovector4_apply_basis, eBasisCovector4_apply_basis]
  simp only [spatialDiv3_def, Fin.sum_univ_three, spacetimeBasis4_apply]; norm_num; ring

private lemma extDeriv_emFieldTwoForm_eval_curl (E_field B_field : Spacetime4 → Fin 3 → ℝ)
    (hE : ContDiff ℝ ∞ E_field) (hB : ContDiff ℝ ∞ B_field) (x : Spacetime4) (i : Fin 3) :
    extDeriv (emFieldTwoForm E_field B_field hE hB).1 x ![spacetimeBasis4 0,
        spacetimeBasis4 (Fin.succ (i + 1)), spacetimeBasis4 (Fin.succ (i + 2))] =
      -(spatialCurl3 E_field x i + temporalDeriv3 B_field x i) := by
  rw [extDeriv_emFieldTwoForm_eq]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply]
  simp_rw [wedgeCovector_eBasisCovector4_apply_basis, eBasisCovector4_apply_basis]
  fin_cases i <;>
    (simp only [spatialCurl3, temporalDeriv3_def, spacetimeBasis4_apply]; norm_num; ring)

/-- Homogeneous Maxwell equations (`\eqref{faraday}`, `\eqref{nomonopole}`):
`dF = 0` iff `curl E + ∂_t B = 0` and `div B = 0` everywhere. -/
theorem emFieldTwoForm_isClosed_iff (E_field B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ)
    (hE : ContDiff ℝ ∞ E_field) (hB : ContDiff ℝ ∞ B_field) :
    (emFieldTwoForm E_field B_field hE hB).IsClosed ↔
      ∀ x, spatialCurl3 E_field x + temporalDeriv3 B_field x = 0 ∧
        spatialDiv3 B_field x = 0 := by
  rw [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]; simp only [mextDeriv_eq_extDeriv]
  refine forall_congr' fun x ↦ ?_
  let dF := extDeriv (emFieldTwoForm E_field B_field hE hB).1 x
  refine ⟨fun h0 ↦ ⟨funext fun i ↦ ?_, ?_⟩, fun ⟨hfar, hdiv⟩ ↦ ?_⟩
  · have h := congrArg (fun φ : Spacetime4 [⋀^Fin 3]→L[ℝ] ℝ ↦ φ ![spacetimeBasis4 0,
      spacetimeBasis4 (Fin.succ (i + 1)), spacetimeBasis4 (Fin.succ (i + 2))]) h0
    have hc := extDeriv_emFieldTwoForm_eval_curl E_field B_field hE hB x i
    change dF _ = 0 at h; change dF _ = _ at hc
    rw [hc] at h; simp only [Pi.add_apply, Pi.zero_apply] at h ⊢; linarith
  · have h := congrArg (fun φ : Spacetime4 [⋀^Fin 3]→L[ℝ] ℝ ↦
      φ ![spacetimeBasis4 1, spacetimeBasis4 2, spacetimeBasis4 3]) h0
    have hd := extDeriv_emFieldTwoForm_eval_123 E_field B_field hE hB x
    change dF _ = 0 at h; change dF _ = _ at hd; rw [hd] at h; exact neg_eq_zero.mp h
  · change dF = 0; rw [ContinuousAlternatingMap.ext_basisTuple spacetimeBasis4]; intro J
    have h0 := congrFun hfar 0; have h1 := congrFun hfar 1; have h2 := congrFun hfar 2
    simp only [Pi.add_apply, Pi.zero_apply] at h0 h1 h2
    have hJ0 := J.strictMono (by decide : (0 : Fin 3) < 1)
    have hJ1 := J.strictMono (by decide : (1 : Fin 3) < 2)
    change dF (fun j ↦ spacetimeBasis4 (J j)) = 0
    rw [show (fun j : Fin 3 ↦ spacetimeBasis4 (J j)) =
      ![spacetimeBasis4 (J 0), spacetimeBasis4 (J 1), spacetimeBasis4 (J 2)] by
      ext k; fin_cases k <;> rfl]
    generalize J 0 = a, J 1 = b, J 2 = c at hJ0 hJ1
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hJ0 hJ1 <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simpa [dF, h2] using extDeriv_emFieldTwoForm_eval_curl E_field B_field hE hB x 2
    · have hswap := dF.map_swap ![spacetimeBasis4 0, spacetimeBasis4 1, spacetimeBasis4 3]
        (i := 1) (j := 2) (by decide)
      have hc1 : dF ![spacetimeBasis4 0, spacetimeBasis4 3, spacetimeBasis4 1] = 0 := by
        simpa [dF, h1] using extDeriv_emFieldTwoForm_eval_curl E_field B_field hE hB x 1
      change dF (![spacetimeBasis4 0, spacetimeBasis4 1, spacetimeBasis4 3] ∘
          ⇑(Equiv.swap (1 : Fin 3) 2)) =
        -dF ![spacetimeBasis4 0, spacetimeBasis4 1, spacetimeBasis4 3] at hswap
      rw [show (![spacetimeBasis4 0, spacetimeBasis4 1, spacetimeBasis4 3] ∘
          ⇑(Equiv.swap (1 : Fin 3) 2)) = ![spacetimeBasis4 0, spacetimeBasis4 3, spacetimeBasis4 1]
          by ext k; fin_cases k <;> rfl, hc1] at hswap
      linarith
    · simpa [dF, h0] using extDeriv_emFieldTwoForm_eval_curl E_field B_field hE hB x 0
    · simpa [dF, hdiv] using extDeriv_emFieldTwoForm_eval_123 E_field B_field hE hB x

/-- Minkowski inhomogeneous Maxwell equations (`\eqref{gauss}`, `\eqref{ampere}`):
`d(*_M F) = 0` iff `div E = 0` and `curl B - ∂_t E = 0` everywhere. -/
theorem minkowskiHodgeStar_emFieldTwoForm_isClosed_iff
    (E_field B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ)
    (hE : ContDiff ℝ ∞ E_field) (hB : ContDiff ℝ ∞ B_field) :
    (flatMinkowskiHodgeStar 3 (by decide : 2 + 2 = 4)
        (emFieldTwoForm E_field B_field hE hB)).IsClosed ↔
      ∀ x, spatialDiv3 E_field x = 0 ∧ spatialCurl3 B_field x - temporalDeriv3 E_field x = 0 := by
  rw [flatMinkowskiHodgeStar_emFieldTwoForm, emFieldTwoForm_isClosed_iff]
  refine forall_congr' fun x ↦ ?_; rw [spatialCurl3_neg hB x, and_comm, neg_add_eq_zero,
    sub_eq_zero]

/-- Galilean inhomogeneous Maxwell equation (`\eqref{amperegal}`, `\eqref{Ampereall3}`):
`d(*_G F) = 0` iff `curl B = 0` everywhere. -/
theorem galileanHodgeStar_emFieldTwoForm_isClosed_iff
    (E_field B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ)
    (hE : ContDiff ℝ ∞ E_field) (hB : ContDiff ℝ ∞ B_field) :
    (flatGalilean4.hodgeStar (p := 2) (q := 2) (by decide)
        (emFieldTwoForm E_field B_field hE hB)).IsClosed ↔ ∀ x, spatialCurl3 B_field x = 0 := by
  have hform : flatGalilean4.hodgeStar (p := 2) (q := 2) (by decide)
      (emFieldTwoForm E_field B_field hE hB) = emFieldTwoForm (-B_field) 0 hB.neg contDiff_const :=
    emFieldTwoForm_eq_of_pointwise _ (-B_field) 0 hB.neg contDiff_const fun x ↦ by
      rw [galileanHodgeStar_emFieldTwoFormAt flatGalilean4 (flatGalilean4_adaptedBasis x)
        (emFieldTwoForm E_field B_field hE hB) (E_field x) (B_field x)
        (emFieldTwoForm_apply_at E_field B_field hE hB x), emFieldTwoFormAt_def]
      simp only [Pi.neg_apply, Pi.zero_apply, vecDotDS_zero, sub_zero]; rfl
  rw [hform, emFieldTwoForm_isClosed_iff]; refine forall_congr' fun x ↦ ?_
  rw [spatialCurl3_neg hB x]; simp only [temporalDeriv3_zero, spatialDiv3_zero, add_zero,
    neg_eq_zero, and_true]

/-- Carrollian inhomogeneous Maxwell equations (`\eqref{amperecar}`, `\eqref{Gaussall3}`):
`d(*_C F) = 0` iff `∂_t E = 0` and `div E = 0` everywhere. -/
theorem carrollianHodgeStar_emFieldTwoForm_isClosed_iff
    (E_field B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ)
    (hE : ContDiff ℝ ∞ E_field) (hB : ContDiff ℝ ∞ B_field) :
    (flatCarrollian4.hodgeStar (p := 2) (q := 2) (by decide)
        (emFieldTwoForm E_field B_field hE hB)).IsClosed ↔
      ∀ x, temporalDeriv3 E_field x = 0 ∧ spatialDiv3 E_field x = 0 := by
  have hform : flatCarrollian4.hodgeStar (p := 2) (q := 2) (by decide)
      (emFieldTwoForm E_field B_field hE hB) = emFieldTwoForm 0 E_field contDiff_const hE :=
    emFieldTwoForm_eq_of_pointwise _ 0 E_field contDiff_const hE fun x ↦ by
      rw [carrollianHodgeStar_emFieldTwoFormAt flatCarrollian4 (flatCarrollian4_adaptedBasis x)
        (emFieldTwoForm E_field B_field hE hB) (E_field x) (B_field x)
        (emFieldTwoForm_apply_at E_field B_field hE hB x), emFieldTwoFormAt_def]
      simp only [Pi.zero_apply, vecDotDr_zero, ContinuousAlternatingMap.wedgeCovector_zero_right,
        zero_sub]; rfl
  rw [hform, emFieldTwoForm_isClosed_iff]
  refine forall_congr' fun x ↦ ?_; simp only [spatialCurl3_zero, zero_add]

/-- Combined Minkowski Maxwell system (`\eqref{d*F=0Mina}`–`\eqref{dF=0Minb}`). -/
theorem minkowski_maxwell_iff (E_field B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ)
    (hE : ContDiff ℝ ∞ E_field) (hB : ContDiff ℝ ∞ B_field) :
    let F := emFieldTwoForm E_field B_field hE hB
    F.IsClosed ∧ (flatMinkowskiHodgeStar 3 (by decide : 2 + 2 = 4) F).IsClosed ↔
      ∀ x, spatialDiv3 E_field x = 0 ∧
        spatialCurl3 B_field x - temporalDeriv3 E_field x = 0 ∧
        spatialCurl3 E_field x + temporalDeriv3 B_field x = 0 ∧ spatialDiv3 B_field x = 0 := by
  dsimp only; rw [emFieldTwoForm_isClosed_iff, minkowskiHodgeStar_emFieldTwoForm_isClosed_iff,
    ← forall_and]; refine forall_congr' fun x ↦ ?_; tauto

/-- Combined Galilean Maxwell system
(`\eqref{d*F=0Gal}`, `\eqref{Ampereall3}`–`\eqref{nomonopoleall3}`). -/
theorem galilean_maxwell_iff (E_field B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ)
    (hE : ContDiff ℝ ∞ E_field) (hB : ContDiff ℝ ∞ B_field) :
    let F := emFieldTwoForm E_field B_field hE hB
    F.IsClosed ∧ (flatGalilean4.hodgeStar (p := 2) (q := 2) (by decide) F).IsClosed ↔
      ∀ x, spatialCurl3 B_field x = 0 ∧
        spatialCurl3 E_field x + temporalDeriv3 B_field x = 0 ∧ spatialDiv3 B_field x = 0 := by
  dsimp only; rw [emFieldTwoForm_isClosed_iff, galileanHodgeStar_emFieldTwoForm_isClosed_iff,
    ← forall_and]; refine forall_congr' fun x ↦ ?_; tauto

/-- Combined Carrollian Maxwell system
(`\eqref{d*F=0Gal}`, `\eqref{Gaussall3}`–`\eqref{nomonopoleall3}`). -/
theorem carrollian_maxwell_iff (E_field B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ)
    (hE : ContDiff ℝ ∞ E_field) (hB : ContDiff ℝ ∞ B_field) :
    let F := emFieldTwoForm E_field B_field hE hB
    F.IsClosed ∧ (flatCarrollian4.hodgeStar (p := 2) (q := 2) (by decide) F).IsClosed ↔
      ∀ x, spatialDiv3 E_field x = 0 ∧ temporalDeriv3 E_field x = 0 ∧
        spatialCurl3 E_field x + temporalDeriv3 B_field x = 0 ∧ spatialDiv3 B_field x = 0 := by
  dsimp only; rw [emFieldTwoForm_isClosed_iff, carrollianHodgeStar_emFieldTwoForm_isClosed_iff,
    ← forall_and]; refine forall_congr' fun x ↦ ?_; tauto

private lemma minkowskiMaxwell_pullback_of_comm {f : SelfDiffeo 𝓘(ℝ, Spacetime4) Spacetime4}
    (hcomm : ∀ α : SmoothForm 𝓘(ℝ, Spacetime4) Spacetime4 ℝ 2,
      pullbackForm f (flatMinkowskiHodgeStar 3 (by decide : 2 + 2 = 4) α) =
        flatMinkowskiHodgeStar 3 (by decide : 2 + 2 = 4) (pullbackForm f α))
    {F : SmoothForm 𝓘(ℝ, Spacetime4) Spacetime4 ℝ 2}
    (hF : F.IsClosed ∧ (flatMinkowskiHodgeStar 3 (by decide : 2 + 2 = 4) F).IsClosed) :
    (pullbackForm f F).IsClosed ∧
      (flatMinkowskiHodgeStar 3 (by decide : 2 + 2 = 4) (pullbackForm f F)).IsClosed :=
  ⟨hF.1.mpullback f f.contMDiff, (hcomm F).symm ▸ hF.2.mpullback f f.contMDiff⟩

private lemma galileanMaxwell_pullback_of_pres {f : SelfDiffeo 𝓘(ℝ, Spacetime4) Spacetime4}
    (hf : IsGalileanStructurePreserving flatGalilean4 f)
    {F : SmoothForm 𝓘(ℝ, Spacetime4) Spacetime4 ℝ 2}
    (hF : F.IsClosed ∧ (flatGalilean4.hodgeStar (p := 2) (q := 2) (by decide) F).IsClosed) :
    (pullbackForm f F).IsClosed ∧
      (flatGalilean4.hodgeStar (p := 2) (q := 2) (by decide) (pullbackForm f F)).IsClosed :=
  ⟨hF.1.mpullback f f.contMDiff,
    flatGalilean4.isClosed_hodgeStar_mpullback_of_structurePreserving hf (by decide) hF.2⟩

private lemma carrollianMaxwell_pullback_of_pres {f : SelfDiffeo 𝓘(ℝ, Spacetime4) Spacetime4}
    (hor : IsOrPres flatGalileanOrientation4 f)
    (hf : IsCarrollianStructurePreserving flatCarrollian4 f)
    {F : SmoothForm 𝓘(ℝ, Spacetime4) Spacetime4 ℝ 2}
    (hF : F.IsClosed ∧ (flatCarrollian4.hodgeStar (p := 2) (q := 2) (by decide) F).IsClosed) :
    (pullbackForm f F).IsClosed ∧
      (flatCarrollian4.hodgeStar (p := 2) (q := 2) (by decide) (pullbackForm f F)).IsClosed :=
  ⟨hF.1.mpullback f f.contMDiff,
    flatCarrollian4.isClosed_hodgeStar_mpullback_of_structurePreserving hor hf (by decide) hF.2⟩

/-- Translation invariance of Minkowski Maxwell equations (`\eqref{d*F=0Mink}`). -/
theorem flatTranslation_preserves_minkowskiMaxwell (a : EuclideanSpace ℝ (Fin 4))
    (E_field B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ) (hE : ContDiff ℝ ∞ E_field)
    (hB : ContDiff ℝ ∞ B_field) (hMax : ∀ x, spatialDiv3 E_field x = 0 ∧
      spatialCurl3 B_field x - temporalDeriv3 E_field x = 0 ∧
      spatialCurl3 E_field x + temporalDeriv3 B_field x = 0 ∧ spatialDiv3 B_field x = 0) :
    let F := pullbackForm (flatTranslation a) (emFieldTwoForm E_field B_field hE hB)
    F.IsClosed ∧ (flatMinkowskiHodgeStar 3 (by decide : 2 + 2 = 4) F).IsClosed :=
  minkowskiMaxwell_pullback_of_comm (fun α ↦ flatTranslation_comm_minkowskiHodgeStar a _ α)
    ((minkowski_maxwell_iff E_field B_field hE hB).mpr hMax)

/-- Spatial rotation invariance of Minkowski Maxwell equations (`\eqref{d*F=0Mink}`). -/
theorem flatRotation_preserves_minkowskiMaxwell (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R * Rᵀ = 1 ∧ R.det = 1) (E_field B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ)
    (hE : ContDiff ℝ ∞ E_field) (hB : ContDiff ℝ ∞ B_field) (hMax : ∀ x,
      spatialDiv3 E_field x = 0 ∧ spatialCurl3 B_field x - temporalDeriv3 E_field x = 0 ∧
      spatialCurl3 E_field x + temporalDeriv3 B_field x = 0 ∧ spatialDiv3 B_field x = 0) :
    let F := pullbackForm (flatRotation R hR) (emFieldTwoForm E_field B_field hE hB)
    F.IsClosed ∧ (flatMinkowskiHodgeStar 3 (by decide : 2 + 2 = 4) F).IsClosed :=
  minkowskiMaxwell_pullback_of_comm (fun α ↦ flatRotation_comm_minkowskiHodgeStar R hR _ α)
    ((minkowski_maxwell_iff E_field B_field hE hB).mpr hMax)

/-- Lorentz boost invariance of Minkowski Maxwell equations (`\eqref{d*F=0Mink}`). -/
theorem lorentzBoost_preserves_minkowskiMaxwell (i : Fin 3) (η : ℝ)
    (E_field B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ) (hE : ContDiff ℝ ∞ E_field)
    (hB : ContDiff ℝ ∞ B_field) (hMax : ∀ x, spatialDiv3 E_field x = 0 ∧
      spatialCurl3 B_field x - temporalDeriv3 E_field x = 0 ∧
      spatialCurl3 E_field x + temporalDeriv3 B_field x = 0 ∧ spatialDiv3 B_field x = 0) :
    let F := pullbackForm (lorentzBoost i η) (emFieldTwoForm E_field B_field hE hB)
    F.IsClosed ∧ (flatMinkowskiHodgeStar 3 (by decide : 2 + 2 = 4) F).IsClosed :=
  minkowskiMaxwell_pullback_of_comm (fun α ↦ lorentzBoost_comm_minkowskiHodgeStar i η _ α)
    ((minkowski_maxwell_iff E_field B_field hE hB).mpr hMax)

/-- Translation invariance of Galilean Maxwell equations. -/
theorem flatTranslation_preserves_galileanMaxwell (a : EuclideanSpace ℝ (Fin 4))
    (E_field B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ) (hE : ContDiff ℝ ∞ E_field)
    (hB : ContDiff ℝ ∞ B_field) (hMax : ∀ x, spatialCurl3 B_field x = 0 ∧
      spatialCurl3 E_field x + temporalDeriv3 B_field x = 0 ∧ spatialDiv3 B_field x = 0) :
    let F := pullbackForm (flatTranslation a) (emFieldTwoForm E_field B_field hE hB)
    F.IsClosed ∧ (flatGalilean4.hodgeStar (p := 2) (q := 2) (by decide) F).IsClosed :=
  galileanMaxwell_pullback_of_pres (flatTranslation_galileanStructurePreserving a)
    ((galilean_maxwell_iff E_field B_field hE hB).mpr hMax)

/-- Spatial rotation invariance of Galilean Maxwell equations. -/
theorem flatRotation_preserves_galileanMaxwell (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R * Rᵀ = 1 ∧ R.det = 1) (E_field B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ)
    (hE : ContDiff ℝ ∞ E_field) (hB : ContDiff ℝ ∞ B_field) (hMax : ∀ x,
      spatialCurl3 B_field x = 0 ∧ spatialCurl3 E_field x + temporalDeriv3 B_field x = 0 ∧
      spatialDiv3 B_field x = 0) :
    let F := pullbackForm (flatRotation R hR) (emFieldTwoForm E_field B_field hE hB)
    F.IsClosed ∧ (flatGalilean4.hodgeStar (p := 2) (q := 2) (by decide) F).IsClosed :=
  galileanMaxwell_pullback_of_pres (flatRotation_galileanStructurePreserving R hR)
    ((galilean_maxwell_iff E_field B_field hE hB).mpr hMax)

/-- Galilei boost invariance of Galilean Maxwell equations (`\eqref{d*F=0Gal}`). -/
theorem galileanBoost_preserves_galileanMaxwell (v : Fin 3 → ℝ)
    (E_field B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ) (hE : ContDiff ℝ ∞ E_field)
    (hB : ContDiff ℝ ∞ B_field) (hFaraday : ∀ x,
      spatialCurl3 E_field x + temporalDeriv3 B_field x = 0 ∧ spatialDiv3 B_field x = 0)
    (hAmpere : ∀ x, spatialCurl3 B_field x = 0) :
    let F := emFieldTwoForm E_field B_field hE hB
    let F' := pullbackForm (galileanBoost v) F
    F'.IsClosed ∧ (flatGalilean4.hodgeStar (p := 2) (q := 2) (by decide) F').IsClosed :=
  galileanMaxwell_pullback_of_pres (galileanBoost_structurePreserving v)
    ⟨(emFieldTwoForm_isClosed_iff E_field B_field hE hB).mpr hFaraday,
      (galileanHodgeStar_emFieldTwoForm_isClosed_iff E_field B_field hE hB).mpr hAmpere⟩

/-- Translation invariance of Carrollian Maxwell equations. -/
theorem flatTranslation_preserves_carrollianMaxwell (a : EuclideanSpace ℝ (Fin 4))
    (E_field B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ) (hE : ContDiff ℝ ∞ E_field)
    (hB : ContDiff ℝ ∞ B_field) (hMax : ∀ x, spatialDiv3 E_field x = 0 ∧
      temporalDeriv3 E_field x = 0 ∧ spatialCurl3 E_field x + temporalDeriv3 B_field x = 0 ∧
      spatialDiv3 B_field x = 0) :
    let F := pullbackForm (flatTranslation a) (emFieldTwoForm E_field B_field hE hB)
    F.IsClosed ∧ (flatCarrollian4.hodgeStar (p := 2) (q := 2) (by decide) F).IsClosed :=
  carrollianMaxwell_pullback_of_pres (flatTranslation_orientationPreserving a)
    (flatTranslation_carrollianStructurePreserving a)
    ((carrollian_maxwell_iff E_field B_field hE hB).mpr hMax)

/-- Spatial rotation invariance of Carrollian Maxwell equations. -/
theorem flatRotation_preserves_carrollianMaxwell (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R * Rᵀ = 1 ∧ R.det = 1) (E_field B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ)
    (hE : ContDiff ℝ ∞ E_field) (hB : ContDiff ℝ ∞ B_field) (hMax : ∀ x,
      spatialDiv3 E_field x = 0 ∧ temporalDeriv3 E_field x = 0 ∧
      spatialCurl3 E_field x + temporalDeriv3 B_field x = 0 ∧ spatialDiv3 B_field x = 0) :
    let F := pullbackForm (flatRotation R hR) (emFieldTwoForm E_field B_field hE hB)
    F.IsClosed ∧ (flatCarrollian4.hodgeStar (p := 2) (q := 2) (by decide) F).IsClosed :=
  carrollianMaxwell_pullback_of_pres (flatRotation_orientationPreserving R hR)
    (flatRotation_carrollianStructurePreserving R hR)
    ((carrollian_maxwell_iff E_field B_field hE hB).mpr hMax)

/-- Carroll boost invariance of Carrollian Maxwell equations (`\eqref{d*F=0Gal}`). -/
theorem carrollianBoost_preserves_carrollianMaxwell (v : Fin 3 → ℝ)
    (E_field B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ) (hE : ContDiff ℝ ∞ E_field)
    (hB : ContDiff ℝ ∞ B_field) (hFaraday : ∀ x,
      spatialCurl3 E_field x + temporalDeriv3 B_field x = 0 ∧ spatialDiv3 B_field x = 0)
    (hAmpere : ∀ x, temporalDeriv3 E_field x = 0 ∧ spatialDiv3 E_field x = 0) :
    let F := emFieldTwoForm E_field B_field hE hB
    let F' := pullbackForm (carrollianBoost v) F
    F'.IsClosed ∧ (flatCarrollian4.hodgeStar (p := 2) (q := 2) (by decide) F').IsClosed :=
  carrollianMaxwell_pullback_of_pres (carrollianBoost_orientationPreserving v)
    (carrollianBoost_structurePreserving v)
    ⟨(emFieldTwoForm_isClosed_iff E_field B_field hE hB).mpr hFaraday,
      (carrollianHodgeStar_emFieldTwoForm_isClosed_iff E_field B_field hE hB).mpr hAmpere⟩

/-- Three-dimensional vector cross product `a × b` on `Fin 3 → ℝ` (via `crossProduct`). -/
abbrev cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ := crossProduct a b

theorem contDiff_cross3_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin 3 → ℝ) {f : E → Fin 3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x ↦ cross3 v (f x)) :=
  (crossProduct v).toContinuousLinearMap.contDiff.comp hf

theorem contDiff_galileanBoost (v : Fin 3 → ℝ) : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦
    (galileanBoost (n := 3) v x : EuclideanSpace ℝ (Fin 4))) :=
  contMDiff_iff_contDiff.mp (galileanBoost (n := 3) v).contMDiff

theorem contDiff_carrollianBoost (v : Fin 3 → ℝ) : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦
    (carrollianBoost (n := 3) v x : EuclideanSpace ℝ (Fin 4))) :=
  contMDiff_iff_contDiff.mp (carrollianBoost (n := 3) v).contMDiff

private lemma emFieldTwoFormAt_spacetimeBasis4_apply (E_vec B_vec : Fin 3 → ℝ) (u w : Spacetime4) :
    emFieldTwoFormAt spacetimeBasis4 E_vec B_vec ![u, w] =
      E_vec 0 * (u 0 * w 1 - u 1 * w 0) + E_vec 1 * (u 0 * w 2 - u 2 * w 0) +
      E_vec 2 * (u 0 * w 3 - u 3 * w 0) - B_vec 0 * (u 2 * w 3 - u 3 * w 2) -
      B_vec 1 * (u 3 * w 1 - u 1 * w 3) - B_vec 2 * (u 1 * w 2 - u 2 * w 1) := by
  have he (a b : Fin 4) : eBasisCovector4 a b ![u, w] = u a * w b - u b * w a := by
    rw [eBasisCovector4, ContinuousAlternatingMap.wedgeCovector_apply, Fin.sum_univ_two]
    have hrm0 : (0 : Fin 2).removeNth ![u, w] = ![w] := funext fun i ↦ by fin_cases i; rfl
    have hrm1 : (1 : Fin 2).removeNth ![u, w] = ![u] := funext fun i ↦ by fin_cases i; rfl
    have hr (z : Spacetime4) (k : Fin 4) : spacetimeBasis4.repr z k = z k := rfl
    simp only [Fin.val_zero, pow_zero, smul_eq_mul, one_mul, hrm0, hrm1, Fin.val_one, pow_one,
      neg_one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, oneFormOfCovector_apply,
      continuousDualBasis_apply, hr]
    ring
  rw [emFieldTwoFormAt_expand]; simp only [ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, he]

private def galileanBoostCLM (v : Fin 3 → ℝ) : Spacetime4 →L[ℝ] Spacetime4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 (Fin.cons (u 0) fun i ↦ u i.succ + v i * u 0)
      map_add' := fun _ _ ↦ PiLp.ext fun a ↦ Fin.cases rfl (fun _ ↦ by simp; ring) a
      map_smul' := fun _ _ ↦ PiLp.ext fun a ↦ Fin.cases rfl (fun _ ↦ by simp; ring) a }

private def carrollianBoostCLM (v : Fin 3 → ℝ) : Spacetime4 →L[ℝ] Spacetime4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 (Fin.cons (u 0 + ∑ i : Fin 3, v i * u i.succ) (u ·.succ))
      map_add' := fun _ _ ↦ PiLp.ext fun a ↦ Fin.cases
        (by simp [Fin.sum_univ_three]; ring) (fun _ ↦ rfl) a
      map_smul' := fun _ _ ↦ PiLp.ext fun a ↦ Fin.cases
        (by simp [Fin.sum_univ_three]; ring) (fun _ ↦ rfl) a }

private lemma galileanBoostCLM_apply (v : Fin 3 → ℝ) (u : Spacetime4) :
    galileanBoostCLM v u 0 = u 0 ∧ galileanBoostCLM v u 1 = u 1 + v 0 * u 0 ∧
    galileanBoostCLM v u 2 = u 2 + v 1 * u 0 ∧ galileanBoostCLM v u 3 = u 3 + v 2 * u 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma carrollianBoostCLM_apply (v : Fin 3 → ℝ) (u : Spacetime4) :
    carrollianBoostCLM v u 0 = u 0 + v 0 * u 1 + v 1 * u 2 + v 2 * u 3 ∧
    carrollianBoostCLM v u 1 = u 1 ∧ carrollianBoostCLM v u 2 = u 2 ∧
    carrollianBoostCLM v u 3 = u 3 :=
  ⟨by simp [carrollianBoostCLM, Fin.sum_univ_three]; ring, rfl, rfl, rfl⟩

private lemma cross3_apply (a b : Fin 3 → ℝ) :
    cross3 a b 0 = a 1 * b 2 - a 2 * b 1 ∧ cross3 a b 1 = a 2 * b 0 - a 0 * b 2 ∧
    cross3 a b 2 = a 0 * b 1 - a 1 * b 0 := ⟨rfl, rfl, rfl⟩

private lemma mfderiv_galileanBoost (v : Fin 3 → ℝ) (x : Spacetime4) :
    mfderiv 𝓘(ℝ, Spacetime4) 𝓘(ℝ, Spacetime4) (galileanBoost (n := 3) v) x =
      galileanBoostCLM v := by
  have hfn : (⇑(galileanBoost (n := 3) v) : Spacetime4 → Spacetime4) = ⇑(galileanBoostCLM v) :=
    funext fun y ↦ PiLp.ext fun a ↦
      Fin.cases (galileanBoost_apply_zero v y) (galileanBoost_apply_succ v y) a
  change mfderiv 𝓘(ℝ, _) 𝓘(ℝ, _) (⇑(galileanBoost (n := 3) v)) x = galileanBoostCLM v
  rw [hfn, mfderiv_eq_fderiv, (galileanBoostCLM v).fderiv]; rfl

private lemma mfderiv_carrollianBoost (v : Fin 3 → ℝ) (x : Spacetime4) :
    mfderiv 𝓘(ℝ, Spacetime4) 𝓘(ℝ, Spacetime4) (carrollianBoost (n := 3) v) x =
      carrollianBoostCLM v := by
  have hfn :
      (⇑(carrollianBoost (n := 3) v) : Spacetime4 → Spacetime4) = ⇑(carrollianBoostCLM v) :=
    funext fun y ↦ PiLp.ext fun a ↦
      Fin.cases (carrollianBoost_apply_zero v y) (carrollianBoost_apply_succ v y) a
  change mfderiv 𝓘(ℝ, _) 𝓘(ℝ, _) (⇑(carrollianBoost (n := 3) v)) x = carrollianBoostCLM v
  rw [hfn, mfderiv_eq_fderiv, (carrollianBoostCLM v).fderiv]; rfl

private lemma pullbackForm_emFieldTwoForm_of_linearMfderiv
    (f : SelfDiffeo 𝓘(ℝ, Spacetime4) Spacetime4) (L : Spacetime4 →L[ℝ] Spacetime4)
    (hmf : ∀ x, mfderiv 𝓘(ℝ, Spacetime4) 𝓘(ℝ, Spacetime4) f x = L)
    (E_field B_field E' B' : Spacetime4 → Fin 3 → ℝ)
    (hE : ContDiff ℝ ∞ E_field) (hB : ContDiff ℝ ∞ B_field)
    (hE' : ContDiff ℝ ∞ E') (hB' : ContDiff ℝ ∞ B')
    (hpt : ∀ x u₀ u₁,
      emFieldTwoFormAt spacetimeBasis4 (E_field (f x)) (B_field (f x)) ![L u₀, L u₁] =
        emFieldTwoFormAt spacetimeBasis4 (E' x) (B' x) ![u₀, u₁]) :
    pullbackForm f (emFieldTwoForm E_field B_field hE hB) = emFieldTwoForm E' B' hE' hB' := by
  ext x w; let u₀ : Spacetime4 := w 0; let u₁ : Spacetime4 := w 1
  have hw : w = ![u₀, u₁] := funext fun k ↦ by fin_cases k <;> rfl
  have hmf' : (fun i : Fin 2 ↦ mfderiv 𝓘(ℝ, Spacetime4) 𝓘(ℝ, Spacetime4) f x (w i)) =
      ![L u₀, L u₁] := funext fun k ↦ by fin_cases k <;> exact DFunLike.congr_fun (hmf x) _
  have hR := DFunLike.congr_fun (emFieldTwoForm_apply_at E' B' hE' hB' x) w
  calc (pullbackForm f (emFieldTwoForm E_field B_field hE hB)).1 x w
      = (emFieldTwoForm E_field B_field hE hB).1 (f x) ![L u₀, L u₁] := by
          rw [pullbackForm_apply, hmf']; rfl
    _ = emFieldTwoFormAt spacetimeBasis4 (E_field (f x)) (B_field (f x)) ![L u₀, L u₁] :=
        DFunLike.congr_fun (emFieldTwoForm_apply_at E_field B_field hE hB (f x)) _
    _ = emFieldTwoFormAt spacetimeBasis4 (E' x) (B' x) ![u₀, u₁] := hpt x u₀ u₁
    _ = (emFieldTwoForm E' B' hE' hB').1 x w := by rw [← hw] at *; exact hR.symm

/-- Galilei boost transformation of `(E, B)` (`\eqref{tgalcarflat}`–`\eqref{rgalcarflat}`):
`E'(x) = E(f x) + v × B(f x)` and `B'(x) = B(f x)`. -/
theorem pullbackForm_galileanBoost_emFieldTwoForm (v : Fin 3 → ℝ)
    (E_field B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ)
    (hE : ContDiff ℝ ∞ E_field) (hB : ContDiff ℝ ∞ B_field) :
    pullbackForm (galileanBoost (n := 3) v) (emFieldTwoForm E_field B_field hE hB) =
      emFieldTwoForm
        (fun x ↦ E_field (galileanBoost (n := 3) v x) +
          cross3 v (B_field (galileanBoost (n := 3) v x)))
        (fun x ↦ B_field (galileanBoost (n := 3) v x))
        ((hE.comp (contDiff_galileanBoost v)).add
          (contDiff_cross3_left v (hB.comp (contDiff_galileanBoost v))))
        (hB.comp (contDiff_galileanBoost v)) := by
  refine pullbackForm_emFieldTwoForm_of_linearMfderiv _ (galileanBoostCLM v)
    (mfderiv_galileanBoost v) E_field B_field _ _ hE hB _ _ fun x u₀ u₁ ↦ ?_
  have hG0 := galileanBoostCLM_apply v u₀; have hG1 := galileanBoostCLM_apply v u₁
  have hc := cross3_apply v (B_field (galileanBoost (n := 3) v x))
  rw [emFieldTwoFormAt_spacetimeBasis4_apply, emFieldTwoFormAt_spacetimeBasis4_apply]
  simp only [Pi.add_apply, hG0.1, hG0.2.1, hG0.2.2.1, hG0.2.2.2, hG1.1, hG1.2.1, hG1.2.2.1,
    hG1.2.2.2, hc.1, hc.2.1, hc.2.2]; ring

/-- Carroll boost transformation of `(E, B)` (`\eqref{tgalcarflat}`–`\eqref{rgalcarflat}`):
`E'(x) = E(f x)` and `B'(x) = B(f x) - v × E(f x)`. -/
theorem pullbackForm_carrollianBoost_emFieldTwoForm (v : Fin 3 → ℝ)
    (E_field B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ)
    (hE : ContDiff ℝ ∞ E_field) (hB : ContDiff ℝ ∞ B_field) :
    pullbackForm (carrollianBoost (n := 3) v) (emFieldTwoForm E_field B_field hE hB) =
      emFieldTwoForm
        (fun x ↦ E_field (carrollianBoost (n := 3) v x))
        (fun x ↦ B_field (carrollianBoost (n := 3) v x) -
          cross3 v (E_field (carrollianBoost (n := 3) v x)))
        (hE.comp (contDiff_carrollianBoost v))
        ((hB.comp (contDiff_carrollianBoost v)).sub
          (contDiff_cross3_left v (hE.comp (contDiff_carrollianBoost v)))) := by
  refine pullbackForm_emFieldTwoForm_of_linearMfderiv _ (carrollianBoostCLM v)
    (mfderiv_carrollianBoost v) E_field B_field _ _ hE hB _ _ fun x u₀ u₁ ↦ ?_
  have hC0 := carrollianBoostCLM_apply v u₀; have hC1 := carrollianBoostCLM_apply v u₁
  have hc := cross3_apply v (E_field (carrollianBoost (n := 3) v x))
  rw [emFieldTwoFormAt_spacetimeBasis4_apply, emFieldTwoFormAt_spacetimeBasis4_apply]
  simp only [Pi.sub_apply, hC0.1, hC0.2.1, hC0.2.2.1, hC0.2.2.2, hC1.1, hC1.2.1, hC1.2.2.1,
    hC1.2.2.2, hc.1, hc.2.1, hc.2.2]; ring

private def vecLin3 (M : Fin 3 → Fin 4 → ℝ) (p : Spacetime4) (i : Fin 3) : ℝ :=
  ∑ a : Fin 4, M i a * p a

private def vecLin3CLM (M : Fin 3 → Fin 4 → ℝ) (i : Fin 3) : Spacetime4 →L[ℝ] ℝ :=
  ∑ a : Fin 4, M i a • (EuclideanSpace.proj a : Spacetime4 →L[ℝ] ℝ)

private lemma vecLin3_eq_clm (M : Fin 3 → Fin 4 → ℝ) (i : Fin 3) :
    (fun p ↦ vecLin3 M p i) = ⇑(vecLin3CLM M i) := funext fun p ↦ by simp [vecLin3CLM, vecLin3]

private lemma contDiff_vecLin3 (M : Fin 3 → Fin 4 → ℝ) : ContDiff ℝ ∞ (vecLin3 M) :=
  contDiff_pi.mpr fun i ↦ (vecLin3_eq_clm M i).symm ▸ (vecLin3CLM M i).contDiff

private lemma fderiv_vecLin3_single (M : Fin 3 → Fin 4 → ℝ) (x : Spacetime4) (i : Fin 3)
    (b : Fin 4) : fderiv ℝ (fun y ↦ vecLin3 M y i) x (EuclideanSpace.single b 1) = M i b := by
  rw [vecLin3_eq_clm, (vecLin3CLM M i).fderiv]; simp [vecLin3CLM, EuclideanSpace.single]

private lemma spatialDiv3_vecLin3 (M : Fin 3 → Fin 4 → ℝ) (x : Spacetime4) :
    spatialDiv3 (vecLin3 M) x = M 0 1 + M 1 2 + M 2 3 := by
  rw [spatialDiv3_def, Fin.sum_univ_three]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl,
    fderiv_vecLin3_single]

private lemma spatialCurl3_vecLin3 (M : Fin 3 → Fin 4 → ℝ) (x : Spacetime4) :
    spatialCurl3 (vecLin3 M) x = ![M 2 2 - M 1 3, M 0 3 - M 2 1, M 1 1 - M 0 2] := by
  ext i; fin_cases i <;> simp [spatialCurl3, fderiv_vecLin3_single]

private lemma temporalDeriv3_vecLin3 (M : Fin 3 → Fin 4 → ℝ) (x : Spacetime4) :
    temporalDeriv3 (vecLin3 M) x = ![M 0 0, M 1 0, M 2 0] := by
  ext i; simp only [temporalDeriv3_def, fderiv_vecLin3_single]; fin_cases i <;> rfl

private lemma vecLin3_common {E_field B_field : Spacetime4 → Fin 3 → ℝ}
    (hE : ContDiff ℝ ∞ E_field) (hB : ContDiff ℝ ∞ B_field) {ME MB : Fin 3 → Fin 4 → ℝ}
    (hEeq : E_field = vecLin3 ME) (hBeq : B_field = vecLin3 MB)
    (hcurl : ME 1 1 - ME 0 2 ≠ 0) (hdt : MB 2 0 ≠ 0)
    (h0 : ME 2 2 - ME 1 3 + MB 0 0 = 0) (h1 : ME 0 3 - ME 2 1 + MB 1 0 = 0)
    (h2 : ME 1 1 - ME 0 2 + MB 2 0 = 0) (hd : MB 0 1 + MB 1 2 + MB 2 3 = 0) :
    E_field ≠ 0 ∧ B_field ≠ 0 ∧ spatialCurl3 E_field ≠ 0 ∧ temporalDeriv3 B_field ≠ 0 ∧
      (emFieldTwoForm E_field B_field hE hB).IsClosed := by
  have hc : spatialCurl3 E_field ≠ 0 := fun h ↦ hcurl <| by
    have h' := congrFun (congrFun h 0) 2; rwa [hEeq, spatialCurl3_vecLin3] at h'
  have ht : temporalDeriv3 B_field ≠ 0 := fun h ↦ hdt <| by
    have h' := congrFun (congrFun h 0) 2; rwa [hBeq, temporalDeriv3_vecLin3] at h'
  refine ⟨fun h ↦ hc (h.symm ▸ funext spatialCurl3_zero),
    fun h ↦ ht (h.symm ▸ funext temporalDeriv3_zero), hc, ht, ?_⟩
  rw [emFieldTwoForm_isClosed_iff]; intro x
  rw [hEeq, hBeq, spatialCurl3_vecLin3, temporalDeriv3_vecLin3, spatialDiv3_vecLin3]
  refine ⟨funext fun i ↦ ?_, hd⟩; fin_cases i <;> simp [h0, h1, h2]

/-- Smooth non-constant solution and separation witness for Minkowski Maxwell equations
(`E(t,x,y,z) = (0, x - t, 0)`, `B(t,x,y,z) = (0, 0, x - t)`). -/
theorem minkowski_maxwell_nonvacuity :
    let E_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ := fun p ↦ ![0, p 1 - p 0, 0]
    let B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ := fun p ↦ ![0, 0, p 1 - p 0]
    ∃ (hE : ContDiff ℝ ∞ E_field) (hB : ContDiff ℝ ∞ B_field),
      let F := emFieldTwoForm E_field B_field hE hB
      E_field ≠ 0 ∧ B_field ≠ 0 ∧ spatialCurl3 E_field ≠ 0 ∧ temporalDeriv3 B_field ≠ 0 ∧
      F.IsClosed ∧ (flatMinkowskiHodgeStar 3 (by decide : 2 + 2 = 4) F).IsClosed ∧
      ¬ (flatGalilean4.hodgeStar (p := 2) (q := 2) (by decide) F).IsClosed ∧
      ¬ (flatCarrollian4.hodgeStar (p := 2) (q := 2) (by decide) F).IsClosed := by
  intro E_field B_field
  let ME : Fin 3 → Fin 4 → ℝ := ![![0, 0, 0, 0], ![-1, 1, 0, 0], ![0, 0, 0, 0]]
  let MB : Fin 3 → Fin 4 → ℝ := ![![0, 0, 0, 0], ![0, 0, 0, 0], ![-1, 1, 0, 0]]
  have hEeq : E_field = vecLin3 ME := by
    ext p i; fin_cases i <;> simp [E_field, vecLin3, ME, Fin.sum_univ_four]; ring
  have hBeq : B_field = vecLin3 MB := by
    ext p i; fin_cases i <;> simp [B_field, vecLin3, MB, Fin.sum_univ_four]; ring
  have hc := vecLin3_common (hEeq ▸ contDiff_vecLin3 ME) (hBeq ▸ contDiff_vecLin3 MB) hEeq hBeq
    (by norm_num [ME]) (by norm_num [MB]) (by norm_num [ME, MB]) (by norm_num [ME, MB])
    (by norm_num [ME, MB]) (by norm_num [MB])
  refine ⟨_, _, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, ?_, ?_, ?_⟩
  · rw [minkowskiHodgeStar_emFieldTwoForm_isClosed_iff]; intro x
    rw [hEeq, hBeq, spatialDiv3_vecLin3, spatialCurl3_vecLin3, temporalDeriv3_vecLin3]
    exact ⟨by norm_num [ME], funext fun i ↦ by fin_cases i <;> norm_num [ME, MB]⟩
  · rw [galileanHodgeStar_emFieldTwoForm_isClosed_iff]; intro h0
    have h := congrFun (h0 0) 1; rw [hBeq, spatialCurl3_vecLin3] at h; norm_num [MB] at h
  · rw [carrollianHodgeStar_emFieldTwoForm_isClosed_iff]; intro h0
    have h := congrFun (h0 0).1 1; rw [hEeq, temporalDeriv3_vecLin3] at h; norm_num [ME] at h

/-- Smooth non-constant solution and separation witness for Galilean Maxwell equations
(`E(t,x,y,z) = (t + x + y, -x, 0)`, `B(t,x,y,z) = (0, 0, 2 t)`), also showing that Gauss's law
`div E = 0` is not implied by `dF = 0` and `d(*_G F) = 0`. -/
theorem galilean_maxwell_nonvacuity :
    let E_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ := fun p ↦ ![p 0 + p 1 + p 2, -p 1, 0]
    let B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ := fun p ↦ ![0, 0, 2 * p 0]
    ∃ (hE : ContDiff ℝ ∞ E_field) (hB : ContDiff ℝ ∞ B_field),
      let F := emFieldTwoForm E_field B_field hE hB
      E_field ≠ 0 ∧ B_field ≠ 0 ∧ spatialCurl3 E_field ≠ 0 ∧ temporalDeriv3 B_field ≠ 0 ∧
      spatialDiv3 E_field ≠ 0 ∧
      F.IsClosed ∧ (flatGalilean4.hodgeStar (p := 2) (q := 2) (by decide) F).IsClosed ∧
      ¬ (flatCarrollian4.hodgeStar (p := 2) (q := 2) (by decide) F).IsClosed ∧
      ¬ (flatMinkowskiHodgeStar 3 (by decide : 2 + 2 = 4) F).IsClosed := by
  intro E_field B_field
  let ME : Fin 3 → Fin 4 → ℝ := ![![1, 1, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 0]]
  let MB : Fin 3 → Fin 4 → ℝ := ![![0, 0, 0, 0], ![0, 0, 0, 0], ![2, 0, 0, 0]]
  have hEeq : E_field = vecLin3 ME := by
    ext p i; fin_cases i <;> simp [E_field, vecLin3, ME, Fin.sum_univ_four]
  have hBeq : B_field = vecLin3 MB := by
    ext p i; fin_cases i <;> simp [B_field, vecLin3, MB, Fin.sum_univ_four]
  have hc := vecLin3_common (hEeq ▸ contDiff_vecLin3 ME) (hBeq ▸ contDiff_vecLin3 MB) hEeq hBeq
    (by norm_num [ME]) (by norm_num [MB]) (by norm_num [ME, MB]) (by norm_num [ME, MB])
    (by norm_num [ME, MB]) (by norm_num [MB])
  have hdiv : spatialDiv3 E_field ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    rw [hEeq, spatialDiv3_vecLin3] at h; norm_num [ME] at h
  refine ⟨_, _, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hdiv, hc.2.2.2.2, ?_, ?_, ?_⟩
  · rw [galileanHodgeStar_emFieldTwoForm_isClosed_iff]; intro x
    rw [hBeq, spatialCurl3_vecLin3]; exact funext fun i ↦ by fin_cases i <;> norm_num [MB]
  · rw [carrollianHodgeStar_emFieldTwoForm_isClosed_iff]; intro h0
    have h := congrFun (h0 0).1 0; rw [hEeq, temporalDeriv3_vecLin3] at h; norm_num [ME] at h
  · rw [minkowskiHodgeStar_emFieldTwoForm_isClosed_iff]; intro h0
    have h := congrFun (h0 0).2 0
    rw [hEeq, hBeq, spatialCurl3_vecLin3, temporalDeriv3_vecLin3] at h; norm_num [ME, MB] at h

/-- Smooth non-constant solution and separation witness for Carrollian Maxwell equations
(`E(t,x,y,z) = (y, -x, 0)`, `B(t,x,y,z) = (0, 0, x + 2 t)`). -/
theorem carrollian_maxwell_nonvacuity :
    let E_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ := fun p ↦ ![p 2, -p 1, 0]
    let B_field : EuclideanSpace ℝ (Fin 4) → Fin 3 → ℝ := fun p ↦ ![0, 0, p 1 + 2 * p 0]
    ∃ (hE : ContDiff ℝ ∞ E_field) (hB : ContDiff ℝ ∞ B_field),
      let F := emFieldTwoForm E_field B_field hE hB
      E_field ≠ 0 ∧ B_field ≠ 0 ∧ spatialCurl3 E_field ≠ 0 ∧ temporalDeriv3 B_field ≠ 0 ∧
      F.IsClosed ∧ (flatCarrollian4.hodgeStar (p := 2) (q := 2) (by decide) F).IsClosed ∧
      ¬ (flatGalilean4.hodgeStar (p := 2) (q := 2) (by decide) F).IsClosed ∧
      ¬ (flatMinkowskiHodgeStar 3 (by decide : 2 + 2 = 4) F).IsClosed := by
  intro E_field B_field
  let ME : Fin 3 → Fin 4 → ℝ := ![![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 0]]
  let MB : Fin 3 → Fin 4 → ℝ := ![![0, 0, 0, 0], ![0, 0, 0, 0], ![2, 1, 0, 0]]
  have hEeq : E_field = vecLin3 ME := by
    ext p i; fin_cases i <;> simp [E_field, vecLin3, ME, Fin.sum_univ_four]
  have hBeq : B_field = vecLin3 MB := by
    ext p i; fin_cases i <;> simp [B_field, vecLin3, MB, Fin.sum_univ_four]; ring
  have hc := vecLin3_common (hEeq ▸ contDiff_vecLin3 ME) (hBeq ▸ contDiff_vecLin3 MB) hEeq hBeq
    (by norm_num [ME]) (by norm_num [MB]) (by norm_num [ME, MB]) (by norm_num [ME, MB])
    (by norm_num [ME, MB]) (by norm_num [MB])
  refine ⟨_, _, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, ?_, ?_, ?_⟩
  · rw [carrollianHodgeStar_emFieldTwoForm_isClosed_iff]; intro x
    rw [hEeq, temporalDeriv3_vecLin3, spatialDiv3_vecLin3]
    exact ⟨funext fun i ↦ by fin_cases i <;> norm_num [ME], by norm_num [ME]⟩
  · rw [galileanHodgeStar_emFieldTwoForm_isClosed_iff]; intro h0
    have h := congrFun (h0 0) 1; rw [hBeq, spatialCurl3_vecLin3] at h; norm_num [MB] at h
  · rw [minkowskiHodgeStar_emFieldTwoForm_isClosed_iff]; intro h0
    have h := congrFun (h0 0).2 1
    rw [hEeq, hBeq, spatialCurl3_vecLin3, temporalDeriv3_vecLin3] at h; norm_num [ME, MB] at h

/-- Counterexample on flat `(1 + 3)` Galilei spacetime to the `-f` sign in Appendix A.3
(`\eqref{*GalOmega4}`): `*_G(dt ∧ dV) = +1 ≠ -1` at `x = 0` (`galileanHodgeStar_deg4`). -/
theorem galileanHodgeStar_deg4_source_sign_counterexample :
    (flatGalilean4.hodgeStar (by decide : 4 + 0 = 4) flatGalilean4.volumeForm).1 0 ≠
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 0)
        (Fin 0) (-1) := by
  have hval : (flatGalilean4.hodgeStar (by decide : 4 + 0 = 4) flatGalilean4.volumeForm).1 0 =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 0)
        (Fin 0) 1 := by
    refine galileanHodgeStar_deg4 flatGalilean4 (flatGalilean4_adaptedBasis 0)
      flatGalilean4.volumeForm 1 ?_
    rw [one_smul, GalileanManifold.coe_volumeForm,
      flatGalilean4.volumeFormAt_eq_of_adapted (flatGalilean4_adaptedBasis 0),
      frameVolumeForm_eq_wedge_spatialVol3]
  intro hneg; rw [hval] at hneg
  have h0 := congrArg (fun φ ↦ φ Fin.elim0) hneg
  simp only [ContinuousAlternatingMap.constOfIsEmpty_apply] at h0; norm_num at h0

end FlatMaxwell3Plus1

end Papers.arxiv_2206_09788
