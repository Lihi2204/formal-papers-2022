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

public import PaperLib.Geometry.Manifold.FrameVolume
public import PaperLib.Geometry.Manifold.GalileanStructure
public import PaperLib.Geometry.Manifold.CarrollianStructure
public import PaperLib.Geometry.Manifold.ChartForm
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.Orientation.TopForm

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Galilean Manifolds, Adapted Frames, and Canonical Volume Tensors

This module recalls the shared differential-geometric infrastructure from
`PaperLib.Geometry.Manifold.{FrameVolume,GalileanStructure,CarrollianStructure}` (including the
smoothness helpers `contMDiffAt_adjugate_diag` and `contMDiffAt_of_sq_eq_div`) and proves the
adapted-frame matrix rank identities (Eq. (5), Eq. (8)) of Appendix A.1 of Fecko (2024).
-/

public section

noncomputable section

open Bundle Module Set TauCeti
open scoped ContDiff Manifold Matrix Topology exteriorPower

namespace Papers.arxiv_2206_09788

/-! ### 1. Covector Extraction and Frame Top Forms / Polyvectors -/

section LinearFrames

/-- The top-degree polyvector `e₀ ∧ e₁ ∧ ⋯ ∧ e_{d-1}` in `⋀[ℝ]^d V` associated to `e`. -/
public abbrev frameTopPolyvector := @ManifoldFrame.topPolyvector

/-- Transformation of `frameTopPolyvector` under a change of basis. -/
theorem frameTopPolyvector_changeOfBasis {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (e e' : Basis (Fin d) ℝ V) :
    frameTopPolyvector e' = (e.toMatrix e').det • frameTopPolyvector e :=
  ManifoldFrame.topPolyvector_changeOfBasis e e'

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- View a continuous alternating `1`-form on `V` as a continuous linear functional `V →L[ℝ] ℝ`. -/
@[expose] def covectorOfOneForm (α : V [⋀^Fin 1]→L[ℝ] ℝ) : V →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)).symm α

@[simp]
theorem covectorOfOneForm_apply (α : V [⋀^Fin 1]→L[ℝ] ℝ) (v : V) :
    covectorOfOneForm α v = α ![v] := by
  rw [covectorOfOneForm, ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply,
    Matrix.vec_single_eq_const]

/-- View a continuous linear functional `V →L[ℝ] ℝ` as a continuous alternating `1`-form. -/
@[expose] def oneFormOfCovector (φ : V →L[ℝ] ℝ) : V [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) φ

@[simp]
theorem oneFormOfCovector_apply (φ : V →L[ℝ] ℝ) (v : Fin 1 → V) :
    oneFormOfCovector φ v = φ (v 0) :=
  ContinuousAlternatingMap.ofSubsingleton_apply_apply (f := φ) (x := v) (i := (0 : Fin 1))

@[simp]
theorem covectorOfOneForm_oneFormOfCovector (φ : V →L[ℝ] ℝ) :
    covectorOfOneForm (oneFormOfCovector φ) = φ := by
  ext v; simp

@[simp]
theorem oneFormOfCovector_covectorOfOneForm (α : V [⋀^Fin 1]→L[ℝ] ℝ) :
    oneFormOfCovector (covectorOfOneForm α) = α := by
  ext v
  have hv : v = ![v 0] := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
  rw [hv]; simp

variable [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]

/-- The continuous dual basis `e.dualBasis` as a `Basis (Fin d) ℝ (V →L[ℝ] ℝ)`. -/
public abbrev continuousDualBasis := @ManifoldFrame.continuousDualBasis

/-- Evaluation of `continuousDualBasis e a` on `v` equals `e.repr v a`. -/
theorem continuousDualBasis_apply {d : ℕ} (e : Basis (Fin d) ℝ V) (a : Fin d) (v : V) :
    continuousDualBasis e a v = e.repr v a :=
  ManifoldFrame.continuousDualBasis_apply e a v

/-- Coordinate `a` of `φ` in `continuousDualBasis e` equals `φ (e a)`. -/
theorem continuousDualBasis_repr {d : ℕ} (e : Basis (Fin d) ℝ V) (φ : V →L[ℝ] ℝ) (a : Fin d) :
    (continuousDualBasis e).repr φ a = φ (e a) :=
  ManifoldFrame.continuousDualBasis_repr e φ a

/-- Expansion of `continuousDualBasis eHat a` in terms of `continuousDualBasis e c`. -/
theorem continuousDualBasis_changeOfBasis {d : ℕ} (e eHat : Basis (Fin d) ℝ V) (a : Fin d) :
    continuousDualBasis eHat a = ∑ c, (eHat.toMatrix e) a c • continuousDualBasis e c :=
  ManifoldFrame.continuousDualBasis_changeOfBasis e eHat a

/-- The top-degree alternating form `e⁰ ∧ e¹ ∧ ⋯ ∧ e^{d-1}` associated to a basis `e`. -/
public abbrev frameVolumeForm := @ManifoldFrame.volumeForm

/-- `frameVolumeForm e` evaluates to `1` on the frame `e` itself. -/
theorem frameVolumeForm_apply_self {d : ℕ} (e : Basis (Fin d) ℝ V) :
    frameVolumeForm e e = 1 :=
  ManifoldFrame.volumeForm_apply_self e

/-- Evaluation of `frameVolumeForm e` on an arbitrary `d`-tuple of vectors as a determinant. -/
theorem frameVolumeForm_apply {d : ℕ} (e : Basis (Fin d) ℝ V) (v : Fin d → V) :
    frameVolumeForm e v = (e.toMatrix v).det :=
  ManifoldFrame.volumeForm_apply e v

/-- A frame volume form `frameVolumeForm e` is never zero. -/
theorem frameVolumeForm_ne_zero {d : ℕ} (e : Basis (Fin d) ℝ V) :
    frameVolumeForm e ≠ 0 :=
  ManifoldFrame.volumeForm_ne_zero e

/-- Transformation of `frameVolumeForm` under a change of basis. -/
theorem frameVolumeForm_changeOfBasis {d : ℕ} (e e' : Basis (Fin d) ℝ V) :
    frameVolumeForm e' = (e.toMatrix e').det⁻¹ • frameVolumeForm e :=
  ManifoldFrame.volumeForm_changeOfBasis e e'

/-- The dual top-degree alternating form on `V →L[ℝ] ℝ` representing `e₀ ∧ e₁ ∧ ⋯ ∧ e_{d-1}`. -/
public abbrev frameDualTopForm := @ManifoldFrame.dualTopForm

/-- `frameDualTopForm e` evaluates to `1` on `continuousDualBasis e`. -/
theorem frameDualTopForm_apply_self {d : ℕ} (e : Basis (Fin d) ℝ V) :
    frameDualTopForm e (continuousDualBasis e) = 1 :=
  ManifoldFrame.dualTopForm_apply_self e

/-- Evaluation of `frameDualTopForm e` on a `d`-tuple of covectors as a pairing determinant. -/
theorem frameDualTopForm_apply {d : ℕ} (e : Basis (Fin d) ℝ V) (α : Fin d → (V →L[ℝ] ℝ)) :
    frameDualTopForm e α = (Matrix.of fun i j : Fin d ↦ α j (e i)).det :=
  ManifoldFrame.dualTopForm_apply e α

/-- Transformation of `frameDualTopForm` under a change of basis. -/
theorem frameDualTopForm_changeOfBasis {d : ℕ} (e e' : Basis (Fin d) ℝ V) :
    frameDualTopForm e' = (e.toMatrix e').det • frameDualTopForm e :=
  ManifoldFrame.dualTopForm_changeOfBasis e e'

/-- Diagonal adjugate identity for `C * diag(0, Iₙ) * Cᵀ`. -/
theorem adjugate_diag_entry_eq {n : ℕ} (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hC : IsUnit C.det) :
    let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.diagonal (fun a : Fin (n + 1) ↦ if a = 0 then 0 else 1)
    let H := C * D * Cᵀ
    let A := C⁻¹
    ∀ a : Fin (n + 1), H.adjugate a a = (C.det) ^ 2 * (A 0 a) ^ 2 :=
  ManifoldFrame.adjugate_diag_entry_eq C hC

/-- Smoothness of a diagonal adjugate entry when all matrix entries are smooth at `x₀`. -/
theorem contMDiffAt_adjugate_diag {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {n : ℕ} {Hmat : M → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {x₀ : M}
    (hH : ∀ i j, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ Hmat y i j) x₀) (a₀ : Fin (n + 1)) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ (Hmat y).adjugate a₀ a₀) x₀ :=
  ManifoldFrame.contMDiffAt_adjugate_diag hH a₀

/-- Smoothness of a non-vanishing function `φ` satisfying `q * φ ^ 2 = u ^ 2` near `x₀`. -/
theorem contMDiffAt_of_sq_eq_div {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {φ u q : M → ℝ} {x₀ : M}
    (hu : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ u x₀) (hq : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ q x₀)
    (hu₀ : u x₀ ≠ 0) (hq₀ : 0 < q x₀)
    (hsq : ∀ᶠ y in 𝓝 x₀, q y * (φ y) ^ 2 = (u y) ^ 2)
    (hsign : ∀ᶠ y in 𝓝 x₀, (0 < φ y ↔ 0 < φ x₀)) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ φ x₀ :=
  ManifoldFrame.contMDiffAt_of_sq_eq_div hu hq hu₀ hq₀ hsq hsign

end LinearFrames

/-! ### 2. Homogeneous Galilei and Carroll Groups -/

section BlockMatrices

variable {n : ℕ}

/-- A `(n + 1) × (n + 1)` real matrix `A` belongs to the homogeneous Galilei group `Gal(n)`. -/
public abbrev IsGalileanGroupMatrix := @DifferentialGeometry.IsGalileanGroupMatrix

/-- Every homogeneous Galilei group matrix has unit determinant (`det A = 1`). -/
theorem isGalileanGroupMatrix_det {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : IsGalileanGroupMatrix A) : A.det = 1 :=
  DifferentialGeometry.isGalileanGroupMatrix_det hA

/-- The identity matrix lies in `Gal(n)`. -/
theorem isGalileanGroupMatrix_one :
    IsGalileanGroupMatrix (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  DifferentialGeometry.isGalileanGroupMatrix_one

/-- `Gal(n)` is closed under matrix multiplication. -/
theorem isGalileanGroupMatrix_mul {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : IsGalileanGroupMatrix A) (hB : IsGalileanGroupMatrix B) :
    IsGalileanGroupMatrix (A * B) :=
  DifferentialGeometry.isGalileanGroupMatrix_mul hA hB

/-- `Gal(n)` is closed under matrix inversion. -/
theorem isGalileanGroupMatrix_inv {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : IsGalileanGroupMatrix A) : IsGalileanGroupMatrix A⁻¹ :=
  DifferentialGeometry.isGalileanGroupMatrix_inv hA

/-- The homogeneous Galilei group `Gal(n)` as a subgroup of `GL (Fin (n + 1)) ℝ`. -/
public abbrev galileiGroup := DifferentialGeometry.galileiGroup

/-- Membership characterization of `galileiGroup n` via `IsGalileanGroupMatrix`. -/
theorem mem_galileiGroup_iff (g : GL (Fin (n + 1)) ℝ) :
    g ∈ galileiGroup n ↔ IsGalileanGroupMatrix g.val :=
  DifferentialGeometry.mem_galileiGroup_iff g

/-- A `(n + 1) × (n + 1)` real matrix `A` belongs to the homogeneous Carroll group `Carr(n)`. -/
public abbrev IsCarrollianGroupMatrix := @DifferentialGeometry.IsCarrollianGroupMatrix

theorem isCarrollianGroupMatrix_iff (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsCarrollianGroupMatrix A ↔
      A 0 0 = 1 ∧ (∀ i : Fin n, A i.succ 0 = 0) ∧
        (let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ A i.succ j.succ
         Rᵀ * R = 1 ∧ R.det = 1) :=
  DifferentialGeometry.isCarrollianGroupMatrix_iff A

/-- Every homogeneous Carroll group matrix has unit determinant (`det A = 1`). -/
theorem isCarrollianGroupMatrix_det {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : IsCarrollianGroupMatrix A) : A.det = 1 :=
  DifferentialGeometry.isCarrollianGroupMatrix_det hA

/-- The identity matrix lies in `Carr(n)`. -/
theorem isCarrollianGroupMatrix_one (n : ℕ) :
    IsCarrollianGroupMatrix (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  DifferentialGeometry.isCarrollianGroupMatrix_one n

/-- `Carr(n)` is closed under matrix multiplication. -/
theorem isCarrollianGroupMatrix_mul {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : IsCarrollianGroupMatrix A) (hB : IsCarrollianGroupMatrix B) :
    IsCarrollianGroupMatrix (A * B) :=
  DifferentialGeometry.isCarrollianGroupMatrix_mul hA hB

/-- `Carr(n)` is closed under matrix inversion. -/
theorem isCarrollianGroupMatrix_inv {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : IsCarrollianGroupMatrix A) : IsCarrollianGroupMatrix A⁻¹ :=
  DifferentialGeometry.isCarrollianGroupMatrix_inv hA

/-- The homogeneous Carroll group `Carr(n)` as a subgroup of `GL (Fin (n + 1)) ℝ`. -/
public abbrev carrollGroup := DifferentialGeometry.carrollGroup

/-- Membership characterization of `carrollGroup n` via `IsCarrollianGroupMatrix`. -/
theorem mem_carrollGroup_iff (g : GL (Fin (n + 1)) ℝ) :
    g ∈ carrollGroup n ↔ IsCarrollianGroupMatrix (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  DifferentialGeometry.mem_carrollGroup_iff g

end BlockMatrices

/-! ### 3. Oriented Galilean Manifolds -/

section Galilean

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [FiniteDimensional ℝ E]

/-- A basis `e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)` is adapted to `(ξ, h, o)` at `x`. -/
public abbrev IsGalileanAdaptedBasisAt := @DifferentialGeometry.IsGalileanAdaptedBasisAt

/-- An oriented `(1 + n)`-dimensional Galilean manifold `(M, ξ, h, o)`. -/
public abbrev GalileanManifold := @DifferentialGeometry.GalileanManifold

variable {M : Type*} {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Characterization of Galilean-adapted bases via `Gal(n)` change-of-basis matrices. -/
theorem isGalileanAdaptedBasisAt_iff_changeOfBasis {n : ℕ} {xi : SmoothForm I M ℝ 1}
    {h : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    {o : Manifold.Orientation I M (Fin (n + 1))} {x : M}
    {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt xi h o x e)
    (eHat : Basis (Fin (n + 1)) ℝ (TangentSpace I x)) :
    IsGalileanAdaptedBasisAt xi h o x eHat ↔ IsGalileanGroupMatrix (e.toMatrix eHat) :=
  DifferentialGeometry.isGalileanAdaptedBasisAt_iff_changeOfBasis he eHat

namespace GalileanManifold

/-- In any Galilean-adapted basis, `h(eᵃ, eᵇ) = diag(0, Iₙ)`. -/
theorem h_adapted {n : ℕ} {o : Manifold.Orientation I M (Fin (n + 1))}
    (G : GalileanManifold I M o) {x : M} {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e) (a b : Fin (n + 1)) :
    G.h x (continuousDualBasis e a) (continuousDualBasis e b) =
      if a = b ∧ a ≠ 0 then 1 else 0 :=
  DifferentialGeometry.GalileanManifold.h_adapted G he a b

/-- Construct an oriented Galilean manifold `(M, ξ, h, o)` from a positive-semidefinite cometric.
-/
public abbrev ofPosSemidef := @DifferentialGeometry.GalileanManifold.ofPosSemidef

variable {n : ℕ} {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)

/-- The canonical top-degree alternating form `ω_x = e⁰ ∧ e¹ ∧ ⋯ ∧ eⁿ` at `x ∈ M`. -/
public abbrev volumeFormAt (x : M) : TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  DifferentialGeometry.GalileanManifold.volumeFormAt G x

/-- `volumeFormAt` is independent of the choice of right-handed adapted basis at `x`. -/
theorem volumeFormAt_eq_of_adapted {x : M} {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e) :
    GalileanManifold.volumeFormAt G x = frameVolumeForm e :=
  DifferentialGeometry.GalileanManifold.volumeFormAt_eq_of_adapted G he

/-- `volumeFormAt` vanishes nowhere on `M`. -/
theorem volumeFormAt_ne_zero (x : M) : GalileanManifold.volumeFormAt G x ≠ 0 :=
  DifferentialGeometry.GalileanManifold.volumeFormAt_ne_zero G x

/-- The canonical dual top-degree alternating form representing `ω̃_x = e₀ ∧ e₁ ∧ ⋯ ∧ eⁿ`. -/
public abbrev dualTopFormAt (x : M) : (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  DifferentialGeometry.GalileanManifold.dualTopFormAt G x

/-- `dualTopFormAt` is independent of the choice of right-handed adapted basis at `x`. -/
theorem dualTopFormAt_eq_of_adapted {x : M} {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e) :
    GalileanManifold.dualTopFormAt G x = frameDualTopForm e :=
  DifferentialGeometry.GalileanManifold.dualTopFormAt_eq_of_adapted G he

/-- The canonical top-degree polyvector `ω̃_x = e₀ ∧ e₁ ∧ ⋯ ∧ eⁿ` in `⋀[ℝ]^{n+1} T_x M`. -/
public abbrev topPolyvectorAt (x : M) : ⋀[ℝ]^(n + 1) (TangentSpace I x) :=
  DifferentialGeometry.GalileanManifold.topPolyvectorAt G x

/-- `topPolyvectorAt` is independent of the choice of right-handed adapted basis at `x`. -/
theorem topPolyvectorAt_eq_of_adapted {x : M} {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e) :
    GalileanManifold.topPolyvectorAt G x = frameTopPolyvector e :=
  DifferentialGeometry.GalileanManifold.topPolyvectorAt_eq_of_adapted G he

/-- Smoothness of the canonical Galilean top-degree form `volumeFormAt`. -/
theorem isSmoothForm_volumeFormAt : IsSmoothForm I ∞ (GalileanManifold.volumeFormAt G) :=
  DifferentialGeometry.GalileanManifold.isSmoothForm_volumeFormAt G

/-- The canonical global volume `(n + 1)`-form `ω` of `(M, ξ, h, o)`. -/
public abbrev volumeForm : SmoothForm I M ℝ (n + 1) :=
  DifferentialGeometry.GalileanManifold.volumeForm G

/-- Coercion of `GalileanManifold.volumeForm G` to a rough form equals `volumeFormAt G`. -/
theorem coe_volumeForm :
    (GalileanManifold.volumeForm G : RoughForm I M ℝ (n + 1)) =
      GalileanManifold.volumeFormAt G :=
  DifferentialGeometry.GalileanManifold.coe_volumeForm G

/-- The orientation induced by `ω` agrees with `o`. -/
theorem orientation_ofTopForm_volumeForm :
    Manifold.Orientation.ofTopForm (o.card_eq.symm.trans (Fintype.card_fin (n + 1)))
      (GalileanManifold.volumeFormAt G)
      ((GalileanManifold.isSmoothForm_volumeFormAt G).of_le (by simp))
      (GalileanManifold.volumeFormAt_ne_zero G) = o :=
  DifferentialGeometry.GalileanManifold.orientation_ofTopForm_volumeForm G

/-- The derived canonical type-`(0, 2)` tensor field `k := ξ ⊗ ξ` on a Galilean manifold. -/
public abbrev kTensor (x : M) (v w : TangentSpace I x) : ℝ :=
  DifferentialGeometry.GalileanManifold.kTensor G x v w

/-- In any Galilean-adapted basis `(e₀, e₁, …, eₙ)`, `k(eₐ, e_b) = diag(1, 0, …, 0)`. -/
theorem kTensor_adapted {x : M} {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e) (a b : Fin (n + 1)) :
    GalileanManifold.kTensor G x (e a) (e b) = if a = 0 ∧ b = 0 then 1 else 0 :=
  DifferentialGeometry.GalileanManifold.kTensor_adapted G he a b

/-- Smoothness of the canonical type-`(0, 2)` tensor field `k = ξ ⊗ ξ`. -/
theorem kTensor_smooth (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (i j : Fin (n + 1)) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ @dite ℝ (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
      (Classical.propDecidable _)
      (fun hy ↦ GalileanManifold.kTensor G y
        ((trivializationAt E (TangentSpace I) x₀).basisAt b hy i)
        ((trivializationAt E (TangentSpace I) x₀).basisAt b hy j)) (fun _ ↦ 0)) x₀ :=
  DifferentialGeometry.GalileanManifold.kTensor_smooth G x₀ b i j

/-- In any Galilean-adapted basis `(e₀, e₁, …, eₙ)`, the matrix of `h_x` has rank `n`
(`Eq. (5)`). -/
theorem h_matrix_rank {x : M} {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e) :
    Matrix.rank (Matrix.of fun a b : Fin (n + 1) ↦
      G.h x (continuousDualBasis e a) (continuousDualBasis e b)) = n := by
  classical
  let d : Fin (n + 1) → ℝ := fun a ↦ if a = 0 then 0 else 1
  have hmat : (Matrix.of fun a b : Fin (n + 1) ↦
      G.h x (continuousDualBasis e a) (continuousDualBasis e b)) = Matrix.diagonal d := by
    ext a b
    rw [Matrix.of_apply, G.h_adapted he a b, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; by_cases ha : a = 0 <;> simp [d, ha]
    · simp [hab]
  rw [hmat, Matrix.rank_diagonal]
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin n)
  exact
    ⟨fun ⟨a, ha⟩ ↦ Fin.pred a (fun h0 ↦ ha (by simp [d, h0])),
      fun k ↦ ⟨k.succ, by simp [d, Fin.succ_ne_zero]⟩,
      fun ⟨a, ha⟩ ↦ Subtype.ext (Fin.succ_pred a (fun h0 ↦ ha (by simp [d, h0]))),
      fun k ↦ Fin.pred_succ k⟩

/-- In any Galilean-adapted basis `(e₀, e₁, …, eₙ)`, the matrix of `k_x = (ξ ⊗ ξ)_x` has rank `1`
(`Eq. (8)`). -/
theorem kTensor_matrix_rank {x : M} {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e) :
    Matrix.rank (Matrix.of fun a b : Fin (n + 1) ↦ GalileanManifold.kTensor G x (e a) (e b)) =
      1 := by
  classical
  let d : Fin (n + 1) → ℝ := fun a ↦ if a = 0 then 1 else 0
  have hmat : (Matrix.of fun a b : Fin (n + 1) ↦ GalileanManifold.kTensor G x (e a) (e b)) =
      Matrix.diagonal d := by
    ext a b
    rw [Matrix.of_apply, GalileanManifold.kTensor_adapted G he a b, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; by_cases ha : a = 0 <;> simp [d, ha]
    · have h0 : ¬(a = 0 ∧ b = 0) := fun ⟨ha, hb⟩ ↦ hab (ha.trans hb.symm)
      simp [hab, h0]
  rw [hmat, Matrix.rank_diagonal]
  have : Unique {a : Fin (n + 1) // d a ≠ 0} :=
    { default := ⟨0, by simp [d]⟩
      uniq := fun ⟨a, ha⟩ ↦ Subtype.ext (by_contra fun h0 ↦ ha (by simp [d, h0])) }
  exact Fintype.card_unique

end GalileanManifold

end Galilean

end Papers.arxiv_2206_09788
