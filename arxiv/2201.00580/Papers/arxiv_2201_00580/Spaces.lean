module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. E. Chorfi, G. El Guermai, L. Maniar, W.
   Zouhair, "Identification of source terms in wave equation with dynamic boundary conditions",
   arXiv:2201.00580, https://arxiv.org/abs/2201.00580, DOI: https://doi.org/10.1002/mma.8556.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.FourierPlancherel
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.LinearPMap
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Spaces and Operators for Wave Equations with Dynamic Boundary Conditions

Canonical Hilbert spaces $\mathbb{L}^2$, $\mathbb{L}^2_T$, $\mathbb{H}^1$, $\mathbb{H}^2$, and
$\mathcal{H}_{\mathrm{en}} = \mathbb{H}^1 \times \mathbb{L}^2$, together with the spatial
differential operator $\mathcal{B}$, its coercive/dissipative shift $\mathcal{B}_0$, the
skew-adjoint energy operator $\mathcal{A}_0$, the bounded perturbation $\mathcal{P}$, and the
system operator $\mathcal{A} = \mathcal{P} + \mathcal{A}_0$ on $\mathcal{H}_{\mathrm{en}}$.

## Main declarations

* `Papers.arxiv_2201_00580.L2Space`, `Papers.arxiv_2201_00580.L2TSpace`: the spatial and
  space-time Hilbert spaces $\mathbb{L}^2 = L^2(0, l) \times \mathbb{R}^2$ and
  $\mathbb{L}^2_T = L^2((0, T) \times (0, l)) \times L^2(0, T)$.
* `Papers.arxiv_2201_00580.H1Space`, `Papers.arxiv_2201_00580.H2Space`: the dynamic trace
  Sobolev spaces $\mathbb{H}^1$ and $\mathbb{H}^2$ embedded in $H^k(0, l) \times \mathbb{R}^2$.
* `Papers.arxiv_2201_00580.HEn`: the energy phase space $\mathcal{H}_{\mathrm{en}}$.
* `Papers.arxiv_2201_00580.b0Op`, `Papers.arxiv_2201_00580.bOp`,
  `Papers.arxiv_2201_00580.a0Op`, `Papers.arxiv_2201_00580.pertOp`,
  `Papers.arxiv_2201_00580.aOp`: the spatial and phase-space operators.

## Source correspondence

* `Identification_wave_arxiv_v1.tex` (`sec2`, L97–L124):
  definitions of $\mathbb{L}^2$, $\mathbb{L}^2_T$, $\mathbb{H}^1$, $\mathbb{H}^2$,
  $\mathcal{H}_{\mathrm{en}}$, $\mathcal{B}$, and $\mathcal{A}$.

## Formalization Notes

* At line 119 of `Identification_wave_arxiv_v1.tex`, $\mathcal{A}$ is written as a map
  $D(\mathcal{A}) \subset \mathbb{L}^2 \to \mathbb{L}^2$, whereas $\mathcal{A}$ acts on
  $\mathcal{H}_{\mathrm{en}} = \mathbb{H}^1 \times \mathbb{L}^2$ with domain
  $D(\mathcal{A}) = \mathbb{H}^2 \times \mathbb{H}^1$
  (formalized here on $\mathcal{H}_{\mathrm{en}}$).
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2201_00580

open TauCeti

/-- Open spatial interval `(0, l)` as a `TopologicalSpace.Opens ℝ`. -/
abbrev spatialOpens (l : ℝ) : Opens ℝ := ⟨Ioo 0 l, isOpen_Ioo⟩

theorem coe_spatialOpens (l : ℝ) : (spatialOpens l : Set ℝ) = Ioo 0 l := rfl

/-- Open time interval `(0, T)` as a `TopologicalSpace.Opens ℝ`. -/
abbrev timeOpens (T : ℝ) : Opens ℝ := ⟨Ioo 0 T, isOpen_Ioo⟩

theorem coe_timeOpens (T : ℝ) : (timeOpens T : Set ℝ) = Ioo 0 T := rfl

/-- Ambient 1D `L²(0, l)` space. -/
abbrev SpatialL2 (l : ℝ) : Type := Lp ℝ 2 (volume.restrict (Ioo 0 l))

/-- Boundary trace pair `ℝ²` equipped with the Euclidean `ℓ²` inner product. -/
abbrev BoundaryR2 : Type := WithLp 2 (ℝ × ℝ)

/-- State space `𝕃² = L²(0, l) × ℝ²` with its Hilbert product inner product. -/
abbrev L2Space (l : ℝ) : Type := WithLp 2 (SpatialL2 l × BoundaryR2)

/-- Ambient 1D `L²(0, T)` space. -/
abbrev TimeL2 (T : ℝ) : Type := Lp ℝ 2 (volume.restrict (Ioo 0 T))

/-- Ambient space-time `L²((0, T) × (0, l))` space. -/
abbrev SpaceTimeL2 (T l : ℝ) : Type :=
  Lp ℝ 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l)))

/-- Source control Hilbert space `𝕃²_T = L²((0, T) × (0, l)) × L²(0, T)`. -/
abbrev L2TSpace (T l : ℝ) : Type := WithLp 2 (SpaceTimeL2 T l × TimeL2 T)

/-- Constructor for elements of `𝕃²`. -/
def mkL2 {l : ℝ} (y : SpatialL2 l) (a b : ℝ) : L2Space l :=
  WithLp.toLp 2 (y, WithLp.toLp 2 (a, b))

/-- Bulk `L²(0, l)` component of an element of `𝕃²`. -/
def l2Bulk {l : ℝ} (Y : L2Space l) : SpatialL2 l := (WithLp.ofLp Y).1

/-- Left boundary value `a` of an element of `𝕃²`. -/
def l2Left {l : ℝ} (Y : L2Space l) : ℝ := (WithLp.ofLp (WithLp.ofLp Y).2).1

/-- Right boundary value `b` of an element of `𝕃²`. -/
def l2Right {l : ℝ} (Y : L2Space l) : ℝ := (WithLp.ofLp (WithLp.ofLp Y).2).2

@[simp]
theorem l2Bulk_mkL2 {l : ℝ} (y : SpatialL2 l) (a b : ℝ) : l2Bulk (mkL2 y a b) = y := by
  rw [l2Bulk, mkL2]

@[simp]
theorem l2Left_mkL2 {l : ℝ} (y : SpatialL2 l) (a b : ℝ) : l2Left (mkL2 y a b) = a := by
  rw [l2Left, mkL2]

@[simp]
theorem l2Right_mkL2 {l : ℝ} (y : SpatialL2 l) (a b : ℝ) : l2Right (mkL2 y a b) = b := by
  rw [l2Right, mkL2]

theorem l2Space_ext {l : ℝ} {Y Z : L2Space l} (h1 : l2Bulk Y = l2Bulk Z)
    (h2 : l2Left Y = l2Left Z) (h3 : l2Right Y = l2Right Z) : Y = Z := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext h1
  apply WithLp.ofLp_injective 2
  exact Prod.ext h2 h3

/-- Bulk projection `𝕃² →L[ℝ] L²(0, l)`. -/
def l2BulkL (l : ℝ) : L2Space l →L[ℝ] SpatialL2 l :=
  WithLp.fstL 2 ℝ (SpatialL2 l) BoundaryR2

/-- Left boundary projection `𝕃² →L[ℝ] ℝ`. -/
def l2LeftL (l : ℝ) : L2Space l →L[ℝ] ℝ :=
  (WithLp.fstL 2 ℝ ℝ ℝ).comp (WithLp.sndL 2 ℝ (SpatialL2 l) BoundaryR2)

/-- Right boundary projection `𝕃² →L[ℝ] ℝ`. -/
def l2RightL (l : ℝ) : L2Space l →L[ℝ] ℝ :=
  (WithLp.sndL 2 ℝ ℝ ℝ).comp (WithLp.sndL 2 ℝ (SpatialL2 l) BoundaryR2)

@[simp]
theorem l2BulkL_apply {l : ℝ} (Y : L2Space l) : l2BulkL l Y = l2Bulk Y := by
  rw [l2BulkL, WithLp.fstL_apply, l2Bulk]; rfl

@[simp]
theorem l2LeftL_apply {l : ℝ} (Y : L2Space l) : l2LeftL l Y = l2Left Y := by
  rw [l2LeftL, ContinuousLinearMap.comp_apply, WithLp.sndL_apply, WithLp.fstL_apply, l2Left]; rfl

@[simp]
theorem l2RightL_apply {l : ℝ} (Y : L2Space l) : l2RightL l Y = l2Right Y := by
  rw [l2RightL, ContinuousLinearMap.comp_apply, WithLp.sndL_apply, WithLp.sndL_apply, l2Right]; rfl

@[simp]
theorem l2Bulk_zero {l : ℝ} : l2Bulk (0 : L2Space l) = 0 := by rw [l2Bulk]; rfl

@[simp]
theorem l2Left_zero {l : ℝ} : l2Left (0 : L2Space l) = 0 := by rw [l2Left]; rfl

@[simp]
theorem l2Right_zero {l : ℝ} : l2Right (0 : L2Space l) = 0 := by rw [l2Right]; rfl

@[simp]
theorem l2Bulk_neg {l : ℝ} (Y : L2Space l) : l2Bulk (-Y) = -l2Bulk Y := by
  rw [← l2BulkL_apply, map_neg, l2BulkL_apply]

@[simp]
theorem l2Left_neg {l : ℝ} (Y : L2Space l) : l2Left (-Y) = -l2Left Y := by
  rw [← l2LeftL_apply, map_neg, l2LeftL_apply]

@[simp]
theorem l2Right_neg {l : ℝ} (Y : L2Space l) : l2Right (-Y) = -l2Right Y := by
  rw [← l2RightL_apply, map_neg, l2RightL_apply]

@[simp]
theorem l2Bulk_add {l : ℝ} (Y Z : L2Space l) : l2Bulk (Y + Z) = l2Bulk Y + l2Bulk Z := by
  rw [← l2BulkL_apply, map_add, l2BulkL_apply, l2BulkL_apply]

@[simp]
theorem l2Left_add {l : ℝ} (Y Z : L2Space l) : l2Left (Y + Z) = l2Left Y + l2Left Z := by
  rw [← l2LeftL_apply, map_add, l2LeftL_apply, l2LeftL_apply]

@[simp]
theorem l2Right_add {l : ℝ} (Y Z : L2Space l) : l2Right (Y + Z) = l2Right Y + l2Right Z := by
  rw [← l2RightL_apply, map_add, l2RightL_apply, l2RightL_apply]

@[simp]
theorem l2Bulk_sub {l : ℝ} (Y Z : L2Space l) : l2Bulk (Y - Z) = l2Bulk Y - l2Bulk Z := by
  rw [← l2BulkL_apply, map_sub, l2BulkL_apply, l2BulkL_apply]

@[simp]
theorem l2Left_sub {l : ℝ} (Y Z : L2Space l) : l2Left (Y - Z) = l2Left Y - l2Left Z := by
  rw [← l2LeftL_apply, map_sub, l2LeftL_apply, l2LeftL_apply]

@[simp]
theorem l2Right_sub {l : ℝ} (Y Z : L2Space l) : l2Right (Y - Z) = l2Right Y - l2Right Z := by
  rw [← l2RightL_apply, map_sub, l2RightL_apply, l2RightL_apply]

@[simp]
theorem l2Bulk_smul {l : ℝ} (c : ℝ) (Y : L2Space l) : l2Bulk (c • Y) = c • l2Bulk Y := by
  rw [← l2BulkL_apply, map_smul, l2BulkL_apply]

@[simp]
theorem l2Left_smul {l : ℝ} (c : ℝ) (Y : L2Space l) : l2Left (c • Y) = c * l2Left Y := by
  rw [← l2LeftL_apply, map_smul, l2LeftL_apply, smul_eq_mul]

@[simp]
theorem l2Right_smul {l : ℝ} (c : ℝ) (Y : L2Space l) : l2Right (c • Y) = c * l2Right Y := by
  rw [← l2RightL_apply, map_smul, l2RightL_apply, smul_eq_mul]

@[simp]
theorem mkL2_l2Bulk_l2Left_l2Right {l : ℝ} (Y : L2Space l) :
    mkL2 (l2Bulk Y) (l2Left Y) (l2Right Y) = Y := by
  apply l2Space_ext <;> simp

/-- Exact inner product formula on `𝕃²`:
`⟪(y, a, b), (z, c, d)⟫_{𝕃²} = ∫_{(0, l)} y z + a c + b d`. -/
theorem l2Space_inner_eq {l : ℝ} (Y Z : L2Space l) :
    ⟪Y, Z⟫_ℝ = (∫ x in Ioo 0 l, l2Bulk Y x * l2Bulk Z x) +
      l2Left Y * l2Left Z + l2Right Y * l2Right Z := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  have hcomm : (∫ a, (WithLp.ofLp Z).1 a * (WithLp.ofLp Y).1 a ∂volume.restrict (Ioo 0 l)) =
      ∫ x in Ioo 0 l, l2Bulk Y x * l2Bulk Z x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [hcomm]
  change (∫ x in Ioo 0 l, l2Bulk Y x * l2Bulk Z x) +
      (l2Left Z * l2Left Y + l2Right Z * l2Right Y) =
    (∫ x in Ioo 0 l, l2Bulk Y x * l2Bulk Z x) + l2Left Y * l2Left Z + l2Right Y * l2Right Z
  ring

/-- Squared norm formula on `𝕃²`. -/
theorem l2Space_norm_sq_eq {l : ℝ} (Y : L2Space l) :
    ‖Y‖ ^ 2 = ‖l2Bulk Y‖ ^ 2 + (l2Left Y) ^ 2 + (l2Right Y) ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [l2Bulk, l2Left, l2Right, WithLp.fst, WithLp.snd, Real.norm_eq_abs, sq_abs]
  ring

/-- Constructor for elements of `𝕃²_T`. -/
def mkL2T {T l : ℝ} (F : SpaceTimeL2 T l) (G : TimeL2 T) : L2TSpace T l :=
  WithLp.toLp 2 (F, G)

/-- Bulk space-time component of `W ∈ 𝕃²_T`. -/
def l2TFst {T l : ℝ} (W : L2TSpace T l) : SpaceTimeL2 T l := (WithLp.ofLp W).1

/-- Boundary time-source component of `W ∈ 𝕃²_T`. -/
def l2TSnd {T l : ℝ} (W : L2TSpace T l) : TimeL2 T := (WithLp.ofLp W).2

@[simp]
theorem l2TFst_mkL2T {T l : ℝ} (F : SpaceTimeL2 T l) (G : TimeL2 T) :
    l2TFst (mkL2T F G) = F := by rw [l2TFst, mkL2T]

@[simp]
theorem l2TSnd_mkL2T {T l : ℝ} (F : SpaceTimeL2 T l) (G : TimeL2 T) :
    l2TSnd (mkL2T F G) = G := by rw [l2TSnd, mkL2T]

theorem l2TSpace_ext {T l : ℝ} {W₁ W₂ : L2TSpace T l} (h1 : l2TFst W₁ = l2TFst W₂)
    (h2 : l2TSnd W₁ = l2TSnd W₂) : W₁ = W₂ := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext h1 h2

/-- Bulk space-time projection `𝕃²_T →L[ℝ] L²((0, T) × (0, l))`. -/
def l2TFstL (T l : ℝ) : L2TSpace T l →L[ℝ] SpaceTimeL2 T l :=
  WithLp.fstL 2 ℝ (SpaceTimeL2 T l) (TimeL2 T)

/-- Boundary time-source projection `𝕃²_T →L[ℝ] L²(0, T)`. -/
def l2TSndL (T l : ℝ) : L2TSpace T l →L[ℝ] TimeL2 T :=
  WithLp.sndL 2 ℝ (SpaceTimeL2 T l) (TimeL2 T)

@[simp]
theorem l2TFstL_apply {T l : ℝ} (W : L2TSpace T l) : l2TFstL T l W = l2TFst W := by
  rw [l2TFstL, WithLp.fstL_apply, l2TFst]; rfl

@[simp]
theorem l2TSndL_apply {T l : ℝ} (W : L2TSpace T l) : l2TSndL T l W = l2TSnd W := by
  rw [l2TSndL, WithLp.sndL_apply, l2TSnd]; rfl

@[simp]
theorem l2TFst_zero {T l : ℝ} : l2TFst (0 : L2TSpace T l) = 0 := by rw [l2TFst]; rfl

@[simp]
theorem l2TSnd_zero {T l : ℝ} : l2TSnd (0 : L2TSpace T l) = 0 := by rw [l2TSnd]; rfl

@[simp]
theorem l2TFst_neg {T l : ℝ} (W : L2TSpace T l) : l2TFst (-W) = -l2TFst W := by
  rw [← l2TFstL_apply, map_neg, l2TFstL_apply]

@[simp]
theorem l2TSnd_neg {T l : ℝ} (W : L2TSpace T l) : l2TSnd (-W) = -l2TSnd W := by
  rw [← l2TSndL_apply, map_neg, l2TSndL_apply]

@[simp]
theorem l2TFst_add {T l : ℝ} (W₁ W₂ : L2TSpace T l) :
    l2TFst (W₁ + W₂) = l2TFst W₁ + l2TFst W₂ := by
  rw [← l2TFstL_apply, map_add, l2TFstL_apply, l2TFstL_apply]

@[simp]
theorem l2TSnd_add {T l : ℝ} (W₁ W₂ : L2TSpace T l) :
    l2TSnd (W₁ + W₂) = l2TSnd W₁ + l2TSnd W₂ := by
  rw [← l2TSndL_apply, map_add, l2TSndL_apply, l2TSndL_apply]

@[simp]
theorem l2TFst_sub {T l : ℝ} (W₁ W₂ : L2TSpace T l) :
    l2TFst (W₁ - W₂) = l2TFst W₁ - l2TFst W₂ := by
  rw [← l2TFstL_apply, map_sub, l2TFstL_apply, l2TFstL_apply]

@[simp]
theorem l2TSnd_sub {T l : ℝ} (W₁ W₂ : L2TSpace T l) :
    l2TSnd (W₁ - W₂) = l2TSnd W₁ - l2TSnd W₂ := by
  rw [← l2TSndL_apply, map_sub, l2TSndL_apply, l2TSndL_apply]

@[simp]
theorem l2TFst_smul {T l : ℝ} (c : ℝ) (W : L2TSpace T l) :
    l2TFst (c • W) = c • l2TFst W := by
  rw [← l2TFstL_apply, map_smul, l2TFstL_apply]

@[simp]
theorem l2TSnd_smul {T l : ℝ} (c : ℝ) (W : L2TSpace T l) :
    l2TSnd (c • W) = c • l2TSnd W := by
  rw [← l2TSndL_apply, map_smul, l2TSndL_apply]

@[simp]
theorem mkL2T_l2TFst_l2TSnd {T l : ℝ} (W : L2TSpace T l) :
    mkL2T (l2TFst W) (l2TSnd W) = W := by
  apply l2TSpace_ext <;> simp

/-- Exact inner product formula on `𝕃²_T`. -/
theorem l2TSpace_inner_eq {T l : ℝ} (W₁ W₂ : L2TSpace T l) :
    ⟪W₁, W₂⟫_ℝ = ⟪l2TFst W₁, l2TFst W₂⟫_ℝ + ⟪l2TSnd W₁, l2TSnd W₂⟫_ℝ := by
  rw [WithLp.prod_inner_apply]; rfl

/-- Squared norm formula on `𝕃²_T`. -/
theorem l2TSpace_norm_sq_eq {T l : ℝ} (W : L2TSpace T l) :
    ‖W‖ ^ 2 = ‖l2TFst W‖ ^ 2 + ‖l2TSnd W‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; rfl

/-- Continuous linear map lifting `u ∈ W^{1,2}(0, l)` to `(u, u(0), u(l))`. -/
def h1TraceMapL {l : ℝ} (hl : 0 < l) :
    W1p volume (spatialOpens l) 2 →L[ℝ] WithLp 2 (W1p volume (spatialOpens l) 2 × BoundaryR2) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (W1p volume (spatialOpens l) 2)
    BoundaryR2).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ (W1p volume (spatialOpens l) 2)).prod
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
        (W1p.intervalTraceL hl)))

/-- Trace consistency map `(u, (a, b)) ↦ (a, b) - (u(0), u(l))` cutting out `ℍ¹`. -/
def h1TraceErrL {l : ℝ} (hl : 0 < l) :
    WithLp 2 (W1p volume (spatialOpens l) 2 × BoundaryR2) →L[ℝ] BoundaryR2 :=
  (WithLp.sndL 2 ℝ (W1p volume (spatialOpens l) 2) BoundaryR2) -
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
      ((W1p.intervalTraceL hl).comp
        (WithLp.fstL 2 ℝ (W1p volume (spatialOpens l) 2) BoundaryR2))

/-- Closed subspace `ℍ¹ = {(u, u(0), u(l)) ∈ H¹(0, l) × ℝ²}` inside `H¹(0, l) × ℓ²(ℝ²)`. -/
def h1Submodule {l : ℝ} (hl : 0 < l) :
    ClosedSubmodule ℝ (WithLp 2 (W1p volume (spatialOpens l) 2 × BoundaryR2)) where
  toSubmodule := LinearMap.ker (h1TraceErrL hl : _ →ₗ[ℝ] BoundaryR2)
  isClosed' := ContinuousLinearMap.isClosed_ker (h1TraceErrL hl)

/-- Hilbert space `ℍ¹ = {(u, u(0), u(l)) : u ∈ H¹(0, l)}` equipped with the product inner
product `⟪(u, u(0), u(l)), (v, v(0), v(l))⟫_{ℍ¹} = ⟪u, v⟫_{H¹} + u(0)v(0) + u(l)v(l)`. -/
def H1Space {l : ℝ} (hl : 0 < l) : Type := (h1Submodule hl).toSubmodule

instance {l : ℝ} (hl : 0 < l) : NormedAddCommGroup (H1Space hl) :=
  inferInstanceAs (NormedAddCommGroup (h1Submodule hl).toSubmodule)

instance {l : ℝ} (hl : 0 < l) : InnerProductSpace ℝ (H1Space hl) :=
  inferInstanceAs (InnerProductSpace ℝ (h1Submodule hl).toSubmodule)

instance {l : ℝ} (hl : 0 < l) : CompleteSpace (H1Space hl) :=
  inferInstanceAs (CompleteSpace (h1Submodule hl))

private def h1SubtypeL {l : ℝ} (hl : 0 < l) :
    H1Space hl →L[ℝ] WithLp 2 (W1p volume (spatialOpens l) 2 × BoundaryR2) :=
  (h1Submodule hl).toSubmodule.subtypeL

private def h1CodRestrict {l : ℝ} (hl : 0 < l)
    (f : W1p volume (spatialOpens l) 2 →L[ℝ]
      WithLp 2 (W1p volume (spatialOpens l) 2 × BoundaryR2))
    (hf : ∀ x, f x ∈ (h1Submodule hl).toSubmodule) :
    W1p volume (spatialOpens l) 2 →L[ℝ] H1Space hl :=
  f.codRestrict (h1Submodule hl).toSubmodule hf

private theorem h1SubtypeL_injective {l : ℝ} (hl : 0 < l) :
    Function.Injective (h1SubtypeL hl) :=
  Subtype.val_injective

private theorem h1TraceMapL_mem {l : ℝ} (hl : 0 < l) (u : W1p volume (spatialOpens l) 2) :
    h1TraceMapL hl u ∈ (h1Submodule hl).toSubmodule := by
  change h1TraceErrL hl (h1TraceMapL hl u) = 0
  dsimp only [h1TraceErrL, h1TraceMapL]
  rw [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
    WithLp.sndL_apply, WithLp.fstL_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_id', id_eq]
  simp only [WithLp.fst, WithLp.snd, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply, sub_self]

/-- Continuous linear map embedding `ℍ¹` into `H¹(0, l)` by extracting the first component. -/
def h1ToW1pL {l : ℝ} (hl : 0 < l) : H1Space hl →L[ℝ] W1p volume (spatialOpens l) 2 :=
  (WithLp.fstL 2 ℝ (W1p volume (spatialOpens l) 2) BoundaryR2).comp (h1SubtypeL hl)

/-- Continuous linear map lifting `u ∈ H¹(0, l)` to `(u, u(0), u(l)) ∈ ℍ¹`. -/
def w1pToH1L {l : ℝ} (hl : 0 < l) : W1p volume (spatialOpens l) 2 →L[ℝ] H1Space hl :=
  h1CodRestrict hl (h1TraceMapL hl) (h1TraceMapL_mem hl)

private theorem h1Space_snd_eq {l : ℝ} {hl : 0 < l} (u : H1Space hl) :
    (WithLp.ofLp (h1SubtypeL hl u)).2 =
      WithLp.toLp 2 (W1p.intervalTraceL hl (h1ToW1pL hl u)) := by
  have hu : h1TraceErrL hl (h1SubtypeL hl u) = 0 := LinearMap.mem_ker.1 u.2
  dsimp only [h1TraceErrL] at hu
  rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    WithLp.sndL_apply, WithLp.fstL_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, sub_eq_zero] at hu
  have hfst : h1ToW1pL hl u = (WithLp.ofLp (h1SubtypeL hl u)).1 := by rfl
  rw [hfst]
  exact hu

theorem h1ToW1pL_w1pToH1L {l : ℝ} (hl : 0 < l) (u : W1p volume (spatialOpens l) 2) :
    h1ToW1pL hl (w1pToH1L hl u) = u := by rfl

theorem w1pToH1L_h1ToW1pL {l : ℝ} (hl : 0 < l) (u : H1Space hl) :
    w1pToH1L hl (h1ToW1pL hl u) = u := by
  apply h1SubtypeL_injective hl
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact h1ToW1pL_w1pToH1L hl (h1ToW1pL hl u)
  · have hs1 := h1Space_snd_eq (w1pToH1L hl (h1ToW1pL hl u))
    have hs2 := h1Space_snd_eq u
    rw [h1ToW1pL_w1pToH1L] at hs1
    exact hs1.trans hs2.symm

/-- Continuous linear equivalence `H¹(0, l) ≃L[ℝ] ℍ¹`. -/
def w1pEquivH1 {l : ℝ} (hl : 0 < l) : W1p volume (spatialOpens l) 2 ≃L[ℝ] H1Space hl :=
  ContinuousLinearEquiv.equivOfInverse (w1pToH1L hl) (h1ToW1pL hl)
    (h1ToW1pL_w1pToH1L hl) (w1pToH1L_h1ToW1pL hl)

theorem w1pEquivH1_apply {l : ℝ} (hl : 0 < l) (u : W1p volume (spatialOpens l) 2) :
    w1pEquivH1 hl u = w1pToH1L hl u := by rfl

theorem w1pEquivH1_symm_apply {l : ℝ} (hl : 0 < l) (u : H1Space hl) :
    (w1pEquivH1 hl).symm u = h1ToW1pL hl u := by rfl

@[ext]
theorem h1Space_ext {l : ℝ} {hl : 0 < l} {u v : H1Space hl}
    (h : h1ToW1pL hl u = h1ToW1pL hl v) : u = v :=
  (w1pEquivH1 hl).symm.injective h

/-- Left boundary evaluation `ℍ¹ →L[ℝ] ℝ` given by `u ↦ u(0)`. -/
def h1LeftL {l : ℝ} (hl : 0 < l) : H1Space hl →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((W1p.intervalTraceL hl).comp (h1ToW1pL hl))

/-- Right boundary evaluation `ℍ¹ →L[ℝ] ℝ` given by `u ↦ u(l)`. -/
def h1RightL {l : ℝ} (hl : 0 < l) : H1Space hl →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((W1p.intervalTraceL hl).comp (h1ToW1pL hl))

/-- Left boundary value `u(0)` of `u ∈ ℍ¹`. -/
def h1Left {l : ℝ} {hl : 0 < l} (u : H1Space hl) : ℝ :=
  (W1p.intervalTraceL hl (h1ToW1pL hl u)).1

/-- Right boundary value `u(l)` of `u ∈ ℍ¹`. -/
def h1Right {l : ℝ} {hl : 0 < l} (u : H1Space hl) : ℝ :=
  (W1p.intervalTraceL hl (h1ToW1pL hl u)).2

@[simp]
theorem h1LeftL_apply {l : ℝ} (hl : 0 < l) (u : H1Space hl) : h1LeftL hl u = h1Left u := by rfl

@[simp]
theorem h1RightL_apply {l : ℝ} (hl : 0 < l) (u : H1Space hl) : h1RightL hl u = h1Right u := by rfl

theorem h1Left_eq {l : ℝ} {hl : 0 < l} (u : H1Space hl) :
    h1Left u = (W1p.intervalTraceL hl (h1ToW1pL hl u)).1 := by rfl

theorem h1Right_eq {l : ℝ} {hl : 0 < l} (u : H1Space hl) :
    h1Right u = (W1p.intervalTraceL hl (h1ToW1pL hl u)).2 := by rfl

theorem h1Left_w1pToH1L {l : ℝ} (hl : 0 < l) (u : W1p volume (spatialOpens l) 2) :
    h1Left (w1pToH1L hl u) = (W1p.intervalTraceL hl u).1 := by
  rw [h1Left_eq, h1ToW1pL_w1pToH1L]

theorem h1Right_w1pToH1L {l : ℝ} (hl : 0 < l) (u : W1p volume (spatialOpens l) 2) :
    h1Right (w1pToH1L hl u) = (W1p.intervalTraceL hl u).2 := by
  rw [h1Right_eq, h1ToW1pL_w1pToH1L]

@[simp]
theorem h1Left_zero {l : ℝ} {hl : 0 < l} : h1Left (0 : H1Space hl) = 0 := by
  rw [← h1LeftL_apply hl, map_zero]

@[simp]
theorem h1Right_zero {l : ℝ} {hl : 0 < l} : h1Right (0 : H1Space hl) = 0 := by
  rw [← h1RightL_apply hl, map_zero]

@[simp]
theorem h1Left_neg {l : ℝ} {hl : 0 < l} (u : H1Space hl) : h1Left (-u) = -h1Left u := by
  rw [← h1LeftL_apply hl, map_neg, h1LeftL_apply hl]

@[simp]
theorem h1Right_neg {l : ℝ} {hl : 0 < l} (u : H1Space hl) : h1Right (-u) = -h1Right u := by
  rw [← h1RightL_apply hl, map_neg, h1RightL_apply hl]

@[simp]
theorem h1Left_add {l : ℝ} {hl : 0 < l} (u v : H1Space hl) :
    h1Left (u + v) = h1Left u + h1Left v := by
  rw [← h1LeftL_apply hl, map_add, h1LeftL_apply hl, h1LeftL_apply hl]

@[simp]
theorem h1Right_add {l : ℝ} {hl : 0 < l} (u v : H1Space hl) :
    h1Right (u + v) = h1Right u + h1Right v := by
  rw [← h1RightL_apply hl, map_add, h1RightL_apply hl, h1RightL_apply hl]

@[simp]
theorem h1Left_sub {l : ℝ} {hl : 0 < l} (u v : H1Space hl) :
    h1Left (u - v) = h1Left u - h1Left v := by
  rw [← h1LeftL_apply hl, map_sub, h1LeftL_apply hl, h1LeftL_apply hl]

@[simp]
theorem h1Right_sub {l : ℝ} {hl : 0 < l} (u v : H1Space hl) :
    h1Right (u - v) = h1Right u - h1Right v := by
  rw [← h1RightL_apply hl, map_sub, h1RightL_apply hl, h1RightL_apply hl]

@[simp]
theorem h1Left_smul {l : ℝ} {hl : 0 < l} (c : ℝ) (u : H1Space hl) :
    h1Left (c • u) = c * h1Left u := by
  rw [← h1LeftL_apply hl, map_smul, h1LeftL_apply hl, smul_eq_mul]

@[simp]
theorem h1Right_smul {l : ℝ} {hl : 0 < l} (c : ℝ) (u : H1Space hl) :
    h1Right (c • u) = c * h1Right u := by
  rw [← h1RightL_apply hl, map_smul, h1RightL_apply hl, smul_eq_mul]

/-- Continuous linear canonical embedding `ℍ¹ →L[ℝ] 𝕃²`. -/
def h1ToL2L {l : ℝ} (hl : 0 < l) : H1Space hl →L[ℝ] L2Space l :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialL2 l) BoundaryR2).symm.toContinuousLinearMap.comp
    ((W1p.valueL.comp (h1ToW1pL hl)).prod
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
        ((W1p.intervalTraceL hl).comp (h1ToW1pL hl))))

@[simp]
theorem l2Bulk_h1ToL2L {l : ℝ} (hl : 0 < l) (u : H1Space hl) :
    l2Bulk (h1ToL2L hl u) = W1p.value (h1ToW1pL hl u) := by
  dsimp only [h1ToL2L]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, W1p.valueL_apply, l2Bulk, WithLp.ofLp_toLp]

@[simp]
theorem l2Left_h1ToL2L {l : ℝ} (hl : 0 < l) (u : H1Space hl) :
    l2Left (h1ToL2L hl u) = h1Left u := by
  dsimp only [h1ToL2L]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.comp_apply]
  simp only [l2Left, h1Left]

@[simp]
theorem l2Right_h1ToL2L {l : ℝ} (hl : 0 < l) (u : H1Space hl) :
    l2Right (h1ToL2L hl u) = h1Right u := by
  dsimp only [h1ToL2L]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.comp_apply]
  simp only [l2Right, h1Right]

/-- The canonical embedding `ℍ¹ → 𝕃²` is injective. -/
theorem h1ToL2L_injective {l : ℝ} (hl : 0 < l) : Function.Injective (h1ToL2L hl) := by
  intro u v h
  apply h1Space_ext
  apply W1p.ext_value
  have hb := congrArg l2Bulk h
  rwa [l2Bulk_h1ToL2L, l2Bulk_h1ToL2L] at hb

/-- Exact inner product formula on `ℍ¹`:
`⟪u, v⟫_{ℍ¹} = ∫_{(0,l)} u v + ∫_{(0,l)} u_x v_x + u(0) v(0) + u(l) v(l)`. -/
theorem h1Space_inner_eq {l : ℝ} (hl : 0 < l) (u v : H1Space hl) :
    ⟪u, v⟫_ℝ = (∫ x in Ioo 0 l, W1p.value (h1ToW1pL hl u) x * W1p.value (h1ToW1pL hl v) x) +
      (∫ x in Ioo 0 l, W1p.gradient (h1ToW1pL hl u) x * W1p.gradient (h1ToW1pL hl v) x) +
      h1Left u * h1Left v + h1Right u * h1Right v := by
  have hcoe : ⟪u, v⟫_ℝ = ⟪h1SubtypeL hl u, h1SubtypeL hl v⟫_ℝ :=
    Submodule.coe_inner (h1Submodule hl).toSubmodule u v
  rw [hcoe, WithLp.prod_inner_apply]
  have hu1 : (WithLp.ofLp (h1SubtypeL hl u)).1 = h1ToW1pL hl u := by rfl
  have hv1 : (WithLp.ofLp (h1SubtypeL hl v)).1 = h1ToW1pL hl v := by rfl
  have hw : ⟪(WithLp.ofLp (h1SubtypeL hl u)).1, (WithLp.ofLp (h1SubtypeL hl v)).1⟫_ℝ =
      (∫ x in Ioo 0 l, W1p.value (h1ToW1pL hl u) x * W1p.value (h1ToW1pL hl v) x) +
        ∫ x in Ioo 0 l, W1p.gradient (h1ToW1pL hl u) x * W1p.gradient (h1ToW1pL hl v) x := by
    rw [hu1, hv1, W1p.inner_eq_setIntegral]
    simp only [coe_spatialOpens, RCLike.inner_apply, conj_trivial]
    congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hb : ⟪(WithLp.ofLp (h1SubtypeL hl u)).2, (WithLp.ofLp (h1SubtypeL hl v)).2⟫_ℝ =
      h1Left u * h1Left v + h1Right u * h1Right v := by
    rw [h1Space_snd_eq u, h1Space_snd_eq v, WithLp.prod_inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, h1Left, h1Right]
    ring
  linarith [hw, hb]

/-- Squared norm formula on `ℍ¹`. -/
theorem h1Space_norm_sq_eq {l : ℝ} (hl : 0 < l) (u : H1Space hl) :
    ‖u‖ ^ 2 = ‖W1p.value (h1ToW1pL hl u)‖ ^ 2 +
      ‖W1p.gradient (h1ToW1pL hl u)‖ ^ 2 + (h1Left u) ^ 2 + (h1Right u) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq u, h1Space_inner_eq hl u u,
    ← W1p.integral_value_sq_eq_norm_value_sq (h1ToW1pL hl u),
    ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (h1ToW1pL hl u)]
  simp only [coe_spatialOpens, sq, Real.norm_eq_abs, abs_mul_abs_self]

/-- The norm of `h1ToL2L hl u` in `𝕃²` is bounded by the `ℍ¹` norm of `u`. -/
theorem norm_h1ToL2L_le {l : ℝ} (hl : 0 < l) (u : H1Space hl) : ‖h1ToL2L hl u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), l2Space_norm_sq_eq, l2Bulk_h1ToL2L,
    l2Left_h1ToL2L, l2Right_h1ToL2L, h1Space_norm_sq_eq hl u]
  linarith [sq_nonneg ‖W1p.gradient (h1ToW1pL hl u)‖]

/-- Second-order dynamic Sobolev lift `W^{2,2}(0, l) →L[ℝ] W^{2,2}(0, l) × ℝ²`. -/
def h2TraceMapL {l : ℝ} (hl : 0 < l) :
    Wkp volume (spatialOpens l) 2 2 →L[ℝ]
      WithLp 2 (Wkp volume (spatialOpens l) 2 2 × BoundaryR2) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Wkp volume (spatialOpens l) 2 2)
    BoundaryR2).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ (Wkp volume (spatialOpens l) 2 2)).prod
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
        ((W1p.intervalTraceL hl).comp (Wkp.firstOrderL 1))))

/-- Trace consistency map `(u, (a, b)) ↦ (a, b) - (u(0), u(l))` cutting out `ℍ²`. -/
def h2TraceErrL {l : ℝ} (hl : 0 < l) :
    WithLp 2 (Wkp volume (spatialOpens l) 2 2 × BoundaryR2) →L[ℝ] BoundaryR2 :=
  (WithLp.sndL 2 ℝ (Wkp volume (spatialOpens l) 2 2) BoundaryR2) -
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
      (((W1p.intervalTraceL hl).comp (Wkp.firstOrderL 1)).comp
        (WithLp.fstL 2 ℝ (Wkp volume (spatialOpens l) 2 2) BoundaryR2))

/-- Closed submodule cutting out `ℍ² = {(u, u(0), u(l)) : u ∈ H²(0, l)}`. -/
def h2Submodule {l : ℝ} (hl : 0 < l) :
    ClosedSubmodule ℝ (WithLp 2 (Wkp volume (spatialOpens l) 2 2 × BoundaryR2)) where
  toSubmodule := LinearMap.ker (h2TraceErrL hl : _ →ₗ[ℝ] BoundaryR2)
  isClosed' := ContinuousLinearMap.isClosed_ker (h2TraceErrL hl)

/-- Hilbert space `ℍ² = {(u, u(0), u(l)) : u ∈ H²(0, l)}`. -/
def H2Space {l : ℝ} (hl : 0 < l) : Type := (h2Submodule hl).toSubmodule

instance {l : ℝ} (hl : 0 < l) : NormedAddCommGroup (H2Space hl) :=
  inferInstanceAs (NormedAddCommGroup (h2Submodule hl).toSubmodule)

instance {l : ℝ} (hl : 0 < l) : NormedSpace ℝ (H2Space hl) :=
  inferInstanceAs (NormedSpace ℝ (h2Submodule hl).toSubmodule)

instance {l : ℝ} (hl : 0 < l) : CompleteSpace (H2Space hl) :=
  inferInstanceAs (CompleteSpace (h2Submodule hl))

private def h2SubtypeL {l : ℝ} (hl : 0 < l) :
    H2Space hl →L[ℝ] WithLp 2 (Wkp volume (spatialOpens l) 2 2 × BoundaryR2) :=
  (h2Submodule hl).toSubmodule.subtypeL

private def h2CodRestrict {l : ℝ} (hl : 0 < l)
    (f : Wkp volume (spatialOpens l) 2 2 →L[ℝ]
      WithLp 2 (Wkp volume (spatialOpens l) 2 2 × BoundaryR2))
    (hf : ∀ x, f x ∈ (h2Submodule hl).toSubmodule) :
    Wkp volume (spatialOpens l) 2 2 →L[ℝ] H2Space hl :=
  f.codRestrict (h2Submodule hl).toSubmodule hf

private theorem h2SubtypeL_h2CodRestrict {l : ℝ} (hl : 0 < l)
    (f : Wkp volume (spatialOpens l) 2 2 →L[ℝ]
      WithLp 2 (Wkp volume (spatialOpens l) 2 2 × BoundaryR2))
    (hf : ∀ x, f x ∈ (h2Submodule hl).toSubmodule) (x : Wkp volume (spatialOpens l) 2 2) :
    h2SubtypeL hl (h2CodRestrict hl f hf x) = f x :=
  rfl

private theorem h2SubtypeL_injective {l : ℝ} (hl : 0 < l) :
    Function.Injective (h2SubtypeL hl) :=
  Subtype.val_injective

private theorem h2TraceMapL_mem {l : ℝ} (hl : 0 < l) (u : Wkp volume (spatialOpens l) 2 2) :
    h2TraceMapL hl u ∈ (h2Submodule hl).toSubmodule := by
  change h2TraceErrL hl (h2TraceMapL hl u) = 0
  dsimp only [h2TraceErrL, h2TraceMapL]
  rw [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.sndL_apply, WithLp.fstL_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq]
  simp only [WithLp.fst, WithLp.snd, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply, sub_self]

/-- Continuous linear projection `ℍ² →L[ℝ] W^{2,2}(0, l)`. -/
def h2ToWkpL {l : ℝ} (hl : 0 < l) : H2Space hl →L[ℝ] Wkp volume (spatialOpens l) 2 2 :=
  (WithLp.fstL 2 ℝ (Wkp volume (spatialOpens l) 2 2) BoundaryR2).comp (h2SubtypeL hl)

/-- Continuous linear lift `W^{2,2}(0, l) →L[ℝ] ℍ²`. -/
def wkpToH2L {l : ℝ} (hl : 0 < l) : Wkp volume (spatialOpens l) 2 2 →L[ℝ] H2Space hl :=
  h2CodRestrict hl (h2TraceMapL hl) (h2TraceMapL_mem hl)

private theorem h2Space_snd_eq {l : ℝ} {hl : 0 < l} (u : H2Space hl) :
    (WithLp.ofLp (h2SubtypeL hl u)).2 =
      WithLp.toLp 2 (W1p.intervalTraceL hl (Wkp.firstOrderL 1 (h2ToWkpL hl u))) := by
  have hu : h2TraceErrL hl (h2SubtypeL hl u) = 0 := LinearMap.mem_ker.1 u.2
  dsimp only [h2TraceErrL] at hu
  rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, WithLp.sndL_apply, WithLp.fstL_apply,
    ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
    sub_eq_zero] at hu
  have hfst : h2ToWkpL hl u = (WithLp.ofLp (h2SubtypeL hl u)).1 := rfl
  rw [hfst]
  exact hu

theorem h2ToWkpL_wkpToH2L {l : ℝ} (hl : 0 < l) (u : Wkp volume (spatialOpens l) 2 2) :
    h2ToWkpL hl (wkpToH2L hl u) = u := by rfl

theorem wkpToH2L_h2ToWkpL {l : ℝ} (hl : 0 < l) (u : H2Space hl) :
    wkpToH2L hl (h2ToWkpL hl u) = u := by
  apply h2SubtypeL_injective hl
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · have h1 := h2ToWkpL_wkpToH2L hl (h2ToWkpL hl u)
    exact h1
  · have hs1 := h2Space_snd_eq (wkpToH2L hl (h2ToWkpL hl u))
    have hs2 := h2Space_snd_eq u
    rw [h2ToWkpL_wkpToH2L] at hs1
    exact hs1.trans hs2.symm

/-- Continuous linear equivalence `W^{2,2}(0, l) ≃L[ℝ] ℍ²`. -/
def wkpEquivH2 {l : ℝ} (hl : 0 < l) : Wkp volume (spatialOpens l) 2 2 ≃L[ℝ] H2Space hl :=
  ContinuousLinearEquiv.equivOfInverse (wkpToH2L hl) (h2ToWkpL hl)
    (h2ToWkpL_wkpToH2L hl) (wkpToH2L_h2ToWkpL hl)

theorem wkpEquivH2_apply {l : ℝ} (hl : 0 < l) (u : Wkp volume (spatialOpens l) 2 2) :
    wkpEquivH2 hl u = wkpToH2L hl u := by rfl

theorem wkpEquivH2_symm_apply {l : ℝ} (hl : 0 < l) (u : H2Space hl) :
    (wkpEquivH2 hl).symm u = h2ToWkpL hl u := by rfl

@[ext]
theorem h2Space_ext {l : ℝ} {hl : 0 < l} {u v : H2Space hl}
    (h : h2ToWkpL hl u = h2ToWkpL hl v) : u = v :=
  (wkpEquivH2 hl).symm.injective h

/-- Continuous linear canonical embedding `ℍ² →L[ℝ] ℍ¹`. -/
def h2ToH1L {l : ℝ} (hl : 0 < l) : H2Space hl →L[ℝ] H1Space hl :=
  (w1pToH1L hl).comp ((Wkp.firstOrderL 1).comp (h2ToWkpL hl))

theorem h1ToW1pL_h2ToH1L {l : ℝ} (hl : 0 < l) (u : H2Space hl) :
    h1ToW1pL hl (h2ToH1L hl u) = Wkp.lowerOrder 1 (h2ToWkpL hl u) := by
  dsimp only [h2ToH1L]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    h1ToW1pL_w1pToH1L, Wkp.firstOrderL_apply, Wkp.firstOrder_one]

/-- The embedding `ℍ² → ℍ¹` is injective. -/
theorem h2ToH1L_injective {l : ℝ} (hl : 0 < l) : Function.Injective (h2ToH1L hl) := by
  intro u v h
  apply h2Space_ext
  apply Wkp.ext_lowerOrder 1
  have h1 := congrArg (h1ToW1pL hl) h
  rwa [h1ToW1pL_h2ToH1L, h1ToW1pL_h2ToH1L] at h1

/-- Second weak derivative `u_{xx} ∈ L²(0, l)` of `u ∈ ℍ²`. -/
def h2SecondDerivL {l : ℝ} (hl : 0 < l) : H2Space hl →L[ℝ] SpatialL2 l :=
  (W1p.gradientL).comp ((Wkp.derivW1pL 0 l 2).comp (h2ToWkpL hl))

/-- Second weak derivative `u_{xx}` equals `W1p.gradient (Wkp.derivW1pL 0 l 2 (h2ToWkpL hl u))`. -/
@[simp]
theorem h2SecondDerivL_apply {l : ℝ} (hl : 0 < l) (u : H2Space hl) :
    h2SecondDerivL hl u = W1p.gradient (Wkp.derivW1pL 0 l 2 (h2ToWkpL hl u)) := by
  dsimp only [h2SecondDerivL]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, W1p.gradientL_apply]

/-- Almost-everywhere evaluation of `h2SecondDerivL` via `Wkp.iteratedGradient 1`. -/
theorem h2SecondDerivL_ae {l : ℝ} (hl : 0 < l) (u : H2Space hl) :
    (h2SecondDerivL hl u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)]
      fun x ↦ Wkp.iteratedGradient 1 (h2ToWkpL hl u) x 1 := by
  rw [h2SecondDerivL_apply]
  exact Wkp.gradient_derivW1pL_ae (h2ToWkpL hl u)

/-- Left Neumann derivative `u_x(0)` of `u ∈ ℍ²`. -/
def h2DerivLeftL {l : ℝ} (hl : 0 < l) : H2Space hl →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((W1p.intervalTraceL hl).comp ((Wkp.derivW1pL 0 l 2).comp (h2ToWkpL hl)))

/-- Right Neumann derivative `u_x(l)` of `u ∈ ℍ²`. -/
def h2DerivRightL {l : ℝ} (hl : 0 < l) : H2Space hl →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((W1p.intervalTraceL hl).comp ((Wkp.derivW1pL 0 l 2).comp (h2ToWkpL hl)))

@[simp]
theorem h2DerivLeftL_apply {l : ℝ} (hl : 0 < l) (u : H2Space hl) :
    h2DerivLeftL hl u = (W1p.intervalTraceL hl (Wkp.derivW1pL 0 l 2 (h2ToWkpL hl u))).1 := by rfl

@[simp]
theorem h2DerivRightL_apply {l : ℝ} (hl : 0 < l) (u : H2Space hl) :
    h2DerivRightL hl u = (W1p.intervalTraceL hl (Wkp.derivW1pL 0 l 2 (h2ToWkpL hl u))).2 := by rfl

/-- Integration by parts for `u ∈ ℍ²` and `v ∈ ℍ¹`:
`∫_{(0, l)} u_{xx} v = u_x(l) v(l) - u_x(0) v(0) - ∫_{(0, l)} u_x v_x`. -/
theorem integral_h2SecondDerivL_mul_h1 {l : ℝ} (hl : 0 < l) (u : H2Space hl) (v : H1Space hl) :
    ∫ x in Ioo 0 l, h2SecondDerivL hl u x * W1p.value (h1ToW1pL hl v) x =
      h2DerivRightL hl u * h1Right v - h2DerivLeftL hl u * h1Left v -
        ∫ x in Ioo 0 l, W1p.gradient (h1ToW1pL hl (h2ToH1L hl u)) x *
          W1p.gradient (h1ToW1pL hl v) x := by
  let du : W1p volume (spatialOpens l) 2 := Wkp.derivW1pL 0 l 2 (h2ToWkpL hl u)
  let vw : W1p volume (spatialOpens l) 2 := h1ToW1pL hl v
  have hibp := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hl vw du
  have hL : ∫ x in Ioo 0 l, h2SecondDerivL hl u x * W1p.value vw x =
      ∫ x in (0 : ℝ)..l, W1p.intervalRepresentativeL hl vw (projIcc 0 l hl.le x) *
        W1p.gradient du x := by
    rw [intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hl vw] with x hx
    rw [hx, h2SecondDerivL_apply, mul_comm]
  have hR : ∫ x in (0 : ℝ)..l, W1p.gradient vw x *
        W1p.intervalRepresentativeL hl du (projIcc 0 l hl.le x) =
      ∫ x in Ioo 0 l, W1p.gradient (h1ToW1pL hl (h2ToH1L hl u)) x * W1p.gradient vw x := by
    rw [intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hl du] with x hx
    have hval : W1p.value du = W1p.gradient (h1ToW1pL hl (h2ToH1L hl u)) := by
      rw [h1ToW1pL_h2ToH1L]
      exact Wkp.value_derivW1pL (h2ToWkpL hl u)
    rw [← hx, hval, mul_comm]
  rw [hL, hibp, hR]
  have htrace_u1 : (W1p.intervalTraceL hl du).1 = h2DerivLeftL hl u :=
    (h2DerivLeftL_apply hl u).symm
  have htrace_u2 : (W1p.intervalTraceL hl du).2 = h2DerivRightL hl u :=
    (h2DerivRightL_apply hl u).symm
  have htrace_v1 : (W1p.intervalTraceL hl vw).1 = h1Left v := (h1Left.eq_def _).symm
  have htrace_v2 : (W1p.intervalTraceL hl vw).2 = h1Right v := (h1Right.eq_def _).symm
  simp only [htrace_u1, htrace_u2, htrace_v1, htrace_v2]
  dsimp only [vw]
  ring

/-- Spatial operator `ℬ : ℍ² →L[ℝ] 𝕃²` given by
`ℬ u = (u_{xx}, u_x(0), -u_x(l))`. -/
def bOp {l : ℝ} (hl : 0 < l) : H2Space hl →L[ℝ] L2Space l :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialL2 l) BoundaryR2).symm.toContinuousLinearMap.comp
    ((h2SecondDerivL hl).prod
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
        ((h2DerivLeftL hl).prod (-h2DerivRightL hl))))

@[simp]
theorem l2Bulk_bOp {l : ℝ} (hl : 0 < l) (u : H2Space hl) :
    l2Bulk (bOp hl u) = h2SecondDerivL hl u := by
  rw [bOp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply,
    l2Bulk, WithLp.ofLp_toLp]

@[simp]
theorem l2Left_bOp {l : ℝ} (hl : 0 < l) (u : H2Space hl) :
    l2Left (bOp hl u) = h2DerivLeftL hl u := by
  rw [bOp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply]
  simp only [l2Left]

@[simp]
theorem l2Right_bOp {l : ℝ} (hl : 0 < l) (u : H2Space hl) :
    l2Right (bOp hl u) = -h2DerivRightL hl u := by
  rw [bOp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply, neg_apply]
  simp only [l2Right]

/-- Shifted spatial operator `ℬ₀ : ℍ² →L[ℝ] 𝕃²` given by
`ℬ₀ u = (u_{xx} - u, u_x(0) - u(0), -u_x(l) - u(l)) = ℬ u - ι u`. -/
def b0Op {l : ℝ} (hl : 0 < l) : H2Space hl →L[ℝ] L2Space l :=
  bOp hl - (h1ToL2L hl).comp (h2ToH1L hl)

@[simp]
theorem b0Op_apply {l : ℝ} (hl : 0 < l) (u : H2Space hl) :
    b0Op hl u = bOp hl u - h1ToL2L hl (h2ToH1L hl u) := by
  rw [b0Op, sub_apply, ContinuousLinearMap.comp_apply]

/-- Fundamental variational identity for `ℬ₀`:
`⟪ℬ₀ u, ι v⟫_{𝕃²} = -⟪ι_{ℍ²→ℍ¹} u, v⟫_{ℍ¹}` for all `u ∈ ℍ²` and `v ∈ ℍ¹`. -/
theorem inner_b0Op_h1ToL2L {l : ℝ} (hl : 0 < l) (u : H2Space hl) (v : H1Space hl) :
    ⟪b0Op hl u, h1ToL2L hl v⟫_ℝ = -⟪h2ToH1L hl u, v⟫_ℝ := by
  have hb : ⟪bOp hl u, h1ToL2L hl v⟫_ℝ =
      (∫ x in Ioo 0 l, h2SecondDerivL hl u x * W1p.value (h1ToW1pL hl v) x) +
        h2DerivLeftL hl u * h1Left v - h2DerivRightL hl u * h1Right v := by
    simp only [l2Space_inner_eq, l2Bulk_bOp, l2Left_bOp, l2Right_bOp,
      l2Bulk_h1ToL2L, l2Left_h1ToL2L, l2Right_h1ToL2L]
    ring
  have hi : ⟪h1ToL2L hl (h2ToH1L hl u), h1ToL2L hl v⟫_ℝ =
      (∫ x in Ioo 0 l,
        W1p.value (h1ToW1pL hl (h2ToH1L hl u)) x * W1p.value (h1ToW1pL hl v) x) +
        h1Left (h2ToH1L hl u) * h1Left v + h1Right (h2ToH1L hl u) * h1Right v := by
    simp only [l2Space_inner_eq, l2Bulk_h1ToL2L, l2Left_h1ToL2L, l2Right_h1ToL2L]
  have hh := h1Space_inner_eq hl (h2ToH1L hl u) v
  have hibp := integral_h2SecondDerivL_mul_h1 hl u v
  rw [b0Op_apply, inner_sub_left]
  linarith [hb, hi, hh, hibp]

/-- Symmetry of `ℬ₀` on `ℍ²`:
`⟪ℬ₀ u, ι v⟫_{𝕃²} = ⟪ι u, ℬ₀ v⟫_{𝕃²}` for all `u, v ∈ ℍ²`. -/
theorem inner_b0Op_symm {l : ℝ} (hl : 0 < l) (u v : H2Space hl) :
    ⟪b0Op hl u, h1ToL2L hl (h2ToH1L hl v)⟫_ℝ = ⟪h1ToL2L hl (h2ToH1L hl u), b0Op hl v⟫_ℝ := by
  rw [inner_b0Op_h1ToL2L]
  conv_rhs => rw [real_inner_comm]
  rw [inner_b0Op_h1ToL2L, real_inner_comm (h2ToH1L hl u) (h2ToH1L hl v)]

/-- Symmetry of `ℬ` on `ℍ²`:
`⟪ℬ u, ι v⟫_{𝕃²} = ⟪ι u, ℬ v⟫_{𝕃²}` for all `u, v ∈ ℍ²`. -/
theorem inner_bOp_symm {l : ℝ} (hl : 0 < l) (u v : H2Space hl) :
    ⟪bOp hl u, h1ToL2L hl (h2ToH1L hl v)⟫_ℝ = ⟪h1ToL2L hl (h2ToH1L hl u), bOp hl v⟫_ℝ := by
  have hs := inner_b0Op_symm hl u v
  rw [b0Op_apply, b0Op_apply, inner_sub_left, inner_sub_right] at hs
  linarith

/-- Energy phase space `ℋ_{en} = ℍ¹ × 𝕃²` equipped with the Hilbert inner product
`⟪(u₁, v₁), (u₂, v₂)⟫_{ℋ_{en}} = ⟪u₁, u₂⟫_{ℍ¹} + ⟪v₁, v₂⟫_{𝕃²}`. -/
abbrev HEn {l : ℝ} (hl : 0 < l) : Type := WithLp 2 (H1Space hl × L2Space l)

/-- Constructor for elements of `ℋ_{en}`. -/
def mkHEn {l : ℝ} {hl : 0 < l} (u : H1Space hl) (v : L2Space l) : HEn hl :=
  WithLp.toLp 2 (u, v)

/-- First (displacement) component of `U ∈ ℋ_{en}` in `ℍ¹`. -/
def hEnFst {l : ℝ} {hl : 0 < l} (U : HEn hl) : H1Space hl := (WithLp.ofLp U).1

/-- Second (velocity) component of `U ∈ ℋ_{en}` in `𝕃²`. -/
def hEnSnd {l : ℝ} {hl : 0 < l} (U : HEn hl) : L2Space l := (WithLp.ofLp U).2

/-- First projection `ℋ_{en} →L[ℝ] ℍ¹`. -/
def hEnFstL {l : ℝ} (hl : 0 < l) : HEn hl →L[ℝ] H1Space hl :=
  WithLp.fstL 2 ℝ (H1Space hl) (L2Space l)

/-- Second projection `ℋ_{en} →L[ℝ] 𝕃²`. -/
def hEnSndL {l : ℝ} (hl : 0 < l) : HEn hl →L[ℝ] L2Space l :=
  WithLp.sndL 2 ℝ (H1Space hl) (L2Space l)

@[simp]
theorem hEnFstL_apply {l : ℝ} (hl : 0 < l) (U : HEn hl) : hEnFstL hl U = hEnFst U := by
  rw [hEnFstL, WithLp.fstL_apply, hEnFst]; rfl

@[simp]
theorem hEnSndL_apply {l : ℝ} (hl : 0 < l) (U : HEn hl) : hEnSndL hl U = hEnSnd U := by
  rw [hEnSndL, WithLp.sndL_apply, hEnSnd]; rfl

@[simp]
theorem hEnFst_mkHEn {l : ℝ} {hl : 0 < l} (u : H1Space hl) (v : L2Space l) :
    hEnFst (mkHEn u v) = u := by
  rw [hEnFst, mkHEn]

@[simp]
theorem hEnSnd_mkHEn {l : ℝ} {hl : 0 < l} (u : H1Space hl) (v : L2Space l) :
    hEnSnd (mkHEn u v) = v := by
  rw [hEnSnd, mkHEn]

@[ext]
theorem hEn_ext {l : ℝ} {hl : 0 < l} {U V : HEn hl} (h1 : hEnFst U = hEnFst V)
    (h2 : hEnSnd U = hEnSnd V) : U = V := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext h1 h2

@[simp]
theorem hEnFst_zero {l : ℝ} {hl : 0 < l} : hEnFst (0 : HEn hl) = 0 := by rw [hEnFst]; rfl

@[simp]
theorem hEnSnd_zero {l : ℝ} {hl : 0 < l} : hEnSnd (0 : HEn hl) = 0 := by rw [hEnSnd]; rfl

@[simp]
theorem hEnFst_neg {l : ℝ} {hl : 0 < l} (U : HEn hl) : hEnFst (-U) = -hEnFst U := by
  rw [← hEnFstL_apply hl, map_neg, hEnFstL_apply hl]

@[simp]
theorem hEnSnd_neg {l : ℝ} {hl : 0 < l} (U : HEn hl) : hEnSnd (-U) = -hEnSnd U := by
  rw [← hEnSndL_apply hl, map_neg, hEnSndL_apply hl]

@[simp]
theorem hEnFst_add {l : ℝ} {hl : 0 < l} (U V : HEn hl) :
    hEnFst (U + V) = hEnFst U + hEnFst V := by
  rw [← hEnFstL_apply hl, map_add, hEnFstL_apply hl, hEnFstL_apply hl]

@[simp]
theorem hEnSnd_add {l : ℝ} {hl : 0 < l} (U V : HEn hl) :
    hEnSnd (U + V) = hEnSnd U + hEnSnd V := by
  rw [← hEnSndL_apply hl, map_add, hEnSndL_apply hl, hEnSndL_apply hl]

@[simp]
theorem hEnFst_sub {l : ℝ} {hl : 0 < l} (U V : HEn hl) :
    hEnFst (U - V) = hEnFst U - hEnFst V := by
  rw [← hEnFstL_apply hl, map_sub, hEnFstL_apply hl, hEnFstL_apply hl]

@[simp]
theorem hEnSnd_sub {l : ℝ} {hl : 0 < l} (U V : HEn hl) :
    hEnSnd (U - V) = hEnSnd U - hEnSnd V := by
  rw [← hEnSndL_apply hl, map_sub, hEnSndL_apply hl, hEnSndL_apply hl]

@[simp]
theorem hEnFst_smul {l : ℝ} {hl : 0 < l} (c : ℝ) (U : HEn hl) :
    hEnFst (c • U) = c • hEnFst U := by
  rw [← hEnFstL_apply hl, map_smul, hEnFstL_apply hl]

@[simp]
theorem hEnSnd_smul {l : ℝ} {hl : 0 < l} (c : ℝ) (U : HEn hl) :
    hEnSnd (c • U) = c • hEnSnd U := by
  rw [← hEnSndL_apply hl, map_smul, hEnSndL_apply hl]

@[simp]
theorem mkHEn_hEnFst_hEnSnd {l : ℝ} {hl : 0 < l} (U : HEn hl) :
    mkHEn (hEnFst U) (hEnSnd U) = U := by
  ext <;> simp

/-- Inner product formula on `ℋ_{en}`. -/
theorem hEn_inner_eq {l : ℝ} {hl : 0 < l} (U V : HEn hl) :
    ⟪U, V⟫_ℝ = ⟪hEnFst U, hEnFst V⟫_ℝ + ⟪hEnSnd U, hEnSnd V⟫_ℝ := by
  rw [WithLp.prod_inner_apply]; rfl

theorem mkHEn_inner_mkHEn {l : ℝ} {hl : 0 < l} (u₁ u₂ : H1Space hl) (v₁ v₂ : L2Space l) :
    ⟪mkHEn u₁ v₁, mkHEn u₂ v₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ + ⟪v₁, v₂⟫_ℝ := by
  rw [hEn_inner_eq, hEnFst_mkHEn, hEnFst_mkHEn, hEnSnd_mkHEn, hEnSnd_mkHEn]

/-- Squared norm formula on `ℋ_{en}`. -/
theorem hEn_norm_sq_eq {l : ℝ} {hl : 0 < l} (U : HEn hl) :
    ‖U‖ ^ 2 = ‖hEnFst U‖ ^ 2 + ‖hEnSnd U‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; rfl

/-- Paper's sum norm `‖(u, v)‖_{ℋ_{en}, sum} = ‖u‖_{ℍ¹} + ‖v‖_{𝕃²}` (Section 2, L110). -/
def hEnSumNorm {l : ℝ} {hl : 0 < l} (U : HEn hl) : ℝ :=
  ‖hEnFst U‖ + ‖hEnSnd U‖

theorem hEnSumNorm_def {l : ℝ} {hl : 0 < l} (U : HEn hl) :
    hEnSumNorm U = ‖hEnFst U‖ + ‖hEnSnd U‖ := by rfl

/-- Norm equivalence between the Hilbert product norm on `ℋ_{en}` and the sum norm `‖u‖ + ‖v‖`. -/
theorem norm_hEn_le_sumNorm {l : ℝ} {hl : 0 < l} (U : HEn hl) : ‖U‖ ≤ hEnSumNorm U := by
  rw [hEnSumNorm, WithLp.prod_norm_eq_of_L2, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  change ‖hEnFst U‖ ^ 2 + ‖hEnSnd U‖ ^ 2 ≤ (‖hEnFst U‖ + ‖hEnSnd U‖) ^ 2
  nlinarith [norm_nonneg (hEnFst U), norm_nonneg (hEnSnd U)]

/-- Norm equivalence: `‖u‖ + ‖v‖ ≤ √2 ‖(u, v)‖_{ℋ_{en}}`. -/
theorem hEnSumNorm_le_sqrt_two_mul_norm {l : ℝ} {hl : 0 < l} (U : HEn hl) :
    hEnSumNorm U ≤ Real.sqrt 2 * ‖U‖ := by
  have hsq : (hEnSumNorm U) ^ 2 ≤ 2 * ‖U‖ ^ 2 := by
    rw [hEnSumNorm, WithLp.prod_norm_sq_eq_of_L2]
    change (‖hEnFst U‖ + ‖hEnSnd U‖) ^ 2 ≤ 2 * (‖hEnFst U‖ ^ 2 + ‖hEnSnd U‖ ^ 2)
    nlinarith [sq_nonneg (‖hEnFst U‖ - ‖hEnSnd U‖)]
  have hr : (Real.sqrt 2 * ‖U‖) ^ 2 = 2 * ‖U‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hsq.trans_eq hr.symm)

/-- Canonical injection `ℍ² × ℍ¹ →L[ℝ] ℋ_{en}` onto `D(𝒜)`. -/
def h2ProdH1ToHEnL {l : ℝ} (hl : 0 < l) : H2Space hl × H1Space hl →L[ℝ] HEn hl :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (H1Space hl) (L2Space l)).symm.toContinuousLinearMap.comp
    ((h2ToH1L hl).prodMap (h1ToL2L hl))

@[simp]
theorem h2ProdH1ToHEnL_apply {l : ℝ} (hl : 0 < l) (u : H2Space hl) (v : H1Space hl) :
    h2ProdH1ToHEnL hl (u, v) = mkHEn (h2ToH1L hl u) (h1ToL2L hl v) := by
  rw [h2ProdH1ToHEnL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap',
    Prod.map_apply, ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
    mkHEn]

/-- `h2ProdH1ToHEnL` is injective. -/
theorem h2ProdH1ToHEnL_injective {l : ℝ} (hl : 0 < l) : Function.Injective (h2ProdH1ToHEnL hl) := by
  intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
  rw [h2ProdH1ToHEnL_apply, h2ProdH1ToHEnL_apply] at h
  have h1 : h2ToH1L hl u₁ = h2ToH1L hl u₂ := by
    simpa [hEnFst_mkHEn] using congrArg hEnFst h
  have h2 : h1ToL2L hl v₁ = h1ToL2L hl v₂ := by
    simpa [hEnSnd_mkHEn] using congrArg hEnSnd h
  exact Prod.ext (h2ToH1L_injective hl h1) (h1ToL2L_injective hl h2)

/-- Domain subspace `D(𝒜) = ℍ² × ℍ¹ ⊂ ℋ_{en}`. -/
def aDomain {l : ℝ} (hl : 0 < l) : Submodule ℝ (HEn hl) :=
  LinearMap.range (h2ProdH1ToHEnL hl : H2Space hl × H1Space hl →ₗ[ℝ] HEn hl)

/-- Linear equivalence `ℍ² × ℍ¹ ≃ₗ[ℝ] D(𝒜)`. -/
def aDomainEquiv {l : ℝ} (hl : 0 < l) : (H2Space hl × H1Space hl) ≃ₗ[ℝ] aDomain hl :=
  LinearEquiv.ofInjective (h2ProdH1ToHEnL hl : H2Space hl × H1Space hl →ₗ[ℝ] HEn hl)
    (h2ProdH1ToHEnL_injective hl)

/-- Evaluating `aDomainEquiv hl (u, v)` as an element of `ℋ_{en}`. -/
@[simp]
theorem coe_aDomainEquiv_apply {l : ℝ} (hl : 0 < l) (u : H2Space hl) (v : H1Space hl) :
    ((aDomainEquiv hl (u, v) : aDomain hl) : HEn hl) = mkHEn (h2ToH1L hl u) (h1ToL2L hl v) := by
  change ((LinearEquiv.ofInjective (h2ProdH1ToHEnL hl : H2Space hl × H1Space hl →ₗ[ℝ] HEn hl)
      (h2ProdH1ToHEnL_injective hl) (u, v) : _) : HEn hl) = _
  rw [LinearEquiv.ofInjective_apply, ContinuousLinearMap.coe_coe, h2ProdH1ToHEnL_apply]

/-- Membership in `D(𝒜)` characterizes pairs `(u, v)` coming from `ℍ² × ℍ¹`. -/
theorem mem_aDomain_iff {l : ℝ} {hl : 0 < l} (U : HEn hl) :
    U ∈ aDomain hl ↔
      ∃ u : H2Space hl, ∃ v : H1Space hl, U = mkHEn (h2ToH1L hl u) (h1ToL2L hl v) := by
  rw [aDomain, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨u, v⟩, rfl⟩
    exact ⟨u, v, (h2ProdH1ToHEnL_apply hl u v).symm⟩
  · rintro ⟨u, v, rfl⟩
    exact ⟨(u, v), h2ProdH1ToHEnL_apply hl u v⟩

/-- Helper proving `mkHEn (h2ToH1L hl u) (h1ToL2L hl v) ∈ aDomain hl`. -/
theorem mkHEn_mem_aDomain {l : ℝ} (hl : 0 < l) (u : H2Space hl) (v : H1Space hl) :
    mkHEn (h2ToH1L hl u) (h1ToL2L hl v) ∈ aDomain hl :=
  (mem_aDomain_iff _).2 ⟨u, v, rfl⟩

/-- Linear map `(u, v) ↦ (v, ℬ₀ u)` from `ℍ² × ℍ¹` to `ℋ_{en}`. -/
private def a0BaseFun {l : ℝ} (hl : 0 < l) : H2Space hl × H1Space hl →ₗ[ℝ] HEn hl :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (H1Space hl) (L2Space l)).symm.toLinearMap).comp
    ((LinearMap.snd ℝ (H2Space hl) (H1Space hl)).prod
      ((b0Op hl : H2Space hl →ₗ[ℝ] L2Space l).comp (LinearMap.fst ℝ (H2Space hl) (H1Space hl))))

/-- Skew-adjoint base operator `𝒜₀ : D(𝒜) ⊂ ℋ_{en} → ℋ_{en}` defined by
`𝒜₀ (u, v) = (v, ℬ₀ u)` for `u ∈ ℍ², v ∈ ℍ¹`. -/
def a0Op {l : ℝ} (hl : 0 < l) : HEn hl →ₗ.[ℝ] HEn hl where
  domain := aDomain hl
  toFun := (a0BaseFun hl).comp (aDomainEquiv hl).symm.toLinearMap

@[simp]
theorem a0Op_domain {l : ℝ} (hl : 0 < l) : (a0Op hl).domain = aDomain hl := by
  rw [a0Op]

/-- Evaluation formula for `a0Op` on `mkHEn (h2ToH1L hl u) (h1ToL2L hl v)`. -/
theorem a0Op_apply_mk {l : ℝ} (hl : 0 < l) (u : H2Space hl) (v : H1Space hl)
    (hmem : mkHEn (h2ToH1L hl u) (h1ToL2L hl v) ∈ (a0Op hl).domain :=
      (a0Op_domain hl).symm ▸ mkHEn_mem_aDomain hl u v) :
    a0Op hl ⟨mkHEn (h2ToH1L hl u) (h1ToL2L hl v), hmem⟩ = mkHEn v (b0Op hl u) := by
  have heq : (⟨mkHEn (h2ToH1L hl u) (h1ToL2L hl v), (a0Op_domain hl) ▸ hmem⟩ : aDomain hl) =
      aDomainEquiv hl (u, v) :=
    Subtype.ext (coe_aDomainEquiv_apply hl u v).symm
  change a0BaseFun hl ((aDomainEquiv hl).symm
      ⟨mkHEn (h2ToH1L hl u) (h1ToL2L hl v), (a0Op_domain hl) ▸ hmem⟩) =
    mkHEn v (b0Op hl u)
  rw [heq, LinearEquiv.symm_apply_apply]
  rfl

/-- Bounded perturbation `𝒫 : ℋ_{en} →L[ℝ] ℋ_{en}` defined by `𝒫 (u, v) = (0, ι u)`. -/
def pertOp {l : ℝ} (hl : 0 < l) : HEn hl →L[ℝ] HEn hl :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (H1Space hl) (L2Space l)).symm.toContinuousLinearMap.comp
    ((0 : HEn hl →L[ℝ] H1Space hl).prod
      ((h1ToL2L hl).comp (WithLp.fstL 2 ℝ (H1Space hl) (L2Space l))))

@[simp]
theorem pertOp_apply {l : ℝ} (hl : 0 < l) (u : H1Space hl) (v : L2Space l) :
    pertOp hl (mkHEn u v) = mkHEn 0 (h1ToL2L hl u) := by
  rw [pertOp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply, zero_apply,
    ContinuousLinearMap.comp_apply, WithLp.fstL_apply]
  simp only [WithLp.fst, mkHEn, WithLp.ofLp_toLp]

/-- Componentwise formula for `pertOp`: `𝒫 U = (0, ι (hEnFst U))`. -/
theorem pertOp_apply_eq {l : ℝ} (hl : 0 < l) (U : HEn hl) :
    pertOp hl U = mkHEn 0 (h1ToL2L hl (hEnFst U)) := by
  rw [← mkHEn_hEnFst_hEnSnd U, pertOp_apply, hEnFst_mkHEn]

/-- The operator norm of `𝒫` is at most `1`. -/
theorem norm_pertOp_le_one {l : ℝ} (hl : 0 < l) : ‖pertOp hl‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun U ↦ ?_
  rw [one_mul, pertOp_apply_eq]
  have hn : ‖mkHEn (0 : H1Space hl) (h1ToL2L hl (hEnFst U))‖ = ‖h1ToL2L hl (hEnFst U)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hEn_norm_sq_eq, hEnFst_mkHEn, hEnSnd_mkHEn]
    simp
  have h1 : ‖hEnFst U‖ ≤ ‖U‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hEn_norm_sq_eq]
    linarith [sq_nonneg ‖hEnSnd U‖]
  exact hn.le.trans ((norm_h1ToL2L_le hl (hEnFst U)).trans h1)

/-- Full wave operator `𝒜 : D(𝒜) ⊂ ℋ_{en} → ℋ_{en}` defined by `𝒜 = 𝒫 +ᵥ 𝒜₀`, i.e.
`𝒜 (u, v) = (v, ℬ u)`. -/
def aOp {l : ℝ} (hl : 0 < l) : HEn hl →ₗ.[ℝ] HEn hl :=
  (pertOp hl : HEn hl →ₗ[ℝ] HEn hl) +ᵥ a0Op hl

@[simp]
theorem aOp_domain {l : ℝ} (hl : 0 < l) : (aOp hl).domain = aDomain hl := by
  rw [aOp, LinearPMap.vadd_domain, a0Op_domain]

/-- Evaluation formula for `aOp` on `mkHEn (h2ToH1L hl u) (h1ToL2L hl v)`. -/
theorem aOp_apply_mk {l : ℝ} (hl : 0 < l) (u : H2Space hl) (v : H1Space hl)
    (hmem : mkHEn (h2ToH1L hl u) (h1ToL2L hl v) ∈ (aOp hl).domain :=
      (aOp_domain hl).symm ▸ mkHEn_mem_aDomain hl u v) :
    aOp hl ⟨mkHEn (h2ToH1L hl u) (h1ToL2L hl v), hmem⟩ = mkHEn v (bOp hl u) := by
  have hmem0 : mkHEn (h2ToH1L hl u) (h1ToL2L hl v) ∈ (a0Op hl).domain :=
    (a0Op_domain hl).symm ▸ (aOp_domain hl ▸ hmem)
  have hvadd : aOp hl ⟨mkHEn (h2ToH1L hl u) (h1ToL2L hl v), hmem⟩ =
      pertOp hl (mkHEn (h2ToH1L hl u) (h1ToL2L hl v)) +
        a0Op hl ⟨mkHEn (h2ToH1L hl u) (h1ToL2L hl v), hmem0⟩ :=
    LinearPMap.vadd_apply (pertOp hl : HEn hl →ₗ[ℝ] HEn hl) (a0Op hl)
      ⟨mkHEn (h2ToH1L hl u) (h1ToL2L hl v), hmem⟩
  rw [hvadd, pertOp_apply, a0Op_apply_mk]
  apply hEn_ext
  · rw [hEnFst_add, hEnFst_mkHEn, hEnFst_mkHEn, zero_add, hEnFst_mkHEn]
  · rw [hEnSnd_add, hEnSnd_mkHEn, hEnSnd_mkHEn, b0Op_apply, add_sub_cancel, hEnSnd_mkHEn]

/-- Skew-symmetry of `𝒜₀` on `ℋ_{en}`: `⟪𝒜₀ U, V⟫_{ℋ_{en}} = -⟪U, 𝒜₀ V⟫_{ℋ_{en}}`. -/
theorem a0Op_inner_skew {l : ℝ} (hl : 0 < l) (U V : (a0Op hl).domain) :
    ⟪a0Op hl U, (V : HEn hl)⟫_ℝ = -⟪(U : HEn hl), a0Op hl V⟫_ℝ := by
  have hUmem : (U : HEn hl) ∈ aDomain hl := (a0Op_domain hl) ▸ U.2
  have hVmem : (V : HEn hl) ∈ aDomain hl := (a0Op_domain hl) ▸ V.2
  obtain ⟨u₁, v₁, hU⟩ := (mem_aDomain_iff (U : HEn hl)).1 hUmem
  obtain ⟨u₂, v₂, hV⟩ := (mem_aDomain_iff (V : HEn hl)).1 hVmem
  have haU : a0Op hl U = mkHEn v₁ (b0Op hl u₁) := by
    have hsub : U = ⟨mkHEn (h2ToH1L hl u₁) (h1ToL2L hl v₁), hU ▸ U.2⟩ := Subtype.ext hU
    exact (congrArg (a0Op hl) hsub).trans (a0Op_apply_mk hl u₁ v₁ _)
  have haV : a0Op hl V = mkHEn v₂ (b0Op hl u₂) := by
    have hsub : V = ⟨mkHEn (h2ToH1L hl u₂) (h1ToL2L hl v₂), hV ▸ V.2⟩ := Subtype.ext hV
    exact (congrArg (a0Op hl) hsub).trans (a0Op_apply_mk hl u₂ v₂ _)
  have hL : ⟪a0Op hl U, (V : HEn hl)⟫_ℝ =
      ⟪v₁, h2ToH1L hl u₂⟫_ℝ + ⟪b0Op hl u₁, h1ToL2L hl v₂⟫_ℝ := by
    simp only [haU, hV, mkHEn_inner_mkHEn]
  have hR : ⟪(U : HEn hl), a0Op hl V⟫_ℝ =
      ⟪h2ToH1L hl u₁, v₂⟫_ℝ + ⟪h1ToL2L hl v₁, b0Op hl u₂⟫_ℝ := by
    simp only [hU, haV, mkHEn_inner_mkHEn]
  have h1 := inner_b0Op_h1ToL2L hl u₁ v₂
  have h2 := inner_b0Op_h1ToL2L hl u₂ v₁
  linarith [hL, hR, h1, h2, real_inner_comm v₁ (h2ToH1L hl u₂),
    real_inner_comm (h1ToL2L hl v₁) (b0Op hl u₂)]

/-- Skew-symmetry of `𝒜₀` on `ℋ_{en}`: `⟪𝒜₀ U, U⟫_{ℋ_{en}} = 0` for all `U ∈ D(𝒜)`. -/
theorem a0Op_inner_self {l : ℝ} (hl : 0 < l) (U : (a0Op hl).domain) :
    ⟪a0Op hl U, (U : HEn hl)⟫_ℝ = 0 := by
  have h := a0Op_inner_skew hl U U
  rw [real_inner_comm] at h ⊢
  linarith

end Papers.arxiv_2201_00580

end
