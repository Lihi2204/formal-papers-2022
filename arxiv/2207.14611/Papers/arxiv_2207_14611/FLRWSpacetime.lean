module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Fernandez de Cordoba, R. Gallego
   Torrome, S. Gavasso, J. M. Isidro, "On the cosmological constant as a quantum operator",
   arXiv:2207.14611 (v1), https://arxiv.org/abs/2207.14611v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14611.Defs
public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.Lorentzian.ProductSpacetime
public import PaperLib.Geometry.Riemannian.WarpedIntervalSphere
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
import PaperLib.Geometry.Euclidean.CircleProjection
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# FLRW Spacetime Geometries, Spatial Warped Shells, Curvature, and Radial Laplacians

This module formalizes the Lorentzian and spatial Riemannian geometry of the three homogeneous
and isotropic Friedmann--Lemaître--Robertson--Walker (FLRW) spacetimes in Section 3 of
*On the cosmological constant as a quantum operator* (`arXiv:2207.14611v1`) under standard Lean
axioms:

* **4D Warped Lorentzian FLRW metric**: `flrwLorentzMetric` constructs the warped Lorentzian
  metric $a(t)^2 g_M \oplus (-\mathrm{d}t^2)$ (the $(-,+,+,+)$ signature counterpart of
  $\mathrm{d}s^2 = \mathrm{d}t^2 - a(t)^2 g_M$) together with its future time orientation
  `flrwTimeOrientation`, signature theorem `isLorentzianMetric_flrwLorentzMetric`, present-era
  slice restriction `flrwLorentzMetric_present_slice` ($a(t_0) = 1$), and $(3, 1)$
  instantiations on $\mathbb{R}^3$, $S^3(R_0)$, and the three radial shells.
* **Three spatial FLRW warped shells**: `flatShellMetric`, `sphericalShellMetric`, and
  `hyperbolicShellMetric` realized via `TauCeti.Manifold.warpedIntervalSphereMetric` ($m = 2$).
* **O'Neill Ricci curvature**: `ricciTensor_flatShell_eq_zero`, `ricciTensor_sphericalShell_eq`
  ($\mathrm{Ric} = (2 / R_0^2) g$), and `ricciTensor_hyperbolicShell_eq`
  ($\mathrm{Ric} = -(2 / R_0^2) g$).
* **Radial Laplace--Beltrami operators**: `laplaceBeltrami_radial_flatShell`,
  `laplaceBeltrami_radial_sphericalShell`, and `laplaceBeltrami_radial_hyperbolicShell`.
* **Radial coordinate transformations**: `sphericalRadius` ($r = R_0 \sin\chi$) and
  `hyperbolicRadius` ($r = R_0 \sinh\chi$), inverse charts via `Real.arcsin` / `Real.arsinh`,
  and derivative/metric pullback identities.

## Source correspondence

* `main.tex` (compiled lines 97--179):
  - Eqs.,: `flrwLorentzMetric`,
    `flrwLorentzMetric_present_slice`, `flatEuclideanFLRWMetric`, `flatShellMetric`,
    `laplaceBeltrami_radial_flatShell`.
  - Eqs.,: `sphere3FLRWMetric`, `sphericalShellMetric`,
    `ricciTensor_sphericalShell_eq`, `laplaceBeltrami_radial_sphericalShell`,
    `sphericalRadius`, `sphericalAngleOfRadius`.
  - Eqs.,: `hyperbolicShellMetric`,
    `ricciTensor_hyperbolicShell_eq`, `laplaceBeltrami_radial_hyperbolicShell`,
    `hyperbolicRadius`, `hyperbolicAngleOfRadius`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold Metric Set Topology
open scoped ContDiff Manifold RealInnerProductSpace

namespace Papers.arxiv_2207_14611

open IncompressibleNavierStokes
open TauCeti (WithMetric)
open TauCeti.Manifold

/-! ### 1. Warped Lorentzian FLRW Spacetime Metric `a(t)² g_M ⊕ (-dt²)` -/

section FLRWLorentzMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Pointwise FLRW bilinear form `(v, w) ↦ a(t)² g_M(x)(v.1, w.1) - v.2 * w.2` on
`T_{(x, t)} (M × ℝ)`. -/
private def flrwBilin
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (a : ℝ → ℝ) (p : M × ℝ) :
    TangentSpace (I.prod 𝓘(ℝ, ℝ)) p →L[ℝ] TangentSpace (I.prod 𝓘(ℝ, ℝ)) p →L[ℝ] ℝ :=
  let e := tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p
  let fstL : (TangentSpace I p.1 × TangentSpace 𝓘(ℝ, ℝ) p.2) →L[ℝ] TangentSpace I p.1 :=
    ContinuousLinearMap.fst ℝ (TangentSpace I p.1) (TangentSpace 𝓘(ℝ, ℝ) p.2)
  let sndL : (TangentSpace I p.1 × TangentSpace 𝓘(ℝ, ℝ) p.2) →L[ℝ] ℝ :=
    (NormedSpace.fromTangentSpace p.2).toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ (TangentSpace I p.1) (TangentSpace 𝓘(ℝ, ℝ) p.2))
  let b₁ := (ContinuousLinearMap.precomp ℝ fstL).comp ((a p.2 ^ 2 • g_M.inner p.1).comp fstL)
  let b₂ := sndL.smulRight sndL
  (ContinuousLinearMap.precomp ℝ e.toContinuousLinearMap).comp
    ((b₁ - b₂).comp e.toContinuousLinearMap)

private theorem flrwBilin_apply
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (a : ℝ → ℝ) (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    flrwBilin g_M a p v w =
      a p.2 ^ 2 * g_M.inner p.1 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1
          (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).1 -
        NormedSpace.fromTangentSpace p.2
            (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2 *
          NormedSpace.fromTangentSpace p.2
            (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).2 := by
  simp only [flrwBilin, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe]

/-- Smoothness of the warped FLRW bilinear form section on `M × ℝ`. -/
private theorem contMDiff_flrwBilin
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {a : ℝ → ℝ} (ha_smooth : ContDiff ℝ ∞ a) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ))
      ((I.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ)) ∞
      (fun p ↦ TotalSpace.mk' (E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ) p (flrwBilin g_M a p)) := by
  intro p₀
  rw [contMDiffAt_section_iff]
  have h₁ := g_M.contMDiff p₀.1
  rw [contMDiffAt_section_iff] at h₁
  let negMul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
    -(ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
  have hfst_sm : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I ∞ (Prod.fst : M × ℝ → M) p₀ :=
    contMDiff_fst.contMDiffAt
  have ha₂_sm : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : M × ℝ ↦ a p.2 ^ 2) p₀ :=
    ((ha_smooth.pow 2).contMDiff.comp contMDiff_snd).contMDiffAt
  have h := contMDiffAt_const (c := (ContinuousLinearMap.coprodEquivL ℝ :
      ((E →L[ℝ] ℝ) × (ℝ →L[ℝ] ℝ)) ≃L[ℝ] (E × ℝ →L[ℝ] ℝ)).toContinuousLinearMap)
    |>.clm_comp ((ha₂_sm.smul (h₁.comp p₀ hfst_sm)).clm_prodMap
      (contMDiffAt_const (c := negMul)))
  apply h.congr_of_eventuallyEq
  filter_upwards [(trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ)) : M × ℝ → Type _)
    p₀).open_baseSet.mem_nhds (mem_baseSet_trivializationAt (E × ℝ)
      (TangentSpace (I.prod 𝓘(ℝ, ℝ)) : M × ℝ → Type _) p₀)] with q hq
  have hq₁ : q.1 ∈ (trivializationAt E (TangentSpace I : M → Type _) p₀.1).baseSet := by
    simp only [TangentBundle.trivializationAt_baseSet] at hq ⊢; exact hq.1
  have hq₂ : q.2 ∈ (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) p₀.2).baseSet := by
    simp
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hq hq (by simp)]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_prodMap', ContinuousLinearEquiv.coe_coe, Prod.map_fst, Prod.map_snd,
    ContinuousLinearMap.coprodEquivL_apply_apply, Pi.smul_apply', smul_apply, smul_eq_mul]
  rw [inCoordinates_apply_eq₂ hq₁ hq₁ (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply, flrwBilin_apply]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hq, ← Trivialization.symmL_apply (R := ℝ) _ hq,
    ← Trivialization.symmL_apply (R := ℝ) _ hq₁, ← Trivialization.symmL_apply (R := ℝ) _ hq₁]
  have hq' : q ∈ (chartAt (ModelProd H ℝ) p₀).source := by simpa using hq
  rw [tangentSpaceProdEquiv_symmL_trivializationAt (I := I) (J := 𝓘(ℝ, ℝ)) hq',
    tangentSpaceProdEquiv_symmL_trivializationAt (I := I) (J := 𝓘(ℝ, ℝ)) hq']
  have hsymm₂ (r : ℝ) :
      NormedSpace.fromTangentSpace q.2
        ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) p₀.2).symmL ℝ q.2 r) = r := by
    rw [Trivialization.symmL_apply _ hq₂]
    have hs := (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) p₀.2).symm_apply_apply_mk hq₂
      ((NormedSpace.fromTangentSpace q.2).symm r)
    rw [trivializationAt_model_space_apply] at hs
    exact congrArg (NormedSpace.fromTangentSpace q.2) hs
  rw [hsymm₂ v.2, hsymm₂ w.2]
  simp only [negMul, neg_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

/-- The **warped Lorentzian FLRW spacetime metric** `a(t)² g_M ⊕ (-dt²)` on `M × ℝ` associated
to a smooth Riemannian metric `g_M` on `M` and a smooth positive scale factor `a : ℝ → ℝ`. -/
def flrwLorentzMetric
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (a : ℝ → ℝ) (ha_smooth : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t) :
    ContMDiffNondegenerateMetric (I := I.prod 𝓘(ℝ, ℝ)) (M := M × ℝ) where
  toContMDiffSection :=
    { toFun := flrwBilin g_M a
      contMDiff_toFun := contMDiff_flrwBilin g_M ha_smooth }
  symm p := ⟨fun v w ↦ by
    change flrwBilin g_M a p v w = flrwBilin g_M a p w v
    rw [flrwBilin_apply, flrwBilin_apply, g_M.symm,
      mul_comm (NormedSpace.fromTangentSpace p.2 _)]⟩
  nondegenerate p := by
    have ha₂ : 0 < a p.2 ^ 2 := pow_pos (ha_pos p.2) 2
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · apply (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).injective
      rw [map_zero]
      have h1 : (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1 = 0 := by
        by_contra hne
        have h := hv ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).symm
          ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1,
            (0 : TangentSpace 𝓘(ℝ, ℝ) p.2)))
        change flrwBilin g_M a p v _ = 0 at h
        rw [flrwBilin_apply, ContinuousLinearEquiv.apply_symm_apply] at h
        simp only [map_zero, mul_zero, sub_zero] at h
        exact (mul_pos ha₂ (g_M.pos p.1 _ hne)).ne' h
      have h2 : (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2 = 0 := by
        have h := hv ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).symm
          (0, (NormedSpace.fromTangentSpace p.2).symm 1))
        change flrwBilin g_M a p v _ = 0 at h
        rw [flrwBilin_apply, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearEquiv.apply_symm_apply] at h
        simp only [map_zero, mul_zero, zero_sub, mul_one, neg_eq_zero] at h
        exact (NormedSpace.fromTangentSpace p.2).injective (h.trans (map_zero _).symm)
      exact Prod.ext h1 h2
    · apply (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).injective
      rw [map_zero]
      have h1 : (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1 = 0 := by
        by_contra hne
        have h := hv ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).symm
          ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1,
            (0 : TangentSpace 𝓘(ℝ, ℝ) p.2)))
        change flrwBilin g_M a p _ v = 0 at h
        rw [flrwBilin_apply, ContinuousLinearEquiv.apply_symm_apply] at h
        simp only [map_zero, zero_mul, sub_zero] at h
        exact (mul_pos ha₂ (g_M.pos p.1 _ hne)).ne' h
      have h2 : (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2 = 0 := by
        have h := hv ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).symm
          (0, (NormedSpace.fromTangentSpace p.2).symm 1))
        change flrwBilin g_M a p _ v = 0 at h
        rw [flrwBilin_apply, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearEquiv.apply_symm_apply] at h
        simp only [map_zero, zero_apply, mul_zero, zero_sub, one_mul, neg_eq_zero] at h
        exact (NormedSpace.fromTangentSpace p.2).injective (h.trans (map_zero _).symm)
      exact Prod.ext h1 h2

/-- Evaluation of `flrwLorentzMetric g_M a ha_smooth ha_pos` on tangent vectors of `M × ℝ`. -/
@[simp]
theorem flrwLorentzMetric_apply
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (a : ℝ → ℝ) (ha_smooth : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    flrwLorentzMetric g_M a ha_smooth ha_pos p v w =
      a p.2 ^ 2 * g_M.inner p.1 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1
          (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).1 -
        NormedSpace.fromTangentSpace p.2
            (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2 *
          NormedSpace.fromTangentSpace p.2
            (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).2 :=
  flrwBilin_apply g_M a p v w

/-- The standard future time orientation `∂_t = (0, 1)` on the warped FLRW spacetime
`(M × ℝ, a(t)² g_M ⊕ (-dt²))`. -/
def flrwTimeOrientation
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (a : ℝ → ℝ) (ha_smooth : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t) :
    TimeOrientation (flrwLorentzMetric g_M a ha_smooth ha_pos) where
  timeField :=
    { toFun := prodVectorField (I := I) (J := 𝓘(ℝ, ℝ))
        (fun x : M ↦ (0 : TangentSpace I x))
        (fun t : ℝ ↦ (NormedSpace.fromTangentSpace t).symm 1)
      contMDiff_toFun := by
        have hzero : ContMDiff I I.tangent ∞
            (fun x : M ↦ TotalSpace.mk' E x (0 : TangentSpace I x)) := fun x₀ ↦ by
          rw [contMDiffAt_section_iff]
          refine (contMDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
          filter_upwards
            [(trivializationAt E (TangentSpace I : M → Type _) x₀).open_baseSet.mem_nhds
              (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x₀)] with y hy
          exact (trivializationAt E (TangentSpace I : M → Type _) x₀).linear ℝ hy |>.map_zero
        have hone : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
            (fun t : ℝ ↦ TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) t
              ((NormedSpace.fromTangentSpace t).symm 1)) := fun t₀ ↦ by
          rw [contMDiffAt_section_iff]
          exact (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun t ↦ by
              change ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) t₀)
                ⟨t, (NormedSpace.fromTangentSpace t).symm 1⟩).2 = (1 : ℝ)
              rw [trivializationAt_model_space_apply]; rfl)
        exact contMDiff_prodVectorField hzero hone }
  timelike p := by
    change flrwLorentzMetric g_M a ha_smooth ha_pos p
      (prodVectorField (I := I) (J := 𝓘(ℝ, ℝ)) (fun x : M ↦ (0 : TangentSpace I x))
        (fun t : ℝ ↦ (NormedSpace.fromTangentSpace t).symm 1) p)
      (prodVectorField (I := I) (J := 𝓘(ℝ, ℝ)) (fun x : M ↦ (0 : TangentSpace I x))
        (fun t : ℝ ↦ (NormedSpace.fromTangentSpace t).symm 1) p) < 0
    rw [flrwLorentzMetric_apply, tangentSpaceProdEquiv_prodVectorField]
    simp

/-- Components of `flrwTimeOrientation g_M a ...` under `tangentSpaceProdEquiv`. -/
theorem tangentSpaceProdEquiv_flrwTimeOrientation
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (a : ℝ → ℝ) (ha_smooth : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t) (p : M × ℝ) :
    tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p
        (flrwTimeOrientation g_M a ha_smooth ha_pos p) =
      (0, (NormedSpace.fromTangentSpace p.2).symm 1) :=
  tangentSpaceProdEquiv_prodVectorField _ _ p

/-- Pairing `flrwTimeOrientation` with a tangent vector `v` yields `-v.2`. -/
theorem flrwLorentzMetric_timeOrientation_apply
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (a : ℝ → ℝ) (ha_smooth : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    (p : M × ℝ) (v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    flrwLorentzMetric g_M a ha_smooth ha_pos p
        (flrwTimeOrientation g_M a ha_smooth ha_pos p) v =
      -(NormedSpace.fromTangentSpace p.2
        (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2) := by
  rw [flrwLorentzMetric_apply, tangentSpaceProdEquiv_flrwTimeOrientation]
  simp

/-- A tangent vector `v` on `M × ℝ` is future-causal for `flrwTimeOrientation` iff
`a(p.2)² g_M(v.1, v.1) ≤ v.2 ^ 2` and `0 < v.2`. -/
theorem isFutureCausalVector_flrw_iff
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (a : ℝ → ℝ) (ha_smooth : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    (p : M × ℝ) (v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    IsFutureCausalVector (flrwTimeOrientation g_M a ha_smooth ha_pos) p v ↔
      a p.2 ^ 2 * g_M.inner p.1 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1
          (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1 ≤
        (NormedSpace.fromTangentSpace p.2
          (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2) ^ 2 ∧
      0 < NormedSpace.fromTangentSpace p.2
        (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2 := by
  rw [isFutureCausalVector_iff, flrwLorentzMetric_apply, flrwLorentzMetric_timeOrientation_apply]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by linarith⟩

/-- **Signature of a warped Lorentzian FLRW spacetime**: `(M × ℝ, a(t)² g_M ⊕ (-dt²))` has
Lorentzian signature `(dim M, 1)` everywhere. -/
theorem isLorentzianMetric_flrwLorentzMetric [FiniteDimensional ℝ E]
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (a : ℝ → ℝ) (ha_smooth : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t) :
    IsLorentzianMetric (Module.finrank ℝ E)
      (flrwLorentzMetric g_M a ha_smooth ha_pos) := by
  rw [isLorentzianMetric_iff]
  intro p
  let Q₁ : QuadraticForm ℝ (TangentSpace I p.1) :=
    (a p.2 ^ 2 • g_M.inner p.1).toBilinForm.toQuadraticMap
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  let Q₂ : QuadraticForm ℝ ℝ := -Qsq
  let eL : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p ≃ₗ[ℝ] (TangentSpace I p.1 × ℝ) :=
    (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).toLinearEquiv.trans
      ((LinearEquiv.refl ℝ (TangentSpace I p.1)).prodCongr
        (NormedSpace.fromTangentSpace p.2).toLinearEquiv)
  let e : ((flrwLorentzMetric g_M a ha_smooth ha_pos p).toBilinForm.toQuadraticMap).IsometryEquiv
      (Q₁.prod Q₂) :=
    { toLinearEquiv := eL
      map_app' := fun v ↦ by
        change flrwLorentzMetric g_M a ha_smooth ha_pos p v v =
          a p.2 ^ 2 * g_M.inner p.1 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1
              (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1 +
            -(NormedSpace.fromTangentSpace p.2
                (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2 *
              NormedSpace.fromTangentSpace p.2
                (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2)
        rw [flrwLorentzMetric_apply]; ring }
  have hpd₁ : Q₁.PosDef := fun v hv ↦ by
    change 0 < a p.2 ^ 2 * g_M.inner p.1 v v
    exact mul_pos (pow_pos (ha_pos p.2) 2) (g_M.pos p.1 v hv)
  have hneg₁ : sigNeg Q₁ = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q₁).mp hpd₁).1
  have hpos₁ : sigPos Q₁ = Module.finrank ℝ E := by
    have hnd₁ : Q₁.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q₁).mp hpd₁).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q₁ hnd₁
    have hrank : Module.finrank ℝ (TangentSpace I p.1) = Module.finrank ℝ E := rfl
    rw [hneg₁, hrank] at hsum; omega
  have hpd₂ : Qsq.PosDef := fun r hr ↦ by
    change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr
  have hneg₂ : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd₂).1
  have hpos₂ : sigPos Qsq = 1 := by
    have hnd₂ : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd₂).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd₂
    have hrank : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
    rw [hneg₂, hrank] at hsum; omega
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨e⟩,
      QuadraticForm.sigPos_prod]
    change sigPos Q₁ + sigPos (-Qsq) = Module.finrank ℝ E
    rw [sigPos_neg, hpos₁, hneg₂, add_zero]
  · rw [ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩,
      QuadraticForm.sigNeg_prod]
    change sigNeg Q₁ + sigNeg (-Qsq) = 1
    rw [sigNeg_neg, hneg₁, hpos₂, zero_add]

/-- Every constant-time slice `M × {t}` in a warped FLRW spacetime is a smooth spacelike
embedding. -/
theorem isSpacelikeEmbedding_flrwLorentzMetric_slice
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (a : ℝ → ℝ) (ha_smooth : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t) (t : ℝ) :
    IsSpacelikeEmbedding (flrwLorentzMetric g_M a ha_smooth ha_pos) (J := I)
      (fun x : M ↦ (x, t)) := by
  rw [isSpacelikeEmbedding_iff]
  refine ⟨contMDiff_id.prodMk contMDiff_const, ?_, fun x v hv ↦ ?_⟩
  · have hleft : Function.LeftInverse (Prod.fst : M × ℝ → M) (fun x : M ↦ (x, t)) :=
      fun _ ↦ rfl
    exact hleft.isEmbedding continuous_fst (continuous_id.prodMk continuous_const)
  · have h1 : (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (x, t)
        (mfderiv I (I.prod 𝓘(ℝ, ℝ)) (fun y : M ↦ (y, t)) x v)).1 = v := by
      rw [tangentSpaceProdEquiv_apply, mfderiv_prod_left]; rfl
    have h2 : (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (x, t)
        (mfderiv I (I.prod 𝓘(ℝ, ℝ)) (fun y : M ↦ (y, t)) x v)).2 = 0 := by
      rw [tangentSpaceProdEquiv_apply, mfderiv_prod_left]; rfl
    rw [flrwLorentzMetric_apply (p := (x, t)), h1, h2]
    simpa only [map_zero, mul_zero, sub_zero] using
      mul_pos (pow_pos (ha_pos t) 2) (g_M.pos x v hv)

/-- The exponential FLRW scale factor `flrwScaleFactor H₀ t₀` is `C^∞`-smooth on `ℝ`. -/
theorem contDiff_flrwScaleFactor (H₀ t₀ : ℝ) : ContDiff ℝ ∞ (flrwScaleFactor H₀ t₀) := by
  rw [show flrwScaleFactor H₀ t₀ = fun t ↦ Real.exp (H₀ * (t - t₀)) from
    funext (flrwScaleFactor_def H₀ t₀)]
  exact ContDiff.exp (contDiff_const.mul (contDiff_id.sub contDiff_const))

/-- At the present era `t = t₀`, `flrwScaleFactor H₀ t₀ t₀ = 1`, so `flrwLorentzMetric` restricts
on horizontal vectors tangent to the slice `M × {t₀}` to `g_M.inner x`. -/
theorem flrwLorentzMetric_present_slice
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (H₀ t₀ : ℝ) (x : M) (v w : TangentSpace I x) :
    flrwLorentzMetric g_M (flrwScaleFactor H₀ t₀) (contDiff_flrwScaleFactor H₀ t₀)
        (flrwScaleFactor_pos H₀ t₀) (x, t₀)
        (mfderiv I (I.prod 𝓘(ℝ, ℝ)) (fun y : M ↦ (y, t₀)) x v)
        (mfderiv I (I.prod 𝓘(ℝ, ℝ)) (fun y : M ↦ (y, t₀)) x w) =
      g_M.inner x v w := by
  have h1 (u : TangentSpace I x) : (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (x, t₀)
      (mfderiv I (I.prod 𝓘(ℝ, ℝ)) (fun y : M ↦ (y, t₀)) x u)).1 = u := by
    rw [tangentSpaceProdEquiv_apply, mfderiv_prod_left]; rfl
  have h2 (u : TangentSpace I x) : (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (x, t₀)
      (mfderiv I (I.prod 𝓘(ℝ, ℝ)) (fun y : M ↦ (y, t₀)) x u)).2 = 0 := by
    rw [tangentSpaceProdEquiv_apply, mfderiv_prod_left]; rfl
  rw [flrwLorentzMetric_apply, h1 v, h1 w, h2 v, h2 w, flrwScaleFactor_present]
  simp

/-- Horizontal vectors `(tangentSpaceProdEquiv (x, t₀)).symm (v, 0)` at the present era `t = t₀`
pair identically to `g_M.inner x v w`. -/
theorem flrwLorentzMetric_present_horizontal
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (H₀ t₀ : ℝ) (x : M) (v w : TangentSpace I x) :
    flrwLorentzMetric g_M (flrwScaleFactor H₀ t₀) (contDiff_flrwScaleFactor H₀ t₀)
        (flrwScaleFactor_pos H₀ t₀) (x, t₀)
        ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (x, t₀)).symm (v, 0))
        ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (x, t₀)).symm (w, 0)) =
      g_M.inner x v w := by
  rw [flrwLorentzMetric_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, flrwScaleFactor_present]
  simp

end FLRWLorentzMetric

/-! ### 2. 3D FLRW Models on `ℝ³` and `S³(R₀)` with Signature `(3, 1)` -/

section Spatial3DFLRW

/-- The canonical flat Euclidean Riemannian metric on `Vec3 = EuclideanSpace ℝ (Fin 3)`. -/
def euclidean3Metric :
    ContMDiffRiemannianMetric 𝓘(ℝ, Vec3) ∞ Vec3 (fun x : Vec3 ↦ TangentSpace 𝓘(ℝ, Vec3) x) :=
  (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := 𝓘(ℝ, Vec3)) (n := ω) (F := Vec3)
    (V := fun x : Vec3 ↦ TangentSpace 𝓘(ℝ, Vec3) x)).ofLE le_top

@[simp]
theorem euclidean3Metric_inner (x : Vec3) (v w : TangentSpace 𝓘(ℝ, Vec3) x) :
    euclidean3Metric.inner x v w = inner ℝ v w := by
  rw [euclidean3Metric, ContMDiffRiemannianMetric.ofLE_inner,
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

/-- The 4D flat FLRW spacetime metric `a(t)² (dx² + dy² + dz²) ⊕ (-dt²)` on `Vec3 × ℝ`. -/
def flatEuclideanFLRWMetric (H₀ t₀ : ℝ) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Vec3).prod 𝓘(ℝ, ℝ)) (M := Vec3 × ℝ) :=
  flrwLorentzMetric euclidean3Metric (flrwScaleFactor H₀ t₀)
    (contDiff_flrwScaleFactor H₀ t₀) (flrwScaleFactor_pos H₀ t₀)

theorem flatEuclideanFLRWMetric_def (H₀ t₀ : ℝ) :
    flatEuclideanFLRWMetric H₀ t₀ =
      flrwLorentzMetric euclidean3Metric (flrwScaleFactor H₀ t₀)
        (contDiff_flrwScaleFactor H₀ t₀) (flrwScaleFactor_pos H₀ t₀) := by
  rw [flatEuclideanFLRWMetric]

/-- The 4D flat FLRW spacetime has Lorentzian signature `(3, 1)`. -/
theorem isLorentzianMetric_flatEuclideanFLRWMetric (H₀ t₀ : ℝ) :
    IsLorentzianMetric 3 (flatEuclideanFLRWMetric H₀ t₀) := by
  rw [flatEuclideanFLRWMetric_def]
  have h := isLorentzianMetric_flrwLorentzMetric euclidean3Metric (flrwScaleFactor H₀ t₀)
    (contDiff_flrwScaleFactor H₀ t₀) (flrwScaleFactor_pos H₀ t₀)
  rwa [finrank_euclideanSpace_fin] at h

local instance instFactFinrankFin4 :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨by simp⟩

/-- The 4D closed spherical FLRW spacetime metric `a(t)² g_{S³(R₀)} ⊕ (-dt²)` on
`S³ × ℝ` where `S³` is the unit sphere in `EuclideanSpace ℝ (Fin 4)` equipped with
`TauCeti.sphereRoundMetricOfRadius R₀ hR₀`. -/
def sphere3FLRWMetric (R₀ : ℝ) (hR₀ : 0 < R₀) (H₀ t₀ : ℝ) :
    ContMDiffNondegenerateMetric (I := (𝓡 3).prod 𝓘(ℝ, ℝ))
      (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) :=
  flrwLorentzMetric
    (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 4)) (n := 3) R₀ hR₀)
    (flrwScaleFactor H₀ t₀) (contDiff_flrwScaleFactor H₀ t₀) (flrwScaleFactor_pos H₀ t₀)

theorem sphere3FLRWMetric_def (R₀ : ℝ) (hR₀ : 0 < R₀) (H₀ t₀ : ℝ) :
    sphere3FLRWMetric R₀ hR₀ H₀ t₀ =
      flrwLorentzMetric
        (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 4)) (n := 3) R₀ hR₀)
        (flrwScaleFactor H₀ t₀) (contDiff_flrwScaleFactor H₀ t₀) (flrwScaleFactor_pos H₀ t₀) := by
  rw [sphere3FLRWMetric]

/-- The 4D spherical FLRW spacetime on `S³(R₀) × ℝ` has Lorentzian signature `(3, 1)`. -/
theorem isLorentzianMetric_sphere3FLRWMetric (R₀ : ℝ) (hR₀ : 0 < R₀) (H₀ t₀ : ℝ) :
    IsLorentzianMetric 3 (sphere3FLRWMetric R₀ hR₀ H₀ t₀) := by
  rw [sphere3FLRWMetric_def]
  have h := isLorentzianMetric_flrwLorentzMetric
    (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 4)) (n := 3) R₀ hR₀)
    (flrwScaleFactor H₀ t₀) (contDiff_flrwScaleFactor H₀ t₀) (flrwScaleFactor_pos H₀ t₀)
  rwa [finrank_euclideanSpace_fin] at h

end Spatial3DFLRW

/-! ### 3. Three Spatial FLRW Warped Shells via `warpedIntervalSphereMetric` (`m = 2`) -/

section WarpedShells

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Flat spatial FLRW radial shell `[a, b] ×_r S²` (`0 < a < b`) carrying the metric
`dr² + r² g_{S²}`. -/
def flatShellMetric (a b : ℝ) [hab : Fact (a < b)] (ha : 0 < a) :
    ContMDiffRiemannianMetric ((𝓡∂ 1).prod (𝓡 2)) ∞
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))
      (fun p : WithMetric (flatIccMetric a b) ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p) :=
  warpedIntervalSphereMetric a b 2 id contDiff_id (fun _ ht ↦ lt_of_lt_of_le ha ht.1)

theorem flatShellMetric_def (a b : ℝ) [hab : Fact (a < b)] (ha : 0 < a) :
    flatShellMetric a b ha =
      warpedIntervalSphereMetric a b 2 id contDiff_id (fun _ ht ↦ lt_of_lt_of_le ha ht.1) := by
  rw [flatShellMetric]

@[simp]
theorem flatShellMetric_inner (a b : ℝ) [hab : Fact (a < b)] (ha : 0 < a)
    (p : WithMetric (flatIccMetric a b) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v w : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p) :
    (flatShellMetric a b ha).inner p v w =
      inner ℝ (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        flatIccCoord a b p.1 ^ 2 *
          inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by
  rw [flatShellMetric_def, warpedIntervalSphereMetric_inner]; rfl

/-- Warping function `t ↦ R₀ * Real.sin (t / R₀)` for the spherical spatial FLRW shell
on `[R₀ * a, R₀ * b]`. -/
def sphericalShellWarping (R₀ t : ℝ) : ℝ :=
  R₀ * Real.sin (t / R₀)

theorem sphericalShellWarping_def (R₀ t : ℝ) :
    sphericalShellWarping R₀ t = R₀ * Real.sin (t / R₀) := by
  rw [sphericalShellWarping]

@[simp]
theorem sphericalShellWarping_apply (R₀ t : ℝ) :
    sphericalShellWarping R₀ t = R₀ * Real.sin (t / R₀) := by
  rw [sphericalShellWarping]

theorem contDiff_sphericalShellWarping {R₀ : ℝ} (hR₀ : R₀ ≠ 0) :
    ContDiff ℝ ∞ (sphericalShellWarping R₀) := by
  rw [show sphericalShellWarping R₀ = fun t ↦ R₀ * Real.sin (t / R₀) from
    funext (sphericalShellWarping_def R₀)]
  exact contDiff_const.mul
    (Real.contDiff_sin.comp (contDiff_id.div contDiff_const fun _ ↦ hR₀))

theorem sphericalShellWarping_pos {R₀ a b t : ℝ} (hR₀ : 0 < R₀)
    (ha : 0 < a) (hb : b < Real.pi) (ht : t ∈ Icc (R₀ * a) (R₀ * b)) :
    0 < sphericalShellWarping R₀ t := by
  rw [sphericalShellWarping_apply]
  have h1 : a ≤ t / R₀ := (le_div_iff₀ hR₀).mpr (by linarith [ht.1])
  have h2 : t / R₀ ≤ b := (div_le_iff₀ hR₀).mpr (by linarith [ht.2])
  exact mul_pos hR₀ (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le ha h1) (lt_of_le_of_lt h2 hb))

/-- Spherical spatial FLRW shell `[R₀ * a, R₀ * b] ×_{R₀ sin(t/R₀)} S²` (`0 < R₀`,
`0 < a < b < π`) carrying the metric `dt² + R₀² sin²(t/R₀) g_{S²}`. -/
def sphericalShellMetric (R₀ : ℝ) (hR₀ : 0 < R₀) (a b : ℝ)
    (ha : 0 < a) (hb : b < Real.pi) [hab : Fact (R₀ * a < R₀ * b)] :
    ContMDiffRiemannianMetric ((𝓡∂ 1).prod (𝓡 2)) ∞
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))
      (fun p : WithMetric (flatIccMetric (R₀ * a) (R₀ * b)) ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p) :=
  warpedIntervalSphereMetric (R₀ * a) (R₀ * b) 2 (sphericalShellWarping R₀)
    (contDiff_sphericalShellWarping hR₀.ne')
    (fun _ ht ↦ sphericalShellWarping_pos hR₀ ha hb ht)

theorem sphericalShellMetric_def (R₀ : ℝ) (hR₀ : 0 < R₀) (a b : ℝ)
    (ha : 0 < a) (hb : b < Real.pi) [hab : Fact (R₀ * a < R₀ * b)] :
    sphericalShellMetric R₀ hR₀ a b ha hb =
      warpedIntervalSphereMetric (R₀ * a) (R₀ * b) 2 (sphericalShellWarping R₀)
        (contDiff_sphericalShellWarping hR₀.ne')
        (fun _ ht ↦ sphericalShellWarping_pos hR₀ ha hb ht) := by
  rw [sphericalShellMetric]

@[simp]
theorem sphericalShellMetric_inner (R₀ : ℝ) (hR₀ : 0 < R₀) (a b : ℝ)
    (ha : 0 < a) (hb : b < Real.pi) [hab : Fact (R₀ * a < R₀ * b)]
    (p : WithMetric (flatIccMetric (R₀ * a) (R₀ * b)) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v w : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p) :
    (sphericalShellMetric R₀ hR₀ a b ha hb).inner p v w =
      inner ℝ (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        R₀ ^ 2 * Real.sin (flatIccCoord (R₀ * a) (R₀ * b) p.1 / R₀) ^ 2 *
          inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by
  rw [sphericalShellMetric_def, warpedIntervalSphereMetric_inner, sphericalShellWarping_apply,
    mul_pow]

/-- Warping function `t ↦ R₀ * Real.sinh (t / R₀)` for the hyperbolic spatial FLRW shell
on `[R₀ * a, R₀ * b]`. -/
def hyperbolicShellWarping (R₀ t : ℝ) : ℝ :=
  R₀ * Real.sinh (t / R₀)

theorem hyperbolicShellWarping_def (R₀ t : ℝ) :
    hyperbolicShellWarping R₀ t = R₀ * Real.sinh (t / R₀) := by
  rw [hyperbolicShellWarping]

@[simp]
theorem hyperbolicShellWarping_apply (R₀ t : ℝ) :
    hyperbolicShellWarping R₀ t = R₀ * Real.sinh (t / R₀) := by
  rw [hyperbolicShellWarping]

theorem contDiff_hyperbolicShellWarping {R₀ : ℝ} (hR₀ : R₀ ≠ 0) :
    ContDiff ℝ ∞ (hyperbolicShellWarping R₀) := by
  rw [show hyperbolicShellWarping R₀ = fun t ↦ R₀ * Real.sinh (t / R₀) from
    funext (hyperbolicShellWarping_def R₀)]
  exact contDiff_const.mul
    (Real.contDiff_sinh.comp (contDiff_id.div contDiff_const fun _ ↦ hR₀))

theorem hyperbolicShellWarping_pos {R₀ a b t : ℝ} (hR₀ : 0 < R₀)
    (ha : 0 < a) (ht : t ∈ Icc (R₀ * a) (R₀ * b)) :
    0 < hyperbolicShellWarping R₀ t := by
  rw [hyperbolicShellWarping_apply]
  have h1 : a ≤ t / R₀ := (le_div_iff₀ hR₀).mpr (by linarith [ht.1])
  exact mul_pos hR₀ (Real.sinh_pos_iff.mpr (lt_of_lt_of_le ha h1))

/-- Hyperbolic spatial FLRW shell `[R₀ * a, R₀ * b] ×_{R₀ sinh(t/R₀)} S²` (`0 < R₀`,
`0 < a < b`) carrying the metric `dt² + R₀² sinh²(t/R₀) g_{S²}`. -/
def hyperbolicShellMetric (R₀ : ℝ) (hR₀ : 0 < R₀) (a b : ℝ)
    (ha : 0 < a) [hab : Fact (R₀ * a < R₀ * b)] :
    ContMDiffRiemannianMetric ((𝓡∂ 1).prod (𝓡 2)) ∞
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))
      (fun p : WithMetric (flatIccMetric (R₀ * a) (R₀ * b)) ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p) :=
  warpedIntervalSphereMetric (R₀ * a) (R₀ * b) 2 (hyperbolicShellWarping R₀)
    (contDiff_hyperbolicShellWarping hR₀.ne')
    (fun _ ht ↦ hyperbolicShellWarping_pos hR₀ ha ht)

theorem hyperbolicShellMetric_def (R₀ : ℝ) (hR₀ : 0 < R₀) (a b : ℝ)
    (ha : 0 < a) [hab : Fact (R₀ * a < R₀ * b)] :
    hyperbolicShellMetric R₀ hR₀ a b ha =
      warpedIntervalSphereMetric (R₀ * a) (R₀ * b) 2 (hyperbolicShellWarping R₀)
        (contDiff_hyperbolicShellWarping hR₀.ne')
        (fun _ ht ↦ hyperbolicShellWarping_pos hR₀ ha ht) := by
  rw [hyperbolicShellMetric]

@[simp]
theorem hyperbolicShellMetric_inner (R₀ : ℝ) (hR₀ : 0 < R₀) (a b : ℝ)
    (ha : 0 < a) [hab : Fact (R₀ * a < R₀ * b)]
    (p : WithMetric (flatIccMetric (R₀ * a) (R₀ * b)) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v w : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p) :
    (hyperbolicShellMetric R₀ hR₀ a b ha).inner p v w =
      inner ℝ (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        R₀ ^ 2 * Real.sinh (flatIccCoord (R₀ * a) (R₀ * b) p.1 / R₀) ^ 2 *
          inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by
  rw [hyperbolicShellMetric_def, warpedIntervalSphereMetric_inner, hyperbolicShellWarping_apply,
    mul_pow]

/-- 4D FLRW spacetime metric built over the flat spatial radial shell `[a, b] ×_r S²`. -/
def flatShellFLRWMetric (a b : ℝ) [hab : Fact (a < b)] (ha : 0 < a) (H₀ t₀ : ℝ) :
    ContMDiffNondegenerateMetric (I := ((𝓡∂ 1).prod (𝓡 2)).prod 𝓘(ℝ, ℝ))
      (M := WithMetric (flatShellMetric a b ha) × ℝ) :=
  flrwLorentzMetric (WithMetric.metric (flatShellMetric a b ha)) (flrwScaleFactor H₀ t₀)
    (contDiff_flrwScaleFactor H₀ t₀) (flrwScaleFactor_pos H₀ t₀)

theorem flatShellFLRWMetric_def (a b : ℝ) [hab : Fact (a < b)] (ha : 0 < a) (H₀ t₀ : ℝ) :
    flatShellFLRWMetric a b ha H₀ t₀ =
      flrwLorentzMetric (WithMetric.metric (flatShellMetric a b ha)) (flrwScaleFactor H₀ t₀)
        (contDiff_flrwScaleFactor H₀ t₀) (flrwScaleFactor_pos H₀ t₀) := by
  rw [flatShellFLRWMetric]

/-- The 4D flat-shell FLRW spacetime has Lorentzian signature `(3, 1)`. -/
theorem isLorentzianMetric_flatShellFLRWMetric
    (a b : ℝ) [hab : Fact (a < b)] (ha : 0 < a) (H₀ t₀ : ℝ) :
    IsLorentzianMetric 3 (flatShellFLRWMetric a b ha H₀ t₀) := by
  rw [flatShellFLRWMetric_def]
  have h := isLorentzianMetric_flrwLorentzMetric (WithMetric.metric (flatShellMetric a b ha))
    (flrwScaleFactor H₀ t₀) (contDiff_flrwScaleFactor H₀ t₀) (flrwScaleFactor_pos H₀ t₀)
  rwa [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h

/-- 4D FLRW spacetime metric built over the spherical spatial radial shell. -/
def sphericalShellFLRWMetric (R₀ : ℝ) (hR₀ : 0 < R₀) (a b : ℝ)
    (ha : 0 < a) (hb : b < Real.pi) [hab : Fact (R₀ * a < R₀ * b)] (H₀ t₀ : ℝ) :
    ContMDiffNondegenerateMetric (I := ((𝓡∂ 1).prod (𝓡 2)).prod 𝓘(ℝ, ℝ))
      (M := WithMetric (sphericalShellMetric R₀ hR₀ a b ha hb) × ℝ) :=
  flrwLorentzMetric (WithMetric.metric (sphericalShellMetric R₀ hR₀ a b ha hb))
    (flrwScaleFactor H₀ t₀) (contDiff_flrwScaleFactor H₀ t₀) (flrwScaleFactor_pos H₀ t₀)

theorem sphericalShellFLRWMetric_def (R₀ : ℝ) (hR₀ : 0 < R₀) (a b : ℝ)
    (ha : 0 < a) (hb : b < Real.pi) [hab : Fact (R₀ * a < R₀ * b)] (H₀ t₀ : ℝ) :
    sphericalShellFLRWMetric R₀ hR₀ a b ha hb H₀ t₀ =
      flrwLorentzMetric (WithMetric.metric (sphericalShellMetric R₀ hR₀ a b ha hb))
        (flrwScaleFactor H₀ t₀) (contDiff_flrwScaleFactor H₀ t₀) (flrwScaleFactor_pos H₀ t₀) := by
  rw [sphericalShellFLRWMetric]

/-- The 4D spherical-shell FLRW spacetime has Lorentzian signature `(3, 1)`. -/
theorem isLorentzianMetric_sphericalShellFLRWMetric
    (R₀ : ℝ) (hR₀ : 0 < R₀) (a b : ℝ) (ha : 0 < a) (hb : b < Real.pi)
    [hab : Fact (R₀ * a < R₀ * b)] (H₀ t₀ : ℝ) :
    IsLorentzianMetric 3 (sphericalShellFLRWMetric R₀ hR₀ a b ha hb H₀ t₀) := by
  rw [sphericalShellFLRWMetric_def]
  have h := isLorentzianMetric_flrwLorentzMetric
    (WithMetric.metric (sphericalShellMetric R₀ hR₀ a b ha hb))
    (flrwScaleFactor H₀ t₀) (contDiff_flrwScaleFactor H₀ t₀) (flrwScaleFactor_pos H₀ t₀)
  rwa [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h

/-- 4D FLRW spacetime metric built over the hyperbolic spatial radial shell. -/
def hyperbolicShellFLRWMetric (R₀ : ℝ) (hR₀ : 0 < R₀) (a b : ℝ)
    (ha : 0 < a) [hab : Fact (R₀ * a < R₀ * b)] (H₀ t₀ : ℝ) :
    ContMDiffNondegenerateMetric (I := ((𝓡∂ 1).prod (𝓡 2)).prod 𝓘(ℝ, ℝ))
      (M := WithMetric (hyperbolicShellMetric R₀ hR₀ a b ha) × ℝ) :=
  flrwLorentzMetric (WithMetric.metric (hyperbolicShellMetric R₀ hR₀ a b ha))
    (flrwScaleFactor H₀ t₀) (contDiff_flrwScaleFactor H₀ t₀) (flrwScaleFactor_pos H₀ t₀)

theorem hyperbolicShellFLRWMetric_def (R₀ : ℝ) (hR₀ : 0 < R₀) (a b : ℝ)
    (ha : 0 < a) [hab : Fact (R₀ * a < R₀ * b)] (H₀ t₀ : ℝ) :
    hyperbolicShellFLRWMetric R₀ hR₀ a b ha H₀ t₀ =
      flrwLorentzMetric (WithMetric.metric (hyperbolicShellMetric R₀ hR₀ a b ha))
        (flrwScaleFactor H₀ t₀) (contDiff_flrwScaleFactor H₀ t₀) (flrwScaleFactor_pos H₀ t₀) := by
  rw [hyperbolicShellFLRWMetric]

/-- The 4D hyperbolic-shell FLRW spacetime has Lorentzian signature `(3, 1)`. -/
theorem isLorentzianMetric_hyperbolicShellFLRWMetric
    (R₀ : ℝ) (hR₀ : 0 < R₀) (a b : ℝ) (ha : 0 < a)
    [hab : Fact (R₀ * a < R₀ * b)] (H₀ t₀ : ℝ) :
    IsLorentzianMetric 3 (hyperbolicShellFLRWMetric R₀ hR₀ a b ha H₀ t₀) := by
  rw [hyperbolicShellFLRWMetric_def]
  have h := isLorentzianMetric_flrwLorentzMetric
    (WithMetric.metric (hyperbolicShellMetric R₀ hR₀ a b ha))
    (flrwScaleFactor H₀ t₀) (contDiff_flrwScaleFactor H₀ t₀) (flrwScaleFactor_pos H₀ t₀)
  rwa [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h

end WarpedShells

/-! ### 4. O'Neill Ricci Curvature Verification of the 3 FLRW Geometries -/

section RicciCurvature

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private lemma hasDerivAt_sphericalShellWarping {R₀ : ℝ} (hR₀ : R₀ ≠ 0) (t : ℝ) :
    HasDerivAt (sphericalShellWarping R₀) (Real.cos (t / R₀)) t := by
  rw [show sphericalShellWarping R₀ = fun s ↦ R₀ * Real.sin (s / R₀) from
    funext (sphericalShellWarping_def R₀)]
  have hd0 := (Real.hasDerivAt_sin (t / R₀)).comp t ((hasDerivAt_id' t).div_const R₀)
  have hd : HasDerivAt (fun s ↦ R₀ * Real.sin (s / R₀))
      (R₀ * (Real.cos (t / R₀) * (1 / R₀))) t := hd0.const_mul R₀
  have heq : R₀ * (Real.cos (t / R₀) * (1 / R₀)) = Real.cos (t / R₀) := by field_simp [hR₀]
  exact heq ▸ hd

private lemma deriv_sphericalShellWarping {R₀ : ℝ} (hR₀ : R₀ ≠ 0) :
    deriv (sphericalShellWarping R₀) = fun t ↦ Real.cos (t / R₀) :=
  funext fun t ↦ (hasDerivAt_sphericalShellWarping hR₀ t).deriv

private lemma deriv_deriv_sphericalShellWarping {R₀ : ℝ} (hR₀ : R₀ ≠ 0) (t : ℝ) :
    deriv (deriv (sphericalShellWarping R₀)) t = -(sphericalShellWarping R₀ t) / R₀ ^ 2 := by
  rw [deriv_sphericalShellWarping hR₀]
  have hd0 := (Real.hasDerivAt_cos (t / R₀)).comp t ((hasDerivAt_id' t).div_const R₀)
  have hd : HasDerivAt (fun s ↦ Real.cos (s / R₀)) (-Real.sin (t / R₀) * (1 / R₀)) t := hd0
  rw [hd.deriv, sphericalShellWarping_apply]
  field_simp [hR₀]

private lemma hasDerivAt_hyperbolicShellWarping {R₀ : ℝ} (hR₀ : R₀ ≠ 0) (t : ℝ) :
    HasDerivAt (hyperbolicShellWarping R₀) (Real.cosh (t / R₀)) t := by
  rw [show hyperbolicShellWarping R₀ = fun s ↦ R₀ * Real.sinh (s / R₀) from
    funext (hyperbolicShellWarping_def R₀)]
  have hd0 := (Real.hasDerivAt_sinh (t / R₀)).comp t ((hasDerivAt_id' t).div_const R₀)
  have hd : HasDerivAt (fun s ↦ R₀ * Real.sinh (s / R₀))
      (R₀ * (Real.cosh (t / R₀) * (1 / R₀))) t := hd0.const_mul R₀
  have heq : R₀ * (Real.cosh (t / R₀) * (1 / R₀)) = Real.cosh (t / R₀) := by field_simp [hR₀]
  exact heq ▸ hd

private lemma deriv_hyperbolicShellWarping {R₀ : ℝ} (hR₀ : R₀ ≠ 0) :
    deriv (hyperbolicShellWarping R₀) = fun t ↦ Real.cosh (t / R₀) :=
  funext fun t ↦ (hasDerivAt_hyperbolicShellWarping hR₀ t).deriv

private lemma deriv_deriv_hyperbolicShellWarping {R₀ : ℝ} (hR₀ : R₀ ≠ 0) (t : ℝ) :
    deriv (deriv (hyperbolicShellWarping R₀)) t = hyperbolicShellWarping R₀ t / R₀ ^ 2 := by
  rw [deriv_hyperbolicShellWarping hR₀]
  have hd0 := (Real.hasDerivAt_cosh (t / R₀)).comp t ((hasDerivAt_id' t).div_const R₀)
  have hd : HasDerivAt (fun s ↦ Real.cosh (s / R₀)) (Real.sinh (t / R₀) * (1 / R₀)) t := hd0
  rw [hd.deriv, hyperbolicShellWarping_apply]
  field_simp [hR₀]

private lemma ricciTensor_flatShell_aux (a b : ℝ) [hab : Fact (a < b)] (ha : 0 < a)
    (p : WithMetric (warpedIntervalSphereMetric a b 2 id contDiff_id
      (fun _ ht ↦ lt_of_lt_of_le ha ht.1)))
    (V W : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p) :
    (leviCivitaConnection ((𝓡∂ 1).prod (𝓡 2))
        (WithMetric (warpedIntervalSphereMetric a b 2 id contDiff_id
          (fun _ ht ↦ lt_of_lt_of_le ha ht.1)))).ricciTensor p V W = 0 := by
  rw [ricciTensor_warpedIntervalSphere_eq]
  have hd1 : ∀ t : ℝ, deriv (id : ℝ → ℝ) t = 1 := fun t ↦ (hasDerivAt_id t).deriv
  have hd2 : deriv (deriv (id : ℝ → ℝ)) (flatIccCoord a b p.ofWithMetric.1) = 0 := by
    rw [show deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) from funext hd1]
    exact (hasDerivAt_const _ (1 : ℝ)).deriv
  rw [hd1, hd2]
  simp

/-- The Ricci tensor of the flat spatial FLRW shell `flatShellMetric a b ha` vanishes
identically (`Ric = 0`). -/
theorem ricciTensor_flatShell_eq_zero (a b : ℝ) [hab : Fact (a < b)] (ha : 0 < a)
    (p : WithMetric (flatShellMetric a b ha))
    (V W : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p) :
    (leviCivitaConnection ((𝓡∂ 1).prod (𝓡 2))
        (WithMetric (flatShellMetric a b ha))).ricciTensor p V W = 0 :=
  ricciTensor_flatShell_aux a b ha p V W

private lemma ricciTensor_sphericalShell_aux (R₀ : ℝ) (hR₀ : 0 < R₀) (a b : ℝ)
    (ha : 0 < a) (hb : b < Real.pi) [hab : Fact (R₀ * a < R₀ * b)]
    (p : WithMetric (warpedIntervalSphereMetric (R₀ * a) (R₀ * b) 2 (sphericalShellWarping R₀)
      (contDiff_sphericalShellWarping hR₀.ne')
      (fun _ ht ↦ sphericalShellWarping_pos hR₀ ha hb ht)))
    (V W : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p) :
    (leviCivitaConnection ((𝓡∂ 1).prod (𝓡 2))
        (WithMetric (warpedIntervalSphereMetric (R₀ * a) (R₀ * b) 2 (sphericalShellWarping R₀)
          (contDiff_sphericalShellWarping hR₀.ne')
          (fun _ ht ↦ sphericalShellWarping_pos hR₀ ha hb ht)))).ricciTensor p V W =
      (2 / R₀ ^ 2) * inner ℝ V W := by
  rw [ricciTensor_warpedIntervalSphere_eq, inner_warpedIntervalSphere_eq]
  set t := flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1
  have ht_mem : t ∈ Icc (R₀ * a) (R₀ * b) := by
    rw [show t = flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 from rfl, flatIccCoord_def]
    exact p.ofWithMetric.1.ofWithMetric.property
  have hsin_ne : Real.sin (t / R₀) ≠ 0 := by
    have hne := (sphericalShellWarping_pos hR₀ ha hb ht_mem).ne'
    rw [sphericalShellWarping_apply] at hne
    exact right_ne_zero_of_mul hne
  generalize ⟪((warpedTangentEquiv p) V).1, ((warpedTangentEquiv p) W).1⟫ = i1
  generalize ⟪((warpedTangentEquiv p) V).2, ((warpedTangentEquiv p) W).2⟫ = i2
  rw [deriv_deriv_sphericalShellWarping hR₀.ne' t,
    (hasDerivAt_sphericalShellWarping hR₀.ne' t).deriv, Nat.cast_ofNat,
    sphericalShellWarping_apply]
  have hpyth : 1 - Real.cos (t / R₀) ^ 2 = Real.sin (t / R₀) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (t / R₀)]
  rw [hpyth]
  field_simp [hR₀.ne', hsin_ne]
  ring

/-- The Ricci tensor of the spherical FLRW shell `sphericalShellMetric R₀ hR₀ a b ha hb`
is Einstein with positive constant curvature `(2 / R₀²) g`. -/
theorem ricciTensor_sphericalShell_eq (R₀ : ℝ) (hR₀ : 0 < R₀) (a b : ℝ)
    (ha : 0 < a) (hb : b < Real.pi) [hab : Fact (R₀ * a < R₀ * b)]
    (p : WithMetric (sphericalShellMetric R₀ hR₀ a b ha hb))
    (V W : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p) :
    (leviCivitaConnection ((𝓡∂ 1).prod (𝓡 2))
        (WithMetric (sphericalShellMetric R₀ hR₀ a b ha hb))).ricciTensor p V W =
      (2 / R₀ ^ 2) * inner ℝ V W :=
  ricciTensor_sphericalShell_aux R₀ hR₀ a b ha hb p V W

private lemma ricciTensor_hyperbolicShell_aux (R₀ : ℝ) (hR₀ : 0 < R₀) (a b : ℝ)
    (ha : 0 < a) [hab : Fact (R₀ * a < R₀ * b)]
    (p : WithMetric (warpedIntervalSphereMetric (R₀ * a) (R₀ * b) 2 (hyperbolicShellWarping R₀)
      (contDiff_hyperbolicShellWarping hR₀.ne')
      (fun _ ht ↦ hyperbolicShellWarping_pos hR₀ ha ht)))
    (V W : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p) :
    (leviCivitaConnection ((𝓡∂ 1).prod (𝓡 2))
        (WithMetric (warpedIntervalSphereMetric (R₀ * a) (R₀ * b) 2 (hyperbolicShellWarping R₀)
          (contDiff_hyperbolicShellWarping hR₀.ne')
          (fun _ ht ↦ hyperbolicShellWarping_pos hR₀ ha ht)))).ricciTensor p V W =
      -(2 / R₀ ^ 2) * inner ℝ V W := by
  rw [ricciTensor_warpedIntervalSphere_eq, inner_warpedIntervalSphere_eq]
  set t := flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1
  have ht_mem : t ∈ Icc (R₀ * a) (R₀ * b) := by
    rw [show t = flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 from rfl, flatIccCoord_def]
    exact p.ofWithMetric.1.ofWithMetric.property
  have hsinh_ne : Real.sinh (t / R₀) ≠ 0 := by
    have hne := (hyperbolicShellWarping_pos hR₀ ha ht_mem).ne'
    rw [hyperbolicShellWarping_apply] at hne
    exact right_ne_zero_of_mul hne
  generalize ⟪((warpedTangentEquiv p) V).1, ((warpedTangentEquiv p) W).1⟫ = i1
  generalize ⟪((warpedTangentEquiv p) V).2, ((warpedTangentEquiv p) W).2⟫ = i2
  rw [deriv_deriv_hyperbolicShellWarping hR₀.ne' t,
    (hasDerivAt_hyperbolicShellWarping hR₀.ne' t).deriv, Nat.cast_ofNat,
    hyperbolicShellWarping_apply]
  have hpyth : 1 - Real.cosh (t / R₀) ^ 2 = -(Real.sinh (t / R₀) ^ 2) := by
    linarith [Real.cosh_sq_sub_sinh_sq (t / R₀)]
  rw [hpyth]
  field_simp [hR₀.ne', hsinh_ne]
  ring

/-- The Ricci tensor of the hyperbolic FLRW shell `hyperbolicShellMetric R₀ hR₀ a b ha`
is Einstein with negative constant curvature `-(2 / R₀²) g`. -/
theorem ricciTensor_hyperbolicShell_eq (R₀ : ℝ) (hR₀ : 0 < R₀) (a b : ℝ)
    (ha : 0 < a) [hab : Fact (R₀ * a < R₀ * b)]
    (p : WithMetric (hyperbolicShellMetric R₀ hR₀ a b ha))
    (V W : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p) :
    (leviCivitaConnection ((𝓡∂ 1).prod (𝓡 2))
        (WithMetric (hyperbolicShellMetric R₀ hR₀ a b ha))).ricciTensor p V W =
      -(2 / R₀ ^ 2) * inner ℝ V W :=
  ricciTensor_hyperbolicShell_aux R₀ hR₀ a b ha p V W

end RicciCurvature

/-! ### 5. Radial Laplace--Beltrami Formulas on the 3 FLRW Spatial Shells -/

section RadialLaplaceBeltrami

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private lemma deriv_comp_div_const {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (R₀ : ℝ) :
    deriv (fun t ↦ g (t / R₀)) = fun t ↦ R₀⁻¹ * deriv g (t / R₀) := by
  funext t
  have hdg : DifferentiableAt ℝ g (t / R₀) := (hg.differentiable two_ne_zero) _
  have hd0 := hdg.hasDerivAt.comp t ((hasDerivAt_id' t).div_const R₀)
  have hd : HasDerivAt (fun s ↦ g (s / R₀)) (deriv g (t / R₀) * (1 / R₀)) t := hd0
  rw [hd.deriv, one_div, mul_comm]

private lemma deriv_deriv_comp_div_const {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {R₀ : ℝ}
    (hR₀ : R₀ ≠ 0) (t : ℝ) :
    deriv (deriv (fun s ↦ g (s / R₀))) t = (R₀ ^ 2)⁻¹ * deriv (deriv g) (t / R₀) := by
  rw [deriv_comp_div_const hg R₀]
  have hg1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hdg' : DifferentiableAt ℝ (deriv g) (t / R₀) := (hg1.differentiable one_ne_zero) _
  have hd0 := (hdg'.hasDerivAt.comp t ((hasDerivAt_id' t).div_const R₀)).const_mul R₀⁻¹
  have hd : HasDerivAt (fun s ↦ R₀⁻¹ * deriv g (s / R₀))
      (R₀⁻¹ * (deriv (deriv g) (t / R₀) * (1 / R₀))) t := hd0
  rw [hd.deriv]
  field_simp [hR₀]

private lemma laplaceBeltrami_radial_flatShell_aux (a b : ℝ) [hab : Fact (a < b)] (ha : 0 < a)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (p : WithMetric (warpedIntervalSphereMetric a b 2 id contDiff_id
      (fun _ ht ↦ lt_of_lt_of_le ha ht.1))) :
    laplaceBeltrami ((𝓡∂ 1).prod (𝓡 2))
        (fun q : WithMetric (warpedIntervalSphereMetric a b 2 id contDiff_id
          (fun _ ht ↦ lt_of_lt_of_le ha ht.1)) ↦ g (flatIccCoord a b q.ofWithMetric.1)) p =
      deriv (deriv g) (flatIccCoord a b p.ofWithMetric.1) +
        (2 / flatIccCoord a b p.ofWithMetric.1) *
          deriv g (flatIccCoord a b p.ofWithMetric.1) := by
  rw [laplaceBeltrami_radial hg]
  have hd : deriv (id : ℝ → ℝ) (flatIccCoord a b p.ofWithMetric.1) = 1 :=
    (hasDerivAt_id _).deriv
  rw [hd, Nat.cast_ofNat]
  simp only [id_eq]
  ring

/-- Radial Laplace--Beltrami operator on the flat spatial FLRW shell `[a, b] ×_r S²`:
`Δ u(r, ω) = g''(r) + (2 / r) g'(r)`. -/
theorem laplaceBeltrami_radial_flatShell (a b : ℝ) [hab : Fact (a < b)] (ha : 0 < a)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (p : WithMetric (flatShellMetric a b ha)) :
    laplaceBeltrami ((𝓡∂ 1).prod (𝓡 2))
        (fun q : WithMetric (flatShellMetric a b ha) ↦ g (flatIccCoord a b q.ofWithMetric.1))
        p =
      deriv (deriv g) (flatIccCoord a b p.ofWithMetric.1) +
        (2 / flatIccCoord a b p.ofWithMetric.1) *
          deriv g (flatIccCoord a b p.ofWithMetric.1) :=
  laplaceBeltrami_radial_flatShell_aux a b ha hg p

private lemma laplaceBeltrami_radial_sphericalShell_aux (R₀ : ℝ) (hR₀ : 0 < R₀) (a b : ℝ)
    (ha : 0 < a) (hb : b < Real.pi) [hab : Fact (R₀ * a < R₀ * b)]
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (p : WithMetric (warpedIntervalSphereMetric (R₀ * a) (R₀ * b) 2 (sphericalShellWarping R₀)
      (contDiff_sphericalShellWarping hR₀.ne')
      (fun _ ht ↦ sphericalShellWarping_pos hR₀ ha hb ht))) :
    laplaceBeltrami ((𝓡∂ 1).prod (𝓡 2))
        (fun q : WithMetric (warpedIntervalSphereMetric (R₀ * a) (R₀ * b) 2
          (sphericalShellWarping R₀) (contDiff_sphericalShellWarping hR₀.ne')
          (fun _ ht ↦ sphericalShellWarping_pos hR₀ ha hb ht)) ↦
            g (flatIccCoord (R₀ * a) (R₀ * b) q.ofWithMetric.1 / R₀)) p =
      (R₀ ^ 2)⁻¹ *
        (deriv (deriv g) (flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 / R₀) +
          2 * Real.cot (flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 / R₀) *
            deriv g (flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 / R₀)) := by
  let gtilde : ℝ → ℝ := fun t ↦ g (t / R₀)
  have hgtilde : ContDiff ℝ 2 gtilde := hg.comp (contDiff_id.div_const R₀)
  rw [laplaceBeltrami_radial hgtilde]
  set t := flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1
  have ht_mem : t ∈ Icc (R₀ * a) (R₀ * b) := by
    rw [show t = flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 from rfl, flatIccCoord_def]
    exact p.ofWithMetric.1.ofWithMetric.property
  have ht_pos : 0 < sphericalShellWarping R₀ t :=
    sphericalShellWarping_pos hR₀ ha hb ht_mem
  have hsin_ne : Real.sin (t / R₀) ≠ 0 := by
    have hne := ht_pos.ne'
    rw [sphericalShellWarping_apply] at hne
    exact right_ne_zero_of_mul hne
  rw [deriv_deriv_comp_div_const hg hR₀.ne' t, deriv_comp_div_const hg R₀,
    deriv_sphericalShellWarping hR₀.ne', sphericalShellWarping_apply, Real.cot_eq_cos_div_sin,
    Nat.cast_ofNat]
  field_simp [hR₀.ne', hsin_ne]

/-- Radial Laplace--Beltrami operator on the spherical FLRW shell
`[R₀ * a, R₀ * b] ×_{R₀ sin(t/R₀)} S²` for `u(t, ω) = g(t / R₀)`:
`Δ u = R₀⁻² (g''(χ) + 2 cot(χ) g'(χ))` with `χ = t / R₀`. -/
theorem laplaceBeltrami_radial_sphericalShell (R₀ : ℝ) (hR₀ : 0 < R₀) (a b : ℝ)
    (ha : 0 < a) (hb : b < Real.pi) [hab : Fact (R₀ * a < R₀ * b)]
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (p : WithMetric (sphericalShellMetric R₀ hR₀ a b ha hb)) :
    laplaceBeltrami ((𝓡∂ 1).prod (𝓡 2))
        (fun q : WithMetric (sphericalShellMetric R₀ hR₀ a b ha hb) ↦
          g (flatIccCoord (R₀ * a) (R₀ * b) q.ofWithMetric.1 / R₀)) p =
      (R₀ ^ 2)⁻¹ *
        (deriv (deriv g) (flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 / R₀) +
          2 * Real.cot (flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 / R₀) *
            deriv g (flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 / R₀)) :=
  laplaceBeltrami_radial_sphericalShell_aux R₀ hR₀ a b ha hb hg p

private lemma laplaceBeltrami_radial_hyperbolicShell_aux (R₀ : ℝ) (hR₀ : 0 < R₀) (a b : ℝ)
    (ha : 0 < a) [hab : Fact (R₀ * a < R₀ * b)]
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (p : WithMetric (warpedIntervalSphereMetric (R₀ * a) (R₀ * b) 2 (hyperbolicShellWarping R₀)
      (contDiff_hyperbolicShellWarping hR₀.ne')
      (fun _ ht ↦ hyperbolicShellWarping_pos hR₀ ha ht))) :
    laplaceBeltrami ((𝓡∂ 1).prod (𝓡 2))
        (fun q : WithMetric (warpedIntervalSphereMetric (R₀ * a) (R₀ * b) 2
          (hyperbolicShellWarping R₀) (contDiff_hyperbolicShellWarping hR₀.ne')
          (fun _ ht ↦ hyperbolicShellWarping_pos hR₀ ha ht)) ↦
            g (flatIccCoord (R₀ * a) (R₀ * b) q.ofWithMetric.1 / R₀)) p =
      (R₀ ^ 2)⁻¹ *
        (deriv (deriv g) (flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 / R₀) +
          2 * Real.coth (flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 / R₀) *
            deriv g (flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 / R₀)) := by
  let gtilde : ℝ → ℝ := fun t ↦ g (t / R₀)
  have hgtilde : ContDiff ℝ 2 gtilde := hg.comp (contDiff_id.div_const R₀)
  rw [laplaceBeltrami_radial hgtilde]
  set t := flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1
  have ht_mem : t ∈ Icc (R₀ * a) (R₀ * b) := by
    rw [show t = flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 from rfl, flatIccCoord_def]
    exact p.ofWithMetric.1.ofWithMetric.property
  have ht_pos : 0 < hyperbolicShellWarping R₀ t :=
    hyperbolicShellWarping_pos hR₀ ha ht_mem
  have hsinh_ne : Real.sinh (t / R₀) ≠ 0 := by
    have hne := ht_pos.ne'
    rw [hyperbolicShellWarping_apply] at hne
    exact right_ne_zero_of_mul hne
  rw [deriv_deriv_comp_div_const hg hR₀.ne' t, deriv_comp_div_const hg R₀,
    deriv_hyperbolicShellWarping hR₀.ne', hyperbolicShellWarping_apply, Real.coth_def,
    Nat.cast_ofNat]
  field_simp [hR₀.ne', hsinh_ne]

/-- Radial Laplace--Beltrami operator on the hyperbolic FLRW shell
`[R₀ * a, R₀ * b] ×_{R₀ sinh(t/R₀)} S²` for `u(t, ω) = g(t / R₀)`:
`Δ u = R₀⁻² (g''(χ) + 2 coth(χ) g'(χ))` with `χ = t / R₀`. -/
theorem laplaceBeltrami_radial_hyperbolicShell (R₀ : ℝ) (hR₀ : 0 < R₀) (a b : ℝ)
    (ha : 0 < a) [hab : Fact (R₀ * a < R₀ * b)]
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (p : WithMetric (hyperbolicShellMetric R₀ hR₀ a b ha)) :
    laplaceBeltrami ((𝓡∂ 1).prod (𝓡 2))
        (fun q : WithMetric (hyperbolicShellMetric R₀ hR₀ a b ha) ↦
          g (flatIccCoord (R₀ * a) (R₀ * b) q.ofWithMetric.1 / R₀)) p =
      (R₀ ^ 2)⁻¹ *
        (deriv (deriv g) (flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 / R₀) +
          2 * Real.coth (flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 / R₀) *
            deriv g (flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 / R₀)) :=
  laplaceBeltrami_radial_hyperbolicShell_aux R₀ hR₀ a b ha hg p

end RadialLaplaceBeltrami

/-! ### 6. Radial Coordinate Transformations `r = R₀ sin χ` and `r = R₀ sinh χ` -/

section RadialCoordinates

/-- Spherical FLRW radial coordinate `r(χ) = R₀ sin χ`. -/
def sphericalRadius (R₀ χ : ℝ) : ℝ :=
  R₀ * Real.sin χ

theorem sphericalRadius_def (R₀ χ : ℝ) :
    sphericalRadius R₀ χ = R₀ * Real.sin χ := by
  rw [sphericalRadius]

@[simp, grind =]
theorem sphericalRadius_apply (R₀ χ : ℝ) :
    sphericalRadius R₀ χ = R₀ * Real.sin χ := by
  rw [sphericalRadius]

/-- Inverse spherical radial coordinate `χ(r) = arcsin(r / R₀)` for `0 < χ < π / 2`. -/
def sphericalAngleOfRadius (R₀ r : ℝ) : ℝ :=
  Real.arcsin (r / R₀)

theorem sphericalAngleOfRadius_def (R₀ r : ℝ) :
    sphericalAngleOfRadius R₀ r = Real.arcsin (r / R₀) := by
  rw [sphericalAngleOfRadius]

@[simp, grind =]
theorem sphericalAngleOfRadius_apply (R₀ r : ℝ) :
    sphericalAngleOfRadius R₀ r = Real.arcsin (r / R₀) := by
  rw [sphericalAngleOfRadius]

theorem sphericalAngleOfRadius_sphericalRadius {R₀ χ : ℝ} (hR₀ : R₀ ≠ 0)
    (hχ₁ : -(Real.pi / 2) ≤ χ) (hχ₂ : χ ≤ Real.pi / 2) :
    sphericalAngleOfRadius R₀ (sphericalRadius R₀ χ) = χ := by
  rw [sphericalAngleOfRadius_apply, sphericalRadius_apply, mul_div_cancel_left₀ _ hR₀]
  exact Real.arcsin_sin hχ₁ hχ₂

theorem sphericalRadius_sphericalAngleOfRadius {R₀ r : ℝ} (hR₀ : 0 < R₀)
    (hr₁ : -R₀ ≤ r) (hr₂ : r ≤ R₀) :
    sphericalRadius R₀ (sphericalAngleOfRadius R₀ r) = r := by
  rw [sphericalRadius_apply, sphericalAngleOfRadius_apply, Real.sin_arcsin
    ((le_div_iff₀ hR₀).mpr (by linarith)) ((div_le_iff₀ hR₀).mpr (by linarith))]
  exact mul_div_cancel₀ r hR₀.ne'

theorem sphericalRadius_mem_Ioo {R₀ χ : ℝ} (hR₀ : 0 < R₀) (hχ₁ : 0 < χ)
    (hχ₂ : χ < Real.pi / 2) : sphericalRadius R₀ χ ∈ Ioo 0 R₀ := by
  rw [sphericalRadius_apply]
  have hsin_pos : 0 < Real.sin χ :=
    Real.sin_pos_of_pos_of_lt_pi hχ₁ (lt_trans hχ₂ (half_lt_self Real.pi_pos))
  have hsin_lt : Real.sin χ < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hχ₂.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hχ₂
  exact ⟨mul_pos hR₀ hsin_pos, by nlinarith⟩

theorem sphericalAngleOfRadius_mem_Ioo {R₀ r : ℝ} (hR₀ : 0 < R₀) (hr₁ : 0 < r) (hr₂ : r < R₀) :
    sphericalAngleOfRadius R₀ r ∈ Ioo 0 (Real.pi / 2) := by
  rw [sphericalAngleOfRadius_apply]
  exact ⟨Real.arcsin_pos.mpr (div_pos hr₁ hR₀),
    Real.arcsin_lt_pi_div_two.mpr ((div_lt_one hR₀).mpr hr₂)⟩

theorem hasDerivAt_sphericalRadius (R₀ χ : ℝ) :
    HasDerivAt (sphericalRadius R₀) (R₀ * Real.cos χ) χ := by
  rw [show sphericalRadius R₀ = fun t ↦ R₀ * Real.sin t from funext (sphericalRadius_def R₀)]
  exact (Real.hasDerivAt_sin χ).const_mul R₀

theorem deriv_sphericalRadius (R₀ χ : ℝ) :
    deriv (sphericalRadius R₀) χ = R₀ * Real.cos χ :=
  (hasDerivAt_sphericalRadius R₀ χ).deriv

theorem hasDerivAt_sphericalAngleOfRadius {R₀ r : ℝ} (hR₀ : 0 < R₀) (hr : r ∈ Ioo (-R₀) R₀) :
    HasDerivAt (sphericalAngleOfRadius R₀) (1 / (R₀ * Real.sqrt (1 - r ^ 2 / R₀ ^ 2))) r := by
  rw [show sphericalAngleOfRadius R₀ = fun s ↦ Real.arcsin (s / R₀) from
    funext (sphericalAngleOfRadius_def R₀)]
  have hne₁ : r / R₀ ≠ -1 := by
    apply ne_of_gt
    rw [lt_div_iff₀ hR₀]
    linarith [hr.1]
  have hne₂ : r / R₀ ≠ 1 := ((div_lt_one hR₀).mpr hr.2).ne
  have hd0 := (Real.hasDerivAt_arcsin hne₁ hne₂).comp r ((hasDerivAt_id' r).div_const R₀)
  have hd : HasDerivAt (fun s ↦ Real.arcsin (s / R₀))
      (1 / Real.sqrt (1 - (r / R₀) ^ 2) * (1 / R₀)) r := hd0
  have heq : 1 / Real.sqrt (1 - (r / R₀) ^ 2) * (1 / R₀) =
      1 / (R₀ * Real.sqrt (1 - r ^ 2 / R₀ ^ 2)) := by
    rw [div_pow]
    ring
  exact heq ▸ hd

theorem deriv_sphericalAngleOfRadius {R₀ r : ℝ} (hR₀ : 0 < R₀) (hr : r ∈ Ioo (-R₀) R₀) :
    deriv (sphericalAngleOfRadius R₀) r = 1 / (R₀ * Real.sqrt (1 - r ^ 2 / R₀ ^ 2)) :=
  (hasDerivAt_sphericalAngleOfRadius hR₀ hr).deriv

/-- Differential metric identity for Eq.:
`R₀² (dχ / dr)² = 1 / (1 - r² / R₀²)` for `r ∈ (-R₀, R₀)` (in particular `0 < χ < π / 2`). -/
theorem spherical_radial_metric_factor {R₀ r : ℝ} (hR₀ : 0 < R₀) (hr : r ∈ Ioo (-R₀) R₀) :
    R₀ ^ 2 * (deriv (sphericalAngleOfRadius R₀) r) ^ 2 = 1 / (1 - r ^ 2 / R₀ ^ 2) := by
  have hsq : r ^ 2 < R₀ ^ 2 := by
    have habs : |r| < |R₀| := by rw [abs_of_pos hR₀]; exact abs_lt.mpr hr
    exact sq_lt_sq.mpr habs
  have hpos : 0 < 1 - r ^ 2 / R₀ ^ 2 := sub_pos.mpr ((div_lt_one (pow_pos hR₀ 2)).mpr hsq)
  have hsqrt_ne : Real.sqrt (1 - r ^ 2 / R₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [deriv_sphericalAngleOfRadius hR₀ hr, div_pow, one_pow, mul_pow, Real.sq_sqrt hpos.le]
  field_simp [hR₀.ne', hpos.ne']

/-- Pullback of `R₀² dχ²` along a differentiable radial curve `r(t) ∈ (-R₀, R₀)`:
`R₀² (d/dt χ(r(t)))² = (dr/dt)² / (1 - r(t)² / R₀²)`. -/
theorem spherical_radial_metric_pullback {R₀ : ℝ} (hR₀ : 0 < R₀) {r : ℝ → ℝ} {t : ℝ}
    (hr_diff : DifferentiableAt ℝ r t) (hr_mem : r t ∈ Ioo (-R₀) R₀) :
    R₀ ^ 2 * (deriv (fun s ↦ sphericalAngleOfRadius R₀ (r s)) t) ^ 2 =
      (deriv r t) ^ 2 / (1 - r t ^ 2 / R₀ ^ 2) := by
  have hd0 := (hasDerivAt_sphericalAngleOfRadius hR₀ hr_mem).comp t hr_diff.hasDerivAt
  have hd : HasDerivAt (fun s ↦ sphericalAngleOfRadius R₀ (r s))
      (1 / (R₀ * Real.sqrt (1 - r t ^ 2 / R₀ ^ 2)) * deriv r t) t := hd0
  rw [hd.deriv, ← deriv_sphericalAngleOfRadius hR₀ hr_mem]
  calc R₀ ^ 2 * (deriv (sphericalAngleOfRadius R₀) (r t) * deriv r t) ^ 2
      = (R₀ ^ 2 * (deriv (sphericalAngleOfRadius R₀) (r t)) ^ 2) * deriv r t ^ 2 := by ring
    _ = (1 / (1 - r t ^ 2 / R₀ ^ 2)) * deriv r t ^ 2 := by
        rw [spherical_radial_metric_factor hR₀ hr_mem]
    _ = (deriv r t) ^ 2 / (1 - r t ^ 2 / R₀ ^ 2) := by ring

/-- Forward radial Jacobian identity for `r(χ) = R₀ sin χ`:
`(dr / dχ)² / (1 - r(χ)² / R₀²) = R₀²` on `(0, π / 2)` (whenever `cos χ ≠ 0`). -/
theorem spherical_radial_dx_sq_eq {R₀ χ : ℝ} (hR₀ : R₀ ≠ 0) (hcos : Real.cos χ ≠ 0) :
    (deriv (sphericalRadius R₀) χ) ^ 2 / (1 - sphericalRadius R₀ χ ^ 2 / R₀ ^ 2) = R₀ ^ 2 := by
  rw [deriv_sphericalRadius, sphericalRadius_apply]
  have hpyth : 1 - Real.sin χ ^ 2 = Real.cos χ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq χ]
  have hden : 1 - (R₀ * Real.sin χ) ^ 2 / R₀ ^ 2 = Real.cos χ ^ 2 := by
    rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hR₀)]
    exact hpyth
  rw [hden, mul_pow]
  field_simp [hcos]

/-- Hyperbolic FLRW radial coordinate `r(χ) = R₀ sinh χ`. -/
def hyperbolicRadius (R₀ χ : ℝ) : ℝ :=
  R₀ * Real.sinh χ

theorem hyperbolicRadius_def (R₀ χ : ℝ) :
    hyperbolicRadius R₀ χ = R₀ * Real.sinh χ := by
  rw [hyperbolicRadius]

@[simp, grind =]
theorem hyperbolicRadius_apply (R₀ χ : ℝ) :
    hyperbolicRadius R₀ χ = R₀ * Real.sinh χ := by
  rw [hyperbolicRadius]

/-- Inverse hyperbolic radial coordinate `χ(r) = arsinh(r / R₀)`. -/
def hyperbolicAngleOfRadius (R₀ r : ℝ) : ℝ :=
  Real.arsinh (r / R₀)

theorem hyperbolicAngleOfRadius_def (R₀ r : ℝ) :
    hyperbolicAngleOfRadius R₀ r = Real.arsinh (r / R₀) := by
  rw [hyperbolicAngleOfRadius]

@[simp, grind =]
theorem hyperbolicAngleOfRadius_apply (R₀ r : ℝ) :
    hyperbolicAngleOfRadius R₀ r = Real.arsinh (r / R₀) := by
  rw [hyperbolicAngleOfRadius]

theorem hyperbolicAngleOfRadius_hyperbolicRadius {R₀ : ℝ} (hR₀ : R₀ ≠ 0) (χ : ℝ) :
    hyperbolicAngleOfRadius R₀ (hyperbolicRadius R₀ χ) = χ := by
  rw [hyperbolicAngleOfRadius_apply, hyperbolicRadius_apply, mul_div_cancel_left₀ _ hR₀,
    Real.arsinh_sinh]

theorem hyperbolicRadius_hyperbolicAngleOfRadius {R₀ : ℝ} (hR₀ : R₀ ≠ 0) (r : ℝ) :
    hyperbolicRadius R₀ (hyperbolicAngleOfRadius R₀ r) = r := by
  rw [hyperbolicRadius_apply, hyperbolicAngleOfRadius_apply, Real.sinh_arsinh,
    mul_div_cancel₀ r hR₀]

theorem hyperbolicRadius_pos {R₀ χ : ℝ} (hR₀ : 0 < R₀) (hχ : 0 < χ) :
    0 < hyperbolicRadius R₀ χ := by
  rw [hyperbolicRadius_apply]
  exact mul_pos hR₀ (Real.sinh_pos_iff.mpr hχ)

theorem hyperbolicAngleOfRadius_pos {R₀ r : ℝ} (hR₀ : 0 < R₀) (hr : 0 < r) :
    0 < hyperbolicAngleOfRadius R₀ r := by
  rw [hyperbolicAngleOfRadius_apply]
  exact Real.arsinh_pos_iff.mpr (div_pos hr hR₀)

theorem hasDerivAt_hyperbolicRadius (R₀ χ : ℝ) :
    HasDerivAt (hyperbolicRadius R₀) (R₀ * Real.cosh χ) χ := by
  rw [show hyperbolicRadius R₀ = fun t ↦ R₀ * Real.sinh t from funext (hyperbolicRadius_def R₀)]
  exact (Real.hasDerivAt_sinh χ).const_mul R₀

theorem deriv_hyperbolicRadius (R₀ χ : ℝ) :
    deriv (hyperbolicRadius R₀) χ = R₀ * Real.cosh χ :=
  (hasDerivAt_hyperbolicRadius R₀ χ).deriv

theorem hasDerivAt_hyperbolicAngleOfRadius {R₀ : ℝ} (hR₀ : R₀ ≠ 0) (r : ℝ) :
    HasDerivAt (hyperbolicAngleOfRadius R₀) (1 / (R₀ * Real.sqrt (1 + r ^ 2 / R₀ ^ 2))) r := by
  rw [show hyperbolicAngleOfRadius R₀ = fun s ↦ Real.arsinh (s / R₀) from
    funext (hyperbolicAngleOfRadius_def R₀)]
  have hd0 := (Real.hasDerivAt_arsinh (r / R₀)).comp r ((hasDerivAt_id' r).div_const R₀)
  have hd : HasDerivAt (fun s ↦ Real.arsinh (s / R₀))
      ((Real.sqrt (1 + (r / R₀) ^ 2))⁻¹ * (1 / R₀)) r := hd0
  have heq : (Real.sqrt (1 + (r / R₀) ^ 2))⁻¹ * (1 / R₀) =
      1 / (R₀ * Real.sqrt (1 + r ^ 2 / R₀ ^ 2)) := by
    have hsqrt_ne : Real.sqrt (1 + r ^ 2 / R₀ ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [div_pow]
    field_simp [hR₀, hsqrt_ne]
  exact heq ▸ hd

theorem deriv_hyperbolicAngleOfRadius {R₀ : ℝ} (hR₀ : R₀ ≠ 0) (r : ℝ) :
    deriv (hyperbolicAngleOfRadius R₀) r = 1 / (R₀ * Real.sqrt (1 + r ^ 2 / R₀ ^ 2)) :=
  (hasDerivAt_hyperbolicAngleOfRadius hR₀ r).deriv

/-- Differential metric identity for Eq.:
`R₀² (dχ / dr)² = 1 / (1 + r² / R₀²)` for all `r : ℝ`. -/
theorem hyperbolic_radial_metric_factor {R₀ : ℝ} (hR₀ : 0 < R₀) (r : ℝ) :
    R₀ ^ 2 * (deriv (hyperbolicAngleOfRadius R₀) r) ^ 2 = 1 / (1 + r ^ 2 / R₀ ^ 2) := by
  have hpos : 0 < 1 + r ^ 2 / R₀ ^ 2 := by positivity
  rw [deriv_hyperbolicAngleOfRadius hR₀.ne' r, div_pow, one_pow, mul_pow, Real.sq_sqrt hpos.le]
  field_simp [hR₀.ne', hpos.ne']

/-- Pullback of `R₀² dχ²` along a differentiable radial curve `r(t)`:
`R₀² (d/dt χ(r(t)))² = (dr/dt)² / (1 + r(t)² / R₀²)`. -/
theorem hyperbolic_radial_metric_pullback {R₀ : ℝ} (hR₀ : 0 < R₀) {r : ℝ → ℝ} {t : ℝ}
    (hr_diff : DifferentiableAt ℝ r t) :
    R₀ ^ 2 * (deriv (fun s ↦ hyperbolicAngleOfRadius R₀ (r s)) t) ^ 2 =
      (deriv r t) ^ 2 / (1 + r t ^ 2 / R₀ ^ 2) := by
  have hd0 := (hasDerivAt_hyperbolicAngleOfRadius hR₀.ne' (r t)).comp t hr_diff.hasDerivAt
  have hd : HasDerivAt (fun s ↦ hyperbolicAngleOfRadius R₀ (r s))
      (1 / (R₀ * Real.sqrt (1 + r t ^ 2 / R₀ ^ 2)) * deriv r t) t := hd0
  rw [hd.deriv, ← deriv_hyperbolicAngleOfRadius hR₀.ne' (r t)]
  calc R₀ ^ 2 * (deriv (hyperbolicAngleOfRadius R₀) (r t) * deriv r t) ^ 2
      = (R₀ ^ 2 * (deriv (hyperbolicAngleOfRadius R₀) (r t)) ^ 2) * deriv r t ^ 2 := by ring
    _ = (1 / (1 + r t ^ 2 / R₀ ^ 2)) * deriv r t ^ 2 := by
        rw [hyperbolic_radial_metric_factor hR₀ (r t)]
    _ = (deriv r t) ^ 2 / (1 + r t ^ 2 / R₀ ^ 2) := by ring

/-- Forward radial Jacobian identity for `r(χ) = R₀ sinh χ`:
`(dr / dχ)² / (1 + r(χ)² / R₀²) = R₀²`. -/
theorem hyperbolic_radial_dx_sq_eq {R₀ : ℝ} (hR₀ : R₀ ≠ 0) (χ : ℝ) :
    (deriv (hyperbolicRadius R₀) χ) ^ 2 / (1 + hyperbolicRadius R₀ χ ^ 2 / R₀ ^ 2) = R₀ ^ 2 := by
  rw [deriv_hyperbolicRadius, hyperbolicRadius_apply]
  have hpyth : 1 + Real.sinh χ ^ 2 = Real.cosh χ ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq χ]
  have hden : 1 + (R₀ * Real.sinh χ) ^ 2 / R₀ ^ 2 = Real.cosh χ ^ 2 := by
    rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hR₀)]
    exact hpyth
  have hcosh_ne : Real.cosh χ ≠ 0 := (Real.cosh_pos χ).ne'
  rw [hden, mul_pow]
  field_simp [hcosh_ne]

end RadialCoordinates

end Papers.arxiv_2207_14611
