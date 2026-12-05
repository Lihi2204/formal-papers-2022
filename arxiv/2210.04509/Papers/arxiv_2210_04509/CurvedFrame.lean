module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sema Kazan, Cumali Yıldırım, "Screen Almost
   Semi-Invariant Lightlike Submanifolds of Indefinite Kaehler Manifolds", arXiv:2210.04509,
   https://arxiv.org/abs/2210.04509. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04509.ExampleAmbient
public import Papers.arxiv_2210_04509.Geodesic

import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Shared Orthogonal-Frame SASI Submanifold Builder in `ℝ¹²₂`

This module provides a reusable orthogonal-frame builder (`OrthogonalSASIData`,
`mkOrthogonalLightlike`, `mkOrthogonalSASI`, `flatAmbientDeriv`, and Gauss--Weingarten projection
helpers `mkGW_decomp`, `mkGW_gauss_decomp`) for constructing smooth curved proper `SASISubmanifold`
instances in `(ℝ¹²₂, \bar{ρ}, \bar{J})`.

## Main declarations

- `Papers.arxiv_2210_04509.flatAmbientDeriv`: ambient covariant derivative along immersions into
  `ℝ¹²₂`.
- `Papers.arxiv_2210_04509.OrthogonalSASIData`, `mkOrthogonalLightlike`, `mkOrthogonalSASI`:
  orthogonal-frame builder for curved proper `SASISubmanifold`s.
- `Papers.arxiv_2210_04509.mkGW_decomp`, `mkGW_gauss_decomp`: Gauss--Weingarten projection
  formulas.
-/

public section

open Bundle FiberBundle Function Module Set Topology VectorField
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2210_04509

/-! ### 1. Generic Ambient Derivative and Coordinate Calculus Helpers -/

/-- View a vector `u : V7` as a tangent vector in `TangentSpace 𝓘(ℝ, V7) _x`. -/
@[expose] noncomputable def toT7 {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    (_x : N) (u : V7) : TangentSpace 𝓘(ℝ, V7) _x := u
/-- View a tangent vector in `TangentSpace 𝓘(ℝ, V7) x` as a vector in `V7`. -/
@[expose] noncomputable def ofT7 {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    {x : N} (u : TangentSpace 𝓘(ℝ, V7) x) : V7 := u
theorem ofT7_zero {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N] (x : N) :
    ofT7 (0 : TangentSpace 𝓘(ℝ, V7) x) = 0 := rfl
theorem toT7_add {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N] (x : N)
    (u v : V7) : toT7 x (u + v) = toT7 x u + toT7 x v := rfl
theorem toT7_smul {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N] (x : N)
    (c : ℝ) (u : V7) : toT7 x (c • u) = c • toT7 x u := rfl
theorem ofT7_toT7 {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N] (x : N)
    (u : V7) : ofT7 (toT7 x u) = u := rfl
theorem toT7_ofT7 {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N] {x : N}
    (u : TangentSpace 𝓘(ℝ, V7) x) : toT7 x (ofT7 u) = u := rfl

private noncomputable def diffAtSub {H' N : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ V7 H'} [TopologicalSpace N] [ChartedSpace H' N] (x : N) :
    Submodule ℝ (N → V12) where
  carrier := {U : N → V12 | MDifferentiableAt I' 𝓘(ℝ, V12) U x}
  zero_mem' := mdifferentiableAt_const
  add_mem' ha hb := ha.add hb
  smul_mem' c _ ha := ha.const_smul c

private noncomputable def mvfderivExt {H' N : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ V7 H'} [TopologicalSpace N] [ChartedSpace H' N] (x : N) :
    (N → V12) →ₗ[ℝ] (TangentSpace I' x →L[ℝ] V12) :=
  let S := diffAtSub (I' := I') x
  let Q := Classical.choose S.exists_isCompl
  have hSQ : IsCompl S Q := Classical.choose_spec S.exists_isCompl
  let baseLM : S →ₗ[ℝ] (TangentSpace I' x →L[ℝ] V12) :=
    { toFun := fun U ↦ mvfderiv I' U.1 x
      map_add' := fun U V ↦ mvfderiv_add U.2 V.2
      map_smul' := fun c U ↦ by
        simp only [RingHom.id_apply]; exact TauCeti.mvfderiv_const_smul_field U.1 x c }
  baseLM.comp (Submodule.projectionOnto S Q hSQ)

private theorem mvfderivExt_of_mdiffAt {H' N : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ V7 H'} [TopologicalSpace N] [ChartedSpace H' N]
    {x : N} {U : N → V12} (hU : MDifferentiableAt I' 𝓘(ℝ, V12) U x) :
    mvfderivExt (I' := I') x U = mvfderiv I' U x := by
  dsimp only [mvfderivExt]; rw [LinearMap.comp_apply]
  exact congrArg (fun z : diffAtSub (I' := I') x ↦ mvfderiv I' z.1 x)
    (Submodule.projectionOnto_apply_of_mem_left
      (Classical.choose_spec (diffAtSub (I' := I') x).exists_isCompl) hU)

private theorem mdiffAt_comp_ext {H' N : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ V7 H'} [TopologicalSpace N] [ChartedSpace H' N]
    {ι : N → V12} (hι : ContMDiff I' 𝓘(ℝ, V12) ∞ ι) {x : N}
    {U : Π y : N, TangentSpace 𝓘(ℝ, V12) (ι y)} {U_ext : Π z : V12, TangentSpace 𝓘(ℝ, V12) z}
    (hU_ext : MDifferentiableAt 𝓘(ℝ, V12) (𝓘(ℝ, V12).prod 𝓘(ℝ, V12))
      (fun z : V12 ↦ TotalSpace.mk' V12 z (U_ext z)) (ι x))
    (hU_eq : ∀ᶠ y in 𝓝 x, U y = U_ext (ι y)) :
    MDifferentiableAt I' 𝓘(ℝ, V12) (fun y ↦ tangentV12ToV12 (U y)) x := by
  have hU_ext' : MDifferentiableAt 𝓘(ℝ, V12) 𝓘(ℝ, V12)
      (fun z : V12 ↦ tangentV12ToV12 (U_ext z)) (ι x) := by
    rw [mdifferentiableAt_section] at hU_ext
    refine hU_ext.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [trivializationAt_model_space_apply]; rfl
  exact (hU_ext'.comp x ((hι x).mdifferentiableAt (by simp))).congr_of_eventuallyEq
    (hU_eq.mono fun y hy ↦ congrArg tangentV12ToV12 hy)

/-- Flat ambient covariant derivative along an immersion `ι : N → V12` into `(ℝ¹²₂, \bar{ρ})`. -/
def flatAmbientDeriv {H' N : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ V7 H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    (ι : N → V12) (hι : ContMDiff I' 𝓘(ℝ, V12) ∞ ι) :
    PseudoRiemannian.AmbientDerivAlong (I' := I') indefR12Metric indefR12Cov ι where
  deriv U X x :=
    v12ToTangentV12 (ι x) (mvfderivExt (I' := I') x (fun y ↦ tangentV12ToV12 (U y)) (X x))
  deriv_add U V X x := by
    have hfun : (fun y ↦ tangentV12ToV12 ((U + V) y)) =
        (fun y ↦ tangentV12ToV12 (U y)) + (fun y ↦ tangentV12ToV12 (V y)) := rfl
    rw [hfun, map_add, add_apply]; rfl
  deriv_smul c U X x := by
    have hfun : (fun y ↦ tangentV12ToV12 ((c • U) y)) =
        c • (fun y ↦ tangentV12ToV12 (U y)) := rfl
    rw [hfun, map_smul, smul_apply]; rfl
  deriv_dir_add U X Y x := by simp; rfl
  deriv_dir_smul c U X x := by simp; rfl
  deriv_comp_eq {x U U_ext} hU_ext hU_eq X := by
    have hU_diff := mdiffAt_comp_ext hι hU_ext hU_eq
    have hU_ext' : MDifferentiableAt 𝓘(ℝ, V12) 𝓘(ℝ, V12)
        (fun z : V12 ↦ tangentV12ToV12 (U_ext z)) (ι x) := by
      rw [mdifferentiableAt_section] at hU_ext
      refine hU_ext.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
      simp only [trivializationAt_model_space_apply]; rfl
    have hev : (fun y ↦ tangentV12ToV12 (U y)) =ᶠ[𝓝 x]
        (fun y ↦ tangentV12ToV12 (U_ext (ι y))) :=
      hU_eq.mono fun y hy ↦ congrArg tangentV12ToV12 hy
    rw [mvfderivExt_of_mdiffAt hU_diff, hev.mvfderiv_eq]
    exact congrArg (fun L : TangentSpace I' x →L[ℝ] V12 ↦ L (X x))
      (mvfderiv_comp (I := 𝓘(ℝ, V12)) (I' := I')
        (g := fun z : V12 ↦ tangentV12ToV12 (U_ext z)) (f := ι) x hU_ext'
        ((hι x).mdifferentiableAt (by simp)))
  metric_compat {x U V} hU hV X := by
    rcases hU with ⟨U_ext, hU_ext, hU_eq⟩; rcases hV with ⟨V_ext, hV_ext, hV_eq⟩
    have hU_diff := mdiffAt_comp_ext hι hU_ext hU_eq
    have hV_diff := mdiffAt_comp_ext hι hV_ext hV_eq
    have hA : MDifferentiableAt I' 𝓘(ℝ, V12 →L[ℝ] ℝ)
        (fun y ↦ indefR12Bilin (tangentV12ToV12 (U y))) x :=
      ((indefR12Bilin.contMDiff (n := (1 : ℕ∞ω))).mdifferentiableAt one_ne_zero).comp x hU_diff
    have hclm := TauCeti.mvfderiv_clm_apply hA hV_diff (X x)
    have hA_deriv : mvfderiv I' (fun y ↦ indefR12Bilin (tangentV12ToV12 (U y))) x (X x) =
        indefR12Bilin (mvfderiv I' (fun y ↦ tangentV12ToV12 (U y)) x (X x)) :=
      indefR12Bilin.mvfderiv_comp_apply hU_diff (X x)
    rw [hA_deriv] at hclm
    change mvfderiv I' (fun y ↦ indefR12Bilin (tangentV12ToV12 (U y)) (tangentV12ToV12 (V y)))
        x (X x) =
      indefR12Bilin (mvfderivExt (I' := I') x (fun y ↦ tangentV12ToV12 (U y)) (X x))
        (tangentV12ToV12 (V x)) +
      indefR12Bilin (tangentV12ToV12 (U x))
        (mvfderivExt (I' := I') x (fun y ↦ tangentV12ToV12 (V y)) (X x))
    rw [mvfderivExt_of_mdiffAt hU_diff, mvfderivExt_of_mdiffAt hV_diff]
    exact hclm
  torsion_free {x X Y} hX hY := by
    have hιx := hι x
    have h2 : (2 : ℕ∞ω) ≤ ∞ := by simp
    have : IsManifold I' (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
    have hdY : MDifferentiableAt I' 𝓘(ℝ, V12)
        (fun y ↦ tangentV12ToV12 (mfderiv I' 𝓘(ℝ, V12) ι y (Y y))) x :=
      TauCeti.mdifferentiableAt_mvfderiv_apply (f := ι) hιx h2 hY
    have hdX : MDifferentiableAt I' 𝓘(ℝ, V12)
        (fun y ↦ tangentV12ToV12 (mfderiv I' 𝓘(ℝ, V12) ι y (X y))) x :=
      TauCeti.mdifferentiableAt_mvfderiv_apply (f := ι) hιx h2 hX
    rw [mvfderivExt_of_mdiffAt hdY, mvfderivExt_of_mdiffAt hdX]
    have hbr := mvfderiv_mlieBracket (I := I') (f := ι) hιx (by simp) hX hY
    change v12ToTangentV12 (ι x) (mvfderiv I' (fun y ↦ mvfderiv I' ι y (Y y)) x (X x)) -
        v12ToTangentV12 (ι x) (mvfderiv I' (fun y ↦ mvfderiv I' ι y (X y)) x (Y x)) =
      mfderiv I' 𝓘(ℝ, V12) ι x (mlieBracket I' X Y x)
    rw [← mvfderiv_apply_eq_mfderiv_apply]; exact hbr.symm

theorem flatAmbientDeriv_deriv_eq {H' N : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ V7 H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    {ι : N → V12} (hι : ContMDiff I' 𝓘(ℝ, V12) ∞ ι)
    {x : N} {U : Π y : N, TangentSpace 𝓘(ℝ, V12) (ι y)}
    (hU : MDifferentiableAt I' 𝓘(ℝ, V12) (fun y ↦ tangentV12ToV12 (U y)) x)
    (X : Π y : N, TangentSpace I' y) :
    tangentV12ToV12 ((flatAmbientDeriv ι hι).deriv U X x) =
      mvfderiv I' (fun y ↦ tangentV12ToV12 (U y)) x (X x) := by
  change mvfderivExt (I' := I') x (fun y ↦ tangentV12ToV12 (U y)) (X x) = _
  rw [mvfderivExt_of_mdiffAt hU]

theorem hasFDerivAt_v12_of_coords {f : V7 → V12} {df : Fin 12 → V7 →L[ℝ] ℝ} {y : V7}
    (h : ∀ i : Fin 12, HasFDerivAt (fun z ↦ f z i) (df i) y) :
    HasFDerivAt f
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 12 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi df)) y :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 12 ↦ ℝ)).symm.hasFDerivAt).comp y
    (hasFDerivAt_pi.mpr h)

theorem hasFDerivAt_coord (i : Fin 7) (y : V7) :
    HasFDerivAt (fun z : V7 ↦ z i) (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 7 ↦ ℝ) i) y :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 7 ↦ ℝ) i).hasFDerivAt

theorem contMDiff_v12_of_coords {f : V7 → V12}
    (h : ∀ i : Fin 12, ContDiff ℝ ∞ (fun z : V7 ↦ f z i)) :
    ContMDiff 𝓘(ℝ, V7) 𝓘(ℝ, V12) ∞ f :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 12 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr h)).contMDiff

theorem mfderiv_v12_of_coords {f : V7 → V12} {df : Fin 12 → V7 →L[ℝ] ℝ} {y : V7}
    (h : ∀ i : Fin 12, HasFDerivAt (fun z ↦ f z i) (df i) y) (v : V7) :
    tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) f y (toT7 y v)) =
      (WithLp.equiv 2 (Fin 12 → ℝ)).symm (fun i ↦ df i v) := by
  change tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) f y v) = _
  rw [(hasFDerivAt_v12_of_coords h).hasMFDerivAt.mfderiv]; rfl

theorem flatAmbientDeriv_of_coords {ι : V7 → V12}
    (hι : ContMDiff 𝓘(ℝ, V7) 𝓘(ℝ, V12) ∞ ι) {y : V7}
    {U : Π z : V7, TangentSpace 𝓘(ℝ, V12) (ι z)} {dU : Fin 12 → V7 →L[ℝ] ℝ}
    (hU : ∀ i : Fin 12, HasFDerivAt (fun z ↦ tangentV12ToV12 (U z) i) (dU i) y)
    (X : Π z : V7, TangentSpace 𝓘(ℝ, V7) z) :
    tangentV12ToV12 ((flatAmbientDeriv ι hι).deriv U X y) =
      (WithLp.equiv 2 (Fin 12 → ℝ)).symm (fun i ↦ dU i (X y)) := by
  have hf := hasFDerivAt_v12_of_coords hU
  rw [flatAmbientDeriv_deriv_eq hι hf.hasMFDerivAt.mdifferentiableAt X,
    mvfderiv_apply_eq_mfderiv_apply, hf.hasMFDerivAt.mfderiv]; rfl

theorem mdiffAt_section_open_iff {U : TopologicalSpace.Opens V7} {x : U}
    (V : Π y : U, TangentSpace 𝓘(ℝ, V7) y) :
    MDifferentiableAt 𝓘(ℝ, V7) (𝓘(ℝ, V7).prod 𝓘(ℝ, V7))
      (fun y : U ↦ TotalSpace.mk' V7 y (V y)) x ↔
    MDifferentiableAt 𝓘(ℝ, V7) 𝓘(ℝ, V7) (fun y : U ↦ ofT7 (V y)) x := by
  let eU := trivializationAt V7 (TangentSpace 𝓘(ℝ, V7) : U → Type _) x
  let eV := trivializationAt V7 (TangentSpace 𝓘(ℝ, V7) : V7 → Type _) (x : V7)
  have hev : (fun y : U ↦ (eU ⟨y, V y⟩).2) =ᶠ[𝓝 x] (fun y : U ↦ ofT7 (V y)) := by
    filter_upwards [eU.open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt (F := V7) (E := (TangentSpace 𝓘(ℝ, V7) : U → Type _)) x),
      continuousAt_subtype_val.eventually
        (eV.open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt (F := V7) (E := TangentSpace 𝓘(ℝ, V7)) (x : V7))),
      TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
        (I := 𝓘(ℝ, V7)) x] with y hy hyV heq
    have hL := heq (eU ⟨y, V y⟩).2
    have h1 : eU.symmL ℝ y (eU ⟨y, V y⟩).2 = V y := by
      have hc : (eU ⟨y, V y⟩).2 = eU.continuousLinearMapAt ℝ y (V y) := by
        rw [eU.continuousLinearMapAt_apply ℝ y, eU.coe_linearMapAt_of_mem hy]
      rw [hc, eU.symmL_continuousLinearMapAt hy]
    have h2 : eV.symmL ℝ (y : V7) (eU ⟨y, V y⟩).2 = (eU ⟨y, V y⟩).2 := by
      rw [eV.symmL_apply hyV]
      have hmk := congrArg (fun p : V7 × V7 ↦ p.2)
        (eV.apply_mk_symm (b := (y : V7)) hyV (eU ⟨y, V y⟩).2)
      dsimp only [eV] at hmk ⊢
      simp only [trivializationAt_model_space_apply] at hmk; exact hmk
    rw [h1, h2, TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hL; exact hL.symm
  rw [mdifferentiableAt_section]
  exact ⟨fun h ↦ h.congr_of_eventuallyEq hev.symm, fun h ↦ h.congr_of_eventuallyEq hev⟩

/-! ### 2. Shared Orthogonal-Frame SASI Builder -/

private noncomputable def V5Sub : Submodule ℝ V7 where
  carrier := {y : V7 | y 0 = 0 ∧ y 1 = 0}
  zero_mem' := by simp
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  smul_mem' c _ ha := ⟨by simp [ha.1], by simp [ha.2]⟩

private noncomputable def V5Equiv : V5Sub ≃ₗ[ℝ] (Fin 5 → ℝ) where
  toFun y i := y.1 ⟨i.1 + 2, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨(WithLp.equiv 2 (Fin 7 → ℝ)).symm ![0, 0, a 0, a 1, a 2, a 3, a 4], by simp [V5Sub]⟩
  left_inv y := by ext i; have hy := y.2; fin_cases i <;> simp [hy.1, hy.2]
  right_inv a := by ext i; fin_cases i <;> simp

private theorem finrank_V5Sub : Module.finrank ℝ V5Sub = 5 := by
  simpa using V5Equiv.finrank_eq.trans (Module.finrank_fin_fun ℝ)

private noncomputable def radSubT {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    (x : N) : Submodule ℝ (TangentSpace 𝓘(ℝ, V7) x) :=
  Submodule.span ℝ {toT7 x (e7 0), toT7 x (e7 1)}

private noncomputable def V5SubT {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    (x : N) : Submodule ℝ (TangentSpace 𝓘(ℝ, V7) x) where
  carrier := {y : TangentSpace 𝓘(ℝ, V7) x | ofT7 y 0 = 0 ∧ ofT7 y 1 = 0}
  zero_mem' := by simp [ofT7_zero]
  add_mem' {a b} ha hb := by
    have h0 : ofT7 (a + b) = ofT7 a + ofT7 b := rfl
    exact ⟨by change (ofT7 (a + b)).ofLp 0 = 0; rw [h0]; simp [ha.1, hb.1],
      by change (ofT7 (a + b)).ofLp 1 = 0; rw [h0]; simp [ha.2, hb.2]⟩
  smul_mem' c {a} ha := by
    have h0 : ofT7 (c • a) = c • ofT7 a := rfl
    exact ⟨by change (ofT7 (c • a)).ofLp 0 = 0; rw [h0]; simp [ha.1],
      by change (ofT7 (c • a)).ofLp 1 = 0; rw [h0]; simp [ha.2]⟩

private noncomputable def ltrSubT (p : V12) : Submodule ℝ (TangentSpace 𝓘(ℝ, V12) p) :=
  Submodule.span ℝ {v12ToTangentV12 p (ex1N1 0), v12ToTangentV12 p (ex1N2 0)}

private theorem mem_radSubT_iff {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    (x : N) (v : TangentSpace 𝓘(ℝ, V7) x) :
    v ∈ radSubT x ↔ ∃ a b : ℝ, v = a • toT7 x (e7 0) + b • toT7 x (e7 1) :=
  Submodule.mem_span_pair.trans ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩⟩

private theorem mem_ltrSubT_iff (p : V12) (w : TangentSpace 𝓘(ℝ, V12) p) :
    w ∈ ltrSubT p ↔
      ∃ a b : ℝ, w = a • v12ToTangentV12 p (ex1N1 0) + b • v12ToTangentV12 p (ex1N2 0) :=
  Submodule.mem_span_pair.trans ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩⟩

private theorem bilin_ex1_pair :
    indefR12Bilin (ex1F1 0) (ex1F1 0) = 0 ∧ indefR12Bilin (ex1F1 0) (ex1F2 0) = 0 ∧
    indefR12Bilin (ex1F2 0) (ex1F1 0) = 0 ∧ indefR12Bilin (ex1F2 0) (ex1F2 0) = 0 ∧
    indefR12Bilin (ex1N1 0) (ex1F1 0) = 1 ∧ indefR12Bilin (ex1N1 0) (ex1F2 0) = 0 ∧
    indefR12Bilin (ex1N2 0) (ex1F1 0) = 0 ∧ indefR12Bilin (ex1N2 0) (ex1F2 0) = 1 ∧
    indefR12Bilin (ex1N1 0) (ex1N1 0) = 0 ∧ indefR12Bilin (ex1N1 0) (ex1N2 0) = 0 ∧
    indefR12Bilin (ex1N2 0) (ex1N1 0) = 0 ∧ indefR12Bilin (ex1N2 0) (ex1N2 0) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [indefR12Bilin_apply, ex1F1_apply, ex1F2_apply, ex1N1_apply, ex1N2_apply]; norm_num

private theorem isCompl_radSubT_V5SubT {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    (x : N) : IsCompl (radSubT x) (V5SubT x) := by
  rw [isCompl_iff]
  refine ⟨disjoint_iff.mpr (Submodule.eq_bot_iff _ |>.mpr fun y hy ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun y _ ↦ ?_)⟩
  · rcases Submodule.mem_inf.mp hy with ⟨hr, hv⟩
    rcases (mem_radSubT_iff x y).mp hr with ⟨a, b, rfl⟩
    have hv' : ofT7 (a • toT7 x (e7 0) + b • toT7 x (e7 1)) 0 = 0 ∧
        ofT7 (a • toT7 x (e7 0) + b • toT7 x (e7 1)) 1 = 0 := hv
    change (a • e7 0 + b • e7 1) 0 = 0 ∧ (a • e7 0 + b • e7 1) 1 = 0 at hv'
    simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      e7_apply] at hv'
    norm_num at hv'; simp [hv'.1, hv'.2]
  · have hy_split : y = (ofT7 y 0 • toT7 x (e7 0) + ofT7 y 1 • toT7 x (e7 1)) +
        (y - (ofT7 y 0 • toT7 x (e7 0) + ofT7 y 1 • toT7 x (e7 1))) := by abel
    rw [hy_split]
    refine Submodule.add_mem_sup ((mem_radSubT_iff x _).mpr ⟨ofT7 y 0, ofT7 y 1, rfl⟩) ?_
    change ofT7 y 0 - (ofT7 y 0 • e7 0 + ofT7 y 1 • e7 1) 0 = 0 ∧
      ofT7 y 1 - (ofT7 y 0 • e7 0 + ofT7 y 1 • e7 1) 1 = 0
    simp [e7_apply]

/-- Orthogonal moving-frame data for a smooth 7-dimensional SASI-lightlike immersion into `ℝ¹²₂`. -/
structure OrthogonalSASIData (N : Type*) [TopologicalSpace N] [ChartedSpace V7 N]
    [IsManifold 𝓘(ℝ, V7) ∞ N] where
  /-- Immersion map from `N` into `ℝ¹²₂`. -/
  ι : N → V12
  hι : ContMDiff 𝓘(ℝ, V7) 𝓘(ℝ, V12) ∞ ι
  /-- Third coordinate-frame vector field on `N`. -/
  f3 : N → V7
  /-- Fourth coordinate-frame vector field on `N`. -/
  f4 : N → V7
  /-- Fifth coordinate-frame vector field on `N`. -/
  f5 : N → V7
  /-- Sixth coordinate-frame vector field on `N`. -/
  f6 : N → V7
  /-- Seventh coordinate-frame vector field on `N`. -/
  f7 : N → V7
  /-- Pushforward `dι(f3)` in `ℝ¹²₂`. -/
  F3 : N → V12
  /-- Pushforward `dι(f4)` in `ℝ¹²₂`. -/
  F4 : N → V12
  /-- Pushforward `dι(f5)` in `ℝ¹²₂`. -/
  F5 : N → V12
  /-- Pushforward `dι(f6)` in `ℝ¹²₂`. -/
  F6 : N → V12
  /-- Pushforward `dι(f7)` in `ℝ¹²₂`. -/
  F7 : N → V12
  /-- First screen-transversal unit vector field in `ℝ¹²₂`. -/
  W1 : N → V12
  /-- Second screen-transversal unit vector field in `ℝ¹²₂`. -/
  W2 : N → V12
  /-- Third screen-transversal unit vector field in `ℝ¹²₂`. -/
  W3 : N → V12
  /-- Coefficient of `F4` in `J₀(F3)`. -/
  α3 : N → ℝ
  /-- Coefficient of `W1` in `J₀(F3)`. -/
  β3 : N → ℝ
  /-- Coefficient of `F3` in `J₀(F4)`. -/
  α4 : N → ℝ
  /-- Coefficient of `W3` in `J₀(F4)`. -/
  β4 : N → ℝ
  /-- Coefficient of `F6` in `J₀(F5)`. -/
  c5 : N → ℝ
  hF1 : ∀ x : N, tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ι x (toT7 x (e7 0))) = ex1F1 0
  hF2 : ∀ x : N, tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ι x (toT7 x (e7 1))) = ex1F2 0
  hF3 : ∀ x : N, tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ι x (toT7 x (f3 x))) = F3 x
  hF4 : ∀ x : N, tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ι x (toT7 x (f4 x))) = F4 x
  hF5 : ∀ x : N, tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ι x (toT7 x (f5 x))) = F5 x
  hF6 : ∀ x : N, tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ι x (toT7 x (f6 x))) = F6 x
  hF7 : ∀ x : N, tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ι x (toT7 x (f7 x))) = F7 x
  hf_coords : ∀ x : N,
    (f3 x 0 = 0 ∧ f3 x 1 = 0) ∧ (f4 x 0 = 0 ∧ f4 x 1 = 0) ∧
    (f5 x 0 = 0 ∧ f5 x 1 = 0) ∧ (f6 x 0 = 0 ∧ f6 x 1 = 0) ∧ (f7 x 0 = 0 ∧ f7 x 1 = 0)
  h8_coords : ∀ (x : N) (i : Fin 8),
    let b : Fin 8 → V12 := ![F3 x, F4 x, F5 x, F6 x, F7 x, W1 x, W2 x, W3 x]
    (b i) 0 = 0 ∧ (b i) 1 = 0 ∧ (b i) 10 = 0 ∧ (b i) 11 = 0
  h8_ortho : ∀ (x : N) (i j : Fin 8), i ≠ j →
    let b : Fin 8 → V12 := ![F3 x, F4 x, F5 x, F6 x, F7 x, W1 x, W2 x, W3 x]
    indefR12Bilin (b i) (b j) = 0
  h8_pos : ∀ (x : N) (i : Fin 8),
    let b : Fin 8 → V12 := ![F3 x, F4 x, F5 x, F6 x, F7 x, W1 x, W2 x, W3 x]
    0 < indefR12Bilin (b i) (b i)
  hα3_ne : ∀ x : N, α3 x ≠ 0
  hβ3_ne : ∀ x : N, β3 x ≠ 0
  hα4_ne : ∀ x : N, α4 x ≠ 0
  hβ4_ne : ∀ x : N, β4 x ≠ 0
  hc5_ne : ∀ x : N, c5 x ≠ 0
  hJ_F5 : ∀ x : N, indefR12J₀ (F5 x) = c5 x • F6 x
  hJ_F7 : ∀ x : N, indefR12J₀ (F7 x) = W2 x
  hJ_F3 : ∀ x : N, indefR12J₀ (F3 x) = α3 x • F4 x + β3 x • W1 x
  hJ_F4 : ∀ x : N, indefR12J₀ (F4 x) = α4 x • F3 x + β4 x • W3 x

namespace OrthogonalSASIData

variable {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N] [IsManifold 𝓘(ℝ, V7) ∞ N]

/-- Orthogonal 8-frame `[F3, F4, F5, F6, F7, W1, W2, W3]` in the middle 8 coordinates of `ℝ¹²₂`. -/
def frame8 (d : OrthogonalSASIData N) (x : N) : Fin 8 → V12 :=
  ![d.F3 x, d.F4 x, d.F5 x, d.F6 x, d.F7 x, d.W1 x, d.W2 x, d.W3 x]

/-- Tangent 5-frame `[f3, f4, f5, f6, f7]` spanning the screen distribution in `V7`. -/
def frame5 (d : OrthogonalSASIData N) (x : N) : Fin 5 → V7 :=
  ![d.f3 x, d.f4 x, d.f5 x, d.f6 x, d.f7 x]

private theorem frame8_coords (d : OrthogonalSASIData N) (x : N) (i : Fin 8) :
    (d.frame8 x i) 0 = 0 ∧ (d.frame8 x i) 1 = 0 ∧
      (d.frame8 x i) 10 = 0 ∧ (d.frame8 x i) 11 = 0 := d.h8_coords x i

private theorem frame8_ortho (d : OrthogonalSASIData N) (x : N) {i j : Fin 8} (hij : i ≠ j) :
    indefR12Bilin (d.frame8 x i) (d.frame8 x j) = 0 := d.h8_ortho x i j hij

private theorem frame8_pos (d : OrthogonalSASIData N) (x : N) (i : Fin 8) :
    0 < indefR12Bilin (d.frame8 x i) (d.frame8 x i) := d.h8_pos x i

/-- Differential pushforward linear map `T_x N →ₗ[ℝ] V12` identified via `tangentV12ToV12`. -/
noncomputable def pushL (d : OrthogonalSASIData N) (x : N) :
    TangentSpace 𝓘(ℝ, V7) x →ₗ[ℝ] V12 where
  toFun v := tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) d.ι x v)
  map_add' u v := by rw [map_add]; rfl
  map_smul' r v := by rw [map_smul]; rfl

theorem pushL_apply (d : OrthogonalSASIData N) (x : N) (v : TangentSpace 𝓘(ℝ, V7) x) :
    d.pushL x v = tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) d.ι x v) := by rfl
theorem pushL_e7_0 (d : OrthogonalSASIData N) (x : N) :
    d.pushL x (toT7 x (e7 0)) = ex1F1 0 := d.hF1 x
theorem pushL_e7_1 (d : OrthogonalSASIData N) (x : N) :
    d.pushL x (toT7 x (e7 1)) = ex1F2 0 := d.hF2 x
theorem pushL_f3 (d : OrthogonalSASIData N) (x : N) :
    d.pushL x (toT7 x (d.f3 x)) = d.F3 x := d.hF3 x
theorem pushL_f4 (d : OrthogonalSASIData N) (x : N) :
    d.pushL x (toT7 x (d.f4 x)) = d.F4 x := d.hF4 x
theorem pushL_f5 (d : OrthogonalSASIData N) (x : N) :
    d.pushL x (toT7 x (d.f5 x)) = d.F5 x := d.hF5 x
theorem pushL_f6 (d : OrthogonalSASIData N) (x : N) :
    d.pushL x (toT7 x (d.f6 x)) = d.F6 x := d.hF6 x
theorem pushL_f7 (d : OrthogonalSASIData N) (x : N) :
    d.pushL x (toT7 x (d.f7 x)) = d.F7 x := d.hF7 x

theorem pushL_rad (d : OrthogonalSASIData N) (x : N) (a b : ℝ) :
    d.pushL x (toT7 x (a • e7 0 + b • e7 1)) = a • ex1F1 0 + b • ex1F2 0 := by
  rw [toT7_add, toT7_smul, toT7_smul, map_add, map_smul, map_smul, d.pushL_e7_0, d.pushL_e7_1]

theorem pushL_frame5 (d : OrthogonalSASIData N) (x : N) (i : Fin 5) :
    d.pushL x (toT7 x (d.frame5 x i)) = d.frame8 x (Fin.castAdd 3 i) := by
  fin_cases i <;> [exact d.hF3 x; exact d.hF4 x; exact d.hF5 x; exact d.hF6 x; exact d.hF7 x]

private theorem bilin_frame8_fn (d : OrthogonalSASIData N) (x : N) (i : Fin 8) :
    indefR12Bilin (d.frame8 x i) (ex1F1 0) = 0 ∧ indefR12Bilin (d.frame8 x i) (ex1F2 0) = 0 ∧
      indefR12Bilin (d.frame8 x i) (ex1N1 0) = 0 ∧
      indefR12Bilin (d.frame8 x i) (ex1N2 0) = 0 := by
  have hc := d.frame8_coords x i
  rw [indefR12Bilin_apply, indefR12Bilin_apply, indefR12Bilin_apply, indefR12Bilin_apply]
  exact ⟨by simp [hc.1, hc.2.2.1], by simp [hc.2.1, hc.2.2.2],
    by simp [ex1N1_apply, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2],
    by simp [ex1N2_apply, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]⟩

private theorem bilin_frame8_sum (d : OrthogonalSASIData N) (x : N) (c : Fin 8 → ℝ) (j : Fin 8) :
    indefR12Bilin (∑ i : Fin 8, c i • d.frame8 x i) (d.frame8 x j) =
      c j * indefR12Bilin (d.frame8 x j) (d.frame8 x j) := by
  rw [map_sum, sum_apply]; simp only [map_smul, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [d.frame8_ortho x hij, mul_zero]) (by simp)]

private theorem sum_castAdd5 (d : OrthogonalSASIData N) (x : N) (c : Fin 5 → ℝ) :
    ∑ i : Fin 8, (if h : i.1 < 5 then c ⟨i.1, h⟩ else 0) • d.frame8 x i =
      ∑ i : Fin 5, c i • d.frame8 x (Fin.castAdd 3 i) := by
  rw [Fin.sum_univ_add (a := 5) (b := 3)]
  have htail : ∑ i : Fin 3,
      (if h : (Fin.natAdd 5 i).1 < 5 then c ⟨(Fin.natAdd 5 i).1, h⟩ else 0) •
        d.frame8 x (Fin.natAdd 5 i) = 0 := Finset.sum_eq_zero fun i _ ↦ by simp
  rw [htail, add_zero]; exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]

private theorem bilin_decomp_eval (d : OrthogonalSASIData N) (x : N) (a0 a1 b0 b1 : ℝ)
    (c : Fin 8 → ℝ) :
    let z := a0 • ex1F1 0 + a1 • ex1F2 0 + (b0 • ex1N1 0 + b1 • ex1N2 0) +
      ∑ i : Fin 8, c i • d.frame8 x i
    indefR12Bilin z (ex1F1 0) = b0 ∧ indefR12Bilin z (ex1F2 0) = b1 ∧
      indefR12Bilin z (ex1N1 0) = a0 ∧ indefR12Bilin z (ex1N2 0) = a1 ∧
      ∀ j : Fin 8, indefR12Bilin z (d.frame8 x j) =
        c j * indefR12Bilin (d.frame8 x j) (d.frame8 x j) := by
  intro z
  have hf := fun i ↦ d.bilin_frame8_fn x i
  have hs : ∀ u, indefR12Bilin (ex1F1 0) u = indefR12Bilin u (ex1F1 0) ∧
      indefR12Bilin (ex1F2 0) u = indefR12Bilin u (ex1F2 0) ∧
      indefR12Bilin (ex1N1 0) u = indefR12Bilin u (ex1N1 0) ∧
      indefR12Bilin (ex1N2 0) u = indefR12Bilin u (ex1N2 0) := fun u ↦
    ⟨indefR12Bilin_symm _ _, indefR12Bilin_symm _ _,
      indefR12Bilin_symm _ _, indefR12Bilin_symm _ _⟩
  refine ⟨?_, ?_, ?_, ?_, fun j ↦ ?_⟩
  · simp only [z, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, map_sum, sum_apply,
      bilin_ex1_pair.1, bilin_ex1_pair.2.2.1, bilin_ex1_pair.2.2.2.2.1,
      bilin_ex1_pair.2.2.2.2.2.2.1, fun i ↦ (hf i).1, mul_zero, Finset.sum_const_zero, add_zero,
      zero_add, mul_one]
  · simp only [z, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, map_sum, sum_apply,
      bilin_ex1_pair.2.1, bilin_ex1_pair.2.2.2.1, bilin_ex1_pair.2.2.2.2.2.1,
      bilin_ex1_pair.2.2.2.2.2.2.2.1, fun i ↦ (hf i).2.1, mul_zero, Finset.sum_const_zero,
      add_zero, zero_add, mul_one]
  · simp only [z, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, map_sum, sum_apply,
      (hs _).1, (hs _).2.1, bilin_ex1_pair.2.2.2.2.1, bilin_ex1_pair.2.2.2.2.2.1,
      bilin_ex1_pair.2.2.2.2.2.2.2.2.1, bilin_ex1_pair.2.2.2.2.2.2.2.2.2.2.1,
      fun i ↦ (hf i).2.2.1, mul_zero, Finset.sum_const_zero, add_zero, mul_one]
  · simp only [z, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, map_sum, sum_apply,
      (hs _).1, (hs _).2.1, bilin_ex1_pair.2.2.2.2.2.2.1, bilin_ex1_pair.2.2.2.2.2.2.2.1,
      bilin_ex1_pair.2.2.2.2.2.2.2.2.2.1, bilin_ex1_pair.2.2.2.2.2.2.2.2.2.2.2,
      fun i ↦ (hf i).2.2.2, mul_zero, Finset.sum_const_zero, add_zero, zero_add, mul_one]
  · simp only [z, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      (hs _).1, (hs _).2.1, (hs _).2.2.1, (hs _).2.2.2,
      (hf j).1, (hf j).2.1, (hf j).2.2.1, (hf j).2.2.2,
      mul_zero, add_zero, zero_add, d.bilin_frame8_sum x c j]

private theorem basis12_unique (d : OrthogonalSASIData N) (x : N) (a0 a1 b0 b1 : ℝ)
    (c : Fin 8 → ℝ)
    (h : a0 • ex1F1 0 + a1 • ex1F2 0 + (b0 • ex1N1 0 + b1 • ex1N2 0) +
      ∑ i : Fin 8, c i • d.frame8 x i = 0) :
    a0 = 0 ∧ a1 = 0 ∧ b0 = 0 ∧ b1 = 0 ∧ ∀ i : Fin 8, c i = 0 := by
  have he := d.bilin_decomp_eval x a0 a1 b0 b1 c
  dsimp only at he; rw [h, map_zero, zero_apply] at he
  refine ⟨he.2.2.1.symm, he.2.2.2.1.symm, he.1.symm, he.2.1.symm, fun i ↦ ?_⟩
  exact (mul_eq_zero.mp (he.2.2.2.2 i).symm).resolve_right (ne_of_gt (d.frame8_pos x i))

private theorem linearIndependent_frame8 (d : OrthogonalSASIData N) (x : N) :
    LinearIndependent ℝ (d.frame8 x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h0 : (0 : ℝ) • ex1F1 0 + (0 : ℝ) • ex1F2 0 + ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) +
      ∑ i : Fin 8, c i • d.frame8 x i = 0 := by simp only [zero_smul, add_zero, hc]
  exact (d.basis12_unique x 0 0 0 0 c h0).2.2.2.2

private theorem linearIndependent_frame5 (d : OrthogonalSASIData N) (x : N) :
    LinearIndependent ℝ (d.frame5 x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  let c8 : Fin 8 → ℝ := fun j ↦ if h : j.1 < 5 then c ⟨j.1, h⟩ else 0
  have h0 : ∑ j : Fin 8, c8 j • d.frame8 x j = 0 := by
    rw [d.sum_castAdd5 x c]
    have hs : ∑ j : Fin 5, c j • d.pushL x (toT7 x (d.frame5 x j)) =
        d.pushL x (toT7 x (∑ j : Fin 5, c j • d.frame5 x j)) := by
      change ∑ j : Fin 5, c j • d.pushL x (toT7 x (d.frame5 x j)) =
        d.pushL x (∑ j : Fin 5, c j • toT7 x (d.frame5 x j))
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ (map_smul _ _ _).symm
    rw [hc, show toT7 x (0 : V7) = 0 from rfl, map_zero] at hs
    exact (Finset.sum_congr rfl fun j _ ↦ by rw [d.pushL_frame5]).trans hs
  have hci := (Fintype.linearIndependent_iff.mp (d.linearIndependent_frame8 x)) _ h0
    (Fin.castAdd 3 i)
  simp only [c8, Fin.val_castAdd, i.isLt, ↓reduceDIte] at hci; exact hci

private theorem frame5_mem_V5Sub (d : OrthogonalSASIData N) (x : N) (i : Fin 5) :
    d.frame5 x i ∈ V5Sub := by
  have hc := d.hf_coords x
  fin_cases i <;> [exact hc.1; exact hc.2.1; exact hc.2.2.1; exact hc.2.2.2.1; exact hc.2.2.2.2]

private theorem frame5_span_V5Sub (d : OrthogonalSASIData N) (x : N) {y : V7} (hy : y ∈ V5Sub) :
    ∃ c : Fin 5 → ℝ, y = ∑ i : Fin 5, c i • d.frame5 x i := by
  have : Module.Finite ℝ V5Sub := V5Equiv.symm.finiteDimensional
  let b5 : Fin 5 → V5Sub := fun i ↦ ⟨d.frame5 x i, d.frame5_mem_V5Sub x i⟩
  have hli : LinearIndependent ℝ b5 := (d.linearIndependent_frame5 x).of_comp V5Sub.subtype
  have htop : Submodule.span ℝ (Set.range b5) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank ((Fintype.card_fin 5).trans finrank_V5Sub.symm)
  have hy_mem : (⟨y, hy⟩ : V5Sub) ∈ Submodule.span ℝ (Set.range b5) := htop ▸ trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hy_mem
  rcases hy_mem with ⟨c, hc⟩; exact ⟨c, congrArg Subtype.val hc.symm⟩

private theorem pushL_decomp (d : OrthogonalSASIData N) (x : N) (y : V7) :
    ∃ c : Fin 5 → ℝ,
      y = y 0 • e7 0 + y 1 • e7 1 + ∑ i : Fin 5, c i • d.frame5 x i ∧
      d.pushL x (toT7 x y) =
        y 0 • ex1F1 0 + y 1 • ex1F2 0 + ∑ i : Fin 5, c i • d.frame8 x (Fin.castAdd 3 i) := by
  rcases d.frame5_span_V5Sub x (⟨by simp [e7_apply], by simp [e7_apply]⟩ :
      y - (y 0 • e7 0 + y 1 • e7 1) ∈ V5Sub) with ⟨c, hc⟩
  have hy : y = y 0 • e7 0 + y 1 • e7 1 + ∑ i : Fin 5, c i • d.frame5 x i := by
    calc y = (y 0 • e7 0 + y 1 • e7 1) + (y - (y 0 • e7 0 + y 1 • e7 1)) := by abel
      _ = _ := by rw [← hc]
  refine ⟨c, hy, ?_⟩
  conv_lhs => rw [hy]; rw [toT7_add, map_add, d.pushL_rad]
  congr 1
  have hs : toT7 x (∑ i : Fin 5, c i • d.frame5 x i) =
      ∑ i : Fin 5, c i • toT7 x (d.frame5 x i) := rfl
  rw [hs, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, d.pushL_frame5]

private theorem decomp_unique_zero (d : OrthogonalSASIData N) (x : N)
    (v : TangentSpace 𝓘(ℝ, V7) x) (b0 b1 w1 w2 w3 : ℝ)
    (h : d.pushL x v + (b0 • ex1N1 0 + b1 • ex1N2 0) +
      (w1 • d.W1 x + w2 • d.W2 x + w3 • d.W3 x) = 0) :
    v = 0 ∧ b0 = 0 ∧ b1 = 0 ∧ w1 = 0 ∧ w2 = 0 ∧ w3 = 0 := by
  rcases d.pushL_decomp x (ofT7 v) with ⟨c, hv, hpush⟩
  let c8 : Fin 8 → ℝ := ![c 0, c 1, c 2, c 3, c 4, w1, w2, w3]
  have hsplit : ∑ i : Fin 8, c8 i • d.frame8 x i =
      ∑ i : Fin 5, c i • d.frame8 x (Fin.castAdd 3 i) +
        (w1 • d.W1 x + w2 • d.W2 x + w3 • d.W3 x) := by
    rw [Fin.sum_univ_add (a := 5) (b := 3), Fin.sum_univ_three]
    have h5 : ∑ i : Fin 5, c8 (Fin.castAdd 3 i) • d.frame8 x (Fin.castAdd 3 i) =
        ∑ i : Fin 5, c i • d.frame8 x (Fin.castAdd 3 i) :=
      Finset.sum_congr rfl fun i _ ↦ by fin_cases i <;> rfl
    rw [h5]; rfl
  have h0 : ofT7 v 0 • ex1F1 0 + ofT7 v 1 • ex1F2 0 + (b0 • ex1N1 0 + b1 • ex1N2 0) +
      ∑ i : Fin 8, c8 i • d.frame8 x i = 0 := by
    rw [hsplit]
    calc _ = (ofT7 v 0 • ex1F1 0 + ofT7 v 1 • ex1F2 0 +
          ∑ i : Fin 5, c i • d.frame8 x (Fin.castAdd 3 i)) +
          (b0 • ex1N1 0 + b1 • ex1N2 0) + (w1 • d.W1 x + w2 • d.W2 x + w3 • d.W3 x) := by abel
      _ = d.pushL x v + (b0 • ex1N1 0 + b1 • ex1N2 0) +
          (w1 • d.W1 x + w2 • d.W2 x + w3 • d.W3 x) := by rw [← hpush]; rfl
      _ = 0 := h
  obtain ⟨hv0, hv1, hb0, hb1, hc⟩ := d.basis12_unique x (ofT7 v 0) (ofT7 v 1) b0 b1 c8 h0
  have hv_zero : v = 0 := by
    rw [← toT7_ofT7 v]; change toT7 x (ofT7 v) = toT7 x 0
    congr 1; rw [hv, hv0, hv1, zero_smul, zero_smul, add_zero, zero_add]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have hi : c i = 0 := by have := hc (Fin.castAdd 3 i); fin_cases i <;> exact this
      rw [hi, zero_smul]
  exact ⟨hv_zero, hb0, hb1, hc 5, hc 6, hc 7⟩

private theorem ambient_decomp (d : OrthogonalSASIData N) (x : N) (z : V12) :
    ∃ (a0 a1 b0 b1 : ℝ) (c : Fin 8 → ℝ),
      z = a0 • ex1F1 0 + a1 • ex1F2 0 + (b0 • ex1N1 0 + b1 • ex1N2 0) +
        ∑ i : Fin 8, c i • d.frame8 x i := by
  let b12 : Fin 4 ⊕ Fin 8 → V12 := Sum.elim ![ex1F1 0, ex1F2 0, ex1N1 0, ex1N2 0] (d.frame8 x)
  have hli : LinearIndependent ℝ b12 := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fintype.sum_sum_type, Fin.sum_univ_four] at hc
    dsimp only [b12, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hc
    have hu := d.basis12_unique x (c (.inl 0)) (c (.inl 1)) (c (.inl 2)) (c (.inl 3))
      (fun i ↦ c (.inr i)) (by rwa [← add_assoc (c (.inl 0) • _ + _)])
    rintro (j | i)
    · fin_cases j <;> [exact hu.1; exact hu.2.1; exact hu.2.2.1; exact hu.2.2.2.1]
    · exact hu.2.2.2.2 i
  have htop : Submodule.span ℝ (Set.range b12) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp)
  have hz : z ∈ Submodule.span ℝ (Set.range b12) := htop ▸ trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hz
  rcases hz with ⟨k, hk⟩
  refine ⟨k (.inl 0), k (.inl 1), k (.inl 2), k (.inl 3), fun i ↦ k (.inr i), ?_⟩
  rw [← hk, Fintype.sum_sum_type, Fin.sum_univ_four]
  dsimp only [b12, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; abel

private theorem isImmersion (d : OrthogonalSASIData N) :
    Manifold.IsImmersion 𝓘(ℝ, V7) 𝓘(ℝ, V12) ∞ d.ι := by
  refine d.hι.isImmersion_of_injective_mfderiv (by simp) fun x u v huv ↦ ?_
  have h0 : d.pushL x (u - v) + ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) +
      ((0 : ℝ) • d.W1 x + (0 : ℝ) • d.W2 x + (0 : ℝ) • d.W3 x) = 0 := by
    simp only [zero_smul, add_zero]
    change tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) d.ι x (u - v)) = 0
    rw [map_sub, huv, sub_self]; rfl
  exact sub_eq_zero.mp (d.decomp_unique_zero x (u - v) 0 0 0 0 0 h0).1

private theorem radicalDistribution_eq (d : OrthogonalSASIData N) (x : N) :
    PseudoRiemannian.radicalDistribution (I' := 𝓘(ℝ, V7)) indefR12Metric d.ι x = radSubT x := by
  ext y; rw [PseudoRiemannian.mem_radicalDistribution_iff]; constructor
  · intro hortho
    rcases d.pushL_decomp x (ofT7 y) with ⟨c, hy, hpush⟩
    let c8 : Fin 8 → ℝ := fun i ↦ if h : i.1 < 5 then c ⟨i.1, h⟩ else 0
    have hev := d.bilin_decomp_eval x (ofT7 y 0) (ofT7 y 1) 0 0 c8
    have hsplit : ofT7 y 0 • ex1F1 0 + ofT7 y 1 • ex1F2 0 +
          ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) +
        ∑ i : Fin 8, c8 i • d.frame8 x i = d.pushL x y := by
      change ofT7 y 0 • ex1F1 0 + ofT7 y 1 • ex1F2 0 + ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) +
        ∑ i : Fin 8, (if h : i.1 < 5 then c ⟨i.1, h⟩ else 0) • d.frame8 x i =
          d.pushL x (toT7 x (ofT7 y))
      rw [d.sum_castAdd5 x c, hpush]; simp only [zero_smul, add_zero]
    rw [hsplit] at hev
    have hci : ∀ j : Fin 5, c j = 0 := fun j ↦ by
      have hj := hortho (toT7 x (d.frame5 x j))
      rw [PseudoRiemannian.inducedMetric_apply, indefR12Metric_apply] at hj
      change indefR12Bilin (d.pushL x y) (d.pushL x (toT7 x (d.frame5 x j))) = 0 at hj
      rw [d.pushL_frame5] at hj
      have h5 := hev.2.2.2.2 (Fin.castAdd 3 j)
      have hc8 : c8 (Fin.castAdd 3 j) = c j := by simp [c8, j.isLt]
      rw [hj, hc8] at h5
      exact (mul_eq_zero.mp h5.symm).resolve_right (ne_of_gt (d.frame8_pos x (Fin.castAdd 3 j)))
    have hy_rad : y = ofT7 y 0 • toT7 x (e7 0) + ofT7 y 1 • toT7 x (e7 1) := by
      rw [← toT7_ofT7 y]; conv_lhs => rw [hy]
      rw [Finset.sum_eq_zero (fun j _ ↦ by rw [hci j, zero_smul]), add_zero]; rfl
    exact (mem_radSubT_iff x y).mpr ⟨ofT7 y 0, ofT7 y 1, hy_rad⟩
  · intro hy v; rw [PseudoRiemannian.inducedMetric_apply, indefR12Metric_apply]
    rcases (mem_radSubT_iff x y).mp hy with ⟨a, b, rfl⟩
    rcases d.pushL_decomp x (ofT7 v) with ⟨c, _, hpushv⟩
    let c8 : Fin 8 → ℝ := fun i ↦ if h : i.1 < 5 then c ⟨i.1, h⟩ else 0
    have hev := d.bilin_decomp_eval x (ofT7 v 0) (ofT7 v 1) 0 0 c8
    have hsplit : ofT7 v 0 • ex1F1 0 + ofT7 v 1 • ex1F2 0 +
          ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) +
        ∑ i : Fin 8, c8 i • d.frame8 x i = d.pushL x v := by
      change ofT7 v 0 • ex1F1 0 + ofT7 v 1 • ex1F2 0 + ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) +
        ∑ i : Fin 8, (if h : i.1 < 5 then c ⟨i.1, h⟩ else 0) • d.frame8 x i =
          d.pushL x (toT7 x (ofT7 v))
      rw [d.sum_castAdd5 x c, hpushv]; simp only [zero_smul, add_zero]
    rw [hsplit] at hev
    change indefR12Bilin (d.pushL x (toT7 x (a • e7 0 + b • e7 1))) (d.pushL x v) = 0
    rw [d.pushL_rad, indefR12Bilin_symm, map_add, map_smul, map_smul, hev.1, hev.2.1,
      smul_zero, smul_zero, add_zero]

private noncomputable def screenSub (d : OrthogonalSASIData N) (x : N) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, V7) x) :=
  Submodule.span ℝ {toT7 x (d.f5 x), toT7 x (d.f6 x)} ⊔
    Submodule.span ℝ {toT7 x (d.f7 x)} ⊔
    (Submodule.span ℝ {toT7 x (d.f3 x)} ⊔ Submodule.span ℝ {toT7 x (d.f4 x)})

private theorem screenSub_eq_V5SubT (d : OrthogonalSASIData N) (x : N) :
    d.screenSub x = V5SubT x := by
  refine le_antisymm ?_ fun y hy ↦ ?_
  · have hc := d.hf_coords x
    refine sup_le (sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_))
      (sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_))
    · rintro _ (rfl | rfl) <;> [exact hc.2.2.1; exact hc.2.2.2.1]
    · rintro _ rfl; exact hc.2.2.2.2
    · rintro _ rfl; exact hc.1
    · rintro _ rfl; exact hc.2.1
  · rcases d.frame5_span_V5Sub x hy with ⟨c, hc⟩
    have hc' : y = (c 2 • toT7 x (d.f5 x) + c 3 • toT7 x (d.f6 x)) + c 4 • toT7 x (d.f7 x) +
        (c 0 • toT7 x (d.f3 x) + c 1 • toT7 x (d.f4 x)) := by
      change ofT7 y = (c 2 • d.f5 x + c 3 • d.f6 x) + c 4 • d.f7 x + (c 0 • d.f3 x + c 1 • d.f4 x)
      rw [show ofT7 y = ∑ i : Fin 5, c i • d.frame5 x i from hc, Fin.sum_univ_five]
      dsimp only [frame5]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      module
    rw [hc']
    refine Submodule.add_mem_sup (Submodule.add_mem_sup
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))
      (Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))

private noncomputable def screenTransvSub (d : OrthogonalSASIData N) (x : N) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, V12) (d.ι x)) :=
  Submodule.span ℝ {v12ToTangentV12 (d.ι x) (d.W2 x)} ⊔
    (Submodule.span ℝ {v12ToTangentV12 (d.ι x) (d.W1 x)} ⊔
      Submodule.span ℝ {v12ToTangentV12 (d.ι x) (d.W3 x)})

private theorem mem_screenTransvSub_iff (d : OrthogonalSASIData N) (x : N) (w : V12) :
    v12ToTangentV12 (d.ι x) w ∈ d.screenTransvSub x ↔
      ∃ w1 w2 w3 : ℝ, w = w1 • d.W1 x + w2 • d.W2 x + w3 • d.W3 x := by
  constructor
  · intro hw
    rcases Submodule.mem_sup.mp hw with ⟨u2, hu2, u13, hu13, hu⟩
    rw [Submodule.mem_span_singleton] at hu2; rcases hu2 with ⟨w2, rfl⟩
    rcases Submodule.mem_sup.mp hu13 with ⟨u1, hu1, u3, hu3, rfl⟩
    rw [Submodule.mem_span_singleton] at hu1 hu3
    rcases hu1 with ⟨w1, rfl⟩; rcases hu3 with ⟨w3, rfl⟩
    have hu' : w2 • d.W2 x + (w1 • d.W1 x + w3 • d.W3 x) = w := hu
    exact ⟨w1, w2, w3, by rw [← hu']; abel⟩
  · rintro ⟨w1, w2, w3, rfl⟩
    have heq : v12ToTangentV12 (d.ι x) (w1 • d.W1 x + w2 • d.W2 x + w3 • d.W3 x) =
        w2 • v12ToTangentV12 (d.ι x) (d.W2 x) +
          (w1 • v12ToTangentV12 (d.ι x) (d.W1 x) + w3 • v12ToTangentV12 (d.ι x) (d.W3 x)) := by
      change w1 • d.W1 x + w2 • d.W2 x + w3 • d.W3 x = w2 • d.W2 x + (w1 • d.W1 x + w3 • d.W3 x)
      abel
    rw [heq]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      (Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))

private theorem ortho_screenTransv_tangent (d : OrthogonalSASIData N) (x : N) {w : V12}
    (hw : v12ToTangentV12 (d.ι x) w ∈ d.screenTransvSub x) (v : TangentSpace 𝓘(ℝ, V7) x) :
    indefR12Bilin w (d.pushL x v) = 0 := by
  rcases (d.mem_screenTransvSub_iff x w).mp hw with ⟨w1, w2, w3, rfl⟩
  rcases d.pushL_decomp x (ofT7 v) with ⟨c, _, hpush⟩
  let c8 : Fin 8 → ℝ := fun i ↦ if h : i.1 < 5 then c ⟨i.1, h⟩ else 0
  have hev := d.bilin_decomp_eval x (ofT7 v 0) (ofT7 v 1) 0 0 c8
  have hsplit : ofT7 v 0 • ex1F1 0 + ofT7 v 1 • ex1F2 0 + ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) +
      ∑ i : Fin 8, c8 i • d.frame8 x i = d.pushL x v := by
    change ofT7 v 0 • ex1F1 0 + ofT7 v 1 • ex1F2 0 + ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) +
      ∑ i : Fin 8, (if h : i.1 < 5 then c ⟨i.1, h⟩ else 0) • d.frame8 x i =
        d.pushL x (toT7 x (ofT7 v))
    rw [d.sum_castAdd5 x c, hpush]; simp only [zero_smul, add_zero]
  rw [hsplit] at hev; rw [indefR12Bilin_symm]
  have h5 := hev.2.2.2.2 5; have h6 := hev.2.2.2.2 6; have h7 := hev.2.2.2.2 7
  have hc5 : c8 5 = 0 := rfl; have hc6 : c8 6 = 0 := rfl; have hc7 : c8 7 = 0 := rfl
  rw [hc5, zero_mul] at h5; rw [hc6, zero_mul] at h6; rw [hc7, zero_mul] at h7
  change indefR12Bilin (d.pushL x v)
    (w1 • d.frame8 x 5 + w2 • d.frame8 x 6 + w3 • d.frame8 x 7) = 0
  rw [map_add, map_add, map_smul, map_smul, map_smul, h5, h6, h7,
    smul_zero, smul_zero, smul_zero, add_zero, add_zero]

end OrthogonalSASIData

private theorem mkLightlike_nondegenerate_screen {N : Type*} [TopologicalSpace N]
    [ChartedSpace V7 N] [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N) :
    ((PseudoRiemannian.inducedMetric (I' := 𝓘(ℝ, V7)) indefR12Metric d.ι x).restrict
      (d.screenSub x)).Nondegenerate := by
  have hleft : ∀ u ∈ d.screenSub x,
      (∀ w ∈ d.screenSub x,
        PseudoRiemannian.inducedMetric (I' := 𝓘(ℝ, V7)) indefR12Metric d.ι x u w = 0) →
      u = 0 := by
    intro u hu hortho; rw [d.screenSub_eq_V5SubT x] at hu
    rcases d.frame5_span_V5Sub x hu with ⟨c, hc⟩
    let c8 : Fin 8 → ℝ := fun i ↦ if h : i.1 < 5 then c ⟨i.1, h⟩ else 0
    have hev := d.bilin_decomp_eval x 0 0 0 0 c8
    have hupush : (0 : ℝ) • ex1F1 0 + (0 : ℝ) • ex1F2 0 + ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) +
        ∑ i : Fin 8, c8 i • d.frame8 x i = d.pushL x u := by
      have hu' : u = ∑ i : Fin 5, c i • toT7 x (d.frame5 x i) := by rw [← toT7_ofT7 u, hc]; rfl
      simp only [zero_smul, add_zero, zero_add]
      change ∑ i : Fin 8, (if h : i.1 < 5 then c ⟨i.1, h⟩ else 0) • d.frame8 x i = d.pushL x u
      rw [d.sum_castAdd5 x c, hu', map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Eq.symm (by rw [map_smul, d.pushL_frame5])
    rw [hupush] at hev
    have hci : ∀ j : Fin 5, c j = 0 := fun j ↦ by
      have hj := hortho (toT7 x (d.frame5 x j))
        ((d.screenSub_eq_V5SubT x).symm ▸ d.frame5_mem_V5Sub x j)
      rw [PseudoRiemannian.inducedMetric_apply, indefR12Metric_apply] at hj
      change indefR12Bilin (d.pushL x u) (d.pushL x (toT7 x (d.frame5 x j))) = 0 at hj
      rw [d.pushL_frame5] at hj
      have h5 := hev.2.2.2.2 (Fin.castAdd 3 j)
      have hc8 : c8 (Fin.castAdd 3 j) = c j := by simp [c8, j.isLt]
      rw [hj, hc8] at h5
      exact (mul_eq_zero.mp h5.symm).resolve_right (ne_of_gt (d.frame8_pos x (Fin.castAdd 3 j)))
    rw [← toT7_ofT7 u]; change toT7 x (ofT7 u) = toT7 x 0; congr 1; rw [hc]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hci j, zero_smul]
  exact ⟨fun ⟨u, hu⟩ hortho ↦ Subtype.ext (hleft u hu fun w hw ↦ hortho ⟨w, hw⟩),
    fun ⟨u, hu⟩ hortho ↦ Subtype.ext (hleft u hu fun w hw ↦ by
      have h : PseudoRiemannian.inducedMetric (I' := 𝓘(ℝ, V7)) indefR12Metric d.ι x w u = 0 :=
        hortho ⟨w, hw⟩
      rwa [PseudoRiemannian.inducedMetric_apply, indefR12Metric_apply, indefR12Bilin_symm] at h)⟩

private theorem mkLightlike_sup_rad_screenTransv {N : Type*} [TopologicalSpace N]
    [ChartedSpace V7 N] [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N) :
    Submodule.map (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) d.ι x).toLinearMap
        (PseudoRiemannian.radicalDistribution (I' := 𝓘(ℝ, V7)) indefR12Metric d.ι x) ⊔
        d.screenTransvSub x =
      PseudoRiemannian.normalSubspace (I' := 𝓘(ℝ, V7)) indefR12Metric d.ι x := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · rintro _ ⟨ξ, hξ, rfl⟩ v
    exact (PseudoRiemannian.mem_radicalDistribution_iff indefR12Metric d.ι x ξ).mp hξ v
  · intro w hw v; rw [indefR12Metric_apply]; exact d.ortho_screenTransv_tangent x hw v
  · intro z hz
    rcases d.ambient_decomp x (tangentV12ToV12 z) with ⟨a0, a1, b0, b1, c, hzeq⟩
    have hev := d.bilin_decomp_eval x a0 a1 b0 b1 c; rw [← hzeq] at hev
    have hb0 : b0 = 0 := by
      have h0 := hz (toT7 x (e7 0)); rw [indefR12Metric_apply] at h0
      change indefR12Bilin (tangentV12ToV12 z) (d.pushL x (toT7 x (e7 0))) = 0 at h0
      rw [d.pushL_e7_0 x, hev.1] at h0; exact h0
    have hb1 : b1 = 0 := by
      have h1 := hz (toT7 x (e7 1)); rw [indefR12Metric_apply] at h1
      change indefR12Bilin (tangentV12ToV12 z) (d.pushL x (toT7 x (e7 1))) = 0 at h1
      rw [d.pushL_e7_1 x, hev.2.1] at h1; exact h1
    have hci : ∀ j : Fin 5, c (Fin.castAdd 3 j) = 0 := fun j ↦ by
      have hj := hz (toT7 x (d.frame5 x j)); rw [indefR12Metric_apply] at hj
      change indefR12Bilin (tangentV12ToV12 z) (d.pushL x (toT7 x (d.frame5 x j))) = 0 at hj
      rw [d.pushL_frame5, hev.2.2.2.2 (Fin.castAdd 3 j)] at hj
      exact (mul_eq_zero.mp hj).resolve_right (ne_of_gt (d.frame8_pos x (Fin.castAdd 3 j)))
    have hz_eq : z = mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) d.ι x (toT7 x (a0 • e7 0 + a1 • e7 1)) +
        v12ToTangentV12 (d.ι x) (c 5 • d.W1 x + c 6 • d.W2 x + c 7 • d.W3 x) := by
      change tangentV12ToV12 z = d.pushL x (toT7 x (a0 • e7 0 + a1 • e7 1)) +
        (c 5 • d.W1 x + c 6 • d.W2 x + c 7 • d.W3 x)
      rw [hzeq, hb0, hb1, zero_smul, zero_smul, add_zero, d.pushL_rad,
        Fin.sum_univ_add (a := 5) (b := 3),
        Finset.sum_eq_zero (fun j _ ↦ by rw [hci j, zero_smul]), zero_add, Fin.sum_univ_three]
      change _ = _ + (c 5 • d.frame8 x 5 + c 6 • d.frame8 x 6 + c 7 • d.frame8 x 7); abel
    rw [hz_eq]
    exact Submodule.add_mem_sup
      ⟨toT7 x (a0 • e7 0 + a1 • e7 1), by
        rw [d.radicalDistribution_eq x]; exact (mem_radSubT_iff x _).mpr ⟨a0, a1, rfl⟩, rfl⟩
      ((d.mem_screenTransvSub_iff x _).mpr ⟨c 5, c 6, c 7, rfl⟩)

private theorem mkLightlike_nondegenerate_screenTransv {N : Type*} [TopologicalSpace N]
    [ChartedSpace V7 N] [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N) :
    ((indefR12Metric (d.ι x)).toBilinForm.restrict (d.screenTransvSub x)).Nondegenerate := by
  have hleft : ∀ w ∈ d.screenTransvSub x,
      (∀ u ∈ d.screenTransvSub x, indefR12Metric (d.ι x) w u = 0) → w = 0 := by
    intro w hw hortho
    rcases (d.mem_screenTransvSub_iff x (tangentV12ToV12 w)).mp hw with ⟨w1, w2, w3, hweq⟩
    let c8 : Fin 8 → ℝ := ![0, 0, 0, 0, 0, w1, w2, w3]
    have hsum : tangentV12ToV12 w = ∑ i : Fin 8, c8 i • d.frame8 x i := by
      rw [hweq, Fin.sum_univ_eight]
      dsimp only [c8, OrthogonalSASIData.frame8, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      simp only [zero_smul, zero_add]
    have hkill : ∀ (k : Fin 8) (v : V12), v = d.frame8 x k →
        v12ToTangentV12 (d.ι x) v ∈ d.screenTransvSub x → c8 k = 0 := fun k v hv hvm ↦ by
      have h := hortho (v12ToTangentV12 (d.ι x) v) hvm; rw [indefR12Metric_apply] at h
      change indefR12Bilin (tangentV12ToV12 w) v = 0 at h
      rw [hsum, hv, d.bilin_frame8_sum] at h
      exact (mul_eq_zero.mp h).resolve_right (ne_of_gt (d.frame8_pos x k))
    have hw1 : w1 = 0 :=
      hkill 5 (d.W1 x) rfl ((d.mem_screenTransvSub_iff x _).mpr ⟨1, 0, 0, by simp⟩)
    have hw2 : w2 = 0 :=
      hkill 6 (d.W2 x) rfl ((d.mem_screenTransvSub_iff x _).mpr ⟨0, 1, 0, by simp⟩)
    have hw3 : w3 = 0 :=
      hkill 7 (d.W3 x) rfl ((d.mem_screenTransvSub_iff x _).mpr ⟨0, 0, 1, by simp⟩)
    change tangentV12ToV12 w = 0; rw [hweq, hw1, hw2, hw3]; simp
  exact ⟨fun ⟨w, hw⟩ hortho ↦ Subtype.ext (hleft w hw fun u hu ↦ hortho ⟨u, hu⟩),
    fun ⟨w, hw⟩ hortho ↦ Subtype.ext (hleft w hw fun u hu ↦ by
      have h : indefR12Metric (d.ι x) u w = 0 := hortho ⟨u, hu⟩
      rwa [indefR12Metric_apply, indefR12Bilin_symm] at h)⟩

private theorem mkLightlike_isCompl_tangent_transv {N : Type*} [TopologicalSpace N]
    [ChartedSpace V7 N] [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N) :
    IsCompl (LinearMap.range (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) d.ι x).toLinearMap)
      (ltrSubT (d.ι x) ⊔ d.screenTransvSub x) := by
  rw [isCompl_iff]
  refine ⟨disjoint_iff.mpr (Submodule.eq_bot_iff _ |>.mpr fun z hz ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun z _ ↦ ?_)⟩
  · rcases Submodule.mem_inf.mp hz with ⟨⟨y, hyz⟩, htr⟩
    rcases Submodule.mem_sup.mp htr with ⟨nl, hnl, ns, hns, heq⟩
    rcases (mem_ltrSubT_iff (d.ι x) nl).mp hnl with ⟨a, b, rfl⟩
    rcases (d.mem_screenTransvSub_iff x (tangentV12ToV12 ns)).mp hns with ⟨w1, w2, w3, hns_eq⟩
    have hyz' : d.pushL x y = tangentV12ToV12 z := congrArg tangentV12ToV12 hyz
    have h0 : d.pushL x y + ((-a) • ex1N1 0 + (-b) • ex1N2 0) +
        ((-w1) • d.W1 x + (-w2) • d.W2 x + (-w3) • d.W3 x) = 0 := by
      have hz' : d.pushL x y = (a • ex1N1 0 + b • ex1N2 0) +
          (w1 • d.W1 x + w2 • d.W2 x + w3 • d.W3 x) := by
        rw [hyz', ← heq]; change (a • ex1N1 0 + b • ex1N2 0) + tangentV12ToV12 ns = _; rw [hns_eq]
      rw [hz']; simp only [neg_smul]; abel
    obtain ⟨_, ha, hb, hw1, hw2, hw3⟩ := d.decomp_unique_zero x y (-a) (-b) (-w1) (-w2) (-w3) h0
    change tangentV12ToV12 z = 0
    rw [← heq]; change (a • ex1N1 0 + b • ex1N2 0) + tangentV12ToV12 ns = 0
    rw [hns_eq, neg_eq_zero.mp ha, neg_eq_zero.mp hb, neg_eq_zero.mp hw1,
      neg_eq_zero.mp hw2, neg_eq_zero.mp hw3]; simp
  · rcases d.ambient_decomp x (tangentV12ToV12 z) with ⟨a0, a1, b0, b1, c, hzeq⟩
    let y : V7 := a0 • e7 0 + a1 • e7 1 + ∑ i : Fin 5, c (Fin.castAdd 3 i) • d.frame5 x i
    have hsplit : z = mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) d.ι x (toT7 x y) +
        ((b0 • v12ToTangentV12 (d.ι x) (ex1N1 0) + b1 • v12ToTangentV12 (d.ι x) (ex1N2 0)) +
          v12ToTangentV12 (d.ι x) (c 5 • d.W1 x + c 6 • d.W2 x + c 7 • d.W3 x)) := by
      change tangentV12ToV12 z = d.pushL x (toT7 x y) +
        ((b0 • ex1N1 0 + b1 • ex1N2 0) + (c 5 • d.W1 x + c 6 • d.W2 x + c 7 • d.W3 x))
      have hyp : d.pushL x (toT7 x y) = a0 • ex1F1 0 + a1 • ex1F2 0 +
          ∑ i : Fin 5, c (Fin.castAdd 3 i) • d.frame8 x (Fin.castAdd 3 i) := by
        dsimp only [y]; rw [toT7_add, map_add, d.pushL_rad]; congr 1
        have hs : toT7 x (∑ i : Fin 5, c (Fin.castAdd 3 i) • d.frame5 x i) =
            ∑ i : Fin 5, c (Fin.castAdd 3 i) • toT7 x (d.frame5 x i) := rfl
        rw [hs, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, d.pushL_frame5]
      rw [hyp, hzeq, Fin.sum_univ_add (a := 5) (b := 3), Fin.sum_univ_three]
      change _ = _ + ((b0 • ex1N1 0 + b1 • ex1N2 0) +
        (c 5 • d.frame8 x 5 + c 6 • d.frame8 x 6 + c 7 • d.frame8 x 7)); abel
    rw [hsplit]
    exact Submodule.add_mem_sup ⟨toT7 x y, rfl⟩
      (Submodule.add_mem_sup ((mem_ltrSubT_iff (d.ι x) _).mpr ⟨b0, b1, rfl⟩)
        ((d.mem_screenTransvSub_iff x _).mpr ⟨c 5, c 6, c 7, rfl⟩))

/-- Construct a `LightlikeSubmanifold` structure from orthogonal-frame data `d`. -/
noncomputable def mkOrthogonalLightlike {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) :
    PseudoRiemannian.LightlikeSubmanifold (I' := 𝓘(ℝ, V7)) indefR12Metric d.ι where
  isImmersion := d.isImmersion
  screen := d.screenSub
  screenTransversal := d.screenTransvSub
  lightlikeTransversal x := ltrSubT (d.ι x)
  nontrivial_rad x := by
    have hmem : toT7 x (e7 0) ∈
        PseudoRiemannian.radicalDistribution (I' := 𝓘(ℝ, V7)) indefR12Metric d.ι x := by
      rw [d.radicalDistribution_eq x]; exact Submodule.subset_span (Set.mem_insert _ _)
    refine ⟨⟨⟨toT7 x (e7 0), hmem⟩, 0, fun h ↦ ?_⟩⟩
    have h0 := congrFun (congrArg WithLp.ofLp (congrArg (fun u ↦ ofT7 u.1) h)) 0
    simp [ofT7_zero, ofT7_toT7, e7_apply] at h0
  isCompl_rad_screen x := by
    rw [d.radicalDistribution_eq x, d.screenSub_eq_V5SubT x]; exact isCompl_radSubT_V5SubT x
  nondegenerate_screen := mkLightlike_nondegenerate_screen d
  screenTransversal_le_normal x w hw v := by
    rw [indefR12Metric_apply]; exact d.ortho_screenTransv_tangent x hw v
  disjoint_rad_screenTransversal x := by
    rw [disjoint_iff, Submodule.eq_bot_iff]; intro z hz
    rcases Submodule.mem_inf.mp hz with ⟨⟨ξ, hξ, rfl⟩, hst⟩
    rw [d.radicalDistribution_eq x] at hξ
    rcases (mem_radSubT_iff x ξ).mp hξ with ⟨a, b, rfl⟩
    rcases (d.mem_screenTransvSub_iff x (tangentV12ToV12 _)).mp hst with ⟨w1, w2, w3, hw⟩
    have h0 : d.pushL x (toT7 x (a • e7 0 + b • e7 1)) + ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) +
        ((-w1) • d.W1 x + (-w2) • d.W2 x + (-w3) • d.W3 x) = 0 := by
      have hw' : d.pushL x (toT7 x (a • e7 0 + b • e7 1)) =
          w1 • d.W1 x + w2 • d.W2 x + w3 • d.W3 x := hw
      rw [hw']; simp only [zero_smul, add_zero, neg_smul]; abel
    have hξ0 := (d.decomp_unique_zero x (toT7 x (a • e7 0 + b • e7 1)) 0 0 (-w1) (-w2) (-w3) h0).1
    have hξ0' : a • toT7 x (e7 0) + b • toT7 x (e7 1) = 0 := hξ0
    rw [hξ0', map_zero]
  sup_rad_screenTransversal_eq_normal := mkLightlike_sup_rad_screenTransv d
  nondegenerate_screenTransversal := mkLightlike_nondegenerate_screenTransv d
  isotropic_ltr x {N₁ N₂} h1 h2 := by
    rcases (mem_ltrSubT_iff (d.ι x) N₁).mp h1 with ⟨a, b, rfl⟩
    rcases (mem_ltrSubT_iff (d.ι x) N₂).mp h2 with ⟨c, d0, rfl⟩
    rw [indefR12Metric_apply]
    change indefR12Bilin (a • ex1N1 0 + b • ex1N2 0) (c • ex1N1 0 + d0 • ex1N2 0) = 0
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      bilin_ex1_pair.2.2.2.2.2.2.2.2.1, bilin_ex1_pair.2.2.2.2.2.2.2.2.2.1,
      bilin_ex1_pair.2.2.2.2.2.2.2.2.2.2.1, bilin_ex1_pair.2.2.2.2.2.2.2.2.2.2.2,
      mul_zero, add_zero]
  ortho_ltr_screen x {N₁} h1 {v} hv := by
    rcases (mem_ltrSubT_iff (d.ι x) N₁).mp h1 with ⟨a, b, rfl⟩
    rw [d.screenSub_eq_V5SubT x] at hv; rcases d.frame5_span_V5Sub x hv with ⟨c, hc⟩
    have hv_push : d.pushL x v = ∑ i : Fin 5, c i • d.frame8 x (Fin.castAdd 3 i) := by
      have hv' : v = ∑ i : Fin 5, c i • toT7 x (d.frame5 x i) := by rw [← toT7_ofT7 v, hc]; rfl
      rw [hv', map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, d.pushL_frame5]
    rw [indefR12Metric_apply]
    change indefR12Bilin (a • ex1N1 0 + b • ex1N2 0) (d.pushL x v) = 0
    rw [hv_push, map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by
      rw [map_smul, indefR12Bilin_symm, map_add, map_smul, map_smul,
        (d.bilin_frame8_fn x _).2.2.1, (d.bilin_frame8_fn x _).2.2.2]
      simp only [smul_zero, add_zero]
  ortho_ltr_screenTransversal x {N₁ Z} h1 h2 := by
    rcases (mem_ltrSubT_iff (d.ι x) N₁).mp h1 with ⟨a, b, rfl⟩
    rcases (d.mem_screenTransvSub_iff x (tangentV12ToV12 Z)).mp h2 with ⟨w1, w2, w3, hZ⟩
    rw [indefR12Metric_apply, indefR12Bilin_symm]
    change indefR12Bilin (tangentV12ToV12 Z) (a • ex1N1 0 + b • ex1N2 0) = 0; rw [hZ]
    change indefR12Bilin (w1 • d.frame8 x 5 + w2 • d.frame8 x 6 + w3 • d.frame8 x 7)
      (a • ex1N1 0 + b • ex1N2 0) = 0
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      (d.bilin_frame8_fn x _).2.2.1, (d.bilin_frame8_fn x _).2.2.2, mul_zero, add_zero]
  nondegenerate_rad_ltr_left x {ξ} hξ hortho := by
    rw [d.radicalDistribution_eq x] at hξ; rcases (mem_radSubT_iff x ξ).mp hξ with ⟨a, b, rfl⟩
    have h0 := hortho (v12ToTangentV12 (d.ι x) (ex1N1 0)) (Submodule.subset_span (by simp))
    have h1 := hortho (v12ToTangentV12 (d.ι x) (ex1N2 0)) (Submodule.subset_span (by simp))
    simp only [indefR12Metric_apply] at h0 h1
    change indefR12Bilin (d.pushL x (toT7 x (a • e7 0 + b • e7 1))) (ex1N1 0) = 0 at h0
    change indefR12Bilin (d.pushL x (toT7 x (a • e7 0 + b • e7 1))) (ex1N2 0) = 0 at h1
    rw [d.pushL_rad, map_add, add_apply, map_smul, smul_apply, map_smul, smul_apply,
      indefR12Bilin_symm (ex1F1 0), indefR12Bilin_symm (ex1F2 0),
      bilin_ex1_pair.2.2.2.2.1, bilin_ex1_pair.2.2.2.2.2.1] at h0
    rw [d.pushL_rad, map_add, add_apply, map_smul, smul_apply, map_smul, smul_apply,
      indefR12Bilin_symm (ex1F1 0), indefR12Bilin_symm (ex1F2 0),
      bilin_ex1_pair.2.2.2.2.2.2.1, bilin_ex1_pair.2.2.2.2.2.2.2.1] at h1
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h0 h1; simp [h0, h1]
  nondegenerate_rad_ltr_right x {N₁} hN hortho := by
    rcases (mem_ltrSubT_iff (d.ι x) N₁).mp hN with ⟨a, b, rfl⟩
    have h0 := hortho (toT7 x (e7 0))
      (by rw [d.radicalDistribution_eq x]; exact Submodule.subset_span (by simp))
    have h1 := hortho (toT7 x (e7 1))
      (by rw [d.radicalDistribution_eq x]; exact Submodule.subset_span (by simp))
    simp only [indefR12Metric_apply] at h0 h1
    change indefR12Bilin (d.pushL x (toT7 x (e7 0))) (a • ex1N1 0 + b • ex1N2 0) = 0 at h0
    change indefR12Bilin (d.pushL x (toT7 x (e7 1))) (a • ex1N1 0 + b • ex1N2 0) = 0 at h1
    rw [d.pushL_e7_0 x, map_add, map_smul, map_smul, indefR12Bilin_symm (ex1F1 0),
      indefR12Bilin_symm (ex1F1 0), bilin_ex1_pair.2.2.2.2.1,
      bilin_ex1_pair.2.2.2.2.2.2.1] at h0
    rw [d.pushL_e7_1 x, map_add, map_smul, map_smul, indefR12Bilin_symm (ex1F2 0),
      indefR12Bilin_symm (ex1F2 0), bilin_ex1_pair.2.2.2.2.2.1,
      bilin_ex1_pair.2.2.2.2.2.2.2.1] at h1
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h0 h1; simp [h0, h1]
  disjoint_ltr_screenTransversal x := by
    rw [disjoint_iff, Submodule.eq_bot_iff]; intro z hz
    rcases Submodule.mem_inf.mp hz with ⟨hl, hs⟩
    rcases (mem_ltrSubT_iff (d.ι x) z).mp hl with ⟨a, b, rfl⟩
    rcases (d.mem_screenTransvSub_iff x (tangentV12ToV12 _)).mp hs with ⟨w1, w2, w3, hw⟩
    have h0 : d.pushL x 0 + (a • ex1N1 0 + b • ex1N2 0) +
        ((-w1) • d.W1 x + (-w2) • d.W2 x + (-w3) • d.W3 x) = 0 := by
      have hw' : a • ex1N1 0 + b • ex1N2 0 = w1 • d.W1 x + w2 • d.W2 x + w3 • d.W3 x := hw
      rw [map_zero, zero_add, hw']; simp only [neg_smul]; abel
    obtain ⟨_, ha, hb, _, _, _⟩ := d.decomp_unique_zero x 0 a b (-w1) (-w2) (-w3) h0
    simp [ha, hb]
  isCompl_tangent_transversal := mkLightlike_isCompl_tangent_transv d

private theorem mkLightlike_proj_decomp {N : Type*} [TopologicalSpace N]
    [ChartedSpace V7 N] [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N)
    (v : V7) (a b : ℝ) {w : V12}
    (hw : v12ToTangentV12 (d.ι x) w ∈ (mkOrthogonalLightlike d).screenTransversal x) :
    (mkOrthogonalLightlike d).tanProj x (v12ToTangentV12 (d.ι x)
      (d.pushL x (toT7 x v) + (a • ex1N1 0 + b • ex1N2 0) + w)) = toT7 x v ∧
    ((mkOrthogonalLightlike d).ltrProj x (v12ToTangentV12 (d.ι x)
      (d.pushL x (toT7 x v) + (a • ex1N1 0 + b • ex1N2 0) + w)) :
      TangentSpace 𝓘(ℝ, V12) (d.ι x)) =
      a • v12ToTangentV12 (d.ι x) (ex1N1 0) + b • v12ToTangentV12 (d.ι x) (ex1N2 0) ∧
    ((mkOrthogonalLightlike d).screenTransvProj x (v12ToTangentV12 (d.ι x)
      (d.pushL x (toT7 x v) + (a • ex1N1 0 + b • ex1N2 0) + w)) :
      TangentSpace 𝓘(ℝ, V12) (d.ι x)) = v12ToTangentV12 (d.ι x) w := by
  let L := mkOrthogonalLightlike d
  have h1 : v12ToTangentV12 (d.ι x) (d.pushL x (toT7 x v) + (a • ex1N1 0 + b • ex1N2 0) + w) =
      mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) d.ι x (toT7 x v) +
        (a • v12ToTangentV12 (d.ι x) (ex1N1 0) + b • v12ToTangentV12 (d.ι x) (ex1N2 0)) +
        v12ToTangentV12 (d.ι x) w := rfl
  have hltr : a • v12ToTangentV12 (d.ι x) (ex1N1 0) +
      b • v12ToTangentV12 (d.ι x) (ex1N2 0) ∈ L.lightlikeTransversal x :=
    (mem_ltrSubT_iff (d.ι x) _).mpr ⟨a, b, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, map_add, map_add, L.tanProj_mfderiv, L.tanProj_of_mem_ltr x hltr,
      L.tanProj_of_mem_screenTransversal x hw, add_zero, add_zero]
  · rw [h1, map_add, map_add, Submodule.coe_add, Submodule.coe_add, L.ltrProj_mfderiv,
      L.ltrProj_of_mem_ltr x hltr, L.ltrProj_of_mem_screenTransversal x hw, zero_add, add_zero]
  · rw [h1, map_add, map_add, Submodule.coe_add, Submodule.coe_add, L.screenTransvProj_mfderiv,
      L.screenTransvProj_of_mem_ltr x hltr, L.screenTransvProj_of_mem_screenTransversal x hw,
      zero_add, zero_add]

private theorem mkLightlike_J_Dplus {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N) (a b : ℝ) :
    (mkOrthogonalLightlike d).tanProj x (indefR12J.toEndomorphism (d.ι x)
        (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) d.ι x (a • toT7 x (d.f3 x) + b • toT7 x (d.f4 x)))) =
      (b * d.α4 x) • toT7 x (d.f3 x) + (a * d.α3 x) • toT7 x (d.f4 x) ∧
    ((mkOrthogonalLightlike d).screenTransvProj x (indefR12J.toEndomorphism (d.ι x)
        (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) d.ι x (a • toT7 x (d.f3 x) + b • toT7 x (d.f4 x)))) :
        TangentSpace 𝓘(ℝ, V12) (d.ι x)) =
      v12ToTangentV12 (d.ι x) ((a * d.β3 x) • d.W1 x + (b * d.β4 x) • d.W3 x) := by
  rw [indefR12J_toEndomorphism]
  have hJ : indefR12J₀ (d.pushL x (a • toT7 x (d.f3 x) + b • toT7 x (d.f4 x))) =
      d.pushL x (toT7 x ((b * d.α4 x) • d.f3 x + (a * d.α3 x) • d.f4 x)) +
      ((0 : ℝ) • ex1N1 0 + (0 : ℝ) • ex1N2 0) +
      ((a * d.β3 x) • d.W1 x + (b * d.β4 x) • d.W3 x) := by
    rw [map_add, map_smul, map_smul, d.pushL_f3, d.pushL_f4, map_add, map_smul, map_smul,
      d.hJ_F3 x, d.hJ_F4 x, toT7_add, toT7_smul, toT7_smul, map_add, map_smul, map_smul,
      d.pushL_f3, d.pushL_f4]
    simp only [smul_add, smul_smul, zero_smul, add_zero]; abel
  have hw : v12ToTangentV12 (d.ι x) ((a * d.β3 x) • d.W1 x + (b * d.β4 x) • d.W3 x) ∈
      (mkOrthogonalLightlike d).screenTransversal x :=
    (d.mem_screenTransvSub_iff x _).mpr ⟨a * d.β3 x, 0, b * d.β4 x, by simp⟩
  have hp := mkLightlike_proj_decomp d x ((b * d.α4 x) • d.f3 x + (a * d.α3 x) • d.f4 x) 0 0 hw
  change (mkOrthogonalLightlike d).tanProj x (v12ToTangentV12 (d.ι x)
      (indefR12J₀ (d.pushL x (a • toT7 x (d.f3 x) + b • toT7 x (d.f4 x))))) = _ ∧
    ((mkOrthogonalLightlike d).screenTransvProj x (v12ToTangentV12 (d.ι x)
      (indefR12J₀ (d.pushL x (a • toT7 x (d.f3 x) + b • toT7 x (d.f4 x))))) :
      TangentSpace 𝓘(ℝ, V12) (d.ι x)) = _
  rw [hJ]; exact ⟨hp.1.trans rfl, hp.2.2⟩

private theorem inv_J_rel {v u w z : V12} {a b c d0 : ℝ} (hb : b ≠ 0)
    (hv : indefR12J₀ v = a • u + b • w) (hu : indefR12J₀ u = c • v + d0 • z) :
    indefR12J₀ w = (-(1 + a * c) * b⁻¹) • v + (-(a * d0) * b⁻¹) • z := by
  have h := congrArg indefR12J₀ hv
  rw [indefR12J₀_sq, map_add, map_smul, map_smul, hu, smul_add, smul_smul, smul_smul] at h
  have hβ : b • indefR12J₀ w = -(1 + a * c) • v + -(a * d0) • z := by
    calc b • indefR12J₀ w = -v - ((a * c) • v + (a * d0) • z) := by rw [h]; abel
      _ = _ := by
        rw [neg_smul, add_smul, one_smul, neg_add, sub_eq_add_neg, neg_add, neg_smul]; abel
  rw [← inv_smul_smul₀ hb (indefR12J₀ w), hβ, smul_add, smul_smul, smul_smul, mul_comm b⁻¹,
    mul_comm b⁻¹]

private theorem ortho_span1 {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N)
    {i j : Fin 8} (hij : i ≠ j) {v w : V7}
    (hv : d.pushL x (toT7 x v) = d.frame8 x i) (hw : d.pushL x (toT7 x w) = d.frame8 x j)
    {u z : TangentSpace 𝓘(ℝ, V7) x}
    (hu : u ∈ Submodule.span ℝ {toT7 x v}) (hz : z ∈ Submodule.span ℝ {toT7 x w}) :
    PseudoRiemannian.inducedMetric (I' := 𝓘(ℝ, V7)) indefR12Metric d.ι x u z = 0 := by
  rw [Submodule.mem_span_singleton] at hu hz
  rcases hu with ⟨a, rfl⟩; rcases hz with ⟨b, rfl⟩
  rw [PseudoRiemannian.inducedMetric_apply, indefR12Metric_apply]
  change indefR12Bilin (d.pushL x (a • toT7 x v)) (d.pushL x (b • toT7 x w)) = 0
  rw [(d.pushL x).map_smul, (d.pushL x).map_smul, hv, hw, indefR12Bilin.map_smul,
    smul_apply, map_smul, d.frame8_ortho x hij, smul_zero, smul_zero]

private theorem ortho_span2_1 {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N)
    (i1 i2 j : Fin 8) (h1 : i1 ≠ j) (h2 : i2 ≠ j) {v1 v2 w : V7}
    (hv1 : d.pushL x (toT7 x v1) = d.frame8 x i1)
    (hv2 : d.pushL x (toT7 x v2) = d.frame8 x i2)
    (hw : d.pushL x (toT7 x w) = d.frame8 x j)
    {u z : TangentSpace 𝓘(ℝ, V7) x}
    (hu : u ∈ Submodule.span ℝ {toT7 x v1, toT7 x v2})
    (hz : z ∈ Submodule.span ℝ {toT7 x w}) :
    PseudoRiemannian.inducedMetric (I' := 𝓘(ℝ, V7)) indefR12Metric d.ι x u z = 0 := by
  rw [Submodule.mem_span_pair] at hu; rcases hu with ⟨a, b, rfl⟩
  rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    ortho_span1 d x h1 hv1 hw (Submodule.subset_span rfl) hz,
    ortho_span1 d x h2 hv2 hw (Submodule.subset_span rfl) hz, smul_zero, smul_zero, add_zero]

private theorem mem_J_span_sup {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N)
    (v : V12) (f : V7) (W : V12) (α β : ℝ)
    (hJ : indefR12J₀ v = α • d.pushL x (toT7 x f) + β • W) (a : ℝ) :
    v12ToTangentV12 (d.ι x) (indefR12J₀ (a • v)) ∈
      Submodule.map (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) d.ι x).toLinearMap
        (Submodule.span ℝ {toT7 x f}) ⊔
      Submodule.span ℝ {v12ToTangentV12 (d.ι x) W} := by
  rw [map_smul, hJ, smul_add, smul_smul, smul_smul]
  exact Submodule.add_mem_sup
    ⟨(a * α) • toT7 x f, Submodule.smul_mem _ _ (Submodule.subset_span rfl),
      by change v12ToTangentV12 (d.ι x) (d.pushL x ((a * α) • toT7 x f)) = _
         rw [map_smul]; rfl⟩
    (Submodule.smul_mem _ _ (Submodule.subset_span rfl))

/-- Construct a proper `SASISubmanifold` on `(mkOrthogonalLightlike d, indefR12IsKaehler)`. -/
noncomputable def mkOrthogonalSASI {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) :
    SASISubmanifold (mkOrthogonalLightlike d) indefR12IsKaehler where
  D x := Submodule.span ℝ {toT7 x (d.f5 x), toT7 x (d.f6 x)}
  Dstar x := Submodule.span ℝ {toT7 x (d.f7 x)}
  D0 x := Submodule.span ℝ {toT7 x (d.f3 x)}
  D1 x := Submodule.span ℝ {toT7 x (d.f4 x)}
  D2 x := Submodule.span ℝ {v12ToTangentV12 (d.ι x) (d.W1 x)}
  D3 x := Submodule.span ℝ {v12ToTangentV12 (d.ι x) (d.W3 x)}
  D_le_screen _ := le_sup_of_le_left le_sup_left
  Dstar_le_screen _ := le_sup_of_le_left le_sup_right
  D0_le_screen _ := le_sup_of_le_right le_sup_left
  D1_le_screen _ := le_sup_of_le_right le_sup_right
  D2_le_screenTransversal _ := le_sup_of_le_right le_sup_left
  D3_le_screenTransversal _ := le_sup_of_le_right le_sup_right
  sup_screen_eq _ := rfl
  ortho_D_Dstar x {u v} := ortho_span2_1 d x 2 3 4 (by decide) (by decide)
    (d.pushL_f5 x) (d.pushL_f6 x) (d.pushL_f7 x)
  ortho_D_D0 x {u v} := ortho_span2_1 d x 2 3 0 (by decide) (by decide)
    (d.pushL_f5 x) (d.pushL_f6 x) (d.pushL_f3 x)
  ortho_D_D1 x {u v} := ortho_span2_1 d x 2 3 1 (by decide) (by decide)
    (d.pushL_f5 x) (d.pushL_f6 x) (d.pushL_f4 x)
  ortho_Dstar_D0 x {u v} :=
    ortho_span1 d x (by decide : (4 : Fin 8) ≠ 0) (d.pushL_f7 x) (d.pushL_f3 x)
  ortho_Dstar_D1 x {u v} :=
    ortho_span1 d x (by decide : (4 : Fin 8) ≠ 1) (d.pushL_f7 x) (d.pushL_f4 x)
  ortho_D0_D1 x {u v} :=
    ortho_span1 d x (by decide : (0 : Fin 8) ≠ 1) (d.pushL_f3 x) (d.pushL_f4 x)
  sup_screenTransversal_eq x := by
    simp only [indefR12J_toEndomorphism]
    rw [Submodule.map_span, Set.image_singleton, Submodule.map_span, Set.image_singleton]
    change Submodule.span ℝ {v12ToTangentV12 (d.ι x) (indefR12J₀ (d.pushL x (toT7 x (d.f7 x))))}
      ⊔ _ = d.screenTransvSub x
    rw [d.pushL_f7 x, d.hJ_F7 x]; rfl
  ortho_D2_D3 x {u v} hu hv := by
    rw [Submodule.mem_span_singleton] at hu hv; rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
    rw [indefR12Metric_apply]
    change indefR12Bilin (a • d.frame8 x 5) (b • d.frame8 x 7) = 0
    rw [indefR12Bilin.map_smul, smul_apply, map_smul,
      d.frame8_ortho x (by decide : (5 : Fin 8) ≠ 7), smul_zero, smul_zero]
  D_invariant x {u} hu := by
    rw [Submodule.mem_span_pair] at hu; rcases hu with ⟨a, b, rfl⟩
    have hJF6 : indefR12J₀ (d.F6 x) = -(d.c5 x)⁻¹ • d.F5 x := by
      have h := congrArg indefR12J₀ (d.hJ_F5 x); rw [indefR12J₀_sq, map_smul] at h
      rw [← inv_smul_smul₀ (d.hc5_ne x) (indefR12J₀ (d.F6 x)), ← h, smul_neg, neg_smul]
    refine ⟨(-b * (d.c5 x)⁻¹) • toT7 x (d.f5 x) + (a * d.c5 x) • toT7 x (d.f6 x),
      Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩, ?_⟩
    simp only [indefR12J_toEndomorphism]
    change v12ToTangentV12 (d.ι x) (indefR12J₀ (d.pushL x _)) =
      v12ToTangentV12 (d.ι x) (d.pushL x _)
    rw [map_add, map_smul, map_smul, d.pushL_f5, d.pushL_f6, map_add, map_smul, map_smul,
      d.hJ_F5 x, hJF6, map_add, map_smul, map_smul, d.pushL_f5, d.pushL_f6]; congr 1; module
  Dstar_antiInvariant x {u} hu := by
    rw [Submodule.mem_span_singleton] at hu; rcases hu with ⟨a, rfl⟩
    simp only [indefR12J_toEndomorphism]
    change v12ToTangentV12 (d.ι x) (indefR12J₀ (d.pushL x _)) ∈ d.screenTransvSub x
    rw [map_smul, d.pushL_f7, map_smul, d.hJ_F7 x]
    exact (d.mem_screenTransvSub_iff x _).mpr ⟨0, a, 0, by simp⟩
  rad_invariant x {ξ} hξ := by
    rw [d.radicalDistribution_eq x] at hξ
    rcases (mem_radSubT_iff x ξ).mp hξ with ⟨a, b, rfl⟩
    have hJ := (ex1_J_relations 0 0 1 0 0 one_ne_zero).1
    have hJ2 : indefR12J₀ (ex1F2 0) = -ex1F1 0 := by rw [← hJ, indefR12J₀_sq]
    refine ⟨(-b) • toT7 x (e7 0) + a • toT7 x (e7 1),
      by rw [d.radicalDistribution_eq x]; exact (mem_radSubT_iff x _).mpr ⟨-b, a, rfl⟩, ?_⟩
    simp only [indefR12J_toEndomorphism]
    change v12ToTangentV12 (d.ι x) (indefR12J₀ (d.pushL x (toT7 x (a • e7 0 + b • e7 1)))) =
      v12ToTangentV12 (d.ι x) (d.pushL x (toT7 x ((-b) • e7 0 + a • e7 1)))
    rw [d.pushL_rad, d.pushL_rad, map_add, map_smul, map_smul, hJ, hJ2]; congr 1; module
  ltr_invariant x {N₁} hN := by
    rcases (mem_ltrSubT_iff (d.ι x) N₁).mp hN with ⟨a, b, rfl⟩
    have hJ := (ex1_J_relations 0 0 1 0 0 one_ne_zero).2.2.2.1
    have hJ2 : indefR12J₀ (ex1N2 0) = -ex1N1 0 := by rw [← hJ, indefR12J₀_sq]
    simp only [indefR12J_toEndomorphism]
    have hEq : v12ToTangentV12 (d.ι x) (indefR12J₀ (a • ex1N1 0 + b • ex1N2 0)) =
        (-b) • v12ToTangentV12 (d.ι x) (ex1N1 0) + a • v12ToTangentV12 (d.ι x) (ex1N2 0) := by
      rw [map_add, map_smul, map_smul, hJ, hJ2]
      change v12ToTangentV12 (d.ι x) (a • ex1N2 0 + b • -ex1N1 0) =
        v12ToTangentV12 (d.ι x) ((-b) • ex1N1 0 + a • ex1N2 0)
      congr 1; module
    change v12ToTangentV12 (d.ι x) (indefR12J₀ (a • ex1N1 0 + b • ex1N2 0)) ∈ ltrSubT (d.ι x)
    rw [hEq]; exact (mem_ltrSubT_iff (d.ι x) _).mpr ⟨-b, a, rfl⟩
  J_D0_subset x {u} hu := by
    rw [Submodule.mem_span_singleton] at hu; rcases hu with ⟨a, rfl⟩
    simp only [indefR12J_toEndomorphism]
    rw [map_smul]
    change v12ToTangentV12 (d.ι x) (indefR12J₀ (a • d.pushL x (toT7 x (d.f3 x)))) ∈ _
    rw [d.pushL_f3 x]
    exact mem_J_span_sup d x (d.F3 x) (d.f4 x) (d.W1 x)
      (d.α3 x) (d.β3 x) (by rw [d.pushL_f4 x, d.hJ_F3 x]) a
  J_D1_subset x {u} hu := by
    rw [Submodule.mem_span_singleton] at hu; rcases hu with ⟨a, rfl⟩
    simp only [indefR12J_toEndomorphism]
    rw [map_smul]
    change v12ToTangentV12 (d.ι x) (indefR12J₀ (a • d.pushL x (toT7 x (d.f4 x)))) ∈ _
    rw [d.pushL_f4 x]
    exact mem_J_span_sup d x (d.F4 x) (d.f3 x) (d.W3 x)
      (d.α4 x) (d.β4 x) (by rw [d.pushL_f3 x, d.hJ_F4 x]) a
  J_D2_subset x {Z} hZ := by
    rw [Submodule.mem_span_singleton] at hZ; rcases hZ with ⟨a, rfl⟩
    simp only [indefR12J_toEndomorphism]
    exact mem_J_span_sup d x (d.W1 x) (d.f3 x) (d.W3 x)
      (-(1 + d.α3 x * d.α4 x) * (d.β3 x)⁻¹) (-(d.α3 x * d.β4 x) * (d.β3 x)⁻¹)
      (by rw [d.pushL_f3 x]; exact inv_J_rel (d.hβ3_ne x) (d.hJ_F3 x) (d.hJ_F4 x)) a
  J_D3_subset x {Z} hZ := by
    rw [Submodule.mem_span_singleton] at hZ; rcases hZ with ⟨a, rfl⟩
    simp only [indefR12J_toEndomorphism]
    exact mem_J_span_sup d x (d.W3 x) (d.f4 x) (d.W1 x)
      (-(1 + d.α3 x * d.α4 x) * (d.β4 x)⁻¹) (-(d.α4 x * d.β3 x) * (d.β4 x)⁻¹)
      (by rw [d.pushL_f4 x, mul_comm (d.α3 x) (d.α4 x)]
          exact inv_J_rel (d.hβ4_ne x) (d.hJ_F4 x) (d.hJ_F3 x)) a
  mu_subset_transvJ_Dplus x {Z} hZ := by
    rcases Submodule.mem_sup.mp hZ with ⟨Z2, hZ2, Z3, hZ3, rfl⟩
    rw [Submodule.mem_span_singleton] at hZ2 hZ3
    rcases hZ2 with ⟨a, rfl⟩; rcases hZ3 with ⟨b, rfl⟩
    refine ⟨(a * (d.β3 x)⁻¹) • toT7 x (d.f3 x) + (b * (d.β4 x)⁻¹) • toT7 x (d.f4 x),
      Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        (Submodule.smul_mem _ _ (Submodule.subset_span rfl)), ?_⟩
    change ((mkOrthogonalLightlike d).screenTransvProj x (indefR12J.toEndomorphism (d.ι x)
      (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) d.ι x _)) : TangentSpace 𝓘(ℝ, V12) (d.ι x)) = _
    rw [(mkLightlike_J_Dplus d x _ _).2, mul_assoc, inv_mul_cancel₀ (d.hβ3_ne x),
      mul_assoc, inv_mul_cancel₀ (d.hβ4_ne x), mul_one, mul_one]; rfl
  tanJ_ne_zero_of_mem_Dplus x {v} hv hne := by
    rcases Submodule.mem_sup.mp hv with ⟨v0, hv0, v1, hv1, rfl⟩
    rw [Submodule.mem_span_singleton] at hv0 hv1
    rcases hv0 with ⟨a, rfl⟩; rcases hv1 with ⟨b, rfl⟩
    intro h0; have htan := (mkLightlike_J_Dplus d x a b).1
    change (mkOrthogonalLightlike d).tanProj x (indefR12J.toEndomorphism (d.ι x)
      (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) d.ι x (a • toT7 x (d.f3 x) + b • toT7 x (d.f4 x)))) = 0 at h0
    rw [h0] at htan
    have h5 : ∑ i : Fin 5, (![b * d.α4 x, a * d.α3 x, 0, 0, 0] i) • d.frame5 x i = 0 := by
      have h' : (b * d.α4 x) • d.f3 x + (a * d.α3 x) • d.f4 x = 0 := by
        change ofT7 ((b * d.α4 x) • toT7 x (d.f3 x) + (a * d.α3 x) • toT7 x (d.f4 x)) = 0
        rw [← htan]; rfl
      rw [Fin.sum_univ_five]; simpa [OrthogonalSASIData.frame5] using h'
    have hli := Fintype.linearIndependent_iff.mp (d.linearIndependent_frame5 x) _ h5
    exact hne (by simp [(mul_eq_zero.mp (hli 1)).resolve_right (d.hα3_ne x),
      (mul_eq_zero.mp (hli 0)).resolve_right (d.hα4_ne x)])
  transvJ_ne_zero_of_mem_Dplus x {v} hv hne := by
    rcases Submodule.mem_sup.mp hv with ⟨v0, hv0, v1, hv1, rfl⟩
    rw [Submodule.mem_span_singleton] at hv0 hv1
    rcases hv0 with ⟨a, rfl⟩; rcases hv1 with ⟨b, rfl⟩
    intro h0; have htr := (mkLightlike_J_Dplus d x a b).2
    have h0' : ((mkOrthogonalLightlike d).screenTransvProj x (indefR12J.toEndomorphism (d.ι x)
        (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) d.ι x (a • toT7 x (d.f3 x) + b • toT7 x (d.f4 x)))) :
        TangentSpace 𝓘(ℝ, V12) (d.ι x)) = 0 := congrArg Subtype.val h0
    rw [h0'] at htr
    have h8 : ∑ i : Fin 8, (![0, 0, 0, 0, 0, a * d.β3 x, 0, b * d.β4 x] i) • d.frame8 x i = 0 := by
      have h'' : (a * d.β3 x) • d.W1 x + (b * d.β4 x) • d.W3 x = 0 := htr.symm
      rw [Fin.sum_univ_eight]; simpa [OrthogonalSASIData.frame8] using h''
    have hli := Fintype.linearIndependent_iff.mp (d.linearIndependent_frame8 x) _ h8
    exact hne (by simp [(mul_eq_zero.mp (hli 5)).resolve_right (d.hβ3_ne x),
      (mul_eq_zero.mp (hli 7)).resolve_right (d.hβ4_ne x)])

theorem mem_mkOrthogonalLightlike_radicalDistribution_iff {N : Type*} [TopologicalSpace N]
    [ChartedSpace V7 N] [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N)
    (v : TangentSpace 𝓘(ℝ, V7) x) :
    v ∈ PseudoRiemannian.radicalDistribution (I' := 𝓘(ℝ, V7)) indefR12Metric d.ι x ↔
      ∃ a b : ℝ, v = a • toT7 x (e7 0) + b • toT7 x (e7 1) := by
  rw [d.radicalDistribution_eq x, mem_radSubT_iff]

theorem mem_mkOrthogonalLightlike_screenTransversal_iff {N : Type*} [TopologicalSpace N]
    [ChartedSpace V7 N] [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N) (w : V12) :
    v12ToTangentV12 (d.ι x) w ∈ (mkOrthogonalLightlike d).screenTransversal x ↔
      ∃ w1 w2 w3 : ℝ, w = w1 • d.W1 x + w2 • d.W2 x + w3 • d.W3 x := by
  exact d.mem_screenTransvSub_iff x w

theorem mem_mkOrthogonalLightlike_lightlikeTransversal_iff {N : Type*} [TopologicalSpace N]
    [ChartedSpace V7 N] [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N)
    (w : TangentSpace 𝓘(ℝ, V12) (d.ι x)) :
    w ∈ (mkOrthogonalLightlike d).lightlikeTransversal x ↔
      ∃ a b : ℝ, w = a • v12ToTangentV12 (d.ι x) (ex1N1 0) +
        b • v12ToTangentV12 (d.ι x) (ex1N2 0) := by
  exact mem_ltrSubT_iff (d.ι x) w

theorem mkOrthogonalSASI_D_eq {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N) :
    (mkOrthogonalSASI d).D x = Submodule.span ℝ {toT7 x (d.f5 x), toT7 x (d.f6 x)} := by rfl

theorem mkOrthogonalSASI_Dstar_eq {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N) :
    (mkOrthogonalSASI d).Dstar x = Submodule.span ℝ {toT7 x (d.f7 x)} := by rfl

theorem mkOrthogonalSASI_D0_eq {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N) :
    (mkOrthogonalSASI d).D0 x = Submodule.span ℝ {toT7 x (d.f3 x)} := by rfl

theorem mkOrthogonalSASI_D1_eq {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N) :
    (mkOrthogonalSASI d).D1 x = Submodule.span ℝ {toT7 x (d.f4 x)} := by rfl

theorem mkOrthogonalSASI_D2_eq {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N) :
    (mkOrthogonalSASI d).D2 x = Submodule.span ℝ {v12ToTangentV12 (d.ι x) (d.W1 x)} := by rfl

theorem mkOrthogonalSASI_D3_eq {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N) :
    (mkOrthogonalSASI d).D3 x = Submodule.span ℝ {v12ToTangentV12 (d.ι x) (d.W3 x)} := by rfl

theorem mkOrthogonalSASI_Dplus_eq {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N) :
    (mkOrthogonalSASI d).Dplus x =
      Submodule.span ℝ {toT7 x (d.f3 x)} ⊔ Submodule.span ℝ {toT7 x (d.f4 x)} := by rfl

theorem mkOrthogonalSASI_mu_eq {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N) :
    (mkOrthogonalSASI d).mu x =
      Submodule.span ℝ {v12ToTangentV12 (d.ι x) (d.W1 x)} ⊔
        Submodule.span ℝ {v12ToTangentV12 (d.ι x) (d.W3 x)} := by rfl

theorem mkOrthogonalSASI_isProper {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) :
    (mkOrthogonalSASI d).IsProper := fun x ↦ by
  refine ⟨⟨⟨toT7 x (d.f3 x), Submodule.mem_sup_left (Submodule.subset_span rfl)⟩, 0, fun h ↦ ?_⟩⟩
  have hf3 : d.f3 x = 0 := by
    have h1 := congrArg (fun u : (mkOrthogonalSASI d).Dplus x ↦ ofT7 u.1) h
    exact h1
  have h0 := (Fintype.linearIndependent_iff.mp (d.linearIndependent_frame5 x))
    (Pi.single 0 1) (by simpa [OrthogonalSASIData.frame5] using hf3) 0
  simp at h0

theorem mkOrthogonalSASI_tanJ_f3 {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N) :
    (mkOrthogonalSASI d).tanJ x (toT7 x (d.f3 x)) = d.α3 x • toT7 x (d.f4 x) := by
  rw [SASISubmanifold.tanJ_apply]; simpa using (mkLightlike_J_Dplus d x 1 0).1

theorem mkOrthogonalSASI_transvJ_f3 {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N) :
    (mkOrthogonalSASI d).transvJ x (toT7 x (d.f3 x)) =
      v12ToTangentV12 (d.ι x) (d.β3 x • d.W1 x) := by
  rw [SASISubmanifold.transvJ_apply]; simpa using (mkLightlike_J_Dplus d x 1 0).2

theorem mkOrthogonalSASI_tanJ_f4 {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N) :
    (mkOrthogonalSASI d).tanJ x (toT7 x (d.f4 x)) = d.α4 x • toT7 x (d.f3 x) := by
  rw [SASISubmanifold.tanJ_apply]; simpa using (mkLightlike_J_Dplus d x 0 1).1

theorem mkOrthogonalSASI_transvJ_f4 {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N) :
    (mkOrthogonalSASI d).transvJ x (toT7 x (d.f4 x)) =
      v12ToTangentV12 (d.ι x) (d.β4 x • d.W3 x) := by
  rw [SASISubmanifold.transvJ_apply]; simpa using (mkLightlike_J_Dplus d x 0 1).2

theorem mkOrthogonalSASI_transvJ_f7 {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N) :
    (mkOrthogonalSASI d).transvJ x (toT7 x (d.f7 x)) = v12ToTangentV12 (d.ι x) (d.W2 x) := by
  rw [SASISubmanifold.transvJ_apply]
  have hf7 : indefR12J.toEndomorphism (d.ι x)
      (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) d.ι x (toT7 x (d.f7 x))) =
      v12ToTangentV12 (d.ι x) (d.W2 x) := by
    rw [indefR12J_toEndomorphism]
    change v12ToTangentV12 (d.ι x) (indefR12J₀ (d.pushL x (toT7 x (d.f7 x)))) = _
    rw [d.pushL_f7 x, d.hJ_F7 x]
  dsimp only; rw [hf7]
  exact (mkOrthogonalLightlike d).screenTransvProj_of_mem_screenTransversal x
    ((d.mem_screenTransvSub_iff x _).mpr ⟨0, 1, 0, by simp⟩)

theorem mkGW_decomp {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N)
    {Z : Π y : N, TangentSpace 𝓘(ℝ, V12) (d.ι y)} {X : Π y : N, TangentSpace 𝓘(ℝ, V7) y}
    (v : V7) (a b : ℝ) {w : V12}
    (hw : v12ToTangentV12 (d.ι x) w ∈ (mkOrthogonalLightlike d).screenTransversal x)
    (hD : tangentV12ToV12 ((flatAmbientDeriv d.ι d.hι).deriv Z X x) =
      d.pushL x (toT7 x v) + (a • ex1N1 0 + b • ex1N2 0) + w) :
    let GW : PseudoRiemannian.LightlikeGaussWeingarten
        indefR12Cov (mkOrthogonalLightlike d) (flatAmbientDeriv d.ι d.hι) := {}
    GW.shapeScreen Z X x = -toT7 x v ∧
    (GW.connScreen Z X x : TangentSpace 𝓘(ℝ, V12) (d.ι x)) = v12ToTangentV12 (d.ι x) w := by
  have hp := mkLightlike_proj_decomp d x v a b hw
  have hD' : (flatAmbientDeriv d.ι d.hι).deriv Z X x =
      v12ToTangentV12 (d.ι x) (d.pushL x (toT7 x v) + (a • ex1N1 0 + b • ex1N2 0) + w) := hD
  refine ⟨?_, ?_⟩
  · change -(mkOrthogonalLightlike d).tanProj x ((flatAmbientDeriv d.ι d.hι).deriv Z X x) = _
    rw [hD', hp.1]
  · change ((mkOrthogonalLightlike d).screenTransvProj x
      ((flatAmbientDeriv d.ι d.hι).deriv Z X x) : TangentSpace 𝓘(ℝ, V12) (d.ι x)) = _
    rw [hD', hp.2.2]

theorem mkGW_gauss_decomp {N : Type*} [TopologicalSpace N] [ChartedSpace V7 N]
    [IsManifold 𝓘(ℝ, V7) ∞ N] (d : OrthogonalSASIData N) (x : N)
    {X Y : Π y : N, TangentSpace 𝓘(ℝ, V7) y} (v : V7) (a b : ℝ) {w : V12}
    (hw : v12ToTangentV12 (d.ι x) w ∈ (mkOrthogonalLightlike d).screenTransversal x)
    (hD : tangentV12ToV12
        ((flatAmbientDeriv d.ι d.hι).deriv (fun y ↦ mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) d.ι y (Y y)) X x) =
      d.pushL x (toT7 x v) + (a • ex1N1 0 + b • ex1N2 0) + w) :
    let GW : PseudoRiemannian.LightlikeGaussWeingarten
        indefR12Cov (mkOrthogonalLightlike d) (flatAmbientDeriv d.ι d.hι) := {}
    GW.inducedConn X Y x = toT7 x v ∧
    (GW.hL X Y x : TangentSpace 𝓘(ℝ, V12) (d.ι x)) =
      a • v12ToTangentV12 (d.ι x) (ex1N1 0) + b • v12ToTangentV12 (d.ι x) (ex1N2 0) ∧
    (GW.hS X Y x : TangentSpace 𝓘(ℝ, V12) (d.ι x)) = v12ToTangentV12 (d.ι x) w := by
  have hp := mkLightlike_proj_decomp d x v a b hw
  have hD' : (flatAmbientDeriv d.ι d.hι).deriv
      (fun y ↦ mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) d.ι y (Y y)) X x =
      v12ToTangentV12 (d.ι x) (d.pushL x (toT7 x v) + (a • ex1N1 0 + b • ex1N2 0) + w) := hD
  refine ⟨?_, ?_, ?_⟩
  · change (mkOrthogonalLightlike d).tanProj x _ = _; rw [hD', hp.1]
  · change ((mkOrthogonalLightlike d).ltrProj x _ : TangentSpace 𝓘(ℝ, V12) (d.ι x)) = _
    rw [hD', hp.2.1]
  · change ((mkOrthogonalLightlike d).screenTransvProj x _ : TangentSpace 𝓘(ℝ, V12) (d.ι x)) = _
    rw [hD', hp.2.2]

end Papers.arxiv_2210_04509
