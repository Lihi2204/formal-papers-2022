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

public import Papers.arxiv_2206_09788.PullbackInvariance
public import Papers.arxiv_2206_09788.GalileanHodgeFormulae

import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Pullback Naturality, Structure-Preserving Symmetry, and Local Frame Invariance

Formalization of Section 3.3 (, `\eqref{f^**GalCar}`–`\eqref{f^**=*f^*all}`,
and local Galilean/Carrollian frame invariance) of Fecko (2024):
1. General pullback naturality along `f : M ≃ₘ^∞⟮I, I'⟯ M'` (`\eqref{f^**GalCar}`).
2. Structure-preserving diffeomorphisms (`\eqref{structpresg}`), commutation `f^* ∘ * = * ∘ f^*`
   (`\eqref{f^**=*f^*all}`) for Galilean, Carrollian, and general `SmoothForm.hodgeRaise`,
   and closedness invariance `dF = 0`, `d(*F) = 0`.
3. Local Galilean and Carrollian frame invariance under `galileiGroup n` and `carrollGroup n`.
-/

public section

noncomputable section

open Bundle Module Set TauCeti
open scoped ContDiff Manifold Matrix Topology exteriorPower

namespace Papers.arxiv_2206_09788

/-! ### 1. General Pullback Naturality of Galilean and Carrollian Hodge Stars -/

section HodgePullbackNaturality

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] [FiniteDimensional ℝ E']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {n p q : ℕ} {o : Manifold.Orientation I M (Fin (n + 1))}
  {o' : Manifold.Orientation I' M' (Fin (n + 1))}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
private lemma mpullbackBetween_apply_eq_of_eq {d : ℕ} (f : Diffeo I I' M M')
    {β' : SmoothForm I' M' ℝ d} {β : SmoothForm I M ℝ d} (h : pullbackFormBetween f β' = β)
    (x : M) (v : Fin d → TangentSpace I x) :
    β'.1 (f x) (fun i ↦ mfderiv I I' f x (v i)) = β.1 x v := by
  have h1 : (pullbackFormBetween f β').1 x v = β.1 x v := by rw [h]
  rwa [pullbackFormBetween_apply] at h1

private lemma hodgeRaiseAt_mpullback (f : Diffeo I I' M M') (hpq : p + q = n + 1)
    {B' : ∀ y : M', (TangentSpace I' y →L[ℝ] ℝ) →L[ℝ] (TangentSpace I' y →L[ℝ] ℝ) →L[ℝ] ℝ}
    {B : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    {Ω' : SmoothForm I' M' ℝ (n + 1)} {Ω : SmoothForm I M ℝ (n + 1)}
    (hΩ : pullbackFormBetween f Ω' = Ω)
    (hB : ∀ x : M, compBil (B' (f x)) (precompDualEquiv (tangentDerivEquiv f x) :
      (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] _) = B x) (α' : SmoothForm I' M' ℝ p) (x : M)
    (v : Fin q → TangentSpace I x) :
    hodgeRaiseAt (tangentSpace_finrank_eq (model_finrank_eq_of_orientation o') (f x))
        (B' (f x)) (Ω'.1 (f x)) hpq (α'.1 (f x)) (fun i ↦ mfderiv I I' f x (v i)) =
      hodgeRaiseAt (tangentSpace_finrank_eq (model_finrank_eq_of_orientation o) x)
        (B x) (Ω.1 x) hpq ((pullbackFormBetween f α').1 x) v := by
  have hnat := hodgeRaiseAt_compContinuousLinearEquiv
    (tangentSpace_finrank_eq (model_finrank_eq_of_orientation o) x)
    (tangentSpace_finrank_eq (model_finrank_eq_of_orientation o') (f x))
    (tangentDerivEquiv f x) (B' (f x)) (Ω'.1 (f x)) hpq (α'.1 (f x))
  rw [show (Ω'.1 (f x)).compContinuousLinearMap (tangentDerivEquiv f x : TangentSpace I x →L[ℝ] _)
      = Ω.1 x from by ext w; exact mpullbackBetween_apply_eq_of_eq f hΩ x w,
    hB x, show (α'.1 (f x)).compContinuousLinearMap
      (tangentDerivEquiv f x : TangentSpace I x →L[ℝ] _) = (pullbackFormBetween f α').1 x from by
        ext w; exact (pullbackFormBetween_apply f α' x w).symm] at hnat
  exact (ContinuousAlternatingMap.compContinuousLinearMap_apply _ _ _).symm.trans
    (DFunLike.congr_fun hnat v)

private lemma hodgeLowerAt_mpullback (f : Diffeo I I' M M') (hpq : p + q = n + 1)
    {K' : ∀ y : M', TangentSpace I' y →L[ℝ] TangentSpace I' y →L[ℝ] ℝ}
    {K : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {ΩT' : ∀ y : M', (TangentSpace I' y →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    {ΩT : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    (hΩT : ∀ x : M, (ΩT' (f x)).compContinuousLinearMap
      (precompDualEquiv (tangentDerivEquiv f x) : (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] _) = ΩT x)
    (hK : ∀ x : M, compBil (K' (f x)) (tangentDerivEquiv f x : TangentSpace I x →L[ℝ] _) = K x)
    (α' : SmoothForm I' M' ℝ p) (x : M) (v : Fin q → TangentSpace I x) :
    hodgeLowerAt (tangentSpace_finrank_eq (model_finrank_eq_of_orientation o') (f x))
        (K' (f x)) (ΩT' (f x)) hpq (α'.1 (f x)) (fun i ↦ mfderiv I I' f x (v i)) =
      hodgeLowerAt (tangentSpace_finrank_eq (model_finrank_eq_of_orientation o) x)
        (K x) (ΩT x) hpq ((pullbackFormBetween f α').1 x) v := by
  have hnat := hodgeLowerAt_compContinuousLinearEquiv
    (tangentSpace_finrank_eq (model_finrank_eq_of_orientation o) x)
    (tangentSpace_finrank_eq (model_finrank_eq_of_orientation o') (f x))
    (tangentDerivEquiv f x) (K' (f x)) (ΩT' (f x)) hpq (α'.1 (f x))
  rw [hΩT x, hK x, show (α'.1 (f x)).compContinuousLinearMap
      (tangentDerivEquiv f x : TangentSpace I x →L[ℝ] _) = (pullbackFormBetween f α').1 x from by
        ext w; exact (pullbackFormBetween_apply f α' x w).symm] at hnat
  exact (ContinuousAlternatingMap.compContinuousLinearMap_apply _ _ _).symm.trans
    (DFunLike.congr_fun hnat v)

/-- Pullback naturality of `GalileanManifold.hodgeStarHParam` (`\eqref{f^**GalCar}`). -/
theorem GalileanManifold.mpullback_hodgeStarHParam (G' : GalileanManifold I' M' o')
    (f : Diffeo I I' M M') (hf_or : IsOrPresBetween o o' f) (lam : ℝ) (hpq : p + q = n + 1)
    (α' : SmoothForm I' M' ℝ p) : pullbackFormBetween f (G'.hodgeStarHParam lam hpq α') =
      (G'.pullback f hf_or).hodgeStarHParam lam hpq (pullbackFormBetween f α') := by
  ext x v; rw [pullbackFormBetween_apply, G'.hodgeStarHParam_apply_at,
    (G'.pullback f hf_or).hodgeStarHParam_apply_at, ← G'.coe_volumeForm,
    ← (G'.pullback f hf_or).coe_volumeForm]
  refine hodgeRaiseAt_mpullback (o := o) (o' := o')
    (B' := fun y ↦ lam • G'.h y) (B := fun y ↦ lam • (G'.pullback f hf_or).h y)
    f hpq (G'.mpullback_volumeForm f hf_or) (fun y ↦ ?_) α' x v
  ext α β
  simp only [compBil_apply, smul_apply, smul_eq_mul,
    ContinuousLinearEquiv.coe_coe, precompDualEquiv_apply, coe_tangentDerivEquiv_symm,
    GalileanManifold.pullback_h]

/-- Pullback naturality of `GalileanManifold.hodgeStarH` (`\eqref{f^**GalCar}`). -/
theorem GalileanManifold.mpullback_hodgeStarH (G' : GalileanManifold I' M' o')
    (f : Diffeo I I' M M') (hf_or : IsOrPresBetween o o' f) (hpq : p + q = n + 1)
    (α' : SmoothForm I' M' ℝ p) : pullbackFormBetween f (G'.hodgeStarH hpq α') =
      (G'.pullback f hf_or).hodgeStarH hpq (pullbackFormBetween f α') := by
  ext x v
  rw [pullbackFormBetween_apply, G'.hodgeStarH_apply_at,
    (G'.pullback f hf_or).hodgeStarH_apply_at]
  have h := congrArg (fun φ : SmoothForm I M ℝ q ↦ φ.1 x v)
    (G'.mpullback_hodgeStarHParam f hf_or (-1) hpq α')
  rwa [pullbackFormBetween_apply] at h

/-- Pullback naturality of `GalileanManifold.hodgeStarKParam` (`\eqref{f^**GalCar}`). -/
theorem GalileanManifold.mpullback_hodgeStarKParam (G' : GalileanManifold I' M' o')
    (f : Diffeo I I' M M') (hf_or : IsOrPresBetween o o' f) (lam : ℝ) (hpq : p + q = n + 1)
    (α' : SmoothForm I' M' ℝ p) : pullbackFormBetween f (G'.hodgeStarKParam lam hpq α') =
      (G'.pullback f hf_or).hodgeStarKParam lam hpq (pullbackFormBetween f α') := by
  ext x v; rw [pullbackFormBetween_apply, G'.hodgeStarKParam_apply_at,
    (G'.pullback f hf_or).hodgeStarKParam_apply_at]
  refine hodgeLowerAt_mpullback (o := o) (o' := o') f hpq (fun y ↦ by
      ext β; rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      exact G'.dualTopFormAt_pullback f hf_or y β) (fun y ↦ by
      ext u w
      have h1 (z : TangentSpace I y) : (G'.pullback f hf_or).xi.1 y ![z] = G'.xi.1 (f y)
          ![(tangentDerivEquiv f y : TangentSpace I y →L[ℝ] TangentSpace I' (f y)) z] := by
        rw [GalileanManifold.pullback_xi, pullbackFormBetween_apply]
        congr 1; ext i; fin_cases i; rfl
      simp only [compBil_apply, GalileanManifold.kField_apply, ← h1 u, ← h1 w]) α' x v

/-- Pullback naturality of `GalileanManifold.hodgeStarK` (`\eqref{f^**GalCar}`). -/
theorem GalileanManifold.mpullback_hodgeStarK (G' : GalileanManifold I' M' o')
    (f : Diffeo I I' M M') (hf_or : IsOrPresBetween o o' f) (hpq : p + q = n + 1)
    (α' : SmoothForm I' M' ℝ p) : pullbackFormBetween f (G'.hodgeStarK hpq α') =
      (G'.pullback f hf_or).hodgeStarK hpq (pullbackFormBetween f α') := by
  ext x v
  rw [pullbackFormBetween_apply, G'.hodgeStarK_apply_at,
    (G'.pullback f hf_or).hodgeStarK_apply_at]
  have h := congrArg (fun φ : SmoothForm I M ℝ q ↦ φ.1 x v)
    (G'.mpullback_hodgeStarKParam f hf_or ((-1 : ℝ) ^ n) hpq α')
  rwa [pullbackFormBetween_apply] at h

/-- Pullback naturality of the composite Galilean Hodge star (`\eqref{f^**GalCar}`). -/
theorem GalileanManifold.mpullback_hodgeStar (G' : GalileanManifold I' M' o')
    (f : Diffeo I I' M M') (hf_or : IsOrPresBetween o o' f) (hpq : p + q = n + 1)
    (α' : SmoothForm I' M' ℝ p) : pullbackFormBetween f (G'.hodgeStar hpq α') =
      (G'.pullback f hf_or).hodgeStar hpq (pullbackFormBetween f α') := by
  by_cases hp : p = n + 1
  · simp [G'.hodgeStar_eq_hodgeStarK hpq hp, (G'.pullback f hf_or).hodgeStar_eq_hodgeStarK hpq hp,
      G'.mpullback_hodgeStarK f hf_or hpq α']
  · simp [G'.hodgeStar_eq_hodgeStarH hpq hp, (G'.pullback f hf_or).hodgeStar_eq_hodgeStarH hpq hp,
      G'.mpullback_hodgeStarH f hf_or hpq α']

/-- Pullback naturality of `CarrollianManifold.hodgeStarHParam` (`\eqref{f^**GalCar}`). -/
theorem CarrollianManifold.mpullback_hodgeStarHParam (C' : CarrollianManifold I' M' o')
    (f : Diffeo I I' M M') (hf_or : IsOrPresBetween o o' f) (lam mu : ℝ) (hpq : p + q = n + 1)
    (α' : SmoothForm I' M' ℝ p) : pullbackFormBetween f (C'.hodgeStarHParam lam mu hpq α') =
      (C'.pullback f hf_or).hodgeStarHParam lam mu hpq (pullbackFormBetween f α') := by
  ext x v; rw [pullbackFormBetween_apply, C'.hodgeStarHParam_apply_at,
    (C'.pullback f hf_or).hodgeStarHParam_apply_at]
  refine hodgeLowerAt_mpullback (o := o) (o' := o')
    (K' := fun y ↦ lam • C'.hTilde y) (K := fun y ↦ lam • (C'.pullback f hf_or).hTilde y)
    (ΩT' := fun y ↦ mu • C'.dualTopFormAt y)
    (ΩT := fun y ↦ mu • (C'.pullback f hf_or).dualTopFormAt y)
    f hpq (fun y ↦ ?_) (fun y ↦ ?_) α' x v
  · ext β
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe]
    congr 1; exact C'.dualTopFormAt_pullback f hf_or y β
  · ext u w
    simp only [compBil_apply, smul_apply, smul_eq_mul,
      coe_tangentDerivEquiv, CarrollianManifold.pullback_hTilde]

/-- Pullback naturality of `CarrollianManifold.hodgeStarH` (`\eqref{f^**GalCar}`). -/
theorem CarrollianManifold.mpullback_hodgeStarH (C' : CarrollianManifold I' M' o')
    (f : Diffeo I I' M M') (hf_or : IsOrPresBetween o o' f) (hpq : p + q = n + 1)
    (α' : SmoothForm I' M' ℝ p) : pullbackFormBetween f (C'.hodgeStarH hpq α') =
      (C'.pullback f hf_or).hodgeStarH hpq (pullbackFormBetween f α') := by
  ext x v
  rw [pullbackFormBetween_apply, C'.hodgeStarH_apply_at,
    (C'.pullback f hf_or).hodgeStarH_apply_at]
  have h := congrArg (fun φ : SmoothForm I M ℝ q ↦ φ.1 x v)
    (C'.mpullback_hodgeStarHParam f hf_or (-1) ((-1 : ℝ) ^ n) hpq α')
  rwa [pullbackFormBetween_apply] at h

/-- Pullback naturality of `CarrollianManifold.hodgeStarKParam` (`\eqref{f^**GalCar}`). -/
theorem CarrollianManifold.mpullback_hodgeStarKParam (C' : CarrollianManifold I' M' o')
    (f : Diffeo I I' M M') (hf_or : IsOrPresBetween o o' f) (lam : ℝ) (hpq : p + q = n + 1)
    (α' : SmoothForm I' M' ℝ p) : pullbackFormBetween f (C'.hodgeStarKParam lam hpq α') =
      (C'.pullback f hf_or).hodgeStarKParam lam hpq (pullbackFormBetween f α') := by
  ext x v; rw [pullbackFormBetween_apply, C'.hodgeStarKParam_apply_at,
    (C'.pullback f hf_or).hodgeStarKParam_apply_at, ← C'.coe_volumeForm,
    ← (C'.pullback f hf_or).coe_volumeForm]
  refine hodgeRaiseAt_mpullback (o := o) (o' := o')
    (B' := C'.kTildeField lam) (B := (C'.pullback f hf_or).kTildeField lam)
    f hpq (C'.mpullback_volumeForm f hf_or) (fun y ↦ ?_) α' x v
  ext θ φ
  simp only [compBil_apply, ContinuousLinearEquiv.coe_coe, precompDualEquiv_apply,
    coe_tangentDerivEquiv_symm, CarrollianManifold.kTildeField_apply,
    CarrollianManifold.pullback_xiTilde]
  rfl

/-- Pullback naturality of `CarrollianManifold.hodgeStarK` (`\eqref{f^**GalCar}`). -/
theorem CarrollianManifold.mpullback_hodgeStarK (C' : CarrollianManifold I' M' o')
    (f : Diffeo I I' M M') (hf_or : IsOrPresBetween o o' f) (hpq : p + q = n + 1)
    (α' : SmoothForm I' M' ℝ p) : pullbackFormBetween f (C'.hodgeStarK hpq α') =
      (C'.pullback f hf_or).hodgeStarK hpq (pullbackFormBetween f α') := by
  ext x v
  rw [pullbackFormBetween_apply, C'.hodgeStarK_apply_at,
    (C'.pullback f hf_or).hodgeStarK_apply_at]
  have h := congrArg (fun φ : SmoothForm I M ℝ q ↦ φ.1 x v)
    (C'.mpullback_hodgeStarKParam f hf_or 1 hpq α')
  rwa [pullbackFormBetween_apply] at h

/-- Pullback naturality of the composite Carrollian Hodge star (`\eqref{f^**GalCar}`). -/
theorem CarrollianManifold.mpullback_hodgeStar (C' : CarrollianManifold I' M' o')
    (f : Diffeo I I' M M') (hf_or : IsOrPresBetween o o' f) (hpq : p + q = n + 1)
    (α' : SmoothForm I' M' ℝ p) : pullbackFormBetween f (C'.hodgeStar hpq α') =
      (C'.pullback f hf_or).hodgeStar hpq (pullbackFormBetween f α') := by
  by_cases hp : p = 0
  · simp [C'.hodgeStar_eq_hodgeStarK hpq hp, (C'.pullback f hf_or).hodgeStar_eq_hodgeStarK hpq hp,
      C'.mpullback_hodgeStarK f hf_or hpq α']
  · simp [C'.hodgeStar_eq_hodgeStarH hpq hp, (C'.pullback f hf_or).hodgeStar_eq_hodgeStarH hpq hp,
      C'.mpullback_hodgeStarH f hf_or hpq α']

/-- General diffeomorphism invariance of closedness `d(*_{G'} F') = 0` under pullback. -/
theorem GalileanManifold.isClosed_hodgeStar_mpullback (G' : GalileanManifold I' M' o')
    (f : Diffeo I I' M M') (hf_or : IsOrPresBetween o o' f) (hpq : p + q = n + 1)
    {F' : SmoothForm I' M' ℝ p} (hStarF : (G'.hodgeStar hpq F').IsClosed) :
    ((G'.pullback f hf_or).hodgeStar hpq (pullbackFormBetween f F')).IsClosed := by
  rw [← G'.mpullback_hodgeStar f hf_or hpq F']; exact hStarF.mpullback f f.contMDiff

/-- General diffeomorphism invariance of closedness `d(*_{C'} F') = 0` under pullback. -/
theorem CarrollianManifold.isClosed_hodgeStar_mpullback (C' : CarrollianManifold I' M' o')
    (f : Diffeo I I' M M') (hf_or : IsOrPresBetween o o' f) (hpq : p + q = n + 1)
    {F' : SmoothForm I' M' ℝ p} (hStarF : (C'.hodgeStar hpq F').IsClosed) :
    ((C'.pullback f hf_or).hodgeStar hpq (pullbackFormBetween f F')).IsClosed := by
  rw [← C'.mpullback_hodgeStar f hf_or hpq F']; exact hStarF.mpullback f f.contMDiff

end HodgePullbackNaturality

/-! ### 2. Structure-Preserving Diffeomorphisms and Manifest Invariance -/

section StructurePreserving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] {n : ℕ} {o : Manifold.Orientation I M (Fin (n + 1))}

/-- Galilean structure-preserving self-diffeomorphism (`\eqref{structpresg}`), recalled from
`DifferentialGeometry`. -/
public abbrev IsGalileanStructurePreserving := @DifferentialGeometry.IsGalileanStructurePreserving
theorem isGalileanStructurePreserving_iff (G : GalileanManifold I M o) (f : SelfDiffeo I M) :
    IsGalileanStructurePreserving G f ↔ IsOrPres o f ∧ pullbackForm f G.xi = G.xi ∧
      ∀ (x : M) (α β : TangentSpace I x →L[ℝ] ℝ),
        G.h (f x) (α.comp (mfderiv I I f.symm (f x))) (β.comp (mfderiv I I f.symm (f x))) =
          G.h x α β := DifferentialGeometry.isGalileanStructurePreserving_iff G f
theorem isGalileanStructurePreserving_refl (G : GalileanManifold I M o) :
    IsGalileanStructurePreserving G (Diffeomorph.refl I M ∞) :=
  DifferentialGeometry.isGalileanStructurePreserving_refl G
theorem isGalileanStructurePreserving_trans {G : GalileanManifold I M o} {f₁ f₂ : SelfDiffeo I M}
    (hf₁ : IsGalileanStructurePreserving G f₁) (hf₂ : IsGalileanStructurePreserving G f₂) :
    IsGalileanStructurePreserving G (f₁.trans f₂) :=
  DifferentialGeometry.isGalileanStructurePreserving_trans G hf₁ hf₂
theorem isGalileanStructurePreserving_symm {G : GalileanManifold I M o} {f : SelfDiffeo I M}
    (hf : IsGalileanStructurePreserving G f) : IsGalileanStructurePreserving G f.symm :=
  DifferentialGeometry.isGalileanStructurePreserving_symm G hf
theorem GalileanManifold.pullback_eq_self (G : GalileanManifold I M o) {f : SelfDiffeo I M}
    (hf_str : IsGalileanStructurePreserving G f) : G.pullback f hf_str.1 = G :=
  DifferentialGeometry.GalileanManifold.pullback_eq_self G hf_str

/-- Carrollian structure-preserving self-diffeomorphism (`\eqref{structpresg}`), recalled from
`DifferentialGeometry`. -/
public abbrev IsCarrollianStructurePreserving :=
  @DifferentialGeometry.IsCarrollianStructurePreserving
theorem isCarrollianStructurePreserving_iff (C : CarrollianManifold I M o) (f : SelfDiffeo I M) :
    IsCarrollianStructurePreserving C f ↔
      (∀ x : M, mfderiv I I f x (C.xiTilde x) = C.xiTilde (f x)) ∧
        ∀ (x : M) (v w : TangentSpace I x),
          C.hTilde (f x) (mfderiv I I f x v) (mfderiv I I f x w) = C.hTilde x v w :=
  DifferentialGeometry.isCarrollianStructurePreserving_iff C f
theorem isCarrollianStructurePreserving_refl (C : CarrollianManifold I M o) :
    IsCarrollianStructurePreserving C (Diffeomorph.refl I M ∞) :=
  DifferentialGeometry.isCarrollianStructurePreserving_refl C
theorem isCarrollianStructurePreserving_trans {C : CarrollianManifold I M o}
    {f₁ f₂ : SelfDiffeo I M} (hf₁ : IsCarrollianStructurePreserving C f₁)
    (hf₂ : IsCarrollianStructurePreserving C f₂) : IsCarrollianStructurePreserving C
      (f₁.trans f₂) := DifferentialGeometry.isCarrollianStructurePreserving_trans hf₁ hf₂
theorem isCarrollianStructurePreserving_symm {C : CarrollianManifold I M o} {f : SelfDiffeo I M}
    (hf : IsCarrollianStructurePreserving C f) : IsCarrollianStructurePreserving C f.symm :=
  DifferentialGeometry.isCarrollianStructurePreserving_symm hf
theorem CarrollianManifold.pullback_eq_self (C : CarrollianManifold I M o) {f : SelfDiffeo I M}
    (hf_or : IsOrPres o f) (hf_str : IsCarrollianStructurePreserving C f) :
    C.pullback f hf_or = C :=
      DifferentialGeometry.CarrollianManifold.pullback_eq_self C hf_or hf_str

/-- Commutation `f^* (*_{h, ξ} α) = *_{h, ξ} (f^* α)` (`\eqref{f^**=*f^*all}`). -/
theorem GalileanManifold.mpullback_hodgeStar_of_structurePreserving {p q : ℕ}
    (G : GalileanManifold I M o) {f : SelfDiffeo I M} (hf_str : IsGalileanStructurePreserving G f)
    (hpq : p + q = n + 1) (α : SmoothForm I M ℝ p) : pullbackForm f (G.hodgeStar hpq α) =
      G.hodgeStar hpq (pullbackForm f α) := by
  rw [pullbackForm_def, ← pullbackFormBetween_def (f := f),
    G.mpullback_hodgeStar f hf_str.1 hpq α, G.pullback_eq_self hf_str]; rfl
theorem GalileanManifold.mpullback_hodgeStarH_of_structurePreserving {p q : ℕ}
    (G : GalileanManifold I M o) {f : SelfDiffeo I M} (hf_str : IsGalileanStructurePreserving G f)
    (hpq : p + q = n + 1) (α : SmoothForm I M ℝ p) : pullbackForm f (G.hodgeStarH hpq α) =
      G.hodgeStarH hpq (pullbackForm f α) := by
  rw [pullbackForm_def, ← pullbackFormBetween_def (f := f),
    G.mpullback_hodgeStarH f hf_str.1 hpq α, G.pullback_eq_self hf_str]; rfl
theorem GalileanManifold.mpullback_hodgeStarK_of_structurePreserving {p q : ℕ}
    (G : GalileanManifold I M o) {f : SelfDiffeo I M} (hf_str : IsGalileanStructurePreserving G f)
    (hpq : p + q = n + 1) (α : SmoothForm I M ℝ p) : pullbackForm f (G.hodgeStarK hpq α) =
      G.hodgeStarK hpq (pullbackForm f α) := by
  rw [pullbackForm_def, ← pullbackFormBetween_def (f := f),
    G.mpullback_hodgeStarK f hf_str.1 hpq α, G.pullback_eq_self hf_str]; rfl

/-- Commutation `f^* (*_{\tilde h, \tilde\xi} α) = *_{\tilde h, \tilde\xi} (f^* α)`
(`\eqref{f^**=*f^*all}`). -/
theorem CarrollianManifold.mpullback_hodgeStar_of_structurePreserving {p q : ℕ}
    (C : CarrollianManifold I M o) {f : SelfDiffeo I M} (hf_or : IsOrPres o f)
    (hf_str : IsCarrollianStructurePreserving C f) (hpq : p + q = n + 1)
    (α : SmoothForm I M ℝ p) : pullbackForm f (C.hodgeStar hpq α) =
      C.hodgeStar hpq (pullbackForm f α) := by
  rw [pullbackForm_def, ← pullbackFormBetween_def (f := f),
    C.mpullback_hodgeStar f hf_or hpq α, C.pullback_eq_self hf_or hf_str]; rfl
theorem CarrollianManifold.mpullback_hodgeStarH_of_structurePreserving {p q : ℕ}
    (C : CarrollianManifold I M o) {f : SelfDiffeo I M} (hf_or : IsOrPres o f)
    (hf_str : IsCarrollianStructurePreserving C f) (hpq : p + q = n + 1)
    (α : SmoothForm I M ℝ p) : pullbackForm f (C.hodgeStarH hpq α) =
      C.hodgeStarH hpq (pullbackForm f α) := by
  rw [pullbackForm_def, ← pullbackFormBetween_def (f := f),
    C.mpullback_hodgeStarH f hf_or hpq α, C.pullback_eq_self hf_or hf_str]; rfl
theorem CarrollianManifold.mpullback_hodgeStarK_of_structurePreserving {p q : ℕ}
    (C : CarrollianManifold I M o) {f : SelfDiffeo I M} (hf_or : IsOrPres o f)
    (hf_str : IsCarrollianStructurePreserving C f) (hpq : p + q = n + 1)
    (α : SmoothForm I M ℝ p) : pullbackForm f (C.hodgeStarK hpq α) =
      C.hodgeStarK hpq (pullbackForm f α) := by
  rw [pullbackForm_def, ← pullbackFormBetween_def (f := f),
    C.mpullback_hodgeStarK f hf_or hpq α, C.pullback_eq_self hf_or hf_str]; rfl

/-- Commutation `f^* (*_{H, Ω} α) = *_{H, Ω} (f^* α)` (`\eqref{f^**=*f^*all}`) for a general
Lorentzian/cometric `H` and volume form `Ω` preserved by `f`. -/
theorem SmoothForm.mpullback_hodgeRaise_of_structurePreserving {p q : ℕ}
    (hE : finrank ℝ E = n + 1)
    (H : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hH : IsSmoothCotensor n H) (Ω : SmoothForm I M ℝ (n + 1)) (hpq : p + q = n + 1)
    {f : SelfDiffeo I M} (hf_H : ∀ x : M, pullbackCotensor H f x = H x)
    (hf_Ω : pullbackForm f Ω = Ω) (α : SmoothForm I M ℝ p) :
    pullbackForm f (SmoothForm.hodgeRaise hE H hH Ω hpq α) =
      SmoothForm.hodgeRaise hE H hH Ω hpq (pullbackForm f α) := by
  rw [pullbackForm_def, ← pullbackFormBetween_def (f := f),
    SmoothForm.mpullback_hodgeRaise hE hE H hH Ω hpq α f]
  exact SmoothForm.hodgeRaise_congr hf_H (by rw [pullbackFormBetween_def, ← pullbackForm_def,
    hf_Ω]) rfl

omit [FiniteDimensional ℝ E] in
/-- Closedness invariance `dF = 0 → d(f^* F) = 0` under any smooth self-diffeomorphism `f`. -/
theorem isClosed_pullbackForm (f : SelfDiffeo I M) {p : ℕ} {F : SmoothForm I M ℝ p}
    (hF : F.IsClosed) : (pullbackForm f F).IsClosed := hF.mpullback f f.contMDiff

/-- Closedness invariance `d(*_G F) = 0 → d(*_G(f^* F)) = 0` for Galilean symmetries. -/
theorem GalileanManifold.isClosed_hodgeStar_mpullback_of_structurePreserving {p q : ℕ}
    (G : GalileanManifold I M o) {f : SelfDiffeo I M} (hf_str : IsGalileanStructurePreserving G f)
    (hpq : p + q = n + 1) {F : SmoothForm I M ℝ p} (hStarF : (G.hodgeStar hpq F).IsClosed) :
    (G.hodgeStar hpq (pullbackForm f F)).IsClosed :=
  (G.mpullback_hodgeStar_of_structurePreserving hf_str hpq F).symm ▸ hStarF.mpullback f f.contMDiff

/-- Closedness invariance `d(*_C F) = 0 → d(*_C(f^* F)) = 0` for Carrollian symmetries. -/
theorem CarrollianManifold.isClosed_hodgeStar_mpullback_of_structurePreserving {p q : ℕ}
    (C : CarrollianManifold I M o) {f : SelfDiffeo I M} (hf_or : IsOrPres o f)
    (hf_str : IsCarrollianStructurePreserving C f) (hpq : p + q = n + 1) {F : SmoothForm I M ℝ p}
    (hStarF : (C.hodgeStar hpq F).IsClosed) : (C.hodgeStar hpq (pullbackForm f F)).IsClosed :=
  (C.mpullback_hodgeStar_of_structurePreserving hf_or hf_str hpq F).symm ▸
    hStarF.mpullback f f.contMDiff

/-- Closedness invariance `d(*_{H, Ω} F) = 0 → d(*_{H, Ω}(f^* F)) = 0` for general
Lorentzian/cometric symmetries (`\eqref{d*F=0Mink}`). -/
theorem SmoothForm.isClosed_hodgeRaise_mpullback_of_structurePreserving {p q : ℕ}
    (hE : finrank ℝ E = n + 1)
    (H : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hH : IsSmoothCotensor n H) (Ω : SmoothForm I M ℝ (n + 1)) (hpq : p + q = n + 1)
    {f : SelfDiffeo I M} (hf_H : ∀ x : M, pullbackCotensor H f x = H x)
    (hf_Ω : pullbackForm f Ω = Ω) {F : SmoothForm I M ℝ p}
    (hStarF : (SmoothForm.hodgeRaise hE H hH Ω hpq F).IsClosed) :
    (SmoothForm.hodgeRaise hE H hH Ω hpq (pullbackForm f F)).IsClosed :=
  (SmoothForm.mpullback_hodgeRaise_of_structurePreserving hE H hH Ω hpq hf_H hf_Ω F).symm ▸
    hStarF.mpullback f f.contMDiff

end StructurePreserving

/-! ### 3. Local Galilean and Local Carrollian Frame Invariance -/

section LocalFrameInvariance

private def basisTransformEquiv {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (e : Basis (Fin d) ℝ V) (g : GL (Fin d) ℝ) : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofLinearMap (Matrix.toLin e e g.val) (Matrix.toLin e e (g⁻¹).val)
    (by rw [← Matrix.toLin_mul e e e, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul e e e, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.toLin_one])

/-- Transform `e` by `g : GL (Fin d) ℝ`, so `e.toMatrix (basisTransform e g) = g.val`. -/
def basisTransform {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (e : Basis (Fin d) ℝ V) (g : GL (Fin d) ℝ) : Basis (Fin d) ℝ V :=
  e.map (basisTransformEquiv e g)

@[simp] theorem toMatrix_basisTransform {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (e : Basis (Fin d) ℝ V) (g : GL (Fin d) ℝ) : e.toMatrix (basisTransform e g) = g.val := by
  ext a b; rw [Basis.toMatrix_apply, basisTransform, Basis.map_apply]
  change e.repr (Matrix.toLin e e g.val (e b)) a = g.val a b
  rw [← LinearMap.toMatrix_apply, LinearMap.toMatrix_toLin]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] {n : ℕ} {o : Manifold.Orientation I M (Fin (n + 1))}

omit [IsManifold I ∞ M] in
private lemma hodgeLowerAt_sum {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    {m p q : ℕ} (hV : finrank ℝ V = m + 1) (hTilde : V →L[ℝ] V →L[ℝ] ℝ)
    (ΩTilde : (V →L[ℝ] ℝ) [⋀^Fin (m + 1)]→L[ℝ] ℝ) (hpq : p + q = m + 1) {ι : Type*}
    (s : Finset ι) (f : ι → V [⋀^Fin p]→L[ℝ] ℝ) :
    hodgeLowerAt hV hTilde ΩTilde hpq (∑ i ∈ s, f i) =
      ∑ i ∈ s, hodgeLowerAt hV hTilde ΩTilde hpq (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, hodgeLowerAt_add, ih]

private lemma append_cons_zero_succ_eq {k q : ℕ} (hkq : k + q = n) (hpq : (k + 1) + q = n + 1)
    (c : Fin k → Fin n) (d : Fin q → Fin n) :
    (Fin.append (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ c)) (Fin.succ ∘ d) ∘ finCongr hpq.symm) =
      Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ (Fin.append c d ∘ finCongr hkq.symm)) := by
  ext idx; obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ idx
  · simp [show finCongr hpq.symm (0 : Fin (n + 1)) = Fin.castAdd q 0 from Fin.ext rfl]
  · simp only [Function.comp_apply, Fin.cons_succ]
    obtain ⟨r | s, hu⟩ := (finSumFinEquiv (m := k) (n := q)).surjective (finCongr hkq.symm i)
    · simp [show finCongr hpq.symm i.succ = Fin.castAdd q r.succ from Fin.ext (by
        have h := congrArg Fin.val hu
        simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, finCongr_apply, Fin.val_cast] at h
        simp [← h]), hu.symm]
    · simp [show finCongr hpq.symm i.succ = Fin.natAdd (k + 1) s from Fin.ext (by
        have h := congrArg Fin.val hu
        simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, finCongr_apply, Fin.val_cast] at h
        simp only [finCongr_apply, Fin.val_cast, Fin.val_succ, Fin.val_natAdd]; omega), hu.symm]

private lemma carroll_neg_diag {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {n : ℕ} (hTilde : V →L[ℝ] V →L[ℝ] ℝ) (e : Basis (Fin (n + 1)) ℝ V)
    (hh : ∀ i j : Fin (n + 1), hTilde (e i) (e j) = if i = j ∧ i ≠ 0 then 1 else 0)
    (i j : Fin (n + 1)) :
    ((-1 : ℝ) • hTilde) (e i) (e j) = if i = j then (if i = 0 then 0 else (-1 : ℝ)) else 0 := by
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hh]; split_ifs <;> simp_all

private lemma carroll_prod_zero_of_exists_zero {q m : ℕ} {b : Fin q → Fin (m + 1)}
    (h0 : ∃ s₀ : Fin q, b s₀ = 0) :
    (∏ s : Fin q, (if b s = 0 then (0 : ℝ) else (-1 : ℝ))) = 0 :=
  let ⟨s₀, hs₀⟩ := h0; Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀])

private lemma carrollian_hodgeLowerAt_wedge_basis {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    [FiniteDimensional ℝ V] {n k q : ℕ} (hV : finrank ℝ V = n + 1)
    (hTilde : V →L[ℝ] V →L[ℝ] ℝ) (e : Basis (Fin (n + 1)) ℝ V) (hkq : k + q = n)
    (hpq : (k + 1) + q = n + 1)
    (hh : ∀ i j : Fin (n + 1), hTilde (e i) (e j) = if i = j ∧ i ≠ 0 then 1 else 0)
    (c : Fin k → Fin n) :
    hodgeLowerAt hV ((-1 : ℝ) • hTilde) (((-1 : ℝ) ^ n) • frameDualTopForm e) hpq
        (basisCovectorWedge e (Fin.cons 0 (Fin.succ ∘ c))) =
      ((-1 : ℝ) ^ k) • spatialHodgeStarAt e hkq (spatialBasisWedge e c) := by
  classical
  let d : Fin (n + 1) → ℝ := fun a ↦ if a = 0 then 0 else (-1 : ℝ)
  rw [hodgeLowerAt_apply_basis, spatialHodgeStarAt_spatialBasisWedge]
  simp_rw [loweredMixedTensor_of_diag ((-1 : ℝ) • hTilde) (((-1 : ℝ) ^ n) • frameDualTopForm e)
      e hpq d (carroll_neg_diag hTilde e hh), ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ext w; simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
    smul_eq_mul]
  let fSucc : (Fin q → Fin n) → (Fin q → Fin (n + 1)) := fun d₀ ↦ Fin.succ ∘ d₀
  have hsub : (∑ b : Fin q → Fin (n + 1), ((∏ s : Fin q, d (b s)) * ((-1 : ℝ) ^ n *
        frameDualTopForm e (Fin.append (continuousDualBasis e ∘ Fin.cons 0 (Fin.succ ∘ c))
          (continuousDualBasis e ∘ b) ∘ finCongr hpq.symm))) * basisCovectorWedge e b w) =
      ∑ b ∈ Finset.univ.image fSucc, ((∏ s : Fin q, d (b s)) * ((-1 : ℝ) ^ n *
        frameDualTopForm e (Fin.append (continuousDualBasis e ∘ Fin.cons 0 (Fin.succ ∘ c))
          (continuousDualBasis e ∘ b) ∘ finCongr hpq.symm))) * basisCovectorWedge e b w := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun b _ hbS ↦ ?_).symm
    have h0 : ∃ s₀ : Fin q, b s₀ = 0 := by by_contra! hne; exact hbS (Finset.mem_image.mpr
      ⟨fun s ↦ (b s).pred (hne s), Finset.mem_univ _, funext fun s ↦ by simp [fSucc]⟩)
    rw [carroll_prod_zero_of_exists_zero h0, zero_mul, zero_mul]
  have himg : ∀ (F : (Fin q → Fin (n + 1)) → ℝ), (∑ b ∈ Finset.univ.image fSucc, F b) =
      ∑ d₀ : Fin q → Fin n, F (Fin.succ ∘ d₀) := fun F ↦ Finset.sum_image
    (fun _ _ _ _ h ↦ funext fun s ↦ Fin.succ_injective n (congrFun h s))
  rw [hsub, himg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
  have hsign : (-1 : ℝ) ^ q * (-1 : ℝ) ^ n = (-1 : ℝ) ^ k := by
    rw [hkq.symm, pow_add]; have hsq : (-1 : ℝ) ^ q * (-1 : ℝ) ^ q = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (-1 : ℝ) ^ k * hsq
  have hfd : frameDualTopForm e (Fin.append (continuousDualBasis e ∘ Fin.cons 0 (Fin.succ ∘ c))
      (continuousDualBasis e ∘ (Fin.succ ∘ d₀)) ∘ finCongr hpq.symm) =
      leviCivitaSign (Fin.append c d₀ ∘ finCongr hkq.symm) := by
    rw [frameDualTopForm_append_basis e hpq, append_cons_zero_succ_eq hkq hpq c d₀,
      leviCivitaSign_cons_zero]
  rw [show (∏ s : Fin q, d ((Fin.succ ∘ d₀) s)) = (-1 : ℝ) ^ q by simp [d, Fin.succ_ne_zero],
    hfd, ← spatialBasisWedge_def]; linear_combination ((Nat.factorial q : ℝ)⁻¹ *
    (leviCivitaSign (Fin.append c d₀ ∘ finCongr hkq.symm) * spatialBasisWedge e d₀ w)) * hsign

private lemma carrollian_hodgeLowerAt_spatial_basis {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    [FiniteDimensional ℝ V] {n k q : ℕ} (hV : finrank ℝ V = n + 1)
    (hTilde : V →L[ℝ] V →L[ℝ] ℝ) (e : Basis (Fin (n + 1)) ℝ V) (hpq : (k + 1) + q = n + 1)
    (hh : ∀ i j : Fin (n + 1), hTilde (e i) (e j) = if i = j ∧ i ≠ 0 then 1 else 0)
    (c : Fin (k + 1) → Fin n) :
    hodgeLowerAt hV ((-1 : ℝ) • hTilde) (((-1 : ℝ) ^ n) • frameDualTopForm e) hpq
      (spatialBasisWedge e c) = 0 := by
  classical
  rw [spatialBasisWedge_def, hodgeLowerAt_apply_basis]
  simp_rw [loweredMixedTensor_of_diag ((-1 : ℝ) • hTilde) (((-1 : ℝ) ^ n) • frameDualTopForm e)
      e hpq _ (carroll_neg_diag hTilde e hh), ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_zero, smul_zero]; intro b _
  rw [frameDualTopForm_append_basis e hpq (Fin.succ ∘ c) b]
  by_cases h0 : ∃ s₀ : Fin q, b s₀ = 0
  · rw [carroll_prod_zero_of_exists_zero h0, zero_mul, zero_smul]
  · push Not at h0
    have hni : ¬ Function.Injective (Fin.append (Fin.succ ∘ c) b ∘ finCongr hpq.symm) := by
      intro hinj
      obtain ⟨j, hj⟩ := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩ |>.2 0
      obtain ⟨r | s, hu⟩ := finSumFinEquiv.surjective (finCongr hpq.symm j)
      · exact Fin.succ_ne_zero (c r) ((by simp [← hu] :
          (Fin.append (Fin.succ ∘ c) b ∘ finCongr hpq.symm) j = (c r).succ).symm.trans hj)
      · exact h0 s ((by simp [← hu] :
          (Fin.append (Fin.succ ∘ c) b ∘ finCongr hpq.symm) j = b s).symm.trans hj)
    rw [leviCivitaSign_of_not_injective hni, mul_zero, mul_zero, zero_smul]

private lemma carrollian_hodgeStarH_decomp_eq {k q : ℕ} (C : CarrollianManifold I M o)
    (hkq : k + q = n) (hpq : (k + 1) + q = n + 1) (α : SmoothForm I M ℝ (k + 1)) (x : M)
    {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) : (C.hodgeStar hpq α).1 x =
      spatialHodgeStarAt e hkq (spatialMainInvolution (contractTemporal e (α.1 x))) := by
  classical
  have hV := tangentSpace_finrank_eq (I := I) (model_finrank_eq_of_orientation o) x
  have h_sp : hodgeLowerAt hV ((-1 : ℝ) • C.hTilde x) (((-1 : ℝ) ^ n) • C.dualTopFormAt x) hpq
      (spatialPart e (α.1 x)) = 0 := by
    rw [eq_sum_spatialBasisWedge e (isSpatialForm_spatialPart e (α.1 x)), hodgeLowerAt_smul,
      hodgeLowerAt_sum (V := TangentSpace I x), C.dualTopFormAt_eq_of_adapted he,
      Finset.sum_eq_zero, smul_zero]; intro c _
    rw [hodgeLowerAt_smul, carrollian_hodgeLowerAt_spatial_basis hV (C.hTilde x) e hpq
      (C.hTilde_adapted he) c, smul_zero]
  have h_wd : hodgeLowerAt hV ((-1 : ℝ) • C.hTilde x) (((-1 : ℝ) ^ n) • C.dualTopFormAt x) hpq
      (ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0)
        (contractTemporal e (α.1 x))) =
      spatialHodgeStarAt e hkq (spatialMainInvolution (contractTemporal e (α.1 x))) := by
    rw [eq_sum_wedgeCovector_zero_spatial e (isSpatialForm_contractTemporal e (α.1 x)),
      hodgeLowerAt_smul, hodgeLowerAt_sum (V := TangentSpace I x), C.dualTopFormAt_eq_of_adapted he]
    simp_rw [hodgeLowerAt_smul,
      carrollian_hodgeLowerAt_wedge_basis hV (C.hTilde x) e hkq hpq (C.hTilde_adapted he)]
    conv_rhs => rw [spatialMainInvolution_def, spatialHodgeStarAt_smul,
      eq_sum_spatialBasisWedge e (isSpatialForm_contractTemporal e (α.1 x)),
      spatialHodgeStarAt_smul, spatialHodgeStarAt_sum, smul_comm]
    ext w; simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
      smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [spatialHodgeStarAt_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring
  rw [C.hodgeStar_eq_hodgeStarH hpq (Nat.succ_ne_zero k), C.hodgeStarH_apply_at,
    C.hodgeStarHParam_apply_at]; conv_lhs => arg 5; rw [spatial_decomposition e (α.1 x)]
  rw [hodgeLowerAt_add, h_wd, h_sp, add_zero]

private lemma galilean_adapted_of_matrix (G : GalileanManifold I M o) {x : M}
    {e eHat : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e) {g : GL (Fin (n + 1)) ℝ}
    (hg : g ∈ galileiGroup n) (heHat : e.toMatrix eHat = g.val) :
    IsGalileanAdaptedBasisAt G.xi G.h o x eHat :=
  (isGalileanAdaptedBasisAt_iff_changeOfBasis he eHat).mpr (heHat ▸ (mem_galileiGroup_iff g).mp hg)

private lemma carrollian_adapted_of_matrix (C : CarrollianManifold I M o) {x : M}
    {e eHat : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) {g : GL (Fin (n + 1)) ℝ}
    (hg : g ∈ carrollGroup n) (heHat : e.toMatrix eHat = g.val) :
    IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x eHat :=
  (isCarrollianAdaptedBasisAt_iff_changeOfBasis he eHat).mpr
    (heHat ▸ (mem_carrollGroup_iff g).mp hg)

/-- Applying `g ∈ galileiGroup n` to a Galilean-adapted basis yields a Galilean-adapted basis. -/
theorem IsGalileanAdaptedBasisAt.transform (G : GalileanManifold I M o) {x : M}
    {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)} (he : IsGalileanAdaptedBasisAt G.xi G.h o x e)
    {g : GL (Fin (n + 1)) ℝ} (hg : g ∈ galileiGroup n) :
    IsGalileanAdaptedBasisAt G.xi G.h o x (basisTransform e g) :=
  galilean_adapted_of_matrix G he hg (toMatrix_basisTransform e g)

/-- Applying `g ∈ carrollGroup n` to a Carrollian-adapted basis yields a Carrollian-adapted
basis. -/
theorem IsCarrollianAdaptedBasisAt.transform (C : CarrollianManifold I M o) {x : M}
    {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) {g : GL (Fin (n + 1)) ℝ}
    (hg : g ∈ carrollGroup n) : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x
      (basisTransform e g) := carrollian_adapted_of_matrix C he hg (toMatrix_basisTransform e g)

/-- Local Galilean frame invariance (`main.tex:612–615`): bases `e`, `eHat` at `x` related by
`g ∈ galileiGroup n` are both Galilean-adapted and preserve the canonical volume form, dual top
form, top polyvector, and `hodgeStarH`/`hodgeStarK`/`hodgeStar` action at `x`. -/
theorem GalileanManifold.localFrame_invariance_of_galileiGroup {p q : ℕ}
    (G : GalileanManifold I M o) {x : M} {e eHat : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e) {g : GL (Fin (n + 1)) ℝ}
    (hg : g ∈ galileiGroup n) (heHat : e.toMatrix eHat = g.val) (hpq : p + q = n + 1)
    (α : SmoothForm I M ℝ p) : IsGalileanAdaptedBasisAt G.xi G.h o x eHat ∧
    frameVolumeForm eHat = G.volumeFormAt x ∧ frameVolumeForm e = G.volumeFormAt x ∧
    frameDualTopForm eHat = G.dualTopFormAt x ∧ frameDualTopForm e = G.dualTopFormAt x ∧
    frameTopPolyvector eHat = G.topPolyvectorAt x ∧ frameTopPolyvector e = G.topPolyvectorAt x ∧
    hodgeRaiseAt (tangentSpace_finrank_eq (model_finrank_eq_of_orientation o) x)
      ((-1 : ℝ) • G.h x) (frameVolumeForm eHat) hpq (α.1 x) = (G.hodgeStarH hpq α).1 x ∧
    hodgeLowerAt (tangentSpace_finrank_eq (model_finrank_eq_of_orientation o) x)
      (G.kField ((-1 : ℝ) ^ n) x) (frameDualTopForm eHat) hpq (α.1 x) =
      (G.hodgeStarK hpq α).1 x ∧
    (if p = n + 1 then hodgeLowerAt
        (tangentSpace_finrank_eq (model_finrank_eq_of_orientation o) x)
        (G.kField ((-1 : ℝ) ^ n) x) (frameDualTopForm eHat) hpq (α.1 x)
      else hodgeRaiseAt (tangentSpace_finrank_eq (model_finrank_eq_of_orientation o) x)
        ((-1 : ℝ) • G.h x) (frameVolumeForm eHat) hpq (α.1 x)) = (G.hodgeStar hpq α).1 x := by
  have heHat_ad := galilean_adapted_of_matrix G he hg heHat
  have hV := G.volumeFormAt_eq_of_adapted heHat_ad; have hD :=
    G.dualTopFormAt_eq_of_adapted heHat_ad
  refine ⟨heHat_ad, hV.symm, (G.volumeFormAt_eq_of_adapted he).symm, hD.symm,
    (G.dualTopFormAt_eq_of_adapted he).symm, (G.topPolyvectorAt_eq_of_adapted heHat_ad).symm,
    (G.topPolyvectorAt_eq_of_adapted he).symm,
    by rw [G.hodgeStarH_apply_at, G.hodgeStarHParam_apply_at, hV],
    by rw [G.hodgeStarK_apply_at, G.hodgeStarKParam_apply_at, hD], ?_⟩
  split_ifs with hp
  · rw [G.hodgeStar_eq_hodgeStarK hpq hp, G.hodgeStarK_apply_at, G.hodgeStarKParam_apply_at, hD]
  · rw [G.hodgeStar_eq_hodgeStarH hpq hp, G.hodgeStarH_apply_at, G.hodgeStarHParam_apply_at, hV]

/-- Local Galilean invariance of `\eqref{starGalilei1}` (`0 < p < n + 1`). -/
theorem GalileanManifold.hodgeStar_decomp_localFrame_invariance {k q' : ℕ}
    (G : GalileanManifold I M o) (hk : (k + 1) + q' = n)
    (hpq : (k + 1) + (q' + 1) = n + 1 := by omega) (α : SmoothForm I M ℝ (k + 1)) (x : M)
    {e eHat : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e) {g : GL (Fin (n + 1)) ℝ}
    (hg : g ∈ galileiGroup n) (heHat : e.toMatrix eHat = g.val) :
    ContinuousAlternatingMap.wedgeCovector (continuousDualBasis eHat 0)
        (spatialHodgeStarAt eHat hk (spatialPart eHat (α.1 x))) =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0)
        (spatialHodgeStarAt e hk (spatialPart e (α.1 x))) := by
  have heHat_ad := galilean_adapted_of_matrix G he hg heHat
  rw [← G.hodgeStar_apply_decomp hk hpq α x heHat_ad (isSpatialForm_contractTemporal eHat (α.1 x))
      (isSpatialForm_spatialPart eHat (α.1 x)) (spatial_decomposition eHat (α.1 x)),
    ← G.hodgeStar_apply_decomp hk hpq α x he (isSpatialForm_contractTemporal e (α.1 x))
      (isSpatialForm_spatialPart e (α.1 x)) (spatial_decomposition e (α.1 x))]

/-- Local Galilean invariance of `\eqref{*Galkabp=n+1_2}` (`p = n + 1`). -/
theorem GalileanManifold.hodgeStar_top_localFrame_invariance (G : GalileanManifold I M o)
    (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1)) (α : SmoothForm I M ℝ (n + 1)) (x : M)
    {e eHat : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e) {g : GL (Fin (n + 1)) ℝ}
    (hg : g ∈ galileiGroup n) (heHat : e.toMatrix eHat = g.val) : α.1 x eHat = α.1 x e := by
  have heHat_ad := galilean_adapted_of_matrix G he hg heHat
  simpa [ContinuousAlternatingMap.constOfIsEmpty_apply] using congrFun (congrArg DFunLike.coe
    ((G.hodgeStar_top hpq α x heHat_ad).symm.trans (G.hodgeStar_top hpq α x he))) Fin.elim0

/-- Local Carrollian frame invariance (`main.tex:612–615`): bases `e`, `eHat` at `x` related by
`g ∈ carrollGroup n` are both Carrollian-adapted and preserve the canonical volume form, dual top
form, top polyvector, and `hodgeStarH`/`hodgeStarK`/`hodgeStar` action at `x`. -/
theorem CarrollianManifold.localFrame_invariance_of_carrollGroup {p q : ℕ}
    (C : CarrollianManifold I M o) {x : M} {e eHat : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) {g : GL (Fin (n + 1)) ℝ}
    (hg : g ∈ carrollGroup n) (heHat : e.toMatrix eHat = g.val) (hpq : p + q = n + 1)
    (α : SmoothForm I M ℝ p) : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x eHat ∧
    frameVolumeForm eHat = C.volumeFormAt x ∧ frameVolumeForm e = C.volumeFormAt x ∧
    frameDualTopForm eHat = C.dualTopFormAt x ∧ frameDualTopForm e = C.dualTopFormAt x ∧
    frameTopPolyvector eHat = C.topPolyvectorAt x ∧ frameTopPolyvector e = C.topPolyvectorAt x ∧
    hodgeLowerAt (tangentSpace_finrank_eq (model_finrank_eq_of_orientation o) x)
      ((-1 : ℝ) • C.hTilde x) (((-1 : ℝ) ^ n) • frameDualTopForm eHat) hpq (α.1 x) =
      (C.hodgeStarH hpq α).1 x ∧
    hodgeRaiseAt (tangentSpace_finrank_eq (model_finrank_eq_of_orientation o) x)
      (C.kTildeField 1 x) (frameVolumeForm eHat) hpq (α.1 x) = (C.hodgeStarK hpq α).1 x ∧
    (if p = 0 then hodgeRaiseAt (tangentSpace_finrank_eq (model_finrank_eq_of_orientation o) x)
        (C.kTildeField 1 x) (frameVolumeForm eHat) hpq (α.1 x)
      else hodgeLowerAt (tangentSpace_finrank_eq (model_finrank_eq_of_orientation o) x)
        ((-1 : ℝ) • C.hTilde x) (((-1 : ℝ) ^ n) • frameDualTopForm eHat) hpq (α.1 x)) =
      (C.hodgeStar hpq α).1 x := by
  have heHat_ad := carrollian_adapted_of_matrix C he hg heHat
  have hV := C.volumeFormAt_eq_of_adapted heHat_ad; have hD :=
    C.dualTopFormAt_eq_of_adapted heHat_ad
  refine ⟨heHat_ad, hV.symm, (C.volumeFormAt_eq_of_adapted he).symm, hD.symm,
    (C.dualTopFormAt_eq_of_adapted he).symm, (C.topPolyvectorAt_eq_of_adapted heHat_ad).symm,
    (C.topPolyvectorAt_eq_of_adapted he).symm,
    by rw [C.hodgeStarH_apply_at, C.hodgeStarHParam_apply_at, hD],
    by rw [C.hodgeStarK_apply_at, C.hodgeStarKParam_apply_at, hV], ?_⟩
  split_ifs with hp
  · rw [C.hodgeStar_eq_hodgeStarK hpq hp, C.hodgeStarK_apply_at, C.hodgeStarKParam_apply_at, hV]
  · rw [C.hodgeStar_eq_hodgeStarH hpq hp, C.hodgeStarH_apply_at, C.hodgeStarHParam_apply_at, hD]

/-- Local Carrollian invariance of `\eqref{starCarroll1}` (`p = k + 1 > 0`). -/
theorem CarrollianManifold.hodgeStar_decomp_localFrame_invariance {k q : ℕ}
    (C : CarrollianManifold I M o) (hkq : k + q = n) (hpq : (k + 1) + q = n + 1 := by omega)
    (α : SmoothForm I M ℝ (k + 1)) (x : M) {e eHat : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) {g : GL (Fin (n + 1)) ℝ}
    (hg : g ∈ carrollGroup n) (heHat : e.toMatrix eHat = g.val) :
    spatialHodgeStarAt eHat hkq (spatialMainInvolution (contractTemporal eHat (α.1 x))) =
      spatialHodgeStarAt e hkq (spatialMainInvolution (contractTemporal e (α.1 x))) := by
  have heHat_ad := carrollian_adapted_of_matrix C he hg heHat
  rw [← carrollian_hodgeStarH_decomp_eq C hkq hpq α x heHat_ad,
    ← carrollian_hodgeStarH_decomp_eq C hkq hpq α x he]

/-- Local Carrollian invariance of `\eqref{*Cartildekabp=0_2}` (`p = 0`). -/
theorem CarrollianManifold.hodgeStar_zero_localFrame_invariance (C : CarrollianManifold I M o)
    (x : M) {e eHat : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) {g : GL (Fin (n + 1)) ℝ}
    (hg : g ∈ carrollGroup n) (heHat : e.toMatrix eHat = g.val) :
    ContinuousAlternatingMap.wedgeCovector (continuousDualBasis eHat 0) (spatialVolumeForm eHat) =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (spatialVolumeForm e) := by
  have heHat_ad := carrollian_adapted_of_matrix C he hg heHat
  have hvol (b : Basis (Fin (n + 1)) ℝ (TangentSpace I x)) :
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis b 0) (spatialVolumeForm b) =
        frameVolumeForm b := by
    rw [spatialVolumeForm_def, wedgeCovector_zero_spatialBasisWedge]
    have hcons : (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ id) : Fin (n + 1) → Fin (n + 1)) =
        id := by ext i; obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i <;> rfl
    rw [hcons]; ext v; rw [basisCovectorWedge_apply, frameVolumeForm_apply]
    congr 1; ext r s; simp [Basis.toMatrix_apply]
  rw [hvol eHat, hvol e, ← C.volumeFormAt_eq_of_adapted heHat_ad, ← C.volumeFormAt_eq_of_adapted he]

end LocalFrameInvariance

end Papers.arxiv_2206_09788
