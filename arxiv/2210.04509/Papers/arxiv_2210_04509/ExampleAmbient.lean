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

public import Papers.arxiv_2210_04509.Defs
public import Papers.arxiv_2210_04509.Ex1Algebra
public import TauCeti.Geometry.Manifold.Immersion.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-!
# Indefinite Kaehler Ambient Structure on `ℝ¹²₂`

Smooth nondegenerate metric `indefR12Metric`, constant complex structure `indefR12J`, flat
covariant derivative `indefR12Cov`, Kaehler proof `indefR12IsKaehler`, and immersion property of
`ex1LinearMap` (`arXiv:2210.04509v1`, `main.tex:485-564`).

## Main declarations

- `Papers.arxiv_2210_04509.indefR12Metric`, `indefR12J`, `indefR12Cov`, `indefR12IsKaehler`:
  indefinite Kaehler structure of index `2` on `ℝ¹²₂`.
- `Papers.arxiv_2210_04509.mfderiv_ex1LinearMap`, `ex1LinearMap_isImmersion`: manifold
  derivative and immersion certificate for `ex1LinearMap`.
-/

public section

open Bundle FiberBundle Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2210_04509

/-- Definitional conversion between `TangentSpace 𝓘(ℝ, V7) x` and `V7`. -/
@[expose] def tangentV7ToV7 {x : V7} (u : TangentSpace 𝓘(ℝ, V7) x) : V7 := u
/-- Definitional conversion from `V7` to `TangentSpace 𝓘(ℝ, V7) x`. -/
@[expose] def v7ToTangentV7 (x : V7) (u : V7) : TangentSpace 𝓘(ℝ, V7) x := u
/-- Definitional conversion between `TangentSpace 𝓘(ℝ, V12) y` and `V12`. -/
@[expose] def tangentV12ToV12 {y : V12} (z : TangentSpace 𝓘(ℝ, V12) y) : V12 := z
/-- Definitional conversion from `V12` to `TangentSpace 𝓘(ℝ, V12) y`. -/
@[expose] def v12ToTangentV12 (y : V12) (z : V12) : TangentSpace 𝓘(ℝ, V12) y := z

/-- Smooth constant nondegenerate metric `\bar{ρ}` on `V12`. -/
@[expose] def indefR12Metric :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, V12)) (M := V12) where
  toContMDiffSection :=
    ⟨fun _ ↦ indefR12Bilin, by
      intro x
      rw [contMDiffAt_hom_bundle]
      refine ⟨contMDiffAt_id,
        (contMDiffAt_const (x := x) (c := indefR12Bilin)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x₁ ↦ ?_)⟩
      ext u v
      rw [inCoordinates_apply_eq₂ (F₁ := V12) (F₂ := V12) (F₃ := ℝ)
        (E₁ := fun y : V12 ↦ TangentSpace 𝓘(ℝ, V12) y)
        (E₂ := fun y : V12 ↦ TangentSpace 𝓘(ℝ, V12) y)
        (E₃ := Bundle.Trivial V12 ℝ) (x₀ := x) (x := x₁)
        (ϕ := indefR12Bilin) (by simp) (by simp) (by simp)]
      simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
        LinearMap.id_coe, id_eq]
      have hsymm : ∀ w : V12,
          (trivializationAt V12 (fun y : V12 ↦ TangentSpace 𝓘(ℝ, V12) y) x).symm x₁ w = w := by
        intro w
        have h1 := (trivializationAt V12 (fun y : V12 ↦ TangentSpace 𝓘(ℝ, V12) y) x).apply_mk_symm
          (by simp : x₁ ∈ (trivializationAt V12
            (fun y : V12 ↦ TangentSpace 𝓘(ℝ, V12) y) x).baseSet) w
        rw [trivializationAt_model_space_apply] at h1
        exact (Prod.mk.inj h1).2
      rw [hsymm u, hsymm v]
      rfl⟩
  symm _ := ⟨indefR12Bilin_symm⟩
  nondegenerate _ := indefR12Bilin_nondegenerate

@[simp] theorem indefR12Metric_apply (x : V12) (u v : TangentSpace 𝓘(ℝ, V12) x) :
    indefR12Metric x u v = indefR12Bilin (tangentV12ToV12 u) (tangentV12ToV12 v) := rfl

/-- Constant smooth almost complex structure `\bar{J}` on `V12`. -/
@[expose] def indefR12J : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, V12) V12 :=
  TauCeti.SmoothAlmostComplexStructure.const indefR12J₀ indefR12J₀_sq

@[simp] theorem indefR12J_toEndomorphism (x : V12) :
    indefR12J.toEndomorphism x = indefR12J₀ :=
  TauCeti.SmoothAlmostComplexStructure.const_toEndomorphism_apply indefR12J₀ indefR12J₀_sq x

/-- Flat Euclidean covariant derivative on `T(ℝ¹²₂)`. -/
@[expose] def indefR12Cov :
    CovariantDerivative 𝓘(ℝ, V12) V12 (fun x : V12 ↦ TangentSpace 𝓘(ℝ, V12) x) where
  toFun σ x := mvfderiv 𝓘(ℝ, V12) (fun y : V12 ↦ tangentV12ToV12 (σ y)) x
  isCovariantDerivativeOnUniv := {
    add := fun hσ hτ _ ↦ by
      simp only [mdifferentiableAt_section, trivializationAt_model_space_apply] at hσ hτ
      exact mvfderiv_add hσ hτ
    leibniz := fun hσ hg _ ↦ by
      simp only [mdifferentiableAt_section, trivializationAt_model_space_apply] at hσ
      exact mvfderiv_smul hg hσ }

/-- `(ℝ¹²₂, \bar{ρ}, \bar{J})` with the flat trivial connection is an indefinite Kaehler
manifold (`main.tex:491-492`). -/
theorem indefR12IsKaehler :
    PseudoRiemannian.IsIndefiniteKaehler indefR12Metric indefR12Cov indefR12J :=
  ⟨fun x u v ↦ by
    simp only [indefR12Metric_apply, indefR12J_toEndomorphism]
    exact indefR12Bilin_hermitian (tangentV12ToV12 u) (tangentV12ToV12 v),
   fun x X Y _ hY ↦ by
     simp only [mdifferentiableAt_section, trivializationAt_model_space_apply] at hY
     simp only [indefR12J_toEndomorphism]
     dsimp only [indefR12Cov]
     have hY' : DifferentiableAt ℝ (fun y : V12 ↦ tangentV12ToV12 (Y y)) x := hY.differentiableAt
     have hcomp : HasFDerivAt (fun y : V12 ↦ indefR12J₀ (tangentV12ToV12 (Y y)))
         (indefR12J₀.comp (fderiv ℝ (fun y : V12 ↦ tangentV12ToV12 (Y y)) x)) x :=
       indefR12J₀.hasFDerivAt.comp x hY'.hasFDerivAt
     have hm1 :
         mfderiv 𝓘(ℝ, V12) 𝓘(ℝ, V12)
             (fun y : V12 ↦ indefR12J₀ (tangentV12ToV12 (Y y))) x =
           indefR12J₀.comp (fderiv ℝ (fun y : V12 ↦ tangentV12ToV12 (Y y)) x) :=
       hcomp.hasMFDerivAt.mfderiv
     have hm2 :
         mfderiv 𝓘(ℝ, V12) 𝓘(ℝ, V12) (fun y : V12 ↦ tangentV12ToV12 (Y y)) x =
           fderiv ℝ (fun y : V12 ↦ tangentV12ToV12 (Y y)) x :=
       hY'.hasFDerivAt.hasMFDerivAt.mfderiv
     change (mfderiv 𝓘(ℝ, V12) 𝓘(ℝ, V12)
         (fun y : V12 ↦ indefR12J₀ (tangentV12ToV12 (Y y))) x) (X x) =
       indefR12J₀ ((mfderiv 𝓘(ℝ, V12) 𝓘(ℝ, V12)
         (fun y : V12 ↦ tangentV12ToV12 (Y y)) x) (X x))
     rw [hm1, hm2]
     rfl⟩

@[simp] theorem mfderiv_ex1LinearMap (x : V7) :
    mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1LinearMap x = ex1LinearMap :=
  ex1LinearMap.hasMFDerivAt.mfderiv

theorem ex1LinearMap_isImmersion :
    Manifold.IsImmersion 𝓘(ℝ, V7) 𝓘(ℝ, V12) ∞ ex1LinearMap :=
  ContinuousLinearMap.HasLeftInverse.isImmersion
    ⟨ex1LinearLeftInv, ex1LinearMap_leftInverse⟩

end Papers.arxiv_2210_04509
