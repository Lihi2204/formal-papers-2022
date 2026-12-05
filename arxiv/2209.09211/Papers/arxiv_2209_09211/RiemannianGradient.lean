module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Can Yaras, Peng Wang, Zhihui Zhu, Laura
   Balzano, Qing Qu, "Neural Collapse with Normalized Features: A Geometric Analysis over the
   Riemannian Manifold", arXiv:2209.09211 (v2), https://arxiv.org/abs/2209.09211. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09211.CrossEntropyCalculus
public import Papers.arxiv_2209_09211.Defs
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# UFM Product Tangent API, Riemannian Gradient, and Critical Points (`arXiv:2209.09211v2`)

This module establishes the smoothness of `ceManifoldObjective d K n τ` on
`UFMManifold d K n = OB(d, K) × OB(d, K * n)`, the product tangent-space matrix constructors and
extractors (`ufmTangentW`, `ufmTangentH`, `mkUFMTangent`), the extrinsic-to-intrinsic differential
and Riemannian gradient formulas, and the matrix characterization of Riemannian critical points. It
also exports documented manifold-coordinate bilinear calculus bridges used by the Hessian analysis.

## Main declarations

- `Papers.arxiv_2209_09211.contMDiff_ceManifoldObjective`: `C^r` smoothness of
  `ceManifoldObjective d K n τ` for every `r : ℕ∞ω`.
- `Papers.arxiv_2209_09211.ufmTangentW`, `Papers.arxiv_2209_09211.ufmTangentH`,
  `Papers.arxiv_2209_09211.mkUFMTangent`, `Papers.arxiv_2209_09211.ufmTangent_ext`,
  `Papers.arxiv_2209_09211.mkUFMTangent_eq_zero_iff`,
  `Papers.arxiv_2209_09211.mkUFMTangent_ne_zero_iff`: product tangent-space matrix extractors,
  constructors, and zero/extensionality characterizations on `UFMManifold d K n`.
- `Papers.arxiv_2209_09211.mvfderiv_ceManifoldObjective_apply`,
  `Papers.arxiv_2209_09211.ufmTangentW_mgradient_ceManifoldObjective`,
  `Papers.arxiv_2209_09211.ufmTangentH_mgradient_ceManifoldObjective`: directional derivative and
  Riemannian gradient formulas for `ceManifoldObjective d K n τ`.
- `Papers.arxiv_2209_09211.mem_criticalPoints_ceManifoldObjective_iff_mgradient_eq_zero`,
  `Papers.arxiv_2209_09211.mem_criticalPoints_ceManifoldObjective_iff_matrices`: Riemannian
  critical-point equivalences via vanishing gradient matrices.

## Source correspondence

- `Sections_revised_main/formulation.tex`, lines 66–81 (`\label{eq:rigrad W}`,
  `\label{eq:rigrad H}`): `ufmTangentW`, `ufmTangentH`, `mkUFMTangent`,
  `ufmTangentW_mgradient_ceManifoldObjective`, `ufmTangentH_mgradient_ceManifoldObjective`.
- `Sections_revised_main/appendix.tex`, lines 35–78 (`\label{subsec:Rie tools}`) and lines
  277–308 (`\label{grad:f}`, `\label{FONC:W}`, `\label{FONC:H}`):
  `mvfderiv_ceManifoldObjective_apply`,
  `mem_criticalPoints_ceManifoldObjective_iff_mgradient_eq_zero`,
  `mem_criticalPoints_ceManifoldObjective_iff_matrices`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_09211

open Bundle Manifold
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix TauCeti

/-- Helper constructing a bounded bilinear continuous map between finite-dimensional real normed
spaces from pointwise linearity proofs. -/
def toAmbientBilinCLM {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E₁ → E₂ → F)
    (hadd₁ : ∀ x₁ x₂ y, f (x₁ + x₂) y = f x₁ y + f x₂ y)
    (hsmul₁ : ∀ (c : ℝ) x y, f (c • x) y = c • f x y)
    (hadd₂ : ∀ x y₁ y₂, f x (y₁ + y₂) = f x y₁ + f x y₂)
    (hsmul₂ : ∀ (c : ℝ) x y, f x (c • y) = c • f x y) :
    E₁ →L[ℝ] E₂ →L[ℝ] F :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ LinearMap.toContinuousLinearMap
        { toFun := fun y ↦ f x y
          map_add' := hadd₂ x
          map_smul' := fun c y ↦ hsmul₂ c x y }
      map_add' := fun x₁ x₂ ↦ by ext y; exact hadd₁ x₁ x₂ y
      map_smul' := fun c x ↦ by ext y; exact hsmul₁ c x y }

@[simp]
theorem toAmbientBilinCLM_apply {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E₁ → E₂ → F)
    (hadd₁ : ∀ x₁ x₂ y, f (x₁ + x₂) y = f x₁ y + f x₂ y)
    (hsmul₁ : ∀ (c : ℝ) x y, f (c • x) y = c • f x y)
    (hadd₂ : ∀ x y₁ y₂, f x (y₁ + y₂) = f x y₁ + f x y₂)
    (hsmul₂ : ∀ (c : ℝ) x y, f x (c • y) = c • f x y)
    (x : E₁) (y : E₂) :
    toAmbientBilinCLM f hadd₁ hsmul₁ hadd₂ hsmul₂ x y = f x y := by
  simp [toAmbientBilinCLM]

/-- Continuous linear equivalence between the ambient Frobenius space
`WithLp 2 (Fin m → EuclideanSpace ℝ (Fin d))` and raw function arrays `Fin d → Fin m → ℝ`. -/
def ambientObliqueCLE (d m : ℕ) :
    WithLp 2 (Fin m → EuclideanSpace ℝ (Fin d)) ≃L[ℝ] (Fin d → Fin m → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun X r j ↦ X.ofLp j r
      invFun := fun Z ↦ WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun r ↦ Z r j
      left_inv := fun X ↦ by ext j r; rfl
      right_inv := fun Z ↦ rfl
      map_add' := fun X Y ↦ rfl
      map_smul' := fun c X ↦ rfl }

@[simp]
theorem ambientObliqueCLE_apply (d m : ℕ)
    (X : WithLp 2 (Fin m → EuclideanSpace ℝ (Fin d))) (r : Fin d) (j : Fin m) :
    ambientObliqueCLE d m X r j = X.ofLp j r := by
  rw [ambientObliqueCLE]; rfl

@[simp]
theorem ambientObliqueCLE_symm_apply (d m : ℕ) (Z : Fin d → Fin m → ℝ)
    (j : Fin m) (r : Fin d) :
    ((ambientObliqueCLE d m).symm Z).ofLp j r = Z r j := by
  rw [ambientObliqueCLE]; rfl

/-- Ambient coordinate array `Fin d → Fin m → ℝ` of `X : ObliqueSpace d m`. -/
def pointPi {d m : ℕ} (X : ObliqueSpace d m) : Fin d → Fin m → ℝ :=
  fun r j ↦ pointMatrix X r j

/-- Definitional unfolding of `pointPi`. -/
theorem pointPi_def {d m : ℕ} (X : ObliqueSpace d m) :
    pointPi X = fun r j ↦ pointMatrix X r j := by ext r j; rw [pointPi]

@[simp]
theorem pointPi_apply {d m : ℕ} (X : ObliqueSpace d m) (r : Fin d) (j : Fin m) :
    pointPi X r j = pointMatrix X r j := by rw [pointPi_def]

/-- Ambient coordinate array `Fin d → Fin m → ℝ` of a tangent vector `v` at `X`. -/
def tangentPi {d m : ℕ} {X : ObliqueSpace d m}
    (v : TangentSpace (obliqueSpaceModel d m) X) : Fin d → Fin m → ℝ :=
  fun r j ↦ tangentMatrix v r j

/-- Definitional unfolding of `tangentPi`. -/
theorem tangentPi_def {d m : ℕ} {X : ObliqueSpace d m}
    (v : TangentSpace (obliqueSpaceModel d m) X) :
    tangentPi v = fun r j ↦ tangentMatrix v r j := by ext r j; rw [tangentPi]

@[simp]
theorem tangentPi_apply {d m : ℕ} {X : ObliqueSpace d m}
    (v : TangentSpace (obliqueSpaceModel d m) X) (r : Fin d) (j : Fin m) :
    tangentPi v r j = tangentMatrix v r j := by rw [tangentPi_def]

/-- Chain-rule product formula for `mvfderiv` of a composition with a continuous bilinear map. -/
theorem mvfderiv_ambient_bilin_comp
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {g₁ : M → E₁} {g₂ : M → E₂} {x : M}
    (hg₁ : MDifferentiableAt IM 𝓘(ℝ, E₁) g₁ x)
    (hg₂ : MDifferentiableAt IM 𝓘(ℝ, E₂) g₂ x) (v : TangentSpace IM x) :
    mvfderiv IM (fun y ↦ B (g₁ y) (g₂ y)) x v =
      B (g₁ x) (mvfderiv IM g₂ x v) + B (mvfderiv IM g₁ x v) (g₂ x) := by
  let inl := ContinuousLinearMap.inl ℝ E₁ E₂
  let inr := ContinuousLinearMap.inr ℝ E₁ E₂
  have hpair_eq : (fun y ↦ (g₁ y, g₂ y)) = (⇑inl ∘ g₁) + (⇑inr ∘ g₂) := by
    funext y; simp [inl, inr]
  have hpair_md : MDifferentiableAt IM 𝓘(ℝ, E₁ × E₂) (fun y ↦ (g₁ y, g₂ y)) x := by
    rw [hpair_eq]
    exact (inl.mdifferentiableAt.comp x hg₁).add (inr.mdifferentiableAt.comp x hg₂)
  have hmv_pair :
      mvfderiv IM (fun y ↦ (g₁ y, g₂ y)) x v = (mvfderiv IM g₁ x v, mvfderiv IM g₂ x v) := by
    rw [hpair_eq, mvfderiv_add (inl.mdifferentiableAt.comp x hg₁)
      (inr.mdifferentiableAt.comp x hg₂), add_apply,
      inl.mvfderiv_comp_apply hg₁ v, inr.mvfderiv_comp_apply hg₂ v]
    have h1 : (inl (mvfderiv IM g₁ x v) + inr (mvfderiv IM g₂ x v)).1 = mvfderiv IM g₁ x v := by
      change mvfderiv IM g₁ x v + 0 = _; exact add_zero _
    have h2 : (inl (mvfderiv IM g₁ x v) + inr (mvfderiv IM g₂ x v)).2 = mvfderiv IM g₂ x v := by
      change 0 + mvfderiv IM g₂ x v = _; exact zero_add _
    exact Prod.ext h1 h2
  have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (g := fun y ↦ (g₁ y, g₂ y)) (φ := fun z : E₁ × E₂ ↦ B z.1 z.2)
    (B.isBoundedBilinearMap.differentiableAt (g₁ x, g₂ x)) hpair_md v
  rw [show (fun y ↦ B (g₁ y) (g₂ y)) = (fun z : E₁ × E₂ ↦ B z.1 z.2) ∘ (fun y ↦ (g₁ y, g₂ y))
      from rfl, hcomp, (B.isBoundedBilinearMap.hasFDerivAt (g₁ x, g₂ x)).fderiv, hmv_pair]
  rfl

/-- Smoothness of `pointPi` on `ObliqueSpace d m`. -/
theorem contMDiff_pointPi (d m : ℕ) {r : ℕ∞ω} :
    ContMDiff (obliqueSpaceModel d m) 𝓘(ℝ, Fin d → Fin m → ℝ) r
      (pointPi (d := d) (m := m)) := by
  have hrew : (pointPi (d := d) (m := m)) =
      ((ambientObliqueCLE d m).toContinuousLinearMap :
          WithLp 2 (Fin m → EuclideanSpace ℝ (Fin d)) → Fin d → Fin m → ℝ) ∘
        ((↑) : ObliqueSpace d m → WithLp 2 (Fin m → EuclideanSpace ℝ (Fin d))) := by
    funext X r j; rw [pointPi, pointMatrix_apply]; rfl
  rw [hrew]
  exact (ambientObliqueCLE d m).toContinuousLinearMap.contDiff.contMDiff.comp
    (Optimization.contMDiff_coe_obliqueManifold (EuclideanSpace ℝ (Fin d)) (Fin m))

/-- Manifold differential of `pointPi` on `ObliqueSpace d m`. -/
theorem mvfderiv_pointPi_apply {d m : ℕ} (X : ObliqueSpace d m)
    (v : TangentSpace (obliqueSpaceModel d m) X) :
    mvfderiv (obliqueSpaceModel d m) (pointPi (d := d) (m := m)) X v = tangentPi v := by
  have hrew : (pointPi (d := d) (m := m)) =
      ((ambientObliqueCLE d m).toContinuousLinearMap :
          WithLp 2 (Fin m → EuclideanSpace ℝ (Fin d)) → Fin d → Fin m → ℝ) ∘
        ((↑) : ObliqueSpace d m → WithLp 2 (Fin m → EuclideanSpace ℝ (Fin d))) := by
    funext Y r j; rw [pointPi, pointMatrix_apply]; rfl
  have hι : MDifferentiableAt (obliqueSpaceModel d m)
      𝓘(ℝ, WithLp 2 (Fin m → EuclideanSpace ℝ (Fin d)))
      ((↑) : ObliqueSpace d m → WithLp 2 (Fin m → EuclideanSpace ℝ (Fin d))) X :=
    (Optimization.contMDiff_coe_obliqueManifold (EuclideanSpace ℝ (Fin d)) (Fin m)
      (r := 1) X).mdifferentiableAt one_ne_zero
  rw [hrew, (ambientObliqueCLE d m).toContinuousLinearMap.mvfderiv_comp_apply hι v]
  ext r j
  change (mvfderiv (obliqueSpaceModel d m)
      ((↑) : ObliqueSpace d m → WithLp 2 (Fin m → EuclideanSpace ℝ (Fin d))) X v).ofLp j r =
    tangentPi v r j
  rw [tangentPi, tangentMatrix_def, Matrix.ofObliqueAmbient_apply]

/-- Smoothness of the classifier factor `q ↦ pointPi q.1` on `UFMManifold d K n`. -/
theorem contMDiff_ufm_pointPi_fst (d K n : ℕ) {r : ℕ∞ω} :
    ContMDiff (ufmModel d K n) 𝓘(ℝ, Fin d → Fin K → ℝ) r
      (fun q : UFMManifold d K n ↦ pointPi q.1) :=
  (contMDiff_pointPi d K).comp contMDiff_fst

/-- Smoothness of the feature factor `q ↦ pointPi q.2` on `UFMManifold d K n`. -/
theorem contMDiff_ufm_pointPi_snd (d K n : ℕ) {r : ℕ∞ω} :
    ContMDiff (ufmModel d K n) 𝓘(ℝ, Fin d → Fin (K * n) → ℝ) r
      (fun q : UFMManifold d K n ↦ pointPi q.2) :=
  (contMDiff_pointPi d (K * n)).comp contMDiff_snd

/-- Differentiability of `q ↦ pointPi q.1` at any `p : UFMManifold d K n`. -/
theorem mdifferentiableAt_ufm_pointPi_fst {d K n : ℕ} (p : UFMManifold d K n) :
    MDifferentiableAt (ufmModel d K n) 𝓘(ℝ, Fin d → Fin K → ℝ)
      (fun q : UFMManifold d K n ↦ pointPi q.1) p :=
  (contMDiff_ufm_pointPi_fst d K n (r := 1) p).mdifferentiableAt one_ne_zero

/-- Differentiability of `q ↦ pointPi q.2` at any `p : UFMManifold d K n`. -/
theorem mdifferentiableAt_ufm_pointPi_snd {d K n : ℕ} (p : UFMManifold d K n) :
    MDifferentiableAt (ufmModel d K n) 𝓘(ℝ, Fin d → Fin (K * n) → ℝ)
      (fun q : UFMManifold d K n ↦ pointPi q.2) p :=
  (contMDiff_ufm_pointPi_snd d K n (r := 1) p).mdifferentiableAt one_ne_zero

/-- Bilinear map `(W, H) ↦ τ (Wᵀ H)` expressed on function arrays `Fin d → Fin K → ℝ` and
`Fin d → Fin (K * n) → ℝ`. -/
def logitPairPiBilin (d K n : ℕ) (τ : ℝ) :
    (Fin d → Fin K → ℝ) →L[ℝ] (Fin d → Fin (K * n) → ℝ) →L[ℝ] (Fin K → Fin (K * n) → ℝ) :=
  toAmbientBilinCLM (fun W H ℓ idx ↦ τ * ∑ r : Fin d, W r ℓ * H r idx)
    (fun W₁ W₂ H ↦ by ext ℓ idx; simp [add_mul, Finset.sum_add_distrib, mul_add])
    (fun c W H ↦ by ext ℓ idx; simp [mul_assoc, ← Finset.mul_sum, mul_left_comm])
    (fun W H₁ H₂ ↦ by ext ℓ idx; simp [mul_add, Finset.sum_add_distrib])
    (fun c W H ↦ by ext ℓ idx; simp [← Finset.mul_sum, mul_left_comm])

@[simp]
theorem logitPairPiBilin_apply {d K n : ℕ} (τ : ℝ)
    (W : Fin d → Fin K → ℝ) (H : Fin d → Fin (K * n) → ℝ) (ℓ : Fin K) (idx : Fin (K * n)) :
    logitPairPiBilin d K n τ W H ℓ idx = τ * ∑ r : Fin d, W r ℓ * H r idx := by
  simp [logitPairPiBilin]

/-- Evaluation of `logitPairPiBilin` on `pointPi` yields `τ • (Wᵀ * H)`. -/
theorem matrix_of_logitPairPiBilin_pointPi {d K n : ℕ} (τ : ℝ)
    (W : ObliqueSpace d K) (H : ObliqueSpace d (K * n)) :
    Matrix.of (logitPairPiBilin d K n τ (pointPi W) (pointPi H)) =
      τ • ((pointMatrix W)ᵀ * pointMatrix H) := by
  ext ℓ idx; simp [pointPi, Matrix.mul_apply]

/-- The Riemannian cross-entropy objective `ceManifoldObjective d K n τ` is `C^r` smooth on
`UFMManifold d K n` for every `r : ℕ∞ω` (in particular `r = ∞` and `r = 2`). -/
theorem contMDiff_ceManifoldObjective {d K n : ℕ} {τ : ℝ} {r : ℕ∞ω} :
    ContMDiff (ufmModel d K n) 𝓘(ℝ) r (ceManifoldObjective d K n τ) := by
  have hM : ContMDiff (ufmModel d K n) 𝓘(ℝ, Fin K → Fin (K * n) → ℝ) r
      (fun p : UFMManifold d K n ↦ logitPairPiBilin d K n τ (pointPi p.1) (pointPi p.2)) :=
    (logitPairPiBilin d K n τ).isBoundedBilinearMap.contDiff.contMDiff.comp
      ((contMDiff_ufm_pointPi_fst d K n).prodMk_space (contMDiff_ufm_pointPi_snd d K n))
  have hrew : ceManifoldObjective d K n τ = logitObjectivePi K n ∘
      fun p : UFMManifold d K n ↦ logitPairPiBilin d K n τ (pointPi p.1) (pointPi p.2) := by
    funext p
    rw [Function.comp_apply, ceManifoldObjective_def, ceAmbientObjective_def, logitObjectivePi_def,
      matrix_of_logitPairPiBilin_pointPi]
  rw [hrew]
  exact (contDiff_logitObjectivePi K n).contMDiff.comp hM

/-- Classifier-factor tangent matrix `Δ_W ∈ ℝ^{d × K}` of a product tangent vector
`Δ : TangentSpace (ufmModel d K n) p`. -/
def ufmTangentW {d K n : ℕ} {p : UFMManifold d K n}
    (Δ : TangentSpace (ufmModel d K n) p) : Matrix (Fin d) (Fin K) ℝ :=
  tangentMatrix (TauCeti.Manifold.tangentSpaceProdEquiv p Δ).1

/-- Definitional unfolding of `ufmTangentW`. -/
theorem ufmTangentW_def {d K n : ℕ} {p : UFMManifold d K n}
    (Δ : TangentSpace (ufmModel d K n) p) :
    ufmTangentW Δ = tangentMatrix (TauCeti.Manifold.tangentSpaceProdEquiv p Δ).1 := by
  rw [ufmTangentW]

/-- Feature-factor tangent matrix `Δ_H ∈ ℝ^{d × (K * n)}` of a product tangent vector
`Δ : TangentSpace (ufmModel d K n) p`. -/
def ufmTangentH {d K n : ℕ} {p : UFMManifold d K n}
    (Δ : TangentSpace (ufmModel d K n) p) : Matrix (Fin d) (Fin (K * n)) ℝ :=
  tangentMatrix (TauCeti.Manifold.tangentSpaceProdEquiv p Δ).2

/-- Definitional unfolding of `ufmTangentH`. -/
theorem ufmTangentH_def {d K n : ℕ} {p : UFMManifold d K n}
    (Δ : TangentSpace (ufmModel d K n) p) :
    ufmTangentH Δ = tangentMatrix (TauCeti.Manifold.tangentSpaceProdEquiv p Δ).2 := by
  rw [ufmTangentH]

/-- Constructs an intrinsic product tangent vector in `TangentSpace (ufmModel d K n) p` from pair
matrices `(ΔW, ΔH)` satisfying the oblique tangent conditions at `p.1` and `p.2`. -/
def mkUFMTangent {d K n : ℕ} (p : UFMManifold d K n) (ΔW : Matrix (Fin d) (Fin K) ℝ)
    (ΔH : Matrix (Fin d) (Fin (K * n)) ℝ)
    (hW : IsObliqueTangentMatrix (pointMatrix p.1) ΔW)
    (hH : IsObliqueTangentMatrix (pointMatrix p.2) ΔH) :
    TangentSpace (ufmModel d K n) p :=
  (TauCeti.Manifold.tangentSpaceProdEquiv p).symm
    (mkObliqueTangent p.1 ΔW hW, mkObliqueTangent p.2 ΔH hH)

/-- Definitional unfolding of `mkUFMTangent`. -/
theorem mkUFMTangent_def {d K n : ℕ} (p : UFMManifold d K n) (ΔW : Matrix (Fin d) (Fin K) ℝ)
    (ΔH : Matrix (Fin d) (Fin (K * n)) ℝ)
    (hW : IsObliqueTangentMatrix (pointMatrix p.1) ΔW)
    (hH : IsObliqueTangentMatrix (pointMatrix p.2) ΔH) :
    mkUFMTangent p ΔW ΔH hW hH =
      (TauCeti.Manifold.tangentSpaceProdEquiv p).symm
        (mkObliqueTangent p.1 ΔW hW, mkObliqueTangent p.2 ΔH hH) := by rw [mkUFMTangent]

@[simp]
theorem ufmTangentW_mkUFMTangent {d K n : ℕ} (p : UFMManifold d K n)
    (ΔW : Matrix (Fin d) (Fin K) ℝ) (ΔH : Matrix (Fin d) (Fin (K * n)) ℝ)
    (hW : IsObliqueTangentMatrix (pointMatrix p.1) ΔW)
    (hH : IsObliqueTangentMatrix (pointMatrix p.2) ΔH) :
    ufmTangentW (mkUFMTangent p ΔW ΔH hW hH) = ΔW := by
  rw [ufmTangentW, mkUFMTangent, ContinuousLinearEquiv.apply_symm_apply,
    tangentMatrix_mkObliqueTangent]

@[simp]
theorem ufmTangentH_mkUFMTangent {d K n : ℕ} (p : UFMManifold d K n)
    (ΔW : Matrix (Fin d) (Fin K) ℝ) (ΔH : Matrix (Fin d) (Fin (K * n)) ℝ)
    (hW : IsObliqueTangentMatrix (pointMatrix p.1) ΔW)
    (hH : IsObliqueTangentMatrix (pointMatrix p.2) ΔH) :
    ufmTangentH (mkUFMTangent p ΔW ΔH hW hH) = ΔH := by
  rw [ufmTangentH, mkUFMTangent, ContinuousLinearEquiv.apply_symm_apply,
    tangentMatrix_mkObliqueTangent]

@[simp]
theorem ufmTangentW_zero {d K n : ℕ} (p : UFMManifold d K n) :
    ufmTangentW (0 : TangentSpace (ufmModel d K n) p) = 0 := by
  rw [ufmTangentW, map_zero, Prod.fst_zero, tangentMatrix_zero]

@[simp]
theorem ufmTangentH_zero {d K n : ℕ} (p : UFMManifold d K n) :
    ufmTangentH (0 : TangentSpace (ufmModel d K n) p) = 0 := by
  rw [ufmTangentH, map_zero, Prod.snd_zero, tangentMatrix_zero]

/-- The classifier tangent matrix `ufmTangentW Δ` satisfies `IsObliqueTangentMatrix` at `p.1`. -/
theorem ufmTangentW_isObliqueTangentMatrix {d K n : ℕ} {p : UFMManifold d K n}
    (Δ : TangentSpace (ufmModel d K n) p) :
    IsObliqueTangentMatrix (pointMatrix p.1) (ufmTangentW Δ) :=
  tangentMatrix_isObliqueTangentMatrix _

/-- The feature tangent matrix `ufmTangentH Δ` satisfies `IsObliqueTangentMatrix` at `p.2`. -/
theorem ufmTangentH_isObliqueTangentMatrix {d K n : ℕ} {p : UFMManifold d K n}
    (Δ : TangentSpace (ufmModel d K n) p) :
    IsObliqueTangentMatrix (pointMatrix p.2) (ufmTangentH Δ) :=
  tangentMatrix_isObliqueTangentMatrix _

/-- Extensionality of product tangent vectors on `UFMManifold d K n` via `ufmTangentW` and
`ufmTangentH`. -/
theorem ufmTangent_ext {d K n : ℕ} {p : UFMManifold d K n}
    {Δ Δ' : TangentSpace (ufmModel d K n) p}
    (hW : ufmTangentW Δ = ufmTangentW Δ') (hH : ufmTangentH Δ = ufmTangentH Δ') :
    Δ = Δ' := by
  apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
  exact Prod.ext (tangentMatrix_injective p.1 hW) (tangentMatrix_injective p.2 hH)

@[simp]
theorem mkUFMTangent_eq_zero_iff {d K n : ℕ} (p : UFMManifold d K n)
    (ΔW : Matrix (Fin d) (Fin K) ℝ) (ΔH : Matrix (Fin d) (Fin (K * n)) ℝ)
    (hW : IsObliqueTangentMatrix (pointMatrix p.1) ΔW)
    (hH : IsObliqueTangentMatrix (pointMatrix p.2) ΔH) :
    mkUFMTangent p ΔW ΔH hW hH = 0 ↔ ΔW = 0 ∧ ΔH = 0 := by
  refine ⟨fun h ↦ ⟨by simpa using congrArg ufmTangentW h, by simpa using congrArg ufmTangentH h⟩,
    fun ⟨hW0, hH0⟩ ↦ ufmTangent_ext (by simp [hW0]) (by simp [hH0])⟩

/-- A constructed product tangent vector `mkUFMTangent p ΔW ΔH hW hH` is nonzero if and only if
`ΔW ≠ 0` or `ΔH ≠ 0`. -/
theorem mkUFMTangent_ne_zero_iff {d K n : ℕ} (p : UFMManifold d K n)
    (ΔW : Matrix (Fin d) (Fin K) ℝ) (ΔH : Matrix (Fin d) (Fin (K * n)) ℝ)
    (hW : IsObliqueTangentMatrix (pointMatrix p.1) ΔW)
    (hH : IsObliqueTangentMatrix (pointMatrix p.2) ΔH) :
    mkUFMTangent p ΔW ΔH hW hH ≠ 0 ↔ ΔW ≠ 0 ∨ ΔH ≠ 0 := by
  rw [ne_eq, mkUFMTangent_eq_zero_iff, not_and_or]

/-- Manifold differential of the classifier coordinate array `q ↦ pointPi q.1`. -/
theorem mvfderiv_ufm_pointPi_fst {d K n : ℕ} (p : UFMManifold d K n)
    (Δ : TangentSpace (ufmModel d K n) p) :
    mvfderiv (ufmModel d K n) (fun q : UFMManifold d K n ↦ pointPi q.1) p Δ =
      fun r k ↦ ufmTangentW Δ r k := by
  have h1 : mvfderiv ((obliqueSpaceModel d K).prod (obliqueSpaceModel d (K * n)))
      (pointPi ∘ Prod.fst) p Δ = mvfderiv (obliqueSpaceModel d K) pointPi p.1 Δ.1 :=
    TauCeti.mvfderiv_comp_fst_apply pointPi p Δ
  have h2 : mvfderiv (obliqueSpaceModel d K) pointPi p.1 Δ.1 = tangentPi Δ.1 :=
    mvfderiv_pointPi_apply p.1 Δ.1
  change mvfderiv ((obliqueSpaceModel d K).prod (obliqueSpaceModel d (K * n)))
    (pointPi ∘ Prod.fst) p Δ = _
  rw [h1, h2, ufmTangentW_def, TauCeti.Manifold.tangentSpaceProdEquiv_apply]
  rfl

/-- Manifold differential of the feature coordinate array `q ↦ pointPi q.2`. -/
theorem mvfderiv_ufm_pointPi_snd {d K n : ℕ} (p : UFMManifold d K n)
    (Δ : TangentSpace (ufmModel d K n) p) :
    mvfderiv (ufmModel d K n) (fun q : UFMManifold d K n ↦ pointPi q.2) p Δ =
      fun r idx ↦ ufmTangentH Δ r idx := by
  have h1 : mvfderiv ((obliqueSpaceModel d K).prod (obliqueSpaceModel d (K * n)))
      (pointPi ∘ Prod.snd) p Δ = mvfderiv (obliqueSpaceModel d (K * n)) pointPi p.2 Δ.2 :=
    TauCeti.mvfderiv_comp_snd_apply pointPi p Δ
  have h2 : mvfderiv (obliqueSpaceModel d (K * n)) pointPi p.2 Δ.2 = tangentPi Δ.2 :=
    mvfderiv_pointPi_apply p.2 Δ.2
  change mvfderiv ((obliqueSpaceModel d K).prod (obliqueSpaceModel d (K * n)))
    (pointPi ∘ Prod.snd) p Δ = _
  rw [h1, h2, ufmTangentH_def, TauCeti.Manifold.tangentSpaceProdEquiv_apply]
  rfl

/-! ### Height Vector Fields, Riemannian Gradient, and Critical Points -/

/-- Height vector field `mgradient (Y ↦ ⟨Z, Y⟩)` on `ObliqueSpace d m` generated by ambient matrix
`Z : Matrix (Fin d) (Fin m) ℝ`. -/
def heightField {d m : ℕ} (Z : Matrix (Fin d) (Fin m) ℝ) (X : ObliqueSpace d m) :
    TangentSpace (obliqueSpaceModel d m) X :=
  TauCeti.Manifold.mgradient (obliqueSpaceModel d m)
    (fun Y : ObliqueSpace d m ↦ ⟪Matrix.toObliqueAmbient Z, Y.1⟫_ℝ) X

/-- Definitional unfolding of `heightField`. -/
theorem heightField_def {d m : ℕ} (Z : Matrix (Fin d) (Fin m) ℝ) (X : ObliqueSpace d m) :
    heightField Z X =
      TauCeti.Manifold.mgradient (obliqueSpaceModel d m)
        (fun Y : ObliqueSpace d m ↦ ⟪Matrix.toObliqueAmbient Z, Y.1⟫_ℝ) X := by
  rw [heightField]

/-- Inner product of `heightField Z X` with any tangent vector `v` equals
`(Zᵀ * tangentMatrix v).trace`. -/
theorem inner_heightField {d m : ℕ} (Z : Matrix (Fin d) (Fin m) ℝ) (X : ObliqueSpace d m)
    (v : TangentSpace (obliqueSpaceModel d m) X) :
    ⟪heightField Z X, v⟫_ℝ = (Zᵀ * tangentMatrix v).trace := by
  rw [heightField, TauCeti.Manifold.inner_mgradient,
    Optimization.mvfderiv_inner_coe_obliqueManifold, ← toObliqueAmbient_tangentMatrix,
    Matrix.inner_toObliqueAmbient]

/-- Matrix representation of `heightField Z X`: orthogonal tangent projection
`Z - X ddiag(Xᵀ Z)`. -/
theorem tangentMatrix_heightField {d m : ℕ} (Z : Matrix (Fin d) (Fin m) ℝ)
    (X : ObliqueSpace d m) :
    tangentMatrix (heightField Z X) =
      Z - pointMatrix X * Matrix.ddiag ((pointMatrix X)ᵀ * Z) := by
  rw [tangentMatrix_def, heightField,
    Optimization.mvfderiv_coe_mgradient_inner_coe_obliqueManifold,
    Matrix.ofObliqueAmbient_obliqueTangentProj, ← pointMatrix_def]

/-- Evaluating `heightField` on `tangentMatrix v` recovers `v`. -/
theorem heightField_tangentMatrix {d m : ℕ} (X : ObliqueSpace d m)
    (v : TangentSpace (obliqueSpaceModel d m) X) :
    heightField (tangentMatrix v) X = v := by
  apply tangentMatrix_injective X
  have hv0 : ((pointMatrix X)ᵀ * tangentMatrix v).diag = 0 := by
    rw [← isObliqueTangentMatrix_def]; exact tangentMatrix_isObliqueTangentMatrix v
  simp [tangentMatrix_heightField, Matrix.ddiag_def, hv0]

/-- Smoothness (`MDifferentiableAt`) of `heightField Z` as a section of `TangentBundle`. -/
theorem mdifferentiableAt_heightField {d m : ℕ} (Z : Matrix (Fin d) (Fin m) ℝ)
    (X : ObliqueSpace d m) :
    MDifferentiableAt (obliqueSpaceModel d m) (obliqueSpaceModel d m).tangent
      (fun Y ↦ (⟨Y, heightField Z Y⟩ : TangentBundle (obliqueSpaceModel d m)
        (ObliqueSpace d m))) X := by
  have hh : ContMDiff (obliqueSpaceModel d m) 𝓘(ℝ) ∞
      (fun Y : ObliqueSpace d m ↦ ⟪Matrix.toObliqueAmbient Z, Y.1⟫_ℝ) :=
    (innerSL ℝ (Matrix.toObliqueAmbient Z)).contDiff.contMDiff.comp
      (Optimization.contMDiff_coe_obliqueManifold (EuclideanSpace ℝ (Fin d)) (Fin m))
  exact (TauCeti.Manifold.contMDiff_mgradient (n := ∞) (by simpa using hh) X).mdifferentiableAt
    (by simp)

/-- Trace chain-rule identity `⟨G, τ(Wᵀ ΔH + ΔWᵀ H)⟩ = τ ⟨H Gᵀ, ΔW⟩ + τ ⟨W G, ΔH⟩`. -/
theorem trace_logit_chain {d K m : ℕ} (τ : ℝ) (W ΔW : Matrix (Fin d) (Fin K) ℝ)
    (H ΔH : Matrix (Fin d) (Fin m) ℝ) (G : Matrix (Fin K) (Fin m) ℝ) :
    (Gᵀ * (τ • (Wᵀ * ΔH + ΔWᵀ * H))).trace =
      τ * ((H * Gᵀ)ᵀ * ΔW).trace + τ * ((W * G)ᵀ * ΔH).trace := by
  have h1 : (Gᵀ * (ΔWᵀ * H)).trace = ((H * Gᵀ)ᵀ * ΔW).trace := by
    calc
      (Gᵀ * (ΔWᵀ * H)).trace = ((Gᵀ * ΔWᵀ) * H).trace := by rw [Matrix.mul_assoc]
      _ = (H * (Gᵀ * ΔWᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = ((H * Gᵀ) * ΔWᵀ).trace := by rw [Matrix.mul_assoc]
      _ = (((H * Gᵀ) * ΔWᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (ΔW * (H * Gᵀ)ᵀ).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = ((H * Gᵀ)ᵀ * ΔW).trace := Matrix.trace_mul_comm _ _
  have h2 : (Gᵀ * (Wᵀ * ΔH)).trace = ((W * G)ᵀ * ΔH).trace := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc]
  simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, h1,
    h2]
  ring

/-- Directional derivative of `ceManifoldObjective d K n τ` on `UFMManifold d K n`. -/
theorem mvfderiv_ceManifoldObjective_apply {d K n : ℕ} (τ : ℝ) (p : UFMManifold d K n)
    (Δ : TangentSpace (ufmModel d K n) p) :
    mvfderiv (ufmModel d K n) (ceManifoldObjective d K n τ) p Δ =
      τ * (((pointMatrix p.2 * (logitGradMatrix K n
            (τ • ((pointMatrix p.1)ᵀ * pointMatrix p.2)))ᵀ)ᵀ * ufmTangentW Δ).trace) +
        τ * (((pointMatrix p.1 * logitGradMatrix K n
            (τ • ((pointMatrix p.1)ᵀ * pointMatrix p.2)))ᵀ * ufmTangentH Δ).trace) := by
  let Mmap : UFMManifold d K n → (Fin K → Fin (K * n) → ℝ) :=
    fun q ↦ logitPairPiBilin d K n τ (pointPi q.1) (pointPi q.2)
  have hM : MDifferentiableAt (ufmModel d K n) 𝓘(ℝ, Fin K → Fin (K * n) → ℝ) Mmap p :=
    (((logitPairPiBilin d K n τ).isBoundedBilinearMap.contDiff.contMDiff.comp
      ((contMDiff_ufm_pointPi_fst d K n (r := 1)).prodMk_space
        (contMDiff_ufm_pointPi_snd d K n (r := 1)))) p).mdifferentiableAt one_ne_zero
  have hrew : ceManifoldObjective d K n τ = logitObjectivePi K n ∘ Mmap := by
    funext q
    rw [Function.comp_apply, ceManifoldObjective_def, ceAmbientObjective_def, logitObjectivePi_def,
      matrix_of_logitPairPiBilin_pointPi]
  have hmvM : mvfderiv (ufmModel d K n) Mmap p Δ =
      fun ℓ idx ↦ (τ • ((pointMatrix p.1)ᵀ * ufmTangentH Δ +
        (ufmTangentW Δ)ᵀ * pointMatrix p.2)) ℓ idx := by
    have hm := mvfderiv_ambient_bilin_comp (logitPairPiBilin d K n τ)
      (mdifferentiableAt_ufm_pointPi_fst p) (mdifferentiableAt_ufm_pointPi_snd p) Δ
    rw [mvfderiv_ufm_pointPi_fst, mvfderiv_ufm_pointPi_snd] at hm
    exact hm.trans (by
      ext ℓ idx
      simp [pointPi, Matrix.mul_apply, mul_add])
  have hMp : Matrix.of (Mmap p) = τ • ((pointMatrix p.1)ᵀ * pointMatrix p.2) :=
    matrix_of_logitPairPiBilin_pointPi τ p.1 p.2
  rw [hrew,
    TauCeti.mvfderiv_comp_apply_of_differentiableAt
      ((contDiff_logitObjectivePi K n (r := 1)).differentiable one_ne_zero (Mmap p)) hM Δ,
    hmvM, fderiv_logitObjectivePi_apply, hMp]
  exact trace_logit_chain τ (pointMatrix p.1) (ufmTangentW Δ) (pointMatrix p.2) (ufmTangentH Δ) _

private theorem mgradient_ceManifoldObjective_eq_prodVectorField (d K n : ℕ) (τ : ℝ)
    (p : UFMManifold d K n) :
    let W := pointMatrix p.1
    let H := pointMatrix p.2
    let G := logitGradMatrix K n (τ • (Wᵀ * H))
    TauCeti.Manifold.mgradient (ufmModel d K n) (ceManifoldObjective d K n τ) p =
      TauCeti.Manifold.prodVectorField
        (heightField (τ • (H * Gᵀ))) (heightField (τ • (W * G))) p := by
  intro W H G
  refine (TauCeti.Manifold.eq_mgradient_iff.2 fun Δ ↦ ?_).symm
  rw [TauCeti.Manifold.inner_tangentSpace_prod,
    TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
    inner_heightField, inner_heightField, ← ufmTangentW_def, ← ufmTangentH_def,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    mvfderiv_ceManifoldObjective_apply]

/-- Classifier-factor Riemannian gradient formula on `UFMManifold d K n`:
`grad_W f(W, H) = τ (H Gᵀ - W ddiag(Wᵀ H Gᵀ))` with `G = logitGradMatrix K n (τ • (Wᵀ * H))`. -/
theorem ufmTangentW_mgradient_ceManifoldObjective (d K n : ℕ) (τ : ℝ) (p : UFMManifold d K n) :
    ufmTangentW (TauCeti.Manifold.mgradient (ufmModel d K n) (ceManifoldObjective d K n τ) p) =
      τ • (pointMatrix p.2 *
          (logitGradMatrix K n (τ • ((pointMatrix p.1)ᵀ * pointMatrix p.2)))ᵀ -
        pointMatrix p.1 *
          Matrix.ddiag ((pointMatrix p.1)ᵀ * pointMatrix p.2 *
            (logitGradMatrix K n (τ • ((pointMatrix p.1)ᵀ * pointMatrix p.2)))ᵀ)) := by
  rw [mgradient_ceManifoldObjective_eq_prodVectorField d K n τ p, ufmTangentW_def,
    TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField, tangentMatrix_heightField]
  ext r k
  simp [Matrix.ddiag_def, Matrix.mul_assoc, mul_sub]

/-- Feature-factor Riemannian gradient formula on `UFMManifold d K n`:
`grad_H f(W, H) = τ (W G - H ddiag(Hᵀ W G))` with `G = logitGradMatrix K n (τ • (Wᵀ * H))`. -/
theorem ufmTangentH_mgradient_ceManifoldObjective (d K n : ℕ) (τ : ℝ) (p : UFMManifold d K n) :
    ufmTangentH (TauCeti.Manifold.mgradient (ufmModel d K n) (ceManifoldObjective d K n τ) p) =
      τ • (pointMatrix p.1 *
          logitGradMatrix K n (τ • ((pointMatrix p.1)ᵀ * pointMatrix p.2)) -
        pointMatrix p.2 *
          Matrix.ddiag ((pointMatrix p.2)ᵀ * pointMatrix p.1 *
            logitGradMatrix K n (τ • ((pointMatrix p.1)ᵀ * pointMatrix p.2)))) := by
  rw [mgradient_ceManifoldObjective_eq_prodVectorField d K n τ p, ufmTangentH_def,
    TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField, tangentMatrix_heightField]
  ext r idx
  simp [Matrix.ddiag_def, Matrix.mul_assoc, mul_sub]

/-- A point `p : UFMManifold d K n` belongs to `TauCeti.criticalPoints` of
`ceManifoldObjective d K n τ` if and only if its Riemannian gradient vanishes. -/
theorem mem_criticalPoints_ceManifoldObjective_iff_mgradient_eq_zero
    {d K n : ℕ} {τ : ℝ} {p : UFMManifold d K n} :
    p ∈ TauCeti.criticalPoints (ufmModel d K n) (ceManifoldObjective d K n τ) ↔
      TauCeti.Manifold.mgradient (ufmModel d K n) (ceManifoldObjective d K n τ) p = 0 := by
  rw [TauCeti.mem_criticalPoints, ← TauCeti.Manifold.mgradient_eq_zero_iff]

/-- Matrix characterization of critical points on `UFMManifold d K n`: both tangent matrix
components of the Riemannian gradient vanish. -/
theorem mem_criticalPoints_ceManifoldObjective_iff_matrices
    {d K n : ℕ} {τ : ℝ} {p : UFMManifold d K n} :
    p ∈ TauCeti.criticalPoints (ufmModel d K n) (ceManifoldObjective d K n τ) ↔
      ufmTangentW (TauCeti.Manifold.mgradient (ufmModel d K n) (ceManifoldObjective d K n τ) p) =
        0 ∧
      ufmTangentH (TauCeti.Manifold.mgradient (ufmModel d K n) (ceManifoldObjective d K n τ) p) =
        0 := by
  rw [mem_criticalPoints_ceManifoldObjective_iff_mgradient_eq_zero]
  exact ⟨fun h ↦ by simp [h],
    fun ⟨hW, hH⟩ ↦ ufmTangent_ext (by simpa using hW) (by simpa using hH)⟩

end Papers.arxiv_2209_09211

end
