module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, "Yamabe Solitons on Conformal
   Almost Contact Complex Riemannian Manifolds with Vertical Torse-Forming Vector Field",
   arXiv:2212.10982 (v1), https://arxiv.org/abs/2212.10982, DOI:
   https://doi.org/10.3390/axioms12010044. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10982.HypersurfaceExample

import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Coordinate Realization in `ℝ^{2n+1}` and Transformed `𝓕₁`-Structure

Formalization of the explicit `(2n+1)`-dimensional almost contact B-metric coordinate realization
and its contact conformal transformation in Section 4 (`\label{ExYS=Lee}`, `\label{exYS=dd}`,
`\label{ttbartt0=ex}`) of Manev (`arXiv:2212.10982v1`).

## Main declarations

- `exampleBMetricStructure`, `exampleBMetricStructure_halfDim`: explicit `(2n+1)`-dimensional
  almost contact B-metric structure on `exampleCoordDomain n` with warped metric
  `g = e^{-2 ℓ(t)} (∑ dx^i ⊗ dx^i - ∑ dx^{n+i} ⊗ dx^{n+i}) + dt ⊗ dt` (`ℓ(t) = -arctan(sinh t)`).
- `exampleBMetricStructure_covDerivPhi`: Gauss–Weingarten structure equation
  `(∇_U φ) V = -(1 / cosh t)(g(U, φ V) ξ + η(V) φ U)`.
- `exampleBMetricStructure_isF5_and_leeForms`: verification that `exampleBMetricStructure n` belongs
  to class `𝓕₅` (`IsF5` and `IsGMGBasicClass 4`) with Lee forms `θ = 0`,
  `θ^* = (2n / cosh t) η`, `ω = 0` (`\label{ExYS=Lee}`).
- `exampleBMetricStructure_isVerticalTorseForming`: verification that `ϑ = (cosh t) ξ` is a
  vertical torse-forming vector field (`f = 1`, `k = cosh t`, `γ = ((sinh t - 1) / cosh t) η`).
- `example_differential_identities`: `du ∘ φ = dv`, `du(ξ) = ℓ'`, `dv(ξ) = 0`, `dw = h' η`
  (`\label{exYS=dd}`).
- `example_accRTransform_leeForms_and_isF1`: transformed Lee forms `θ̄ = 4n du ∘ φ`,
  `θ̄^* = -4n dv ∘ φ`, `ω̄ = 0` (`\label{ttbartt0=ex}`) and membership in class `𝓕₁`.

## Source correspondence

- `main.tex` (`arXiv:2212.10982v1`, Section 4, lines 809–867).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2212_10982

open TauCeti.Manifold

section CoordinateStructure

/-- Linear endomorphism `φ₀(X, Y, τ) = (-Y, X, 0)` on `ExampleCoordSpace n`. -/
@[expose] def examplePhi0 (n : ℕ) : ExampleCoordSpace n →L[ℝ] ExampleCoordSpace n where
  toFun V := (-V.2.1, V.1, 0)
  map_add' U V := by ext <;> simp [add_comm]
  map_smul' r U := by ext <;> simp
  cont := (continuous_fst.comp continuous_snd).neg.prodMk
    (continuous_fst.prodMk continuous_const)

/-- Covector `η₀(X, Y, τ) = τ` on `ExampleCoordSpace n`. -/
@[expose] def exampleEta0 (n : ℕ) : ExampleCoordSpace n →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))

/-- Horizontal pseudo-Riemannian bilinear form `∑ dx^i ⊗ dx^i - ∑ dx^{n+i} ⊗ dx^{n+i}`. -/
@[expose] def exampleHorBilin (n : ℕ) :
    ExampleCoordSpace n →L[ℝ] ExampleCoordSpace n →L[ℝ] ℝ :=
  (∑ i : Fin n,
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))).smulRight
      ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)))) -
  (∑ i : Fin n,
    ((ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)))).smulRight
      ((ContinuousLinearMap.proj i).comp
        ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
          (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)))))

@[simp] lemma exampleHorBilin_apply (n : ℕ) (U V : ExampleCoordSpace n) :
    exampleHorBilin n U V =
      ∑ i : Fin n, U.1 i * V.1 i - ∑ i : Fin n, U.2.1 i * V.2.1 i := by
  simp [exampleHorBilin, sum_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]

/-- Vertical bilinear form `dt ⊗ dt` on `ExampleCoordSpace n`. -/
@[expose] def exampleEtaBilin (n : ℕ) :
    ExampleCoordSpace n →L[ℝ] ExampleCoordSpace n →L[ℝ] ℝ :=
  (exampleEta0 n).smulRight (exampleEta0 n)

private lemma exampleCoord_trivializationAt_snd (n : ℕ) (p y : exampleCoordDomain n)
    (v : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) y) :
    (trivializationAt (ExampleCoordSpace n)
        (TangentSpace 𝓘(ℝ, ExampleCoordSpace n)) p ⟨y, v⟩).2 = v := by
  simp only [TangentBundle.trivializationAt_apply, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, Set.range_id,
    fderivWithin_univ]
  have hev : (↑(chartAt (ExampleCoordSpace n) p) ∘
      ↑(chartAt (ExampleCoordSpace n) y).symm) =ᶠ[nhds ((chartAt (ExampleCoordSpace n) y) y)]
      id := by
    filter_upwards [(chartAt (ExampleCoordSpace n) y).open_target.mem_nhds
      ((chartAt (ExampleCoordSpace n) y).map_source (mem_chart_source _ y))] with z hz
    have hr := (chartAt (ExampleCoordSpace n) y).right_inv hz
    simpa [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def] using hr
  rw [hev.fderiv_eq, fderiv_id]
  rfl

private lemma exampleCoord_trivializationAt_continuousLinearMapAt (n : ℕ)
    (p y : exampleCoordDomain n)
    (v : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) y) :
    (trivializationAt (ExampleCoordSpace n)
        (TangentSpace 𝓘(ℝ, ExampleCoordSpace n)) p).continuousLinearMapAt ℝ y v = v := by
  let e := trivializationAt (ExampleCoordSpace n) (TangentSpace 𝓘(ℝ, ExampleCoordSpace n)) p
  have hy : y ∈ e.baseSet := by
    simp [e, TangentBundle.trivializationAt_baseSet, TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_def]
  rw [Trivialization.continuousLinearMapAt_apply, e.coe_linearMapAt_of_mem hy]
  exact exampleCoord_trivializationAt_snd n p y v

private lemma exampleCoord_trivializationAt_symmL (n : ℕ) (p y : exampleCoordDomain n)
    (v : ExampleCoordSpace n) :
    (trivializationAt (ExampleCoordSpace n)
        (TangentSpace 𝓘(ℝ, ExampleCoordSpace n)) p).symmL ℝ y v = v := by
  let e := trivializationAt (ExampleCoordSpace n) (TangentSpace 𝓘(ℝ, ExampleCoordSpace n)) p
  have hy : y ∈ e.baseSet := by
    simp [e, TangentBundle.trivializationAt_baseSet, TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_def]
  have h1 := e.continuousLinearMapAt_symmL (R := ℝ) hy v
  rwa [exampleCoord_trivializationAt_continuousLinearMapAt] at h1

private lemma exampleCoord_dual_trivializationAt_continuousLinearMapAt (n : ℕ)
    (p y : exampleCoordDomain n)
    (α : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) y →L[ℝ] ℝ) :
    (trivializationAt (ExampleCoordSpace n →L[ℝ] ℝ)
        (fun q : exampleCoordDomain n ↦
          TangentSpace 𝓘(ℝ, ExampleCoordSpace n) q →L[ℝ] ℝ) p).continuousLinearMapAt ℝ y α =
      α := by
  let e := trivializationAt (ExampleCoordSpace n →L[ℝ] ℝ)
    (fun q : exampleCoordDomain n ↦ TangentSpace 𝓘(ℝ, ExampleCoordSpace n) q →L[ℝ] ℝ) p
  have hy : y ∈ e.baseSet := by
    simp [e, TangentBundle.trivializationAt_baseSet, TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_def]
  rw [Trivialization.continuousLinearMapAt_apply, e.coe_linearMapAt_of_mem hy]
  refine ContinuousLinearMap.ext fun u ↦ ?_
  let eR := trivializationAt ℝ (fun _ : exampleCoordDomain n ↦ ℝ) p
  have hyR : y ∈ eR.baseSet := by simp [eR]
  simp only [e, eR, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply,
    eR.coe_linearMapAt_of_mem hyR, exampleCoord_trivializationAt_symmL]
  rfl

lemma contMDiff_exampleConstVF (n : ℕ) (U : ExampleCoordSpace n) :
    ContMDiff 𝓘(ℝ, ExampleCoordSpace n)
      (𝓘(ℝ, ExampleCoordSpace n).prod 𝓘(ℝ, ExampleCoordSpace n)) ∞
      (fun p : exampleCoordDomain n ↦
        TotalSpace.mk' (ExampleCoordSpace n)
          (E := TangentSpace 𝓘(ℝ, ExampleCoordSpace n)) p
          (U : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p)) := by
  intro p
  refine (contMDiffAt_section_iff (E := TangentSpace 𝓘(ℝ, ExampleCoordSpace n)) p).mpr ?_
  have heq : (fun y : exampleCoordDomain n ↦
      (trivializationAt (ExampleCoordSpace n)
        (TangentSpace 𝓘(ℝ, ExampleCoordSpace n)) p ⟨y, U⟩).2) = fun _ ↦ U :=
    funext fun y ↦ exampleCoord_trivializationAt_snd n p y U
  rw [heq]
  exact contMDiffAt_const

lemma contMDiff_exampleConstEndo (n : ℕ)
    (Φ : ExampleCoordSpace n →L[ℝ] ExampleCoordSpace n) :
    ContMDiff 𝓘(ℝ, ExampleCoordSpace n)
      (𝓘(ℝ, ExampleCoordSpace n).prod
        𝓘(ℝ, ExampleCoordSpace n →L[ℝ] ExampleCoordSpace n)) ∞
      (fun p : exampleCoordDomain n ↦
        TotalSpace.mk' (ExampleCoordSpace n →L[ℝ] ExampleCoordSpace n)
          (E := fun q : exampleCoordDomain n ↦
            TangentSpace 𝓘(ℝ, ExampleCoordSpace n) q →L[ℝ]
              TangentSpace 𝓘(ℝ, ExampleCoordSpace n) q) p
          (Φ : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p →L[ℝ]
            TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p)) := by
  intro p
  refine (contMDiffAt_section_iff (E := fun q : exampleCoordDomain n ↦
    TangentSpace 𝓘(ℝ, ExampleCoordSpace n) q →L[ℝ]
      TangentSpace 𝓘(ℝ, ExampleCoordSpace n) q) p).mpr ?_
  have heq : (fun y : exampleCoordDomain n ↦
      (trivializationAt (ExampleCoordSpace n →L[ℝ] ExampleCoordSpace n)
        (fun q : exampleCoordDomain n ↦
          TangentSpace 𝓘(ℝ, ExampleCoordSpace n) q →L[ℝ]
            TangentSpace 𝓘(ℝ, ExampleCoordSpace n) q) p ⟨y, Φ⟩).2) = fun _ ↦ Φ := by
    refine funext fun y ↦ ContinuousLinearMap.ext fun u ↦ ?_
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, exampleCoord_trivializationAt_continuousLinearMapAt]
    change Φ ((trivializationAt (ExampleCoordSpace n)
      (TangentSpace 𝓘(ℝ, ExampleCoordSpace n)) p).symmL ℝ y u) = Φ u
    rw [exampleCoord_trivializationAt_symmL]
  rw [heq]
  exact contMDiffAt_const

lemma contMDiff_exampleConstBilin (n : ℕ)
    (B : ExampleCoordSpace n →L[ℝ] ExampleCoordSpace n →L[ℝ] ℝ) :
    ContMDiff 𝓘(ℝ, ExampleCoordSpace n)
      (𝓘(ℝ, ExampleCoordSpace n).prod
        𝓘(ℝ, ExampleCoordSpace n →L[ℝ] ExampleCoordSpace n →L[ℝ] ℝ)) ∞
      (fun p : exampleCoordDomain n ↦
        TotalSpace.mk' (ExampleCoordSpace n →L[ℝ] ExampleCoordSpace n →L[ℝ] ℝ)
          (E := fun q : exampleCoordDomain n ↦
            TangentSpace 𝓘(ℝ, ExampleCoordSpace n) q →L[ℝ]
              TangentSpace 𝓘(ℝ, ExampleCoordSpace n) q →L[ℝ] ℝ) p
          (B : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p →L[ℝ]
            TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p →L[ℝ] ℝ)) := by
  intro p
  refine (contMDiffAt_section_iff (E := fun q : exampleCoordDomain n ↦
    TangentSpace 𝓘(ℝ, ExampleCoordSpace n) q →L[ℝ]
      TangentSpace 𝓘(ℝ, ExampleCoordSpace n) q →L[ℝ] ℝ) p).mpr ?_
  have heq : (fun y : exampleCoordDomain n ↦
      (trivializationAt (ExampleCoordSpace n →L[ℝ] ExampleCoordSpace n →L[ℝ] ℝ)
        (fun q : exampleCoordDomain n ↦
          TangentSpace 𝓘(ℝ, ExampleCoordSpace n) q →L[ℝ]
            TangentSpace 𝓘(ℝ, ExampleCoordSpace n) q →L[ℝ] ℝ) p ⟨y, B⟩).2) = fun _ ↦ B := by
    refine funext fun y ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ ?_
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, exampleCoord_dual_trivializationAt_continuousLinearMapAt]
    change B ((trivializationAt (ExampleCoordSpace n)
      (TangentSpace 𝓘(ℝ, ExampleCoordSpace n)) p).symmL ℝ y u) w = B u w
    rw [exampleCoord_trivializationAt_symmL]
  rw [heq]
  exact contMDiffAt_const

lemma exampleMetricAt_apply (n : ℕ) (p : exampleCoordDomain n)
    (U V : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p) :
    (Real.exp (-2 * exampleEll p.1.2.2) • exampleHorBilin n + exampleEtaBilin n) U V =
      Real.exp (-2 * exampleEll p.1.2.2) *
          (∑ i : Fin n, U.1 i * V.1 i - ∑ i : Fin n, U.2.1 i * V.2.1 i) +
        U.2.2 * V.2.2 := by
  let U₀ : ExampleCoordSpace n := U
  let V₀ : ExampleCoordSpace n := V
  change (Real.exp (-2 * exampleEll p.1.2.2) • exampleHorBilin n + exampleEtaBilin n) U₀ V₀ =
    Real.exp (-2 * exampleEll p.1.2.2) *
        (∑ i : Fin n, U₀.1 i * V₀.1 i - ∑ i : Fin n, U₀.2.1 i * V₀.2.1 i) +
      U₀.2.2 * V₀.2.2
  simp only [add_apply, smul_apply, smul_eq_mul,
    exampleHorBilin_apply, exampleEtaBilin, ContinuousLinearMap.smulRight_apply,
    exampleEta0, ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_snd']

lemma exampleMetricAt_φ_φ (n : ℕ) (p : exampleCoordDomain n)
    (U V : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p) :
    (Real.exp (-2 * exampleEll p.1.2.2) • exampleHorBilin n + exampleEtaBilin n)
        ((examplePhi0 n).toLinearMap U) ((examplePhi0 n).toLinearMap V) =
      -((Real.exp (-2 * exampleEll p.1.2.2) • exampleHorBilin n + exampleEtaBilin n) U V) +
        (exampleEta0 n).toLinearMap U * (exampleEta0 n).toLinearMap V := by
  let U₀ : ExampleCoordSpace n := U
  let V₀ : ExampleCoordSpace n := V
  let φU : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p := examplePhi0 n U₀
  let φV : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p := examplePhi0 n V₀
  change (Real.exp (-2 * exampleEll p.1.2.2) • exampleHorBilin n + exampleEtaBilin n) φU φV =
    -((Real.exp (-2 * exampleEll p.1.2.2) • exampleHorBilin n + exampleEtaBilin n) U V) +
      exampleEta0 n U₀ * exampleEta0 n V₀
  rw [exampleMetricAt_apply, exampleMetricAt_apply]
  simp only [φU, φV, U₀, V₀, examplePhi0, exampleEta0,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.coe_comp, Function.comp_def,
    ContinuousLinearMap.coe_snd', Pi.neg_apply, neg_mul, mul_neg, neg_neg,
    mul_zero, add_zero]
  ring

/-- Explicit `(2n+1)`-dimensional almost contact B-metric structure on `exampleCoordDomain n`
with `φ(X, Y, τ) = (-Y, X, 0)`, `ξ = ∂/∂t`, `η = dt`, and warped B-metric
`g = e^{-2 ℓ(t)} (∑ dx^i ⊗ dx^i - ∑ dx^{n+i} ⊗ dx^{n+i}) + dt ⊗ dt` where
`ℓ(t) = -arctan(sinh t)`. -/
@[expose] def exampleBMetricStructure (n : ℕ) :
    AlmostContactBMetricStructure 𝓘(ℝ, ExampleCoordSpace n) (exampleCoordDomain n) where
  toAlmostContact _ :=
    { φ := (examplePhi0 n).toLinearMap
      ξ := coordDt n
      η := (exampleEta0 n).toLinearMap
      η_ξ := rfl
      φ_apply_φ V := by
        let V₀ : ExampleCoordSpace n := V
        change examplePhi0 n (examplePhi0 n V₀) = -V₀ + exampleEta0 n V₀ • coordDt n
        refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_)
        · simp [examplePhi0, exampleEta0]
        · simp [examplePhi0, exampleEta0]
        · simp [examplePhi0, exampleEta0] }
  metric :=
    { toContMDiffSection :=
        ⟨fun p ↦ Real.exp (-2 * exampleEll p.1.2.2) • exampleHorBilin n + exampleEtaBilin n, by
          have ht : ContMDiff 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ) ∞
              (fun p : exampleCoordDomain n ↦ p.1.2.2) :=
            (contDiff_snd.comp contDiff_snd).comp_contMDiff contMDiff_subtype_val
          have hexp : ContMDiff 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ) ∞
              (fun p : exampleCoordDomain n ↦ Real.exp (-2 * exampleEll p.1.2.2)) :=
            Real.contDiff_exp.comp_contMDiff
              (contMDiff_const.mul (contDiff_exampleEll.comp_contMDiff ht))
          have hhor := contMDiff_exampleConstBilin n (exampleHorBilin n)
          have heta := contMDiff_exampleConstBilin n (exampleEtaBilin n)
          exact (hexp.smul_section hhor).add_section heta⟩
      symm p := by
        refine ⟨fun U V ↦ ?_⟩
        change (Real.exp (-2 * exampleEll p.1.2.2) • exampleHorBilin n + exampleEtaBilin n) U V =
          (Real.exp (-2 * exampleEll p.1.2.2) • exampleHorBilin n + exampleEtaBilin n) V U
        simp only [exampleMetricAt_apply, mul_comm]
      nondegenerate p := by
        have hsymm : ∀ U V : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p,
            (Real.exp (-2 * exampleEll p.1.2.2) • exampleHorBilin n + exampleEtaBilin n) U V =
              (Real.exp (-2 * exampleEll p.1.2.2) • exampleHorBilin n + exampleEtaBilin n) V U := by
          intro U V
          simp only [exampleMetricAt_apply, mul_comm]
        have hL : ∀ U : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p,
            (∀ V : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p,
              (Real.exp (-2 * exampleEll p.1.2.2) • exampleHorBilin n +
                exampleEtaBilin n).toBilinForm U V = 0) → U = 0 := by
          intro U hU
          have hexp : Real.exp (-2 * exampleEll p.1.2.2) ≠ 0 := Real.exp_ne_zero _
          have hX : ∀ i : Fin n, U.1 i = 0 := by
            intro i
            let dx : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p := coordDx n i
            have h0 := hU dx
            change (Real.exp (-2 * exampleEll p.1.2.2) • exampleHorBilin n +
              exampleEtaBilin n) U dx = 0 at h0
            rw [exampleMetricAt_apply] at h0
            simpa [dx, Pi.single_apply, mul_ite, Finset.sum_ite_eq'] using h0
          have hY : ∀ i : Fin n, U.2.1 i = 0 := by
            intro i
            let dy : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p := coordDy n i
            have h0 := hU dy
            change (Real.exp (-2 * exampleEll p.1.2.2) • exampleHorBilin n +
              exampleEtaBilin n) U dy = 0 at h0
            rw [exampleMetricAt_apply] at h0
            simpa [dy, Pi.single_apply, mul_ite, Finset.sum_ite_eq'] using h0
          have hτ : U.2.2 = 0 := by
            let dt : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p := coordDt n
            have h0 := hU dt
            change (Real.exp (-2 * exampleEll p.1.2.2) • exampleHorBilin n +
              exampleEtaBilin n) U dt = 0 at h0
            rw [exampleMetricAt_apply] at h0
            simpa [dt] using h0
          refine Prod.ext (funext hX) (Prod.ext (funext hY) hτ)
        exact ⟨hL, fun V hV ↦ hL V fun U ↦ by
          have hVU := hV U
          change (Real.exp (-2 * exampleEll p.1.2.2) • exampleHorBilin n +
            exampleEtaBilin n) U V = 0 at hVU
          change (Real.exp (-2 * exampleEll p.1.2.2) • exampleHorBilin n +
            exampleEtaBilin n) V U = 0
          rw [hsymm]
          exact hVU⟩ }
  contMDiff_ξ := contMDiff_exampleConstVF n (coordDt n)
  contMDiff_φ := contMDiff_exampleConstEndo n (examplePhi0 n)
  metric_φ_φ p U V := exampleMetricAt_φ_φ n p U V

@[simp] theorem exampleBMetricStructure_halfDim (n : ℕ) :
    (exampleBMetricStructure n).halfDim = n := by
  rw [AlmostContactBMetricStructure.halfDim_def, exampleCoordSpace_finrank]
  omega

private lemma exampleBMetricStructure_φ_apply (n : ℕ) (p : exampleCoordDomain n)
    (U : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p) :
    (exampleBMetricStructure n).φ p U = (examplePhi0 n).toLinearMap U := by
  rw [AlmostContactBMetricStructure.φ_def]
  rfl

private lemma exampleBMetricStructure_ξ_apply (n : ℕ) (p : exampleCoordDomain n) :
    (exampleBMetricStructure n).ξ p = coordDt n := by
  rw [AlmostContactBMetricStructure.ξ_def]
  rfl

private lemma exampleBMetricStructure_η_apply (n : ℕ) (p : exampleCoordDomain n)
    (U : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p) :
    (exampleBMetricStructure n).η p U = U.2.2 := by
  rw [AlmostContactBMetricStructure.η_def]
  rfl

private lemma exampleBMetricStructure_metric_apply (n : ℕ) (p : exampleCoordDomain n)
    (U V : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p) :
    (exampleBMetricStructure n).metric p U V =
      Real.exp (-2 * exampleEll p.1.2.2) *
          (∑ i : Fin n, U.1 i * V.1 i - ∑ i : Fin n, U.2.1 i * V.2.1 i) +
        U.2.2 * V.2.2 :=
  exampleMetricAt_apply n p U V

private def exampleConstVF {n : ℕ} {p₀ : exampleCoordDomain n}
    (U : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p₀)
    (p : exampleCoordDomain n) : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p := U

private lemma exampleConstVF_mdifferentiableAt {n : ℕ} {p₀ : exampleCoordDomain n}
    (U : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p₀) (p : exampleCoordDomain n) :
    MDifferentiableAt 𝓘(ℝ, ExampleCoordSpace n)
      (𝓘(ℝ, ExampleCoordSpace n).prod 𝓘(ℝ, ExampleCoordSpace n))
      (T% (exampleConstVF U)) p :=
  (contMDiff_exampleConstVF n U p).mdifferentiableAt (by simp)

private lemma mvfderiv_exampleBMetric_const (n : ℕ) (p : exampleCoordDomain n)
    (A U V : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p) :
    mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
        (fun q : exampleCoordDomain n ↦
          (exampleBMetricStructure n).metric q (exampleConstVF U q) (exampleConstVF V q)) p A =
      (2 / Real.cosh p.1.2.2) * Real.exp (-2 * exampleEll p.1.2.2) *
        (∑ i : Fin n, U.1 i * V.1 i - ∑ i : Fin n, U.2.1 i * V.2.1 i) * A.2.2 := by
  let c : ℝ := ∑ i : Fin n, U.1 i * V.1 i - ∑ i : Fin n, U.2.1 i * V.2.1 i
  have ht_md : MDifferentiableAt 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ)
      (fun q : exampleCoordDomain n ↦ q.1.2.2) p := by
    let L : ExampleCoordSpace n →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))
    exact L.differentiableAt.mdifferentiableAt.comp p
      ((contMDiff_subtype_val.contMDiffAt (n := ∞)).mdifferentiableAt (by simp))
  have hexp_d : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * exampleEll t))
      (Real.exp (-2 * exampleEll p.1.2.2) * (-2 * -(1 / Real.cosh p.1.2.2))) p.1.2.2 :=
    (Real.hasDerivAt_exp _).comp p.1.2.2
      ((hasDerivAt_exampleEll p.1.2.2).const_mul (-2 : ℝ))
  have hexp_md0 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ)
      (fun t : ℝ ↦ Real.exp (-2 * exampleEll t)) p.1.2.2 :=
    hexp_d.differentiableAt.mdifferentiableAt
  have hexp_md : MDifferentiableAt 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ)
      (fun q : exampleCoordDomain n ↦ Real.exp (-2 * exampleEll q.1.2.2)) p :=
    hexp_md0.comp (g := fun t : ℝ ↦ Real.exp (-2 * exampleEll t)) p ht_md
  have heq : (fun q : exampleCoordDomain n ↦
        (exampleBMetricStructure n).metric q (exampleConstVF U q) (exampleConstVF V q)) =
      fun q : exampleCoordDomain n ↦
        Real.exp (-2 * exampleEll q.1.2.2) * c + U.2.2 * V.2.2 := by
    ext q
    rw [exampleBMetricStructure_metric_apply]
    simp [exampleConstVF, c]
  rw [heq]
  change mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
      (fun q : exampleCoordDomain n ↦
        ((fun q' : exampleCoordDomain n ↦ Real.exp (-2 * exampleEll q'.1.2.2)) *
          (fun _ : exampleCoordDomain n ↦ c)) q +
        (fun _ : exampleCoordDomain n ↦ U.2.2 * V.2.2) q) p A = _
  rw [mvfderiv_fun_add (hexp_md.mul (mdifferentiableAt_const (c := c))) mdifferentiableAt_const,
    add_apply, mvfderiv_const, zero_apply, add_zero]
  change mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
      (fun q : exampleCoordDomain n ↦ Real.exp (-2 * exampleEll q.1.2.2) * c) p A = _
  rw [mvfderiv_fun_mul hexp_md (mdifferentiableAt_const (c := c)), add_apply, mvfderiv_const,
    smul_apply, zero_apply, smul_zero, zero_add, smul_apply, smul_eq_mul]
  have hcomp := TauCeti.mvfderiv_scalar_comp ht_md hexp_d.differentiableAt
  change c * (mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
    ((fun t : ℝ ↦ Real.exp (-2 * exampleEll t)) ∘ fun q : exampleCoordDomain n ↦ q.1.2.2) p A) = _
  rw [hcomp, smul_apply, smul_eq_mul, hexp_d.deriv, mvfderiv_exampleCoord_t]
  dsimp only [c]
  ring

private lemma mlieBracket_exampleConstVF {n : ℕ} {p₀ : exampleCoordDomain n}
    (U V : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p₀) (p : exampleCoordDomain n) :
    VectorField.mlieBracket 𝓘(ℝ, ExampleCoordSpace n)
      (exampleConstVF U) (exampleConstVF V) p = 0 := by
  have hinc : ContMDiffAt 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ, ExampleCoordSpace n) ∞
      (fun q : exampleCoordDomain n ↦ (q : ExampleCoordSpace n)) p :=
    contMDiff_subtype_val.contMDiffAt
  have h := mvfderiv_mlieBracket (n := ∞) hinc (by simp)
    (exampleConstVF_mdifferentiableAt U p) (exampleConstVF_mdifferentiableAt V p)
  let V₀ : ExampleCoordSpace n := V
  let U₀ : ExampleCoordSpace n := U
  have h1 : (fun y : exampleCoordDomain n ↦
      mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
        (fun q : exampleCoordDomain n ↦ (q : ExampleCoordSpace n)) y (exampleConstVF V y)) =
      fun _ ↦ V₀ :=
    funext fun y ↦ mvfderiv_exampleCoord_coe n y (exampleConstVF V y)
  have h2 : (fun y : exampleCoordDomain n ↦
      mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
        (fun q : exampleCoordDomain n ↦ (q : ExampleCoordSpace n)) y (exampleConstVF U y)) =
      fun _ ↦ U₀ :=
    funext fun y ↦ mvfderiv_exampleCoord_coe n y (exampleConstVF U y)
  have hcV : mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
      (fun _ : exampleCoordDomain n ↦ V₀) p (exampleConstVF U p) = 0 := by
    rw [mvfderiv_const, zero_apply]
  have hcU : mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
      (fun _ : exampleCoordDomain n ↦ U₀) p (exampleConstVF V p) = 0 := by
    rw [mvfderiv_const, zero_apply]
  rw [h1, h2, hcV, hcU, sub_self, mvfderiv_exampleCoord_coe] at h
  exact h

private lemma koszulBilinear_exampleConstVF (n : ℕ) (p : exampleCoordDomain n)
    (U V W : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p) :
    TauCeti.Manifold.koszulBilinear 𝓘(ℝ, ExampleCoordSpace n)
        (exampleBMetricStructure n).metric
        (exampleConstVF U) (exampleConstVF V) (exampleConstVF W) p =
      (2 / Real.cosh p.1.2.2) * Real.exp (-2 * exampleEll p.1.2.2) *
        ((∑ i : Fin n, V.1 i * W.1 i - ∑ i : Fin n, V.2.1 i * W.2.1 i) * U.2.2 +
          (∑ i : Fin n, W.1 i * U.1 i - ∑ i : Fin n, W.2.1 i * U.2.1 i) * V.2.2 -
          (∑ i : Fin n, U.1 i * V.1 i - ∑ i : Fin n, U.2.1 i * V.2.1 i) * W.2.2) := by
  rw [TauCeti.Manifold.koszulBilinear_apply, mlieBracket_exampleConstVF, mlieBracket_exampleConstVF,
    mlieBracket_exampleConstVF, map_zero]
  simp only [zero_apply]
  change (mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
      (fun q : exampleCoordDomain n ↦
        (exampleBMetricStructure n).metric q (exampleConstVF V q) (exampleConstVF W q)) p
      (exampleConstVF U p)) +
    (mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
      (fun q : exampleCoordDomain n ↦
        (exampleBMetricStructure n).metric q (exampleConstVF W q) (exampleConstVF U q)) p
      (exampleConstVF V p)) -
    (mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
      (fun q : exampleCoordDomain n ↦
        (exampleBMetricStructure n).metric q (exampleConstVF U q) (exampleConstVF V q)) p
      (exampleConstVF W p)) +
    0 - 0 - 0 = _
  rw [mvfderiv_exampleBMetric_const, mvfderiv_exampleBMetric_const, mvfderiv_exampleBMetric_const]
  simp only [exampleConstVF]
  ring

/-- The concrete structure `exampleBMetricStructure n` satisfies the Gauss–Weingarten
equation `(∇_U φ) V = -(1 / cosh t)(g(U, φ V) ξ + η(V) φ U)` (`main.tex` Section 4). -/
theorem exampleBMetricStructure_covDerivPhi (n : ℕ) (p : exampleCoordDomain n)
    (U V : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p) :
    (exampleBMetricStructure n).covDerivPhi p U V =
      -(1 / Real.cosh p.1.2.2) •
        ((exampleBMetricStructure n).metric p U ((exampleBMetricStructure n).φ p V) •
            (exampleBMetricStructure n).ξ p +
          (exampleBMetricStructure n).η p V • (exampleBMetricStructure n).φ p U) := by
  let S := exampleBMetricStructure n
  refine sub_eq_zero.mp ((S.metric.nondegenerate p).1 _ fun W ↦ ?_)
  change S.metric p (S.covDerivPhi p U V -
    -(1 / Real.cosh p.1.2.2) •
      (S.metric p U (S.φ p V) • S.ξ p + S.η p V • S.φ p U)) W = 0
  rw [map_sub, sub_apply, sub_eq_zero]
  have hk1 := S.metric.two_apply_leviCivitaConnection_eq_koszul
    (exampleConstVF_mdifferentiableAt U p)
    (exampleConstVF_mdifferentiableAt (S.φ p V) p)
    (exampleConstVF_mdifferentiableAt W p)
  have hk2 := S.metric.two_apply_leviCivitaConnection_eq_koszul
    (exampleConstVF_mdifferentiableAt U p)
    (exampleConstVF_mdifferentiableAt V p)
    (exampleConstVF_mdifferentiableAt (S.φ p W) p)
  rw [← S.cov_def, ContMDiffNondegenerateMetric.koszul_apply,
    ← TauCeti.Manifold.koszulBilinear_apply] at hk1 hk2
  have hF : 2 * S.tensorF p U V W =
      TauCeti.Manifold.koszulBilinear 𝓘(ℝ, ExampleCoordSpace n) S.metric
        (exampleConstVF U) (exampleConstVF (S.φ p V)) (exampleConstVF W) p -
      TauCeti.Manifold.koszulBilinear 𝓘(ℝ, ExampleCoordSpace n) S.metric
        (exampleConstVF U) (exampleConstVF V) (exampleConstVF (S.φ p W)) p := by
    rw [← hk1, ← hk2]
    change 2 * S.tensorF p U V W =
      2 * S.metric p (S.cov (exampleConstVF (S.φ p V)) p U) W -
      2 * S.metric p (S.cov (exampleConstVF V) p U) (S.φ p W)
    rw [← S.metric_φ_apply p (S.cov (exampleConstVF V) p U) W]
    have hφV : (fun y : exampleCoordDomain n ↦ S.φ y (exampleConstVF V y)) =
        exampleConstVF (S.φ p V) := by
      ext y
      dsimp only [S]
      rw [exampleBMetricStructure_φ_apply, exampleBMetricStructure_φ_apply]
      rfl
    change 2 * S.tensorF p U (exampleConstVF V p) W = _
    rw [S.tensorF_apply (exampleConstVF_mdifferentiableAt V p) U W, hφV, map_sub, sub_apply]
    ring
  rw [koszulBilinear_exampleConstVF, koszulBilinear_exampleConstVF] at hF
  have hF_eval : S.tensorF p U V W =
      S.metric p (-(1 / Real.cosh p.1.2.2) •
        (S.metric p U (S.φ p V) • S.ξ p + S.η p V • S.φ p U)) W := by
    have hcosh : Real.cosh p.1.2.2 ≠ 0 := (Real.cosh_pos _).ne'
    have hhalf : S.tensorF p U V W = (1 / 2 : ℝ) * (2 * S.tensorF p U V W) := by ring
    let rhs : ExampleCoordSpace n := -(1 / Real.cosh p.1.2.2) •
      (S.metric p U (S.φ p V) • S.ξ p + S.η p V • S.φ p U)
    rw [hhalf]
    change (1 / 2 : ℝ) * (2 * S.tensorF p U V W) =
      S.metric p (rhs : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p) W
    rw [hF]
    dsimp only [rhs, S]
    rw [exampleBMetricStructure_metric_apply, exampleBMetricStructure_metric_apply]
    have hsmul1 : ∀ (c : ℝ) (v : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p),
        (c • v).1 = c • v.1 := fun _ _ ↦ rfl
    have hsmul21 : ∀ (c : ℝ) (v : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p),
        (c • v).2.1 = c • v.2.1 := fun _ _ ↦ rfl
    have hsmul22 : ∀ (c : ℝ) (v : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p),
        (c • v).2.2 = c • v.2.2 := fun _ _ ↦ rfl
    have hadd1 : ∀ (u v : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p),
        (u + v).1 = u.1 + v.1 := fun _ _ ↦ rfl
    have hadd21 : ∀ (u v : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p),
        (u + v).2.1 = u.2.1 + v.2.1 := fun _ _ ↦ rfl
    have hadd22 : ∀ (u v : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p),
        (u + v).2.2 = u.2.2 + v.2.2 := fun _ _ ↦ rfl
    have hφ1 : ∀ X : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p,
        ((exampleBMetricStructure n).φ p X).1 = -X.2.1 := fun _ ↦ rfl
    have hφ21 : ∀ X : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p,
        ((exampleBMetricStructure n).φ p X).2.1 = X.1 := fun _ ↦ rfl
    have hφ22 : ∀ X : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p,
        ((exampleBMetricStructure n).φ p X).2.2 = 0 := fun _ ↦ rfl
    have hξ1 : ((exampleBMetricStructure n).ξ p).1 = 0 := rfl
    have hξ21 : ((exampleBMetricStructure n).ξ p).2.1 = 0 := rfl
    have hξ22 : ((exampleBMetricStructure n).ξ p).2.2 = 1 := rfl
    simp only [hsmul1, hsmul21, hsmul22, hadd1, hadd21, hadd22,
      hφ1, hφ21, hφ22, hξ1, hξ21, hξ22, exampleBMetricStructure_η_apply,
      Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul,
      neg_mul, mul_neg, Finset.sum_neg_distrib,
      mul_zero, sub_zero, zero_add, add_zero, mul_one]
    have hsum1 : (∑ x : Fin n, 1 / Real.cosh p.1.2.2 * (V.2.2 * U.2.1 x) * W.1 x) =
        (V.2.2 / Real.cosh p.1.2.2) * ∑ x : Fin n, W.1 x * U.2.1 x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum2 : (∑ x : Fin n, 1 / Real.cosh p.1.2.2 * (V.2.2 * U.1 x) * W.2.1 x) =
        (V.2.2 / Real.cosh p.1.2.2) * ∑ x : Fin n, W.2.1 x * U.1 x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum1, hsum2]
    field_simp [hcosh]
    ring
  rw [← S.tensorF_apply_eq]
  exact hF_eval

/-- For `1 ≤ n`, `exampleBMetricStructure n` belongs to the main class `𝓕₅` (`IsF5` and
`IsGMGBasicClass 4`) with Lee forms `θ = 0`, `θ^* = (2n / cosh t) η`, and `ω = 0`
(`\label{ExYS=Lee}`). -/
theorem exampleBMetricStructure_isF5_and_leeForms (n : ℕ) (hn : 1 ≤ n) :
    (∀ (p : exampleCoordDomain n) (Z : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p),
      (exampleBMetricStructure n).leeFormOmega p Z = 0) ∧
    (∀ (p : exampleCoordDomain n) (Z : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p),
      (exampleBMetricStructure n).leeFormTheta p Z = 0) ∧
    (∀ (p : exampleCoordDomain n) (Z : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p),
      (exampleBMetricStructure n).leeFormThetaStar p Z =
        ((2 * (n : ℝ)) / Real.cosh p.1.2.2) * (exampleBMetricStructure n).η p Z) ∧
    (exampleBMetricStructure n).IsF5 ∧
    (exampleBMetricStructure n).IsGMGBasicClass 4 := by
  have h := hypersurface_leeForms_and_isF5 (exampleBMetricStructure n) n hn
    (exampleBMetricStructure_halfDim n) (fun p ↦ p.1.2.2)
    (exampleBMetricStructure_covDerivPhi n)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2,
    ((exampleBMetricStructure n).isF5_iff_isGMGBasicClass_four
      (by rw [exampleBMetricStructure_halfDim]; exact hn)).mp h.2.2.2⟩

/-- `ϑ = (cosh t) ξ` is a vertical torse-forming vector field on `exampleBMetricStructure n`
with `f = 1`, `k = cosh t`, and `γ = ((sinh t - 1) / cosh t) η`. -/
theorem exampleBMetricStructure_isVerticalTorseForming (n : ℕ) :
    IsVerticalTorseForming (exampleBMetricStructure n)
      (fun p ↦ Real.cosh p.1.2.2 • (exampleBMetricStructure n).ξ p)
      (fun _ ↦ 1) (fun p ↦ Real.cosh p.1.2.2)
      (fun p ↦ ((Real.sinh p.1.2.2 - 1) / Real.cosh p.1.2.2) •
        (exampleBMetricStructure n).η p) := by
  let S := exampleBMetricStructure n
  have hcov_ξ : ∀ (p : exampleCoordDomain n) (U : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p),
      S.cov S.ξ p U = -(1 / Real.cosh p.1.2.2) • S.φ p (S.φ p U) := by
    intro p U
    refine sub_eq_zero.mp ((S.metric.nondegenerate p).1 _ fun W ↦ ?_)
    change S.metric p (S.cov S.ξ p U - -(1 / Real.cosh p.1.2.2) • S.φ p (S.φ p U)) W = 0
    rw [map_sub, sub_apply, sub_eq_zero]
    have hk := S.metric.two_apply_leviCivitaConnection_eq_koszul
      (exampleConstVF_mdifferentiableAt U p)
      (exampleConstVF_mdifferentiableAt (S.ξ p) p)
      (exampleConstVF_mdifferentiableAt W p)
    rw [← S.cov_def, ContMDiffNondegenerateMetric.koszul_apply,
      ← TauCeti.Manifold.koszulBilinear_apply, koszulBilinear_exampleConstVF] at hk
    have hcosh : Real.cosh p.1.2.2 ≠ 0 := (Real.cosh_pos _).ne'
    have hξ_eq : (S.ξ : ∀ q, TangentSpace 𝓘(ℝ, ExampleCoordSpace n) q) =
        exampleConstVF (p₀ := p) (S.ξ p) := by
      ext q
      dsimp only [S]
      rw [exampleBMetricStructure_ξ_apply, exampleBMetricStructure_ξ_apply]
      rfl
    have h2 : 2 * S.metric p (S.cov (exampleConstVF (p₀ := p) (S.ξ p)) p U) W =
        2 * S.metric p (-(1 / Real.cosh p.1.2.2) • S.φ p (S.φ p U)) W := by
      change 2 * S.metric p
          (S.cov (exampleConstVF (p₀ := p) (S.ξ p)) p (exampleConstVF U p))
          (exampleConstVF W p) = _
      rw [hk]
      dsimp only [S]
      rw [exampleBMetricStructure_metric_apply]
      have hsmul1 : ∀ (c : ℝ) (v : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p),
          (c • v).1 = c • v.1 := fun _ _ ↦ rfl
      have hsmul21 : ∀ (c : ℝ) (v : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p),
          (c • v).2.1 = c • v.2.1 := fun _ _ ↦ rfl
      have hsmul22 : ∀ (c : ℝ) (v : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p),
          (c • v).2.2 = c • v.2.2 := fun _ _ ↦ rfl
      have hφ1 : ∀ X : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p,
          ((exampleBMetricStructure n).φ p X).1 = -X.2.1 := fun _ ↦ rfl
      have hφ21 : ∀ X : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p,
          ((exampleBMetricStructure n).φ p X).2.1 = X.1 := fun _ ↦ rfl
      have hφ22 : ∀ X : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p,
          ((exampleBMetricStructure n).φ p X).2.2 = 0 := fun _ ↦ rfl
      have hξ1 : ((exampleBMetricStructure n).ξ p).1 = 0 := rfl
      have hξ21 : ((exampleBMetricStructure n).ξ p).2.1 = 0 := rfl
      have hξ22 : ((exampleBMetricStructure n).ξ p).2.2 = 1 := rfl
      simp only [hsmul1, hsmul21, hsmul22, hφ1, hφ21, hφ22, hξ1, hξ21, hξ22,
        Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul,
        neg_mul, mul_neg, neg_neg, Finset.sum_const_zero,
        mul_zero, zero_mul, add_zero, mul_one]
      have hsum1 : (∑ x : Fin n, 1 / Real.cosh p.1.2.2 * U.1 x * W.1 x) =
          (1 / Real.cosh p.1.2.2) * ∑ x : Fin n, W.1 x * U.1 x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hsum2 : (∑ x : Fin n, 1 / Real.cosh p.1.2.2 * U.2.1 x * W.2.1 x) =
          (1 / Real.cosh p.1.2.2) * ∑ x : Fin n, W.2.1 x * U.2.1 x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum1, hsum2]
      field_simp [hcosh]
      ring
    rw [hξ_eq]
    linarith
  have ht_md : ContMDiff 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ) ∞
      (fun p : exampleCoordDomain n ↦ p.1.2.2) :=
    (contDiff_snd.comp contDiff_snd).comp_contMDiff contMDiff_subtype_val
  have hk_sm : ContMDiff 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ) ∞
      (fun p : exampleCoordDomain n ↦ Real.cosh p.1.2.2) :=
    contDiff_cosh_real.comp_contMDiff ht_md
  rw [isVerticalTorseForming_iff]
  refine ⟨?_, fun _ ↦ rfl, fun p ↦ (Real.cosh_pos _).ne', hk_sm⟩
  rw [S.isTorseFormingField_iff]
  intro p U
  have hleib := S.cov.isCovariantDerivativeOnUniv.leibniz
    (S.mdifferentiableAt_ξ p) ((hk_sm p).mdifferentiableAt (by simp)) (Set.mem_univ p)
  have hdk : mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
      (fun q : exampleCoordDomain n ↦ Real.cosh q.1.2.2) p U =
      Real.sinh p.1.2.2 * U.2.2 := by
    change mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
      (Real.cosh ∘ fun q : exampleCoordDomain n ↦ q.1.2.2) p U = _
    rw [TauCeti.mvfderiv_scalar_comp ((ht_md p).mdifferentiableAt (by simp))
      (hasDerivAt_cosh_real _).differentiableAt, smul_apply, smul_eq_mul,
      (hasDerivAt_cosh_real _).deriv, mvfderiv_exampleCoord_t]
  have hcosh : Real.cosh p.1.2.2 ≠ 0 := (Real.cosh_pos _).ne'
  have hη_eq : S.η p U = U.2.2 := exampleBMetricStructure_η_apply n p U
  change (S.cov ((fun q : exampleCoordDomain n ↦ Real.cosh q.1.2.2) • S.ξ) p) U = _
  rw [hleib, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hdk, hcov_ξ, S.φ_apply_φ]
  simp only [LinearMap.smul_apply, smul_eq_mul, one_smul]
  rw [hη_eq]
  have h1 : Real.cosh p.1.2.2 * -(1 / Real.cosh p.1.2.2) = -1 := by field_simp [hcosh]
  have h2 : (Real.sinh p.1.2.2 - 1) / Real.cosh p.1.2.2 * U.2.2 * Real.cosh p.1.2.2 =
      (Real.sinh p.1.2.2 - 1) * U.2.2 := by field_simp [hcosh]
  rw [smul_smul, h1, smul_smul, h2]
  change -(1 : ℝ) • (-U + U.2.2 • S.ξ p) + (Real.sinh p.1.2.2 * U.2.2) • S.ξ p =
    U + ((Real.sinh p.1.2.2 - 1) * U.2.2) • S.ξ p
  module

/-- Differential identities `\label{exYS=dd}` for `(u, v, w)` on `exampleBMetricStructure n`:
`du ∘ φ = dv`, `du(ξ) = ℓ'`, `dv(ξ) = 0`, and `dw = h' η`. -/
theorem example_differential_identities (n : ℕ) {ℓ h : ℝ → ℝ} {ℓ' h' : ℝ}
    (p : exampleCoordDomain n)
    (hℓ : HasDerivAt ℓ ℓ' p.1.2.2) (hh : HasDerivAt h h' p.1.2.2) :
    (∀ V : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p,
      mvfderiv 𝓘(ℝ, ExampleCoordSpace n) (exampleU n ℓ) p
          ((exampleBMetricStructure n).φ p V) =
        mvfderiv 𝓘(ℝ, ExampleCoordSpace n) (exampleV n) p V) ∧
    (mvfderiv 𝓘(ℝ, ExampleCoordSpace n) (exampleU n ℓ) p ((exampleBMetricStructure n).ξ p) = ℓ') ∧
    (mvfderiv 𝓘(ℝ, ExampleCoordSpace n) (exampleV n) p ((exampleBMetricStructure n).ξ p) = 0) ∧
    (∀ V : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p,
      mvfderiv 𝓘(ℝ, ExampleCoordSpace n) (exampleW n h) p V =
        h' * (exampleBMetricStructure n).η p V) := by
  refine ⟨fun V ↦ ?_, ?_, ?_, fun V ↦ ?_⟩
  · have hφV : (exampleBMetricStructure n).φ p V = (-V.2.1, V.1, 0) :=
      exampleBMetricStructure_φ_apply n p V
    have hU := (example_mvfderiv_apply n p hℓ hh ((exampleBMetricStructure n).φ p V)).1
    have hV := (example_mvfderiv_apply n p hℓ hh V).2.1
    rw [hφV] at hU
    rw [hφV, hU, hV]
    simp only [mul_zero, add_zero, Pi.neg_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · have hU := (example_mvfderiv_apply n p hℓ hh ((exampleBMetricStructure n).ξ p)).1
    simpa [exampleBMetricStructure_ξ_apply] using hU
  · have hV := (example_mvfderiv_apply n p hℓ hh ((exampleBMetricStructure n).ξ p)).2.1
    simpa [exampleBMetricStructure_ξ_apply] using hV
  · have hW := (example_mvfderiv_apply n p hℓ hh V).2.2
    simpa [exampleBMetricStructure_η_apply] using hW

/-- Transformed Lee forms `\label{ttbartt0=ex}` and main class `𝓕₁` membership for the
explicit accR transformation `(u, v, w)` with `ℓ(t) = -arctan(sinh t)` (`1 ≤ n`). -/
theorem example_accRTransform_leeForms_and_isF1 (n : ℕ) (hn : 1 ≤ n) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) :
    let S := exampleBMetricStructure n
    let u := exampleU n exampleEll
    let v := exampleV n
    let w := exampleW n h
    have huvw := contMDiff_exampleUVW n contDiff_exampleEll hh
    let barS := accRTransform S u v w huvw.1 huvw.2.1 huvw.2.2
    IsF1 barS ∧
      barS.IsGMGBasicClass 0 ∧
      ∀ (p : exampleCoordDomain n) (Z : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p),
        barS.leeFormTheta p Z =
            4 * (n : ℝ) * mvfderiv 𝓘(ℝ, ExampleCoordSpace n) u p (S.φ p Z) ∧
          barS.leeFormThetaStar p Z =
            -4 * (n : ℝ) * mvfderiv 𝓘(ℝ, ExampleCoordSpace n) v p (S.φ p Z) ∧
          barS.leeFormOmega p Z = 0 := by
  intro S u v w huvw barS
  have h5 : S.IsF5 := (exampleBMetricStructure_isF5_and_leeForms n hn).2.2.2.1
  have hdim : 1 ≤ S.halfDim := by rw [exampleBMetricStructure_halfDim]; exact hn
  have htf := exampleBMetricStructure_isVerticalTorseForming n
  have hcond : ∀ p : exampleCoordDomain n,
      mvfderiv 𝓘(ℝ, ExampleCoordSpace n) u p (S.ξ p) = -((1 : ℝ) / Real.cosh p.1.2.2) ∧
        mvfderiv 𝓘(ℝ, ExampleCoordSpace n) v p (S.ξ p) = 0 ∧
        ∀ X : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p,
          mvfderiv 𝓘(ℝ, ExampleCoordSpace n) w p X =
            mvfderiv 𝓘(ℝ, ExampleCoordSpace n) w p (S.ξ p) * S.η p X := by
    intro p
    have hd := example_differential_identities n p (hasDerivAt_exampleEll p.1.2.2)
      ((hh.contDiffAt.differentiableAt (by simp)).hasDerivAt)
    refine ⟨hd.2.1, hd.2.2.1, fun X ↦ ?_⟩
    rw [hd.2.2.2 X, hd.2.2.2 (S.ξ p), S.η_ξ, mul_one]
  have ⟨hF1, h0, hlee⟩ :=
    accRTransform_isF1_of_killing h5 hdim htf huvw.1 huvw.2.1 huvw.2.2 hcond
  refine ⟨hF1, h0, fun p Z ↦ ?_⟩
  have ⟨hθ, hθs, hω⟩ := hlee p Z
  have hd := example_differential_identities n p (hasDerivAt_exampleEll p.1.2.2)
    ((hh.contDiffAt.differentiableAt (by simp)).hasDerivAt)
  have hφφv : mvfderiv 𝓘(ℝ, ExampleCoordSpace n) v p (S.φ p (S.φ p Z)) =
      -mvfderiv 𝓘(ℝ, ExampleCoordSpace n) v p Z := by
    rw [S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul, hd.2.2.1]
    ring
  have hφφu : mvfderiv 𝓘(ℝ, ExampleCoordSpace n) u p (S.φ p (S.φ p Z)) =
      mvfderiv 𝓘(ℝ, ExampleCoordSpace n) v p (S.φ p Z) := by
    rw [hd.1 (S.φ p Z)]
  refine ⟨?_, ?_, hω⟩
  · rw [hθ, exampleBMetricStructure_halfDim, hd.1 Z]
    ring
  · rw [hθs, exampleBMetricStructure_halfDim, hφφu]
    ring

end CoordinateStructure

end Papers.arxiv_2212_10982

end
