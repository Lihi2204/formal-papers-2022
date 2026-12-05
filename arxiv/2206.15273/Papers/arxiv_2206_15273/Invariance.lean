module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse van Oostrum, Johannes Müller, Nihat
   Ay, "Invariance Properties of the Natural Gradient in Overparametrised Systems",
   arXiv:2206.15273 (v1), https://arxiv.org/abs/2206.15273, DOI:
   https://doi.org/10.1007/s41884-022-00067-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Papers.arxiv_2206_15273.Projection

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Section 3 & Appendix A.1: Reparametrisation Invariance and Parameter-Space Analysis

Formalizes Section 3 and Appendix A.1 of van Oostrum,
Müller, and Ay (`arXiv:2206.15273v1`): diffeomorphism transitions, Theorem 2,
Remark 1, Section 3.2 Jacobian and weighted
minimum-norm analysis (`\label{paraminvparamspacessec}`, Eqs. (26)–(39), including
`fromTangentSpace_mfderiv_naturalParamGrad_comp_eq` for `\label{coef1}` and the smooth-embedding and
embedded-submanifold equivalences
`naturalParamGradRep_reparametrisationInvariantOnParamSpace_of_smoothEmbedding`,
`isReparametrisationInvariantOnParamSpace_iff_of_smoothEmbedding`, and
`isReparametrisationInvariantOnParamSpace_iff_of_embeddedSubmanifold`), and Proposition 2.
-/

public section

open Bundle Function Manifold Matrix Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2206_15273

section GeneralModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z]

private lemma dite_of_pos {P : Prop} [Decidable P] {α : Type*} {a : P → α} {b : ¬ P → α}
    (h : P) : (if hp : P then a hp else b hp) = a h := by split_ifs; rfl

private theorem contDiffOn_of_diffeomorph_dite {d : ℕ}
    (U V : TopologicalSpace.Opens (Fin d → ℝ))
    (e : U ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℝ), 𝓘(ℝ, Fin d → ℝ)⟯ V)
    [DecidablePred (· ∈ (U : Set (Fin d → ℝ)))] :
    ContDiffOn ℝ ∞
      (fun x ↦ if hx : x ∈ (U : Set (Fin d → ℝ)) then (e ⟨x, hx⟩).1 else 0) U := by
  have hg : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ (Subtype.val ∘ e : U → Fin d → ℝ) :=
    contMDiff_subtype_val.comp e.contMDiff
  intro x hx
  have hat : ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞
      (fun y ↦ if hy : y ∈ (U : Set (Fin d → ℝ)) then (e ⟨y, hy⟩).1 else 0) x := by
    rw [← contMDiffAt_subtype_iff (U := U) (x := ⟨x, hx⟩)]
    refine hg.contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    have hy : y.1 ∈ (U : Set (Fin d → ℝ)) := y.2
    dsimp only [Function.comp_apply]; rw [dite_of_pos hy]
  exact (contMDiffAt_iff_contDiffAt.mp hat).contDiffWithinAt

/-- For a smooth diffeomorphism `f : Θ → Ξ` between open subsets of `Fin d → ℝ`, the differential
`df_θ` is surjective at every `θ ∈ Θ`. -/
theorem IsSmoothDiffeomorphismOn.surjective_mfderiv {d : ℕ}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {Θ Ξ : Set (Fin d → ℝ)}
    (hf : IsSmoothDiffeomorphismOn f Θ Ξ) (hΘ : IsOpen Θ) (hΞ : IsOpen Ξ)
    {θ : Fin d → ℝ} (hθ : θ ∈ Θ) :
    Surjective (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) f θ) := by
  have ⟨finv, hmaps, hinv_maps, hleft, hright, hf_cd, hfinv_cd⟩ := hf
  have hξ : f θ ∈ Ξ := hmaps hθ
  have hf_diff : DifferentiableAt ℝ f (finv (f θ)) :=
    (hf_cd.contDiffAt (hΘ.mem_nhds (hinv_maps hξ))).differentiableAt (by simp)
  have hfinv_diff : DifferentiableAt ℝ finv (f θ) :=
    (hfinv_cd.contDiffAt (hΞ.mem_nhds hξ)).differentiableAt (by simp)
  have hev : f ∘ finv =ᶠ[𝓝 (f θ)] id :=
    Filter.eventuallyEq_of_mem (hΞ.mem_nhds hξ) fun y hy ↦ hright hy
  have hcomp : (fderiv ℝ f (finv (f θ))).comp (fderiv ℝ finv (f θ)) =
      ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
    rw [← fderiv_comp (f θ) hf_diff hfinv_diff, hev.fderiv_eq, fderiv_id]
  rw [hleft hθ] at hcomp; rw [mfderiv_eq_fderiv]; intro w
  let v0 : Fin d → ℝ := fderiv ℝ finv (f θ) (NormedSpace.fromTangentSpace (f θ) w)
  refine ⟨(NormedSpace.fromTangentSpace θ).symm v0, ?_⟩
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hw := DFunLike.congr_fun hcomp (NormedSpace.fromTangentSpace (f θ) w)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.id_apply] at hw
  dsimp only [v0]; rw [hw]; exact (NormedSpace.fromTangentSpace (f θ)).symm_apply_apply w

/-- Given parametrisations `P, Q` of `M ⊆ Z` realized by smooth diffeomorphisms
`eP : P.domain ≃ₘ^∞ M` and `eQ : Q.domain ≃ₘ^∞ M`, `f = eP⁻¹ ∘ eQ` is a smooth diffeomorphism
`Q.domain → P.domain` satisfying `Q.map = P.map ∘ f` on `Q.domain`. -/
theorem IsSmoothDiffeomorphismOn.of_diffeomorph
    {M : Set Z} {d : ℕ} [ChartedSpace (Fin d → ℝ) M] (P Q : Parametrisation I M d)
    (eP : (⟨P.domain, P.isOpen_domain⟩ : TopologicalSpace.Opens (Fin d → ℝ))
      ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℝ), 𝓘(ℝ, Fin d → ℝ)⟯ M)
    (eQ : (⟨Q.domain, Q.isOpen_domain⟩ : TopologicalSpace.Opens (Fin d → ℝ))
      ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℝ), 𝓘(ℝ, Fin d → ℝ)⟯ M)
    (heP : ∀ ξ : (⟨P.domain, P.isOpen_domain⟩ : TopologicalSpace.Opens (Fin d → ℝ)),
      (eP ξ : Z) = P.map ξ.1)
    (heQ : ∀ θ : (⟨Q.domain, Q.isOpen_domain⟩ : TopologicalSpace.Opens (Fin d → ℝ)),
      (eQ θ : Z) = Q.map θ.1)
    [DecidablePred (· ∈ Q.domain)] :
    let f : (Fin d → ℝ) → (Fin d → ℝ) :=
      fun θ ↦ if hθ : θ ∈ Q.domain then (eP.symm (eQ ⟨θ, hθ⟩)).1 else 0
    IsSmoothDiffeomorphismOn f Q.domain P.domain ∧ EqOn Q.map (P.map ∘ f) Q.domain := by
  classical
  intro f
  let UP : TopologicalSpace.Opens (Fin d → ℝ) := ⟨P.domain, P.isOpen_domain⟩
  let UQ : TopologicalSpace.Opens (Fin d → ℝ) := ⟨Q.domain, Q.isOpen_domain⟩
  let finv : (Fin d → ℝ) → (Fin d → ℝ) :=
    fun ξ ↦ if hξ : ξ ∈ P.domain then (eQ.symm (eP ⟨ξ, hξ⟩)).1 else 0
  have hmaps : MapsTo f Q.domain P.domain := fun θ hθ ↦ by
    dsimp only [f]; rw [dite_of_pos hθ]; exact (eP.symm (eQ ⟨θ, hθ⟩)).2
  have hinv_maps : MapsTo finv P.domain Q.domain := fun ξ hξ ↦ by
    dsimp only [finv]; rw [dite_of_pos hξ]; exact (eQ.symm (eP ⟨ξ, hξ⟩)).2
  have hf_sub : ∀ {θ} (hθ : θ ∈ Q.domain), (⟨f θ, hmaps hθ⟩ : UP) = eP.symm (eQ ⟨θ, hθ⟩) :=
    fun hθ ↦ by ext; dsimp only [f]; rw [dite_of_pos hθ]
  refine ⟨⟨finv, hmaps, hinv_maps,
    fun θ hθ ↦ by
      dsimp only [finv]
      rw [dite_of_pos (hmaps hθ), hf_sub hθ, eP.apply_symm_apply, eQ.symm_apply_apply],
    fun ξ hξ ↦ by
      have hsub : (⟨finv ξ, hinv_maps hξ⟩ : UQ) = eQ.symm (eP ⟨ξ, hξ⟩) := by
        ext; dsimp only [finv]; rw [dite_of_pos hξ]
      dsimp only [f]; rw [dite_of_pos (hinv_maps hξ), hsub, eQ.apply_symm_apply,
        eP.symm_apply_apply],
    contDiffOn_of_diffeomorph_dite UQ UP (eQ.trans eP.symm),
    contDiffOn_of_diffeomorph_dite UP UQ (eP.trans eQ.symm)⟩, fun θ hθ ↦ ?_⟩
  simp only [Function.comp_apply]
  rw [← heP ⟨f θ, hmaps hθ⟩, hf_sub hθ, eP.apply_symm_apply, heQ ⟨θ, hθ⟩]

private theorem mfderiv_comp_eq_of_eqOn {M : Set Z} {d : ℕ}
    {P Q : Parametrisation I M d} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hf : IsSmoothDiffeomorphismOn f Q.domain P.domain)
    (heq : EqOn Q.map (P.map ∘ f) Q.domain) {θ : Fin d → ℝ} (hθ : θ ∈ Q.domain)
    (hξ : f θ ∈ P.domain) (v : TangentSpace 𝓘(ℝ, Fin d → ℝ) θ) :
    mfderiv 𝓘(ℝ, Fin d → ℝ) I Q.map θ v =
      mfderiv 𝓘(ℝ, Fin d → ℝ) I P.map (f θ) (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) f θ v) := by
  have ⟨_, _, _, _, _, hf_cd, _⟩ := hf
  have hQ_eq : mfderiv 𝓘(ℝ, Fin d → ℝ) I Q.map θ = mfderiv 𝓘(ℝ, Fin d → ℝ) I (P.map ∘ f) θ :=
    Filter.EventuallyEq.mfderiv_eq (Filter.eventuallyEq_of_mem (Q.isOpen_domain.mem_nhds hθ) heq)
  have hP_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) I P.map (f θ) :=
    (P.contMDiffOn_map.contMDiffAt (P.isOpen_domain.mem_nhds hξ)).mdifferentiableAt (by simp)
  have hf_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) f θ :=
    (hf_cd.contDiffAt (Q.isOpen_domain.mem_nhds hθ)).contMDiffAt.mdifferentiableAt (by simp)
  rw [hQ_eq, mfderiv_comp θ hP_md hf_md]; rfl

/-- Reparametrisation invariance on the parameter space implies reparametrisation invariance on the
model (Section 3.2, line 527). -/
theorem IsReparametrisationInvariantOnParamSpace.toIsReparametrisationInvariant
    {M : Set Z} {d : ℕ} {O : VectorRepresentation I M d}
    (hO : IsReparametrisationInvariantOnParamSpace I O) :
    IsReparametrisationInvariant I O := by
  intro P Q f hf heq θ hθ hξ
  rw [← hO P Q f hf heq θ hθ hξ]; exact mfderiv_comp_eq_of_eqOn I hf heq hθ hξ _

private theorem starProjection_mgradient_eq_of_eq [FiniteDimensional ℝ E] [IsManifold I 1 Z]
    [RiemannianBundle (fun p : Z ↦ TangentSpace I p)] (L : Z → ℝ) {p q : Z} (hpq : p = q)
    (S₁ : Submodule ℝ (TangentSpace I p)) (S₂ : Submodule ℝ (TangentSpace I q))
    (hS : ∀ v : E, (v : TangentSpace I p) ∈ S₁ ↔ (v : TangentSpace I q) ∈ S₂) :
    S₁.starProjection (TauCeti.Manifold.mgradient I L p) =
      S₂.starProjection (TauCeti.Manifold.mgradient I L q) := by
  subst hpq; have hS' : S₁ = S₂ := by ext v; exact hS v
  rw [hS']

/-- **Theorem 2 — pointwise form for arbitrary inner inverses**:
`dψ_θ(∇̃_θ L) = dφ_{f(θ)}(∇̃_{f(θ)} L)` whenever `ψ = φ ∘ f` on `Θ` and `f : Θ → Ξ` is a smooth
diffeomorphism. -/
theorem naturalParamGrad_isReparametrisationInvariant [FiniteDimensional ℝ E] [IsManifold I 1 Z]
    [RiemannianBundle (fun p : Z ↦ TangentSpace I p)] {d : ℕ} {φ ψ : (Fin d → ℝ) → Z}
    {Ξ Θ : Set (Fin d → ℝ)} (hΞ : IsOpen Ξ) (hΘ : IsOpen Θ)
    (hφ : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) I ∞ φ Ξ) {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hf : IsSmoothDiffeomorphismOn f Θ Ξ) (heq : EqOn ψ (φ ∘ f) Θ) {θ : Fin d → ℝ}
    (hθ : θ ∈ Θ) (L : Z → ℝ) {G_φ_pinv G_ψ_pinv : Matrix (Fin d) (Fin d) ℝ}
    (hG_φ : Matrix.IsInnerInverse (gramMatrix I φ (f θ)) G_φ_pinv)
    (hG_ψ : Matrix.IsInnerInverse (gramMatrix I ψ θ) G_ψ_pinv) :
    naturalParamGradOnModel I ψ L G_ψ_pinv θ =
      naturalParamGradOnModel I φ L G_φ_pinv (f θ) := by
  have ⟨_, hmaps, _, _, _, hf_cd, _⟩ := hf
  have hξ : f θ ∈ Ξ := hmaps hθ
  have hψ_eq_mf : mfderiv 𝓘(ℝ, Fin d → ℝ) I ψ θ = mfderiv 𝓘(ℝ, Fin d → ℝ) I (φ ∘ f) θ :=
    Filter.EventuallyEq.mfderiv_eq (Filter.eventuallyEq_of_mem (hΘ.mem_nhds hθ) heq)
  have hφ_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) I φ (f θ) :=
    (hφ.contMDiffAt (hΞ.mem_nhds hξ)).mdifferentiableAt (by simp)
  have hf_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) f θ :=
    (hf_cd.contDiffAt (hΘ.mem_nhds hθ)).contMDiffAt.mdifferentiableAt (by simp)
  have hsurj : Surjective (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) f θ) :=
    IsSmoothDiffeomorphismOn.surjective_mfderiv hf hΘ hΞ hθ
  have hcomp_mf : mfderiv 𝓘(ℝ, Fin d → ℝ) I (φ ∘ f) θ =
      (mfderiv 𝓘(ℝ, Fin d → ℝ) I φ (f θ)).comp (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) f θ) :=
    mfderiv_comp θ hφ_md hf_md
  have hspan_mem : ∀ v : E,
      (v : TangentSpace I (ψ θ)) ∈ Submodule.span ℝ (Set.range (pushforwardCoordVec I ψ θ)) ↔
      (v : TangentSpace I (φ (f θ))) ∈
        Submodule.span ℝ (Set.range (pushforwardCoordVec I φ (f θ))) := by
    intro v
    rw [span_range_pushforwardCoordVec_eq_range_mfderiv,
      span_range_pushforwardCoordVec_eq_range_mfderiv]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu⟩
      refine ⟨mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) f θ u, ?_⟩
      change (mfderiv 𝓘(ℝ, Fin d → ℝ) I φ (f θ))
        ((mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) f θ) u) = _
      rw [← ContinuousLinearMap.comp_apply, ← hcomp_mf, ← hψ_eq_mf]; exact hu
    · rintro ⟨u', hu'⟩
      obtain ⟨u, rfl⟩ := hsurj u'
      refine ⟨u, ?_⟩
      change (mfderiv 𝓘(ℝ, Fin d → ℝ) I ψ θ) u = _
      rw [hψ_eq_mf, hcomp_mf]; exact hu'
  rw [naturalParamGradOnModel_eq_starProjection I hG_ψ,
    naturalParamGradOnModel_eq_starProjection I hG_φ]
  exact starProjection_mgradient_eq_of_eq I L (heq hθ) _ _ hspan_mem

/-- **Theorem 2**: `naturalParamGradRepWith I M L d G_pinv` is reparametrisation
invariant on the model for any selector `G_pinv` of inner inverses of `gramMatrix I P.map ξ`. -/
theorem naturalParamGradRepWith_isReparametrisationInvariant [FiniteDimensional ℝ E]
    [IsManifold I 1 Z] [RiemannianBundle (fun p : Z ↦ TangentSpace I p)] (M : Set Z) (L : Z → ℝ)
    (d : ℕ) (G_pinv : Parametrisation I M d → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hG_pinv : ∀ P ξ, ξ ∈ P.domain → Matrix.IsInnerInverse (gramMatrix I P.map ξ) (G_pinv P ξ)) :
    IsReparametrisationInvariant I (naturalParamGradRepWith I M L d G_pinv) := by
  intro P Q f hf heq θ hθ hξ
  rw [naturalParamGradRepWith_apply, naturalParamGradRepWith_apply,
    mfderiv_naturalParamGrad_eq_naturalParamGradOnModel,
    mfderiv_naturalParamGrad_eq_naturalParamGradOnModel]
  exact naturalParamGrad_isReparametrisationInvariant I P.isOpen_domain Q.isOpen_domain
    P.contMDiffOn_map hf heq hθ L (hG_pinv P (f θ) hξ) (hG_pinv Q θ hθ)

/-- **Theorem 2**: The canonical Moore–Penrose natural parameter gradient
representation `naturalParamGradRep` is reparametrisation invariant on the model. -/
theorem naturalParamGradRep_isReparametrisationInvariant [FiniteDimensional ℝ E] [IsManifold I 1 Z]
    [RiemannianBundle (fun p : Z ↦ TangentSpace I p)] (M : Set Z) (L : Z → ℝ) (d : ℕ) :
    IsReparametrisationInvariant I (naturalParamGradRep I M L d) :=
  naturalParamGradRepWith_isReparametrisationInvariant I M L d
    (fun P ξ ↦ (gramMatrix I P.map ξ).pinv)
    (fun _ _ _ ↦ (Matrix.isMoorePenroseInverse_pinv _).isInnerInverse)

/-- **Definition 4** restricted to a class `C` of parametrisations. -/
abbrev IsParametrisationIndependentOn {M : Set Z} {d : ℕ}
    (O : VectorRepresentation I M d) (C : Set (Parametrisation I M d)) : Prop :=
  ∀ P ∈ C, ∀ Q ∈ C, ∀ (ξ : Fin d → ℝ) (hξ : ξ ∈ P.domain) (θ : Fin d → ℝ) (hθ : θ ∈ Q.domain),
    Q.map θ = P.map ξ →
      mfderiv 𝓘(ℝ, Fin d → ℝ) I Q.map θ (O Q θ hθ) =
        mfderiv 𝓘(ℝ, Fin d → ℝ) I P.map ξ (O P ξ hξ)

/-- **Definition 5** restricted to a class `C` of parametrisations. -/
abbrev IsReparametrisationInvariantOn {M : Set Z} {d : ℕ}
    (O : VectorRepresentation I M d) (C : Set (Parametrisation I M d)) : Prop :=
  ∀ P ∈ C, ∀ Q ∈ C, ∀ (f : (Fin d → ℝ) → (Fin d → ℝ)),
    IsSmoothDiffeomorphismOn f Q.domain P.domain → EqOn Q.map (P.map ∘ f) Q.domain →
    ∀ (θ : Fin d → ℝ) (hθ : θ ∈ Q.domain) (hξ : f θ ∈ P.domain),
      mfderiv 𝓘(ℝ, Fin d → ℝ) I Q.map θ (O Q θ hθ) =
        mfderiv 𝓘(ℝ, Fin d → ℝ) I P.map (f θ) (O P (f θ) hξ)

/-- **Definition 6** restricted to a class `C` of parametrisations. -/
abbrev IsReparametrisationInvariantOnParamSpaceOn {M : Set Z} {d : ℕ}
    (O : VectorRepresentation I M d) (C : Set (Parametrisation I M d)) : Prop :=
  ∀ P ∈ C, ∀ Q ∈ C, ∀ (f : (Fin d → ℝ) → (Fin d → ℝ)),
    IsSmoothDiffeomorphismOn f Q.domain P.domain → EqOn Q.map (P.map ∘ f) Q.domain →
    ∀ (θ : Fin d → ℝ) (hθ : θ ∈ Q.domain) (hξ : f θ ∈ P.domain),
      mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) f θ (O Q θ hθ) = O P (f θ) hξ

/-- **Remark 1 — abstract class version**: When
parametrisations are restricted to an injective class `C` connected by smooth diffeomorphisms,
Definitions 4 and 5 coincide on `C`. -/
theorem isParametrisationIndependent_iff_isReparametrisationInvariant_of_diffeoClass
    {M : Set Z} {d : ℕ} (O : VectorRepresentation I M d) (C : Set (Parametrisation I M d))
    (hinj : ∀ P ∈ C, InjOn P.map P.domain)
    (hconnect : ∀ P ∈ C, ∀ Q ∈ C, ∃ f : (Fin d → ℝ) → (Fin d → ℝ),
      IsSmoothDiffeomorphismOn f Q.domain P.domain ∧ EqOn Q.map (P.map ∘ f) Q.domain) :
    IsParametrisationIndependentOn I O C ↔ IsReparametrisationInvariantOn I O C := by
  refine ⟨fun hind P hP Q hQ f _ heq θ hθ hξ ↦ hind P hP Q hQ (f θ) hξ θ hθ (heq hθ),
    fun hrep P hP Q hQ ξ hξ θ hθ hpt ↦ ?_⟩
  obtain ⟨f, hf, heq⟩ := hconnect P hP Q hQ
  have ⟨_, hmaps, _, _, _, _, _⟩ := hf
  have hfeq : f θ = ξ := hinj P hP (hmaps hθ) hξ ((heq hθ).symm.trans hpt)
  subst hfeq; exact hrep P hP Q hQ f hf heq θ hθ (hmaps hθ)

/-- **Remark 1**: When `M` is a smooth manifold and
`C` consists of parametrisations realized by smooth diffeomorphisms onto `M`, Definitions 4 and 5
coincide on `C`. -/
theorem isParametrisationIndependent_iff_isReparametrisationInvariant_of_diffeo
    {M : Set Z} {d : ℕ} [ChartedSpace (Fin d → ℝ) M]
    (O : VectorRepresentation I M d) :
    let C : Set (Parametrisation I M d) :=
      {P | ∃ eP : (⟨P.domain, P.isOpen_domain⟩ : TopologicalSpace.Opens (Fin d → ℝ))
        ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℝ), 𝓘(ℝ, Fin d → ℝ)⟯ M,
        ∀ ξ : (⟨P.domain, P.isOpen_domain⟩ : TopologicalSpace.Opens (Fin d → ℝ)),
          (eP ξ : Z) = P.map ξ.1}
    IsParametrisationIndependentOn I O C ↔ IsReparametrisationInvariantOn I O C := by
  intro C
  refine isParametrisationIndependent_iff_isReparametrisationInvariant_of_diffeoClass I O C
    (fun P hP ξ₁ hξ₁ ξ₂ hξ₂ hmap ↦ ?_) (fun P hP Q hQ ↦ ?_)
  · obtain ⟨eP, heP⟩ := hP
    exact congr_arg Subtype.val
      (eP.injective (Subtype.ext ((heP ⟨ξ₁, hξ₁⟩).trans (hmap.trans (heP ⟨ξ₂, hξ₂⟩).symm))))
  · classical
    obtain ⟨eP, heP⟩ := hP; obtain ⟨eQ, heQ⟩ := hQ
    exact ⟨_, IsSmoothDiffeomorphismOn.of_diffeomorph I P Q eP eQ heP heQ⟩

/-- Congruence for `pushforwardCoordVec` when two parametrisations agree on an open set. -/
theorem pushforwardCoordVec_congr {d : ℕ} {ψ φ : (Fin d → ℝ) → Z} {Θ : Set (Fin d → ℝ)}
    (hΘ : IsOpen Θ) (heq : EqOn ψ φ Θ) {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (i : Fin d) :
    pushforwardCoordVec I ψ θ i = pushforwardCoordVec I φ θ i := by
  rw [pushforwardCoordVec_def, pushforwardCoordVec_def,
    (Filter.eventuallyEq_of_mem (hΘ.mem_nhds hθ) heq).mfderiv_eq, ContinuousLinearMap.comp_apply]
  rfl

/-- Congruence for `coordGrad` when two parametrisations agree on an open set. -/
theorem coordGrad_congr {d : ℕ} {ψ φ : (Fin d → ℝ) → Z} (L : Z → ℝ) {Θ : Set (Fin d → ℝ)}
    (hΘ : IsOpen Θ) (heq : EqOn ψ φ Θ) {θ : Fin d → ℝ} (hθ : θ ∈ Θ) :
    coordGrad I ψ L θ = coordGrad I φ L θ := by
  ext i; rw [coordGrad_apply, coordGrad_apply, heq hθ, pushforwardCoordVec_congr I hΘ heq hθ i]

private theorem gramMatrix_eq_of_eq [RiemannianBundle (fun p : Z ↦ TangentSpace I p)]
    {d : ℕ} {p q : Z} (hpq : p = q) (u : Fin d → TangentSpace I p)
    (v : Fin d → TangentSpace I q) (huv : ∀ i, (u i : E) = (v i : E)) :
    Matrix.of (fun i j ↦ ⟪u i, u j⟫_ℝ) = Matrix.of (fun i j ↦ ⟪v i, v j⟫_ℝ) := by
  subst hpq; congr 1; ext i j; congr 1 <;> exact huv _

/-- Congruence for `gramMatrix` when two parametrisations agree on an open set. -/
theorem gramMatrix_congr [RiemannianBundle (fun p : Z ↦ TangentSpace I p)]
    {d : ℕ} {ψ φ : (Fin d → ℝ) → Z} {Θ : Set (Fin d → ℝ)}
    (hΘ : IsOpen Θ) (heq : EqOn ψ φ Θ) {θ : Fin d → ℝ} (hθ : θ ∈ Θ) :
    gramMatrix I ψ θ = gramMatrix I φ θ :=
  gramMatrix_eq_of_eq I (heq hθ) _ _ fun i ↦ pushforwardCoordVec_congr I hΘ heq hθ i

/-- Equation (26): under `ψ = φ ∘ f`, `∂_i^ψ(θ) = ∑ j, F_{ij}(θ) ∂_j^φ(f(θ))`. -/
theorem pushforwardCoordVec_comp {d : ℕ} {φ : (Fin d → ℝ) → Z} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {θ : Fin d → ℝ} (hφ : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) I φ (f θ))
    (hf : DifferentiableAt ℝ f θ) (i : Fin d) :
    pushforwardCoordVec I (φ ∘ f) θ i =
      ∑ j : Fin d, jacobianMatrix f θ i j • pushforwardCoordVec I φ (f θ) j := by
  rw [pushforwardCoordVec_def, mfderiv_comp θ hφ hf.mdifferentiableAt,
    ContinuousLinearMap.comp_apply, mfderiv_apply_eq_sum_pushforwardCoordVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfd : NormedSpace.fromTangentSpace (f θ)
      (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) f θ
        ((NormedSpace.fromTangentSpace θ).symm (Pi.single i 1))) =
      fderiv ℝ f θ (Pi.single i 1) := by rw [mfderiv_eq_fderiv]; simp
  rw [hfd, jacobianMatrix_apply]

/-- Equation (27): under `ψ = φ ∘ f`, `∇_θ L = F(θ) *ᵥ ∇_{f(θ)} L`. -/
theorem coordGrad_comp {d : ℕ} {φ : (Fin d → ℝ) → Z} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (L : Z → ℝ) {θ : Fin d → ℝ} (hφ : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) I φ (f θ))
    (hf : DifferentiableAt ℝ f θ) :
    coordGrad I (φ ∘ f) L θ = jacobianMatrix f θ *ᵥ coordGrad I φ L (f θ) := by
  ext i
  rw [coordGrad_apply, Function.comp_apply, pushforwardCoordVec_comp I hφ hf i, map_sum,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul, smul_eq_mul]; rfl

/-- Equation (28): under `ψ = φ ∘ f`, `G_{φ ∘ f}(θ) = F(θ) * G_φ(f(θ)) * F(θ)ᵀ`. -/
theorem gramMatrix_comp [RiemannianBundle (fun p : Z ↦ TangentSpace I p)]
    {d : ℕ} {φ : (Fin d → ℝ) → Z} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {θ : Fin d → ℝ} (hφ : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) I φ (f θ))
    (hf : DifferentiableAt ℝ f θ) :
    gramMatrix I (φ ∘ f) θ =
      jacobianMatrix f θ * gramMatrix I φ (f θ) * (jacobianMatrix f θ)ᵀ := by
  ext i k
  simp only [gramMatrix_apply, pushforwardCoordVec_comp I hφ hf, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Equations (29)–(31): the coordinate vector in `T_ξ Ξ` of `df_θ(∇̃_θ L)` is
`y_Θ = F(θ)ᵀ *ᵥ (G_ψ_pinv *ᵥ (F(θ) *ᵥ ∇_ξ L))`. -/
theorem paramSpacePushforward_formula {d : ℕ} {φ : (Fin d → ℝ) → Z}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} (L : Z → ℝ) (G_ψ_pinv : Matrix (Fin d) (Fin d) ℝ)
    {θ : Fin d → ℝ} (hφ : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) I φ (f θ))
    (hf : DifferentiableAt ℝ f θ) :
    NormedSpace.fromTangentSpace (f θ)
      (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) f θ (naturalParamGrad I (φ ∘ f) L G_ψ_pinv θ)) =
      (jacobianMatrix f θ)ᵀ *ᵥ (G_ψ_pinv *ᵥ (jacobianMatrix f θ *ᵥ coordGrad I φ L (f θ))) := by
  rw [naturalParamGrad_def, coordGrad_comp I L hφ hf, mfderiv_eq_fderiv]
  ext j
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hw : ∀ w : Fin d → ℝ, w = ∑ i : Fin d, w i • (Pi.single i (1 : ℝ) : Fin d → ℝ) := fun w ↦ by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw (G_ψ_pinv *ᵥ (jacobianMatrix f θ *ᵥ coordGrad I φ L (f θ))), map_sum]
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- **Equations (29)–(31), Section 3.2**: with the Moore–Penrose pseudoinverse
`G_{φ ∘ f}(θ)⁺ = (F(θ) G_φ(ξ) F(θ)ᵀ)⁺`, the coordinate vector in `T_ξ Ξ` of `df_θ(∇̃_θ L)` is
`F(θ)ᵀ *ᵥ ((F(θ) * G_φ(ξ) * F(θ)ᵀ)⁺ *ᵥ (F(θ) *ᵥ ∇_ξ L))`. -/
theorem fromTangentSpace_mfderiv_naturalParamGrad_comp_eq
    [RiemannianBundle (fun p : Z ↦ TangentSpace I p)] {d : ℕ} {φ : (Fin d → ℝ) → Z}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} (L : Z → ℝ) {θ : Fin d → ℝ}
    (hφ : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) I φ (f θ)) (hf : DifferentiableAt ℝ f θ) :
    let F := jacobianMatrix f θ
    let ξ := f θ
    NormedSpace.fromTangentSpace ξ
      (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) f θ
        (naturalParamGrad I (φ ∘ f) L (gramMatrix I (φ ∘ f) θ).pinv θ)) =
      Fᵀ *ᵥ ((F * gramMatrix I φ ξ * Fᵀ).pinv *ᵥ (F *ᵥ coordGrad I φ L ξ)) := by
  intro F ξ
  rw [paramSpacePushforward_formula I L _ hφ hf, gramMatrix_comp I hφ hf]

private theorem jacobianMatrix_mul_eq_one_of_comp {d : ℕ} {g h : (Fin d → ℝ) → (Fin d → ℝ)}
    {x y : Fin d → ℝ}
    (hcomp : (fderiv ℝ g y).comp (fderiv ℝ h x) = ContinuousLinearMap.id ℝ (Fin d → ℝ)) :
    jacobianMatrix h x * jacobianMatrix g y = 1 := by
  ext i k
  have h1 := congr_fun (DFunLike.congr_fun hcomp (Pi.single i 1)) k
  have hexp : fderiv ℝ h x (Pi.single i 1) =
      ∑ j : Fin d, jacobianMatrix h x i j • (Pi.single j (1 : ℝ) : Fin d → ℝ) := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  rw [ContinuousLinearMap.comp_apply, hexp, map_sum, ContinuousLinearMap.id_apply] at h1
  simpa [Matrix.mul_apply, Finset.sum_apply, Pi.single_apply, Matrix.one_apply,
    eq_comm, mul_comm] using h1

/-- For a smooth diffeomorphism `f : Θ → Ξ` (`θ ∈ Θ`, `ξ = f θ`), the Jacobian matrices of `f` at
`θ` and `finv` at `f θ` are two-sided inverses. -/
theorem jacobianMatrix_mul_inv_eq_one {d : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {Θ Ξ : Set (Fin d → ℝ)} (hf : IsSmoothDiffeomorphismOn f Θ Ξ)
    (hΘ : IsOpen Θ) (hΞ : IsOpen Ξ) {θ : Fin d → ℝ} (hθ : θ ∈ Θ) :
    ∃ finv : (Fin d → ℝ) → (Fin d → ℝ),
      jacobianMatrix f θ * jacobianMatrix finv (f θ) = 1 ∧
      jacobianMatrix finv (f θ) * jacobianMatrix f θ = 1 := by
  have ⟨finv, hmaps, hinv_maps, hleft, hright, hf_cd, hfinv_cd⟩ := hf
  have hξ : f θ ∈ Ξ := hmaps hθ
  have hf_diff : DifferentiableAt ℝ f θ :=
    (hf_cd.contDiffAt (hΘ.mem_nhds hθ)).differentiableAt (by simp)
  have hf_diff' : DifferentiableAt ℝ f (finv (f θ)) :=
    (hf_cd.contDiffAt (hΘ.mem_nhds (hinv_maps hξ))).differentiableAt (by simp)
  have hfinv_diff : DifferentiableAt ℝ finv (f θ) :=
    (hfinv_cd.contDiffAt (hΞ.mem_nhds hξ)).differentiableAt (by simp)
  have hev1 : finv ∘ f =ᶠ[𝓝 θ] id :=
    Filter.eventuallyEq_of_mem (hΘ.mem_nhds hθ) fun x hx ↦ hleft hx
  have hev2 : f ∘ finv =ᶠ[𝓝 (f θ)] id :=
    Filter.eventuallyEq_of_mem (hΞ.mem_nhds hξ) fun x hx ↦ hright hx
  have hchain1 : (fderiv ℝ finv (f θ)).comp (fderiv ℝ f θ) =
      ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
    rw [← fderiv_comp θ hfinv_diff hf_diff, hev1.fderiv_eq, fderiv_id]
  have hchain2 : (fderiv ℝ f (finv (f θ))).comp (fderiv ℝ finv (f θ)) =
      ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
    rw [← fderiv_comp (f θ) hf_diff' hfinv_diff, hev2.fderiv_eq, fderiv_id]
  rw [hleft hθ] at hchain2
  exact ⟨finv, jacobianMatrix_mul_eq_one_of_comp hchain1,
    jacobianMatrix_mul_eq_one_of_comp hchain2⟩

private theorem mulVec_pinv_conjugate_eq {d : ℕ} {F Finv G : Matrix (Fin d) (Fin d) ℝ}
    {b : Fin d → ℝ} (hFinvF : Finv * F = 1) (hb : b ∈ LinearMap.range G.mulVecLin) :
    (F * G * Fᵀ) *ᵥ ((F * G * Fᵀ).pinv *ᵥ (F *ᵥ b)) = F *ᵥ b := by
  obtain ⟨c, hc⟩ := hb
  rw [Matrix.mulVecLin_apply] at hc
  refine mulVec_self_of_mem_range_of_isInnerInverse
    (Matrix.isMoorePenroseInverse_pinv (F * G * Fᵀ)).isInnerInverse ⟨Finvᵀ *ᵥ c, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc (F * G) Fᵀ Finvᵀ,
    ← Matrix.transpose_mul, hFinvF, Matrix.transpose_one, Matrix.mul_one, ← Matrix.mulVec_mulVec,
      hc]

/-- **Equation (33), Section 3.2**:
`y_Θ = Fᵀ *ᵥ ((F * G_φ(ξ) * Fᵀ).pinv *ᵥ (F *ᵥ ∇_ξ L))` solves `G_φ(ξ) *ᵥ y_Θ = ∇_ξ L` and
uniquely minimizes `‖(Fᵀ)⁻¹ *ᵥ y‖₂` among all solutions. -/
theorem paramSpacePushforward_weighted_min_norm [FiniteDimensional ℝ E] [IsManifold I 1 Z]
    [RiemannianBundle (fun p : Z ↦ TangentSpace I p)] {d : ℕ} (φ : (Fin d → ℝ) → Z)
    {Ξ Θ : Set (Fin d → ℝ)} (hΞ : IsOpen Ξ) (hΘ : IsOpen Θ)
    {f : (Fin d → ℝ) → (Fin d → ℝ)} (hf : IsSmoothDiffeomorphismOn f Θ Ξ)
    {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (L : Z → ℝ) :
    let F := jacobianMatrix f θ
    let ξ := f θ
    let y_Θ := Fᵀ *ᵥ ((F * gramMatrix I φ ξ * Fᵀ).pinv *ᵥ (F *ᵥ coordGrad I φ L ξ))
    gramMatrix I φ ξ *ᵥ y_Θ = coordGrad I φ L ξ ∧
      ∀ (Finv : Matrix (Fin d) (Fin d) ℝ), F * Finv = 1 → Finv * F = 1 →
        ∀ (y : Fin d → ℝ), gramMatrix I φ ξ *ᵥ y = coordGrad I φ L ξ →
          ‖WithLp.toLp 2 (Finvᵀ *ᵥ y_Θ)‖ ≤ ‖WithLp.toLp 2 (Finvᵀ *ᵥ y)‖ ∧
            (‖WithLp.toLp 2 (Finvᵀ *ᵥ y)‖ = ‖WithLp.toLp 2 (Finvᵀ *ᵥ y_Θ)‖ ↔ y = y_Θ) := by
  intro F ξ y_Θ
  obtain ⟨finv, hFFinv, hFinvF⟩ := jacobianMatrix_mul_inv_eq_one hf hΘ hΞ hθ
  have hF_inj : Function.Injective F.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ⟨⟨F, jacobianMatrix finv ξ, hFFinv, hFinvF⟩, rfl⟩
  let G := gramMatrix I φ ξ
  let x₀ := (F * G * Fᵀ).pinv *ᵥ (F *ᵥ coordGrad I φ L ξ)
  have hx₀ : (F * G * Fᵀ) *ᵥ x₀ = F *ᵥ coordGrad I φ L ξ :=
    mulVec_pinv_conjugate_eq hFinvF (coordGrad_mem_range_gramMatrix I φ L ξ)
  have hGy : G *ᵥ y_Θ = coordGrad I φ L ξ := by
    apply hF_inj; have hyΘ_x₀ : y_Θ = Fᵀ *ᵥ x₀ := rfl
    rw [hyΘ_x₀, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; exact hx₀
  refine ⟨hGy, fun Finv h1 h2 y hy ↦ ?_⟩
  have hFinvT_FT : Finvᵀ * Fᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  have hFT_FinvT : Fᵀ * Finvᵀ = 1 := by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]
  have hyΘ_eq : Finvᵀ *ᵥ y_Θ = x₀ := by
    dsimp only [y_Θ, x₀]; rw [Matrix.mulVec_mulVec, hFinvT_FT, Matrix.one_mulVec]
  have hFGF_y : (F * G * Fᵀ) *ᵥ (Finvᵀ *ᵥ y) = F *ᵥ coordGrad I φ L ξ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (F * G) Fᵀ Finvᵀ, hFT_FinvT, Matrix.mul_one]
    dsimp only [G]; rw [← Matrix.mulVec_mulVec, hy]
  rw [hyΘ_eq]; refine ⟨pinv_mulVec_norm_le (F * G * Fᵀ) hFGF_y, ?_⟩
  rw [pinv_mulVec_norm_eq_iff (F * G * Fᵀ) hFGF_y]; change Finvᵀ *ᵥ y = x₀ ↔ y = y_Θ; rw [← hyΘ_eq]
  exact ⟨fun h ↦ by simpa [Matrix.mulVec_mulVec, hFT_FinvT] using congr_arg (Fᵀ *ᵥ ·) h,
    fun h ↦ congr_arg (Finvᵀ *ᵥ ·) h⟩

/-- **Equation (36), Section 3.2**: `y_Ξ = G_φ(ξ)⁺ *ᵥ ∇_ξ L` solves
`G_φ(ξ) *ᵥ y_Ξ = ∇_ξ L` and uniquely minimizes `‖y‖₂` among all solutions. -/
theorem coordGrad_min_norm [FiniteDimensional ℝ E] [IsManifold I 1 Z]
    [RiemannianBundle (fun p : Z ↦ TangentSpace I p)] {d : ℕ} (φ : (Fin d → ℝ) → Z)
    (L : Z → ℝ) (ξ : Fin d → ℝ) :
    let y_Ξ := (gramMatrix I φ ξ).pinv *ᵥ coordGrad I φ L ξ
    gramMatrix I φ ξ *ᵥ y_Ξ = coordGrad I φ L ξ ∧
      ∀ (y : Fin d → ℝ), gramMatrix I φ ξ *ᵥ y = coordGrad I φ L ξ →
        ‖WithLp.toLp 2 y_Ξ‖ ≤ ‖WithLp.toLp 2 y‖ ∧
          (‖WithLp.toLp 2 y‖ = ‖WithLp.toLp 2 y_Ξ‖ ↔ y = y_Ξ) := by
  intro y_Ξ
  exact ⟨mulVec_self_of_mem_range_of_isInnerInverse
      (Matrix.isMoorePenroseInverse_pinv _).isInnerInverse
      (coordGrad_mem_range_gramMatrix I φ L ξ),
    fun y hy ↦ ⟨pinv_mulVec_norm_le _ hy, pinv_mulVec_norm_eq_iff _ hy⟩⟩

/-- **Remark (lines 585–587), pushforward norm**: `‖(Fᵀ)⁻¹ *ᵥ (Fᵀ *ᵥ w)‖₂ = ‖w‖₂`. -/
theorem pushforward_norm_eq {d : ℕ} {F Finv : Matrix (Fin d) (Fin d) ℝ}
    (hFFinv : F * Finv = 1) (w : Fin d → ℝ) :
    ‖WithLp.toLp 2 (Finvᵀ *ᵥ (Fᵀ *ᵥ w))‖ = ‖WithLp.toLp 2 w‖ := by
  have hFinvT_FT : Finvᵀ * Fᵀ = 1 := by rw [← Matrix.transpose_mul, hFFinv, Matrix.transpose_one]
  rw [Matrix.mulVec_mulVec, hFinvT_FT, Matrix.one_mulVec]

/-- **Remark (lines 585–587), weighted inner-product equivalence**:
`y_Θ = Fᵀ *ᵥ ((G_φ(ξ) * Fᵀ).pinv *ᵥ ∇_ξ L)`. -/
theorem paramSpacePushforward_eq_pushforwardInner_pinv [FiniteDimensional ℝ E] [IsManifold I 1 Z]
    [RiemannianBundle (fun p : Z ↦ TangentSpace I p)] {d : ℕ} (φ : (Fin d → ℝ) → Z)
    {Ξ Θ : Set (Fin d → ℝ)} (hΞ : IsOpen Ξ) (hΘ : IsOpen Θ)
    {f : (Fin d → ℝ) → (Fin d → ℝ)} (hf : IsSmoothDiffeomorphismOn f Θ Ξ)
    {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (L : Z → ℝ) :
    let F := jacobianMatrix f θ
    let ξ := f θ
    let y_Θ := Fᵀ *ᵥ ((F * gramMatrix I φ ξ * Fᵀ).pinv *ᵥ (F *ᵥ coordGrad I φ L ξ))
    y_Θ = Fᵀ *ᵥ ((gramMatrix I φ ξ * Fᵀ).pinv *ᵥ coordGrad I φ L ξ) := by
  intro F ξ y_Θ
  obtain ⟨finv, hFFinv, hFinvF⟩ := jacobianMatrix_mul_inv_eq_one hf hΘ hΞ hθ
  let Finv := jacobianMatrix finv ξ
  have hF_inj : Function.Injective F.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ⟨⟨F, Finv, hFFinv, hFinvF⟩, rfl⟩
  have hFT_FinvT : Fᵀ * Finvᵀ = 1 := by rw [← Matrix.transpose_mul, hFinvF, Matrix.transpose_one]
  let G := gramMatrix I φ ξ; let b := coordGrad I φ L ξ
  let x₁ := (F * G * Fᵀ).pinv *ᵥ (F *ᵥ b); let x₂ := (G * Fᵀ).pinv *ᵥ b
  obtain ⟨c, hc⟩ := coordGrad_mem_range_gramMatrix I φ L ξ
  rw [Matrix.mulVecLin_apply] at hc
  have hx₂_eq : (G * Fᵀ) *ᵥ x₂ = b :=
    mulVec_self_of_mem_range_of_isInnerInverse
      (Matrix.isMoorePenroseInverse_pinv (G * Fᵀ)).isInnerInverse ⟨Finvᵀ *ᵥ c, by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc G Fᵀ Finvᵀ,
          hFT_FinvT, Matrix.mul_one, hc]⟩
  have hFGF_x₂ : (F * G * Fᵀ) *ᵥ x₂ = F *ᵥ b := by
    rw [Matrix.mul_assoc F G Fᵀ, ← Matrix.mulVec_mulVec, hx₂_eq]
  have hx₁_eq : (G * Fᵀ) *ᵥ x₁ = b := by
    apply hF_inj; rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc F G Fᵀ]
    exact mulVec_pinv_conjugate_eq hFinvF (coordGrad_mem_range_gramMatrix I φ L ξ)
  have hnorm_eq : ‖WithLp.toLp 2 x₁‖ = ‖WithLp.toLp 2 x₂‖ :=
    le_antisymm (pinv_mulVec_norm_le (F * G * Fᵀ) hFGF_x₂) (pinv_mulVec_norm_le (G * Fᵀ) hx₁_eq)
  exact congr_arg (Fᵀ *ᵥ ·) ((pinv_mulVec_norm_eq_iff (G * Fᵀ) hx₁_eq).mp hnorm_eq)

/-- **Equations (37)–(39), Section 3.2**: `G_φ(ξ) *ᵥ (y_Θ - y_Ξ) = 0`,
`∑ i, (y_Θ i - y_Ξ i) • ∂_i^φ(ξ) = 0`, and `dφ_ξ(df_θ ∇̃_θ L - ∇̃_ξ L) = 0`. -/
theorem paramSpaceDiff_vanishes_on_model [FiniteDimensional ℝ E] [IsManifold I 1 Z]
    [RiemannianBundle (fun p : Z ↦ TangentSpace I p)] {d : ℕ} (φ : (Fin d → ℝ) → Z)
    {Ξ Θ : Set (Fin d → ℝ)} (hΞ : IsOpen Ξ) (hΘ : IsOpen Θ)
    (hφ : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) I ∞ φ Ξ) {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hf : IsSmoothDiffeomorphismOn f Θ Ξ) {θ : Fin d → ℝ} (hθ : θ ∈ Θ) (L : Z → ℝ) :
    let F := jacobianMatrix f θ
    let ξ := f θ
    let y_Θ := Fᵀ *ᵥ ((F * gramMatrix I φ ξ * Fᵀ).pinv *ᵥ (F *ᵥ coordGrad I φ L ξ))
    let y_Ξ := (gramMatrix I φ ξ).pinv *ᵥ coordGrad I φ L ξ
    gramMatrix I φ ξ *ᵥ (y_Θ - y_Ξ) = 0 ∧
      ∑ i : Fin d, (y_Θ i - y_Ξ i) • pushforwardCoordVec I φ ξ i = 0 ∧
      mfderiv 𝓘(ℝ, Fin d → ℝ) I φ ξ
        (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) f θ
          (naturalParamGrad I (φ ∘ f) L (gramMatrix I (φ ∘ f) θ).pinv θ) -
        naturalParamGrad I φ L (gramMatrix I φ ξ).pinv ξ) = 0 := by
  intro F ξ y_Θ y_Ξ
  have hGdiff : gramMatrix I φ ξ *ᵥ (y_Θ - y_Ξ) = 0 := by
    rw [Matrix.mulVec_sub, (paramSpacePushforward_weighted_min_norm I φ hΞ hΘ hf hθ L).1,
      (coordGrad_min_norm I φ L ξ).1, sub_self]
  have hsum_zero : ∑ i : Fin d, (y_Θ i - y_Ξ i) • pushforwardCoordVec I φ ξ i = 0 := by
    let v := ∑ i : Fin d, (y_Θ i - y_Ξ i) • pushforwardCoordVec I φ ξ i
    have hcalc : ⟪v, v⟫_ℝ = (y_Θ - y_Ξ) ⬝ᵥ (gramMatrix I φ ξ *ᵥ (y_Θ - y_Ξ)) := by
      simp only [v, dotProduct, Matrix.mulVec, gramMatrix_apply, Pi.sub_apply, sum_inner,
        inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]; ring
    exact inner_self_eq_zero.mp (by rw [hcalc, hGdiff, dotProduct_zero])
  have ⟨_, hmaps, _, _, _, hf_cd, _⟩ := hf
  have hφ_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) I φ ξ :=
    (hφ.contMDiffAt (hΞ.mem_nhds (hmaps hθ))).mdifferentiableAt (by simp)
  have hf_diff : DifferentiableAt ℝ f θ :=
    (hf_cd.contDiffAt (hΘ.mem_nhds hθ)).differentiableAt (by simp)
  have hcoord_diff : NormedSpace.fromTangentSpace ξ
      (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) f θ
        (naturalParamGrad I (φ ∘ f) L (gramMatrix I (φ ∘ f) θ).pinv θ) -
      naturalParamGrad I φ L (gramMatrix I φ ξ).pinv ξ) = y_Θ - y_Ξ := by
    rw [map_sub, paramSpacePushforward_formula I L _ hφ_md hf_diff,
      gramMatrix_comp I hφ_md hf_diff, naturalParamGrad_def, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨hGdiff, hsum_zero, ?_⟩
  rw [mfderiv_apply_eq_sum_pushforwardCoordVec, hcoord_diff]; exact hsum_zero

/-- **Section 3.2 (line 527)**: When `dφ_ξ` is injective on `C`, `naturalParamGradRep` satisfies
reparametrisation invariance on the parameter space on `C`. -/
theorem naturalParamGrad_reparametrisationInvariantOnParamSpace_of_injective
    [FiniteDimensional ℝ E] [IsManifold I 1 Z] [RiemannianBundle (fun p : Z ↦ TangentSpace I p)]
    (M : Set Z) (L : Z → ℝ) (d : ℕ) (C : Set (Parametrisation I M d))
    (hinj_diff : ∀ P ∈ C, ∀ ξ ∈ P.domain, Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) I P.map ξ)) :
    IsReparametrisationInvariantOnParamSpaceOn I (naturalParamGradRep I M L d) C := by
  intro P hP Q _ f hf heq θ hθ hξ
  have hrep := naturalParamGradRep_isReparametrisationInvariant I M L d P Q f hf heq θ hθ hξ
  exact hinj_diff P hP (f θ) hξ ((mfderiv_comp_eq_of_eqOn I hf heq hθ hξ _).symm.trans hrep)

/-- **Section 3.2 (line 527)**: When `M` is a smooth manifold and `C` consists of immersive
parametrisations realized by smooth diffeomorphisms onto `M`, Definitions 4, 5, and 6 coincide
on `C`. -/
theorem isReparametrisationInvariantOnParamSpace_iff_of_diffeo
    {M : Set Z} {d : ℕ} [ChartedSpace (Fin d → ℝ) M]
    (O : VectorRepresentation I M d) :
    let C : Set (Parametrisation I M d) :=
      {P | (∃ eP : (⟨P.domain, P.isOpen_domain⟩ : TopologicalSpace.Opens (Fin d → ℝ))
            ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℝ), 𝓘(ℝ, Fin d → ℝ)⟯ M,
          ∀ ξ : (⟨P.domain, P.isOpen_domain⟩ : TopologicalSpace.Opens (Fin d → ℝ)),
            (eP ξ : Z) = P.map ξ.1) ∧
        ∀ ξ ∈ P.domain, Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) I P.map ξ)}
    (IsParametrisationIndependentOn I O C ↔ IsReparametrisationInvariantOn I O C) ∧
      (IsReparametrisationInvariantOn I O C ↔
        IsReparametrisationInvariantOnParamSpaceOn I O C) := by
  intro C
  refine ⟨?_, ?_⟩
  · refine isParametrisationIndependent_iff_isReparametrisationInvariant_of_diffeoClass I O C
      (fun P hP ξ₁ hξ₁ ξ₂ hξ₂ hmap ↦ ?_) (fun P hP Q hQ ↦ ?_)
    · obtain ⟨⟨eP, heP⟩, _⟩ := hP
      exact congr_arg Subtype.val
        (eP.injective (Subtype.ext ((heP ⟨ξ₁, hξ₁⟩).trans (hmap.trans (heP ⟨ξ₂, hξ₂⟩).symm))))
    · classical
      obtain ⟨⟨eP, heP⟩, _⟩ := hP; obtain ⟨⟨eQ, heQ⟩, _⟩ := hQ
      exact ⟨_, IsSmoothDiffeomorphismOn.of_diffeomorph I P Q eP eQ heP heQ⟩
  · exact ⟨fun hrep P hP Q _ f hf heq θ hθ hξ ↦
        hP.2 (f θ) hξ ((mfderiv_comp_eq_of_eqOn I hf heq hθ hξ _).symm.trans
          (hrep P hP Q ‹_› f hf heq θ hθ hξ)),
      fun hparam P hP Q hQ f hf heq θ hθ hξ ↦ by
        rw [← hparam P hP Q hQ f hf heq θ hθ hξ]; exact mfderiv_comp_eq_of_eqOn I hf heq hθ hξ _⟩

private theorem mfderiv_injective_of_diffeomorph_smoothEmbedding
    {M : Set Z} {d : ℕ} [ChartedSpace (Fin d → ℝ) M]
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) I ∞ (Subtype.val : M → Z))
    (P : Parametrisation I M d)
    (eP : (⟨P.domain, P.isOpen_domain⟩ : TopologicalSpace.Opens (Fin d → ℝ))
      ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℝ), 𝓘(ℝ, Fin d → ℝ)⟯ M)
    (heP : ∀ ξ : (⟨P.domain, P.isOpen_domain⟩ : TopologicalSpace.Opens (Fin d → ℝ)),
      (eP ξ : Z) = P.map ξ.1)
    {ξ : Fin d → ℝ} (hξ : ξ ∈ P.domain) :
    Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) I P.map ξ) := by
  let UP : TopologicalSpace.Opens (Fin d → ℝ) := ⟨P.domain, P.isOpen_domain⟩
  let x : UP := ⟨ξ, hξ⟩
  have hcomp_eq : (Subtype.val : M → Z) ∘ eP = P.map ∘ (Subtype.val : UP → Fin d → ℝ) :=
    funext heP
  have hval_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) I (Subtype.val : M → Z) (eP x) :=
    (hEmb.contMDiff (eP x)).mdifferentiableAt (by simp)
  have heP_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) eP x :=
    (eP.contMDiff x).mdifferentiableAt (by simp)
  have heP_symm_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) eP.symm (eP x) :=
    (eP.symm.contMDiff (eP x)).mdifferentiableAt (by simp)
  have heP_left_inv : (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) eP.symm (eP x)).comp
      (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) eP x) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Fin d → ℝ) x) := by
    rw [← mfderiv_comp x heP_symm_md heP_md]
    have hinv_id : eP.symm ∘ eP = id := funext fun y ↦ eP.symm_apply_apply y
    rw [hinv_id, mfderiv_id]
  have heP_inj : Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) eP x) := by
    intro u v huv
    have h1 := DFunLike.congr_fun heP_left_inv u
    have h2 := DFunLike.congr_fun heP_left_inv v
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at h1 h2
    change (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) eP.symm (eP x))
      ((mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) eP x) u) = u at h1
    change (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) eP.symm (eP x))
      ((mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) eP x) v) = v at h2
    rw [← h1, ← h2, huv]
  have h_lhs_inj : Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) I ((Subtype.val : M → Z) ∘ eP) x) := by
    rw [mfderiv_comp x hval_md heP_md]
    exact (hEmb.isImmersion.mfderiv_injective (by simp) (eP x)).comp heP_inj
  have hP_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) I P.map ξ :=
    (P.contMDiffOn_map.contMDiffAt (P.isOpen_domain.mem_nhds hξ)).mdifferentiableAt (by simp)
  have hsub_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
      (Subtype.val : UP → Fin d → ℝ) x :=
    (contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp)
  have hsub_inv :=
    (TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, Fin d → ℝ)) (n := 1) x).isInvertible_mfderiv
      one_ne_zero
  intro u v huv
  let L_sub := mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (Subtype.val : UP → Fin d → ℝ) x
  have hu : L_sub (L_sub.inverse u) = u := hsub_inv.self_apply_inverse u
  have hv : L_sub (L_sub.inverse v) = v := hsub_inv.self_apply_inverse v
  have h_rhs_eq : mfderiv 𝓘(ℝ, Fin d → ℝ) I (P.map ∘ (Subtype.val : UP → Fin d → ℝ)) x
      (L_sub.inverse u) =
      mfderiv 𝓘(ℝ, Fin d → ℝ) I (P.map ∘ (Subtype.val : UP → Fin d → ℝ)) x (L_sub.inverse v) := by
    rw [mfderiv_comp x hP_md hsub_md]
    change mfderiv 𝓘(ℝ, Fin d → ℝ) I P.map ξ (L_sub (L_sub.inverse u)) =
      mfderiv 𝓘(ℝ, Fin d → ℝ) I P.map ξ (L_sub (L_sub.inverse v))
    rw [hu, hv, huv]
  rw [← hcomp_eq] at h_rhs_eq
  have h_eq_inv := h_lhs_inj h_rhs_eq
  rw [← hu, ← hv, h_eq_inv]

/-- **Section 3.2 (line 527)**: When `M ⊆ Z` is a smooth manifold with smooth embedding
`Subtype.val : M → Z` and `C` consists of parametrisations realized by smooth diffeomorphisms onto
`M`, the canonical Moore–Penrose natural parameter gradient representation `naturalParamGradRep`
satisfies reparametrisation invariance on the parameter space on `C`. -/
theorem naturalParamGradRep_reparametrisationInvariantOnParamSpace_of_smoothEmbedding
    [FiniteDimensional ℝ E] [IsManifold I 1 Z] [RiemannianBundle (fun p : Z ↦ TangentSpace I p)]
    {M : Set Z} {d : ℕ} [ChartedSpace (Fin d → ℝ) M]
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) I ∞ (Subtype.val : M → Z)) (L : Z → ℝ) :
    let C : Set (Parametrisation I M d) :=
      {P | ∃ eP : (⟨P.domain, P.isOpen_domain⟩ : TopologicalSpace.Opens (Fin d → ℝ))
        ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℝ), 𝓘(ℝ, Fin d → ℝ)⟯ M,
        ∀ ξ : (⟨P.domain, P.isOpen_domain⟩ : TopologicalSpace.Opens (Fin d → ℝ)),
          (eP ξ : Z) = P.map ξ.1}
    IsReparametrisationInvariantOnParamSpaceOn I (naturalParamGradRep I M L d) C := by
  intro C
  exact naturalParamGrad_reparametrisationInvariantOnParamSpace_of_injective I M L d C
    fun P ⟨eP, heP⟩ ξ hξ ↦ mfderiv_injective_of_diffeomorph_smoothEmbedding I hEmb P eP heP hξ

/-- **Section 3.2 (line 527)**: When `M ⊆ Z` is a smooth manifold with smooth embedding
`Subtype.val : M → Z` and `C` consists of parametrisations realized by smooth diffeomorphisms onto
`M`, Definitions 4, 5, and 6 all coincide on `C`. -/
theorem isReparametrisationInvariantOnParamSpace_iff_of_smoothEmbedding
    {M : Set Z} {d : ℕ} [ChartedSpace (Fin d → ℝ) M]
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) I ∞ (Subtype.val : M → Z))
    (O : VectorRepresentation I M d) :
    let C : Set (Parametrisation I M d) :=
      {P | ∃ eP : (⟨P.domain, P.isOpen_domain⟩ : TopologicalSpace.Opens (Fin d → ℝ))
        ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℝ), 𝓘(ℝ, Fin d → ℝ)⟯ M,
        ∀ ξ : (⟨P.domain, P.isOpen_domain⟩ : TopologicalSpace.Opens (Fin d → ℝ)),
          (eP ξ : Z) = P.map ξ.1}
    (IsParametrisationIndependentOn I O C ↔ IsReparametrisationInvariantOn I O C) ∧
      (IsReparametrisationInvariantOn I O C ↔
        IsReparametrisationInvariantOnParamSpaceOn I O C) := by
  intro C
  have hC_eq : C =
      {P | (∃ eP : (⟨P.domain, P.isOpen_domain⟩ : TopologicalSpace.Opens (Fin d → ℝ))
            ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℝ), 𝓘(ℝ, Fin d → ℝ)⟯ M,
          ∀ ξ : (⟨P.domain, P.isOpen_domain⟩ : TopologicalSpace.Opens (Fin d → ℝ)),
            (eP ξ : Z) = P.map ξ.1) ∧
        ∀ ξ ∈ P.domain, Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) I P.map ξ)} := by
    ext P
    exact ⟨fun ⟨eP, heP⟩ ↦ ⟨⟨eP, heP⟩, fun ξ hξ ↦
      mfderiv_injective_of_diffeomorph_smoothEmbedding I hEmb P eP heP hξ⟩,
      fun h ↦ h.1⟩
  rw [hC_eq]
  exact isReparametrisationInvariantOnParamSpace_iff_of_diffeo I O

end GeneralModel

/-- **Section 3.2 (line 527)**: Every `d`-dimensional `C^∞` embedded submanifold `M ⊆ Z` admits
an induced smooth manifold structure for which `Subtype.val : M → Z` is a smooth embedding and
Definitions 4, 5, and 6 coincide on the class of parametrisations realized by smooth
diffeomorphisms onto `M`. -/
theorem isReparametrisationInvariantOnParamSpace_iff_of_embeddedSubmanifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ, E) ∞ Z]
    {M : Set Z} {d : ℕ} (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) ∞ d M)
    (O : VectorRepresentation 𝓘(ℝ, E) M d) :
    ∃ cs : ChartedSpace (Fin d → ℝ) M,
      let _ := cs
      IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ (Subtype.val : M → Z) ∧
      let C : Set (Parametrisation 𝓘(ℝ, E) M d) :=
        {P | ∃ eP : (⟨P.domain, P.isOpen_domain⟩ : TopologicalSpace.Opens (Fin d → ℝ))
          ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℝ), 𝓘(ℝ, Fin d → ℝ)⟯ M,
          ∀ ξ : (⟨P.domain, P.isOpen_domain⟩ : TopologicalSpace.Opens (Fin d → ℝ)),
            (eP ξ : Z) = P.map ξ.1}
      (IsParametrisationIndependentOn 𝓘(ℝ, E) O C ↔
          IsReparametrisationInvariantOn 𝓘(ℝ, E) O C) ∧
        (IsReparametrisationInvariantOn 𝓘(ℝ, E) O C ↔
          IsReparametrisationInvariantOnParamSpaceOn 𝓘(ℝ, E) O C) := by
  obtain ⟨cs, hM_cs, hEmb⟩ := hM.exists_inducedManifold_smoothEmbedding
  let _ := cs
  exact ⟨cs, hM_cs, hEmb,
    isReparametrisationInvariantOnParamSpace_iff_of_smoothEmbedding 𝓘(ℝ, E) hEmb O⟩

section ParamInd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z]

private theorem surjective_real_cube : Surjective (fun x : ℝ ↦ x ^ 3) := by
  intro y; by_cases hy : 0 ≤ y
  · exact ⟨y ^ ((1 : ℝ) / 3), by dsimp only; rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num⟩
  · have hy' : 0 ≤ -y := by linarith
    refine ⟨-((-y) ^ ((1 : ℝ) / 3)), ?_⟩
    have h1 : ((-y) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = -y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy']; norm_num
    dsimp only; calc (-((-y) ^ ((1 : ℝ) / 3))) ^ 3 = -(((-y) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ)) := by ring
      _ = -(-y) := by rw [h1]
      _ = y := by ring

/-- **Proposition 2 (`\label{parindprop}`, Appendix A.1)**: No non-trivial representation can be
parametrisation independent in the sense of Definition 4 (`IsParametrisationIndependent`):
`dP_ξ O(P, ξ) = 0` for all `P` and `ξ ∈ P.domain`. -/
theorem eq_zero_of_isParametrisationIndependent {M : Set Z} {d : ℕ}
    {O : VectorRepresentation I M d} (hO : IsParametrisationIndependent I O)
    (P : Parametrisation I M d) (ξ_star : Fin d → ℝ) (hξ_star : ξ_star ∈ P.domain) :
    mfderiv 𝓘(ℝ, Fin d → ℝ) I P.map ξ_star (O P ξ_star hξ_star) = 0 := by
  let f : (Fin d → ℝ) → (Fin d → ℝ) := fun θ i ↦ (θ i) ^ 3 + ξ_star i
  let Θ : Set (Fin d → ℝ) := f ⁻¹' P.domain
  have hf_cont : Continuous f :=
    continuous_pi fun i ↦ ((continuous_apply i).pow 3).add continuous_const
  have hf_cd : ContDiff ℝ ∞ f :=
    contDiff_pi.mpr fun i ↦ ((contDiff_pi.mp contDiff_id i).pow 3).add contDiff_const
  have h0_mem : (0 : Fin d → ℝ) ∈ Θ := by
    simp only [Θ, mem_preimage, f, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]; exact hξ_star
  have hf0 : f 0 = ξ_star := by ext i; simp [f]
  have hf_surj : Surjective f := fun y ↦ by
    choose r hr using fun i : Fin d ↦ surjective_real_cube (y i - ξ_star i)
    exact ⟨r, by ext i; simp only [f]; linarith [hr i]⟩
  let Q : Parametrisation I M d :=
    { domain := Θ, map := P.map ∘ f, isOpen_domain := P.isOpen_domain.preimage hf_cont
      contMDiffOn_map := P.contMDiffOn_map.comp hf_cd.contMDiff.contMDiffOn (fun _ hx ↦ hx)
      image_eq := by
        ext z; simp only [Set.mem_image, Function.comp_apply, Θ, mem_preimage]
        refine ⟨?_, fun hz ↦ ?_⟩
        · rintro ⟨θ, hθ, rfl⟩; exact P.image_eq.subset ⟨f θ, hθ, rfl⟩
        · rw [← P.image_eq] at hz; obtain ⟨ξ, hξ, rfl⟩ := hz; obtain ⟨θ, rfl⟩ := hf_surj ξ
          exact ⟨θ, hξ, rfl⟩ }
  have hfderiv0 : fderiv ℝ f 0 = 0 := by
    have hdiff : ∀ j : Fin d, DifferentiableAt ℝ (fun θ : Fin d → ℝ ↦ (θ j) ^ 3 + ξ_star j) 0 :=
      fun j ↦ (((hasFDerivAt_apply (𝕜 := ℝ) j (0 : Fin d → ℝ)).pow 3).add_const _).differentiableAt
    ext v j; rw [fderiv_pi hdiff, ContinuousLinearMap.pi_apply]
    have hj := ((hasFDerivAt_apply (𝕜 := ℝ) j (0 : Fin d → ℝ)).pow 3).add_const (ξ_star j)
    rw [hj.fderiv]; simp
  have hQ_mf0 : mfderiv 𝓘(ℝ, Fin d → ℝ) I Q.map 0 = 0 := by
    have hP_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) I P.map (f 0) := by
      rw [hf0]
      exact (P.contMDiffOn_map.contMDiffAt (P.isOpen_domain.mem_nhds hξ_star)).mdifferentiableAt
        (by simp)
    have hf_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) f 0 :=
      hf_cd.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    change mfderiv 𝓘(ℝ, Fin d → ℝ) I (P.map ∘ f) 0 = 0
    rw [mfderiv_comp 0 hP_md hf_md, mfderiv_eq_fderiv, hfderiv0]; ext v; simp
  have hind := hO P Q ξ_star hξ_star 0 h0_mem (by change P.map (f 0) = P.map ξ_star; rw [hf0])
  rw [hQ_mf0, zero_apply] at hind; exact hind.symm

/-- **Proposition 2 (`\label{parindprop}`, Appendix A.1)** for cross-dimension representations:
if `O` is parametrisation independent across arbitrary parameter dimensions, then
`dP_ξ O(d, P, ξ) = 0` for every parametrisation `P` and `ξ ∈ P.domain`. -/
theorem eq_zero_of_isParametrisationIndependentAnyDim {M : Set Z}
    {O : ∀ d : ℕ, VectorRepresentation I M d} (hO : IsParametrisationIndependentAnyDim I O)
    {d : ℕ} (P : Parametrisation I M d) (ξ_star : Fin d → ℝ) (hξ_star : ξ_star ∈ P.domain) :
    mfderiv 𝓘(ℝ, Fin d → ℝ) I P.map ξ_star (O d P ξ_star hξ_star) = 0 :=
  eq_zero_of_isParametrisationIndependent I
    (fun P Q ξ hξ θ hθ hpt ↦ hO d d P Q ξ hξ θ hθ hpt) P ξ_star hξ_star

end ParamInd

end Papers.arxiv_2206_15273
