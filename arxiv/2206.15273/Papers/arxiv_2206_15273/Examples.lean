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

public import PaperLib.Analysis.Real.CardanoCubic
public import Papers.arxiv_2206_15273.Invariance

import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Worked Examples and Remarks: Sections 3.1, 3.2, and 4

This module formalizes the worked examples and remarks from Sections 3.1, 3.2, and 4 of van
Oostrum, Müller, and Ay (`arXiv:2206.15273v1`), *Invariance Properties of the Natural Gradient in
Overparametrised Systems*:

1. **Diffeomorphic-class equivalence and pushforward norm (Section 3.2, lines 527 & 585–587)**:
   `isReparametrisationInvariantOnParamSpace_iff_isReparametrisationInvariant_of_diffeoClass` and
   `isReparametrisationInvariantOnParamSpace_iff_isParametrisationIndependent_of_diffeoClass`
   prove that on a class of injective immersions connected by smooth diffeomorphisms,
   parameter-space reparametrisation invariance coincides with model reparametrisation invariance
   and parametrisation independence; `pushforward_euclidean_norm_eq` verifies that
   `‖(Fᵀ)⁻¹ y‖₂ = ‖w‖₂` under `y = Fᵀ w`.
2. **Section 3.1, Example 1 (`\label{param5b}`–`\label{param5d}`, lines 360–467)**: On the
   embedded plane `M = {(x, y, 0)} ⊂ ℝ³` (`ex1Model`) with `φ(ξ₁, ξ₂) = (ξ₁, ξ₂³, 0)`
   (`ex1ParamMap1`, `ex1Param1`) and `ψ(θ₁, θ₂) = (-θ₂³, θ₁, 0)` (`ex1ParamMap2`, `ex1Param2`),
   we prove `(0, 0, 0) ∈ Smooth(M)` (`zero_mem_nonSingularPoints_ex1Model`), compute the
   coordinate pushforward vectors at `0` (`ex1_pushforwardCoordVec_zero`), show the coordinate
   spans at `0` are `ℝ ∙ e₀` and `ℝ ∙ e₁` with trivial intersection (`ex1_span_inf_eq_bot`),
   deduce that any representation agreeing at `0` vanishes there (`ex1_eq_zero_of_rep_agree`),
   and compute distinct model pushforwards `(1, 0, 0) ≠ (0, 1, 0)` for `naturalParamGradRep`
   under `L(x, y, z) = x + y` (`ex1Objective`,
   `ex1_naturalParamGradRep_not_parametrisationIndependent`).
3. **Section 4 Finite-Step Trajectory Remark (lines 610–617)**:
   `finite_step_trajectory_parametrisation_dependent` exhibits a parabola reparametrisation
   `φ(ξ) = (ξ, ξ²)` and `f(θ) = θ²` with `L(x, y) = x` at `θ₀ = 1` (`ξ₀ = 1`) where the
   infinitesimal natural parameter gradients on the model agree (`(1/5, 2/5)`), whereas unit-step
   Euler updates (`h = 1`) land at distinct points `(6/5, 36/25) ≠ (121/100, 14641/10000)` on
   the model.

## Main declarations

- `isReparametrisationInvariantOnParamSpace_iff_isReparametrisationInvariant_of_diffeoClass`
- `isReparametrisationInvariantOnParamSpace_iff_isParametrisationIndependent_of_diffeoClass`
- `pushforward_euclidean_norm_eq`
- `ex1Model`, `ex1ParamMap1`, `ex1ParamMap2`, `ex1Objective`, `ex1Param1`, `ex1Param2`
- `zero_mem_nonSingularPoints_ex1Model`, `ex1_pushforwardCoordVec_zero`,
  `ex1_span_inf_eq_bot`, `ex1_eq_zero_of_rep_agree`,
  `ex1_naturalParamGradRep_not_parametrisationIndependent`
- `finite_step_trajectory_parametrisation_dependent`

## Source correspondence

- `parametrisation_invariance.tex` (`arXiv:2206.15273v1`):
  - Section 3.1, Example 1:
    `ex1Model`, `ex1ParamMap1`, `ex1ParamMap2`, `ex1Objective`, `ex1Param1`, `ex1Param2`,
    `zero_mem_nonSingularPoints_ex1Model`, `ex1_pushforwardCoordVec_zero`,
    `ex1_span_inf_eq_bot`, `ex1_eq_zero_of_rep_agree`,
    `ex1_naturalParamGradRep_not_parametrisationIndependent`.
  - Section 3.2 (lines 527 & 585–587):
    `isReparametrisationInvariantOnParamSpace_iff_isReparametrisationInvariant_of_diffeoClass`,
    `isReparametrisationInvariantOnParamSpace_iff_isParametrisationIndependent_of_diffeoClass`,
    `pushforward_euclidean_norm_eq`.
  - Section 4 (lines 610–617): `finite_step_trajectory_parametrisation_dependent`.
-/

public section

open Bundle Function Manifold Matrix Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2206_15273

/-! ### Private algebraic and differential calculus helpers -/

private noncomputable def toEuclideanCLE (n : ℕ) :
    (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv

private theorem hasFDerivAt_toLp {d n : ℕ} {g : (Fin d → ℝ) → (Fin n → ℝ)}
    {g' : (Fin d → ℝ) →L[ℝ] (Fin n → ℝ)} {ξ : Fin d → ℝ} (hg : HasFDerivAt g g' ξ) :
    HasFDerivAt (fun x ↦ WithLp.toLp 2 (g x))
      ((toEuclideanCLE n).toContinuousLinearMap.comp g') ξ :=
  (toEuclideanCLE n).toContinuousLinearMap.hasFDerivAt.comp ξ hg

private theorem pushforwardCoordVec_of_hasFDerivAt {d n : ℕ}
    {φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n)}
    {f' : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)} {ξ : Fin d → ℝ}
    (hφ : HasFDerivAt φ f' ξ) (i : Fin d) :
    pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ ξ i = f' (Pi.single i 1) := by
  rw [pushforwardCoordVec_def, mfderiv_eq_fderiv, hφ.fderiv]
  rfl

private theorem coordGrad_eq_of_eq {d n : ℕ}
    {φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n)} {L : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : (Fin d → ℝ) → ℝ} {g' : (Fin d → ℝ) →L[ℝ] ℝ} {ξ : Fin d → ℝ}
    (hφ : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ ξ)
    (hL : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) L (φ ξ))
    (heq : L ∘ φ = g) (hg : HasFDerivAt g g' ξ) (i : Fin d) :
    coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ L ξ i = g' (Pi.single i 1) := by
  rw [coordGrad_eq_fderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) hφ hL i, heq, hg.fderiv]

private theorem toLp_eq_of_coord {n : ℕ} {u v : Fin n → ℝ} (h : ∀ i, u i = v i) :
    (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n)) = WithLp.toLp 2 v :=
  congr_arg (WithLp.toLp 2) (funext h)

private theorem inner_tangentSpace_toLp {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (u v : Fin n → ℝ) :
    @inner ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) _
      (WithLp.toLp 2 u) (WithLp.toLp 2 v) = ∑ i : Fin n, u i * v i := by
  change ⟪WithLp.toLp (p := 2) u, WithLp.toLp (p := 2) v⟫_ℝ = ∑ i : Fin n, u i * v i
  simp [PiLp.inner_apply, mul_comm]

/-! ### Section 3.2: Diffeomorphic-class equivalence and pushforward Euclidean norm -/

section DiffeoClassAndNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z]

/-- **Section 3.2 (line 527)**: When parametrisations are restricted to an injective immersive
class `C` in which every pair `P, Q ∈ C` is related by a smooth diffeomorphism
`f : Q.domain → P.domain` with `Q.map = P.map ∘ f`, reparametrisation invariance on the parameter
space is equivalent to reparametrisation invariance on the model. -/
theorem isReparametrisationInvariantOnParamSpace_iff_isReparametrisationInvariant_of_diffeoClass
    {M : Set Z} {d : ℕ} (O : VectorRepresentation I M d)
    (C : Set (Parametrisation I M d))
    (himm : ∀ P ∈ C, ∀ ξ ∈ P.domain,
      Function.Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) I P.map ξ)) :
    (∀ P ∈ C, ∀ Q ∈ C, ∀ (f : (Fin d → ℝ) → (Fin d → ℝ)),
      IsSmoothDiffeomorphismOn f Q.domain P.domain →
      EqOn Q.map (P.map ∘ f) Q.domain →
      ∀ (θ : Fin d → ℝ) (hθ : θ ∈ Q.domain) (hξ : f θ ∈ P.domain),
        mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) f θ (O Q θ hθ) = O P (f θ) hξ) ↔
    (∀ P ∈ C, ∀ Q ∈ C, ∀ (f : (Fin d → ℝ) → (Fin d → ℝ)),
      IsSmoothDiffeomorphismOn f Q.domain P.domain →
      EqOn Q.map (P.map ∘ f) Q.domain →
      ∀ (θ : Fin d → ℝ) (hθ : θ ∈ Q.domain) (hξ : f θ ∈ P.domain),
        mfderiv 𝓘(ℝ, Fin d → ℝ) I Q.map θ (O Q θ hθ) =
          mfderiv 𝓘(ℝ, Fin d → ℝ) I P.map (f θ) (O P (f θ) hξ)) := by
  have hcomp_eq : ∀ (P Q : Parametrisation I M d) (f : (Fin d → ℝ) → (Fin d → ℝ)),
      IsSmoothDiffeomorphismOn f Q.domain P.domain →
      EqOn Q.map (P.map ∘ f) Q.domain →
      ∀ (θ : Fin d → ℝ) (hθ : θ ∈ Q.domain) (hξ : f θ ∈ P.domain),
        mfderiv 𝓘(ℝ, Fin d → ℝ) I Q.map θ (O Q θ hθ) =
          mfderiv 𝓘(ℝ, Fin d → ℝ) I P.map (f θ)
            (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) f θ (O Q θ hθ)) := by
    intro P Q f hf heq θ hθ hξ
    have ⟨_, _, _, _, _, hf_cd, _⟩ := hf
    have hQ_eq : mfderiv 𝓘(ℝ, Fin d → ℝ) I Q.map θ =
        mfderiv 𝓘(ℝ, Fin d → ℝ) I (P.map ∘ f) θ :=
      Filter.EventuallyEq.mfderiv_eq (Filter.eventuallyEq_of_mem (Q.isOpen_domain.mem_nhds hθ) heq)
    have hP_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) I P.map (f θ) :=
      (P.contMDiffOn_map.contMDiffAt (P.isOpen_domain.mem_nhds hξ)).mdifferentiableAt (by simp)
    have hf_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) f θ :=
      ((hf_cd.contDiffAt (Q.isOpen_domain.mem_nhds hθ)).contMDiffAt).mdifferentiableAt (by simp)
    rw [hQ_eq, mfderiv_comp θ hP_md hf_md]
    rfl
  refine ⟨fun hparam P hP Q hQ f hf heq θ hθ hξ ↦ ?_, fun hmod P hP Q hQ f hf heq θ hθ hξ ↦ ?_⟩
  · rw [hcomp_eq P Q f hf heq θ hθ hξ, hparam P hP Q hQ f hf heq θ hθ hξ]
  · apply himm P hP (f θ) hξ
    rw [← hcomp_eq P Q f hf heq θ hθ hξ]
    exact hmod P hP Q hQ f hf heq θ hθ hξ

/-- **Section 3.2 (line 527)**: Combining the diffeomorphic-class equivalence with Remark 1
shows that on an injective immersive class connected by diffeomorphisms, parameter-space
reparametrisation invariance is also equivalent to parametrisation independence. -/
theorem isReparametrisationInvariantOnParamSpace_iff_isParametrisationIndependent_of_diffeoClass
    {M : Set Z} {d : ℕ} (O : VectorRepresentation I M d)
    (C : Set (Parametrisation I M d))
    (hinj : ∀ P ∈ C, InjOn P.map P.domain)
    (himm : ∀ P ∈ C, ∀ ξ ∈ P.domain,
      Function.Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) I P.map ξ))
    (hconnect : ∀ P ∈ C, ∀ Q ∈ C,
      ∃ f : (Fin d → ℝ) → (Fin d → ℝ),
        IsSmoothDiffeomorphismOn f Q.domain P.domain ∧ EqOn Q.map (P.map ∘ f) Q.domain) :
    (∀ P ∈ C, ∀ Q ∈ C, ∀ (f : (Fin d → ℝ) → (Fin d → ℝ)),
      IsSmoothDiffeomorphismOn f Q.domain P.domain →
      EqOn Q.map (P.map ∘ f) Q.domain →
      ∀ (θ : Fin d → ℝ) (hθ : θ ∈ Q.domain) (hξ : f θ ∈ P.domain),
        mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) f θ (O Q θ hθ) = O P (f θ) hξ) ↔
    (∀ P ∈ C, ∀ Q ∈ C, ∀ (ξ : Fin d → ℝ) (hξ : ξ ∈ P.domain)
        (θ : Fin d → ℝ) (hθ : θ ∈ Q.domain),
      Q.map θ = P.map ξ →
        mfderiv 𝓘(ℝ, Fin d → ℝ) I Q.map θ (O Q θ hθ) =
          mfderiv 𝓘(ℝ, Fin d → ℝ) I P.map ξ (O P ξ hξ)) :=
  (isReparametrisationInvariantOnParamSpace_iff_isReparametrisationInvariant_of_diffeoClass
      I O C himm).trans
    (isParametrisationIndependent_iff_isReparametrisationInvariant_of_diffeoClass
      I O C hinj hconnect).symm

/-- **Section 3.2 Remark (lines 585–587)**: Under the coordinate identification `y = Fᵀ *ᵥ w`,
the `F`-weighted Euclidean norm `‖(Fᵀ)⁻¹ *ᵥ y‖₂` on `T_ξ Ξ` equals the pushforward of the
Euclidean norm `‖w‖₂` on `T_θ Θ` through `df_θ`. -/
theorem pushforward_euclidean_norm_eq {d : ℕ}
    {F Finv : Matrix (Fin d) (Fin d) ℝ} (hFFinv : F * Finv = 1) (w : Fin d → ℝ) :
    ‖WithLp.toLp 2 (Finvᵀ *ᵥ (Fᵀ *ᵥ w))‖ = ‖WithLp.toLp 2 w‖ :=
  pushforward_norm_eq hFFinv w

end DiffeoClassAndNorm

/-! ### Section 3.1, Example 1: Non-surjective spans on an embedded plane -/

section Example1

/-- The 2-dimensional plane `M = {(x, y, 0) ∈ ℝ³}` of Example 1 (Section 3.1). -/
def ex1Model : Set (EuclideanSpace ℝ (Fin 3)) := {p | p.ofLp 2 = 0}

/-- First parametrisation `φ(ξ₁, ξ₂) = (ξ₁, ξ₂³, 0)` of `ex1Model`. -/
noncomputable def ex1ParamMap1 (ξ : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![ξ 0, (ξ 1) ^ 3, 0]

/-- Second parametrisation `ψ(θ₁, θ₂) = (-θ₂³, θ₁, 0)` obtained by a 90° rotation before
projecting onto `ex1Model`. -/
noncomputable def ex1ParamMap2 (θ : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(θ 1) ^ 3, θ 0, 0]

/-- Linear objective `L(x, y, z) = x + y` on `ℝ³`. -/
def ex1Objective (p : EuclideanSpace ℝ (Fin 3)) : ℝ := p.ofLp 0 + p.ofLp 1

private theorem ex1ParamMap1_contDiff : ContDiff ℝ ∞ ex1ParamMap1 := by
  refine (toEuclideanCLE 3).contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact contDiff_pi.mp contDiff_id 0
  · exact (contDiff_pi.mp contDiff_id 1).pow 3
  · exact contDiff_const

private theorem ex1ParamMap2_contDiff : ContDiff ℝ ∞ ex1ParamMap2 := by
  refine (toEuclideanCLE 3).contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact ((contDiff_pi.mp contDiff_id 1).pow 3).neg
  · exact contDiff_pi.mp contDiff_id 0
  · exact contDiff_const

private theorem ex1ParamMap1_range : ex1ParamMap1 '' Set.univ = ex1Model := by
  ext p
  simp only [Set.image_univ, Set.mem_range, ex1Model, Set.mem_ofPred_eq]
  refine ⟨by rintro ⟨ξ, rfl⟩; simp [ex1ParamMap1], fun hp2 ↦ ?_⟩
  refine ⟨![p.ofLp 0, Real.signedCbrt (p.ofLp 1)], toLp_eq_of_coord fun i ↦ ?_⟩
  fin_cases i <;> simp [hp2]

private theorem ex1ParamMap2_range : ex1ParamMap2 '' Set.univ = ex1Model := by
  ext p
  simp only [Set.image_univ, Set.mem_range, ex1Model, Set.mem_ofPred_eq]
  refine ⟨by rintro ⟨θ, rfl⟩; simp [ex1ParamMap2], fun hp2 ↦ ?_⟩
  refine ⟨![p.ofLp 1, -Real.signedCbrt (p.ofLp 0)], toLp_eq_of_coord fun i ↦ ?_⟩
  fin_cases i
  · simp only [Matrix.cons_val_zero]
    calc -(-Real.signedCbrt (p.ofLp 0)) ^ 3 = (Real.signedCbrt (p.ofLp 0)) ^ 3 := by ring
      _ = p.ofLp 0 := Real.signedCbrt_pow_three _
  · simp
  · simp [hp2]

/-- `ex1ParamMap1` packaged as a `Parametrisation` of `ex1Model`. -/
noncomputable def ex1Param1 : Parametrisation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1Model 2 where
  domain := Set.univ
  map := ex1ParamMap1
  isOpen_domain := isOpen_univ
  contMDiffOn_map := ex1ParamMap1_contDiff.contMDiff.contMDiffOn
  image_eq := ex1ParamMap1_range

/-- `ex1ParamMap2` packaged as a `Parametrisation` of `ex1Model`. -/
noncomputable def ex1Param2 : Parametrisation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1Model 2 where
  domain := Set.univ
  map := ex1ParamMap2
  isOpen_domain := isOpen_univ
  contMDiffOn_map := ex1ParamMap2_contDiff.contMDiff.contMDiffOn
  image_eq := ex1ParamMap2_range

/-- Intended-domain non-vacuity for Example 1: `(0, 0, 0)` lies in the non-singular locus
`Smooth(ex1Model)` (in fact `ex1Model` is a global 2-dimensional embedded submanifold of `ℝ³`). -/
theorem zero_mem_nonSingularPoints_ex1Model :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈
      nonSingularPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1Model := by
  let g : EuclideanSpace ℝ (Fin 3) → (Fin 1 → ℝ) := fun p _ ↦ p.ofLp 2
  have hg_cd : ContDiff ℝ ∞ g :=
    contDiff_pi.mpr fun _ ↦ contDiff_pi.mp ((toEuclideanCLE 3).symm.contDiff) 2
  have hpre : ex1Model = g ⁻¹' {0} := by ext p; simp [ex1Model, g, funext_iff]
  have hsub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ 2 ex1Model := by
    rw [hpre]
    have hsub_raw := Manifold.isEmbeddedSubmanifold_preimage_regularValue
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (J := 𝓘(ℝ, Fin 1 → ℝ))
      (c := (0 : Fin 1 → ℝ)) (r := ∞) (by simp) hg_cd.contMDiff
      (by simp [ModelWithCorners.IsInteriorPoint])
      (TauCeti.isRegularValue_iff.mpr fun x _ ↦
        TauCeti.isRegularPoint_iff.mpr fun w ↦ ?_) (by simp)
    · convert hsub_raw using 1
      simp
    · refine ⟨WithLp.toLp 2 ![0, 0, w 0], ?_⟩
      rw [mfderiv_eq_fderiv]
      have hg_fderiv : HasFDerivAt g
          (ContinuousLinearMap.pi fun _ : Fin 1 ↦
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).comp
              (toEuclideanCLE 3).symm.toContinuousLinearMap) x :=
        hasFDerivAt_pi.mpr fun _ ↦
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt.comp x
            (toEuclideanCLE 3).symm.toContinuousLinearMap.hasFDerivAt
      rw [hg_fderiv.fderiv]
      dsimp only [TangentSpace]
      ext j; fin_cases j; simp [toEuclideanCLE]; rfl
  refine ⟨by simp [ex1Model], Set.univ, 2, isOpen_univ, Set.mem_univ _, ?_⟩
  rwa [Set.univ_inter]

private theorem ex1ParamMap1_hasFDerivAt_zero :
    HasFDerivAt ex1ParamMap1
      ((toEuclideanCLE 3).toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 3 ↦
          match i with
          | 0 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
          | 1 => 0
          | 2 => 0)) 0 := by
  refine hasFDerivAt_toLp (hasFDerivAt_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  · simpa using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.pow 3
      (x := (0 : Fin 2 → ℝ)))
  · exact hasFDerivAt_const (0 : ℝ) (0 : Fin 2 → ℝ)

private theorem ex1ParamMap2_hasFDerivAt_zero :
    HasFDerivAt ex1ParamMap2
      ((toEuclideanCLE 3).toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 3 ↦
          match i with
          | 0 => 0
          | 1 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
          | 2 => 0)) 0 := by
  refine hasFDerivAt_toLp (hasFDerivAt_pi.mpr fun i ↦ ?_)
  fin_cases i
  · dsimp only
    convert (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.pow 3
        (x := (0 : Fin 2 → ℝ))).neg) using 1
    · ext v; simp
    · ext v; simp
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  · exact hasFDerivAt_const (0 : ℝ) (0 : Fin 2 → ℝ)

/-- Coordinate pushforward vectors at `0` for `ex1ParamMap1` and `ex1ParamMap2`:
`∂_0 φ(0) = e₀`, `∂_1 φ(0) = 0`, `∂_0 ψ(0) = e₁`, `∂_1 ψ(0) = 0`. -/
theorem ex1_pushforwardCoordVec_zero :
    pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1ParamMap1 0 0 =
      WithLp.toLp 2 ![1, 0, 0] ∧
    pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1ParamMap1 0 1 = 0 ∧
    pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1ParamMap2 0 0 =
      WithLp.toLp 2 ![0, 1, 0] ∧
    pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1ParamMap2 0 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pushforwardCoordVec_of_hasFDerivAt ex1ParamMap1_hasFDerivAt_zero 0]
    exact toLp_eq_of_coord fun k ↦ by fin_cases k <;> simp
  · rw [pushforwardCoordVec_of_hasFDerivAt ex1ParamMap1_hasFDerivAt_zero 1]
    exact toLp_eq_of_coord fun k ↦ by fin_cases k <;> simp
  · rw [pushforwardCoordVec_of_hasFDerivAt ex1ParamMap2_hasFDerivAt_zero 0]
    exact toLp_eq_of_coord fun k ↦ by fin_cases k <;> simp
  · rw [pushforwardCoordVec_of_hasFDerivAt ex1ParamMap2_hasFDerivAt_zero 1]
    exact toLp_eq_of_coord fun k ↦ by fin_cases k <;> simp

/-- **Example 1**: The spans of `{∂_i φ(0)}` and `{∂_j ψ(0)}` are `ℝ ∙ e₀`
and `ℝ ∙ e₁`, which have trivial intersection `⊥`. -/
theorem ex1_span_inf_eq_bot :
    Submodule.span ℝ
        (Set.range (pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1ParamMap1 0)) ⊓
      Submodule.span ℝ
        (Set.range (pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1ParamMap2 0)) = ⊥ := by
  obtain ⟨hφ0, hφ1, hψ0, hψ1⟩ := ex1_pushforwardCoordVec_zero
  let e₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (ex1ParamMap1 0) :=
    WithLp.toLp 2 ![1, 0, 0]
  let e₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (ex1ParamMap2 0) :=
    WithLp.toLp 2 ![0, 1, 0]
  have hle1 : Submodule.span ℝ
      (Set.range (pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1ParamMap1 0)) ≤
      Submodule.span ℝ ({e₀} :
        Set (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (ex1ParamMap1 0))) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · erw [hφ0]; exact Submodule.subset_span (Set.mem_singleton _)
    · erw [hφ1]; exact Submodule.zero_mem _
  have hle2 : Submodule.span ℝ
      (Set.range (pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1ParamMap2 0)) ≤
      Submodule.span ℝ ({e₁} :
        Set (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (ex1ParamMap2 0))) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · erw [hψ0]; exact Submodule.subset_span (Set.mem_singleton _)
    · erw [hψ1]; exact Submodule.zero_mem _
  rw [eq_bot_iff]
  intro v hv
  obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.mp hv
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hle1 hv1)
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hle2 hv2)
  have hab : a • e₀ = b • e₁ := ha.trans hb.symm
  have ha0 : a = 0 := by
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 0) hab
    change (a • WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)).ofLp 0 =
      (b • WithLp.toLp 2 (![0, 1, 0] : Fin 3 → ℝ)).ofLp 0 at h0
    simpa using h0
  rw [← ha, ha0, zero_smul]
  rfl

/-- **Example 1 (line 427)**: Because `span {∂_i φ(0)} ⊓ span {∂_j ψ(0)} = ⊥`, any vector
representation `O` whose pushforwards under `ex1Param1` and `ex1Param2` agree at `0` must
push forward to `0`. -/
theorem ex1_eq_zero_of_rep_agree
    (O : VectorRepresentation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1Model 2)
    (h0₁ : (0 : Fin 2 → ℝ) ∈ ex1Param1.domain)
    (h0₂ : (0 : Fin 2 → ℝ) ∈ ex1Param2.domain)
    (heq : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1Param2.map 0
        (O ex1Param2 0 h0₂) =
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1Param1.map 0
        (O ex1Param1 0 h0₁)) :
    mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1Param1.map 0
      (O ex1Param1 0 h0₁) = 0 := by
  have hmem1 : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1Param1.map 0
      (O ex1Param1 0 h0₁) ∈
      Submodule.span ℝ
        (Set.range (pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1ParamMap1 0)) := by
    rw [span_range_pushforwardCoordVec_eq_range_mfderiv]
    exact ⟨O ex1Param1 0 h0₁, rfl⟩
  have hmem2 : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1Param2.map 0
      (O ex1Param2 0 h0₂) ∈
      Submodule.span ℝ
        (Set.range (pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1ParamMap2 0)) := by
    rw [span_range_pushforwardCoordVec_eq_range_mfderiv]
    exact ⟨O ex1Param2 0 h0₂, rfl⟩
  rw [heq] at hmem2
  have hmem : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1Param1.map 0
      (O ex1Param1 0 h0₁) ∈
      Submodule.span ℝ
          (Set.range (pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1ParamMap1 0)) ⊓
        Submodule.span ℝ
          (Set.range (pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1ParamMap2 0)) :=
    ⟨hmem1, hmem2⟩
  rw [ex1_span_inf_eq_bot] at hmem
  exact (Submodule.mem_bot ℝ).mp hmem

/-- **Example 1 (`\label{param5d}`, lines 427–466)**: For `L(x, y, z) = x + y`, the canonical
natural parameter gradient representation pushes forward to `e₀` under `ex1Param1` and to `e₁`
under `ex1Param2`, disproving parametrisation independence at a non-singular point and showing no
smooth diffeomorphism `f` satisfies `ψ = φ ∘ f`. -/
theorem ex1_naturalParamGradRep_not_parametrisationIndependent :
    ∃ (h0₁ : (0 : Fin 2 → ℝ) ∈ ex1Param1.domain) (h0₂ : (0 : Fin 2 → ℝ) ∈ ex1Param2.domain),
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1Param1.map 0
          (naturalParamGradRep 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1Model ex1Objective 2
            ex1Param1 0 h0₁) = WithLp.toLp 2 ![1, 0, 0] ∧
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1Param2.map 0
          (naturalParamGradRep 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1Model ex1Objective 2
            ex1Param2 0 h0₂) = WithLp.toLp 2 ![0, 1, 0] ∧
      ¬ IsParametrisationIndependent 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (naturalParamGradRep 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1Model ex1Objective 2) ∧
      ¬ ∃ f : (Fin 2 → ℝ) → (Fin 2 → ℝ),
          IsSmoothDiffeomorphismOn f Set.univ Set.univ ∧
            EqOn ex1Param2.map (ex1Param1.map ∘ f) Set.univ := by
  have h0₁ : (0 : Fin 2 → ℝ) ∈ ex1Param1.domain := by simp [ex1Param1]
  have h0₂ : (0 : Fin 2 → ℝ) ∈ ex1Param2.domain := by simp [ex1Param2]
  obtain ⟨hφ0, hφ1, hψ0, hψ1⟩ := ex1_pushforwardCoordVec_zero
  have hG1 : gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1ParamMap1 0 = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j
    · simp [gramMatrix_apply, hφ0, inner_tangentSpace_toLp, Fin.sum_univ_three]
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, gramMatrix_apply, of_apply, cons_val',
        cons_val_one, cons_val_fin_one, cons_val_zero]
      rw [hφ1]; exact inner_zero_right _
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, gramMatrix_apply, of_apply, cons_val',
        cons_val_zero, cons_val_fin_one, cons_val_one]
      rw [hφ1]; exact inner_zero_left _
    · simp [gramMatrix_apply, hφ1]
  have hG2 : gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1ParamMap2 0 = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j
    · simp [gramMatrix_apply, hψ0, inner_tangentSpace_toLp, Fin.sum_univ_three]
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, gramMatrix_apply, of_apply, cons_val',
        cons_val_one, cons_val_fin_one, cons_val_zero]
      rw [hψ1]; exact inner_zero_right _
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, gramMatrix_apply, of_apply, cons_val',
        cons_val_zero, cons_val_fin_one, cons_val_one]
      rw [hψ1]; exact inner_zero_left _
    · simp [gramMatrix_apply, hψ1]
  have hG_mp : (!![(1 : ℝ), 0; 0, 0]).pinv = !![(1 : ℝ), 0; 0, 0] := by
    refine (pinv_eq_of_penrose ?_ ?_ ?_ ?_).symm <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two])
  have hL_cd : ContDiff ℝ ∞ ex1Objective :=
    (contDiff_pi.mp ((toEuclideanCLE 3).symm.contDiff) 0).add
      (contDiff_pi.mp ((toEuclideanCLE 3).symm.contDiff) 1)
  have hgrad1 : coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1ParamMap1 ex1Objective 0 = ![1, 0] := by
    have h1 : HasFDerivAt (fun ξ : Fin 2 → ℝ ↦ ξ 0 + (ξ 1) ^ 3)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) +
          (0 : (Fin 2 → ℝ) →L[ℝ] ℝ)) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.add
        (by simpa using
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.pow 3
            (x := (0 : Fin 2 → ℝ))))
    ext i
    rw [coordGrad_eq_of_eq (ex1ParamMap1_contDiff.contMDiff.mdifferentiableAt (by simp))
      (hL_cd.contMDiff.mdifferentiableAt (by simp))
      (funext fun ξ ↦ by simp [ex1Objective, ex1ParamMap1]) h1 i]
    fin_cases i <;> simp
  have hgrad2 : coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1ParamMap2 ex1Objective 0 = ![1, 0] := by
    have hneg : HasFDerivAt (fun θ : Fin 2 → ℝ ↦ -(θ 1) ^ 3) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
      convert (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.pow 3
        (x := (0 : Fin 2 → ℝ))).neg) using 1
      · ext v; simp
      · ext v; simp
    have h1 := hneg.add (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
    ext i
    rw [coordGrad_eq_of_eq (ex1ParamMap2_contDiff.contMDiff.mdifferentiableAt (by simp))
      (hL_cd.contMDiff.mdifferentiableAt (by simp))
      (funext fun θ ↦ by simp [ex1Objective, ex1ParamMap2]) h1 i]
    fin_cases i <;> simp
  have hpush1 : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1Param1.map 0
      (naturalParamGradRep 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1Model ex1Objective 2
        ex1Param1 0 h0₁) = WithLp.toLp 2 ![1, 0, 0] := by
    change mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1ParamMap1 0
      (naturalParamGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1ParamMap1 ex1Objective
        (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1ParamMap1 0).pinv 0) = _
    rw [mfderiv_naturalParamGrad_eq_naturalParamGradOnModel, naturalParamGradOnModel_def,
      hG1, hG_mp, hgrad1, Fin.sum_univ_two, hφ0, hφ1]
    have hc0 : (!![(1 : ℝ), 0; 0, 0] *ᵥ ![1, 0]) 0 = 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hc1 : (!![(1 : ℝ), 0; 0, 0] *ᵥ ![1, 0]) 1 = 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hc0, hc1]
    erw [one_smul, zero_smul, add_zero]
  have hpush2 : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1Param2.map 0
      (naturalParamGradRep 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1Model ex1Objective 2
        ex1Param2 0 h0₂) = WithLp.toLp 2 ![0, 1, 0] := by
    change mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1ParamMap2 0
      (naturalParamGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1ParamMap2 ex1Objective
        (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1ParamMap2 0).pinv 0) = _
    rw [mfderiv_naturalParamGrad_eq_naturalParamGradOnModel, naturalParamGradOnModel_def,
      hG2, hG_mp, hgrad2, Fin.sum_univ_two, hψ0, hψ1]
    have hc0 : (!![(1 : ℝ), 0; 0, 0] *ᵥ ![1, 0]) 0 = 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hc1 : (!![(1 : ℝ), 0; 0, 0] *ᵥ ![1, 0]) 1 = 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hc0, hc1]
    erw [one_smul, zero_smul, add_zero]
  have hneq : WithLp.toLp (p := 2) (![1, 0, 0] : Fin 3 → ℝ) ≠
      WithLp.toLp 2 (![0, 1, 0] : Fin 3 → ℝ) := by
    intro h
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 0) h
    norm_num at h0
  refine ⟨h0₁, h0₂, hpush1, hpush2, ?_, ?_⟩
  · intro hind
    have h0 : ex1Param1.map 0 = 0 :=
      toLp_eq_of_coord fun k ↦ by fin_cases k <;> simp
    have h0' : ex1Param2.map 0 = 0 :=
      toLp_eq_of_coord fun k ↦ by fin_cases k <;> simp
    have hsame := hind ex1Param1 ex1Param2 0 h0₁ 0 h0₂ (h0'.trans h0.symm)
    rw [hpush2, hpush1] at hsame
    exact hneq hsame.symm
  · rintro ⟨f, hf, heq⟩
    have hrep := naturalParamGradRep_isReparametrisationInvariant
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1Model ex1Objective 2
      ex1Param1 ex1Param2 f hf heq 0 h0₂ h0₁
    rw [hpush2] at hrep
    have hf0 : f 0 = 0 := by
      have hmap0 := heq (Set.mem_univ (0 : Fin 2 → ℝ))
      have hψ0_eq : ex1Param2.map 0 = 0 :=
        toLp_eq_of_coord fun k ↦ by fin_cases k <;> simp
      rw [hψ0_eq, Function.comp_apply] at hmap0
      ext i; fin_cases i
      · have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 0) hmap0
        exact h0.symm
      · have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 1) hmap0
        have hcube : (f 0 1) ^ 3 = 0 := h1.symm
        exact (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hcube
    have hpush1_at : ∀ x : Fin 2 → ℝ, x = 0 →
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1Param1.map x
          (naturalParamGradRep 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ex1Model ex1Objective 2
            ex1Param1 x (by simp [ex1Param1])) = WithLp.toLp 2 ![1, 0, 0] := by
      rintro x rfl; exact hpush1
    rw [hpush1_at (f 0) hf0] at hrep
    exact hneq hrep.symm

end Example1

/-! ### Section 4: Finite-step trajectory remark -/

section FiniteStep

private noncomputable def ex4Curve (ξ : Fin 1 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ξ 0, (ξ 0) ^ 2]

private def ex4Reparam (θ : Fin 1 → ℝ) : Fin 1 → ℝ := fun _ ↦ (θ 0) ^ 2

private def ex4Objective (p : EuclideanSpace ℝ (Fin 2)) : ℝ := p.ofLp 0

/-- **Section 4 Remark (lines 610–617)**: On the parabola `φ(ξ) = (ξ, ξ²)` with `L(x, y) = x` and
smooth diffeomorphism `f(θ) = θ²` on `(0, ∞)` at `θ₀ = 1` (`ξ₀ = f(θ₀) = 1`), the infinitesimal
natural parameter gradients on the model agree (`(1/5, 2/5)`), whereas unit-step parameter updates
(`h = 1`) land at distinct points `(6/5, 36/25) ≠ (121/100, 14641/10000)` on the model. -/
theorem finite_step_trajectory_parametrisation_dependent :
    let φ : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun ξ ↦ WithLp.toLp 2 ![ξ 0, (ξ 0) ^ 2]
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun θ _ ↦ (θ 0) ^ 2
    let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ p.ofLp 0
    let θ₀ : Fin 1 → ℝ := fun _ ↦ 1
    let ξ₀ : Fin 1 → ℝ := f θ₀
    let step_ξ := (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ ξ₀).pinv *ᵥ
      coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ L ξ₀
    let step_θ := (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (φ ∘ f) θ₀).pinv *ᵥ
      coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (φ ∘ f) L θ₀
    naturalParamGradOnModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (φ ∘ f) L
        (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (φ ∘ f) θ₀).pinv θ₀ =
      naturalParamGradOnModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ L
        (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ ξ₀).pinv ξ₀ ∧
    φ (ξ₀ + (1 : ℝ) • step_ξ) ≠ (φ ∘ f) (θ₀ + (1 : ℝ) • step_θ) := by
  change
    let θ₀ : Fin 1 → ℝ := fun _ ↦ 1
    let ξ₀ : Fin 1 → ℝ := ex4Reparam θ₀
    let step_ξ := (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex4Curve ξ₀).pinv *ᵥ
      coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex4Curve ex4Objective ξ₀
    let step_θ := (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex4Curve ∘ ex4Reparam) θ₀).pinv *ᵥ
      coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex4Curve ∘ ex4Reparam) ex4Objective θ₀
    naturalParamGradOnModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex4Curve ∘ ex4Reparam) ex4Objective
        (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex4Curve ∘ ex4Reparam) θ₀).pinv θ₀ =
      naturalParamGradOnModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex4Curve ex4Objective
        (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex4Curve ξ₀).pinv ξ₀ ∧
    ex4Curve (ξ₀ + (1 : ℝ) • step_ξ) ≠ (ex4Curve ∘ ex4Reparam) (θ₀ + (1 : ℝ) • step_θ)
  intro θ₀ ξ₀ step_ξ step_θ
  have hξ₀ : ξ₀ = fun _ ↦ 1 := by ext i; simp [ξ₀, ex4Reparam, θ₀]
  have hφ_fd : HasFDerivAt ex4Curve
      ((toEuclideanCLE 2).toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          match i with
          | 0 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
          | 1 => (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)) ξ₀ := by
    rw [hξ₀]
    refine hasFDerivAt_toLp (hasFDerivAt_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
    · dsimp only
      have hpow := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.pow 2
        (x := (fun _ : Fin 1 ↦ (1 : ℝ)))
      have heq : (2 • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)
          (fun _ : Fin 1 ↦ (1 : ℝ))) ^ (2 - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0 =
          (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0 := by
        ext v; simp
      rw [heq] at hpow
      exact hpow
  have hf_fd : HasFDerivAt ex4Reparam
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) θ₀ := by
    refine hasFDerivAt_pi.mpr fun _ ↦ ?_
    dsimp only [ex4Reparam]
    have hpow := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.pow 2
      (x := θ₀)
    have heq : (2 • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) θ₀) ^ (2 - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0 =
        (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0 := by
      ext v; simp; norm_num
    rw [heq] at hpow
    exact hpow
  have hψ_fd : HasFDerivAt (ex4Curve ∘ ex4Reparam)
      ((toEuclideanCLE 2).toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          match i with
          | 0 => (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
          | 1 => (4 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)) θ₀ := by
    have hcomp := hφ_fd.comp θ₀ hf_fd
    convert hcomp using 1
    ext v i; fin_cases i
    · simp [toEuclideanCLE]
    · simp [toEuclideanCLE]; ring
  have hvφ : pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex4Curve ξ₀ 0 =
      WithLp.toLp 2 ![1, 2] := by
    rw [pushforwardCoordVec_of_hasFDerivAt hφ_fd 0]
    exact toLp_eq_of_coord fun i ↦ by fin_cases i <;> simp
  have hvψ : pushforwardCoordVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex4Curve ∘ ex4Reparam) θ₀ 0 =
      WithLp.toLp 2 ![2, 4] := by
    rw [pushforwardCoordVec_of_hasFDerivAt hψ_fd 0]
    exact toLp_eq_of_coord fun i ↦ by fin_cases i <;> simp
  have hGφ : gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex4Curve ξ₀ = !![5] := by
    ext i j; fin_cases i; fin_cases j
    simp [gramMatrix_apply, hvφ, inner_tangentSpace_toLp]; norm_num
  have hGψ : gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex4Curve ∘ ex4Reparam) θ₀ = !![20] := by
    ext i j; fin_cases i; fin_cases j
    simp [gramMatrix_apply, hvψ, inner_tangentSpace_toLp]; norm_num
  have hmp5 : (!![(5 : ℝ)]).pinv = !![(1 : ℝ) / 5] := by
    refine (pinv_eq_of_penrose ?_ ?_ ?_ ?_).symm <;>
      (ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply])
  have hmp20 : (!![(20 : ℝ)]).pinv = !![(1 : ℝ) / 20] := by
    refine (pinv_eq_of_penrose ?_ ?_ ?_ ?_).symm <;>
      (ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply])
  have hL_cd : ContDiff ℝ ∞ ex4Objective :=
    contDiff_pi.mp ((toEuclideanCLE 2).symm.contDiff) 0
  have hgφ : coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex4Curve ex4Objective ξ₀ = ![1] := by
    ext i; fin_cases i
    exact (coordGrad_eq_of_eq hφ_fd.differentiableAt.mdifferentiableAt
      (hL_cd.contMDiff.mdifferentiableAt (by simp))
      (funext fun ξ ↦ by simp [ex4Objective, ex4Curve])
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt 0).trans (by simp)
  have hgψ : coordGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex4Curve ∘ ex4Reparam) ex4Objective θ₀ =
      ![2] := by
    have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.pow 2
      (x := θ₀)
    ext i; fin_cases i
    exact (coordGrad_eq_of_eq hψ_fd.differentiableAt.mdifferentiableAt
      (hL_cd.contMDiff.mdifferentiableAt (by simp))
      (funext fun θ ↦ by simp [ex4Objective, ex4Curve, ex4Reparam]) h2 0).trans (by simp [θ₀])
  have hinf1 : naturalParamGradOnModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex4Curve ex4Objective
      (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ex4Curve ξ₀).pinv ξ₀ =
      WithLp.toLp 2 ![1 / 5, 2 / 5] := by
    rw [naturalParamGradOnModel_def, hGφ, hmp5, hgφ, Fin.sum_univ_one, hvφ]
    exact toLp_eq_of_coord fun i ↦ by fin_cases i <;> simp [Matrix.mulVec, dotProduct]; norm_num
  have hinf2 : naturalParamGradOnModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex4Curve ∘ ex4Reparam)
      ex4Objective
      (gramMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ex4Curve ∘ ex4Reparam) θ₀).pinv
      θ₀ = WithLp.toLp 2 ![1 / 5, 2 / 5] := by
    rw [naturalParamGradOnModel_def, hGψ, hmp20, hgψ, Fin.sum_univ_one, hvψ]
    exact toLp_eq_of_coord fun i ↦ by fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> norm_num
  refine ⟨hinf2.trans hinf1.symm, ?_⟩
  have hsξ : step_ξ = ![1 / 5] := by
    ext i; fin_cases i; simp [step_ξ, hGφ, hmp5, hgφ]
  have hsθ : step_θ = ![1 / 10] := by
    ext i; fin_cases i; simp [step_θ, hGψ, hmp20, hgψ]; norm_num
  intro hstep
  have hx := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hstep
  simp [ex4Curve, ex4Reparam, hξ₀, θ₀, hsξ, hsθ] at hx
  norm_num at hx

end FiniteStep

end Papers.arxiv_2206_15273
