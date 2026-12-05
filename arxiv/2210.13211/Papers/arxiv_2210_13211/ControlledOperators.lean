module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Fakhr-dine Nhari, P. Sam
   Johnson, "Controlled continuous $g$-frames and their duals in Hilbert spaces",
   arXiv:2210.13211, https://arxiv.org/abs/2210.13211. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13211.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Controlled Continuous $g$-Frame Operators and Trigonometric Examples

This module formalizes the controlled continuous $g$-analysis, $g$-synthesis, and $g$-frame
operators of Section 1 of Mohamed Rossafi, Fakhr-dine Nhari, and P. Sam Johnson,
*"Controlled continuous $g$-frames and their duals in Hilbert spaces"* (`arXiv:2210.13211`),
together with repaired versions of Example 1.5 and an infinite-dimensional non-vacuity witness.

## Main declarations

- `controlledGAnalysisCLM`, `controlledGSynthesisCLM`, `controlledGFrameCLM`: $(P, Q)$-controlled
  continuous $g$-analysis, $g$-synthesis, and $g$-frame operators.
- `controlledGFrameCLM_eq_synthesis_comp_analysis`,
  `isStrictlyPositive_controlledGFrameCLM_of_commute`: factorization and strict positivity under
  operator commutativity.
- `trigFunctional`, `diagTrigOp`, `example_1_5_repaired`, `example_1_5_diagonal_repaired`,
  `exists_controlledContinuousGFrame_lp`: concrete trigonometric and infinite-dimensional
  $\ell^2(\mathbb{N}; \mathbb{C})$ controlled continuous $g$-frames.

## Source correspondence

- `main.tex` L177–190 (controlled synthesis, analysis, and frame operators):
  `controlledGSynthesisCLM`, `controlledGAnalysisCLM`, `controlledGFrameCLM`,
  `controlledGSynthesisCLM_mk_eq_integral`, `isStrictlyPositive_controlledGFrameCLM_of_commute`.
- `main.tex` L191–195 (Example 1.5): `trigFunctional`, `diagTrigOp`, `example_1_5_repaired`,
  `example_1_5_diagonal_repaired`.

## Formalization Notes

- Positivity of $S_{P\Lambda Q} = Q S_\Lambda P$ (`main.tex` L189) requires operator commutativity,
  and Example 1.5 (`main.tex` L191–195) requires dimensional and commutativity repairs; see
  `README.md#formalization-notes` and `Papers/arxiv_2210_13211/Errata.lean`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2210_13211

/-! ### Controlled Analysis, Synthesis, and Frame Operators -/

section ControlledAnalysisSynthesis

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
  [MeasurableSpace Ω] {K : Ω → Type*} [∀ w, NormedAddCommGroup (K w)]
  [∀ w, InnerProductSpace 𝕜 (K w)] {e : ℕ → ∀ w : Ω, K w}

/-- **Controlled continuous $g$-analysis operator**
`T_{PΛQ}^* : H →L[𝕜] FiberDirectIntegralL2 he μ`, mapping `f` to `{Λ_w (PQ)^{1/2} f}_w`. -/
def controlledGAnalysisCLM (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e) (μ : Measure Ω)
    (P Q : H →L[𝕜] H) (Λ : ∀ w : Ω, H →L[𝕜] K w) :
    H →L[𝕜] InnerProductSpace.FiberDirectIntegralL2 he μ :=
  InnerProductSpace.contGAnalysisCLM he μ (fun w ↦ (Λ w).comp (CFC.sqrt (P ∘L Q)))

/-- Definitional equation for `controlledGAnalysisCLM`. -/
theorem controlledGAnalysisCLM_def (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e) (μ : Measure Ω)
    (P Q : H →L[𝕜] H) (Λ : ∀ w : Ω, H →L[𝕜] K w) :
    controlledGAnalysisCLM he μ P Q Λ =
      InnerProductSpace.contGAnalysisCLM he μ (fun w ↦ (Λ w).comp (CFC.sqrt (P ∘L Q))) := rfl

/-- Evaluation of `controlledGAnalysisCLM` on `f : H`. -/
theorem controlledGAnalysisCLM_apply (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure Ω} {P Q : H →L[𝕜] H} {Λ : ∀ w : Ω, H →L[𝕜] K w}
    (hmeas : InnerProductSpace.IsMeasurableGFamily e μ Λ)
    (hbess : InnerProductSpace.IsContinuousGBessel μ Λ) (f : H) :
    controlledGAnalysisCLM he μ P Q Λ f =
      InnerProductSpace.FiberDirectIntegralL2.mk he μ
        (fun w ↦ Λ w (CFC.sqrt (P ∘L Q) f))
        ((hmeas.comp_right (CFC.sqrt (P ∘L Q))).isSquareIntegrableFiberSection_apply
          (let ⟨_, hB⟩ := hbess; (hB.comp_right (CFC.sqrt (P ∘L Q))).isContinuousGBessel) f) :=
  InnerProductSpace.contGAnalysisCLM_apply he (hmeas.comp_right _)
    (let ⟨_, hB⟩ := hbess; (hB.comp_right _).isContinuousGBessel) f

/-- Squared direct-integral norm of `controlledGAnalysisCLM he μ P Q Λ f`. -/
theorem norm_controlledGAnalysisCLM_apply_sq (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure Ω} {P Q : H →L[𝕜] H} {Λ : ∀ w : Ω, H →L[𝕜] K w}
    (hmeas : InnerProductSpace.IsMeasurableGFamily e μ Λ)
    (hbess : InnerProductSpace.IsContinuousGBessel μ Λ) (f : H) :
    ‖controlledGAnalysisCLM he μ P Q Λ f‖ ^ 2 = ∫ w, ‖Λ w (CFC.sqrt (P ∘L Q) f)‖ ^ 2 ∂μ :=
  InnerProductSpace.norm_contGAnalysisCLM_apply_sq he (hmeas.comp_right _)
    (let ⟨_, hB⟩ := hbess; (hB.comp_right _).isContinuousGBessel) f

end ControlledAnalysisSynthesis

section ControlledSynthesisComplete

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace Ω] {K : Ω → Type*} [∀ w, NormedAddCommGroup (K w)]
  [∀ w, InnerProductSpace 𝕜 (K w)] [∀ w, CompleteSpace (K w)]
  {e : ℕ → ∀ w : Ω, K w}

section SynthesisAlgebra

variable [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

/-- **Controlled continuous $g$-synthesis operator**
`T_{PΛQ} : FiberDirectIntegralL2 he μ →L[𝕜] H`, defined as the Hilbert adjoint of
`controlledGAnalysisCLM he μ P Q Λ`. -/
def controlledGSynthesisCLM (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e) (μ : Measure Ω)
    (P Q : H →L[𝕜] H) (Λ : ∀ w : Ω, H →L[𝕜] K w) :
    InnerProductSpace.FiberDirectIntegralL2 he μ →L[𝕜] H :=
  InnerProductSpace.contGSynthesisCLM he μ (fun w ↦ (Λ w).comp (CFC.sqrt (P ∘L Q)))

/-- Definitional equation for `controlledGSynthesisCLM`. -/
theorem controlledGSynthesisCLM_def (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Ω) (P Q : H →L[𝕜] H) (Λ : ∀ w : Ω, H →L[𝕜] K w) :
    controlledGSynthesisCLM he μ P Q Λ =
      InnerProductSpace.contGSynthesisCLM he μ (fun w ↦ (Λ w).comp (CFC.sqrt (P ∘L Q))) := rfl

/-- The adjoint of `controlledGSynthesisCLM` is `controlledGAnalysisCLM`. -/
@[simp]
theorem adjoint_controlledGSynthesisCLM (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Ω) (P Q : H →L[𝕜] H) (Λ : ∀ w : Ω, H →L[𝕜] K w) :
    (controlledGSynthesisCLM he μ P Q Λ).adjoint = controlledGAnalysisCLM he μ P Q Λ :=
  InnerProductSpace.adjoint_contGSynthesisCLM he μ _

/-- The adjoint of `controlledGAnalysisCLM` is `controlledGSynthesisCLM`. -/
@[simp]
theorem adjoint_controlledGAnalysisCLM (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Ω) (P Q : H →L[𝕜] H) (Λ : ∀ w : Ω, H →L[𝕜] K w) :
    (controlledGAnalysisCLM he μ P Q Λ).adjoint = controlledGSynthesisCLM he μ P Q Λ := rfl

/-- Factorization `controlledGSynthesisCLM he μ P Q Λ = (CFC.sqrt (P ∘L Q)) ∘L T_Λ`. -/
theorem controlledGSynthesisCLM_eq_cfcSqrt_comp (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure Ω} (P Q : H →L[𝕜] H) {Λ : ∀ w : Ω, H →L[𝕜] K w}
    (hmeas : InnerProductSpace.IsMeasurableGFamily e μ Λ)
    (hbess : InnerProductSpace.IsContinuousGBessel μ Λ) :
    controlledGSynthesisCLM he μ P Q Λ =
      (CFC.sqrt (P ∘L Q)).comp (InnerProductSpace.contGSynthesisCLM he μ Λ) := by
  have heq : (fun w ↦ (Λ w).comp (CFC.sqrt (P ∘L Q))) =
      fun w ↦ (Λ w).comp (CFC.sqrt (P ∘L Q)).adjoint := by
    ext w f
    rw [adjoint_cfcSqrt]
  rw [controlledGSynthesisCLM_def, heq]
  exact InnerProductSpace.contGSynthesisCLM_comp_adjoint he hmeas hbess (CFC.sqrt (P ∘L Q))

end SynthesisAlgebra

/-- Bochner integral coincidence for `controlledGSynthesisCLM`:
`T_{PΛQ} [f] = ∫ w, (PQ)^{1/2} (Λ_w^* f_w) ∂μ` whenever the integrand is Bochner integrable. -/
theorem controlledGSynthesisCLM_mk_eq_integral [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure Ω} (P Q : H →L[𝕜] H) {Λ : ∀ w : Ω, H →L[𝕜] K w}
    (hmeas : InnerProductSpace.IsMeasurableGFamily e μ Λ)
    (hbess : InnerProductSpace.IsContinuousGBessel μ Λ) (f : ∀ w : Ω, K w)
    (hf : InnerProductSpace.IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ f)
    (hint : Integrable (fun w ↦ CFC.sqrt (P ∘L Q) ((Λ w).adjoint (f w))) μ) :
    controlledGSynthesisCLM he μ P Q Λ (InnerProductSpace.FiberDirectIntegralL2.mk he μ f hf) =
      ∫ w, CFC.sqrt (P ∘L Q) ((Λ w).adjoint (f w)) ∂μ := by
  have hbess' : InnerProductSpace.IsContinuousGBessel μ (fun w ↦ (Λ w).comp (CFC.sqrt (P ∘L Q))) :=
    let ⟨_, hB⟩ := hbess; (hB.comp_right (CFC.sqrt (P ∘L Q))).isContinuousGBessel
  have heq_adj : (fun w ↦ ((Λ w).comp (CFC.sqrt (P ∘L Q))).adjoint (f w)) =
      fun w ↦ CFC.sqrt (P ∘L Q) ((Λ w).adjoint (f w)) := by
    ext w
    rw [ContinuousLinearMap.adjoint_comp, adjoint_cfcSqrt, comp_apply]
  have hint' : Integrable (fun w ↦ ((Λ w).comp (CFC.sqrt (P ∘L Q))).adjoint (f w)) μ :=
    heq_adj ▸ hint
  rw [controlledGSynthesisCLM_def,
    InnerProductSpace.contGSynthesisCLM_mk_eq_integral he (hmeas.comp_right _) hbess' f hf hint',
    heq_adj]

end ControlledSynthesisComplete

section ControlledFrameOperator

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace Ω] {K : Ω → Type*} [∀ w, NormedAddCommGroup (K w)]
  [∀ w, InnerProductSpace 𝕜 (K w)] [∀ w, CompleteSpace (K w)]
  {e : ℕ → ∀ w : Ω, K w}

/-- **Controlled continuous $g$-frame operator** `S_{PΛQ} := Q ∘L S_Λ ∘L P : H →L[𝕜] H`. -/
def controlledGFrameCLM (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e) (μ : Measure Ω)
    (P Q : H →L[𝕜] H) (Λ : ∀ w : Ω, H →L[𝕜] K w) : H →L[𝕜] H :=
  Q.comp ((InnerProductSpace.contGFrameCLM he μ Λ).comp P)

/-- Definitional equation for `controlledGFrameCLM`. -/
theorem controlledGFrameCLM_def (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e) (μ : Measure Ω)
    (P Q : H →L[𝕜] H) (Λ : ∀ w : Ω, H →L[𝕜] K w) :
    controlledGFrameCLM he μ P Q Λ =
      Q.comp ((InnerProductSpace.contGFrameCLM he μ Λ).comp P) := rfl

/-- Pointwise evaluation `controlledGFrameCLM he μ P Q Λ f = Q (S_Λ (P f))`. -/
@[simp, grind =]
theorem controlledGFrameCLM_apply (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e) (μ : Measure Ω)
    (P Q : H →L[𝕜] H) (Λ : ∀ w : Ω, H →L[𝕜] K w) (f : H) :
    controlledGFrameCLM he μ P Q Λ f = Q (InnerProductSpace.contGFrameCLM he μ Λ (P f)) := rfl

/-- Weak-integral formula for `controlledGFrameCLM`: when `Q` is self-adjoint,
`⟪f, controlledGFrameCLM he μ P Q Λ f⟫_𝕜 = ∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ`. -/
theorem inner_self_controlledGFrameCLM (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure Ω} {P Q : H →L[𝕜] H} (hQ : IsSelfAdjoint Q) {Λ : ∀ w : Ω, H →L[𝕜] K w}
    (hmeas : InnerProductSpace.IsMeasurableGFamily e μ Λ)
    (hbess : InnerProductSpace.IsContinuousGBessel μ Λ) (f : H) :
    ⟪f, controlledGFrameCLM he μ P Q Λ f⟫_𝕜 = ∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ := by
  calc ⟪f, controlledGFrameCLM he μ P Q Λ f⟫_𝕜
      = ⟪Q.adjoint f, InnerProductSpace.contGFrameCLM he μ Λ (P f)⟫_𝕜 := by
          rw [controlledGFrameCLM_apply, Q.adjoint_inner_left]
    _ = ⟪Q f, InnerProductSpace.contGFrameCLM he μ Λ (P f)⟫_𝕜 := by rw [hQ.adjoint_eq]
    _ = ⟪InnerProductSpace.contGFrameCLM he μ Λ (Q f), P f⟫_𝕜 :=
          ((InnerProductSpace.isSelfAdjoint_contGFrameCLM he μ Λ).isSymmetric (Q f) (P f)).symm
    _ = ⟪InnerProductSpace.contGAnalysisCLM he μ Λ (Q f),
          InnerProductSpace.contGAnalysisCLM he μ Λ (P f)⟫_𝕜 :=
          InnerProductSpace.inner_contGFrameCLM_left he μ Λ (Q f) (P f)
    _ = ∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ :=
          InnerProductSpace.inner_contGAnalysisCLM_apply he hmeas hbess hmeas hbess (Q f) (P f)

/-- Real quadratic form of `controlledGFrameCLM`: when `Q` is self-adjoint,
`RCLike.re ⟪controlledGFrameCLM he μ P Q Λ f, f⟫_𝕜 =
RCLike.re (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ)`. -/
theorem re_inner_controlledGFrameCLM_self (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure Ω} {P Q : H →L[𝕜] H} (hQ : IsSelfAdjoint Q) {Λ : ∀ w : Ω, H →L[𝕜] K w}
    (hmeas : InnerProductSpace.IsMeasurableGFamily e μ Λ)
    (hbess : InnerProductSpace.IsContinuousGBessel μ Λ) (f : H) :
    RCLike.re ⟪controlledGFrameCLM he μ P Q Λ f, f⟫_𝕜 =
      RCLike.re (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) := by
  rw [inner_re_symm, inner_self_controlledGFrameCLM he hQ hmeas hbess f]

/-- Adjoint of `controlledGFrameCLM`: for self-adjoint `P, Q`,
`(controlledGFrameCLM he μ P Q Λ).adjoint = controlledGFrameCLM he μ Q P Λ`. -/
@[simp]
theorem adjoint_controlledGFrameCLM (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure Ω} {P Q : H →L[𝕜] H} (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q)
    (Λ : ∀ w : Ω, H →L[𝕜] K w) :
    (controlledGFrameCLM he μ P Q Λ).adjoint = controlledGFrameCLM he μ Q P Λ := by
  rw [controlledGFrameCLM_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    hP.adjoint_eq, hQ.adjoint_eq,
    (InnerProductSpace.isSelfAdjoint_contGFrameCLM he μ Λ).adjoint_eq, comp_assoc,
    controlledGFrameCLM_def]

variable [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

/-- When `0 ≤ P`, `0 ≤ Q`, `Commute P Q`, `Commute P S_Λ`, and `Commute Q S_Λ`, the controlled
frame operator factors as `S_{PΛQ} = T_{PΛQ} ∘L T_{PΛQ}^*`. -/
theorem controlledGFrameCLM_eq_synthesis_comp_analysis
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure Ω} {P Q : H →L[𝕜] H} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : Commute P Q)
    {Λ : ∀ w : Ω, H →L[𝕜] K w} (hmeas : InnerProductSpace.IsMeasurableGFamily e μ Λ)
    (hbess : InnerProductSpace.IsContinuousGBessel μ Λ)
    (hPS : Commute P (InnerProductSpace.contGFrameCLM he μ Λ))
    (hQS : Commute Q (InnerProductSpace.contGFrameCLM he μ Λ)) :
    controlledGFrameCLM he μ P Q Λ =
      (controlledGSynthesisCLM he μ P Q Λ).comp (controlledGAnalysisCLM he μ P Q Λ) := by
  have hsqrt_S : Commute (CFC.sqrt (P ∘L Q)) (InnerProductSpace.contGFrameCLM he μ Λ) :=
    commute_cfcSqrt_left (hPS.mul_left hQS)
  have hPQ0 : 0 ≤ P ∘L Q := _root_.Commute.mul_nonneg hP hQ hPQ
  rw [controlledGSynthesisCLM_eq_cfcSqrt_comp he P Q hmeas hbess, controlledGAnalysisCLM_def,
    InnerProductSpace.contGAnalysisCLM_comp_right he hmeas hbess (CFC.sqrt (P ∘L Q)),
    comp_assoc, ← comp_assoc (InnerProductSpace.contGSynthesisCLM he μ Λ),
    ← InnerProductSpace.contGFrameCLM_def]
  calc Q ∘L InnerProductSpace.contGFrameCLM he μ Λ ∘L P
      = (Q ∘L P) ∘L InnerProductSpace.contGFrameCLM he μ Λ := by
          rw [comp_assoc, show InnerProductSpace.contGFrameCLM he μ Λ ∘L P =
            P ∘L InnerProductSpace.contGFrameCLM he μ Λ from hPS.symm.eq, ← comp_assoc]
    _ = (P ∘L Q) ∘L InnerProductSpace.contGFrameCLM he μ Λ := by
          rw [show Q ∘L P = P ∘L Q from hPQ.symm.eq]
    _ = (CFC.sqrt (P ∘L Q) ∘L CFC.sqrt (P ∘L Q)) ∘L InnerProductSpace.contGFrameCLM he μ Λ := by
          rw [cfcSqrt_comp_cfcSqrt hPQ0]
    _ = CFC.sqrt (P ∘L Q) ∘L (CFC.sqrt (P ∘L Q) ∘L InnerProductSpace.contGFrameCLM he μ Λ) := by
          simp only [comp_assoc]
    _ = CFC.sqrt (P ∘L Q) ∘L (InnerProductSpace.contGFrameCLM he μ Λ ∘L CFC.sqrt (P ∘L Q)) := by
          rw [show CFC.sqrt (P ∘L Q) ∘L InnerProductSpace.contGFrameCLM he μ Λ =
            InnerProductSpace.contGFrameCLM he μ Λ ∘L CFC.sqrt (P ∘L Q) from hsqrt_S.eq]

/-- When `0 ≤ P`, `0 ≤ Q`, `Commute P Q`, `Commute P S_Λ`, and `Commute Q S_Λ`, the controlled
frame operator `S_{PΛQ}` is self-adjoint. -/
theorem isSelfAdjoint_controlledGFrameCLM_of_commute
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure Ω} {P Q : H →L[𝕜] H} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : Commute P Q)
    {Λ : ∀ w : Ω, H →L[𝕜] K w} (hmeas : InnerProductSpace.IsMeasurableGFamily e μ Λ)
    (hbess : InnerProductSpace.IsContinuousGBessel μ Λ)
    (hPS : Commute P (InnerProductSpace.contGFrameCLM he μ Λ))
    (hQS : Commute Q (InnerProductSpace.contGFrameCLM he μ Λ)) :
    IsSelfAdjoint (controlledGFrameCLM he μ P Q Λ) := by
  rw [controlledGFrameCLM_eq_synthesis_comp_analysis he hP hQ hPQ hmeas hbess hPS hQS,
    controlledGSynthesisCLM_def, controlledGAnalysisCLM_def,
    InnerProductSpace.contGSynthesisCLM_def]
  exact (ContinuousLinearMap.isPositive_adjoint_comp_self _).isSelfAdjoint

/-- When `P, Q` are strictly positive and commute with each other and with `S_Λ` for a continuous
$g$-frame `Λ`, the controlled frame operator `S_{PΛQ}` is strictly positive. -/
theorem isStrictlyPositive_controlledGFrameCLM_of_commute
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e) {μ : Measure Ω} {P Q : H →L[𝕜] H}
    (hP : _root_.IsStrictlyPositive P) (hQ : _root_.IsStrictlyPositive Q) (hPQ : Commute P Q)
    {Λ : ∀ w : Ω, H →L[𝕜] K w} (hmeas : InnerProductSpace.IsMeasurableGFamily e μ Λ)
    (hframe : InnerProductSpace.IsContinuousGFrame μ Λ)
    (hPS : Commute P (InnerProductSpace.contGFrameCLM he μ Λ))
    (hQS : Commute Q (InnerProductSpace.contGFrameCLM he μ Λ)) :
    _root_.IsStrictlyPositive (controlledGFrameCLM he μ P Q Λ) := by
  have hS : _root_.IsStrictlyPositive (InnerProductSpace.contGFrameCLM he μ Λ) := by
    rw [_root_.IsStrictlyPositive.iff_of_unital, nonneg_iff_isPositive]
    exact ⟨InnerProductSpace.isPositive_contGFrameCLM he μ Λ,
      (InnerProductSpace.isContinuousGFrame_iff_isUnit_contGFrameCLM he hmeas).mp hframe⟩
  have hSP : _root_.IsStrictlyPositive (InnerProductSpace.contGFrameCLM he μ Λ ∘L P) :=
    isStrictlyPositive_comp hS hP hPS.symm
  have hQ_SP : Commute Q (InnerProductSpace.contGFrameCLM he μ Λ ∘L P) :=
    hQS.mul_right hPQ.symm
  exact isStrictlyPositive_comp hQ hSP hQ_SP

end ControlledFrameOperator

/-! ### Repaired Example 1.5 and Infinite-Dimensional `lp` Witness -/

section ExamplesAndWitnesses

/-- Scalar functional `Λ_w(x₀, x₁) = cos w * x₀ + sin w * x₁` on `EuclideanSpace ℝ (Fin 2)`. -/
def trigFunctional (w : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ Real.cos w * x 0 + Real.sin w * x 1
      map_add' := fun x y ↦ by simp only [WithLp.ofLp_add, Pi.add_apply]; ring
      map_smul' := fun c x ↦ by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

/-- Definitional equation for `trigFunctional`. -/
theorem trigFunctional_def (w : ℝ) :
    trigFunctional w = LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ Real.cos w * x 0 + Real.sin w * x 1
        map_add' := fun x y ↦ by simp only [WithLp.ofLp_add, Pi.add_apply]; ring
        map_smul' := fun c x ↦ by
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring } := rfl

@[simp, grind =]
theorem trigFunctional_apply (w : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    trigFunctional w x = Real.cos w * x 0 + Real.sin w * x 1 := rfl

/-- Diagonal trigonometric operator `(x₀, x₁) ↦ (cos w * x₀, sin w * x₁)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def diagTrigOp (w : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![Real.cos w * x 0, Real.sin w * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

/-- Definitional equation for `diagTrigOp`. -/
theorem diagTrigOp_def (w : ℝ) :
    diagTrigOp w = LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 ![Real.cos w * x 0, Real.sin w * x 1]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_left_comm] } := rfl

@[simp, grind =]
theorem diagTrigOp_apply (w : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diagTrigOp w x = WithLp.toLp 2 ![Real.cos w * x 0, Real.sin w * x 1] := rfl

private lemma integral_cos_sq_Icc :
    (∫ w in Set.Icc (0 : ℝ) (2 * Real.pi), Real.cos w ^ 2) = Real.pi := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  simp

private lemma integral_sin_sq_Icc :
    (∫ w in Set.Icc (0 : ℝ) (2 * Real.pi), Real.sin w ^ 2) = Real.pi := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  simp

private lemma integral_cos_mul_sin_Icc :
    (∫ w in Set.Icc (0 : ℝ) (2 * Real.pi), Real.cos w * Real.sin w) = 0 := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have heq : (fun w : ℝ ↦ Real.cos w * Real.sin w) = fun w ↦ Real.sin w * Real.cos w := by
    ext w; ring
  rw [heq]
  simp

private lemma integral_trigFunctional_pair (u v : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun w : ℝ ↦ trigFunctional w u * trigFunctional w v)
        (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))) ∧
      (∫ w in Set.Icc (0 : ℝ) (2 * Real.pi), trigFunctional w u * trigFunctional w v) =
        Real.pi * ⟪u, v⟫_ℝ := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))
  have h1 : Integrable (fun w : ℝ ↦ (u 0 * v 0) * Real.cos w ^ 2) μ :=
    ((Real.continuous_cos.pow 2).continuousOn.integrableOn_Icc).const_mul _
  have h2 : Integrable (fun w : ℝ ↦ (u 0 * v 1 + u 1 * v 0) * (Real.cos w * Real.sin w)) μ :=
    ((Real.continuous_cos.mul Real.continuous_sin).continuousOn.integrableOn_Icc).const_mul _
  have h3 : Integrable (fun w : ℝ ↦ (u 1 * v 1) * Real.sin w ^ 2) μ :=
    ((Real.continuous_sin.pow 2).continuousOn.integrableOn_Icc).const_mul _
  have h12 : Integrable (fun w : ℝ ↦ (u 0 * v 0) * Real.cos w ^ 2 +
      (u 0 * v 1 + u 1 * v 0) * (Real.cos w * Real.sin w)) μ := h1.add h2
  have hexp : (fun w : ℝ ↦ trigFunctional w u * trigFunctional w v) =
      fun w ↦ (u 0 * v 0) * Real.cos w ^ 2 +
        (u 0 * v 1 + u 1 * v 0) * (Real.cos w * Real.sin w) +
        (u 1 * v 1) * Real.sin w ^ 2 := by
    ext w
    simp only [trigFunctional_apply]
    ring
  refine ⟨by rw [hexp]; exact h12.add h3, ?_⟩
  change (∫ w, trigFunctional w u * trigFunctional w v ∂μ) = Real.pi * ⟪u, v⟫_ℝ
  rw [hexp, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
    integral_const_mul, integral_const_mul]
  change (u 0 * v 0) * (∫ w in Set.Icc (0 : ℝ) (2 * Real.pi), Real.cos w ^ 2) +
      (u 0 * v 1 + u 1 * v 0) *
        (∫ w in Set.Icc (0 : ℝ) (2 * Real.pi), Real.cos w * Real.sin w) +
      (u 1 * v 1) * (∫ w in Set.Icc (0 : ℝ) (2 * Real.pi), Real.sin w ^ 2) =
    Real.pi * ⟪u, v⟫_ℝ
  rw [integral_cos_sq_Icc, integral_cos_mul_sin_Icc, integral_sin_sq_Icc,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  ring

private lemma integral_diagTrigOp_pair (u v : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun w : ℝ ↦ ⟪diagTrigOp w u, diagTrigOp w v⟫_ℝ)
        (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))) ∧
      (∫ w in Set.Icc (0 : ℝ) (2 * Real.pi), ⟪diagTrigOp w u, diagTrigOp w v⟫_ℝ) =
        Real.pi * ⟪u, v⟫_ℝ := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))
  have h1 : Integrable (fun w : ℝ ↦ (u 0 * v 0) * Real.cos w ^ 2) μ :=
    ((Real.continuous_cos.pow 2).continuousOn.integrableOn_Icc).const_mul _
  have h2 : Integrable (fun w : ℝ ↦ (u 1 * v 1) * Real.sin w ^ 2) μ :=
    ((Real.continuous_sin.pow 2).continuousOn.integrableOn_Icc).const_mul _
  have hexp : (fun w : ℝ ↦ ⟪diagTrigOp w u, diagTrigOp w v⟫_ℝ) =
      fun w ↦ (u 0 * v 0) * Real.cos w ^ 2 + (u 1 * v 1) * Real.sin w ^ 2 := by
    ext w
    simp only [diagTrigOp_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨by rw [hexp]; exact h1.add h2, ?_⟩
  change (∫ w, ⟪diagTrigOp w u, diagTrigOp w v⟫_ℝ ∂μ) = Real.pi * ⟪u, v⟫_ℝ
  rw [hexp, integral_add h1 h2, integral_const_mul, integral_const_mul]
  change (u 0 * v 0) * (∫ w in Set.Icc (0 : ℝ) (2 * Real.pi), Real.cos w ^ 2) +
      (u 1 * v 1) * (∫ w in Set.Icc (0 : ℝ) (2 * Real.pi), Real.sin w ^ 2) =
    Real.pi * ⟪u, v⟫_ℝ
  rw [integral_cos_sq_Icc, integral_sin_sq_Icc, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_two]
  ring

private lemma continuous_diagTrigOp_apply (z : EuclideanSpace ℝ (Fin 2)) :
    Continuous fun w : ℝ ↦ diagTrigOp w z := by
  have heq : (fun w : ℝ ↦ diagTrigOp w z) =
      fun w ↦ Real.cos w • WithLp.toLp 2 ![z 0, 0] + Real.sin w • WithLp.toLp 2 ![0, z 1] := by
    ext w i
    fin_cases i <;> simp [diagTrigOp_apply]
  rw [heq]
  exact (Real.continuous_cos.smul continuous_const).add
    (Real.continuous_sin.smul continuous_const)

private lemma norm_sq_bounds_of_isStrictlyPositive_real
    {P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hP : _root_.IsStrictlyPositive P) :
    ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        α ^ 2 * ‖x‖ ^ 2 ≤ ‖P x‖ ^ 2 ∧ ‖P x‖ ^ 2 ≤ β ^ 2 * ‖x‖ ^ 2 := by
  have hPsa : IsSelfAdjoint P := hP.nonneg.isSelfAdjoint
  obtain ⟨α, β, hα, hαβ, hlo, hhi⟩ :=
    (exists_loewner_bounds_iff_isPositive_and_isUnit P).mpr
      ⟨nonneg_iff_isPositive.mp hP.nonneg, hP.isUnit⟩
  have hfb := (smul_one_le_and_le_smul_one_iff_formBounds hPsa α β).mp ⟨hlo, hhi⟩
  refine ⟨α, β, hα, hαβ, fun x ↦ ?_⟩
  have hx_lo := (ContinuousLinearMap.lowerFormBoundOn_iff P ⊤ α).mp hfb.1 x Submodule.mem_top
  have hx_hi := (ContinuousLinearMap.upperFormBoundOn_iff P ⊤ β).mp hfb.2 x Submodule.mem_top
  rw [RCLike.re_to_real] at hx_lo hx_hi
  have hP_norm : ‖P‖ ≤ β :=
    (opNorm_le_iff_le_smul_one_of_nonneg hP.nonneg (hα.le.trans hαβ)).mpr hhi
  have hnorm_le : ‖P x‖ ≤ β * ‖x‖ :=
    (P.le_opNorm x).trans (mul_le_mul_of_nonneg_right hP_norm (norm_nonneg x))
  have hnorm_ge : α * ‖x‖ ≤ ‖P x‖ := by
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hcs := real_inner_le_norm (P x) x
      exact le_of_mul_le_mul_right (by nlinarith [hx_lo]) (norm_pos_iff.mpr hx0)
  exact ⟨by simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hnorm_ge 2,
    by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2⟩

/-- On `H = EuclideanSpace ℝ (Fin 2)` over `[0, 2π]` with restricted Lebesgue measure, the scalar
functional family `Λ_w(x, y) = x cos w + y sin w` is a `(P, Q)`-controlled continuous $g$-frame
for any commuting positive invertible operators `P, Q ∈ GL⁺(H)`. -/
theorem example_1_5_repaired
    {P Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hP : _root_.IsStrictlyPositive P) (hQ : _root_.IsStrictlyPositive Q) (hPQ : Commute P Q) :
    IsControlledContinuousGFrame
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) (2 * Real.pi)))
      P Q trigFunctional := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) (2 * Real.pi))
  have hbess : InnerProductSpace.IsContinuousGBessel μ trigFunctional := by
    refine ⟨Real.pi, Real.pi_pos.le, fun f ↦ ?_⟩
    obtain ⟨hint, heq⟩ := integral_trigFunctional_pair f f
    have hsq : (fun w ↦ ‖trigFunctional w f‖ ^ 2) =
        fun w ↦ trigFunctional w f * trigFunctional w f := by
      ext w; rw [Real.norm_eq_abs, sq_abs, sq]
    rw [hsq, heq, real_inner_self_eq_norm_sq]
    exact ⟨hint, le_rfl⟩
  have hPQsp : _root_.IsStrictlyPositive (P ∘L Q) := isStrictlyPositive_comp hP hQ hPQ
  obtain ⟨A, B, hA, hAB, hlo, hhi⟩ :=
    (exists_loewner_bounds_iff_isPositive_and_isUnit (P ∘L Q)).mpr
      ⟨nonneg_iff_isPositive.mp hPQsp.nonneg, hPQsp.isUnit⟩
  have hfb := (smul_one_le_and_le_smul_one_iff_formBounds hPQsp.nonneg.isSelfAdjoint A B).mp
    ⟨hlo, hhi⟩
  refine ⟨Real.pi * A, Real.pi * B, hbess, mul_pos Real.pi_pos hA,
    mul_le_mul_of_nonneg_left hAB Real.pi_pos.le, fun f ↦ ?_⟩
  obtain ⟨hint, heq⟩ := integral_trigFunctional_pair (Q f) (P f)
  have heq_inner : (fun w ↦ ⟪trigFunctional w (Q f), trigFunctional w (P f)⟫_ℝ) =
      fun w ↦ trigFunctional w (Q f) * trigFunctional w (P f) := by
    ext w; rw [real_inner_eq_re_inner ℝ, RCLike.re_to_real, mul_comm]; rfl
  rw [heq_inner]
  have hsym_qpf : ⟪Q f, P f⟫_ℝ = ⟪(P ∘L Q) f, f⟫_ℝ := by
    calc ⟪Q f, P f⟫_ℝ = ⟪P (Q f), f⟫_ℝ := (hP.nonneg.isSelfAdjoint.isSymmetric (Q f) f).symm
      _ = ⟪(P ∘L Q) f, f⟫_ℝ := rfl
  refine ⟨hint, rfl, ?_, ?_⟩
  · rw [heq, RCLike.re_to_real, hsym_qpf]
    have hlo_f :=
      (ContinuousLinearMap.lowerFormBoundOn_iff (P ∘L Q) ⊤ A).mp hfb.1 f Submodule.mem_top
    rw [RCLike.re_to_real] at hlo_f
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlo_f Real.pi_pos.le
  · rw [heq, RCLike.re_to_real, hsym_qpf]
    have hhi_f :=
      (ContinuousLinearMap.upperFormBoundOn_iff (P ∘L Q) ⊤ B).mp hfb.2 f Submodule.mem_top
    rw [RCLike.re_to_real] at hhi_f
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hhi_f Real.pi_pos.le

/-- On `H = EuclideanSpace ℝ (Fin 2)` over `[0, 2π]` with restricted Lebesgue measure and
`Λ_w = diag(cos w, sin w)`, for any positive invertible operator `P ∈ GL⁺(H)`, the family
`{P Λ_w P}_w` is a `(P, P)`-controlled continuous $g$-frame. -/
theorem example_1_5_diagonal_repaired
    {P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hP : _root_.IsStrictlyPositive P) :
    IsControlledContinuousGFrame
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) (2 * Real.pi)))
      P P (fun w ↦ P.comp ((diagTrigOp w).comp P)) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))
  let Ψ : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun w ↦ P.comp ((diagTrigOp w).comp P)
  obtain ⟨α, β, hα, hαβ, hPnorm_sq⟩ := norm_sq_bounds_of_isStrictlyPositive_real hP
  have hint_diag_norm : ∀ z : EuclideanSpace ℝ (Fin 2),
      Integrable (fun w ↦ ‖diagTrigOp w z‖ ^ 2) μ ∧
        (∫ w, ‖diagTrigOp w z‖ ^ 2 ∂μ) = Real.pi * ‖z‖ ^ 2 := by
    intro z
    obtain ⟨hint_d, heq_d⟩ := integral_diagTrigOp_pair z z
    have hpt : (fun w ↦ ‖diagTrigOp w z‖ ^ 2) = fun w ↦ ⟪diagTrigOp w z, diagTrigOp w z⟫_ℝ := by
      ext w; rw [real_inner_self_eq_norm_sq]
    rw [hpt]
    refine ⟨hint_d, ?_⟩
    simpa [real_inner_self_eq_norm_sq] using heq_d
  let B₀ := Real.pi * max (β ^ 4) (β ^ 6)
  have hB₀ : InnerProductSpace.IsContinuousGBesselWithBound μ Ψ B₀ := by
    refine ⟨by positivity, fun f ↦ ?_⟩
    have hint_diag := (hint_diag_norm (P f)).1
    have hmeas_norm : AEStronglyMeasurable (fun w ↦ ‖Ψ w f‖ ^ 2) μ :=
      ((P.continuous.comp (continuous_diagTrigOp_apply (P f))).norm.pow 2).aestronglyMeasurable
    have hint_psi : Integrable (fun w ↦ ‖Ψ w f‖ ^ 2) μ := by
      refine (hint_diag.const_mul (β ^ 2)).mono' hmeas_norm (Eventually.of_forall fun w ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (hPnorm_sq (diagTrigOp w (P f))).2
    refine ⟨hint_psi, ?_⟩
    have hmono : (∫ w, ‖Ψ w f‖ ^ 2 ∂μ) ≤ ∫ w, β ^ 2 * ‖diagTrigOp w (P f)‖ ^ 2 ∂μ :=
      integral_mono hint_psi (hint_diag.const_mul (β ^ 2)) fun w ↦
        (hPnorm_sq (diagTrigOp w (P f))).2
    rw [integral_const_mul, (hint_diag_norm (P f)).2] at hmono
    have hpf2 := (hPnorm_sq f).2
    have hβ2 : 0 ≤ β ^ 2 := sq_nonneg β
    have hle1 : β ^ 2 * (Real.pi * ‖P f‖ ^ 2) ≤ Real.pi * β ^ 4 * ‖f‖ ^ 2 := by
      nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hpf2 hβ2]
    have hle2 : Real.pi * β ^ 4 * ‖f‖ ^ 2 ≤ B₀ * ‖f‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) Real.pi_pos.le) (sq_nonneg ‖f‖)
    exact hmono.trans (hle1.trans hle2)
  refine ⟨Real.pi * α ^ 6, Real.pi * β ^ 6, hB₀.isContinuousGBessel, by positivity,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα.le hαβ 6) Real.pi_pos.le, fun f ↦ ?_⟩
  have hint_pf := hB₀.integrable (P f)
  have heq_int : (fun w ↦ ⟪Ψ w (P f), Ψ w (P f)⟫_ℝ) = fun w ↦ ‖Ψ w (P f)‖ ^ 2 := by
    ext w; rw [real_inner_self_eq_norm_sq]
  rw [heq_int]
  refine ⟨hint_pf, rfl, ?_, ?_⟩
  · have hint_diag := (hint_diag_norm (P (P f))).1
    have hlo_int : (∫ w, α ^ 2 * ‖diagTrigOp w (P (P f))‖ ^ 2 ∂μ) ≤ ∫ w, ‖Ψ w (P f)‖ ^ 2 ∂μ :=
      integral_mono (hint_diag.const_mul (α ^ 2)) hint_pf fun w ↦
        (hPnorm_sq (diagTrigOp w (P (P f)))).1
    rw [integral_const_mul, (hint_diag_norm (P (P f))).2] at hlo_int
    have h1 : α ^ 2 * ‖P f‖ ^ 2 ≤ ‖P (P f)‖ ^ 2 := (hPnorm_sq (P f)).1
    have h2 : α ^ 2 * ‖f‖ ^ 2 ≤ ‖P f‖ ^ 2 := (hPnorm_sq f).1
    have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
    have h12 : α ^ 4 * ‖f‖ ^ 2 ≤ ‖P (P f)‖ ^ 2 := by
      calc α ^ 4 * ‖f‖ ^ 2 = α ^ 2 * (α ^ 2 * ‖f‖ ^ 2) := by ring
        _ ≤ α ^ 2 * ‖P f‖ ^ 2 := mul_le_mul_of_nonneg_left h2 hα2
        _ ≤ ‖P (P f)‖ ^ 2 := h1
    have h3 : Real.pi * α ^ 6 * ‖f‖ ^ 2 ≤ α ^ 2 * (Real.pi * ‖P (P f)‖ ^ 2) := by
      calc Real.pi * α ^ 6 * ‖f‖ ^ 2 = α ^ 2 * (Real.pi * (α ^ 4 * ‖f‖ ^ 2)) := by ring
        _ ≤ α ^ 2 * (Real.pi * ‖P (P f)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h12 Real.pi_pos.le) hα2
    exact h3.trans hlo_int
  · have hint_diag := (hint_diag_norm (P (P f))).1
    have hhi_int : (∫ w, ‖Ψ w (P f)‖ ^ 2 ∂μ) ≤ ∫ w, β ^ 2 * ‖diagTrigOp w (P (P f))‖ ^ 2 ∂μ :=
      integral_mono hint_pf (hint_diag.const_mul (β ^ 2)) fun w ↦
        (hPnorm_sq (diagTrigOp w (P (P f)))).2
    rw [integral_const_mul, (hint_diag_norm (P (P f))).2] at hhi_int
    have h1 : ‖P (P f)‖ ^ 2 ≤ β ^ 2 * ‖P f‖ ^ 2 := (hPnorm_sq (P f)).2
    have h2 : ‖P f‖ ^ 2 ≤ β ^ 2 * ‖f‖ ^ 2 := (hPnorm_sq f).2
    have hβ2 : 0 ≤ β ^ 2 := sq_nonneg β
    have h12 : ‖P (P f)‖ ^ 2 ≤ β ^ 4 * ‖f‖ ^ 2 := by
      calc ‖P (P f)‖ ^ 2 ≤ β ^ 2 * ‖P f‖ ^ 2 := h1
        _ ≤ β ^ 2 * (β ^ 2 * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hβ2
        _ = β ^ 4 * ‖f‖ ^ 2 := by ring
    have h3 : β ^ 2 * (Real.pi * ‖P (P f)‖ ^ 2) ≤ Real.pi * β ^ 6 * ‖f‖ ^ 2 := by
      calc β ^ 2 * (Real.pi * ‖P (P f)‖ ^ 2)
          ≤ β ^ 2 * (Real.pi * (β ^ 4 * ‖f‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h12 Real.pi_pos.le) hβ2
        _ = Real.pi * β ^ 6 * ‖f‖ ^ 2 := by ring
    exact hhi_int.trans h3

/-- **Infinite-dimensional non-vacuity witness**: on `H = lp (fun _ : ℕ ↦ ℂ) 2` over `ℕ` with
counting measure and non-scalar commuting positive invertible operators `P, Q` (`1 + lpTailProj`
and `1 + 2 • lpTailProj`), the coordinate functional family `Λ_n f = f n` is a
`(P, Q)`-controlled continuous $g$-frame. -/
theorem exists_controlledContinuousGFrame_lp :
    ∃ (P Q : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (Λ : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ),
      _root_.IsStrictlyPositive P ∧ _root_.IsStrictlyPositive Q ∧ Commute P Q ∧
      (∀ c : ℂ, P ≠ c • 1) ∧ (∀ c : ℂ, Q ≠ c • 1) ∧
      IsControlledContinuousGFrame Measure.count P Q Λ := by
  let T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := InnerProductSpace.lpTailProj ℂ
  let P : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := 1 + T
  let Q : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := 1 + T + T
  let Λ : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ :=
    InnerProductSpace.scalarGFamily ℂ (fun n ↦ lp.single 2 n (1 : ℂ))
  have hTsa : IsSelfAdjoint T := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', InnerProductSpace.adjoint_lpTailProj]
  have hT0 : 0 ≤ T := by
    have heq : T = T.adjoint ∘L T := by
      rw [InnerProductSpace.adjoint_lpTailProj, InnerProductSpace.lpTailProj_comp_self]
    rw [heq]
    exact nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self T)
  have hPsa : IsSelfAdjoint P := (IsSelfAdjoint.one _).add hTsa
  have hQsa : IsSelfAdjoint Q := ((IsSelfAdjoint.one _).add hTsa).add hTsa
  have h1leP : (1 : ℝ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ≤ P := by
    rw [one_smul]
    exact le_add_of_nonneg_right hT0
  have h1leQ : (1 : ℝ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ≤ Q := by
    change 1 • 1 ≤ 1 + T + T
    rw [one_smul, add_assoc]
    exact le_add_of_nonneg_right (add_nonneg hT0 hT0)
  have hP : _root_.IsStrictlyPositive P :=
    isStrictlyPositive_of_smul_one_le hPsa zero_lt_one h1leP
  have hQ : _root_.IsStrictlyPositive Q :=
    isStrictlyPositive_of_smul_one_le hQsa zero_lt_one h1leQ
  have hPQ : Commute P Q := by
    change (1 + T) * (1 + T + T) = (1 + T + T) * (1 + T)
    simp only [mul_add, add_mul, one_mul, mul_one]
    abel
  have hT_zero : T (lp.single 2 0 (1 : ℂ)) = 0 := by
    ext n; cases n <;> simp [T, InnerProductSpace.lpTailProj_def]
  have hT_one : T (lp.single 2 1 (1 : ℂ)) = lp.single 2 1 (1 : ℂ) := by
    ext n; cases n with
    | zero => simp [T, InnerProductSpace.lpTailProj_def]
    | succ k => simp [T, InnerProductSpace.lpTailProj_def]
  have hP_nonscalar : ∀ c : ℂ, P ≠ c • 1 := by
    intro c hc
    have h0 := congrArg (fun S ↦ (S (lp.single 2 0 (1 : ℂ))) 0) hc
    have h1 := congrArg (fun S ↦ (S (lp.single 2 1 (1 : ℂ))) 1) hc
    simp only [P, add_apply, one_apply_eq_self, hT_zero, add_zero, smul_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply_self, mul_one] at h0
    simp only [P, add_apply, one_apply_eq_self, hT_one, smul_apply, lp.coeFn_add,
      Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply_self,
      mul_one] at h1
    have hc1 : c = 1 := h0.symm
    rw [hc1] at h1
    norm_num at h1
  have hQ_nonscalar : ∀ c : ℂ, Q ≠ c • 1 := by
    intro c hc
    have h0 := congrArg (fun S ↦ (S (lp.single 2 0 (1 : ℂ))) 0) hc
    have h1 := congrArg (fun S ↦ (S (lp.single 2 1 (1 : ℂ))) 1) hc
    simp only [Q, add_apply, one_apply_eq_self, hT_zero, add_zero, smul_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply_self, mul_one] at h0
    simp only [Q, add_apply, one_apply_eq_self, hT_one, smul_apply, lp.coeFn_add,
      Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply_self,
      mul_one] at h1
    have hc1 : c = 1 := h0.symm
    rw [hc1] at h1
    norm_num at h1
  have hΛ_apply : ∀ (n : ℕ) (f : lp (fun _ : ℕ ↦ ℂ) 2), Λ n f = f n := by
    intro n f
    rw [InnerProductSpace.scalarGFamily_apply, lp.inner_single_left]
    simp
  have hΛ_bess : InnerProductSpace.IsContinuousGBessel Measure.count Λ := by
    refine ⟨1, zero_le_one, fun f ↦ ?_⟩
    have hsum : HasSum (fun n : ℕ ↦ ‖Λ n f‖ ^ 2) (‖f‖ ^ 2) := by
      have h2 := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
      simpa only [hΛ_apply, ENNReal.toReal_ofNat, Real.rpow_two] using h2
    have hint : Integrable (fun n : ℕ ↦ ‖Λ n f‖ ^ 2) Measure.count := by
      rw [integrable_count_iff]
      exact (summable_congr fun n ↦ Real.norm_of_nonneg (sq_nonneg _)).mpr hsum.summable
    refine ⟨hint, ?_⟩
    rw [Measure.count, integral_sum_measure hint]
    have htsum : (∑' n : ℕ, ∫ x, ‖Λ x f‖ ^ 2 ∂Measure.dirac n) = ‖f‖ ^ 2 := by
      simp only [integral_dirac]
      exact hsum.tsum_eq
    linarith
  have hPQsp : _root_.IsStrictlyPositive (P ∘L Q) := isStrictlyPositive_comp hP hQ hPQ
  obtain ⟨A, B, hA, hAB, hlo, hhi⟩ :=
    (exists_loewner_bounds_iff_isPositive_and_isUnit (P ∘L Q)).mpr
      ⟨nonneg_iff_isPositive.mp hPQsp.nonneg, hPQsp.isUnit⟩
  have hfb := (smul_one_le_and_le_smul_one_iff_formBounds hPQsp.nonneg.isSelfAdjoint A B).mp
    ⟨hlo, hhi⟩
  refine ⟨P, Q, Λ, hP, hQ, hPQ, hP_nonscalar, hQ_nonscalar, A, B, hΛ_bess, hA, hAB, fun f ↦ ?_⟩
  have hinner_lp : HasSum (fun n : ℕ ↦ ⟪(Q f) n, (P f) n⟫_ℂ) ⟪Q f, P f⟫_ℂ := by
    simpa [RCLike.inner_apply] using lp.hasSum_inner (𝕜 := ℂ) (Q f) (P f)
  have heq : (fun n : ℕ ↦ ⟪Λ n (Q f), Λ n (P f)⟫_ℂ) = fun n ↦ ⟪(Q f) n, (P f) n⟫_ℂ := by
    ext n; rw [hΛ_apply, hΛ_apply]
  rw [heq]
  have hint_c : Integrable (fun n : ℕ ↦ ⟪(Q f) n, (P f) n⟫_ℂ) Measure.count :=
    integrable_count_iff.mpr hinner_lp.summable.norm
  have hint_eq : (∫ n, ⟪(Q f) n, (P f) n⟫_ℂ ∂Measure.count) = ⟪Q f, P f⟫_ℂ := by
    rw [Measure.count, integral_sum_measure hint_c]
    simp only [integral_dirac]
    exact hinner_lp.tsum_eq
  have hsym_pq : ⟪Q f, P f⟫_ℂ = ⟪(P ∘L Q) f, f⟫_ℂ := by
    calc ⟪Q f, P f⟫_ℂ = ⟪P (Q f), f⟫_ℂ := (hPsa.isSymmetric (Q f) f).symm
      _ = ⟪(P ∘L Q) f, f⟫_ℂ := rfl
  refine ⟨hint_c, ?_, ?_, ?_⟩
  · rw [hint_eq, hsym_pq, RCLike.im_to_complex]
    have hself := hPQsp.nonneg.isSelfAdjoint.isSymmetric f f
    have him : (⟪(P ∘L Q) f, f⟫_ℂ).im = (⟪f, (P ∘L Q) f⟫_ℂ).im := congrArg Complex.im hself
    have hconj : (⟪f, (P ∘L Q) f⟫_ℂ).im = -(⟪(P ∘L Q) f, f⟫_ℂ).im := by
      rw [← inner_conj_symm f ((P ∘L Q) f), Complex.conj_im]
    linarith
  · rw [hint_eq, hsym_pq]
    exact (ContinuousLinearMap.lowerFormBoundOn_iff (P ∘L Q) ⊤ A).mp hfb.1 f Submodule.mem_top
  · rw [hint_eq, hsym_pq]
    exact (ContinuousLinearMap.upperFormBoundOn_iff (P ∘L Q) ⊤ B).mp hfb.2 f Submodule.mem_top

end ExamplesAndWitnesses

end Papers.arxiv_2210_13211
