module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fakhr-dine Nhari, Mohamed Rossafi,
   "Continuous relay fusion frame in Hilbert spaces", arXiv:2212.14708v1,
   https://arxiv.org/abs/2212.14708. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.WeakIntegral
public import Papers.arxiv_2212_14708.FrameOperators

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Operator Characterizations, Invertibility, and Reconstruction for Continuous Relay Fusion Frames

Section 1 continuous fusion frame embeddings and all Section 2 operator-theoretic characterizations,
Loewner bounds, invertibility, weak-integral reconstruction identities, and dual-Bessel left-inverse
frame criteria from `main.tex` (`arXiv:2212.14708v1`), together with
genuine-carrier counterexamples documenting statement discrepancies.

## Main declarations

* Fusion embedding: `constFundamentalSeq`, `isFundamentalMeasurableSeq_constFundamentalSeq`,
  `isContinuousRelayFusionBesselWithBound_of_fusion`,
  `isContinuousRelayFusionFrameWithBounds_of_fusion`.
* Synthesis weak integral: `genRelaySynthesisIntegrand`, `relaySynthesisIntegrand`,
  `weaklyIntegrableWithBound_relaySynthesisIntegrand`,
  `norm_weakIntegral_relaySynthesisIntegrand_le`, `genRelaySynthesisCLM_mk`,
  `relaySynthesisCLM_mk`, `relaySynthesisCLM_mk_of_frame`, `counterexample_lem2_1_missing_l2`.
* Closed-graph Bessel & closed-range frame criteria:
  `isContinuousRelayFusionBessel_iff_forall_integrable`,
  `isContinuousRelayFusionFrame_iff_injective_and_isClosed_range`,
  `counterexample_thm2_1_unbounded_not_in_l2`.
* Weak-synthesis Bessel characterization:
  `isContinuousRelayFusionBesselWithBound_iff_weakSynthesis`,
  `isContinuousRelayFusionBesselWithBound_iff_exists_synthesisCLM`,
  `counterexample_thm2_2_not_sigmaFinite`, `counterexample_thm2_2_unsquared_bound`.
* Frame operator Loewner bounds, invertibility, and reconstruction: `smul_one_le_relayFrameCLM`,
  `relayFrameCLM_le_smul_one`, `isUnit_relayFrameCLM`, `relayFrameEquiv`,
  `isSelfAdjoint_relayFrameEquiv_symm`, `isPositive_relayFrameEquiv_symm`,
  `inv_smul_one_le_relayFrameEquiv_symm`, `relayFrameEquiv_symm_le_inv_smul_one`,
  `norm_relayFrameEquiv_symm_le`, `relayFrameCLM_eq_weakIntegral`,
  `relayFrame_reconstruction_left`, `relayFrame_reconstruction_right`.
* Ambient operators & left-inverse dual-Bessel frame criteria: `ambientRelayAnalysisCLM`,
  `ambientRelaySynthesisCLM`, `isContinuousRelayFusionFrameWithBounds_of_leftInv_ambient`,
  `isContinuousRelayFusionFrame_of_leftInv_ambient`,
  `isContinuousRelayFusionFrameWithBounds_of_leftInv`, `isContinuousRelayFusionFrame_of_leftInv`.

## Source correspondence

From `main.tex`:
* Section 1, Definition 1.2 → Section 2, Definition 2.1 (`main.tex:79-89`, `95-108`):
  `isContinuousRelayFusionFrameWithBounds_of_fusion`.
* Section 2, Lemma 2.3 (`main.tex:119-132`, `\label{lem1}`): `relaySynthesisIntegrand`,
  `weaklyIntegrableWithBound_relaySynthesisIntegrand`,
  `norm_weakIntegral_relaySynthesisIntegrand_le`.
* Section 2, Proposition 2.5 (`main.tex:140-152`): `genRelaySynthesisCLM_mk`,
  `relaySynthesisCLM_mk`, `relaySynthesisCLM_mk_of_frame`.
* Section 2, Theorem 2.6 (`main.tex:154-185`):
  `isContinuousRelayFusionBessel_iff_forall_integrable`,
  `isContinuousRelayFusionFrame_iff_injective_and_isClosed_range`.
* Section 2, Theorem 2.8 (`main.tex:194-212`):
  `isContinuousRelayFusionBesselWithBound_iff_weakSynthesis`,
  `isContinuousRelayFusionBesselWithBound_iff_exists_synthesisCLM`.
* Section 2, Theorem 2.9 (`main.tex:213-237`): `smul_one_le_relayFrameCLM`,
  `relayFrameCLM_le_smul_one`, `isUnit_relayFrameCLM`, `relayFrameEquiv`,
  `inv_smul_one_le_relayFrameEquiv_symm`, `relayFrameEquiv_symm_le_inv_smul_one`,
  `norm_relayFrameEquiv_symm_le`.
* Section 2, Theorem 2.10 (`main.tex:238-253`): `relayFrame_reconstruction_left`,
  `relayFrame_reconstruction_right`.
* Section 2, Theorem 2.11 (`main.tex:254-267`):
  `isContinuousRelayFusionFrameWithBounds_of_leftInv_ambient`,
  `isContinuousRelayFusionFrame_of_leftInv_ambient`,
  `isContinuousRelayFusionFrameWithBounds_of_leftInv`, `isContinuousRelayFusionFrame_of_leftInv`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal ComplexConjugate
open scoped Papers.arxiv_2212_14708

namespace Papers.arxiv_2212_14708

/-! ### Continuous Fusion Frame Embedding into Continuous Relay Fusion Frames -/

section FusionEmbedding

/-- Constant-fiber dense sequence on `Ω × H` associated with a separable normed group `H`. -/
def constFundamentalSeq (H Ω : Type*) [NormedAddCommGroup H]
    [TopologicalSpace.SeparableSpace H] : ℕ → ∀ _ : Ω, H :=
  fun n _ ↦ (TopologicalSpace.exists_dense_seq H).choose n

/-- `constFundamentalSeq H Ω` is a fundamental measurable sequence on `Ω × H`. -/
theorem isFundamentalMeasurableSeq_constFundamentalSeq (H Ω : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace Ω] : IsFundamentalMeasurableSeq (constFundamentalSeq H Ω) := by
  refine ⟨fun _ ↦ (TopologicalSpace.exists_dense_seq H).choose_spec.mono
    (Submodule.subset_span (R := ℂ)), fun m n ↦ ?_⟩
  change Measurable fun _ : Ω ↦
    ⟪(TopologicalSpace.exists_dense_seq H).choose m,
      (TopologicalSpace.exists_dense_seq H).choose n⟫_ℂ
  exact measurable_const

/-- Each section of `constFundamentalSeq H Ω` is weakly measurable. -/
theorem weaklyMeasurable_constFundamentalSeq (H Ω : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace Ω] (n : ℕ) :
    InnerProductSpace.WeaklyMeasurable ℂ (constFundamentalSeq H Ω n) :=
  InnerProductSpace.weaklyMeasurable_const _

/-- Embedding a continuous fusion `D`-Bessel family `(W, ν)` into a continuous relay fusion
`D`-Bessel family with `K_w = H`, `V_{w,v} = ⊤`, `Λ_w = id_H`, and Dirac inner kernel, for any
weakly measurable fundamental sequence `eH`. -/
theorem isContinuousRelayFusionBesselWithBound_of_fusion_of_weaklyMeasurable
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace Ω] {eH : ℕ → ∀ _ : Ω, H} (heH : IsFundamentalMeasurableSeq eH)
    (heH_wm : ∀ n, InnerProductSpace.WeaklyMeasurable ℂ (eH n))
    {W : Ω → ClosedSubmodule ℂ H} {ν : Ω → ℝ} {μ : Measure Ω} [SFinite μ] {D : ℝ}
    (hW : InnerProductSpace.IsContinuousFusionBesselWithBound W ν μ D) :
    IsContinuousRelayFusionBesselWithBound eH W (fun _ (_ : Unit) ↦ ⊤)
      (fun _ ↦ ContinuousLinearMap.id ℂ H) (fun w (_ : Unit) ↦ ν w) μ
      (Kernel.const Ω (Measure.dirac ())) D := by
  rw [isContinuousRelayFusionBesselWithBound_iff_iterated heH]
  refine ⟨inferInstance, inferInstance, fun f n ↦ (heH_wm n).measurable f,
    hW.stronglyMeasurableSubspace, ?_, hW.measurable_weight.comp measurable_fst,
    fun w _ ↦ hW.weight_pos w, hW.nonneg, fun f ↦ ?_⟩
  · rw [stronglyMeasurableFiberSubspace_iff]; intro m n
    simp only [ClosedSubmodule.toSubmodule_top, Submodule.starProjection_top,
      ContinuousLinearMap.id_apply]
    exact (heH.2 m n).comp measurable_fst
  · simp only [Kernel.const_apply, ClosedSubmodule.toSubmodule_top, Submodule.starProjection_top,
      ContinuousLinearMap.id_apply, integral_dirac]
    exact ⟨Eventually.of_forall fun _ ↦ Integrable.of_finite, hW.integrable f, hW.integral_le f⟩

/-- Embedding a continuous `(C, D)`-fusion frame `(W, ν)` into a continuous `(C, D)`-relay fusion
frame with `K_w = H`, `V_{w,v} = ⊤`, `Λ_w = id_H`, and Dirac inner kernel, for any weakly
measurable fundamental sequence `eH`. -/
theorem isContinuousRelayFusionFrameWithBounds_of_fusion_of_weaklyMeasurable
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace Ω] {eH : ℕ → ∀ _ : Ω, H} (heH : IsFundamentalMeasurableSeq eH)
    (heH_wm : ∀ n, InnerProductSpace.WeaklyMeasurable ℂ (eH n))
    {W : Ω → ClosedSubmodule ℂ H} {ν : Ω → ℝ} {μ : Measure Ω} [SFinite μ] {C D : ℝ}
    (hW : InnerProductSpace.IsContinuousFusionFrameWithBounds W ν μ C D) :
    IsContinuousRelayFusionFrameWithBounds eH W (fun _ (_ : Unit) ↦ ⊤)
      (fun _ ↦ ContinuousLinearMap.id ℂ H) (fun w (_ : Unit) ↦ ν w) μ
      (Kernel.const Ω (Measure.dirac ())) C D := by
  have hb := isContinuousRelayFusionBesselWithBound_of_fusion_of_weaklyMeasurable heH heH_wm
    hW.isContinuousFusionBesselWithBound
  rw [isContinuousRelayFusionFrameWithBounds_iff_iterated heH]
  refine ⟨hb.sfinite, hb.isSFiniteKernel, hb.isMeasurableSection_apply,
    hb.stronglyMeasurableSubspace, hb.stronglyMeasurableFiberSubspace, hb.measurable_weight,
    hb.weight_pos, hW.lower_pos, hW.le, fun f ↦ ?_⟩
  simp only [Kernel.const_apply, ClosedSubmodule.toSubmodule_top, Submodule.starProjection_top,
    ContinuousLinearMap.id_apply, integral_dirac]
  exact ⟨Eventually.of_forall fun _ ↦ Integrable.of_finite, hW.integrable f,
    hW.lower_le f, hW.le_upper f⟩

/-- Canonical embedding of a continuous fusion `D`-Bessel family on a separable Hilbert space `H`
into a continuous relay fusion `D`-Bessel family. -/
theorem isContinuousRelayFusionBesselWithBound_of_fusion
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace Ω]
    {W : Ω → ClosedSubmodule ℂ H} {ν : Ω → ℝ} {μ : Measure Ω} [SFinite μ] {D : ℝ}
    (hW : InnerProductSpace.IsContinuousFusionBesselWithBound W ν μ D) :
    IsContinuousRelayFusionBesselWithBound (constFundamentalSeq H Ω) W (fun _ (_ : Unit) ↦ ⊤)
      (fun _ ↦ ContinuousLinearMap.id ℂ H) (fun w (_ : Unit) ↦ ν w) μ
      (Kernel.const Ω (Measure.dirac ())) D :=
  isContinuousRelayFusionBesselWithBound_of_fusion_of_weaklyMeasurable
    (isFundamentalMeasurableSeq_constFundamentalSeq H Ω)
    (weaklyMeasurable_constFundamentalSeq H Ω) hW

/-- Canonical embedding of a continuous `(C, D)`-fusion frame on a separable Hilbert space `H`
into a continuous `(C, D)`-relay fusion frame. -/
theorem isContinuousRelayFusionFrameWithBounds_of_fusion
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace Ω]
    {W : Ω → ClosedSubmodule ℂ H} {ν : Ω → ℝ} {μ : Measure Ω} [SFinite μ] {C D : ℝ}
    (hW : InnerProductSpace.IsContinuousFusionFrameWithBounds W ν μ C D) :
    IsContinuousRelayFusionFrameWithBounds (constFundamentalSeq H Ω) W (fun _ (_ : Unit) ↦ ⊤)
      (fun _ ↦ ContinuousLinearMap.id ℂ H) (fun w (_ : Unit) ↦ ν w) μ
      (Kernel.const Ω (Measure.dirac ())) C D :=
  isContinuousRelayFusionFrameWithBounds_of_fusion_of_weaklyMeasurable
    (isFundamentalMeasurableSeq_constFundamentalSeq H Ω)
    (weaklyMeasurable_constFundamentalSeq H Ω) hW

end FusionEmbedding

/-! ### Weak Synthesis Integral, Adjoint Representation, and Missing-`L²` Counterexample -/

section SynthesisIntegrandDefs

variable {H Ω Ω₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Ω → Type*} [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace ℂ (K w)]
  [∀ w, CompleteSpace (K w)]

/-- Pointwise integrand `p ↦ α_{w,v} π_{W_w} Λ_{w,v}^* f_{w,v}` of the generalized continuous
relay fusion synthesis weak integral. -/
def genRelaySynthesisIntegrand (W : Ω → ClosedSubmodule ℂ H)
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) (Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w)
    (α : Ω → Ω₁ → ℝ) (f : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1))) (p : Ω × Ω₁) : H :=
  (α p.1 p.2 : ℂ) • (W p.1 : Submodule ℂ H).starProjection ((Λ p.1 p.2).adjoint (f p : K p.1))

/-- Definitional unfolding of `genRelaySynthesisIntegrand`. -/
theorem genRelaySynthesisIntegrand_def (W : Ω → ClosedSubmodule ℂ H)
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) (Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w)
    (α : Ω → Ω₁ → ℝ) (f : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1))) :
    genRelaySynthesisIntegrand W V Λ α f = fun p ↦
      (α p.1 p.2 : ℂ) • (W p.1 : Submodule ℂ H).starProjection
        ((Λ p.1 p.2).adjoint (f p : K p.1)) := by rfl

@[simp, grind =]
theorem genRelaySynthesisIntegrand_apply (W : Ω → ClosedSubmodule ℂ H)
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) (Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w)
    (α : Ω → Ω₁ → ℝ) (f : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1))) (p : Ω × Ω₁) :
    genRelaySynthesisIntegrand W V Λ α f p = (α p.1 p.2 : ℂ) •
      (W p.1 : Submodule ℂ H).starProjection ((Λ p.1 p.2).adjoint (f p : K p.1)) := by rfl

/-- Pointwise integrand `p ↦ α_{w,v} π_{W_w} Λ_w^* f_{w,v}` of the synthesis weak integral. -/
def relaySynthesisIntegrand (W : Ω → ClosedSubmodule ℂ H)
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) (Λ : ∀ w : Ω, H →L[ℂ] K w)
    (α : Ω → Ω₁ → ℝ) (f : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1))) (p : Ω × Ω₁) : H :=
  genRelaySynthesisIntegrand W V (fun w _ ↦ Λ w) α f p

/-- Definitional unfolding of `relaySynthesisIntegrand`. -/
theorem relaySynthesisIntegrand_def (W : Ω → ClosedSubmodule ℂ H)
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) (Λ : ∀ w : Ω, H →L[ℂ] K w)
    (α : Ω → Ω₁ → ℝ) (f : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1))) :
    relaySynthesisIntegrand W V Λ α f = fun p ↦ (α p.1 p.2 : ℂ) •
      (W p.1 : Submodule ℂ H).starProjection ((Λ p.1).adjoint (f p : K p.1)) := by rfl

@[simp, grind =]
theorem relaySynthesisIntegrand_apply (W : Ω → ClosedSubmodule ℂ H)
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) (Λ : ∀ w : Ω, H →L[ℂ] K w)
    (α : Ω → Ω₁ → ℝ) (f : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1))) (p : Ω × Ω₁) :
    relaySynthesisIntegrand W V Λ α f p = (α p.1 p.2 : ℂ) •
      (W p.1 : Submodule ℂ H).starProjection ((Λ p.1).adjoint (f p : K p.1)) := by rfl

private lemma inner_genRelaySynthesisIntegrand_right (W : Ω → ClosedSubmodule ℂ H)
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) (Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w)
    (α : Ω → Ω₁ → ℝ) (f : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1))) (h : H) (p : Ω × Ω₁) :
    ⟪genRelaySynthesisIntegrand W V Λ α f p, h⟫_ℂ = ⟪f p, genRelaySection W V Λ α h p⟫_ℂ := by
  rw [genRelaySynthesisIntegrand_apply, inner_smul_left, Complex.conj_ofReal,
    Submodule.inner_starProjection_left_eq_right, ContinuousLinearMap.adjoint_inner_left]
  have hfp : (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection (f p : K p.1) = (f p : K p.1) :=
    Submodule.starProjection_eq_self_iff.mpr (f p).2
  change (α p.1 p.2 : ℂ) * ⟪(f p : K p.1), Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection h)⟫_ℂ =
    ⟪(f p : K p.1), ((genRelaySection W V Λ α h p : (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1)⟫_ℂ
  rw [coe_genRelaySection, inner_smul_right, ← hfp,
    Submodule.inner_starProjection_left_eq_right, hfp]

private lemma relaySynthesisIntegrand_genRelaySection (W : Ω → ClosedSubmodule ℂ H)
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) (Λ : ∀ w : Ω, H →L[ℂ] K w)
    (α : Ω → Ω₁ → ℝ) (g : H) :
    relaySynthesisIntegrand W V Λ α (genRelaySection W V (fun w _ ↦ Λ w) α g) =
      fun p : Ω × Ω₁ ↦ ((α p.1 p.2 : ℂ) ^ 2) • (W p.1 : Submodule ℂ H).starProjection
        ((Λ p.1).adjoint ((V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection g)))) := by
  ext p; rw [relaySynthesisIntegrand_apply, coe_genRelaySection, map_smul, map_smul, smul_smul, sq]

end SynthesisIntegrandDefs

section SynthesisWeakIntegral

variable {H Ω Ω₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace Ω] [MeasurableSpace Ω₁] {K : Ω → Type*}
  [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace ℂ (K w)] [∀ w, CompleteSpace (K w)]
  {eK : ℕ → ∀ w : Ω, K w} {W : Ω → ClosedSubmodule ℂ H}
  {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {μ : Measure Ω} {κ : Kernel Ω Ω₁}

/-- Weak integrability with explicit Cauchy--Schwarz bound `√B * ‖[f]‖` for
`genRelaySynthesisIntegrand` on any square-integrable section `f`. -/
theorem weaklyIntegrableWithBound_genRelaySynthesisIntegrand (heK : IsFundamentalMeasurableSeq eK)
    {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {B : ℝ}
    (hR : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B)
    (f : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1)))
    (hf : IsSquareIntegrableSection (fiberSubspaceSeq eK V) (μ ⊗ₘ κ) f) :
    InnerProductSpace.WeaklyIntegrableWithBound ℂ (μ ⊗ₘ κ) (genRelaySynthesisIntegrand W V Λ α f)
      (√B * ‖DirectIntegralL2.mk
        (isFundamentalMeasurableSeq_fiberSubspaceSeq heK hR.stronglyMeasurableFiberSubspace)
        (μ ⊗ₘ κ) f hf‖) := by
  let heV := isFundamentalMeasurableSeq_fiberSubspaceSeq heK hR.stronglyMeasurableFiberSubspace
  let F := DirectIntegralL2.mk heV (μ ⊗ₘ κ) f hf
  refine ⟨by positivity, fun h ↦ ?_, fun h ↦ ?_⟩
  · simp_rw [inner_genRelaySynthesisIntegrand_right]
    exact heV.integrable_inner hf (hR.isSquareIntegrableSection heK h)
  · simp_rw [inner_genRelaySynthesisIntegrand_right]
    rw [show (∫ p, ⟪f p, genRelaySection W V Λ α h p⟫_ℂ ∂(μ ⊗ₘ κ)) =
      ⟪F, genRelayAnalysisCLM heK hR h⟫_ℂ by rw [genRelayAnalysisCLM_apply, inner_mk_mk]]
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      (((genRelayAnalysisCLM heK hR).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right (norm_genRelayAnalysisCLM_le heK hR) (norm_nonneg h)))
      (norm_nonneg F)).trans_eq (by ring))

/-- Weak integrability of `genRelaySynthesisIntegrand` for square-integrable `f`. -/
theorem weaklyIntegrable_genRelaySynthesisIntegrand (heK : IsFundamentalMeasurableSeq eK)
    {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {B : ℝ}
    (hR : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B)
    (f : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1)))
    (hf : IsSquareIntegrableSection (fiberSubspaceSeq eK V) (μ ⊗ₘ κ) f) :
    InnerProductSpace.WeaklyIntegrable ℂ (μ ⊗ₘ κ) (genRelaySynthesisIntegrand W V Λ α f) :=
  (weaklyIntegrableWithBound_genRelaySynthesisIntegrand heK hR f hf).weaklyIntegrable

/-- Norm bound `‖weakIntegral ... (genRelaySynthesisIntegrand ...)‖ ≤ √B * ‖[f]‖`. -/
theorem norm_weakIntegral_genRelaySynthesisIntegrand_le (heK : IsFundamentalMeasurableSeq eK)
    {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {B : ℝ}
    (hR : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B)
    (f : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1)))
    (hf : IsSquareIntegrableSection (fiberSubspaceSeq eK V) (μ ⊗ₘ κ) f) :
    ‖InnerProductSpace.weakIntegral ℂ (μ ⊗ₘ κ) (genRelaySynthesisIntegrand W V Λ α f)‖ ≤
      √B * ‖DirectIntegralL2.mk
        (isFundamentalMeasurableSeq_fiberSubspaceSeq heK hR.stronglyMeasurableFiberSubspace)
        (μ ⊗ₘ κ) f hf‖ :=
  InnerProductSpace.norm_weakIntegral_le ℂ
    (weaklyIntegrableWithBound_genRelaySynthesisIntegrand heK hR f hf)

/-- Weak integrability with bound `√B * ‖[f]‖` for `relaySynthesisIntegrand` on any
square-integrable section `f` of a `B`-Bessel continuous relay fusion family. -/
theorem weaklyIntegrableWithBound_relaySynthesisIntegrand (heK : IsFundamentalMeasurableSeq eK)
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B)
    (f : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1)))
    (hf : IsSquareIntegrableSection (fiberSubspaceSeq eK V) (μ ⊗ₘ κ) f) :
    InnerProductSpace.WeaklyIntegrableWithBound ℂ (μ ⊗ₘ κ) (relaySynthesisIntegrand W V Λ α f)
      (√B * ‖DirectIntegralL2.mk
        (isFundamentalMeasurableSeq_fiberSubspaceSeq heK hR.stronglyMeasurableFiberSubspace)
        (μ ⊗ₘ κ) f hf‖) :=
  weaklyIntegrableWithBound_genRelaySynthesisIntegrand heK hR.toGen f hf

/-- Weak integrability of `relaySynthesisIntegrand` for square-integrable `f`. -/
theorem weaklyIntegrable_relaySynthesisIntegrand (heK : IsFundamentalMeasurableSeq eK)
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B)
    (f : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1)))
    (hf : IsSquareIntegrableSection (fiberSubspaceSeq eK V) (μ ⊗ₘ κ) f) :
    InnerProductSpace.WeaklyIntegrable ℂ (μ ⊗ₘ κ) (relaySynthesisIntegrand W V Λ α f) :=
  (weaklyIntegrableWithBound_relaySynthesisIntegrand heK hR f hf).weaklyIntegrable

/-- Norm bound `‖weakIntegral ℂ (μ ⊗ₘ κ) (relaySynthesisIntegrand W V Λ α f)‖ ≤ √B * ‖[f]‖`
for any `B`-Bessel continuous relay fusion family and square-integrable section `f`. -/
theorem norm_weakIntegral_relaySynthesisIntegrand_le (heK : IsFundamentalMeasurableSeq eK)
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B)
    (f : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1)))
    (hf : IsSquareIntegrableSection (fiberSubspaceSeq eK V) (μ ⊗ₘ κ) f) :
    ‖InnerProductSpace.weakIntegral ℂ (μ ⊗ₘ κ) (relaySynthesisIntegrand W V Λ α f)‖ ≤
      √B * ‖DirectIntegralL2.mk
        (isFundamentalMeasurableSeq_fiberSubspaceSeq heK hR.stronglyMeasurableFiberSubspace)
        (μ ⊗ₘ κ) f hf‖ :=
  norm_weakIntegral_genRelaySynthesisIntegrand_le heK hR.toGen f hf

/-- Weak-integral representation of `genRelaySynthesisCLM` on `DirectIntegralL2.mk`. -/
theorem genRelaySynthesisCLM_mk (heK : IsFundamentalMeasurableSeq eK)
    {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {B : ℝ}
    (hR : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B)
    (f : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1)))
    (hf : IsSquareIntegrableSection (fiberSubspaceSeq eK V) (μ ⊗ₘ κ) f) :
    genRelaySynthesisCLM heK hR (DirectIntegralL2.mk
        (isFundamentalMeasurableSeq_fiberSubspaceSeq heK hR.stronglyMeasurableFiberSubspace)
        (μ ⊗ₘ κ) f hf) =
      InnerProductSpace.weakIntegral ℂ (μ ⊗ₘ κ) (genRelaySynthesisIntegrand W V Λ α f) := by
  refine InnerProductSpace.eq_weakIntegral_of_forall_inner_eq ℂ
    (weaklyIntegrable_genRelaySynthesisIntegrand heK hR f hf) fun h ↦ ?_
  rw [genRelaySynthesisCLM_def, ContinuousLinearMap.adjoint_inner_left, genRelayAnalysisCLM_apply,
    inner_mk_mk]
  exact integral_congr_ae (Eventually.of_forall fun p ↦
    (inner_genRelaySynthesisIntegrand_right W V Λ α f h p).symm)

/-- Weak-integral representation of `relaySynthesisCLM` for any `B`-Bessel family. -/
theorem relaySynthesisCLM_mk (heK : IsFundamentalMeasurableSeq eK)
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B)
    (f : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1)))
    (hf : IsSquareIntegrableSection (fiberSubspaceSeq eK V) (μ ⊗ₘ κ) f) :
    relaySynthesisCLM heK hR (DirectIntegralL2.mk
        (isFundamentalMeasurableSeq_fiberSubspaceSeq heK hR.stronglyMeasurableFiberSubspace)
        (μ ⊗ₘ κ) f hf) =
      InnerProductSpace.weakIntegral ℂ (μ ⊗ₘ κ) (relaySynthesisIntegrand W V Λ α f) := by
  rw [relaySynthesisCLM_def, relayAnalysisCLM_def, ← genRelaySynthesisCLM_def]
  exact genRelaySynthesisCLM_mk heK hR.toGen f hf

/-- Weak-integral representation of `relaySynthesisCLM` for an `(A, B)`-frame. -/
theorem relaySynthesisCLM_mk_of_frame (heK : IsFundamentalMeasurableSeq eK)
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {A B : ℝ}
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B)
    (f : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1)))
    (hf : IsSquareIntegrableSection (fiberSubspaceSeq eK V) (μ ⊗ₘ κ) f) :
    relaySynthesisCLM heK hR.toBessel (DirectIntegralL2.mk
        (isFundamentalMeasurableSeq_fiberSubspaceSeq heK
          hR.toBessel.stronglyMeasurableFiberSubspace) (μ ⊗ₘ κ) f hf) =
      InnerProductSpace.weakIntegral ℂ (μ ⊗ₘ κ) (relaySynthesisIntegrand W V Λ α f) :=
  relaySynthesisCLM_mk heK hR.toBessel f hf

end SynthesisWeakIntegral

section SynthesisMissingL2Counterexample

private lemma summable_inv_nat_add_one_sq :
    Summable (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ 2) := by
  refine ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).congr fun n ↦ ?_
  push_cast; rw [inv_pow]

private lemma not_summable_inv_nat_add_one : ¬ Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := by
  intro h
  have hshift : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) :=
    h.congr fun n ↦ by push_cast; rfl
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hshift)

private lemma norm_inv_nat_add_one_complex (n : ℕ) :
    ‖(((n : ℝ) + 1 : ℂ))⁻¹‖ = ((n : ℝ) + 1)⁻¹ := by
  have hcast : (((n : ℝ) + 1 : ℂ)) = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
  rw [norm_inv, hcast, Complex.norm_natCast]; push_cast; rfl

/-- Counterexample showing that square-integrability of `f` cannot be omitted in the weak
convergence of `relaySynthesisIntegrand`: on `H = ℂ`, `(ℕ, Measure.count)`, and
`α n () = (n + 1)⁻¹`, the relay family is Bessel, yet the constant section `f p = 1` is not
weakly synthesis-integrable because the harmonic series diverges. -/
theorem counterexample_lem2_1_missing_l2 :
    let eK : ℕ → ∀ _ : ℕ, ℂ := fun _ _ ↦ (1 : ℂ)
    let W : ℕ → ClosedSubmodule ℂ ℂ := fun _ ↦ ⊤
    let V : ∀ _ : ℕ, Unit → ClosedSubmodule ℂ ℂ := fun _ _ ↦ ⊤
    let Λ : ∀ _ : ℕ, ℂ →L[ℂ] ℂ := fun _ ↦ ContinuousLinearMap.id ℂ ℂ
    let α : ℕ → Unit → ℝ := fun n _ ↦ ((n : ℝ) + 1)⁻¹
    let μ : Measure ℕ := Measure.count
    let κ : Kernel ℕ Unit := Kernel.const ℕ (Measure.dirac ())
    let f : ∀ p : ℕ × Unit, (V p.1 p.2 : Submodule ℂ ℂ) := fun _ ↦ ⟨1, Submodule.mem_top⟩
    IsContinuousRelayFusionBessel eK W V Λ α μ κ ∧
      ¬ IsSquareIntegrableSection (fiberSubspaceSeq eK V) (μ ⊗ₘ κ) f ∧
      ¬ InnerProductSpace.WeaklyIntegrable ℂ (μ ⊗ₘ κ) (relaySynthesisIntegrand W V Λ α f) := by
  intro eK W V Λ α μ κ f
  have heK : IsFundamentalMeasurableSeq eK := isFundamentalMeasurableSeq_const_complex ℕ
  let B : ℝ := ∑' n : ℕ, (((n : ℝ) + 1)⁻¹) ^ 2
  have hBessel : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B := by
    rw [isContinuousRelayFusionBesselWithBound_iff_iterated heK]
    refine ⟨inferInstance, inferInstance, fun _ _ ↦ Measurable.of_discrete,
      by rw [InnerProductSpace.stronglyMeasurableSubspace_iff]; intro _; exact .of_discrete,
      (stronglyMeasurableFiberSubspace_iff eK V).mpr fun _ _ ↦ Measurable.of_discrete,
      Measurable.of_discrete, fun n _ ↦ by positivity,
      tsum_nonneg fun _ ↦ sq_nonneg _, fun z ↦ ?_⟩
    simp only [κ, α, V, W, Λ, Kernel.const_apply, ClosedSubmodule.toSubmodule_top,
      Submodule.starProjection_top, ContinuousLinearMap.id_apply, integral_dirac]
    have hint : Integrable (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ 2 * ‖z‖ ^ 2) Measure.count := by
      rw [integrable_count_iff]
      exact (summable_inv_nat_add_one_sq.mul_right (‖z‖ ^ 2)).congr fun _ ↦
        (Real.norm_of_nonneg (by positivity)).symm
    refine ⟨Eventually.of_forall fun _ ↦ Integrable.of_finite, hint, ?_⟩
    rw [integral_countable hint]
    have hsum_eq : (∑' x : ℕ, μ.real {x} • ((((x : ℝ) + 1)⁻¹) ^ 2 * ‖z‖ ^ 2)) =
        ∑' x : ℕ, (((x : ℝ) + 1)⁻¹) ^ 2 * ‖z‖ ^ 2 :=
      tsum_congr fun x ↦ by simp [μ, measureReal_def]
    rw [hsum_eq]
    exact (tsum_mul_right (f := fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ 2) (a := ‖z‖ ^ 2)).le
  have hnot_l2 : ¬ IsSquareIntegrableSection (fiberSubspaceSeq eK V) (μ ⊗ₘ κ) f := by
    rintro ⟨_, hint⟩
    have hcomp := (Measure.integrable_compProd_iff hint.aestronglyMeasurable).mp hint
    have hconst : Integrable (fun _ : ℕ ↦ (1 : ℝ)) Measure.count :=
      hcomp.2.congr (Eventually.of_forall fun n ↦ by
        dsimp only; rw [show κ n = Measure.dirac () from rfl, integral_dirac]
        change ‖‖(1 : ℂ)‖ ^ 2‖ = 1; norm_num)
    have hsum := integrable_count_iff.mp hconst
    simp only [norm_one] at hsum
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)
  have hnot_weak :
      ¬ InnerProductSpace.WeaklyIntegrable ℂ (μ ⊗ₘ κ) (relaySynthesisIntegrand W V Λ α f) := by
    intro hw
    have hint := hw.integrable (1 : ℂ)
    have hcomp := (Measure.integrable_compProd_iff hint.aestronglyMeasurable).mp hint
    have hharm : Integrable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Measure.count :=
      hcomp.2.congr (Eventually.of_forall fun n ↦ by
        dsimp only
        have hinner : ⟪relaySynthesisIntegrand W V Λ α f (n, ()), (1 : ℂ)⟫_ℂ =
            (((n : ℝ) + 1 : ℂ))⁻¹ := by
          simp [f, α, W, V, Λ, ClosedSubmodule.toSubmodule_top, Submodule.starProjection_top,
            ContinuousLinearMap.adjoint_id]
        rw [show κ n = Measure.dirac () from rfl, integral_dirac, hinner,
          norm_inv_nat_add_one_complex])
    have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) :=
      (integrable_count_iff.mp hharm).congr fun n ↦ Real.norm_of_nonneg (by positivity)
    exact not_summable_inv_nat_add_one hsum
  exact ⟨isContinuousRelayFusionBessel_iff.mpr ⟨B, hBessel⟩, hnot_l2, hnot_weak⟩

end SynthesisMissingL2Counterexample

/-! ### Closed-Graph Automatic Bessel Theorem and Closed-Range Frame Criterion -/

section ClosedGraphAndClosedRange

variable {H Ω Ω₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace Ω] [MeasurableSpace Ω₁] {K : Ω → Type*}
  [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace ℂ (K w)] [∀ w, CompleteSpace (K w)]
  {eK : ℕ → ∀ w : Ω, K w} {W : Ω → ClosedSubmodule ℂ H}
  {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, H →L[ℂ] K w}
  {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}

private lemma ofReal_norm_mk_sq_eq_lintegral {X : Type*} [MeasurableSpace X]
    {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    {e : ℕ → ∀ x : X, E x} (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    (s : ∀ x : X, E x) (hs : IsSquareIntegrableSection e ν s) :
    ENNReal.ofReal (‖DirectIntegralL2.mk he ν s hs‖ ^ 2) =
      ∫⁻ x, ENNReal.ofReal (‖s x‖ ^ 2) ∂ν := by
  have hnorm : ‖DirectIntegralL2.mk he ν s hs‖ ^ 2 = ∫ x, ‖s x‖ ^ 2 ∂ν := by
    rw [norm_mk, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [hnorm, ofReal_integral_eq_lintegral_ofReal hs.2 (Eventually.of_forall fun _ ↦ sq_nonneg _)]

private lemma relay_integral_nonneg (f : H) :
    0 ≤ ∫ p : Ω × Ω₁, α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
      (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ) :=
  integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- **Closed-graph automatic Bessel theorem**: under the standing measurability and positivity
conditions, pointwise square-integrability of the relay analysis section for every `f : H` is
equivalent to the existence of a uniform continuous relay fusion Bessel bound `B`. -/
theorem isContinuousRelayFusionBessel_iff_forall_integrable (heK : IsFundamentalMeasurableSeq eK)
    [SFinite μ] [IsSFiniteKernel κ]
    (hΛ : ∀ f : H, IsMeasurableSection eK (fun w ↦ Λ w f))
    (hW : InnerProductSpace.StronglyMeasurableSubspace W)
    (hV : StronglyMeasurableFiberSubspace eK V)
    (hα : Measurable (Function.uncurry α)) (hα_pos : ∀ w v, 0 < α w v) :
    IsContinuousRelayFusionBessel eK W V Λ α μ κ ↔
      ∀ f : H, Integrable (fun p : Ω × Ω₁ ↦
        α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) (μ ⊗ₘ κ) := by
  rw [isContinuousRelayFusionBessel_iff]
  refine ⟨fun ⟨_, hB⟩ f ↦ hB.integrable f, fun hint ↦ ?_⟩
  let Λ' : ∀ w : Ω, Ω₁ → H →L[ℂ] K w := fun w _ ↦ Λ w
  have hΛ' : ∀ g : H, IsMeasurableSection (liftFiberSeq eK) (fun p : Ω × Ω₁ ↦ Λ' p.1 p.2 g) :=
    fun g ↦ isMeasurableSection_liftFiberSeq_comp_fst (hΛ g)
  let heV := isFundamentalMeasurableSeq_fiberSubspaceSeq heK hV
  have hnorm_sq : ∀ f : H, (fun p : Ω × Ω₁ ↦ ‖genRelaySection W V Λ' α f p‖ ^ 2) =
      fun p : Ω × Ω₁ ↦ α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 := fun f ↦ by
    ext p
    change ‖((genRelaySection W V Λ' α f p : (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1)‖ ^ 2 = _
    rw [coe_genRelaySection, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (hα_pos p.1 p.2).le, mul_pow]
  have hsq : ∀ f : H, IsSquareIntegrableSection (fiberSubspaceSeq eK V) (μ ⊗ₘ κ)
      (genRelaySection W V Λ' α f) := fun f ↦
    ⟨isMeasurableSection_genRelaySection heK hΛ' hW hV hα f, (hnorm_sq f).symm ▸ hint f⟩
  let T₀ : H →ₗ[ℂ] RelayL2Space heK hV μ κ :=
    { toFun := fun f ↦ DirectIntegralL2.mk heV (μ ⊗ₘ κ) (genRelaySection W V Λ' α f) (hsq f)
      map_add' := fun f g ↦ by
        rw [DirectIntegralL2.mk_add, DirectIntegralL2.mk_eq_mk_iff]
        refine Eventually.of_forall fun p ↦ Subtype.ext ?_
        change ((genRelaySection W V Λ' α (f + g) p : (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1) =
          ((genRelaySection W V Λ' α f p : (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1) +
            ((genRelaySection W V Λ' α g p : (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1)
        simp only [coe_genRelaySection, map_add, smul_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, DirectIntegralL2.mk_smul, DirectIntegralL2.mk_eq_mk_iff]
        refine Eventually.of_forall fun p ↦ Subtype.ext ?_
        change ((genRelaySection W V Λ' α (c • f) p : (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1) =
          c • ((genRelaySection W V Λ' α f p : (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1)
        simp only [coe_genRelaySection, map_smul, smul_comm c] }
  have hcont : Continuous T₀ := by
    refine T₀.continuous_of_seq_closed_graph fun u x y hu hy ↦ ?_
    obtain ⟨⟨sy, hsy⟩, rfl⟩ := Quotient.exists_rep y
    rw [← DirectIntegralL2.mk_def heV (μ ⊗ₘ κ) sy hsy] at hy ⊢
    have hpt_lim : ∀ p : Ω × Ω₁,
        Tendsto (fun n : ℕ ↦ ENNReal.ofReal (‖genRelaySection W V Λ' α (u n) p - sy p‖ ^ 2))
          atTop (𝓝 (ENNReal.ofReal (‖genRelaySection W V Λ' α x p - sy p‖ ^ 2))) := fun p ↦ by
      have hsec : Tendsto (fun n : ℕ ↦ (genRelaySection W V Λ' α (u n) p : K p.1) - (sy p : K p.1))
          atTop (𝓝 ((genRelaySection W V Λ' α x p : K p.1) - (sy p : K p.1))) := by
        simp only [coe_genRelaySection]
        exact ((((W p.1 : Submodule ℂ H).starProjection.continuous.tendsto x).comp hu |>
          ((Λ p.1).continuous.tendsto _).comp |>
          ((V p.1 p.2 : Submodule ℂ (K p.1)).starProjection.continuous.tendsto _).comp).const_smul
          (α p.1 p.2 : ℂ)).sub tendsto_const_nhds
      exact (ENNReal.continuous_ofReal.tendsto _).comp (hsec.norm.pow 2)
    have hmeas_n : ∀ n : ℕ, Measurable (fun p : Ω × Ω₁ ↦
        ENNReal.ofReal (‖genRelaySection W V Λ' α (u n) p - sy p‖ ^ 2)) := fun n ↦
      ENNReal.continuous_ofReal.measurable.comp
        ((heV.measurable_norm ((hsq (u n)).1.sub hsy.1)).pow_const 2)
    have hfatou :
        ∫⁻ p, ENNReal.ofReal (‖genRelaySection W V Λ' α x p - sy p‖ ^ 2) ∂(μ ⊗ₘ κ) ≤
          liminf (fun n : ℕ ↦ ∫⁻ p,
            ENNReal.ofReal (‖genRelaySection W V Λ' α (u n) p - sy p‖ ^ 2) ∂(μ ⊗ₘ κ)) atTop := by
      have hliminf_eq : (fun p : Ω × Ω₁ ↦
            ENNReal.ofReal (‖genRelaySection W V Λ' α x p - sy p‖ ^ 2)) =
          fun p ↦ liminf (fun n : ℕ ↦
            ENNReal.ofReal (‖genRelaySection W V Λ' α (u n) p - sy p‖ ^ 2)) atTop := by
        ext p; exact (hpt_lim p).liminf_eq.symm
      rw [hliminf_eq]
      exact lintegral_liminf_le hmeas_n
    have hl2_zero : Tendsto (fun n : ℕ ↦ ∫⁻ p,
        ENNReal.ofReal (‖genRelaySection W V Λ' α (u n) p - sy p‖ ^ 2) ∂(μ ⊗ₘ κ))
        atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ ∫⁻ p,
            ENNReal.ofReal (‖genRelaySection W V Λ' α (u n) p - sy p‖ ^ 2) ∂(μ ⊗ₘ κ)) =
          fun n : ℕ ↦
            ENNReal.ofReal (‖T₀ (u n) - DirectIntegralL2.mk heV (μ ⊗ₘ κ) sy hsy‖ ^ 2) := by
        ext n
        change _ = ENNReal.ofReal (‖DirectIntegralL2.mk heV (μ ⊗ₘ κ)
          (genRelaySection W V Λ' α (u n)) (hsq (u n)) -
          DirectIntegralL2.mk heV (μ ⊗ₘ κ) sy hsy‖ ^ 2)
        rw [DirectIntegralL2.mk_sub, ofReal_norm_mk_sq_eq_lintegral]; rfl
      rw [heq]
      have hsub0 : Tendsto (fun n : ℕ ↦ T₀ (u n) - DirectIntegralL2.mk heV (μ ⊗ₘ κ) sy hsy)
          atTop (𝓝 0) := by
        have h1 := hy.sub_const (DirectIntegralL2.mk heV (μ ⊗ₘ κ) sy hsy)
        rw [sub_self] at h1
        exact h1.congr fun _ ↦ rfl
      have hnorm0 : Tendsto (fun n : ℕ ↦
          ‖T₀ (u n) - DirectIntegralL2.mk heV (μ ⊗ₘ κ) sy hsy‖ ^ 2) atTop (𝓝 0) := by
        simpa using hsub0.norm.pow 2
      have hof := (ENNReal.continuous_ofReal.tendsto 0).comp hnorm0
      rwa [ENNReal.ofReal_zero] at hof
    have hdiff_sq : ENNReal.ofReal
        (‖T₀ x - DirectIntegralL2.mk heV (μ ⊗ₘ κ) sy hsy‖ ^ 2) ≤ 0 := by
      change ENNReal.ofReal (‖DirectIntegralL2.mk heV (μ ⊗ₘ κ)
        (genRelaySection W V Λ' α x) (hsq x) -
        DirectIntegralL2.mk heV (μ ⊗ₘ κ) sy hsy‖ ^ 2) ≤ 0
      rw [DirectIntegralL2.mk_sub, ofReal_norm_mk_sq_eq_lintegral]
      exact hfatou.trans_eq hl2_zero.liminf_eq
    have hzero : ‖T₀ x - DirectIntegralL2.mk heV (μ ⊗ₘ κ) sy hsy‖ ^ 2 ≤ 0 :=
      (ENNReal.ofReal_le_ofReal_iff le_rfl).mp (by simpa using hdiff_sq)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hzero (sq_nonneg _))))).symm
  let T : H →L[ℂ] RelayL2Space heK hV μ κ := ⟨T₀, hcont⟩
  refine ⟨‖T‖ ^ 2, isContinuousRelayFusionBesselWithBound_iff.mpr
    ⟨inferInstance, inferInstance, hΛ, hW, hV, hα, hα_pos, sq_nonneg ‖T‖,
      fun f ↦ ⟨hint f, ?_⟩⟩⟩
  have hint_eq : (∫ p : Ω × Ω₁,
        α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) = ‖T f‖ ^ 2 := by
    change _ = ‖DirectIntegralL2.mk heV (μ ⊗ₘ κ) (genRelaySection W V Λ' α f) (hsq f)‖ ^ 2
    rw [norm_mk, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), hnorm_sq f]
  rw [hint_eq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg (T f)) (T.le_opNorm f) 2

/-- For a `B`-Bessel continuous relay fusion family, being a continuous relay fusion frame is
equivalent to injectivity and closed range of `relayAnalysisCLM`. -/
theorem isContinuousRelayFusionFrame_iff_injective_and_isClosed_range
    (heK : IsFundamentalMeasurableSeq eK) {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    IsContinuousRelayFusionFrame eK W V Λ α μ κ ↔
      Function.Injective (relayAnalysisCLM heK hR) ∧
        IsClosed (Set.range (relayAnalysisCLM heK hR)) := by
  let T := relayAnalysisCLM heK hR
  rw [isContinuousRelayFusionFrame_iff]
  constructor
  · rintro ⟨A, B', hF⟩
    have hA : 0 < A := hF.lower_pos
    have hlo : ∀ f : H, A * ‖f‖ ^ 2 ≤ ‖T f‖ ^ 2 := fun f ↦ by
      rw [norm_relayAnalysisCLM_sq heK hR f]; exact hF.lower_le f
    have hinj : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      have h0 : A * ‖f‖ ^ 2 ≤ 0 := by simpa [hf] using hlo f
      exact norm_eq_zero.mp
        (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h0 hA) (sq_nonneg _)))
    have hanti : AntilipschitzWith ⟨(√A)⁻¹, by positivity⟩ T := by
      refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
      simp only [dist_eq_norm, ← map_sub]
      have hsq : (√A * ‖x - y‖) ^ 2 ≤ ‖T (x - y)‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hA.le]; exact hlo (x - y)
      exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hA)).mpr
        ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq)
    exact ⟨hinj, hanti.isClosed_range T.uniformContinuous⟩
  · rintro ⟨hinj, hcl⟩
    obtain ⟨c, hc⟩ := (T.isClosed_range_iff_antilipschitz_of_injective hinj).mp hcl
    have hbound : ∀ f : H, ‖f‖ ≤ (c : ℝ) * ‖T f‖ := fun f ↦ by
      simpa [dist_zero_right] using hc.le_mul_dist f 0
    by_cases hc0 : (c : ℝ) = 0
    · refine ⟨1, max B 1, isContinuousRelayFusionFrameWithBounds_iff.mpr
        ⟨hR.sfinite, hR.isSFiniteKernel, hR.isMeasurableSection_apply,
          hR.stronglyMeasurableSubspace, hR.stronglyMeasurableFiberSubspace, hR.measurable_weight,
          hR.weight_pos, one_pos, le_max_right B 1, fun f ↦ ⟨hR.integrable f, ?_, ?_⟩⟩⟩
      · have hf0 : ‖f‖ = 0 := le_antisymm ((hbound f).trans_eq (by simp [hc0])) (norm_nonneg f)
        rw [hf0, zero_pow two_ne_zero, mul_zero]; exact relay_integral_nonneg f
      · exact (hR.integral_le f).trans
          (mul_le_mul_of_nonneg_right (le_max_left B 1) (sq_nonneg ‖f‖))
    · have hc_pos : 0 < (c : ℝ) := lt_of_le_of_ne c.coe_nonneg (Ne.symm hc0)
      let A : ℝ := ((c : ℝ) ^ 2)⁻¹
      refine ⟨A, max B A, isContinuousRelayFusionFrameWithBounds_iff.mpr
        ⟨hR.sfinite, hR.isSFiniteKernel, hR.isMeasurableSection_apply,
          hR.stronglyMeasurableSubspace, hR.stronglyMeasurableFiberSubspace, hR.measurable_weight,
          hR.weight_pos, by positivity, le_max_right B A, fun f ↦ ⟨hR.integrable f, ?_, ?_⟩⟩⟩
      · have hsq : ‖f‖ ^ 2 ≤ (c : ℝ) ^ 2 * ‖T f‖ ^ 2 := by
          simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg f) (hbound f) 2
        rw [← norm_relayAnalysisCLM_sq heK hR f]
        exact (inv_mul_le_iff₀ (sq_pos_of_pos hc_pos)).mpr (by linarith)
      · exact (hR.integral_le f).trans
          (mul_le_mul_of_nonneg_right (le_max_left B A) (sq_nonneg ‖f‖))

end ClosedGraphAndClosedRange

section UnboundedNotInL2Counterexample

/-- Counterexample showing that without Bessel / square-integrability, an injective measurable
relay operator family `Λ_n f = (n + 1) f_n` on `ℓ²(ℕ; ℂ)` can fail to map every `f ∈ H` into
`RelayL2Space`. -/
theorem counterexample_thm2_1_unbounded_not_in_l2 :
    let eK : ℕ → ∀ _ : ℕ, ℂ := fun _ _ ↦ (1 : ℂ)
    let W : ℕ → ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := fun _ ↦ ⊤
    let V : ∀ _ : ℕ, Unit → ClosedSubmodule ℂ ℂ := fun _ _ ↦ ⊤
    let Λ : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ :=
      fun n ↦ ((n : ℝ) + 1 : ℂ) • lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n
    let α : ℕ → Unit → ℝ := fun _ _ ↦ 1
    let μ : Measure ℕ := Measure.count
    let κ : Kernel ℕ Unit := Kernel.const ℕ (Measure.dirac ())
    (∀ f, IsMeasurableSection eK (fun n ↦ Λ n f)) ∧
      InnerProductSpace.StronglyMeasurableSubspace W ∧
      StronglyMeasurableFiberSubspace eK V ∧
      Measurable (Function.uncurry α) ∧
      (∀ w v, 0 < α w v) ∧
      Function.Injective (fun (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) ↦ Λ n f) ∧
      ¬ (∀ f : lp (fun _ : ℕ ↦ ℂ) 2,
          Integrable (fun p : ℕ × Unit ↦
            α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ ℂ).starProjection
              (Λ p.1 ((W p.1 : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).starProjection f))‖ ^ 2)
            (μ ⊗ₘ κ)) ∧
      ¬ IsContinuousRelayFusionBessel eK W V Λ α μ κ := by
  intro eK W V Λ α μ κ
  have hnot_int : ¬ (∀ f : lp (fun _ : ℕ ↦ ℂ) 2,
      Integrable (fun p : ℕ × Unit ↦
        α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ ℂ).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).starProjection f))‖ ^ 2)
        (μ ⊗ₘ κ)) := by
    intro hall
    have hmem : Memℓp (fun n : ℕ ↦ (((n : ℝ) + 1 : ℂ))⁻¹) 2 := by
      rw [memℓp_gen_iff (by norm_num)]
      refine summable_inv_nat_add_one_sq.congr fun n ↦ ?_
      rw [norm_inv_nat_add_one_complex, ENNReal.toReal_ofNat, Real.rpow_ofNat]
    let f : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ (((n : ℝ) + 1 : ℂ))⁻¹, hmem⟩
    have hint := hall f
    have hcomp := (Measure.integrable_compProd_iff hint.aestronglyMeasurable).mp hint
    have hconst : Integrable (fun _ : ℕ ↦ (1 : ℝ)) Measure.count :=
      hcomp.2.congr (Eventually.of_forall fun n ↦ by
        dsimp only
        have hne : (((n : ℝ) + 1 : ℂ)) ≠ 0 := by
          exact_mod_cast (show (n : ℝ) + 1 ≠ 0 by positivity)
        have hΛf : Λ n f = 1 := by
          change (((n : ℝ) + 1 : ℂ)) * (((n : ℝ) + 1 : ℂ))⁻¹ = 1
          exact mul_inv_cancel₀ hne
        rw [show κ n = Measure.dirac () from rfl, integral_dirac]
        simp [α, V, W, ClosedSubmodule.toSubmodule_top, Submodule.starProjection_top, hΛf])
    have hsum := integrable_count_iff.mp hconst
    simp only [norm_one] at hsum
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)
  refine ⟨fun _ _ ↦ Measurable.of_discrete,
    by rw [InnerProductSpace.stronglyMeasurableSubspace_iff]; intro _; exact .of_discrete,
    (stronglyMeasurableFiberSubspace_iff eK V).mpr fun _ _ ↦ Measurable.of_discrete,
    measurable_const, fun _ _ ↦ one_pos, ?_, hnot_int,
    fun hB ↦ hnot_int fun f ↦ (isContinuousRelayFusionBessel_iff.mp hB).choose_spec.integrable f⟩
  intro f g hfg
  ext n
  have hn : (((n : ℝ) + 1 : ℂ)) * (f : ∀ _ : ℕ, ℂ) n =
      (((n : ℝ) + 1 : ℂ)) * (g : ∀ _ : ℕ, ℂ) n := congrFun hfg n
  have hne : (((n : ℝ) + 1 : ℂ)) ≠ 0 := by
    exact_mod_cast (show (n : ℝ) + 1 ≠ 0 by positivity)
  exact mul_left_cancel₀ hne hn

end UnboundedNotInL2Counterexample

/-! ### Weak-Synthesis Characterization of Bessel Bounds and Counterexamples -/

section WeakSynthesisBessel

variable {H Ω Ω₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace Ω] [MeasurableSpace Ω₁] {K : Ω → Type*}
  [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace ℂ (K w)] [∀ w, CompleteSpace (K w)]
  {eK : ℕ → ∀ w : Ω, K w} {W : Ω → ClosedSubmodule ℂ H}
  {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, H →L[ℂ] K w}
  {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}

/-- **Weak-synthesis characterization of continuous relay fusion `B`-Bessel families**: under the
standing measurability/positivity conditions, `[SigmaFinite (μ ⊗ₘ κ)]`, and `0 ≤ B`, the family is
`B`-Bessel if and only if `relaySynthesisIntegrand` is weakly integrable with weak-integral norm at
most `√B * ‖[f]‖` for every square-integrable section `f`. -/
theorem isContinuousRelayFusionBesselWithBound_iff_weakSynthesis
    (heK : IsFundamentalMeasurableSeq eK) [SFinite μ] [IsSFiniteKernel κ] [SigmaFinite (μ ⊗ₘ κ)]
    (hΛ : ∀ f : H, IsMeasurableSection eK (fun w ↦ Λ w f))
    (hW : InnerProductSpace.StronglyMeasurableSubspace W)
    (hV : StronglyMeasurableFiberSubspace eK V)
    (hα : Measurable (Function.uncurry α)) (hα_pos : ∀ w v, 0 < α w v) {B : ℝ} (hB : 0 ≤ B) :
    IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B ↔
      ∀ (f : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1)))
        (hf : IsSquareIntegrableSection (fiberSubspaceSeq eK V) (μ ⊗ₘ κ) f),
        InnerProductSpace.WeaklyIntegrable ℂ (μ ⊗ₘ κ) (relaySynthesisIntegrand W V Λ α f) ∧
          ‖InnerProductSpace.weakIntegral ℂ (μ ⊗ₘ κ) (relaySynthesisIntegrand W V Λ α f)‖ ≤
            √B * ‖DirectIntegralL2.mk (isFundamentalMeasurableSeq_fiberSubspaceSeq heK hV)
              (μ ⊗ₘ κ) f hf‖ := by
  refine ⟨fun hR f hf ↦ ⟨weaklyIntegrable_relaySynthesisIntegrand heK hR f hf,
    norm_weakIntegral_relaySynthesisIntegrand_le heK hR f hf⟩, fun hsynth ↦ ?_⟩
  rw [isContinuousRelayFusionBesselWithBound_iff]
  refine ⟨inferInstance, inferInstance, hΛ, hW, hV, hα, hα_pos, hB, fun h ↦ ?_⟩
  let ν := μ ⊗ₘ κ
  let heV := isFundamentalMeasurableSeq_fiberSubspaceSeq heK hV
  let Λ' : ∀ w : Ω, Ω₁ → H →L[ℂ] K w := fun w _ ↦ Λ w
  let s : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1)) := genRelaySection W V Λ' α h
  have hs_meas : IsMeasurableSection (fiberSubspaceSeq eK V) s :=
    isMeasurableSection_genRelaySection heK
      (fun g ↦ isMeasurableSection_liftFiberSeq_comp_fst (hΛ g)) hW hV hα h
  have hnorm_s : Measurable (fun p : Ω × Ω₁ ↦ ‖s p‖) := heV.measurable_norm hs_meas
  have hnorm_sq_eq : (fun p : Ω × Ω₁ ↦ ‖s p‖ ^ 2) = fun p : Ω × Ω₁ ↦
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection h))‖ ^ 2 := by
    ext p
    change ‖((s p : (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1)‖ ^ 2 = _
    rw [coe_genRelaySection, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (hα_pos p.1 p.2).le, mul_pow]
  let E : ℕ → Set (Ω × Ω₁) := fun n ↦ spanningSets ν n ∩ {p | ‖s p‖ ≤ (n : ℝ)}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    (measurableSet_spanningSets ν n).inter (measurableSet_le hnorm_s measurable_const)
  have hE_mono : Monotone E := fun m n hmn p hp ↦
    ⟨monotone_spanningSets ν hmn hp.1,
      show ‖s p‖ ≤ (n : ℝ) from le_trans hp.2 (Nat.cast_le.mpr hmn)⟩
  have hE_union : (⋃ n : ℕ, E n) = Set.univ := by
    ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp (iUnion_spanningSets ν ▸ Set.mem_univ p)
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge ‖s p‖
    exact ⟨max n₁ n₂, monotone_spanningSets ν (le_max_left n₁ n₂) hn₁,
      hn₂.trans (Nat.cast_le.mpr (le_max_right n₁ n₂))⟩
  let sn : ℕ → ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1)) :=
    fun n p ↦ ((E n).indicator (fun _ ↦ (1 : ℂ)) p) • s p
  have hsn_norm_sq : ∀ n p, ‖sn n p‖ ^ 2 = (E n).indicator (fun q ↦ ‖s q‖ ^ 2) p := fun n p ↦ by
    by_cases hp : p ∈ E n <;> simp [sn, hp]
  have hsn_sq : ∀ n, IsSquareIntegrableSection (fiberSubspaceSeq eK V) ν (sn n) := fun n ↦ by
    have hm : IsMeasurableSection (fiberSubspaceSeq eK V) (sn n) :=
      hs_meas.smul (measurable_const.indicator (hE_meas n))
    have hEN_ne_top : ν (E n) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt (measure_spanningSets_lt_top ν n)).ne
    have hdom : Integrable ((E n).indicator (fun _ ↦ (n : ℝ) ^ 2)) ν :=
      (integrableOn_const (hs := hEN_ne_top)).integrable_indicator (hE_meas n)
    refine ⟨hm, hdom.mono' ((heV.measurable_norm hm).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)⟩
    rw [Real.norm_of_nonneg (sq_nonneg _), hsn_norm_sq]
    by_cases hp : p ∈ E n
    · simp only [Set.indicator_of_mem hp]; exact pow_le_pow_left₀ (norm_nonneg _) hp.2 2
    · simp [hp]
  have hIn_le : ∀ n : ℕ,
      (∫⁻ p, ENNReal.ofReal (‖sn n p‖ ^ 2) ∂ν) ≤ ENNReal.ofReal (B * ‖h‖ ^ 2) := fun n ↦ by
    obtain ⟨hwn, hbn⟩ := hsynth (sn n) (hsn_sq n)
    have hre_pt : ∀ p, RCLike.re ⟪relaySynthesisIntegrand W V Λ α (sn n) p, h⟫_ℂ =
        ‖sn n p‖ ^ 2 := fun p ↦ by
      change RCLike.re ⟪genRelaySynthesisIntegrand W V Λ' α (sn n) p, h⟫_ℂ = _
      rw [inner_genRelaySynthesisIntegrand_right]
      by_cases hp : p ∈ E n
      · simp only [sn, Set.indicator_of_mem hp, one_smul]
        exact inner_self_eq_norm_sq (𝕜 := ℂ) (s p)
      · simp [sn, hp]
    have hre_int : (∫ p, ‖sn n p‖ ^ 2 ∂ν) =
        RCLike.re ⟪InnerProductSpace.weakIntegral ℂ ν (relaySynthesisIntegrand W V Λ α (sn n)),
          h⟫_ℂ := by
      rw [InnerProductSpace.inner_weakIntegral_right ℂ hwn h]
      have hcomm := Complex.reCLM.integral_comp_comm (hwn.integrable h)
      change _ = Complex.reCLM _; rw [← hcomm]
      exact integral_congr_ae (Eventually.of_forall fun p ↦ (hre_pt p).symm)
    set In : ℝ := ∫ p, ‖sn n p‖ ^ 2 ∂ν
    have hIn_nonneg : 0 ≤ In := integral_nonneg fun _ ↦ sq_nonneg _
    have hcs : In ≤ (√B * ‖h‖) * √In := by
      calc
        In = RCLike.re ⟪InnerProductSpace.weakIntegral ℂ ν
            (relaySynthesisIntegrand W V Λ α (sn n)), h⟫_ℂ := hre_int
        _ ≤ ‖InnerProductSpace.weakIntegral ℂ ν
            (relaySynthesisIntegrand W V Λ α (sn n))‖ * ‖h‖ := re_inner_le_norm _ _
        _ ≤ (√B * ‖DirectIntegralL2.mk heV ν (sn n) (hsn_sq n)‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right hbn (norm_nonneg h)
        _ = (√B * ‖h‖) * √In := by rw [norm_mk]; ring
    have hreal_le : In ≤ B * ‖h‖ ^ 2 := by
      by_cases h0 : √In = 0
      · have hIn0 : In = 0 := by rw [← Real.sq_sqrt hIn_nonneg, h0, zero_pow two_ne_zero]
        rw [hIn0]; positivity
      · have hpos : 0 < √In := lt_of_le_of_ne (Real.sqrt_nonneg In) (Ne.symm h0)
        have hsqrt_le : √In ≤ √B * ‖h‖ := (mul_le_mul_iff_left₀ hpos).mp
          (by simpa only [sq, Real.mul_self_sqrt hIn_nonneg] using hcs)
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg In) hsqrt_le 2
        rwa [Real.sq_sqrt hIn_nonneg, mul_pow, Real.sq_sqrt hB] at hsq
    rw [← ofReal_integral_eq_lintegral_ofReal (hsn_sq n).2
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hfn_meas : ∀ n : ℕ, Measurable (fun p ↦ ENNReal.ofReal (‖sn n p‖ ^ 2)) := fun n ↦
    ENNReal.continuous_ofReal.measurable.comp ((heV.measurable_norm (hsn_sq n).1).pow_const 2)
  have hfn_mono : Monotone (fun n p ↦ ENNReal.ofReal (‖sn n p‖ ^ 2)) := fun m n hmn p ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hsn_norm_sq, hsn_norm_sq]
    by_cases hp : p ∈ E m
    · simp only [Set.indicator_of_mem hp, Set.indicator_of_mem (hE_mono hmn hp), le_rfl]
    · have h0 : (E m).indicator (fun q ↦ ‖s q‖ ^ 2) p = 0 := by simp [hp]
      rw [h0]; exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p
  have hfn_sup : ∀ p, (⨆ n : ℕ, ENNReal.ofReal (‖sn n p‖ ^ 2)) = ENNReal.ofReal (‖s p‖ ^ 2) :=
    fun p ↦ le_antisymm
      (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal <| by
        rw [hsn_norm_sq]; exact Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) p)
      (let ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp (hE_union ▸ Set.mem_univ p)
       le_iSup_of_le n₀ <| by rw [hsn_norm_sq, Set.indicator_of_mem hn₀])
  have hlint_le : (∫⁻ p, ENNReal.ofReal (‖s p‖ ^ 2) ∂ν) ≤ ENNReal.ofReal (B * ‖h‖ ^ 2) := by
    simp_rw [← hfn_sup]; rw [lintegral_iSup hfn_meas hfn_mono]; exact iSup_le hIn_le
  have hint_s : Integrable (fun p ↦ ‖s p‖ ^ 2) ν := by
    refine ⟨(hnorm_s.pow_const 2).aestronglyMeasurable, ?_⟩
    change (∫⁻ p, ‖‖s p‖ ^ 2‖ₑ ∂ν) < ⊤
    have henorm : (fun p ↦ ‖‖s p‖ ^ 2‖ₑ) = fun p ↦ ENNReal.ofReal (‖s p‖ ^ 2) := by
      ext p; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [henorm]; exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  rw [← hnorm_sq_eq]
  refine ⟨hint_s, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_s (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le

/-- Bundled-operator formulation of the weak-synthesis `B`-Bessel characterization: under
`[SigmaFinite (μ ⊗ₘ κ)]` and `0 ≤ B`, a family is `B`-Bessel if and only if there exists a bounded
linear operator `U : RelayL2Space →L[ℂ] H` of norm `‖U‖ ≤ √B` representing the weak synthesis
integral on all square-integrable sections. -/
theorem isContinuousRelayFusionBesselWithBound_iff_exists_synthesisCLM
    (heK : IsFundamentalMeasurableSeq eK) [SFinite μ] [IsSFiniteKernel κ] [SigmaFinite (μ ⊗ₘ κ)]
    (hΛ : ∀ f : H, IsMeasurableSection eK (fun w ↦ Λ w f))
    (hW : InnerProductSpace.StronglyMeasurableSubspace W)
    (hV : StronglyMeasurableFiberSubspace eK V)
    (hα : Measurable (Function.uncurry α)) (hα_pos : ∀ w v, 0 < α w v) {B : ℝ} (hB : 0 ≤ B) :
    IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B ↔
      ∃ U : RelayL2Space heK hV μ κ →L[ℂ] H, ‖U‖ ≤ √B ∧
        ∀ (f : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1)))
          (hf : IsSquareIntegrableSection (fiberSubspaceSeq eK V) (μ ⊗ₘ κ) f),
          InnerProductSpace.WeaklyIntegrable ℂ (μ ⊗ₘ κ) (relaySynthesisIntegrand W V Λ α f) ∧
            U (DirectIntegralL2.mk (isFundamentalMeasurableSeq_fiberSubspaceSeq heK hV)
              (μ ⊗ₘ κ) f hf) =
              InnerProductSpace.weakIntegral ℂ (μ ⊗ₘ κ) (relaySynthesisIntegrand W V Λ α f) := by
  constructor
  · intro hR
    exact ⟨relaySynthesisCLM heK hR, norm_relaySynthesisCLM_le heK hR, fun f hf ↦
      ⟨weaklyIntegrable_relaySynthesisIntegrand heK hR f hf, relaySynthesisCLM_mk heK hR f hf⟩⟩
  · rintro ⟨U, hU_norm, hU_mk⟩
    rw [isContinuousRelayFusionBesselWithBound_iff_weakSynthesis heK hΛ hW hV hα hα_pos hB]
    intro f hf
    obtain ⟨hw, heq⟩ := hU_mk f hf
    exact ⟨hw, heq ▸ (U.le_opNorm _).trans (mul_le_mul_of_nonneg_right hU_norm (norm_nonneg _))⟩

end WeakSynthesisBessel

section WeakSynthesisCounterexamples

/-- Sharpness counterexample for `[SigmaFinite (μ ⊗ₘ κ)]` in the weak-synthesis Bessel
characterization: on `Ω = Ω₁ = Unit` with the `SFinite` non-`SigmaFinite` infinite atom
`μ = Measure.sum (fun _ : ℕ ↦ Measure.dirac ())`, every square-integrable section is identically
`0` so the synthesis weak integral defines the zero operator of norm `0 ≤ √1`, yet the family is
not continuous relay fusion Bessel because `1` is not integrable on an infinite atom. -/
theorem counterexample_thm2_2_not_sigmaFinite :
    let eK : ℕ → ∀ _ : Unit, ℂ := fun _ _ ↦ (1 : ℂ)
    let W : Unit → ClosedSubmodule ℂ ℂ := fun _ ↦ ⊤
    let V : ∀ _ : Unit, Unit → ClosedSubmodule ℂ ℂ := fun _ _ ↦ ⊤
    let Λ : ∀ _ : Unit, ℂ →L[ℂ] ℂ := fun _ ↦ ContinuousLinearMap.id ℂ ℂ
    let α : Unit → Unit → ℝ := fun _ _ ↦ 1
    let μ : Measure Unit := Measure.sum (fun _ : ℕ ↦ Measure.dirac ())
    let κ : Kernel Unit Unit := Kernel.const Unit (Measure.dirac ())
    let heK : IsFundamentalMeasurableSeq eK := isFundamentalMeasurableSeq_const_complex Unit
    let hV : StronglyMeasurableFiberSubspace eK V :=
      (stronglyMeasurableFiberSubspace_iff eK V).mpr fun _ _ ↦ Measurable.of_discrete
    SFinite μ ∧ IsSFiniteKernel κ ∧
      (∃ U : RelayL2Space heK hV μ κ →L[ℂ] ℂ, ‖U‖ ≤ √(1 : ℝ) ∧
        ∀ (f : ∀ p : Unit × Unit, (V p.1 p.2 : Submodule ℂ ℂ))
          (hf : IsSquareIntegrableSection (fiberSubspaceSeq eK V) (μ ⊗ₘ κ) f),
          InnerProductSpace.WeaklyIntegrable ℂ (μ ⊗ₘ κ) (relaySynthesisIntegrand W V Λ α f) ∧
            U (DirectIntegralL2.mk (isFundamentalMeasurableSeq_fiberSubspaceSeq heK hV)
              (μ ⊗ₘ κ) f hf) =
              InnerProductSpace.weakIntegral ℂ (μ ⊗ₘ κ) (relaySynthesisIntegrand W V Λ α f)) ∧
      ¬ IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ 1 := by
  intro eK W V Λ α μ κ heK hV
  have hν_univ : (μ ⊗ₘ κ) Set.univ = ⊤ := by
    rw [Measure.compProd_apply MeasurableSet.univ]
    simp only [κ, Kernel.const_apply, Set.preimage_univ, measure_univ, lintegral_const, one_mul]
    rw [Measure.sum_apply _ MeasurableSet.univ]; simp
  have hnot_fin : ¬ IsFiniteMeasure (μ ⊗ₘ κ) := fun hfin ↦
    (measure_lt_top (μ ⊗ₘ κ) Set.univ).ne hν_univ
  refine ⟨inferInstance, inferInstance, ⟨0, by rw [norm_zero]; positivity, fun f hf ↦ ?_⟩, ?_⟩
  · have hconst : (fun p : Unit × Unit ↦ ‖f p‖ ^ 2) = fun _ ↦ ‖f ((), ())‖ ^ 2 := by
      ext ⟨⟨⟩, ⟨⟩⟩; rfl
    have hzero_norm : ‖f ((), ())‖ ^ 2 = 0 :=
      (integrable_const_iff.mp (hconst ▸ hf.2)).resolve_right hnot_fin
    have hf0 : ∀ p : Unit × Unit, (f p : ℂ) = 0 := by
      rintro ⟨⟨⟩, ⟨⟩⟩; exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero_norm)
    have hint0 : relaySynthesisIntegrand W V Λ α f = fun _ ↦ (0 : ℂ) := by
      ext p; simp [hf0 p]
    rw [hint0]
    exact ⟨InnerProductSpace.weaklyIntegrable_zero ℂ (μ ⊗ₘ κ), by simp⟩
  · intro hB
    have hint := hB.integrable (1 : ℂ)
    have hconst : (fun p : Unit × Unit ↦
        α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ ℂ).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ ℂ).starProjection (1 : ℂ)))‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ⟨⟨⟩, ⟨⟩⟩
      simp [α, V, W, Λ, ClosedSubmodule.toSubmodule_top, Submodule.starProjection_top]
    rw [hconst, integrable_const_iff] at hint
    exact absurd (hint.resolve_right hnot_fin) one_ne_zero

/-- Counterexample refuting the unsquared upper bounds `∫ α^2 ‖P_V Λ π_W f‖^2 ≤ ‖T_R^*‖ ‖f‖`
and `≤ √B ‖f‖` printed at the end of the weak-synthesis proof (`main.tex:210`): on `H = ℂ` with
`α = 1`, `B = 1`, and `f = 2`, the integral equals `4` whereas both `‖T_R^*‖ ‖f‖` and `√B ‖f‖`
are at most `2`. -/
theorem counterexample_thm2_2_unsquared_bound :
    let eK : ℕ → ∀ _ : Unit, ℂ := fun _ _ ↦ (1 : ℂ)
    let W : Unit → ClosedSubmodule ℂ ℂ := fun _ ↦ ⊤
    let V : ∀ _ : Unit, Unit → ClosedSubmodule ℂ ℂ := fun _ _ ↦ ⊤
    let Λ : ∀ _ : Unit, ℂ →L[ℂ] ℂ := fun _ ↦ ContinuousLinearMap.id ℂ ℂ
    let α : Unit → Unit → ℝ := fun _ _ ↦ 1
    let μ : Measure Unit := Measure.dirac ()
    let κ : Kernel Unit Unit := Kernel.const Unit (Measure.dirac ())
    let heK : IsFundamentalMeasurableSeq eK := isFundamentalMeasurableSeq_const_complex Unit
    ∃ hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ 1,
      ∃ f : ℂ,
        ¬ ((∫ p : Unit × Unit,
            α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ ℂ).starProjection
              (Λ p.1 ((W p.1 : Submodule ℂ ℂ).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ≤
            ‖relaySynthesisCLM heK hR‖ * ‖f‖) ∧
        ¬ ((∫ p : Unit × Unit,
            α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ ℂ).starProjection
              (Λ p.1 ((W p.1 : Submodule ℂ ℂ).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ≤
            √(1 : ℝ) * ‖f‖) := by
  intro eK W V Λ α μ κ heK
  have hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ 1 := by
    rw [isContinuousRelayFusionBesselWithBound_iff_iterated heK]
    refine ⟨inferInstance, inferInstance, fun _ _ ↦ Measurable.of_discrete,
      by rw [InnerProductSpace.stronglyMeasurableSubspace_iff]; intro _; exact .of_discrete,
      (stronglyMeasurableFiberSubspace_iff eK V).mpr fun _ _ ↦ Measurable.of_discrete,
      measurable_const, fun _ _ ↦ one_pos, zero_le_one, fun z ↦ ?_⟩
    dsimp only
    simp [μ, κ, α, V, W, Λ, ClosedSubmodule.toSubmodule_top, Submodule.starProjection_top,
      Integrable.of_finite]
  have hval : (∫ p : Unit × Unit,
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ ℂ).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ ℂ).starProjection (2 : ℂ)))‖ ^ 2 ∂(μ ⊗ₘ κ)) = 4 := by
    rw [Measure.integral_compProd (hR.integrable (2 : ℂ))]
    simp only [μ, κ, α, V, W, Λ, Kernel.const_apply, ClosedSubmodule.toSubmodule_top,
      Submodule.starProjection_top, ContinuousLinearMap.id_apply, integral_dirac]
    norm_num
  refine ⟨hR, (2 : ℂ), ?_, by rw [hval, Real.sqrt_one]; norm_num⟩
  have h1 := norm_relaySynthesisCLM_le heK hR
  rw [Real.sqrt_one] at h1
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hval]; nlinarith

end WeakSynthesisCounterexamples

/-! ### Frame Operator Loewner Bounds, Invertibility, and Weak Reconstruction -/

section FrameInvertibilityAndReconstruction

variable {H Ω Ω₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace Ω] [MeasurableSpace Ω₁] {K : Ω → Type*}
  [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace ℂ (K w)] [∀ w, CompleteSpace (K w)]
  {eK : ℕ → ∀ w : Ω, K w} {W : Ω → ClosedSubmodule ℂ H}
  {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, H →L[ℂ] K w}
  {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}

/-- Lower Loewner bound `A • 1 ≤ S_R` for an `(A, B)`-continuous relay fusion frame. -/
theorem smul_one_le_relayFrameCLM (heK : IsFundamentalMeasurableSeq eK) {A B : ℝ}
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    A • (1 : H →L[ℂ] H) ≤ relayFrameCLM heK hR.toBessel := by
  rw [ContinuousLinearMap.smul_one_le_iff_re_inner (isSelfAdjoint_relayFrameCLM heK hR.toBessel)]
  intro f; rw [re_inner_relayFrameCLM_self]; exact hR.lower_le f

/-- Upper Loewner bound `S_R ≤ B • 1` for a `B`-Bessel continuous relay fusion family. -/
theorem relayFrameCLM_le_smul_one (heK : IsFundamentalMeasurableSeq eK) {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    relayFrameCLM heK hR ≤ B • (1 : H →L[ℂ] H) := by
  rw [ContinuousLinearMap.le_smul_one_iff_re_inner (isSelfAdjoint_relayFrameCLM heK hR)]
  intro f; rw [re_inner_relayFrameCLM_self]; exact hR.integral_le f

/-- Invertibility (`IsUnit`) of the frame operator `relayFrameCLM` for an `(A, B)`-continuous
relay fusion frame. -/
theorem isUnit_relayFrameCLM (heK : IsFundamentalMeasurableSeq eK) {A B : ℝ}
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    IsUnit (relayFrameCLM heK hR.toBessel) :=
  ContinuousLinearMap.isUnit_of_smul_one_le_and_le_smul_one hR.lower_pos hR.le
    (smul_one_le_relayFrameCLM heK hR) (relayFrameCLM_le_smul_one heK hR.toBessel)

/-- Continuous linear equivalence `S_R : H ≃L[ℂ] H` induced by the invertible frame operator
`relayFrameCLM` of an `(A, B)`-continuous relay fusion frame. -/
def relayFrameEquiv (heK : IsFundamentalMeasurableSeq eK) {A B : ℝ}
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) : H ≃L[ℂ] H :=
  ContinuousLinearEquiv.equivOfInverse
    (relayFrameCLM heK hR.toBessel)
    (Ring.inverse (relayFrameCLM heK hR.toBessel))
    (fun f ↦ DFunLike.congr_fun (Ring.inverse_mul_cancel _ (isUnit_relayFrameCLM heK hR)) f)
    (fun f ↦ DFunLike.congr_fun (Ring.mul_inverse_cancel _ (isUnit_relayFrameCLM heK hR)) f)

@[simp, grind =]
theorem coe_relayFrameEquiv (heK : IsFundamentalMeasurableSeq eK) {A B : ℝ}
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    (relayFrameEquiv heK hR : H →L[ℂ] H) = relayFrameCLM heK hR.toBessel := by rfl

@[simp, grind =]
theorem relayFrameEquiv_apply (heK : IsFundamentalMeasurableSeq eK) {A B : ℝ}
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (f : H) :
    relayFrameEquiv heK hR f = relayFrameCLM heK hR.toBessel f := by rfl

@[simp, grind =]
theorem coe_relayFrameEquiv_symm (heK : IsFundamentalMeasurableSeq eK) {A B : ℝ}
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    ((relayFrameEquiv heK hR).symm : H →L[ℂ] H) =
      Ring.inverse (relayFrameCLM heK hR.toBessel) := by rfl

@[simp, grind =]
theorem relayFrameEquiv_symm_apply (heK : IsFundamentalMeasurableSeq eK) {A B : ℝ}
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (f : H) :
    (relayFrameEquiv heK hR).symm f = Ring.inverse (relayFrameCLM heK hR.toBessel) f := by rfl

/-- Self-adjointness of `S_R⁻¹`. -/
theorem isSelfAdjoint_relayFrameEquiv_symm (heK : IsFundamentalMeasurableSeq eK) {A B : ℝ}
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    IsSelfAdjoint ((relayFrameEquiv heK hR).symm : H →L[ℂ] H) := by
  rw [coe_relayFrameEquiv_symm]
  exact ContinuousLinearMap.isSelfAdjoint_ringInverse (isSelfAdjoint_relayFrameCLM heK hR.toBessel)

/-- Positivity of `S_R⁻¹`. -/
theorem isPositive_relayFrameEquiv_symm (heK : IsFundamentalMeasurableSeq eK) {A B : ℝ}
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    ((relayFrameEquiv heK hR).symm : H →L[ℂ] H).IsPositive := by
  rw [coe_relayFrameEquiv_symm]
  exact ContinuousLinearMap.isPositive_ringInverse_of_re_inner_bounds
    (isSelfAdjoint_relayFrameCLM heK hR.toBessel) hR.lower_pos hR.le
    (fun f ↦ by rw [re_inner_relayFrameCLM_self]; exact hR.lower_le f)
    (fun f ↦ by rw [re_inner_relayFrameCLM_self]; exact hR.le_upper f)

/-- Lower Loewner bound `B⁻¹ • 1 ≤ S_R⁻¹` on the inverse frame operator. -/
theorem inv_smul_one_le_relayFrameEquiv_symm (heK : IsFundamentalMeasurableSeq eK) {A B : ℝ}
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    B⁻¹ • (1 : H →L[ℂ] H) ≤ ((relayFrameEquiv heK hR).symm : H →L[ℂ] H) := by
  rw [coe_relayFrameEquiv_symm]
  exact ContinuousLinearMap.inv_smul_one_le_ringInverse hR.lower_pos hR.le
    (smul_one_le_relayFrameCLM heK hR) (relayFrameCLM_le_smul_one heK hR.toBessel)

/-- Upper Loewner bound `S_R⁻¹ ≤ A⁻¹ • 1` on the inverse frame operator. -/
theorem relayFrameEquiv_symm_le_inv_smul_one (heK : IsFundamentalMeasurableSeq eK) {A B : ℝ}
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    ((relayFrameEquiv heK hR).symm : H →L[ℂ] H) ≤ A⁻¹ • (1 : H →L[ℂ] H) := by
  rw [coe_relayFrameEquiv_symm]
  exact ContinuousLinearMap.ringInverse_le_inv_smul_one hR.lower_pos hR.le
    (smul_one_le_relayFrameCLM heK hR) (relayFrameCLM_le_smul_one heK hR.toBessel)

/-- Operator norm bound `‖S_R⁻¹‖ ≤ A⁻¹` on the inverse continuous relay fusion frame operator. -/
theorem norm_relayFrameEquiv_symm_le (heK : IsFundamentalMeasurableSeq eK) {A B : ℝ}
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    ‖((relayFrameEquiv heK hR).symm : H →L[ℂ] H)‖ ≤ A⁻¹ := by
  rw [coe_relayFrameEquiv_symm]
  exact ContinuousLinearMap.opNorm_ringInverse_le_of_smul_one_bounds hR.lower_pos hR.le
    (smul_one_le_relayFrameCLM heK hR) (relayFrameCLM_le_smul_one heK hR.toBessel)

/-- Weak integrability of the pointwise frame-operator integrand
`p ↦ α_{w,v}^2 π_{W_w} Λ_w^* P_{V_{w,v}} Λ_w π_{W_w} g` for any `B`-Bessel family. -/
theorem weaklyIntegrable_relayFrameIntegrand (heK : IsFundamentalMeasurableSeq eK) {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (g : H) :
    InnerProductSpace.WeaklyIntegrable ℂ (μ ⊗ₘ κ) (fun p : Ω × Ω₁ ↦
      ((α p.1 p.2 : ℂ) ^ 2) • (W p.1 : Submodule ℂ H).starProjection ((Λ p.1).adjoint
        ((V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection g))))) := by
  rw [← relaySynthesisIntegrand_genRelaySection]
  exact weaklyIntegrable_relaySynthesisIntegrand heK hR _ (hR.toGen.isSquareIntegrableSection heK g)

/-- Weak-integral representation of `relayFrameCLM heK hR g`. -/
theorem relayFrameCLM_eq_weakIntegral (heK : IsFundamentalMeasurableSeq eK) {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (g : H) :
    relayFrameCLM heK hR g = InnerProductSpace.weakIntegral ℂ (μ ⊗ₘ κ) (fun p : Ω × Ω₁ ↦
      ((α p.1 p.2 : ℂ) ^ 2) • (W p.1 : Submodule ℂ H).starProjection ((Λ p.1).adjoint
        ((V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection g))))) := by
  rw [← relaySynthesisIntegrand_genRelaySection, relayFrameCLM_def,
    ContinuousLinearMap.comp_apply, relayAnalysisCLM_def, genRelayAnalysisCLM_apply]
  exact relaySynthesisCLM_mk heK hR _ (hR.toGen.isSquareIntegrableSection heK g)

/-- Left reconstruction formula `f = ∫_Ω ∫_{Ω_w} α_{w,v}^2 S_R⁻¹ π_{W_w} Λ_w^* P_{V_{w,v}} Λ_w
π_{W_w} f` for an `(A, B)`-continuous relay fusion frame. -/
theorem relayFrame_reconstruction_left (heK : IsFundamentalMeasurableSeq eK) {A B : ℝ}
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (f : H) :
    InnerProductSpace.WeaklyIntegrable ℂ (μ ⊗ₘ κ) (fun p : Ω × Ω₁ ↦
      ((α p.1 p.2 : ℂ) ^ 2) • (relayFrameEquiv heK hR).symm
        ((W p.1 : Submodule ℂ H).starProjection ((Λ p.1).adjoint
          ((V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f)))))) ∧
      f = InnerProductSpace.weakIntegral ℂ (μ ⊗ₘ κ) (fun p : Ω × Ω₁ ↦
        ((α p.1 p.2 : ℂ) ^ 2) • (relayFrameEquiv heK hR).symm
          ((W p.1 : Submodule ℂ H).starProjection ((Λ p.1).adjoint
            ((V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
              (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f)))))) := by
  have hw := weaklyIntegrable_relayFrameIntegrand heK hR.toBessel f
  let Sinv : H →L[ℂ] H := (relayFrameEquiv heK hR).symm
  have hcomp_eq : (fun p : Ω × Ω₁ ↦ Sinv (((α p.1 p.2 : ℂ) ^ 2) •
        (W p.1 : Submodule ℂ H).starProjection ((Λ p.1).adjoint
          ((V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f)))))) =
      fun p : Ω × Ω₁ ↦ ((α p.1 p.2 : ℂ) ^ 2) • (relayFrameEquiv heK hR).symm
        ((W p.1 : Submodule ℂ H).starProjection ((Λ p.1).adjoint
          ((V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))))) :=
    funext fun _ ↦ map_smul Sinv _ _
  refine ⟨hcomp_eq ▸ Sinv.weaklyIntegrable_comp hw, ?_⟩
  nth_rw 1 [← (relayFrameEquiv heK hR).symm_apply_apply f]
  change Sinv (relayFrameCLM heK hR.toBessel f) = _
  rw [relayFrameCLM_eq_weakIntegral heK hR.toBessel f, Sinv.map_weakIntegral hw, hcomp_eq]

/-- Right reconstruction formula `f = ∫_Ω ∫_{Ω_w} α_{w,v}^2 π_{W_w} Λ_w^* P_{V_{w,v}} Λ_w π_{W_w}
(S_R⁻¹ f)` for an `(A, B)`-continuous relay fusion frame. -/
theorem relayFrame_reconstruction_right (heK : IsFundamentalMeasurableSeq eK) {A B : ℝ}
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (f : H) :
    InnerProductSpace.WeaklyIntegrable ℂ (μ ⊗ₘ κ) (fun p : Ω × Ω₁ ↦
      ((α p.1 p.2 : ℂ) ^ 2) • (W p.1 : Submodule ℂ H).starProjection ((Λ p.1).adjoint
        ((V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection ((relayFrameEquiv heK hR).symm f)))))) ∧
      f = InnerProductSpace.weakIntegral ℂ (μ ⊗ₘ κ) (fun p : Ω × Ω₁ ↦
        ((α p.1 p.2 : ℂ) ^ 2) • (W p.1 : Submodule ℂ H).starProjection ((Λ p.1).adjoint
          ((V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection
              ((relayFrameEquiv heK hR).symm f)))))) :=
  ⟨weaklyIntegrable_relayFrameIntegrand heK hR.toBessel ((relayFrameEquiv heK hR).symm f),
    ((relayFrameEquiv heK hR).apply_symm_apply f).symm.trans
      (relayFrameCLM_eq_weakIntegral heK hR.toBessel ((relayFrameEquiv heK hR).symm f))⟩

end FrameInvertibilityAndReconstruction

/-! ### Ambient Analysis/Synthesis Operators and Left-Inverse Dual-Bessel Criterion -/

section AmbientLeftInverse

variable {H Ω Ω₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace Ω] [MeasurableSpace Ω₁] {K : Ω → Type*}
  [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace ℂ (K w)] [∀ w, CompleteSpace (K w)]
  {eK : ℕ → ∀ w : Ω, K w} {μ : Measure Ω} {κ : Kernel Ω Ω₁}

/-- Coercing the fiberwise relay analysis section of a `B`-Bessel continuous relay fusion family
into `K_w` yields a square-integrable section on `AmbientL2Space`. -/
theorem isSquareIntegrableSection_ambientRelay (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (f : H) :
    IsSquareIntegrableSection (liftFiberSeq eK) (μ ⊗ₘ κ)
      (fun p : Ω × Ω₁ ↦ (genRelaySection W V (fun w _ ↦ Λ w) α f p : K p.1)) :=
  have hsq := hR.toGen.isSquareIntegrableSection heK f
  ⟨(isMeasurableSection_fiberSubspaceSeq_iff heK hR.stronglyMeasurableFiberSubspace).mp hsq.1,
    hsq.2⟩

/-- Ambient-bundle analysis operator `H →L[ℂ] AmbientL2Space heK μ κ` coercing fiberwise subspace
analysis sections into `(∫_Ω ∫_{Ω_w} ⊕ K_w)_{l^2}`. -/
def ambientRelayAnalysisCLM (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    H →L[ℂ] AmbientL2Space heK μ κ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ DirectIntegralL2.mk (isFundamentalMeasurableSeq_liftFiberSeq heK) (μ ⊗ₘ κ)
        (fun p ↦ (genRelaySection W V (fun w _ ↦ Λ w) α f p : K p.1))
        (isSquareIntegrableSection_ambientRelay heK hR f)
      map_add' := fun f g ↦ by
        rw [DirectIntegralL2.mk_add, DirectIntegralL2.mk_eq_mk_iff]
        exact Eventually.of_forall fun _ ↦ by
          simp only [coe_genRelaySection, map_add, smul_add, Pi.add_apply]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, DirectIntegralL2.mk_smul, DirectIntegralL2.mk_eq_mk_iff]
        exact Eventually.of_forall fun p ↦ by
          simp only [coe_genRelaySection, map_smul, Pi.smul_apply]
          exact smul_comm (α p.1 p.2 : ℂ) c _ }
    (√B) fun f ↦ by
      have heq : ‖DirectIntegralL2.mk (isFundamentalMeasurableSeq_liftFiberSeq heK) (μ ⊗ₘ κ)
          (fun p ↦ (genRelaySection W V (fun w _ ↦ Λ w) α f p : K p.1))
          (isSquareIntegrableSection_ambientRelay heK hR f)‖ = ‖relayAnalysisCLM heK hR f‖ := by
        rw [relayAnalysisCLM_def, genRelayAnalysisCLM_apply, norm_mk, norm_mk]; rfl
      change ‖DirectIntegralL2.mk (isFundamentalMeasurableSeq_liftFiberSeq heK) (μ ⊗ₘ κ)
          (fun p ↦ (genRelaySection W V (fun w _ ↦ Λ w) α f p : K p.1))
          (isSquareIntegrableSection_ambientRelay heK hR f)‖ ≤ √B * ‖f‖
      rw [heq]
      exact ((relayAnalysisCLM heK hR).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right (norm_relayAnalysisCLM_le heK hR) (norm_nonneg f))

@[simp, grind =]
theorem ambientRelayAnalysisCLM_apply (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (f : H) :
    ambientRelayAnalysisCLM heK hR f =
      DirectIntegralL2.mk (isFundamentalMeasurableSeq_liftFiberSeq heK) (μ ⊗ₘ κ)
        (fun p ↦ (genRelaySection W V (fun w _ ↦ Λ w) α f p : K p.1))
        (isSquareIntegrableSection_ambientRelay heK hR f) := by rfl

/-- Exact norm-squared formula for `ambientRelayAnalysisCLM heK hR f`. -/
theorem norm_ambientRelayAnalysisCLM_sq (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (f : H) :
    ‖ambientRelayAnalysisCLM heK hR f‖ ^ 2 = ∫ p : Ω × Ω₁,
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ) := by
  have heq : ‖ambientRelayAnalysisCLM heK hR f‖ = ‖relayAnalysisCLM heK hR f‖ := by
    rw [ambientRelayAnalysisCLM_apply, relayAnalysisCLM_def, genRelayAnalysisCLM_apply,
      norm_mk, norm_mk]; rfl
  rw [heq, norm_relayAnalysisCLM_sq]

/-- Operator norm bound `‖ambientRelayAnalysisCLM heK hR‖ ≤ √B`. -/
theorem norm_ambientRelayAnalysisCLM_le (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    ‖ambientRelayAnalysisCLM heK hR‖ ≤ √B :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg B) _

/-- Ambient-bundle synthesis operator `AmbientL2Space heK μ κ →L[ℂ] H`, defined as the adjoint of
`ambientRelayAnalysisCLM`. -/
def ambientRelaySynthesisCLM (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    AmbientL2Space heK μ κ →L[ℂ] H :=
  (ambientRelayAnalysisCLM heK hR).adjoint

/-- Definitional characterization of `ambientRelaySynthesisCLM`. -/
theorem ambientRelaySynthesisCLM_def (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    ambientRelaySynthesisCLM heK hR = (ambientRelayAnalysisCLM heK hR).adjoint := by rfl

/-- Matching-subspace agreement of ambient and fiber-subspace synthesis-analysis compositions. -/
theorem ambientRelaySynthesisCLM_comp_analysis_eq (heK : IsFundamentalMeasurableSeq eK)
    {W W' : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ Λ' : ∀ w : Ω, H →L[ℂ] K w} {α α' : Ω → Ω₁ → ℝ} {B B' : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B)
    (hR' : IsContinuousRelayFusionBesselWithBound eK W' V Λ' α' μ κ B') :
    (ambientRelaySynthesisCLM heK hR').comp (ambientRelayAnalysisCLM heK hR) =
      (relaySynthesisCLM heK hR').comp (relayAnalysisCLM heK hR) := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ambientRelaySynthesisCLM_def,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply, relaySynthesisCLM_def,
    ContinuousLinearMap.adjoint_inner_left, ambientRelayAnalysisCLM_apply,
    ambientRelayAnalysisCLM_apply, relayAnalysisCLM_def, relayAnalysisCLM_def,
    genRelayAnalysisCLM_apply, genRelayAnalysisCLM_apply, inner_mk_mk, inner_mk_mk]; rfl

private lemma norm_pow_four_le_mul_ambient_norm_sq (heK : IsFundamentalMeasurableSeq eK)
    {W W' : Ω → ClosedSubmodule ℂ H} {V V' : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ Λ' : ∀ w : Ω, H →L[ℂ] K w} {α α' : Ω → Ω₁ → ℝ} {B B' : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B)
    (hR' : IsContinuousRelayFusionBesselWithBound eK W' V' Λ' α' μ κ B')
    (hinv : (ambientRelaySynthesisCLM heK hR').comp (ambientRelayAnalysisCLM heK hR) =
      ContinuousLinearMap.id ℂ H) (f : H) :
    ‖f‖ ^ 4 ≤ ‖ambientRelayAnalysisCLM heK hR f‖ ^ 2 * ‖ambientRelayAnalysisCLM heK hR' f‖ ^ 2 := by
  have hf_eq : ambientRelaySynthesisCLM heK hR' (ambientRelayAnalysisCLM heK hR f) = f :=
    DFunLike.congr_fun hinv f
  have hsq : ‖f‖ ^ 2 ≤ ‖ambientRelayAnalysisCLM heK hR f‖ * ‖ambientRelayAnalysisCLM heK hR' f‖ :=
    (@inner_self_eq_norm_sq ℂ H _ _ _ f).symm.trans_le <| by
      nth_rw 1 [← hf_eq]
      rw [ambientRelaySynthesisCLM_def, ContinuousLinearMap.adjoint_inner_left]
      exact re_inner_le_norm _ _
  simpa only [show ‖f‖ ^ 4 = (‖f‖ ^ 2) ^ 2 by ring, mul_pow] using
    pow_le_pow_left₀ (sq_nonneg ‖f‖) hsq 2

private lemma frameWithBounds_of_norm_pow_four [Nontrivial H] (heK : IsFundamentalMeasurableSeq eK)
    {W W' : Ω → ClosedSubmodule ℂ H} {V V' : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ Λ' : ∀ w : Ω, H →L[ℂ] K w} {α α' : Ω → Ω₁ → ℝ} {B B' : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B)
    (hR' : IsContinuousRelayFusionBesselWithBound eK W' V' Λ' α' μ κ B')
    (h4 : ∀ f : H, ‖f‖ ^ 4 ≤ ‖ambientRelayAnalysisCLM heK hR f‖ ^ 2 *
      ‖ambientRelayAnalysisCLM heK hR' f‖ ^ 2) :
    IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ (B')⁻¹ B := by
  obtain ⟨f₀, hf₀⟩ := exists_ne (0 : H)
  have hf₀4 : 0 < ‖f₀‖ ^ 4 := pow_pos (norm_pos_iff.mpr hf₀) 4
  have hupR : ∀ g, ‖ambientRelayAnalysisCLM heK hR g‖ ^ 2 ≤ B * ‖g‖ ^ 2 := fun g ↦ by
    rw [norm_ambientRelayAnalysisCLM_sq]; exact hR.integral_le g
  have hupR' : ∀ g, ‖ambientRelayAnalysisCLM heK hR' g‖ ^ 2 ≤ B' * ‖g‖ ^ 2 := fun g ↦ by
    rw [norm_ambientRelayAnalysisCLM_sq]; exact hR'.integral_le g
  have h1BB' : 1 ≤ B * B' := by
    have hprod : ‖f₀‖ ^ 4 ≤ (B * B') * ‖f₀‖ ^ 4 :=
      (h4 f₀).trans ((mul_le_mul (hupR f₀) (hupR' f₀) (sq_nonneg _)
        (mul_nonneg hR.nonneg (sq_nonneg _))).trans_eq (by ring))
    nlinarith
  have hB'_pos : 0 < B' := (eq_or_lt_of_le hR'.nonneg).resolve_left fun h0 ↦ by
    subst h0; norm_num at h1BB'
  refine isContinuousRelayFusionFrameWithBounds_iff.mpr
    ⟨hR.sfinite, hR.isSFiniteKernel, hR.isMeasurableSection_apply,
      hR.stronglyMeasurableSubspace, hR.stronglyMeasurableFiberSubspace, hR.measurable_weight,
      hR.weight_pos, inv_pos.mpr hB'_pos, (inv_le_iff_one_le_mul₀' hB'_pos).mpr (by linarith),
      fun f ↦ ⟨hR.integrable f, ?_, hR.integral_le f⟩⟩
  by_cases hf : f = 0
  · rw [hf, norm_zero, zero_pow two_ne_zero, mul_zero]; exact relay_integral_nonneg 0
  · have hf2 : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
    have hle : (‖f‖ ^ 2) * ‖f‖ ^ 2 ≤ (‖ambientRelayAnalysisCLM heK hR f‖ ^ 2 * B') * ‖f‖ ^ 2 :=
      (by ring : (‖f‖ ^ 2) * ‖f‖ ^ 2 = ‖f‖ ^ 4).trans_le ((h4 f).trans
        ((mul_le_mul_of_nonneg_left (hupR' f) (sq_nonneg _)).trans_eq (by ring)))
    rw [← norm_ambientRelayAnalysisCLM_sq heK hR f]
    exact (inv_mul_le_iff₀ hB'_pos).mpr (by linarith [(mul_le_mul_iff_left₀ hf2).mp hle])

private lemma frame_of_subsingleton [Subsingleton H]
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    IsContinuousRelayFusionFrame eK W V Λ α μ κ := by
  refine isContinuousRelayFusionFrame_iff.mpr ⟨1, max B 1,
    isContinuousRelayFusionFrameWithBounds_iff.mpr
      ⟨hR.sfinite, hR.isSFiniteKernel, hR.isMeasurableSection_apply,
        hR.stronglyMeasurableSubspace, hR.stronglyMeasurableFiberSubspace, hR.measurable_weight,
        hR.weight_pos, one_pos, le_max_right B 1, fun f ↦ ⟨hR.integrable f, ?_, ?_⟩⟩⟩
  · rw [Subsingleton.elim f 0, norm_zero, zero_pow two_ne_zero, mul_zero]
    exact relay_integral_nonneg 0
  · exact (hR.integral_le f).trans (mul_le_mul_of_nonneg_right (le_max_left B 1) (sq_nonneg ‖f‖))

/-- **Left-inverse dual-Bessel frame bounds on a nontrivial Hilbert space**: if `R` (`B`-Bessel)
and `R'` (`B'`-Bessel) satisfy `T_{R'}^* T_R = id_H` in `AmbientL2Space`, then `[Nontrivial H]`
forces `0 < B`, `0 < B'`, and `1 ≤ B * B'`, making `R` a `((B')⁻¹, B)`-frame and `R'` a
`(B⁻¹, B')`-frame. -/
theorem isContinuousRelayFusionFrameWithBounds_of_leftInv_ambient [Nontrivial H]
    (heK : IsFundamentalMeasurableSeq eK)
    {W W' : Ω → ClosedSubmodule ℂ H} {V V' : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ Λ' : ∀ w : Ω, H →L[ℂ] K w} {α α' : Ω → Ω₁ → ℝ} {B B' : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B)
    (hR' : IsContinuousRelayFusionBesselWithBound eK W' V' Λ' α' μ κ B')
    (hinv : (ambientRelaySynthesisCLM heK hR').comp (ambientRelayAnalysisCLM heK hR) =
      ContinuousLinearMap.id ℂ H) :
    IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ (B')⁻¹ B ∧
      IsContinuousRelayFusionFrameWithBounds eK W' V' Λ' α' μ κ B⁻¹ B' :=
  ⟨frameWithBounds_of_norm_pow_four heK hR hR'
      (norm_pow_four_le_mul_ambient_norm_sq heK hR hR' hinv),
    frameWithBounds_of_norm_pow_four heK hR' hR fun f ↦ by
      rw [mul_comm]; exact norm_pow_four_le_mul_ambient_norm_sq heK hR hR' hinv f⟩

/-- **Unconditional left-inverse dual-Bessel frame theorem**: for any Hilbert space `H` (including
subsingleton `H`), if two continuous relay fusion Bessel families `R` and `R'` satisfy
`T_{R'}^* T_R = id_H` in `AmbientL2Space`, then both `R` and `R'` are continuous relay fusion
frames. -/
theorem isContinuousRelayFusionFrame_of_leftInv_ambient (heK : IsFundamentalMeasurableSeq eK)
    {W W' : Ω → ClosedSubmodule ℂ H} {V V' : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ Λ' : ∀ w : Ω, H →L[ℂ] K w} {α α' : Ω → Ω₁ → ℝ} {B B' : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B)
    (hR' : IsContinuousRelayFusionBesselWithBound eK W' V' Λ' α' μ κ B')
    (hinv : (ambientRelaySynthesisCLM heK hR').comp (ambientRelayAnalysisCLM heK hR) =
      ContinuousLinearMap.id ℂ H) :
    IsContinuousRelayFusionFrame eK W V Λ α μ κ ∧
      IsContinuousRelayFusionFrame eK W' V' Λ' α' μ κ := by
  rcases subsingleton_or_nontrivial H with _ | _
  · exact ⟨frame_of_subsingleton hR, frame_of_subsingleton hR'⟩
  · obtain ⟨h1, h2⟩ := isContinuousRelayFusionFrameWithBounds_of_leftInv_ambient heK hR hR' hinv
    exact ⟨h1.isContinuousRelayFusionFrame, h2.isContinuousRelayFusionFrame⟩

/-- Matching-subspace (`V' = V`) specialization of
`isContinuousRelayFusionFrameWithBounds_of_leftInv_ambient` on `[Nontrivial H]`. -/
theorem isContinuousRelayFusionFrameWithBounds_of_leftInv [Nontrivial H]
    (heK : IsFundamentalMeasurableSeq eK)
    {W W' : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ Λ' : ∀ w : Ω, H →L[ℂ] K w} {α α' : Ω → Ω₁ → ℝ} {B B' : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B)
    (hR' : IsContinuousRelayFusionBesselWithBound eK W' V Λ' α' μ κ B')
    (hinv : (relaySynthesisCLM heK hR').comp (relayAnalysisCLM heK hR) =
      ContinuousLinearMap.id ℂ H) :
    IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ (B')⁻¹ B ∧
      IsContinuousRelayFusionFrameWithBounds eK W' V Λ' α' μ κ B⁻¹ B' :=
  isContinuousRelayFusionFrameWithBounds_of_leftInv_ambient heK hR hR'
    ((ambientRelaySynthesisCLM_comp_analysis_eq heK hR hR').trans hinv)

/-- Matching-subspace (`V' = V`) specialization of
`isContinuousRelayFusionFrame_of_leftInv_ambient` for arbitrary `H`. -/
theorem isContinuousRelayFusionFrame_of_leftInv (heK : IsFundamentalMeasurableSeq eK)
    {W W' : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ Λ' : ∀ w : Ω, H →L[ℂ] K w} {α α' : Ω → Ω₁ → ℝ} {B B' : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B)
    (hR' : IsContinuousRelayFusionBesselWithBound eK W' V Λ' α' μ κ B')
    (hinv : (relaySynthesisCLM heK hR').comp (relayAnalysisCLM heK hR) =
      ContinuousLinearMap.id ℂ H) :
    IsContinuousRelayFusionFrame eK W V Λ α μ κ ∧
      IsContinuousRelayFusionFrame eK W' V Λ' α' μ κ :=
  isContinuousRelayFusionFrame_of_leftInv_ambient heK hR hR'
    ((ambientRelaySynthesisCLM_comp_analysis_eq heK hR hR').trans hinv)

end AmbientLeftInverse

end Papers.arxiv_2212_14708
