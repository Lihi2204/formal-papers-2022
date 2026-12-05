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

public import Papers.arxiv_2212_14708.Bundle

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Continuous Relay Fusion Frames: Core Predicates and Iterated Integrals

Core Bessel, frame, tight, and Parseval predicates for continuous relay fusion frames from
`main.tex` (`arXiv:2212.14708v1`), together with their generalized
`v`-dependent forms (used for dual relay fusion frames), accessor APIs, monotonicity lemmas, and
iterated-integral characterizations via `Measure.integral_compProd`.

To prevent `Measure.compProd` (`μ ⊗ₘ κ`) from collapsing to `0` on non-`SFinite` inputs, every
relay fusion Bessel and frame predicate includes `SFinite μ` and `IsSFiniteKernel κ` as explicit
conjuncts.

## Source correspondence

From `main.tex`:

* Section 2, Definition 2.1 (`main.tex:95-108`, `\label{eq1}`):
  `IsContinuousRelayFusionBesselWithBound`, `IsContinuousRelayFusionBessel`,
  `IsContinuousRelayFusionFrameWithBounds`, `IsContinuousRelayFusionFrame`,
  `IsTightContinuousRelayFusionFrameWithBound`, `IsParsevalContinuousRelayFusionFrame`,
  `isContinuousRelayFusionBesselWithBound_iff_iterated`,
  `isContinuousRelayFusionFrameWithBounds_iff_iterated`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal ComplexConjugate

namespace Papers.arxiv_2212_14708

section RelayFusionPredicates

variable {H Ω Ω₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace Ω] [MeasurableSpace Ω₁] {K : Ω → Type*}
  [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace ℂ (K w)] [∀ w, CompleteSpace (K w)]

/-- Generalized continuous relay fusion `B`-Bessel predicate allowing weights `α_{w,v}` and
`v`-dependent operators `Λ_{w,v} : H →L[ℂ] K_w` over `μ ⊗ₘ κ`. -/
def IsGenContinuousRelayFusionBesselWithBound (eK : ℕ → ∀ w : Ω, K w)
    (W : Ω → ClosedSubmodule ℂ H) (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w))
    (Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w) (α : Ω → Ω₁ → ℝ) (μ : Measure Ω) (κ : Kernel Ω Ω₁)
    (B : ℝ) : Prop :=
  SFinite μ ∧ IsSFiniteKernel κ ∧
  (∀ f : H, IsMeasurableSection (liftFiberSeq eK) (fun p : Ω × Ω₁ ↦ Λ p.1 p.2 f)) ∧
  InnerProductSpace.StronglyMeasurableSubspace W ∧
  StronglyMeasurableFiberSubspace eK V ∧
  Measurable (Function.uncurry α) ∧ (∀ w v, 0 < α w v) ∧ 0 ≤ B ∧
  ∀ f : H,
    Integrable (fun p : Ω × Ω₁ ↦
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) (μ ⊗ₘ κ) ∧
    (∫ p : Ω × Ω₁,
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ≤
      B * ‖f‖ ^ 2

/-- Definitional characterization of `IsGenContinuousRelayFusionBesselWithBound`. -/
theorem isGenContinuousRelayFusionBesselWithBound_def (eK : ℕ → ∀ w : Ω, K w)
    (W : Ω → ClosedSubmodule ℂ H) (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w))
    (Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w) (α : Ω → Ω₁ → ℝ) (μ : Measure Ω) (κ : Kernel Ω Ω₁)
    (B : ℝ) :
    IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B =
      (SFinite μ ∧ IsSFiniteKernel κ ∧
      (∀ f : H, IsMeasurableSection (liftFiberSeq eK) (fun p : Ω × Ω₁ ↦ Λ p.1 p.2 f)) ∧
      InnerProductSpace.StronglyMeasurableSubspace W ∧
      StronglyMeasurableFiberSubspace eK V ∧
      Measurable (Function.uncurry α) ∧ (∀ w v, 0 < α w v) ∧ 0 ≤ B ∧
      ∀ f : H,
        Integrable (fun p : Ω × Ω₁ ↦
          α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) (μ ⊗ₘ κ) ∧
        (∫ p : Ω × Ω₁,
          α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ≤
          B * ‖f‖ ^ 2) := by rfl

@[simp, grind =]
theorem isGenContinuousRelayFusionBesselWithBound_iff {eK : ℕ → ∀ w : Ω, K w}
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ} :
    IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B ↔
      SFinite μ ∧ IsSFiniteKernel κ ∧
      (∀ f : H, IsMeasurableSection (liftFiberSeq eK) (fun p : Ω × Ω₁ ↦ Λ p.1 p.2 f)) ∧
      InnerProductSpace.StronglyMeasurableSubspace W ∧
      StronglyMeasurableFiberSubspace eK V ∧
      Measurable (Function.uncurry α) ∧ (∀ w v, 0 < α w v) ∧ 0 ≤ B ∧
      ∀ f : H,
        Integrable (fun p : Ω × Ω₁ ↦
          α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) (μ ⊗ₘ κ) ∧
        (∫ p : Ω × Ω₁,
          α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ≤
          B * ‖f‖ ^ 2 := by rfl

section GenBesselAccessors

variable {eK : ℕ → ∀ w : Ω, K w} {W : Ω → ClosedSubmodule ℂ H}
  {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w}
  {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} {B : ℝ}

theorem IsGenContinuousRelayFusionBesselWithBound.sfinite
    (h : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) : SFinite μ := h.1

theorem IsGenContinuousRelayFusionBesselWithBound.isSFiniteKernel
    (h : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) : IsSFiniteKernel κ := h.2.1

theorem IsGenContinuousRelayFusionBesselWithBound.isMeasurableSection_apply
    (h : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (f : H) :
    IsMeasurableSection (liftFiberSeq eK) (fun p : Ω × Ω₁ ↦ Λ p.1 p.2 f) := h.2.2.1 f

theorem IsGenContinuousRelayFusionBesselWithBound.stronglyMeasurableSubspace
    (h : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    InnerProductSpace.StronglyMeasurableSubspace W := h.2.2.2.1

theorem IsGenContinuousRelayFusionBesselWithBound.stronglyMeasurableFiberSubspace
    (h : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    StronglyMeasurableFiberSubspace eK V := h.2.2.2.2.1

theorem IsGenContinuousRelayFusionBesselWithBound.measurable_weight
    (h : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    Measurable (Function.uncurry α) := h.2.2.2.2.2.1

theorem IsGenContinuousRelayFusionBesselWithBound.weight_pos
    (h : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (w : Ω) (v : Ω₁) :
    0 < α w v := h.2.2.2.2.2.2.1 w v

theorem IsGenContinuousRelayFusionBesselWithBound.nonneg
    (h : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) : 0 ≤ B :=
  h.2.2.2.2.2.2.2.1

theorem IsGenContinuousRelayFusionBesselWithBound.integrable
    (h : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (f : H) :
    Integrable (fun p : Ω × Ω₁ ↦
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) (μ ⊗ₘ κ) :=
  (h.2.2.2.2.2.2.2.2 f).1

theorem IsGenContinuousRelayFusionBesselWithBound.integral_le
    (h : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (f : H) :
    (∫ p : Ω × Ω₁,
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ≤
      B * ‖f‖ ^ 2 :=
  (h.2.2.2.2.2.2.2.2 f).2

/-- Monotonicity of the Bessel bound for generalized continuous relay fusion Bessel families. -/
theorem IsGenContinuousRelayFusionBesselWithBound.mono
    (h : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) {B' : ℝ} (hBB' : B ≤ B') :
    IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B' :=
  ⟨h.sfinite, h.isSFiniteKernel, h.isMeasurableSection_apply, h.stronglyMeasurableSubspace,
    h.stronglyMeasurableFiberSubspace, h.measurable_weight, h.weight_pos, h.nonneg.trans hBB',
    fun f ↦ ⟨h.integrable f,
      (h.integral_le f).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg _))⟩⟩

end GenBesselAccessors

/-- Generalized continuous relay fusion `(A, B)`-frame predicate allowing `v`-dependent
`Λ_{w,v}`. -/
def IsGenContinuousRelayFusionFrameWithBounds (eK : ℕ → ∀ w : Ω, K w)
    (W : Ω → ClosedSubmodule ℂ H) (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w))
    (Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w) (α : Ω → Ω₁ → ℝ) (μ : Measure Ω) (κ : Kernel Ω Ω₁)
    (A B : ℝ) : Prop :=
  SFinite μ ∧ IsSFiniteKernel κ ∧
  (∀ f : H, IsMeasurableSection (liftFiberSeq eK) (fun p : Ω × Ω₁ ↦ Λ p.1 p.2 f)) ∧
  InnerProductSpace.StronglyMeasurableSubspace W ∧
  StronglyMeasurableFiberSubspace eK V ∧
  Measurable (Function.uncurry α) ∧ (∀ w v, 0 < α w v) ∧ 0 < A ∧ A ≤ B ∧
  ∀ f : H,
    Integrable (fun p : Ω × Ω₁ ↦
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) (μ ⊗ₘ κ) ∧
    A * ‖f‖ ^ 2 ≤ (∫ p : Ω × Ω₁,
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ∧
    (∫ p : Ω × Ω₁,
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ≤
      B * ‖f‖ ^ 2

@[simp, grind =]
theorem isGenContinuousRelayFusionFrameWithBounds_iff {eK : ℕ → ∀ w : Ω, K w}
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {A B : ℝ} :
    IsGenContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B ↔
      SFinite μ ∧ IsSFiniteKernel κ ∧
      (∀ f : H, IsMeasurableSection (liftFiberSeq eK) (fun p : Ω × Ω₁ ↦ Λ p.1 p.2 f)) ∧
      InnerProductSpace.StronglyMeasurableSubspace W ∧
      StronglyMeasurableFiberSubspace eK V ∧
      Measurable (Function.uncurry α) ∧ (∀ w v, 0 < α w v) ∧ 0 < A ∧ A ≤ B ∧
      ∀ f : H,
        Integrable (fun p : Ω × Ω₁ ↦
          α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) (μ ⊗ₘ κ) ∧
        A * ‖f‖ ^ 2 ≤ (∫ p : Ω × Ω₁,
          α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ∧
        (∫ p : Ω × Ω₁,
          α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ≤
          B * ‖f‖ ^ 2 := by rfl

/-- Generalized continuous relay fusion frame (existential bounds). -/
def IsGenContinuousRelayFusionFrame (eK : ℕ → ∀ w : Ω, K w)
    (W : Ω → ClosedSubmodule ℂ H) (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w))
    (Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w) (α : Ω → Ω₁ → ℝ) (μ : Measure Ω) (κ : Kernel Ω Ω₁) :
    Prop :=
  ∃ A B, IsGenContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B

@[simp, grind =]
theorem isGenContinuousRelayFusionFrame_iff {eK : ℕ → ∀ w : Ω, K w}
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} :
    IsGenContinuousRelayFusionFrame eK W V Λ α μ κ ↔
      ∃ A B, IsGenContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B := by rfl

section GenFrameAccessors

variable {eK : ℕ → ∀ w : Ω, K w} {W : Ω → ClosedSubmodule ℂ H}
  {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w}
  {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} {A B : ℝ}

/-- Every generalized `(A, B)`-relay fusion frame is `B`-Bessel. -/
theorem IsGenContinuousRelayFusionFrameWithBounds.toBessel
    (h : IsGenContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    (h.2.2.2.2.2.2.2.1.trans_le h.2.2.2.2.2.2.2.2.1).le,
    fun f ↦ ⟨(h.2.2.2.2.2.2.2.2.2 f).1, (h.2.2.2.2.2.2.2.2.2 f).2.2⟩⟩

theorem IsGenContinuousRelayFusionFrameWithBounds.sfinite
    (h : IsGenContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) : SFinite μ := h.1

theorem IsGenContinuousRelayFusionFrameWithBounds.isSFiniteKernel
    (h : IsGenContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) : IsSFiniteKernel κ := h.2.1

theorem IsGenContinuousRelayFusionFrameWithBounds.lower_pos
    (h : IsGenContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) : 0 < A :=
  h.2.2.2.2.2.2.2.1

theorem IsGenContinuousRelayFusionFrameWithBounds.le
    (h : IsGenContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) : A ≤ B :=
  h.2.2.2.2.2.2.2.2.1

theorem IsGenContinuousRelayFusionFrameWithBounds.upper_pos
    (h : IsGenContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) : 0 < B :=
  h.lower_pos.trans_le h.le

theorem IsGenContinuousRelayFusionFrameWithBounds.lower_le
    (h : IsGenContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (f : H) :
    A * ‖f‖ ^ 2 ≤ ∫ p : Ω × Ω₁,
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ) :=
  (h.2.2.2.2.2.2.2.2.2 f).2.1

theorem IsGenContinuousRelayFusionFrameWithBounds.isGenContinuousRelayFusionFrame
    (h : IsGenContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    IsGenContinuousRelayFusionFrame eK W V Λ α μ κ := ⟨A, B, h⟩

end GenFrameAccessors

/-- Continuous relay fusion `B`-Bessel family `(W_w, V_{w,v}, Λ_w, α_{w,v})`. -/
def IsContinuousRelayFusionBesselWithBound (eK : ℕ → ∀ w : Ω, K w)
    (W : Ω → ClosedSubmodule ℂ H) (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w))
    (Λ : ∀ w : Ω, H →L[ℂ] K w) (α : Ω → Ω₁ → ℝ) (μ : Measure Ω) (κ : Kernel Ω Ω₁)
    (B : ℝ) : Prop :=
  SFinite μ ∧ IsSFiniteKernel κ ∧
  (∀ f : H, IsMeasurableSection eK (fun w ↦ Λ w f)) ∧
  InnerProductSpace.StronglyMeasurableSubspace W ∧
  StronglyMeasurableFiberSubspace eK V ∧
  Measurable (Function.uncurry α) ∧ (∀ w v, 0 < α w v) ∧ 0 ≤ B ∧
  ∀ f : H,
    Integrable (fun p : Ω × Ω₁ ↦
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) (μ ⊗ₘ κ) ∧
    (∫ p : Ω × Ω₁,
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ≤
      B * ‖f‖ ^ 2

@[simp, grind =]
theorem isContinuousRelayFusionBesselWithBound_iff {eK : ℕ → ∀ w : Ω, K w}
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ} :
    IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B ↔
      SFinite μ ∧ IsSFiniteKernel κ ∧
      (∀ f : H, IsMeasurableSection eK (fun w ↦ Λ w f)) ∧
      InnerProductSpace.StronglyMeasurableSubspace W ∧
      StronglyMeasurableFiberSubspace eK V ∧
      Measurable (Function.uncurry α) ∧ (∀ w v, 0 < α w v) ∧ 0 ≤ B ∧
      ∀ f : H,
        Integrable (fun p : Ω × Ω₁ ↦
          α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) (μ ⊗ₘ κ) ∧
        (∫ p : Ω × Ω₁,
          α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ≤
          B * ‖f‖ ^ 2 := by rfl

/-- Continuous relay fusion Bessel family (existential bound). -/
def IsContinuousRelayFusionBessel (eK : ℕ → ∀ w : Ω, K w)
    (W : Ω → ClosedSubmodule ℂ H) (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w))
    (Λ : ∀ w : Ω, H →L[ℂ] K w) (α : Ω → Ω₁ → ℝ) (μ : Measure Ω) (κ : Kernel Ω Ω₁) : Prop :=
  ∃ B, IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B

@[simp, grind =]
theorem isContinuousRelayFusionBessel_iff {eK : ℕ → ∀ w : Ω, K w}
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} :
    IsContinuousRelayFusionBessel eK W V Λ α μ κ ↔
      ∃ B, IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B := by rfl

/-- Continuous `(A, B)`-relay fusion frame `(W_w, V_{w,v}, Λ_w, α_{w,v})`. -/
def IsContinuousRelayFusionFrameWithBounds (eK : ℕ → ∀ w : Ω, K w)
    (W : Ω → ClosedSubmodule ℂ H) (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w))
    (Λ : ∀ w : Ω, H →L[ℂ] K w) (α : Ω → Ω₁ → ℝ) (μ : Measure Ω) (κ : Kernel Ω Ω₁)
    (A B : ℝ) : Prop :=
  SFinite μ ∧ IsSFiniteKernel κ ∧
  (∀ f : H, IsMeasurableSection eK (fun w ↦ Λ w f)) ∧
  InnerProductSpace.StronglyMeasurableSubspace W ∧
  StronglyMeasurableFiberSubspace eK V ∧
  Measurable (Function.uncurry α) ∧ (∀ w v, 0 < α w v) ∧ 0 < A ∧ A ≤ B ∧
  ∀ f : H,
    Integrable (fun p : Ω × Ω₁ ↦
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) (μ ⊗ₘ κ) ∧
    A * ‖f‖ ^ 2 ≤ (∫ p : Ω × Ω₁,
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ∧
    (∫ p : Ω × Ω₁,
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ≤
      B * ‖f‖ ^ 2

@[simp, grind =]
theorem isContinuousRelayFusionFrameWithBounds_iff {eK : ℕ → ∀ w : Ω, K w}
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {A B : ℝ} :
    IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B ↔
      SFinite μ ∧ IsSFiniteKernel κ ∧
      (∀ f : H, IsMeasurableSection eK (fun w ↦ Λ w f)) ∧
      InnerProductSpace.StronglyMeasurableSubspace W ∧
      StronglyMeasurableFiberSubspace eK V ∧
      Measurable (Function.uncurry α) ∧ (∀ w v, 0 < α w v) ∧ 0 < A ∧ A ≤ B ∧
      ∀ f : H,
        Integrable (fun p : Ω × Ω₁ ↦
          α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) (μ ⊗ₘ κ) ∧
        A * ‖f‖ ^ 2 ≤ (∫ p : Ω × Ω₁,
          α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ∧
        (∫ p : Ω × Ω₁,
          α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ≤
          B * ‖f‖ ^ 2 := by rfl

/-- Continuous relay fusion frame (existential bounds). -/
def IsContinuousRelayFusionFrame (eK : ℕ → ∀ w : Ω, K w)
    (W : Ω → ClosedSubmodule ℂ H) (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w))
    (Λ : ∀ w : Ω, H →L[ℂ] K w) (α : Ω → Ω₁ → ℝ) (μ : Measure Ω) (κ : Kernel Ω Ω₁) : Prop :=
  ∃ A B, IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B

@[simp, grind =]
theorem isContinuousRelayFusionFrame_iff {eK : ℕ → ∀ w : Ω, K w}
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} :
    IsContinuousRelayFusionFrame eK W V Λ α μ κ ↔
      ∃ A B, IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B := by rfl

/-- Tight `A`-continuous relay fusion frame. -/
def IsTightContinuousRelayFusionFrameWithBound (eK : ℕ → ∀ w : Ω, K w)
    (W : Ω → ClosedSubmodule ℂ H) (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w))
    (Λ : ∀ w : Ω, H →L[ℂ] K w) (α : Ω → Ω₁ → ℝ) (μ : Measure Ω) (κ : Kernel Ω Ω₁)
    (A : ℝ) : Prop :=
  IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A A

@[simp, grind =]
theorem isTightContinuousRelayFusionFrameWithBound_iff {eK : ℕ → ∀ w : Ω, K w}
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {A : ℝ} :
    IsTightContinuousRelayFusionFrameWithBound eK W V Λ α μ κ A ↔
      IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A A := by rfl

/-- Parseval (`1`-tight) continuous relay fusion frame. -/
def IsParsevalContinuousRelayFusionFrame (eK : ℕ → ∀ w : Ω, K w)
    (W : Ω → ClosedSubmodule ℂ H) (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w))
    (Λ : ∀ w : Ω, H →L[ℂ] K w) (α : Ω → Ω₁ → ℝ) (μ : Measure Ω) (κ : Kernel Ω Ω₁) : Prop :=
  IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ 1 1

@[simp, grind =]
theorem isParsevalContinuousRelayFusionFrame_iff {eK : ℕ → ∀ w : Ω, K w}
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} :
    IsParsevalContinuousRelayFusionFrame eK W V Λ α μ κ ↔
      IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ 1 1 := by rfl

section CanonicalAccessors

variable {eK : ℕ → ∀ w : Ω, K w} {W : Ω → ClosedSubmodule ℂ H}
  {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, H →L[ℂ] K w}
  {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} {A B : ℝ}

/-- Upgrade `IsContinuousRelayFusionBesselWithBound` to its generalized counterpart. -/
theorem IsContinuousRelayFusionBesselWithBound.toGen
    (h : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    IsGenContinuousRelayFusionBesselWithBound eK W V (fun w _ ↦ Λ w) α μ κ B :=
  ⟨h.1, h.2.1, fun f ↦ isMeasurableSection_liftFiberSeq_comp_fst (h.2.2.1 f), h.2.2.2⟩

theorem IsContinuousRelayFusionBesselWithBound.sfinite
    (h : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) : SFinite μ := h.1

theorem IsContinuousRelayFusionBesselWithBound.isSFiniteKernel
    (h : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) : IsSFiniteKernel κ := h.2.1

theorem IsContinuousRelayFusionBesselWithBound.isMeasurableSection_apply
    (h : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (f : H) :
    IsMeasurableSection eK (fun w ↦ Λ w f) := h.2.2.1 f

theorem IsContinuousRelayFusionBesselWithBound.stronglyMeasurableSubspace
    (h : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    InnerProductSpace.StronglyMeasurableSubspace W := h.2.2.2.1

theorem IsContinuousRelayFusionBesselWithBound.stronglyMeasurableFiberSubspace
    (h : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    StronglyMeasurableFiberSubspace eK V := h.2.2.2.2.1

theorem IsContinuousRelayFusionBesselWithBound.measurable_weight
    (h : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    Measurable (Function.uncurry α) := h.2.2.2.2.2.1

theorem IsContinuousRelayFusionBesselWithBound.weight_pos
    (h : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (w : Ω) (v : Ω₁) :
    0 < α w v := h.2.2.2.2.2.2.1 w v

theorem IsContinuousRelayFusionBesselWithBound.nonneg
    (h : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) : 0 ≤ B :=
  h.2.2.2.2.2.2.2.1

theorem IsContinuousRelayFusionBesselWithBound.integrable
    (h : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (f : H) :
    Integrable (fun p : Ω × Ω₁ ↦
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) (μ ⊗ₘ κ) :=
  (h.2.2.2.2.2.2.2.2 f).1

theorem IsContinuousRelayFusionBesselWithBound.integral_le
    (h : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (f : H) :
    (∫ p : Ω × Ω₁,
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ≤
      B * ‖f‖ ^ 2 :=
  (h.2.2.2.2.2.2.2.2 f).2

/-- Monotonicity of Bessel bound `B` for `IsContinuousRelayFusionBesselWithBound`. -/
theorem IsContinuousRelayFusionBesselWithBound.mono
    (h : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) {B' : ℝ} (hBB' : B ≤ B') :
    IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B' :=
  ⟨h.sfinite, h.isSFiniteKernel, h.isMeasurableSection_apply, h.stronglyMeasurableSubspace,
    h.stronglyMeasurableFiberSubspace, h.measurable_weight, h.weight_pos, h.nonneg.trans hBB',
    fun f ↦ ⟨h.integrable f,
      (h.integral_le f).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg _))⟩⟩

/-- Every `(A, B)`-relay fusion frame is `B`-Bessel. -/
theorem IsContinuousRelayFusionFrameWithBounds.toBessel
    (h : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    (h.2.2.2.2.2.2.2.1.trans_le h.2.2.2.2.2.2.2.2.1).le,
    fun f ↦ ⟨(h.2.2.2.2.2.2.2.2.2 f).1, (h.2.2.2.2.2.2.2.2.2 f).2.2⟩⟩

/-- Upgrade `IsContinuousRelayFusionFrameWithBounds` to its generalized counterpart. -/
theorem IsContinuousRelayFusionFrameWithBounds.toGen
    (h : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    IsGenContinuousRelayFusionFrameWithBounds eK W V (fun w _ ↦ Λ w) α μ κ A B :=
  ⟨h.1, h.2.1, fun f ↦ isMeasurableSection_liftFiberSeq_comp_fst (h.2.2.1 f), h.2.2.2⟩

theorem IsContinuousRelayFusionFrameWithBounds.sfinite
    (h : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) : SFinite μ := h.1

theorem IsContinuousRelayFusionFrameWithBounds.isSFiniteKernel
    (h : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) : IsSFiniteKernel κ := h.2.1

theorem IsContinuousRelayFusionFrameWithBounds.isMeasurableSection_apply
    (h : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (f : H) :
    IsMeasurableSection eK (fun w ↦ Λ w f) := h.2.2.1 f

theorem IsContinuousRelayFusionFrameWithBounds.stronglyMeasurableSubspace
    (h : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    InnerProductSpace.StronglyMeasurableSubspace W := h.2.2.2.1

theorem IsContinuousRelayFusionFrameWithBounds.stronglyMeasurableFiberSubspace
    (h : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    StronglyMeasurableFiberSubspace eK V := h.2.2.2.2.1

theorem IsContinuousRelayFusionFrameWithBounds.measurable_weight
    (h : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    Measurable (Function.uncurry α) := h.2.2.2.2.2.1

theorem IsContinuousRelayFusionFrameWithBounds.weight_pos
    (h : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (w : Ω) (v : Ω₁) :
    0 < α w v := h.2.2.2.2.2.2.1 w v

theorem IsContinuousRelayFusionFrameWithBounds.lower_pos
    (h : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) : 0 < A :=
  h.2.2.2.2.2.2.2.1

theorem IsContinuousRelayFusionFrameWithBounds.le
    (h : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) : A ≤ B :=
  h.2.2.2.2.2.2.2.2.1

theorem IsContinuousRelayFusionFrameWithBounds.upper_pos
    (h : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) : 0 < B :=
  h.lower_pos.trans_le h.le

theorem IsContinuousRelayFusionFrameWithBounds.integrable
    (h : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (f : H) :
    Integrable (fun p : Ω × Ω₁ ↦
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) (μ ⊗ₘ κ) :=
  (h.2.2.2.2.2.2.2.2.2 f).1

theorem IsContinuousRelayFusionFrameWithBounds.lower_le
    (h : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (f : H) :
    A * ‖f‖ ^ 2 ≤ ∫ p : Ω × Ω₁,
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ) :=
  (h.2.2.2.2.2.2.2.2.2 f).2.1

theorem IsContinuousRelayFusionFrameWithBounds.le_upper
    (h : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (f : H) :
    (∫ p : Ω × Ω₁,
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ)) ≤
      B * ‖f‖ ^ 2 :=
  (h.2.2.2.2.2.2.2.2.2 f).2.2

theorem IsContinuousRelayFusionFrameWithBounds.isContinuousRelayFusionFrame
    (h : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    IsContinuousRelayFusionFrame eK W V Λ α μ κ := ⟨A, B, h⟩

/-- Widening bounds of `IsContinuousRelayFusionFrameWithBounds`. -/
theorem IsContinuousRelayFusionFrameWithBounds.mono
    (h : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B)
    {A' B' : ℝ} (hA' : 0 < A') (hAA' : A' ≤ A) (hBB' : B ≤ B') :
    IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A' B' :=
  ⟨h.sfinite, h.isSFiniteKernel, h.isMeasurableSection_apply, h.stronglyMeasurableSubspace,
    h.stronglyMeasurableFiberSubspace, h.measurable_weight, h.weight_pos, hA',
    hAA'.trans (h.le.trans hBB'),
    fun f ↦ ⟨h.integrable f,
      (mul_le_mul_of_nonneg_right hAA' (sq_nonneg _)).trans (h.lower_le f),
      (h.le_upper f).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg _))⟩⟩

end CanonicalAccessors

private lemma relay_integrable_compProd_iff {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} (μ : Measure Ω) (κ : Kernel Ω Ω₁)
    [SFinite μ] [IsSFiniteKernel κ]
    (hΛ : ∀ f : H, IsMeasurableSection eK (fun w ↦ Λ w f))
    (hW : InnerProductSpace.StronglyMeasurableSubspace W)
    (hV : StronglyMeasurableFiberSubspace eK V) (hα : Measurable (Function.uncurry α)) (f : H) :
    let g : Ω × Ω₁ → ℝ := fun p ↦ α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1))
      |>.starProjection (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2
    Integrable g (μ ⊗ₘ κ) ↔
      (∀ᵐ w ∂μ, Integrable (fun v ↦ g (w, v)) (κ w)) ∧
        Integrable (fun w ↦ ∫ v, g (w, v) ∂(κ w)) μ := by
  dsimp only
  let s : ∀ p : Ω × Ω₁, K p.1 := fun p ↦
    (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
      (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))
  have hs_meas : IsMeasurableSection (liftFiberSeq eK) s := by
    have hΛlift : ∀ x : H, IsMeasurableSection (liftFiberSeq eK) (fun p : Ω × Ω₁ ↦ Λ p.1 x) :=
      fun x ↦ isMeasurableSection_liftFiberSeq_comp_fst (hΛ x)
    have hW_sm : StronglyMeasurable
        (fun p : Ω × Ω₁ ↦ (W p.1 : Submodule ℂ H).starProjection f) :=
      (hW.stronglyMeasurable f).comp_measurable measurable_fst
    exact hV.isMeasurableSection_starProjection_lift heK
      (isMeasurableSection_liftFiberSeq_apply (Λ := fun w _ ↦ Λ w) hΛlift hW_sm)
  have hg_meas : Measurable (fun p : Ω × Ω₁ ↦ α p.1 p.2 ^ 2 * ‖s p‖ ^ 2) :=
    (hα.pow_const 2).mul
      (((isFundamentalMeasurableSeq_liftFiberSeq heK).measurable_norm hs_meas).pow_const 2)
  have hcomp := Measure.integrable_compProd_iff (μ := μ) (κ := κ)
    hg_meas.stronglyMeasurable.aestronglyMeasurable
  have hnorm_eq : (fun w ↦ ∫ v, ‖α w v ^ 2 * ‖s (w, v)‖ ^ 2‖ ∂(κ w)) =
      fun w ↦ ∫ v, α w v ^ 2 * ‖s (w, v)‖ ^ 2 ∂(κ w) := by
    ext w; refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    exact Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rwa [hnorm_eq] at hcomp

/-- Iterated-integral characterization of `IsContinuousRelayFusionBesselWithBound` via
`Measure.integral_compProd` and `Measure.integrable_compProd_iff`. -/
theorem isContinuousRelayFusionBesselWithBound_iff_iterated {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ} :
    IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B ↔
      SFinite μ ∧ IsSFiniteKernel κ ∧
      (∀ f : H, IsMeasurableSection eK (fun w ↦ Λ w f)) ∧
      InnerProductSpace.StronglyMeasurableSubspace W ∧
      StronglyMeasurableFiberSubspace eK V ∧
      Measurable (Function.uncurry α) ∧ (∀ w v, 0 < α w v) ∧ 0 ≤ B ∧
      ∀ f : H,
        let g : Ω × Ω₁ → ℝ := fun p ↦ α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1))
          |>.starProjection (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2
        (∀ᵐ w ∂μ, Integrable (fun v ↦ g (w, v)) (κ w)) ∧
        Integrable (fun w ↦ ∫ v, g (w, v) ∂(κ w)) μ ∧
        (∫ w, ∫ v, g (w, v) ∂(κ w) ∂μ) ≤ B * ‖f‖ ^ 2 := by
  rw [isContinuousRelayFusionBesselWithBound_iff]
  refine and_congr_right fun hμ ↦ and_congr_right fun hκ ↦
    and_congr_right fun hΛ ↦ and_congr_right fun hW ↦ and_congr_right fun hV ↦
    and_congr_right fun hα ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun f ↦ ?_
  dsimp only
  let _ : SFinite μ := hμ
  let _ : IsSFiniteKernel κ := hκ
  have hcomp := relay_integrable_compProd_iff heK μ κ hΛ hW hV hα f
  constructor
  · rintro ⟨hint, hle⟩
    exact ⟨(hcomp.mp hint).1, (hcomp.mp hint).2, by rwa [← Measure.integral_compProd hint]⟩
  · rintro ⟨h1, h2, hle⟩
    have hint := hcomp.mpr ⟨h1, h2⟩
    exact ⟨hint, by rwa [Measure.integral_compProd hint]⟩

/-- Iterated-integral characterization of `IsContinuousRelayFusionFrameWithBounds` via
`Measure.integral_compProd` and `Measure.integrable_compProd_iff`. -/
theorem isContinuousRelayFusionFrameWithBounds_iff_iterated {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {A B : ℝ} :
    IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B ↔
      SFinite μ ∧ IsSFiniteKernel κ ∧
      (∀ f : H, IsMeasurableSection eK (fun w ↦ Λ w f)) ∧
      InnerProductSpace.StronglyMeasurableSubspace W ∧
      StronglyMeasurableFiberSubspace eK V ∧
      Measurable (Function.uncurry α) ∧ (∀ w v, 0 < α w v) ∧ 0 < A ∧ A ≤ B ∧
      ∀ f : H,
        let g : Ω × Ω₁ → ℝ := fun p ↦ α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1))
          |>.starProjection (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2
        (∀ᵐ w ∂μ, Integrable (fun v ↦ g (w, v)) (κ w)) ∧
        Integrable (fun w ↦ ∫ v, g (w, v) ∂(κ w)) μ ∧
        A * ‖f‖ ^ 2 ≤ (∫ w, ∫ v, g (w, v) ∂(κ w) ∂μ) ∧
        (∫ w, ∫ v, g (w, v) ∂(κ w) ∂μ) ≤ B * ‖f‖ ^ 2 := by
  rw [isContinuousRelayFusionFrameWithBounds_iff]
  refine and_congr_right fun hμ ↦ and_congr_right fun hκ ↦
    and_congr_right fun hΛ ↦ and_congr_right fun hW ↦ and_congr_right fun hV ↦
    and_congr_right fun hα ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun f ↦ ?_
  dsimp only
  let _ : SFinite μ := hμ
  let _ : IsSFiniteKernel κ := hκ
  have hcomp := relay_integrable_compProd_iff heK μ κ hΛ hW hV hα f
  constructor
  · rintro ⟨hint, hlo, hup⟩
    exact ⟨(hcomp.mp hint).1, (hcomp.mp hint).2, by rwa [← Measure.integral_compProd hint],
      by rwa [← Measure.integral_compProd hint]⟩
  · rintro ⟨h1, h2, hlo, hup⟩
    have hint := hcomp.mpr ⟨h1, h2⟩
    exact ⟨hint, by rwa [Measure.integral_compProd hint], by rwa [Measure.integral_compProd hint]⟩

end RelayFusionPredicates

end Papers.arxiv_2212_14708
