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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2212_14708.Defs

/-!
# Analysis, Synthesis, and Frame Operators for Continuous Relay Fusion Frames

Canonical bounded linear analysis, synthesis, and frame operators (`T_R`, `T_R^*`, `S_R`) and
their generalized `v`-dependent counterparts from `main.tex`
(`arXiv:2212.14708v1`):

* Fiberwise analysis section `genRelaySection`, measurability, and square-integrability for any
  `B`-Bessel continuous relay fusion family.
* Bounded linear analysis operator `genRelayAnalysisCLM` / `relayAnalysisCLM`, adjoint synthesis
  operator `genRelaySynthesisCLM` / `relaySynthesisCLM`, and frame operator
  `genRelayFrameCLM` / `relayFrameCLM` with exact norms, self-adjointness, positivity, and
  quadratic-form identities.

## Source correspondence

From `main.tex`:

* Section 2, Definition 2.4 (`main.tex:133-139`): `relayAnalysisCLM`, `relaySynthesisCLM`.
* Section 2, Definition 2.7 (`main.tex:187-192`): `relayFrameCLM`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal ComplexConjugate
open scoped Papers.arxiv_2212_14708

namespace Papers.arxiv_2212_14708

section RelayOperators

variable {H Ω Ω₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace Ω] [MeasurableSpace Ω₁] {K : Ω → Type*}
  [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace ℂ (K w)] [∀ w, CompleteSpace (K w)]

/-- Fiberwise analysis section `p ↦ α_{w,v} P_{V_{w,v}} Λ_{w,v} π_{W_w} f` in `V p.1 p.2`. -/
def genRelaySection (W : Ω → ClosedSubmodule ℂ H) (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w))
    (Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w) (α : Ω → Ω₁ → ℝ) (f : H) (p : Ω × Ω₁) :
    (V p.1 p.2 : Submodule ℂ (K p.1)) :=
  (α p.1 p.2 : ℂ) • ⟨(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
    (Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f)),
    Submodule.starProjection_apply_mem _ _⟩

omit [MeasurableSpace Ω] [MeasurableSpace Ω₁] in
@[simp, grind =]
theorem coe_genRelaySection (W : Ω → ClosedSubmodule ℂ H)
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) (Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w)
    (α : Ω → Ω₁ → ℝ) (f : H) (p : Ω × Ω₁) :
    ((genRelaySection W V Λ α f p : (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1) =
      (α p.1 p.2 : ℂ) • (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f)) := by rfl

/-- Measurability of `genRelaySection` whenever `(Λ, W, V, α)` satisfies measurability. -/
theorem isMeasurableSection_genRelaySection {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {W : Ω → ClosedSubmodule ℂ H}
    {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w}
    {α : Ω → Ω₁ → ℝ}
    (hΛ : ∀ g : H, IsMeasurableSection (liftFiberSeq eK) (fun p : Ω × Ω₁ ↦ Λ p.1 p.2 g))
    (hW : InnerProductSpace.StronglyMeasurableSubspace W)
    (hV : StronglyMeasurableFiberSubspace eK V) (hα : Measurable (Function.uncurry α)) (f : H) :
    IsMeasurableSection (fiberSubspaceSeq eK V) (genRelaySection W V Λ α f) := by
  rw [isMeasurableSection_fiberSubspaceSeq_iff heK hV]
  have hW_sm : StronglyMeasurable (fun p : Ω × Ω₁ ↦ (W p.1 : Submodule ℂ H).starProjection f) :=
    (hW.stronglyMeasurable f).comp_measurable measurable_fst
  have hproj : IsMeasurableSection (liftFiberSeq eK)
      (fun p : Ω × Ω₁ ↦ (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))) :=
    hV.isMeasurableSection_starProjection_lift heK (isMeasurableSection_liftFiberSeq_apply hΛ hW_sm)
  exact hproj.smul (Complex.continuous_ofReal.measurable.comp hα)

/-- Square-integrability of `genRelaySection` for a generalized `B`-Bessel relay fusion family. -/
theorem IsGenContinuousRelayFusionBesselWithBound.isSquareIntegrableSection
    {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (f : H) :
    IsSquareIntegrableSection (fiberSubspaceSeq eK V) (μ ⊗ₘ κ) (genRelaySection W V Λ α f) := by
  refine ⟨isMeasurableSection_genRelaySection heK hR.isMeasurableSection_apply
    hR.stronglyMeasurableSubspace hR.stronglyMeasurableFiberSubspace hR.measurable_weight f, ?_⟩
  have hnorm_eq : (fun p : Ω × Ω₁ ↦ ‖genRelaySection W V Λ α f p‖ ^ 2) =
      fun p : Ω × Ω₁ ↦ α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 := by
    ext p
    change ‖((genRelaySection W V Λ α f p : (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1)‖ ^ 2 = _
    rw [coe_genRelaySection, norm_smul, Complex.norm_real, Real.norm_of_nonneg
      (hR.weight_pos p.1 p.2).le, mul_pow]
  rw [hnorm_eq]
  exact hR.integrable f

/-- Bounded linear analysis operator `T_R : H →L[ℂ] RelayL2Space` of a generalized `B`-Bessel
relay fusion family. -/
def genRelayAnalysisCLM {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    H →L[ℂ] RelayL2Space heK hR.stronglyMeasurableFiberSubspace μ κ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ DirectIntegralL2.mk
        (isFundamentalMeasurableSeq_fiberSubspaceSeq heK hR.stronglyMeasurableFiberSubspace)
        (μ ⊗ₘ κ) (genRelaySection W V Λ α f) (hR.isSquareIntegrableSection heK f)
      map_add' := fun f g ↦ Quotient.sound <| Eventually.of_forall fun p ↦ Subtype.ext <| by
        change ((genRelaySection W V Λ α (f + g) p : (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1) =
          ((genRelaySection W V Λ α f p : (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1) +
            ((genRelaySection W V Λ α g p : (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1)
        simp only [coe_genRelaySection, map_add, smul_add]
      map_smul' := fun c f ↦ Quotient.sound <| Eventually.of_forall fun p ↦ Subtype.ext <| by
        change ((genRelaySection W V Λ α (c • f) p : (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1) =
          c • ((genRelaySection W V Λ α f p : (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1)
        simp only [coe_genRelaySection, map_smul, smul_comm c] }
    (√B)
    fun f ↦ by
      have hsq : ‖DirectIntegralL2.mk
          (isFundamentalMeasurableSeq_fiberSubspaceSeq heK hR.stronglyMeasurableFiberSubspace)
          (μ ⊗ₘ κ) (genRelaySection W V Λ α f) (hR.isSquareIntegrableSection heK f)‖ ^ 2 ≤
          (√B * ‖f‖) ^ 2 := by
        rw [norm_mk, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), mul_pow,
          Real.sq_sqrt hR.nonneg]
        have hnorm_eq : (fun p : Ω × Ω₁ ↦ ‖genRelaySection W V Λ α f p‖ ^ 2) =
            fun p : Ω × Ω₁ ↦ α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
              (Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 := by
          ext p
          change ‖((genRelaySection W V Λ α f p : (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1)‖ ^ 2
            = _
          rw [coe_genRelaySection, norm_smul, Complex.norm_real, Real.norm_of_nonneg
            (hR.weight_pos p.1 p.2).le, mul_pow]
        rw [hnorm_eq]
        exact hR.integral_le f
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

@[simp, grind =]
theorem genRelayAnalysisCLM_apply {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (f : H) :
    genRelayAnalysisCLM heK hR f = DirectIntegralL2.mk
      (isFundamentalMeasurableSeq_fiberSubspaceSeq heK hR.stronglyMeasurableFiberSubspace)
      (μ ⊗ₘ κ) (genRelaySection W V Λ α f) (hR.isSquareIntegrableSection heK f) := by rfl

/-- Exact norm-squared formula for `genRelayAnalysisCLM heK hR f`. -/
theorem norm_genRelayAnalysisCLM_sq {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (f : H) :
    ‖genRelayAnalysisCLM heK hR f‖ ^ 2 = ∫ p : Ω × Ω₁,
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ) := by
  rw [genRelayAnalysisCLM_apply, norm_mk, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  change ‖((genRelaySection W V Λ α f p : (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1)‖ ^ 2 = _
  rw [coe_genRelaySection, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (hR.weight_pos p.1 p.2).le, mul_pow]

/-- Operator norm bound `‖genRelayAnalysisCLM heK hR‖ ≤ √B`. -/
theorem norm_genRelayAnalysisCLM_le {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    ‖genRelayAnalysisCLM heK hR‖ ≤ √B :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg B) _

/-- Bounded linear synthesis operator `T_R^* : RelayL2Space →L[ℂ] H`. -/
def genRelaySynthesisCLM {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    RelayL2Space heK hR.stronglyMeasurableFiberSubspace μ κ →L[ℂ] H :=
  (genRelayAnalysisCLM heK hR).adjoint

theorem genRelaySynthesisCLM_def {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    genRelaySynthesisCLM heK hR = (genRelayAnalysisCLM heK hR).adjoint := by rfl

/-- Operator norm bound `‖genRelaySynthesisCLM heK hR‖ ≤ √B`. -/
theorem norm_genRelaySynthesisCLM_le {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    ‖genRelaySynthesisCLM heK hR‖ ≤ √B := by
  rw [genRelaySynthesisCLM_def, LinearIsometryEquiv.norm_map]
  exact norm_genRelayAnalysisCLM_le heK hR

/-- Bounded linear frame operator `S_R := T_R^* ∘ T_R : H →L[ℂ] H`. -/
def genRelayFrameCLM {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) : H →L[ℂ] H :=
  (genRelaySynthesisCLM heK hR).comp (genRelayAnalysisCLM heK hR)

theorem genRelayFrameCLM_def {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    genRelayFrameCLM heK hR = (genRelaySynthesisCLM heK hR).comp (genRelayAnalysisCLM heK hR) := by
  rfl

theorem inner_genRelayFrameCLM_left {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (f g : H) :
    ⟪genRelayFrameCLM heK hR f, g⟫_ℂ =
      ⟪genRelayAnalysisCLM heK hR f, genRelayAnalysisCLM heK hR g⟫_ℂ :=
  (genRelayAnalysisCLM heK hR).adjoint_inner_left g (genRelayAnalysisCLM heK hR f)

/-- Quadratic form identity for the generalized continuous relay fusion frame operator `S_R`. -/
theorem re_inner_genRelayFrameCLM_self {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {W : Ω → ClosedSubmodule ℂ H}
    {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w}
    {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (f : H) :
    RCLike.re ⟪genRelayFrameCLM heK hR f, f⟫_ℂ = ∫ p : Ω × Ω₁,
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ) := by
  rw [inner_genRelayFrameCLM_left, inner_self_eq_norm_sq, norm_genRelayAnalysisCLM_sq]

/-- Self-adjointness of `genRelayFrameCLM`. -/
theorem isSelfAdjoint_genRelayFrameCLM {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {W : Ω → ClosedSubmodule ℂ H}
    {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w}
    {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    IsSelfAdjoint (genRelayFrameCLM heK hR) :=
  (ContinuousLinearMap.isPositive_adjoint_comp_self (genRelayAnalysisCLM heK hR)).isSelfAdjoint

/-- Positivity of `genRelayFrameCLM`. -/
theorem isPositive_genRelayFrameCLM {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    (genRelayFrameCLM heK hR).IsPositive :=
  ContinuousLinearMap.isPositive_adjoint_comp_self (genRelayAnalysisCLM heK hR)

/-- Operator norm bound `‖genRelayFrameCLM heK hR‖ ≤ B`. -/
theorem norm_genRelayFrameCLM_le {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, Ω₁ → H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsGenContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    ‖genRelayFrameCLM heK hR‖ ≤ B := by
  rw [genRelayFrameCLM_def, genRelaySynthesisCLM_def, ContinuousLinearMap.norm_adjoint_comp_self]
  exact (mul_le_mul (norm_genRelayAnalysisCLM_le heK hR) (norm_genRelayAnalysisCLM_le heK hR)
    (norm_nonneg _) (Real.sqrt_nonneg B)).trans_eq (Real.mul_self_sqrt hR.nonneg)

/-- Analysis operator `T_R : H →L[ℂ] RelayL2Space` of a `B`-Bessel continuous relay fusion
family `R = {W_w, V_{w,v}, Λ_w, α_{w,v}}`. -/
def relayAnalysisCLM {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    H →L[ℂ] RelayL2Space heK hR.stronglyMeasurableFiberSubspace μ κ :=
  genRelayAnalysisCLM heK hR.toGen

theorem relayAnalysisCLM_def {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    relayAnalysisCLM heK hR = genRelayAnalysisCLM heK hR.toGen := by rfl

/-- Synthesis operator `T_R^* : RelayL2Space →L[ℂ] H` of a `B`-Bessel continuous relay fusion
family. -/
def relaySynthesisCLM {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    RelayL2Space heK hR.stronglyMeasurableFiberSubspace μ κ →L[ℂ] H :=
  genRelaySynthesisCLM heK hR.toGen

theorem relaySynthesisCLM_def {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    relaySynthesisCLM heK hR = (relayAnalysisCLM heK hR).adjoint := by rfl

/-- Frame operator `S_R = T_R^* ∘ T_R : H →L[ℂ] H` of a `B`-Bessel continuous relay fusion
family. -/
def relayFrameCLM {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) : H →L[ℂ] H :=
  genRelayFrameCLM heK hR.toGen

theorem relayFrameCLM_def {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    relayFrameCLM heK hR = (relaySynthesisCLM heK hR).comp (relayAnalysisCLM heK hR) := by rfl

/-- Exact norm-squared formula for `relayAnalysisCLM heK hR f`. -/
theorem norm_relayAnalysisCLM_sq {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (f : H) :
    ‖relayAnalysisCLM heK hR f‖ ^ 2 = ∫ p : Ω × Ω₁,
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ) :=
  norm_genRelayAnalysisCLM_sq heK hR.toGen f

/-- Operator norm bound `‖relayAnalysisCLM heK hR‖ ≤ √B`. -/
theorem norm_relayAnalysisCLM_le {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    ‖relayAnalysisCLM heK hR‖ ≤ √B :=
  norm_genRelayAnalysisCLM_le heK hR.toGen

/-- Operator norm bound `‖relaySynthesisCLM heK hR‖ ≤ √B`. -/
theorem norm_relaySynthesisCLM_le {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    ‖relaySynthesisCLM heK hR‖ ≤ √B :=
  norm_genRelaySynthesisCLM_le heK hR.toGen

theorem inner_relayFrameCLM_left {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (f g : H) :
    ⟪relayFrameCLM heK hR f, g⟫_ℂ = ⟪relayAnalysisCLM heK hR f, relayAnalysisCLM heK hR g⟫_ℂ :=
  inner_genRelayFrameCLM_left heK hR.toGen f g

/-- Quadratic form identity `Re ⟪S_R f, f⟫` for the continuous relay fusion frame operator. -/
theorem re_inner_relayFrameCLM_self {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {W : Ω → ClosedSubmodule ℂ H}
    {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, H →L[ℂ] K w}
    {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) (f : H) :
    RCLike.re ⟪relayFrameCLM heK hR f, f⟫_ℂ = ∫ p : Ω × Ω₁,
      α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2 ∂(μ ⊗ₘ κ) :=
  re_inner_genRelayFrameCLM_self heK hR.toGen f

/-- Self-adjointness of `relayFrameCLM`. -/
theorem isSelfAdjoint_relayFrameCLM {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {W : Ω → ClosedSubmodule ℂ H}
    {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, H →L[ℂ] K w}
    {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    IsSelfAdjoint (relayFrameCLM heK hR) :=
  isSelfAdjoint_genRelayFrameCLM heK hR.toGen

/-- Positivity of `relayFrameCLM`. -/
theorem isPositive_relayFrameCLM {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    (relayFrameCLM heK hR).IsPositive :=
  isPositive_genRelayFrameCLM heK hR.toGen

/-- Operator norm bound `‖relayFrameCLM heK hR‖ ≤ B`. -/
theorem norm_relayFrameCLM_le {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {B : ℝ}
    (hR : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B) :
    ‖relayFrameCLM heK hR‖ ≤ B :=
  norm_genRelayFrameCLM_le heK hR.toGen

end RelayOperators

end Papers.arxiv_2212_14708
