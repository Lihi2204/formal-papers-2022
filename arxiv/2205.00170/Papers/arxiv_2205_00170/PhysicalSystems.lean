module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florio M. Ciaglia, Fabio Di Cosmo, Alberto
   Ibort, Giuseppe Marmo, "Quantum Tomography and Schwinger's Picture of Quantum Mechanics",
   arXiv:2205.00170 (v1), https://arxiv.org/abs/2205.00170, DOI:
   https://doi.org/10.1088/1751-8121/ac7591. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Dynamical Evolution Consistency and Physical Pictures of Mechanics

Formalization of Section 2 of Ciaglia, Di Cosmo, Ibort, and Marmo,
*Quantum Tomography and Schwinger's Picture of Quantum Mechanics* (`arXiv:2205.00170v1`),
under standard Lean axioms on top of Mathlib, `TauCeti`, and `PaperLib`:

1. **Dynamical evolution consistency**: two-parameter propagator consistency
   $U_{t_2, t_1} = U_{t_2, s} \circ U_{s, t_1}$, forward-time restriction, and specialization
   $U_{t, s} = V_{t - s}$ of a one-parameter group.
2. **Classical statistical picture and Koopman operators**: classical pushforward map
   $\mu(\nu, f)(E) = \nu(f^{-1}(E))$ on `ProbabilityMeasure ℝ` and $L^2(\mu)$ Koopman
   isometries and unitaries for measure-preserving flows.
3. **Schrödinger picture**: projective ray expectation values $e_\psi(A)$, dispersion identity,
   pure-state rank-one density operators $|\psi\rangle\langle\psi|$, Born probabilities, and
   unitary evolution propagators.
4. **Heisenberg picture**: unital $C^*$-algebra self-adjoint observables, Jordan product closure
   $a \circ b = \frac{1}{2}(ab + ba)$, explicit Pauli non-closure witness for associative
   multiplication, and inner automorphism evolution $a \mapsto u a u^*$.

## Main declarations

- `Papers.«arxiv-2205.00170».IsEvolutionPropagator`,
  `Papers.«arxiv-2205.00170».IsForwardPropagator`,
  `Papers.«arxiv-2205.00170».IsOneParamEvolution`,
  `Papers.«arxiv-2205.00170».timeDiffPropagator`,
  `Papers.«arxiv-2205.00170».IsOneParamEvolution.isEvolutionPropagator_timeDiff`
- `Papers.«arxiv-2205.00170».classicalStatMap`, `Papers.«arxiv-2205.00170».koopmanOp`,
  `Papers.«arxiv-2205.00170».koopmanCLM`, `Papers.«arxiv-2205.00170».koopmanFlowUnitary`
- `Papers.«arxiv-2205.00170».rayExpectation`,
  `Papers.«arxiv-2205.00170».schrodinger_dispersion_eq`,
  `Papers.«arxiv-2205.00170».pureStateDensity`,
  `Papers.«arxiv-2205.00170».pureState_bornPMF_apply_toReal`,
  `Papers.«arxiv-2205.00170».unitary_schrodinger_evolution`
- `Papers.«arxiv-2205.00170».jordanProd`, `Papers.«arxiv-2205.00170».isSelfAdjoint_jordanProd`,
  `Papers.«arxiv-2205.00170».not_isSelfAdjoint_complexPauliX_mul_complexPauliZ`,
  `Papers.«arxiv-2205.00170».innerAut`, `Papers.«arxiv-2205.00170».innerAut_propagator`

## Source correspondence

- `Tomography_koopman_revision_submitted.tex`:
  Section 2 (*Mathematical description of physical systems*, lines 118–147).

-/

public section

namespace Papers.arxiv_2205_00170

open scoped InnerProductSpace ComplexConjugate ComplexOrder ENNReal

/-! ### Section 2: Dynamical Evolution Consistency & Physical Pictures -/

section EvolutionConsistency

/-- Two-parameter dynamical evolution consistency: `U t t = id` and
`U t₂ t₁ = U t₂ s ∘ U s t₁`. -/
def IsEvolutionPropagator {X : Type*} (U : ℝ → ℝ → X → X) : Prop :=
  (∀ t : ℝ, U t t = id) ∧ ∀ t₂ s t₁ : ℝ, U t₂ t₁ = U t₂ s ∘ U s t₁

/-- Definitional unfolding of `IsEvolutionPropagator`. -/
lemma isEvolutionPropagator_def {X : Type*} (U : ℝ → ℝ → X → X) :
    IsEvolutionPropagator U ↔
      (∀ t : ℝ, U t t = id) ∧ ∀ t₂ s t₁ : ℝ, U t₂ t₁ = U t₂ s ∘ U s t₁ := Iff.rfl

/-- Unfolding characterization of `IsEvolutionPropagator`. -/
@[simp, grind =]
lemma isEvolutionPropagator_iff {X : Type*} (U : ℝ → ℝ → X → X) :
    IsEvolutionPropagator U ↔
      (∀ t : ℝ, U t t = id) ∧ ∀ t₂ s t₁ : ℝ, U t₂ t₁ = U t₂ s ∘ U s t₁ := Iff.rfl

/-- Pointwise evaluation of `IsEvolutionPropagator`. -/
lemma IsEvolutionPropagator.comp_apply {X : Type*} {U : ℝ → ℝ → X → X}
    (hU : IsEvolutionPropagator U) (t₂ s t₁ : ℝ) (x : X) :
    U t₂ t₁ x = U t₂ s (U s t₁ x) := congrArg (fun f ↦ f x) (hU.2 t₂ s t₁)

/-- Forward-time propagator consistency on `ℝ₊ = {t : ℝ | 0 ≤ t}`. -/
def IsForwardPropagator {X : Type*} (U : ℝ → ℝ → X → X) : Prop :=
  (∀ t : ℝ, 0 ≤ t → U t t = id) ∧
    ∀ t₂ s t₁ : ℝ, 0 ≤ t₁ → t₁ ≤ s → s ≤ t₂ → U t₂ t₁ = U t₂ s ∘ U s t₁

/-- Any consistent propagator restricts to a forward propagator on `ℝ₊`. -/
lemma IsEvolutionPropagator.isForwardPropagator {X : Type*} {U : ℝ → ℝ → X → X}
    (hU : IsEvolutionPropagator U) : IsForwardPropagator U :=
  ⟨fun t _ ↦ hU.1 t, fun t₂ s t₁ _ _ _ ↦ hU.2 t₂ s t₁⟩

/-- A one-parameter group `V : ℝ → X → X` satisfies `V 0 = id` and `V (t + s) = V t ∘ V s`. -/
def IsOneParamEvolution {X : Type*} (V : ℝ → X → X) : Prop :=
  V 0 = id ∧ ∀ t s : ℝ, V (t + s) = V t ∘ V s

/-- Definitional unfolding of `IsOneParamEvolution`. -/
lemma isOneParamEvolution_def {X : Type*} (V : ℝ → X → X) :
    IsOneParamEvolution V ↔ V 0 = id ∧ ∀ t s : ℝ, V (t + s) = V t ∘ V s := Iff.rfl

/-- Unfolding characterization of `IsOneParamEvolution`. -/
@[simp, grind =]
lemma isOneParamEvolution_iff {X : Type*} (V : ℝ → X → X) :
    IsOneParamEvolution V ↔ V 0 = id ∧ ∀ t s : ℝ, V (t + s) = V t ∘ V s := Iff.rfl

/-- Two-parameter time-difference propagator `(t, s) ↦ V (t - s)`. -/
def timeDiffPropagator {X : Type*} (V : ℝ → X → X) (t s : ℝ) : X → X := V (t - s)

/-- Definitional unfolding of `timeDiffPropagator`. -/
lemma timeDiffPropagator_def {X : Type*} (V : ℝ → X → X) :
    timeDiffPropagator V = fun t s ↦ V (t - s) := by rfl

/-- Pointwise evaluation of `timeDiffPropagator`. -/
@[simp, grind =]
lemma timeDiffPropagator_apply {X : Type*} (V : ℝ → X → X) (t s : ℝ) (x : X) :
    timeDiffPropagator V t s x = V (t - s) x := by rfl

/-- Specialization of a one-parameter group `V` to `timeDiffPropagator V` yields a consistent
two-parameter propagator. -/
theorem IsOneParamEvolution.isEvolutionPropagator_timeDiff {X : Type*} {V : ℝ → X → X}
    (hV : IsOneParamEvolution V) : IsEvolutionPropagator (timeDiffPropagator V) := by
  refine ⟨fun t ↦ ?_, fun t₂ s t₁ ↦ ?_⟩
  · simp [timeDiffPropagator, sub_self, hV.1]
  · simp only [timeDiffPropagator]; rw [show t₂ - t₁ = (t₂ - s) + (s - t₁) by ring, hV.2]

end EvolutionConsistency

section ClassicalAndKoopman

open MeasureTheory

/-- Classical mechanics statistical pushforward map `ν.map f` on `ℝ`. -/
noncomputable def classicalStatMap {M : Type*} [MeasurableSpace M]
    (ν : ProbabilityMeasure M) (f : M → ℝ) : ProbabilityMeasure ℝ := ν.map f

/-- Definitional unfolding of `classicalStatMap`. -/
lemma classicalStatMap_def {M : Type*} [MeasurableSpace M]
    (ν : ProbabilityMeasure M) (f : M → ℝ) : classicalStatMap ν f = ν.map f := by rfl

/-- Underlying measure coercion of `classicalStatMap`. -/
@[simp, grind =]
lemma classicalStatMap_coe {M : Type*} [MeasurableSpace M]
    (ν : ProbabilityMeasure M) (f : M → ℝ) :
    ((classicalStatMap ν f : ProbabilityMeasure ℝ) : Measure ℝ) = (ν : Measure M).map f :=
  ProbabilityMeasure.toMeasure_map ν

/-- For any measurable set `E ⊆ ℝ` and `hf : AEMeasurable f ν`,
`classicalStatMap ν f E = ν (f ⁻¹' E)`. -/
theorem classicalStatMap_apply {M : Type*} [MeasurableSpace M]
    (ν : ProbabilityMeasure M) {f : M → ℝ} (hf : AEMeasurable f ν)
    {E : Set ℝ} (hE : MeasurableSet E) :
    classicalStatMap ν f E = ν (f ⁻¹' E) := ProbabilityMeasure.map_apply ν hf hE

/-- Pushforward composition law for classical statistical states under a measurable map. -/
theorem classicalStatMap_comp {M N : Type*} [MeasurableSpace M] [MeasurableSpace N]
    (ν : ProbabilityMeasure M) {φ : M → N} (hφ : Measurable φ) {f : N → ℝ} (hf : Measurable f) :
    classicalStatMap (ν.map φ) f = classicalStatMap ν (f ∘ φ) := by
  apply ProbabilityMeasure.eq_of_forall_apply_eq; intro E hE
  rw [classicalStatMap_apply (ν.map φ) hf.aemeasurable hE,
    ProbabilityMeasure.map_apply ν hφ.aemeasurable (hE.preimage hf),
    classicalStatMap_apply ν (hf.comp hφ).aemeasurable hE]; rfl

/-- The Koopman operator on `Lp ℂ 2 μ` induced by a measure-preserving map `φ : M → M`. -/
noncomputable def koopmanOp {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (φ : M → M) (hφ : MeasurePreserving φ μ μ) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ φ hφ

/-- Definitional unfolding of `koopmanOp`. -/
lemma koopmanOp_def {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (φ : M → M) (hφ : MeasurePreserving φ μ μ) :
    koopmanOp φ hφ = Lp.compMeasurePreservingₗᵢ ℂ φ hφ := by rfl

/-- Evaluation of `koopmanOp` via `Lp.compMeasurePreserving`. -/
@[simp, grind =]
lemma koopmanOp_apply {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (φ : M → M) (hφ : MeasurePreserving φ μ μ) (ψ : Lp ℂ 2 μ) :
    koopmanOp φ hφ ψ = Lp.compMeasurePreserving φ hφ ψ := by rfl

/-- Almost-everywhere pointwise action `(koopmanOp φ hφ ψ) y = ψ (φ y)`. -/
theorem coeFn_koopmanOp {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (φ : M → M) (hφ : MeasurePreserving φ μ μ) (ψ : Lp ℂ 2 μ) :
    ⇑(koopmanOp φ hφ ψ) =ᵐ[μ] ⇑ψ ∘ φ := Lp.coeFn_compMeasurePreserving ψ hφ

/-- Norm preservation `‖koopmanOp φ hφ ψ‖ = ‖ψ‖` for the $L^2(\mu)$ Koopman operator. -/
theorem norm_koopmanOp_apply {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (φ : M → M) (hφ : MeasurePreserving φ μ μ) (ψ : Lp ℂ 2 μ) :
    ‖koopmanOp φ hφ ψ‖ = ‖ψ‖ := (koopmanOp φ hφ).norm_map ψ

/-- Inner-product preservation `⟪koopmanOp φ hφ ψ₁, koopmanOp φ hφ ψ₂⟫_ℂ = ⟪ψ₁, ψ₂⟫_ℂ`. -/
theorem inner_koopmanOp_map_map {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (φ : M → M) (hφ : MeasurePreserving φ μ μ) (ψ₁ ψ₂ : Lp ℂ 2 μ) :
    ⟪koopmanOp φ hφ ψ₁, koopmanOp φ hφ ψ₂⟫_ℂ = ⟪ψ₁, ψ₂⟫_ℂ :=
  (koopmanOp φ hφ).inner_map_map ψ₁ ψ₂

/-- The Koopman operator on `Lp ℂ 2 μ` bundled as a continuous `ℂ`-linear operator. -/
noncomputable def koopmanCLM {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (φ : M → M) (hφ : MeasurePreserving φ μ μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (koopmanOp φ hφ).toContinuousLinearMap

/-- Evaluation of `koopmanCLM` agrees with `koopmanOp`. -/
@[simp, grind =]
lemma koopmanCLM_apply {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (φ : M → M) (hφ : MeasurePreserving φ μ μ) (ψ : Lp ℂ 2 μ) :
    koopmanCLM φ hφ ψ = koopmanOp φ hφ ψ := by rfl

/-- Contravariant composition law `koopmanCLM (φ₁ ∘ φ₂) = koopmanCLM φ₂ ∘L koopmanCLM φ₁`. -/
theorem koopmanCLM_comp {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {φ₁ φ₂ : M → M} (hφ₁ : MeasurePreserving φ₁ μ μ) (hφ₂ : MeasurePreserving φ₂ μ μ) :
    koopmanCLM (φ₁ ∘ φ₂) (hφ₁.comp hφ₂) = (koopmanCLM φ₂ hφ₂).comp (koopmanCLM φ₁ hφ₁) := by
  ext1 ψ; simp only [ContinuousLinearMap.comp_apply, koopmanCLM_apply, koopmanOp_apply]
  exact Lp.compMeasurePreserving_comp_apply ψ hφ₁ hφ₂

/-- Unitary Koopman operator `Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ` for a measure-preserving flow. -/
noncomputable def koopmanFlowUnitary {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (φ : ℝ → M → M) (h0 : φ 0 = id) (hadd : ∀ t s : ℝ, φ (t + s) = φ t ∘ φ s)
    (hmp : ∀ t : ℝ, MeasurePreserving (φ t) μ μ) (t : ℝ) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (hmp t) (hmp (-t))
    (Filter.Eventually.of_forall fun x ↦ by
      change (φ t ∘ φ (-t)) x = x; rw [← hadd t (-t), add_neg_cancel, h0, id_eq])

/-- Application of `koopmanFlowUnitary` reduces to `koopmanOp`. -/
@[simp, grind =]
lemma koopmanFlowUnitary_apply {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (φ : ℝ → M → M) (h0 : φ 0 = id) (hadd : ∀ t s : ℝ, φ (t + s) = φ t ∘ φ s)
    (hmp : ∀ t : ℝ, MeasurePreserving (φ t) μ μ) (t : ℝ) (ψ : Lp ℂ 2 μ) :
    koopmanFlowUnitary φ h0 hadd hmp t ψ = koopmanOp (φ t) (hmp t) ψ :=
  Lp.compMeasurePreservingₗᵢEquiv_apply ℂ (hmp t) (hmp (-t)) _ ψ

/-- At `t = 0`, `koopmanFlowUnitary` is the identity equivalence. -/
theorem koopmanFlowUnitary_zero {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (φ : ℝ → M → M) (h0 : φ 0 = id) (hadd : ∀ t s : ℝ, φ (t + s) = φ t ∘ φ s)
    (hmp : ∀ t : ℝ, MeasurePreserving (φ t) μ μ) :
    koopmanFlowUnitary φ h0 hadd hmp 0 = 1 := by
  ext1 ψ; simp only [koopmanFlowUnitary_apply, LinearIsometryEquiv.coe_one, id_eq]; apply Lp.ext
  filter_upwards [coeFn_koopmanOp (φ 0) (hmp 0) ψ] with y hy
  rw [hy, Function.comp_apply, h0, id_eq]

/-- One-parameter group law for `koopmanFlowUnitary` on `Lp ℂ 2 μ`. -/
theorem koopmanFlowUnitary_add {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (φ : ℝ → M → M) (h0 : φ 0 = id) (hadd : ∀ t s : ℝ, φ (t + s) = φ t ∘ φ s)
    (hmp : ∀ t : ℝ, MeasurePreserving (φ t) μ μ) (t s : ℝ) :
    koopmanFlowUnitary φ h0 hadd hmp (t + s) =
      koopmanFlowUnitary φ h0 hadd hmp t * koopmanFlowUnitary φ h0 hadd hmp s := by
  ext1 ψ; simp only [koopmanFlowUnitary_apply, LinearIsometryEquiv.coe_mul, Function.comp_apply]
  rw [← koopmanCLM_apply (φ (t + s)), ← koopmanCLM_apply (φ t), ← koopmanCLM_apply (φ s),
    ← ContinuousLinearMap.comp_apply, ← koopmanCLM_comp (hmp s) (hmp t),
    koopmanCLM_apply, koopmanCLM_apply]
  apply Lp.ext
  filter_upwards [coeFn_koopmanOp (φ (t + s)) (hmp (t + s)) ψ,
    coeFn_koopmanOp (φ s ∘ φ t) ((hmp s).comp (hmp t)) ψ] with y hy1 hy2
  rw [hy1, hy2, Function.comp_apply, Function.comp_apply, ← hadd s t, add_comm s t]

/-- Every operator in the Koopman flow lies in `unitary (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)`. -/
theorem koopmanFlowUnitary_mem_unitary {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (φ : ℝ → M → M) (h0 : φ 0 = id) (hadd : ∀ t s : ℝ, φ (t + s) = φ t ∘ φ s)
    (hmp : ∀ t : ℝ, MeasurePreserving (φ t) μ μ) (t : ℝ) :
    (koopmanFlowUnitary φ h0 hadd hmp t : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ∈
      unitary (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  (Unitary.linearIsometryEquiv.symm (koopmanFlowUnitary φ h0 hadd hmp t)).property

/-- The time-difference Koopman flow satisfies two-parameter evolution consistency. -/
theorem koopmanFlowUnitary_isEvolutionPropagator {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (φ : ℝ → M → M) (h0 : φ 0 = id) (hadd : ∀ t s : ℝ, φ (t + s) = φ t ∘ φ s)
    (hmp : ∀ t : ℝ, MeasurePreserving (φ t) μ μ) :
    IsEvolutionPropagator (timeDiffPropagator fun t ↦ ⇑(koopmanFlowUnitary φ h0 hadd hmp t)) :=
  IsOneParamEvolution.isEvolutionPropagator_timeDiff
    ⟨by ext ψ; simp [koopmanFlowUnitary_zero], fun t s ↦ by ext ψ; simp [koopmanFlowUnitary_add]⟩

end ClassicalAndKoopman

section SchrodingerPicture

/-- Ray expectation value $e_\psi(A) = \frac{\mathrm{Re}\langle \psi, A\psi \rangle}{\|\psi\|^2}$
of `A : H →ₗ[ℂ] H` on `ψ : H` (guarded to `0` at `ψ = 0`). -/
noncomputable def rayExpectation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ[ℂ] H) (ψ : H) : ℝ := by
  classical
  exact if ψ = 0 then 0 else QuantumInformation.expectationValue A ψ / ‖ψ‖ ^ 2

/-- Definitional unfolding of `rayExpectation`. -/
lemma rayExpectation_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ[ℂ] H) (ψ : H) :
    rayExpectation A ψ = by
      classical
      exact if ψ = 0 then 0 else QuantumInformation.expectationValue A ψ / ‖ψ‖ ^ 2 := by
  rfl

/-- Evaluation of `rayExpectation` on a nonzero vector `ψ ≠ 0`. -/
lemma rayExpectation_of_ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ[ℂ] H) {ψ : H} (hψ : ψ ≠ 0) :
    rayExpectation A ψ = QuantumInformation.expectationValue A ψ / ‖ψ‖ ^ 2 := by
  classical
  rw [rayExpectation_def]; split_ifs with h
  · exact absurd h hψ
  · rfl

/-- Projective ray invariance: rescaling `ψ` by `c ≠ 0` preserves `rayExpectation A ψ`. -/
theorem rayExpectation_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ[ℂ] H) {c : ℂ} (hc : c ≠ 0) (ψ : H) :
    rayExpectation A (c • ψ) = rayExpectation A ψ := by
  classical
  by_cases hψ : ψ = 0
  · subst hψ; simp [rayExpectation_def]
  · have hcψ : c • ψ ≠ 0 := smul_ne_zero hc hψ
    rw [rayExpectation_of_ne_zero A hcψ, rayExpectation_of_ne_zero A hψ,
      QuantumInformation.expectationValue_apply, QuantumInformation.expectationValue_apply,
      map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, RCLike.conj_mul,
      norm_smul, mul_pow]
    have hre : ((‖c‖ : ℂ) ^ 2 * ⟪ψ, A ψ⟫_ℂ).re = ‖c‖ ^ 2 * (⟪ψ, A ψ⟫_ℂ).re := by
      rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    change ((‖c‖ : ℂ) ^ 2 * ⟪ψ, A ψ⟫_ℂ).re / (‖c‖ ^ 2 * ‖ψ‖ ^ 2) =
      (⟪ψ, A ψ⟫_ℂ).re / ‖ψ‖ ^ 2
    rw [hre]
    have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
    field_simp [hc2]

/-- On a unit-norm state `ψ`, `rayExpectation A ψ` equals
`QuantumInformation.expectationValue`. -/
@[simp]
lemma rayExpectation_of_isNormalizedState {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →ₗ[ℂ] H) {ψ : H} (hψ : ‖ψ‖ = 1) :
    rayExpectation A ψ = QuantumInformation.expectationValue A ψ := by
  have hne : ψ ≠ 0 := norm_ne_zero_iff.mp (by rw [hψ]; exact one_ne_zero)
  rw [rayExpectation_of_ne_zero A hne, hψ, one_pow, div_one]

/-- Quantum dispersion identity in the Schrödinger picture. -/
theorem schrodinger_dispersion_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →ₗ[ℂ] H} {ψ : H} (hψ : QuantumInformation.IsNormalizedState ψ) (hA : A.IsSymmetric) :
    QuantumInformation.variance A ψ =
      QuantumInformation.expectationValue (A ∘ₗ A) ψ -
        (QuantumInformation.expectationValue A ψ) ^ 2 :=
  hψ.variance_eq_expectationValue_comp_self_sub_sq hA

/-- Pure-state rank-one operator `|ψ⟩⟨ψ|` on a complex Hilbert space. -/
noncomputable def pureStateDensity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ψ : H) : H →ₗ[ℂ] H :=
  (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H)

/-- Definitional unfolding of `pureStateDensity`. -/
lemma pureStateDensity_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ψ : H) :
    pureStateDensity ψ = (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) := by rfl

/-- Every normalized state `ψ` induces a density operator `pureStateDensity ψ`. -/
theorem isDensityOperator_pureStateDensity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {ψ : H}
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    QuantumInformation.IsDensityOperator (pureStateDensity ψ) :=
  QuantumInformation.isDensityOperator_rankOne hψ.norm_eq_one

/-- For `pureStateDensity ψ` and projective measurement `P`, outcome `u` has Born probability
`‖P u ψ‖ ^ 2`. -/
theorem pureState_bornPMF_apply_toReal {H U : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {ψ : H}
    (hψ : QuantumInformation.IsNormalizedState ψ) {P : U →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) (u : U) :
    ((isDensityOperator_pureStateDensity hψ).bornPMF hP u).toReal = ‖P u ψ‖ ^ 2 := by
  rw [QuantumInformation.toReal_bornPMF_apply, QuantumInformation.bornFinsupp_apply,
    pureStateDensity_def, LinearMap.trace_mul_comm,
    QuantumInformation.trace_mul_rankOne_self, hP.inner_apply_eq_norm_sq]; norm_cast

/-- Trace expectation value against `pureStateDensity ψ` coincides with
`QuantumInformation.expectationValue`. -/
theorem pureState_bornTraceLinear_eq_expectationValue {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (ψ : H) (A : H →ₗ[ℂ] H) :
    QuantumInformation.bornTraceLinear (pureStateDensity ψ) A =
      QuantumInformation.expectationValue A ψ := by
  rw [QuantumInformation.bornTraceLinear_apply, pureStateDensity_def, LinearMap.trace_mul_comm,
    QuantumInformation.trace_mul_rankOne_self, QuantumInformation.expectationValue_apply]

/-- Unitary Schrödinger evolution preserves normalized states and yields a consistent
propagator. -/
theorem unitary_schrodinger_evolution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (h0 : U 0 = 1) (hadd : ∀ t s : ℝ, U (t + s) = U t * U s) :
    (∀ (t : ℝ) {ψ : H}, QuantumInformation.IsNormalizedState ψ →
      QuantumInformation.IsNormalizedState (U t ψ)) ∧
      IsEvolutionPropagator (timeDiffPropagator fun t ↦ ⇑(U t)) :=
  ⟨fun t _ hψ ↦ hψ.map_linearIsometryEquiv (U t),
    IsOneParamEvolution.isEvolutionPropagator_timeDiff
      ⟨by ext ψ; simp [h0], fun t s ↦ by ext ψ; simp [hadd]⟩⟩

end SchrodingerPicture

section HeisenbergPicture

/-- Jordan product $a \circ b = \frac{1}{2}(ab + ba)$ on a complex algebra `A`. -/
noncomputable def jordanProd {A : Type*} [Ring A] [Module ℂ A] (a b : A) : A :=
  (1 / 2 : ℂ) • (a * b + b * a)

/-- Definitional unfolding of `jordanProd`. -/
lemma jordanProd_def {A : Type*} [Ring A] [Module ℂ A] (a b : A) :
    jordanProd a b = (1 / 2 : ℂ) • (a * b + b * a) := by rfl

/-- Evaluation lemma for `jordanProd`. -/
@[simp, grind =]
lemma jordanProd_apply {A : Type*} [Ring A] [Module ℂ A] (a b : A) :
    jordanProd a b = (1 / 2 : ℂ) • (a * b + b * a) := by rfl

/-- Self-adjoint observables in a unital $C^*$-algebra are closed under real linear
combinations. -/
theorem isSelfAdjoint_real_linear {A : Type*} [CStarAlgebra A]
    {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) (r s : ℝ) :
    IsSelfAdjoint ((r : ℂ) • a + (s : ℂ) • b) := by
  rw [isSelfAdjoint_iff, star_add, star_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_ofReal, ha.star_eq, hb.star_eq]

/-- Self-adjoint observables in a unital $C^*$-algebra are closed under `jordanProd`. -/
theorem isSelfAdjoint_jordanProd {A : Type*} [CStarAlgebra A]
    {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    IsSelfAdjoint (jordanProd a b) := by
  rw [jordanProd_def, isSelfAdjoint_iff, star_smul, star_add, star_mul, star_mul,
    ha.star_eq, hb.star_eq, add_comm]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [Complex.star_def, map_div₀, map_one, Complex.conj_ofNat]
  rw [hhalf]

private noncomputable def complexPauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliXMat.map Complex.ofReal

private noncomputable def complexPauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliZMat.map Complex.ofReal

private theorem isSelfAdjoint_complexPauliX : IsSelfAdjoint complexPauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [complexPauliX]

private theorem isSelfAdjoint_complexPauliZ : IsSelfAdjoint complexPauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [complexPauliZ]

private theorem not_isSelfAdjoint_complexPauliX_mul_complexPauliZ :
    ¬ IsSelfAdjoint (complexPauliX * complexPauliZ) := by
  intro h; have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h.star_eq
  simp [complexPauliX, complexPauliZ, Matrix.mul_apply, Fin.sum_univ_two] at h01; norm_num at h01

/-- Concrete non-closure witness on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_selfAdjoint_mul_not_selfAdjoint :
    ∃ a b : Matrix (Fin 2) (Fin 2) ℂ,
      IsSelfAdjoint a ∧ IsSelfAdjoint b ∧ ¬ IsSelfAdjoint (a * b) :=
  ⟨complexPauliX, complexPauliZ, isSelfAdjoint_complexPauliX, isSelfAdjoint_complexPauliZ,
    not_isSelfAdjoint_complexPauliX_mul_complexPauliZ⟩

/-- Concrete non-closure witness in the unital $C^*$-algebra `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_cstar_selfAdjoint_mul_not_selfAdjoint :
    ∃ a b : CStarMatrix (Fin 2) (Fin 2) ℂ,
      IsSelfAdjoint a ∧ IsSelfAdjoint b ∧
        IsSelfAdjoint (jordanProd a b) ∧ ¬ IsSelfAdjoint (a * b) := by
  let a : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix complexPauliX
  let b : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix complexPauliZ
  have ha : IsSelfAdjoint a := by
    rw [isSelfAdjoint_iff]; ext i j; rw [CStarMatrix.star_apply]
    fin_cases i <;> fin_cases j <;> simp [a, complexPauliX]
  have hb : IsSelfAdjoint b := by
    rw [isSelfAdjoint_iff]; ext i j; rw [CStarMatrix.star_apply]
    fin_cases i <;> fin_cases j <;> simp [b, complexPauliZ]
  refine ⟨a, b, ha, hb, isSelfAdjoint_jordanProd ha hb, fun hab ↦ ?_⟩
  have h01 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hab.star_eq
  rw [CStarMatrix.star_apply] at h01
  simp [CStarMatrix.mul_apply, a, b, complexPauliX, complexPauliZ, Fin.sum_univ_two] at h01
  norm_num at h01

/-- Inner automorphism `innerAut u a := u * a * star u` induced by `u : unitary A`. -/
def innerAut {A : Type*} [Monoid A] [StarMul A] (u : unitary A) (a : A) : A :=
  (u : A) * a * star (u : A)

/-- Definitional unfolding of `innerAut`. -/
lemma innerAut_def {A : Type*} [Monoid A] [StarMul A] (u : unitary A) (a : A) :
    innerAut u a = (u : A) * a * star (u : A) := by rfl

/-- Evaluation lemma for `innerAut`. -/
@[simp, grind =]
lemma innerAut_apply {A : Type*} [Monoid A] [StarMul A] (u : unitary A) (a : A) :
    innerAut u a = (u : A) * a * star (u : A) := by rfl

/-- The identity unitary induces `innerAut 1 a = a`. -/
lemma innerAut_one {A : Type*} [Monoid A] [StarMul A] (a : A) :
    innerAut (1 : unitary A) a = a := by simp

/-- Multiplicativity `innerAut (u * v) a = innerAut u (innerAut v a)`. -/
theorem innerAut_mul {A : Type*} [Monoid A] [StarMul A] (u v : unitary A) (a : A) :
    innerAut (u * v) a = innerAut u (innerAut v a) := by
  simp only [innerAut_def, Submonoid.coe_mul, star_mul, mul_assoc]

/-- Inner automorphisms preserve self-adjoint observables. -/
theorem isSelfAdjoint_innerAut {A : Type*} [Monoid A] [StarMul A]
    (u : unitary A) {a : A} (ha : IsSelfAdjoint a) : IsSelfAdjoint (innerAut u a) := by
  rw [innerAut_def, isSelfAdjoint_iff, star_mul, star_mul, star_star, ha.star_eq, mul_assoc]

/-- Two-parameter evolution composition law for inner automorphisms. -/
theorem innerAut_propagator {A : Type*} [CStarAlgebra A]
    {U : ℝ → ℝ → unitary A} (hU : ∀ t₂ s t₁ : ℝ, U t₂ t₁ = U t₂ s * U s t₁)
    (t₂ s t₁ : ℝ) (a : A) :
    innerAut (U t₂ t₁) a = innerAut (U t₂ s) (innerAut (U s t₁) a) := by
  rw [hU t₂ s t₁, innerAut_mul]

/-- A one-parameter unitary group `U : ℝ → unitary A` induces a consistent two-parameter
Heisenberg propagator `(t, s) ↦ innerAut (U (t - s))`. -/
theorem innerAut_isEvolutionPropagator {A : Type*} [CStarAlgebra A]
    {U : ℝ → unitary A} (h0 : U 0 = 1) (hadd : ∀ t s : ℝ, U (t + s) = U t * U s) :
    IsEvolutionPropagator (timeDiffPropagator fun t ↦ innerAut (U t)) :=
  IsOneParamEvolution.isEvolutionPropagator_timeDiff
    ⟨by ext a; simp [h0], fun t s ↦ by
      ext a; dsimp only [Function.comp_apply]; rw [hadd, innerAut_mul]⟩

end HeisenbergPicture

attribute [nolint defsWithUnderscore] IsEvolutionPropagator IsForwardPropagator IsOneParamEvolution
  classicalStatMap innerAut jordanProd koopmanCLM koopmanFlowUnitary koopmanOp
  pureStateDensity rayExpectation timeDiffPropagator

end Papers.arxiv_2205_00170
