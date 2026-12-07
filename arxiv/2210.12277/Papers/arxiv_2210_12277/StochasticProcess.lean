module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Jiang, Jason Xu, "The Stochastic
   Proximal Distance Algorithm", arXiv:2210.12277 (v4), https://arxiv.org/abs/2210.12277.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12277.Assumptions
public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Adapted

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ConditionalExpectation

/-!
# Stochastic Proximal Distance Process, Filtration, and Bias Witness (`arXiv:2210.12277v4`)

Stochastic iterate recursion, uniform i.i.d. index sampling, natural filtration, finite-range
measurability and integrability, conditional-expectation averaging identities, and the biased
implicit-gradient witness for *The Stochastic Proximal Distance Algorithm* (`arXiv:2210.12277v4`).

## Main declarations

* `Papers.«arxiv-2210.12277».spdIterate`: stochastic proximal distance iterate sequence
  `θ₀` at `k = 0` and `step (k + 1) (ξ (k + 1) ω) (θ_k ω)` at `k + 1` (`main.tex` Algorithm
  `\label{stoalgo}`, `\eqref{imp_update_1st}`).
* `Papers.«arxiv-2210.12277».IsUniformIIDSampling`,
  `Papers.«arxiv-2210.12277».integral_comp_uniform`: uniform i.i.d. index sampling on `Fin n` and
  single-step uniform expectation `∫ ω, φ (ξ k ω) ∂μ = n⁻¹ * ∑ i, φ i`.
* `Papers.«arxiv-2210.12277».naturalFiltration`,
  `Papers.«arxiv-2210.12277».stronglyMeasurable_spdIterate`,
  `Papers.«arxiv-2210.12277».stronglyAdapted_spdIterate`,
  `Papers.«arxiv-2210.12277».integrable_comp_spdIterate`,
  `Papers.«arxiv-2210.12277».integrable_comp_spdIterate_succ`: the natural filtration
  `ℱ_k = σ(ξ_0, ..., ξ_k)`, finite-range adaptedness of `spdIterate` without second-countability
  assumptions on `E`, and automatic `L¹` integrability of arbitrary functions of finite-range
  iterates.
* `Papers.«arxiv-2210.12277».indep_succ_naturalFiltration`,
  `Papers.«arxiv-2210.12277».condExp_comp_spdIterate_succ`,
  `Papers.«arxiv-2210.12277».integral_comp_spdIterate_succ`,
  `Papers.«arxiv-2210.12277».integral_mul_comp_spdIterate_succ`: independence of `ξ (k + 1)` from
  `naturalFiltration ξ k` and exact conditional/unconditional averaging formulas.
* `Papers.«arxiv-2210.12277».condExp_implicit_grad_eq`,
  `Papers.«arxiv-2210.12277».exists_biased_implicit_grad_witness`: conditional expectation of the
  stochastic implicit gradient `g (ξ_{k+1}) θ_{k+1}` and a genuine two-component quadratic witness
  showing `(1 / n) ∑_i ∇f_i(θ_k^i) ≠ ∇F(θ_k⁺)` (`main.tex:176-180`).

## Source correspondence

Read against `main.tex` (`arXiv:2210.12277v4`):

* `\label{imp_update_1st}` & Algorithm `\label{stoalgo}`: `spdIterate`, `IsUniformIIDSampling`,
  `integral_comp_uniform`.
* Lines 176–180: `naturalFiltration`, `condExp_implicit_grad_eq`,
  `exists_biased_implicit_grad_witness`.
* Lines 659, 703, 782, 813, 855, 911, 919: `stronglyMeasurable_spdIterate`,
  `stronglyAdapted_spdIterate`, `integrable_comp_spdIterate`, `integrable_comp_spdIterate_succ`,
  `indep_succ_naturalFiltration`, `condExp_comp_spdIterate_succ`, `integral_comp_spdIterate_succ`,
  `integral_mul_comp_spdIterate_succ`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2210_12277

/-! ### Stochastic iterate recursion and uniform i.i.d. index sampling -/

section IterateAndSampling

/-- Stochastic proximal distance iterate sequence (`main.tex` Algorithm `\label{stoalgo}` and
`\eqref{imp_update_1st}`): starts at deterministic `θ₀` at step `0` and updates via
`θ_{k+1}(ω) = step (k + 1) (ξ (k + 1) ω) (θ_k(ω))`. -/
def spdIterate {Ω E : Type*} {n : ℕ} (step : ℕ → Fin n → E → E) (θ₀ : E) (ξ : ℕ → Ω → Fin n) :
    ℕ → Ω → E
  | 0 => fun _ ↦ θ₀
  | k + 1 => fun ω ↦ step (k + 1) (ξ (k + 1) ω) (spdIterate step θ₀ ξ k ω)

/-- At `k = 0`, `spdIterate` is the constant map `fun _ ↦ θ₀`. -/
@[simp, grind =]
theorem spdIterate_zero {Ω E : Type*} {n : ℕ} (step : ℕ → Fin n → E → E) (θ₀ : E)
    (ξ : ℕ → Ω → Fin n) :
    spdIterate step θ₀ ξ 0 = fun _ ↦ θ₀ := (rfl)

/-- Evaluation of `spdIterate` at `k = 0` and sample `ω`. -/
@[simp, grind =]
theorem spdIterate_zero_apply {Ω E : Type*} {n : ℕ} (step : ℕ → Fin n → E → E) (θ₀ : E)
    (ξ : ℕ → Ω → Fin n) (ω : Ω) :
    spdIterate step θ₀ ξ 0 ω = θ₀ := (rfl)

/-- One-step recursion for `spdIterate` at `k + 1`. -/
@[simp, grind =]
theorem spdIterate_succ {Ω E : Type*} {n : ℕ} (step : ℕ → Fin n → E → E) (θ₀ : E)
    (ξ : ℕ → Ω → Fin n) (k : ℕ) :
    spdIterate step θ₀ ξ (k + 1) =
      fun ω ↦ step (k + 1) (ξ (k + 1) ω) (spdIterate step θ₀ ξ k ω) := (rfl)

/-- Pointwise one-step recursion for `spdIterate` at `k + 1` and sample `ω`. -/
theorem spdIterate_succ_apply {Ω E : Type*} {n : ℕ} (step : ℕ → Fin n → E → E) (θ₀ : E)
    (ξ : ℕ → Ω → Fin n) (k : ℕ) (ω : Ω) :
    spdIterate step θ₀ ξ (k + 1) ω =
      step (k + 1) (ξ (k + 1) ω) (spdIterate step θ₀ ξ k ω) := (rfl)

/-- Uniform independent and identically distributed index sampling on `Fin n` (`main.tex`
`\eqref{imp_update_1st}` and Algorithm `\label{stoalgo}` for single-sample updates `b = 1`). -/
def IsUniformIIDSampling {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (ξ : ℕ → Ω → Fin n) : Prop :=
  0 < n ∧ (∀ k : ℕ, Measurable (ξ k)) ∧
    (∀ (k : ℕ) (i : Fin n), μ {ω | ξ k ω = i} = (n : ℝ≥0∞)⁻¹) ∧
    ProbabilityTheory.iIndepFun ξ μ

/-- Definitional formula for `IsUniformIIDSampling`. -/
theorem isUniformIIDSampling_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (ξ : ℕ → Ω → Fin n) :
    IsUniformIIDSampling μ ξ =
      (0 < n ∧ (∀ k : ℕ, Measurable (ξ k)) ∧
        (∀ (k : ℕ) (i : Fin n), μ {ω | ξ k ω = i} = (n : ℝ≥0∞)⁻¹) ∧
        ProbabilityTheory.iIndepFun ξ μ) := (rfl)

/-- Characterization of `IsUniformIIDSampling`. -/
@[simp, grind =]
theorem isUniformIIDSampling_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {ξ : ℕ → Ω → Fin n} :
    IsUniformIIDSampling μ ξ ↔
      0 < n ∧ (∀ k : ℕ, Measurable (ξ k)) ∧
        (∀ (k : ℕ) (i : Fin n), μ {ω | ξ k ω = i} = (n : ℝ≥0∞)⁻¹) ∧
        ProbabilityTheory.iIndepFun ξ μ := (Iff.rfl)

/-- Positive sample count `0 < n` from `IsUniformIIDSampling`. -/
theorem IsUniformIIDSampling.pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {ξ : ℕ → Ω → Fin n} (h : IsUniformIIDSampling μ ξ) : 0 < n :=
  (isUniformIIDSampling_iff.mp h).1

/-- Measurability of `ξ k` from `IsUniformIIDSampling`. -/
theorem IsUniformIIDSampling.measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {ξ : ℕ → Ω → Fin n} (h : IsUniformIIDSampling μ ξ) (k : ℕ) : Measurable (ξ k) :=
  (isUniformIIDSampling_iff.mp h).2.1 k

/-- Uniform marginal probability `μ {ω | ξ k ω = i} = (n : ℝ≥0∞)⁻¹` from `IsUniformIIDSampling`. -/
theorem IsUniformIIDSampling.measure_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {ξ : ℕ → Ω → Fin n} (h : IsUniformIIDSampling μ ξ) (k : ℕ) (i : Fin n) :
    μ {ω | ξ k ω = i} = (n : ℝ≥0∞)⁻¹ :=
  (isUniformIIDSampling_iff.mp h).2.2.1 k i

/-- Real-valued uniform marginal probability `μ.real {ω | ξ k ω = i} = (n : ℝ)⁻¹` under
`IsUniformIIDSampling`. -/
theorem IsUniformIIDSampling.measureReal_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {ξ : ℕ → Ω → Fin n} (h : IsUniformIIDSampling μ ξ) (k : ℕ) (i : Fin n) :
    μ.real {ω | ξ k ω = i} = (n : ℝ)⁻¹ := by
  rw [Measure.real, h.measure_eq k i, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Mutual independence `iIndepFun ξ μ` from `IsUniformIIDSampling`. -/
theorem IsUniformIIDSampling.iIndepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {ξ : ℕ → Ω → Fin n} (h : IsUniformIIDSampling μ ξ) : ProbabilityTheory.iIndepFun ξ μ :=
  (isUniformIIDSampling_iff.mp h).2.2.2

/-- Measurability of the fiber `{ω | ξ k ω = i}` for a measurable `Fin n`-valued random variable. -/
private lemma measurableSet_fiber {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {X : Ω → Fin n}
    (hX : Measurable X) (i : Fin n) : MeasurableSet {ω | X ω = i} :=
  hX (measurableSet_singleton i)

/-- Pointwise indicator decomposition of `φ (X ω)` over the fibers `{ω | X ω = i}` for `Fin n`. -/
private lemma sum_indicator_fiber_eq {Ω E : Type*} [AddCommMonoid E] {n : ℕ} (X : Ω → Fin n)
    (φ : Fin n → E) (ω : Ω) :
    (∑ i : Fin n, Set.indicator {ω' | X ω' = i} (fun _ ↦ φ i) ω) = φ (X ω) := by
  have hterm : ∀ i : Fin n,
      Set.indicator {ω' | X ω' = i} (fun _ ↦ φ i) ω = if i = X ω then φ i else 0 := by
    intro i
    by_cases h : X ω = i
    · subst h
      simp
    · have h' : i ≠ X ω := fun heq ↦ h heq.symm
      simp [Set.indicator_of_notMem, h, h']
  simp_rw [hterm]
  simp

/-- Expectation of `φ (ξ k ω)` under `IsUniformIIDSampling`:
`∫ ω, φ (ξ k ω) ∂μ = (n : ℝ)⁻¹ * ∑ i : Fin n, φ i`. -/
theorem integral_comp_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ξ : ℕ → Ω → Fin n} (hξ : IsUniformIIDSampling μ ξ)
    (k : ℕ) (φ : Fin n → ℝ) :
    ∫ ω, φ (ξ k ω) ∂μ = (n : ℝ)⁻¹ * ∑ i : Fin n, φ i := by
  have hfun : (fun ω ↦ φ (ξ k ω)) =
      fun ω ↦ ∑ i : Fin n, Set.indicator {ω' | ξ k ω' = i} (fun _ ↦ φ i) ω := by
    ext ω
    exact (sum_indicator_fiber_eq (ξ k) φ ω).symm
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (Set.indicator {ω' | ξ k ω' = i} (fun _ ↦ φ i)) μ := by
    intro i _
    exact (integrable_const (φ i)).indicator (measurableSet_fiber (hξ.measurable k) i)
  rw [hfun, integral_finsetSum Finset.univ hint]
  have hterm : ∀ i : Fin n,
      ∫ ω, Set.indicator {ω' | ξ k ω' = i} (fun _ ↦ φ i) ω ∂μ = (n : ℝ)⁻¹ * φ i := by
    intro i
    rw [integral_indicator (measurableSet_fiber (hξ.measurable k) i), setIntegral_const,
      smul_eq_mul, hξ.measureReal_eq k i]
  simp_rw [hterm, ← Finset.mul_sum]

/-- Bochner expectation of `φ (ξ k ω)` in a Banach space under `IsUniformIIDSampling`:
`∫ ω, φ (ξ k ω) ∂μ = (n : ℝ)⁻¹ • ∑ i : Fin n, φ i`. -/
theorem integral_comp_uniform_smul {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n : ℕ} {ξ : ℕ → Ω → Fin n} (hξ : IsUniformIIDSampling μ ξ) (k : ℕ) (φ : Fin n → E) :
    ∫ ω, φ (ξ k ω) ∂μ = (n : ℝ)⁻¹ • ∑ i : Fin n, φ i := by
  have hfun : (fun ω ↦ φ (ξ k ω)) =
      fun ω ↦ ∑ i : Fin n, Set.indicator {ω' | ξ k ω' = i} (fun _ ↦ φ i) ω := by
    ext ω
    exact (sum_indicator_fiber_eq (ξ k) φ ω).symm
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (Set.indicator {ω' | ξ k ω' = i} (fun _ ↦ φ i)) μ := by
    intro i _
    exact (integrable_const (φ i)).indicator (measurableSet_fiber (hξ.measurable k) i)
  rw [hfun, integral_finsetSum Finset.univ hint]
  have hterm : ∀ i : Fin n,
      ∫ ω, Set.indicator {ω' | ξ k ω' = i} (fun _ ↦ φ i) ω ∂μ = (n : ℝ)⁻¹ • φ i := by
    intro i
    rw [integral_indicator (measurableSet_fiber (hξ.measurable k) i), setIntegral_const,
      hξ.measureReal_eq k i]
  simp_rw [hterm, ← Finset.smul_sum]

end IterateAndSampling

/-! ### Natural filtration and finite-range adaptedness and integrability -/

section FiltrationAndIntegrability

/-- Natural filtration `ℱ_k = ⨆ j ≤ k, σ(ξ_j)` associated with a measurable sequence `ξ`
(`main.tex:176`), returning `⊥` whenever `ξ` is not componentwise measurable so the signature
depends only on `ξ`. Including `j = 0` alongside `1 ≤ j ≤ k` makes `seq` manifestly monotone on
`ℕ` while keeping `ξ (k + 1)` independent of `ℱ_k` and `spdIterate` `ℱ_k`-measurable. -/
noncomputable def naturalFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}
    (ξ : ℕ → Ω → Fin n) : Filtration ℕ mΩ := by
  classical
  exact if hξ : ∀ k : ℕ, Measurable (ξ k) then
    { seq := fun k ↦ ⨆ j ≤ k, MeasurableSpace.comap (ξ j) inferInstance
      mono' := fun _ _ hij ↦ biSup_mono fun _ hj ↦ hj.trans hij
      le' := fun _ ↦ iSup₂_le fun j _ ↦ (hξ j).comap_le }
  else ⊥

/-- Evaluation formula for `naturalFiltration` at index `k` when `ξ` is componentwise measurable. -/
theorem naturalFiltration_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {ξ : ℕ → Ω → Fin n}
    (hξ : ∀ k : ℕ, Measurable (ξ k)) (k : ℕ) :
    naturalFiltration ξ k = ⨆ j ≤ k, MeasurableSpace.comap (ξ j) inferInstance := by
  simp only [naturalFiltration, dite_eq_left hξ]

/-- Every sample `ξ j` with `j ≤ k` is measurable with respect to `naturalFiltration ξ k`. -/
theorem measurable_naturalFiltration_of_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {ξ : ℕ → Ω → Fin n} (hξ : ∀ k : ℕ, Measurable (ξ k)) {j k : ℕ} (hjk : j ≤ k) :
    Measurable[naturalFiltration ξ k] (ξ j) := by
  refine Measurable.of_comap_le ?_
  rw [naturalFiltration_apply hξ]
  exact le_iSup₂ (f := fun j (_ : j ≤ k) ↦ MeasurableSpace.comap (ξ j) inferInstance) j hjk

/-- Deterministic path evaluation of the `k`-step stochastic proximal distance recursion on a finite
sample trajectory `u : Fin k → Fin n`. -/
private def spdPathEval {E : Type*} {n : ℕ} (step : ℕ → Fin n → E → E) (θ₀ : E) :
    (k : ℕ) → (Fin k → Fin n) → E
  | 0, _ => θ₀
  | k + 1, u => step (k + 1) (u (Fin.last k)) (spdPathEval step θ₀ k (Fin.init u))

/-- Sample-path tuple `(ξ 1 ω, ..., ξ k ω) : Fin k → Fin n` up to iteration `k`. -/
private def spdSampleTuple {Ω : Type*} {n : ℕ} (ξ : ℕ → Ω → Fin n) (k : ℕ) (ω : Ω) :
    Fin k → Fin n :=
  fun j ↦ ξ (j.1 + 1) ω

/-- Exact factorization `spdIterate step θ₀ ξ k ω = spdPathEval step θ₀ k (spdSampleTuple ξ k ω)`.
-/
private lemma spdIterate_eq_spdPathEval {Ω E : Type*} {n : ℕ} (step : ℕ → Fin n → E → E) (θ₀ : E)
    (ξ : ℕ → Ω → Fin n) :
    ∀ (k : ℕ) (ω : Ω),
      spdIterate step θ₀ ξ k ω = spdPathEval step θ₀ k (spdSampleTuple ξ k ω)
  | 0, _ => rfl
  | k + 1, ω => by
      simp only [spdIterate_succ_apply, spdPathEval]
      have hlast : spdSampleTuple ξ (k + 1) ω (Fin.last k) = ξ (k + 1) ω := rfl
      have hinit : Fin.init (spdSampleTuple ξ (k + 1) ω) = spdSampleTuple ξ k ω := by
        ext j
        rfl
      rw [hlast, hinit, spdIterate_eq_spdPathEval step θ₀ ξ k ω]

/-- The sample tuple `(ξ 1, ..., ξ k)` is measurable with respect to `naturalFiltration ξ k`. -/
private lemma measurable_spdSampleTuple_naturalFiltration {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {ξ : ℕ → Ω → Fin n} (hξ : ∀ k : ℕ, Measurable (ξ k)) (k : ℕ) :
    Measurable[naturalFiltration ξ k] (spdSampleTuple ξ k) := by
  rw [@measurable_pi_iff _ _ _ (naturalFiltration ξ k)]
  exact fun j ↦ measurable_naturalFiltration_of_le hξ (Nat.succ_le_of_lt j.2)

/-- Every map from a finite measurable-singleton type into a topological space is
`StronglyMeasurable` (attained via a `SimpleFunc` on the finite domain). -/
private lemma stronglyMeasurable_of_finite_domain {α β : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] [TopologicalSpace β] (g : α → β) :
    StronglyMeasurable g := by
  let _ : Fintype α := Fintype.ofFinite α
  exact ⟨fun _ ↦ ⟨g, fun _ ↦ MeasurableSet.of_discrete, Set.toFinite _⟩, fun _ ↦ tendsto_const_nhds⟩

/-- Every composition `ψ (spdIterate step θ₀ ξ k ω)` into a topological space `F` is strongly
measurable with respect to `naturalFiltration ξ k` (without requiring second countability of `E`
or `F`, because `spdIterate` factors through the finite space `Fin k → Fin n`). -/
theorem stronglyMeasurable_comp_spdIterate {Ω E F : Type*} [MeasurableSpace Ω]
    [TopologicalSpace F] {n : ℕ} (step : ℕ → Fin n → E → E) (θ₀ : E) {ξ : ℕ → Ω → Fin n}
    (hξ : ∀ k : ℕ, Measurable (ξ k)) (ψ : E → F) (k : ℕ) :
    StronglyMeasurable[naturalFiltration ξ k] (fun ω ↦ ψ (spdIterate step θ₀ ξ k ω)) := by
  have hsm : StronglyMeasurable (fun u : Fin k → Fin n ↦ ψ (spdPathEval step θ₀ k u)) :=
    stronglyMeasurable_of_finite_domain _
  have heq : (fun ω ↦ ψ (spdIterate step θ₀ ξ k ω)) =
      (fun u : Fin k → Fin n ↦ ψ (spdPathEval step θ₀ k u)) ∘ spdSampleTuple ξ k := by
    ext ω
    simp [Function.comp_apply, spdIterate_eq_spdPathEval]
  rw [heq]
  exact hsm.comp_measurable (measurable_spdSampleTuple_naturalFiltration hξ k)

/-- Strong measurability of `spdIterate step θ₀ ξ k` with respect to `naturalFiltration ξ k`. -/
theorem stronglyMeasurable_spdIterate {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    {n : ℕ} (step : ℕ → Fin n → E → E) (θ₀ : E) {ξ : ℕ → Ω → Fin n}
    (hξ : ∀ k : ℕ, Measurable (ξ k)) (k : ℕ) :
    StronglyMeasurable[naturalFiltration ξ k] (spdIterate step θ₀ ξ k) :=
  stronglyMeasurable_comp_spdIterate step θ₀ hξ id k

/-- The iterate process `spdIterate step θ₀ ξ` is strongly adapted to `naturalFiltration ξ`. -/
theorem stronglyAdapted_spdIterate {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] {n : ℕ}
    (step : ℕ → Fin n → E → E) (θ₀ : E) {ξ : ℕ → Ω → Fin n}
    (hξ : ∀ k : ℕ, Measurable (ξ k)) :
    StronglyAdapted (naturalFiltration ξ) (spdIterate step θ₀ ξ) :=
  fun k ↦ stronglyMeasurable_spdIterate step θ₀ hξ k

/-- Any composition `ψ (spdIterate step θ₀ ξ k ω)` into a normed group `F` is integrable on a
finite measure space, since `spdIterate` takes only finitely many values at each fixed `k`. -/
theorem integrable_comp_spdIterate_normed {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup F] {n : ℕ} (step : ℕ → Fin n → E → E) (θ₀ : E)
    {ξ : ℕ → Ω → Fin n} (hξ : ∀ k : ℕ, Measurable (ξ k)) (ψ : E → F) (k : ℕ) :
    Integrable (fun ω ↦ ψ (spdIterate step θ₀ ξ k ω)) μ := by
  have hsm : StronglyMeasurable (fun ω ↦ ψ (spdIterate step θ₀ ξ k ω)) :=
    (stronglyMeasurable_comp_spdIterate step θ₀ hξ ψ k).mono ((naturalFiltration ξ).le k)
  let C : ℝ := ∑ u : Fin k → Fin n, ‖ψ (spdPathEval step θ₀ k u)‖
  refine Integrable.of_bound hsm.aestronglyMeasurable C (ae_of_all μ fun ω ↦ ?_)
  rw [spdIterate_eq_spdPathEval]
  exact Finset.single_le_sum (f := fun u : Fin k → Fin n ↦ ‖ψ (spdPathEval step θ₀ k u)‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (spdSampleTuple ξ k ω))

/-- Any real-valued function `ψ (spdIterate step θ₀ ξ k ω)` of the `k`-th iterate is integrable
under `IsUniformIIDSampling`. -/
theorem integrable_comp_spdIterate {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (step : ℕ → Fin n → E → E) (θ₀ : E) {ξ : ℕ → Ω → Fin n}
    (hξ : IsUniformIIDSampling μ ξ) (ψ : E → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ ψ (spdIterate step θ₀ ξ k ω)) μ :=
  integrable_comp_spdIterate_normed step θ₀ hξ.measurable ψ k

/-- Joint composition `Φ (spdIterate step θ₀ ξ k ω) (ξ (k + 1) ω)` into a normed group `F` is
integrable on a finite measure space, since `(spdSampleTuple ξ k ω, ξ (k + 1) ω)` ranges over a
finite product type. -/
theorem integrable_comp_spdIterate_succ_normed {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup F] {n : ℕ} (step : ℕ → Fin n → E → E) (θ₀ : E)
    {ξ : ℕ → Ω → Fin n} (hξ : ∀ k : ℕ, Measurable (ξ k)) (Φ : E → Fin n → F) (k : ℕ) :
    Integrable (fun ω ↦ Φ (spdIterate step θ₀ ξ k ω) (ξ (k + 1) ω)) μ := by
  let pairMap : Ω → (Fin k → Fin n) × Fin n := fun ω ↦ (spdSampleTuple ξ k ω, ξ (k + 1) ω)
  have hpair_meas : Measurable pairMap :=
    ((measurable_spdSampleTuple_naturalFiltration hξ k).mono ((naturalFiltration ξ).le k)
      le_rfl).prodMk (hξ (k + 1))
  let evalPair : (Fin k → Fin n) × Fin n → F := fun p ↦ Φ (spdPathEval step θ₀ k p.1) p.2
  have hsm_eval : StronglyMeasurable evalPair := stronglyMeasurable_of_finite_domain evalPair
  have heq_fun : (fun ω ↦ Φ (spdIterate step θ₀ ξ k ω) (ξ (k + 1) ω)) = evalPair ∘ pairMap := by
    ext ω
    simp [evalPair, pairMap, Function.comp_apply, spdIterate_eq_spdPathEval]
  have hsm : StronglyMeasurable (fun ω ↦ Φ (spdIterate step θ₀ ξ k ω) (ξ (k + 1) ω)) := by
    rw [heq_fun]
    exact hsm_eval.comp_measurable hpair_meas
  let C : ℝ := ∑ p : (Fin k → Fin n) × Fin n, ‖evalPair p‖
  refine Integrable.of_bound hsm.aestronglyMeasurable C (ae_of_all μ fun ω ↦ ?_)
  have heq : Φ (spdIterate step θ₀ ξ k ω) (ξ (k + 1) ω) = evalPair (pairMap ω) :=
    congr_fun heq_fun ω
  rw [heq]
  exact Finset.single_le_sum (f := fun p : (Fin k → Fin n) × Fin n ↦ ‖evalPair p‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (pairMap ω))

/-- Any real-valued joint function `Φ (spdIterate step θ₀ ξ k ω) (ξ (k + 1) ω)` is integrable
under `IsUniformIIDSampling`. -/
theorem integrable_comp_spdIterate_succ {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (step : ℕ → Fin n → E → E) (θ₀ : E) {ξ : ℕ → Ω → Fin n}
    (hξ : IsUniformIIDSampling μ ξ) (Φ : E → Fin n → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ Φ (spdIterate step θ₀ ξ k ω) (ξ (k + 1) ω)) μ :=
  integrable_comp_spdIterate_succ_normed step θ₀ hξ.measurable Φ k

end FiltrationAndIntegrability

/-! ### Conditional expectation and independence factorization -/

section ConditionalExpectation

/-- Under `IsUniformIIDSampling`, the σ-algebra generated by `ξ (k + 1)` is independent of
`naturalFiltration ξ k`. -/
theorem indep_succ_naturalFiltration {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {ξ : ℕ → Ω → Fin n} (hξ : IsUniformIIDSampling μ ξ) (k : ℕ) :
    ProbabilityTheory.Indep (MeasurableSpace.comap (ξ (k + 1)) inferInstance)
      (naturalFiltration ξ k) μ := by
  have hind : ProbabilityTheory.iIndep
      (fun j : ℕ ↦ MeasurableSpace.comap (ξ j) inferInstance) μ := hξ.iIndepFun.iIndep
  have hle : ∀ j : ℕ, MeasurableSpace.comap (ξ j) inferInstance ≤ ‹MeasurableSpace Ω› :=
    fun j ↦ (hξ.measurable j).comap_le
  have hdisj : Disjoint ({k + 1} : Set ℕ) {j : ℕ | j ≤ k} := by
    rw [Set.disjoint_singleton_left, mem_ofPred_eq]
    omega
  have hsup := ProbabilityTheory.indep_iSup_of_disjoint hle hind hdisj
  have hleft : (⨆ j ∈ ({k + 1} : Set ℕ), MeasurableSpace.comap (ξ j) inferInstance) =
      MeasurableSpace.comap (ξ (k + 1)) inferInstance := by
    simp
  have hright : (⨆ j ∈ {j : ℕ | j ≤ k}, MeasurableSpace.comap (ξ j) inferInstance) =
      naturalFiltration ξ k := by
    simpa only [mem_ofPred_eq] using (naturalFiltration_apply hξ.measurable k).symm
  rwa [hleft, hright] at hsup

/-- Conditional expectation of the fiber indicator of `ξ (k + 1) = i` given
`naturalFiltration ξ k` equals the constant `(n : ℝ)⁻¹` almost everywhere. -/
private lemma condExp_indicator_succ_eq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ξ : ℕ → Ω → Fin n} (hξ : IsUniformIIDSampling μ ξ)
    (k : ℕ) (i : Fin n) :
    μ[Set.indicator {ω | ξ (k + 1) ω = i} (fun _ ↦ (1 : ℝ)) |
        naturalFiltration ξ k] =ᵐ[μ] fun _ ↦ (n : ℝ)⁻¹ := by
  have hm₁ : MeasurableSpace.comap (ξ (k + 1)) inferInstance ≤ mΩ :=
    (hξ.measurable (k + 1)).comap_le
  have hm₂ : naturalFiltration ξ k ≤ mΩ := (naturalFiltration ξ).le k
  have hmeas_set : MeasurableSet[MeasurableSpace.comap (ξ (k + 1)) inferInstance]
      {ω | ξ (k + 1) ω = i} :=
    ⟨{i}, measurableSet_singleton i, rfl⟩
  have hsm : StronglyMeasurable[MeasurableSpace.comap (ξ (k + 1)) inferInstance]
      (Set.indicator {ω | ξ (k + 1) ω = i} (fun _ ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator hmeas_set
  have hce := MeasureTheory.condExp_indep_eq hm₁ hm₂ hsm (indep_succ_naturalFiltration hξ k)
  have hint : ∫ ω, Set.indicator {ω' | ξ (k + 1) ω' = i} (fun _ ↦ (1 : ℝ)) ω ∂μ = (n : ℝ)⁻¹ := by
    rw [integral_indicator (measurableSet_fiber (hξ.measurable (k + 1)) i), setIntegral_const,
      smul_eq_mul, mul_one, hξ.measureReal_eq (k + 1) i]
  exact hce.trans (Eventually.of_forall fun _ ↦ hint)

/-- Bochner conditional expectation factorization for any Banach-space-valued joint function
`Φ (spdIterate step θ₀ ξ k ω) (ξ (k + 1) ω)` given `naturalFiltration ξ k`. -/
theorem condExp_comp_spdIterate_succ_smul {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {n : ℕ} (step : ℕ → Fin n → E → E) (θ₀ : E) {ξ : ℕ → Ω → Fin n}
    (hξ : IsUniformIIDSampling μ ξ) (Φ : E → Fin n → F) (k : ℕ) :
    μ[fun ω ↦ Φ (spdIterate step θ₀ ξ k ω) (ξ (k + 1) ω) |
        naturalFiltration ξ k] =ᵐ[μ]
      fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, Φ (spdIterate step θ₀ ξ k ω) i := by
  let ind : Fin n → Ω → ℝ := fun i ↦ Set.indicator {ω | ξ (k + 1) ω = i} (fun _ ↦ (1 : ℝ))
  let val : Fin n → Ω → F := fun i ω ↦ Φ (spdIterate step θ₀ ξ k ω) i
  have hdecomp : (fun ω ↦ Φ (spdIterate step θ₀ ξ k ω) (ξ (k + 1) ω)) =
      ∑ i : Fin n, ind i • val i := by
    ext ω
    rw [Finset.sum_apply]
    have hpt : ∀ i : Fin n,
        (ind i • val i) ω = Set.indicator {ω' | ξ (k + 1) ω' = i} (fun _ ↦ val i ω) ω := by
      intro i
      by_cases h : ξ (k + 1) ω = i <;> simp [ind, val, h]
    simp_rw [hpt]
    exact (sum_indicator_fiber_eq (ξ (k + 1)) (fun i ↦ Φ (spdIterate step θ₀ ξ k ω) i) ω).symm
  have hint_ind : ∀ i : Fin n, Integrable (ind i) μ := fun i ↦
    (integrable_const (1 : ℝ)).indicator (measurableSet_fiber (hξ.measurable (k + 1)) i)
  have hint_term : ∀ i : Fin n, Integrable (ind i • val i) μ := by
    intro i
    have heq : ind i • val i =
        Set.indicator {ω | ξ (k + 1) ω = i} (val i) := by
      ext ω
      by_cases h : ξ (k + 1) ω = i <;> simp [ind, val, h]
    rw [heq]
    exact (integrable_comp_spdIterate_normed step θ₀ hξ.measurable (fun x ↦ Φ x i) k).indicator
      (measurableSet_fiber (hξ.measurable (k + 1)) i)
  have hsm_val : ∀ i : Fin n, StronglyMeasurable[naturalFiltration ξ k] (val i) := fun i ↦
    stronglyMeasurable_comp_spdIterate step θ₀ hξ.measurable (fun x ↦ Φ x i) k
  have hsum_ce : μ[∑ i : Fin n, ind i • val i | naturalFiltration ξ k] =ᵐ[μ]
      ∑ i : Fin n, μ[ind i • val i | naturalFiltration ξ k] :=
    condExp_finsetSum (fun i _ ↦ hint_term i) (naturalFiltration ξ k)
  have hterm_ce : ∀ i : Fin n,
      μ[ind i • val i | naturalFiltration ξ k] =ᵐ[μ] fun ω ↦ (n : ℝ)⁻¹ • val i ω := by
    intro i
    have hpull : μ[ind i • val i | naturalFiltration ξ k] =ᵐ[μ]
        μ[ind i | naturalFiltration ξ k] • val i :=
      condExp_smul_of_aestronglyMeasurable_right (hint_ind i) (hint_term i)
        (hsm_val i).aestronglyMeasurable
    refine hpull.trans ?_
    filter_upwards [condExp_indicator_succ_eq hξ k i] with ω hω
    change μ[ind i | naturalFiltration ξ k] ω • val i ω = (n : ℝ)⁻¹ • val i ω
    rw [hω]
  have hall : (∀ᵐ ω ∂μ, ∀ i : Fin n,
      μ[ind i • val i | naturalFiltration ξ k] ω = (n : ℝ)⁻¹ • val i ω) :=
    ae_all_iff.mpr hterm_ce
  rw [hdecomp]
  filter_upwards [hsum_ce, hall] with ω hω1 hω2
  rw [hω1, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hω2 i

/-- Conditional expectation factorization for real-valued joint functions (`main.tex:659, 703,
782, 813, 911`):
`μ[fun ω ↦ Φ (spdIterate step θ₀ ξ k ω) (ξ (k + 1) ω) | naturalFiltration ξ k]
  =ᵐ[μ] fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Φ (spdIterate step θ₀ ξ k ω) i`. -/
theorem condExp_comp_spdIterate_succ {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (step : ℕ → Fin n → E → E) (θ₀ : E) {ξ : ℕ → Ω → Fin n}
    (hξ : IsUniformIIDSampling μ ξ) (Φ : E → Fin n → ℝ) (k : ℕ) :
    μ[fun ω ↦ Φ (spdIterate step θ₀ ξ k ω) (ξ (k + 1) ω) |
        naturalFiltration ξ k] =ᵐ[μ]
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Φ (spdIterate step θ₀ ξ k ω) i := by
  simpa only [smul_eq_mul] using condExp_comp_spdIterate_succ_smul step θ₀ hξ Φ k

/-- Unconditional expectation averaging identity obtained by tower integration over
`naturalFiltration ξ k` (`main.tex:659, 712, 814`):
`∫ ω, Φ (spdIterate step θ₀ ξ k ω) (ξ (k + 1) ω) ∂μ =
  ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, Φ (spdIterate step θ₀ ξ k ω) i) ∂μ`. -/
theorem integral_comp_spdIterate_succ {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (step : ℕ → Fin n → E → E) (θ₀ : E) {ξ : ℕ → Ω → Fin n}
    (hξ : IsUniformIIDSampling μ ξ) (Φ : E → Fin n → ℝ) (k : ℕ) :
    ∫ ω, Φ (spdIterate step θ₀ ξ k ω) (ξ (k + 1) ω) ∂μ =
      ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, Φ (spdIterate step θ₀ ξ k ω) i) ∂μ := by
  rw [← integral_condExp ((naturalFiltration ξ).le k)]
  exact integral_congr_ae (condExp_comp_spdIterate_succ step θ₀ hξ Φ k)

/-- Expectation factorization for separable products `ψ (ξ (k + 1) ω) * η (spdIterate ... k ω)`
(`main.tex:855, 919`):
`∫ ω, ψ (ξ (k + 1) ω) * η (spdIterate step θ₀ ξ k ω) ∂μ =
  ((n : ℝ)⁻¹ * ∑ i : Fin n, ψ i) * ∫ ω, η (spdIterate step θ₀ ξ k ω) ∂μ`. -/
theorem integral_mul_comp_spdIterate_succ {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (step : ℕ → Fin n → E → E) (θ₀ : E) {ξ : ℕ → Ω → Fin n}
    (hξ : IsUniformIIDSampling μ ξ) (ψ : Fin n → ℝ) (η : E → ℝ) (k : ℕ) :
    ∫ ω, ψ (ξ (k + 1) ω) * η (spdIterate step θ₀ ξ k ω) ∂μ =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ψ i) * ∫ ω, η (spdIterate step θ₀ ξ k ω) ∂μ := by
  have h1 := integral_comp_spdIterate_succ step θ₀ hξ (fun x i ↦ ψ i * η x) k
  simp only [← Finset.sum_mul, ← mul_assoc] at h1
  rw [h1, integral_const_mul]

end ConditionalExpectation

/-! ### Non-unbiasedness of the stochastic implicit gradient (`main.tex:176-180`) -/

section BiasedImplicitGradient

/-- Conditional expectation identity for the stochastic implicit gradient (`main.tex:178`):
`𝔼[g (ξ_{k+1}) (θ_{k+1}) | ℱ_k] = n⁻¹ • ∑ i : Fin n, g i (step (k + 1) i θ_k)` almost surely. -/
theorem condExp_implicit_grad_eq {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n : ℕ} (step : ℕ → Fin n → E → E) (θ₀ : E) {ξ : ℕ → Ω → Fin n}
    (hξ : IsUniformIIDSampling μ ξ) (g : Fin n → E → E) (k : ℕ) :
    μ[fun ω ↦ g (ξ (k + 1) ω) (spdIterate step θ₀ ξ (k + 1) ω) |
        naturalFiltration ξ k] =ᵐ[μ]
      fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, g i (step (k + 1) i (spdIterate step θ₀ ξ k ω)) := by
  simpa only [spdIterate_succ_apply] using
    condExp_comp_spdIterate_succ_smul step θ₀ hξ (fun x i ↦ g i (step (k + 1) i x)) k

/-- Concrete smooth strongly convex witness (`main.tex:178-179`) showing that the conditional mean
of the stochastic implicit gradient `n⁻¹ ∑_i ∇f_i(θ_k^i)` differs from the batch implicit gradient
`∇F(θ_k⁺)`. Specifically, for `n = 2`, `E = ℝ`, `f_0(θ) = θ^2 / 2`, `f_1(θ) = 2 (θ - 1)^2`,
`ρ = 1`, and `y = P_C(θ_{k-1}) = 0`, the componentwise proximal updates are `θ_k^0 = 0` and
`θ_k^1 = 4 / 5` with average implicit gradient `(g_0(0) + g_1(4 / 5)) / 2 = -2 / 5`, whereas the
batch proximal update is `θ_k^+ = 4 / 7` with batch gradient `∇F(4 / 7) = -4 / 7 ≠ -2 / 5`. -/
theorem exists_biased_implicit_grad_witness :
    ∃ (f g : Fin 2 → ℝ → ℝ) (θcomp : Fin 2 → ℝ) (θbatch : ℝ),
      HasConvexDiffComponents f g ∧
      HasUniformLipschitzGrad 4 f g ∧
      (∀ i : Fin 2, IsMinOn (fun θ : ℝ ↦ f i θ + (1 : ℝ) / 2 * ‖θ - (0 : ℝ)‖ ^ 2) univ (θcomp i) ∧
        θcomp i = (0 : ℝ) - (1 : ℝ)⁻¹ * g i (θcomp i)) ∧
      (IsMinOn (fun θ : ℝ ↦ finiteSumAvg f θ + (1 : ℝ) / 2 * ‖θ - (0 : ℝ)‖ ^ 2) univ θbatch ∧
        θbatch = (0 : ℝ) - (1 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ • ∑ i : Fin 2, g i θbatch)) ∧
      ((2 : ℝ)⁻¹ • ∑ i : Fin 2, g i (θcomp i)) ≠ ((2 : ℝ)⁻¹ • ∑ i : Fin 2, g i θbatch) := by
  let f : Fin 2 → ℝ → ℝ := fun i θ ↦ if i = 0 then θ ^ 2 / 2 else 2 * (θ - 1) ^ 2
  let g : Fin 2 → ℝ → ℝ := fun i θ ↦ if i = 0 then θ else 4 * (θ - 1)
  let θcomp : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 4 / 5
  let θbatch : ℝ := 4 / 7
  have hfderiv0 : ∀ x : ℝ, HasFDerivAt (f 0) (innerSL ℝ (g 0 x)) x := by
    intro x
    have hd : HasDerivAt (fun θ : ℝ ↦ θ ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const (2 : ℝ))
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp [g, mul_comm]
  have hfderiv1 : ∀ x : ℝ, HasFDerivAt (f 1) (innerSL ℝ (g 1 x)) x := by
    intro x
    have hd_sub : HasDerivAt (fun θ : ℝ ↦ θ - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have hd : HasDerivAt (fun θ : ℝ ↦ 2 * (θ - 1) ^ 2) (4 * (x - 1)) x := by
      convert (hd_sub.pow 2).const_mul 2 using 1
      ring
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp [g, mul_comm]
  have hconv0 : ConvexOn ℝ univ (f 0) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f, ↓reduceIte, smul_eq_mul]
    have hsq : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2 =
        (a + b) * (a * (x ^ 2 / 2) + b * (y ^ 2 / 2)) - (a * x + b * y) ^ 2 / 2 := by
      rw [hab, one_mul]
    linarith [show (a + b) * (a * (x ^ 2 / 2) + b * (y ^ 2 / 2)) - (a * x + b * y) ^ 2 / 2 =
        a * b * (x - y) ^ 2 / 2 by ring]
  have hconv1 : ConvexOn ℝ univ (f 1) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [f, h10, ↓reduceIte, smul_eq_mul]
    have hsq : 0 ≤ 2 * (a * b) * (x - y) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg ha hb)) (sq_nonneg _)
    have hid : a * (2 * (x - 1) ^ 2) + b * (2 * (y - 1) ^ 2) - 2 * (a * x + b * y - 1) ^ 2 =
        2 * (a * b) * (x - y) ^ 2 := by
      have hlin : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by linarith
      calc a * (2 * (x - 1) ^ 2) + b * (2 * (y - 1) ^ 2) - 2 * (a * x + b * y - 1) ^ 2
          = a * (2 * (x - 1) ^ 2) + b * (2 * (y - 1) ^ 2) -
              2 * (a * (x - 1) + b * (y - 1)) ^ 2 := by rw [hlin]
        _ = (a + b) * (a * (2 * (x - 1) ^ 2) + b * (2 * (y - 1) ^ 2)) -
              2 * (a * (x - 1) + b * (y - 1)) ^ 2 := by rw [hab, one_mul]
        _ = 2 * (a * b) * (x - y) ^ 2 := by ring
    linarith
  refine ⟨f, g, θcomp, θbatch, ?_, ?_, ?_, ?_, ?_⟩
  · refine hasConvexDiffComponents_iff.mpr ⟨by decide, fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨hconv0, hfderiv0⟩
    · exact ⟨hconv1, hfderiv1⟩
  · refine hasUniformLipschitzGrad_iff.mpr fun i ↦ ?_
    fin_cases i
    · refine TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, hfderiv0, fun x y ↦ ?_⟩
      change ‖g 0 x - g 0 y‖ ≤ 4 * ‖x - y‖
      simp only [g, ↓reduceIte, Real.norm_eq_abs]
      linarith [abs_nonneg (x - y)]
    · refine TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, hfderiv1, fun x y ↦ ?_⟩
      change ‖g 1 x - g 1 y‖ ≤ 4 * ‖x - y‖
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [g, h10, ↓reduceIte, Real.norm_eq_abs]
      have hsub : 4 * (x - 1) - 4 * (y - 1) = 4 * (x - y) := by ring
      rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  · intro i
    fin_cases i
    · refine ⟨fun θ _ ↦ ?_, ?_⟩
      · change f 0 (θcomp 0) + 1 / 2 * ‖θcomp 0 - 0‖ ^ 2 ≤ f 0 θ + 1 / 2 * ‖θ - 0‖ ^ 2
        simp only [f, θcomp, ↓reduceIte, sub_zero, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg θ]
      · change θcomp 0 = 0 - 1⁻¹ * g 0 (θcomp 0)
        simp [θcomp, g]
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      refine ⟨fun θ _ ↦ ?_, ?_⟩
      · change f 1 (θcomp 1) + 1 / 2 * ‖θcomp 1 - 0‖ ^ 2 ≤ f 1 θ + 1 / 2 * ‖θ - 0‖ ^ 2
        simp only [f, θcomp, h10, ↓reduceIte, sub_zero, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (θ - 4 / 5)]
      · change θcomp 1 = 0 - 1⁻¹ * g 1 (θcomp 1)
        simp only [θcomp, g, h10, ↓reduceIte]
        norm_num
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    refine ⟨fun θ _ ↦ ?_, ?_⟩
    · change finiteSumAvg f θbatch + 1 / 2 * ‖θbatch - 0‖ ^ 2 ≤
        finiteSumAvg f θ + 1 / 2 * ‖θ - 0‖ ^ 2
      simp only [finiteSumAvg_apply, Fin.sum_univ_two, f, θbatch, h10, ↓reduceIte, sub_zero,
        Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (θ - 4 / 7)]
    · simp only [Fin.sum_univ_two, g, θbatch, h10, ↓reduceIte, smul_eq_mul]
      norm_num
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.sum_univ_two, g, θcomp, θbatch, h10, ↓reduceIte, smul_eq_mul]
    norm_num

end BiasedImplicitGradient

end Papers.arxiv_2210_12277
