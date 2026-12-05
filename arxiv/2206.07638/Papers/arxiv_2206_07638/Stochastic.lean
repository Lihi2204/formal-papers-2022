module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Mishchenko, Francis Bach,
   Mathieu Even, Blake Woodworth, "Asynchronous SGD Beats Minibatch SGD Under Arbitrary Delays",
   arXiv:2206.07638, https://arxiv.org/abs/2206.07638. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07638.VirtualIterates
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Stochastic Assumptions, Independent-Sample Decoupling, and Slot-Causal Measurability

Stochastic oracle assumptions for Asynchronous SGD (`HeteroAsyncSGDModel`, Assumption 1
`IsDelayIndependent`, Assumption 2 `HasBoundedHeterogeneity`), independent-sample Fubini
decoupling (`indepFun_integral_comp_eq`, `indepFun_integral_comp_le`), and slot-based strong
measurability and causal independence of all finite-horizon iterates under standard Lean axioms,
with zero separability or finite-dimensionality assumptions on the ambient Hilbert space `E`.

## Main declarations

- **Independent-sample Fubini decoupling**:
  `Papers.arxiv_2206_07638.indepFun_integral_comp_eq`,
  `Papers.arxiv_2206_07638.indepFun_integral_comp_le`.
- **Stochastic Asynchronous SGD assumptions & model**:
  `Papers.arxiv_2206_07638.IsDelayIndependent` (Assumption 1),
  `Papers.arxiv_2206_07638.HasBoundedHeterogeneity` (Assumption 2),
  `Papers.arxiv_2206_07638.HeteroAsyncSGDModel`.
- **Slot-causal measurability & independence**:
  `Papers.arxiv_2206_07638.HeteroAsyncSGDModel.x_stronglyMeasurable`,
  `Papers.arxiv_2206_07638.HeteroAsyncSGDModel.indepFun_evalIterOnSlots_pair_xi`,
  `Papers.arxiv_2206_07638.HeteroAsyncSGDModel.indepFun_x_worker_xi_of_le`.

## Source correspondence

Read against `submission.tex` (`arXiv:2206.07638`):
- Section 1.5 & Section 5: `HeteroAsyncSGDModel`.
- Section 4, Assumption 1: `IsDelayIndependent`.
- Section 5, Assumption 2: `HasBoundedHeterogeneity`.
-/

public section

open MeasureTheory ProbabilityTheory Finset BigOperators
open scoped RealInnerProductSpace NNReal

namespace Papers.arxiv_2206_07638

/-! ### 1. Independent-sample Fubini decoupling -/

section Decoupling

variable {Ω Ξ Y F : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ξ] [MeasurableSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If `X : Ω → Y` and `ξ : Ω → Ξ` are independent (`IndepFun X ξ P`), `ψ : Y × Ξ → F` is
strongly measurable and integrable along `(X, ξ)`, and for every `y : Y`, `∫ z, ψ (y, z) ∂(P.map ξ)
= φ y`, then `∫ ω, ψ (X ω, ξ ω) ∂P = ∫ ω, φ (X ω) ∂P` (and `φ ∘ X` is integrable). -/
theorem indepFun_integral_comp_eq {X : Ω → Y} {ξ : Ω → Ξ} {ψ : Y × Ξ → F} {φ : Y → F}
    (hind : IndepFun X ξ P) (hX : Measurable X) (hξ : Measurable ξ)
    (hψ_meas : StronglyMeasurable ψ)
    (hψ_int : Integrable (fun ω ↦ ψ (X ω, ξ ω)) P)
    (hφ : ∀ y, ∫ z, ψ (y, z) ∂(P.map ξ) = φ y) :
    Integrable (fun ω ↦ φ (X ω)) P ∧ ∫ ω, ψ (X ω, ξ ω) ∂P = ∫ ω, φ (X ω) ∂P := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map ξ) :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).mpr inferInstance
  have hpair_meas : AEMeasurable (fun ω ↦ (X ω, ξ ω)) P := (hX.prodMk hξ).aemeasurable
  have hmap_prod : P.map (fun ω ↦ (X ω, ξ ω)) = (P.map X).prod (P.map ξ) :=
    hind.map_prod_eq_prod_map_map hX.aemeasurable hξ.aemeasurable
  have hψ_prod_int : Integrable ψ ((P.map X).prod (P.map ξ)) := by
    rw [← hmap_prod]
    exact (integrable_map_measure hψ_meas.aestronglyMeasurable hpair_meas).mpr hψ_int
  have hφ_eq : (fun y ↦ ∫ z, ψ (y, z) ∂(P.map ξ)) = φ := funext hφ
  have hφ_map_int : Integrable φ (P.map X) := by
    rw [← hφ_eq]
    exact hψ_prod_int.integral_prod_left
  have hφ_int : Integrable (fun ω ↦ φ (X ω)) P :=
    (integrable_map_measure hφ_map_int.aestronglyMeasurable hX.aemeasurable).mp hφ_map_int
  refine ⟨hφ_int, ?_⟩
  calc ∫ ω, ψ (X ω, ξ ω) ∂P
      = ∫ p, ψ p ∂(P.map (fun ω ↦ (X ω, ξ ω))) :=
        (integral_map hpair_meas hψ_meas.aestronglyMeasurable).symm
    _ = ∫ p, ψ p ∂((P.map X).prod (P.map ξ)) := by rw [hmap_prod]
    _ = ∫ y, ∫ z, ψ (y, z) ∂(P.map ξ) ∂(P.map X) := integral_prod ψ hψ_prod_int
    _ = ∫ y, φ y ∂(P.map X) := by simp_rw [hφ]
    _ = ∫ ω, φ (X ω) ∂P := integral_map hX.aemeasurable hφ_map_int.aestronglyMeasurable

/-- Scalar upper-bound version: if `X : Ω → Y` and `ξ : Ω → Ξ` are independent, `ψ : Y × Ξ → ℝ`
is measurable and integrable along `(X, ξ)`, and for every `y`, `∫ z, ψ (y, z) ∂(P.map ξ) ≤ φ y`
where `φ ∘ X` is integrable, then `∫ ω, ψ (X ω, ξ ω) ∂P ≤ ∫ ω, φ (X ω) ∂P`. -/
theorem indepFun_integral_comp_le {X : Ω → Y} {ξ : Ω → Ξ} {ψ : Y × Ξ → ℝ} {φ : Y → ℝ}
    (hind : IndepFun X ξ P) (hX : Measurable X) (hξ : Measurable ξ)
    (hψ_meas : Measurable ψ)
    (hψ_int : Integrable (fun ω ↦ ψ (X ω, ξ ω)) P)
    (hφ_int : Integrable (fun ω ↦ φ (X ω)) P)
    (hφ : ∀ y, ∫ z, ψ (y, z) ∂(P.map ξ) ≤ φ y) :
    ∫ ω, ψ (X ω, ξ ω) ∂P ≤ ∫ ω, φ (X ω) ∂P := by
  obtain ⟨hinner_int, heq⟩ := indepFun_integral_comp_eq hind hX hξ hψ_meas.stronglyMeasurable
    hψ_int (fun _ ↦ rfl)
  rw [heq]
  exact integral_mono hinner_int hφ_int fun ω ↦ hφ (X ω)

end Decoupling

/-! ### 3. Stochastic Asynchronous SGD models, Assumption 1, and Assumption 2 -/

/-- **Assumption 1**: mutual independence of `(x₀, worker)` (at `none`)
and all per-dispatch stochastic data draws `ξ j m` (at `some (j, m)`), expressed via the generated
σ-algebras `MeasurableSpace.comap` so `E` and `Ξ` live in arbitrary independent universes. -/
def IsDelayIndependent {Ω Ξ E : Type*} {M : ℕ} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace E] (P : Measure Ω) (worker : Ω → ℕ → Fin M) (x₀ : Ω → E)
    (ξ : ℕ → Fin M → Ω → Ξ) : Prop :=
  iIndep (fun (idx : Option (ℕ × Fin M)) ↦
    match idx with
    | none => MeasurableSpace.comap (fun ω ↦ (x₀ ω, worker ω)) inferInstance
    | some (j, m) => MeasurableSpace.comap (ξ j m) inferInstance) P

/-- Defining condition for `IsDelayIndependent`. -/
theorem isDelayIndependent_def {Ω Ξ E : Type*} {M : ℕ} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace E] (P : Measure Ω) (worker : Ω → ℕ → Fin M) (x₀ : Ω → E)
    (ξ : ℕ → Fin M → Ω → Ξ) :
    IsDelayIndependent P worker x₀ ξ =
      iIndep (fun (idx : Option (ℕ × Fin M)) ↦
        match idx with
        | none => MeasurableSpace.comap (fun ω ↦ (x₀ ω, worker ω)) inferInstance
        | some (j, m) => MeasurableSpace.comap (ξ j m) inferInstance) P := by
  unfold IsDelayIndependent; rfl

/-- Characterization of `IsDelayIndependent`. -/
@[simp]
theorem isDelayIndependent_iff {Ω Ξ E : Type*} {M : ℕ} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace E] {P : Measure Ω} {worker : Ω → ℕ → Fin M} {x₀ : Ω → E}
    {ξ : ℕ → Fin M → Ω → Ξ} :
    IsDelayIndependent P worker x₀ ξ ↔
      iIndep (fun (idx : Option (ℕ × Fin M)) ↦
        match idx with
        | none => MeasurableSpace.comap (fun ω ↦ (x₀ ω, worker ω)) inferInstance
        | some (j, m) => MeasurableSpace.comap (ξ j m) inferInstance) P := by
  rw [isDelayIndependent_def]

/-- **Assumption 2** gradient-dissimilarity bound:
`‖∇F_m(x) - ∇F(x)‖ ^ 2 ≤ ζ ^ 2` for every worker `m` and point `x` (`0 ≤ ζ`), together with the
average-gradient identity `∇F(x) = (1 / M) • ∑_m ∇F_m(x)` of `\eqref{eq:heterogeneous_data}`. -/
def HasBoundedHeterogeneity {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℕ} (gradFm : Fin M → E → E) (gradF : E → E) (ζ : ℝ) : Prop :=
  0 ≤ ζ ∧
    (∀ x, gradF x = (M : ℝ)⁻¹ • ∑ m : Fin M, gradFm m x) ∧
    ∀ (m : Fin M) (x : E), ‖gradFm m x - gradF x‖ ^ 2 ≤ ζ ^ 2

/-- Defining condition for `HasBoundedHeterogeneity`. -/
theorem hasBoundedHeterogeneity_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℕ} (gradFm : Fin M → E → E) (gradF : E → E) (ζ : ℝ) :
    HasBoundedHeterogeneity gradFm gradF ζ =
      (0 ≤ ζ ∧
        (∀ x, gradF x = (M : ℝ)⁻¹ • ∑ m : Fin M, gradFm m x) ∧
        ∀ (m : Fin M) (x : E), ‖gradFm m x - gradF x‖ ^ 2 ≤ ζ ^ 2) := by
  unfold HasBoundedHeterogeneity; rfl

/-- Characterization of `HasBoundedHeterogeneity`. -/
@[simp]
theorem hasBoundedHeterogeneity_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℕ} {gradFm : Fin M → E → E} {gradF : E → E} {ζ : ℝ} :
    HasBoundedHeterogeneity gradFm gradF ζ ↔
      0 ≤ ζ ∧
        (∀ x, gradF x = (M : ℝ)⁻¹ • ∑ m : Fin M, gradFm m x) ∧
        ∀ (m : Fin M) (x : E), ‖gradFm m x - gradF x‖ ^ 2 ≤ ζ ^ 2 := by
  rw [hasBoundedHeterogeneity_def]

/-- From `‖∇F_m(x) - ∇F(x)‖ ^ 2 ≤ ζ ^ 2`, we obtain `‖∇F(x)‖ ^ 2 ≤ 2 * ‖∇F_m(x)‖ ^ 2 + 2 * ζ ^ 2`
(used on lines 1305 and 1337 of Appendix E). -/
theorem norm_grad_sq_le_two_mul_local_add {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M : ℕ} {gradFm : Fin M → E → E} {gradF : E → E} {ζ : ℝ}
    (hhet : HasBoundedHeterogeneity gradFm gradF ζ) (m : Fin M) (x : E) :
    ‖gradF x‖ ^ 2 ≤ 2 * ‖gradFm m x‖ ^ 2 + 2 * ζ ^ 2 := by
  rw [hasBoundedHeterogeneity_iff] at hhet
  set a : E := gradFm m x
  set d : E := gradF x - gradFm m x
  have heq : gradF x = a + d := by simp [a, d]
  have hsub : 0 ≤ ‖a - d‖ ^ 2 := sq_nonneg _
  have hyoung : ‖a + d‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖d‖ ^ 2 := by
    rw [norm_add_sq_real a d, norm_sub_sq_real a d] at *
    linarith
  calc ‖gradF x‖ ^ 2
      = ‖a + d‖ ^ 2 := by rw [heq]
    _ ≤ 2 * ‖a‖ ^ 2 + 2 * ‖d‖ ^ 2 := hyoung
    _ = 2 * ‖gradFm m x‖ ^ 2 + 2 * ‖gradFm m x - gradF x‖ ^ 2 := by
        simp only [a, d, norm_sub_rev]
    _ ≤ 2 * ‖gradFm m x‖ ^ 2 + 2 * ζ ^ 2 := by linarith [hhet.2.2 m x]

/-- General heterogeneous stochastic Asynchronous SGD setup on a Hilbert space `E` and probability
space `(Ω, P)` with `M ≥ 1` workers (specializing to homogeneous Asynchronous SGD when `gradFm m =
gradF` and `gradSample m = g` for all `m`):
- `worker ω : ℕ → Fin M` is the (possibly random) worker arrival schedule,
- `stepRule w k` is the stepsize `γ_k(ω) = stepRule (worker ω) k` determined measurably by the
  delay/worker schedule and bounded on `[0, stepBound]`,
- `x₀ : Ω → E` is the square-integrable initial iterate,
- `ξ j m : Ω → Ξ` are independent stochastic samples satisfying Assumption 1 (`IsDelayIndependent`),
- `gradSample m : E × Ξ → E` is measurable & strongly measurable, unbiased (`∫ z, gradSample m
  (x, z) = gradFm m x`), and has `σ^2`-bounded conditional variance (`∫ z, ‖gradSample m (x, z) -
  gradFm m x‖^2 ≤ σ^2`) and linear growth so every finite-horizon iterate belongs to `L²(P; E)`. -/
structure HeteroAsyncSGDModel (Ω Ξ E : Type*) [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : ℕ) [NeZero M] where
  /-- Worker arrival schedule `m_k(ω)`. -/
  worker : Ω → ℕ → Fin M
  /-- Stepsize rule `γ_k = stepRule (worker ω) k`, depending only on the delay/worker schedule. -/
  stepRule : (ℕ → Fin M) → ℕ → ℝ
  /-- Uniform upper bound on `stepRule` (`0 ≤ stepRule w k ≤ stepBound`). -/
  stepBound : ℝ
  /-- Initial iterate `x_0(ω)`. -/
  x₀ : Ω → E
  /-- Per-dispatch stochastic data draws `ξ_j^m(ω)`. -/
  ξ : ℕ → Fin M → Ω → Ξ
  /-- Worker-indexed stochastic gradient oracle `(x, z) ↦ ∇f_m(x; z)`. -/
  gradSample : Fin M → E × Ξ → E
  /-- Local expected gradient `∇F_m(x)`. -/
  gradFm : Fin M → E → E
  /-- Variance parameter `σ ≥ 0`. -/
  σ : ℝ
  /-- Linear growth constant ensuring `L²`-integrability of all finite-horizon iterates. -/
  lipBound : ℝ
  worker_measurable : Measurable worker
  stepRule_measurable : ∀ k, Measurable (fun w : ℕ → Fin M ↦ stepRule w k)
  stepRule_nonneg : ∀ w k, 0 ≤ stepRule w k
  stepRule_le : ∀ w k, stepRule w k ≤ stepBound
  x₀_stronglyMeasurable : StronglyMeasurable x₀
  x₀_memLp : MemLp x₀ 2 P
  ξ_measurable : ∀ j m, Measurable (ξ j m)
  delay_indep : IsDelayIndependent P worker x₀ ξ
  gradSample_stronglyMeasurable : ∀ m, StronglyMeasurable (gradSample m)
  gradFm_stronglyMeasurable : ∀ m, StronglyMeasurable (gradFm m)
  σ_nonneg : 0 ≤ σ
  lipBound_nonneg : 0 ≤ lipBound
  gradFm_norm_le : ∀ m x, ‖gradFm m x‖ ≤ lipBound * (1 + ‖x‖)
  gradSample_slice_integrable : ∀ j m x,
    Integrable (fun z ↦ gradSample m (x, z)) (P.map (ξ j m))
  gradSample_unbiased : ∀ j m x,
    ∫ z, gradSample m (x, z) ∂(P.map (ξ j m)) = gradFm m x
  gradSample_variance_le : ∀ j m x,
    Integrable (fun z ↦ ‖gradSample m (x, z) - gradFm m x‖ ^ 2) (P.map (ξ j m)) ∧
      ∫ z, ‖gradSample m (x, z) - gradFm m x‖ ^ 2 ∂(P.map (ξ j m)) ≤ σ ^ 2

namespace HeteroAsyncSGDModel

variable {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]

theorem x₀_measurable (S : HeteroAsyncSGDModel Ω Ξ E P M) : Measurable S.x₀ :=
  S.x₀_stronglyMeasurable.measurable

theorem gradSample_measurable (S : HeteroAsyncSGDModel Ω Ξ E P M) (m : Fin M) :
    Measurable (S.gradSample m) :=
  (S.gradSample_stronglyMeasurable m).measurable

theorem gradFm_measurable (S : HeteroAsyncSGDModel Ω Ξ E P M) (m : Fin M) :
    Measurable (S.gradFm m) :=
  (S.gradFm_stronglyMeasurable m).measurable

/-- Sample-wise stepsize `γ_k(ω) = stepRule (worker ω) k`. -/
def γ (S : HeteroAsyncSGDModel Ω Ξ E P M) (ω : Ω) (k : ℕ) : ℝ :=
  S.stepRule (S.worker ω) k

/-- Sample-wise future stepsize `γ̂_k(ω) = γ_{next(k + 1, m_k)}(ω)` at horizon `K`. -/
noncomputable def γHat (S : HeteroAsyncSGDModel Ω Ξ E P M) (K : ℕ) (ω : Ω) (k : ℕ) : ℝ :=
  hatStepSize (S.worker ω) K (S.γ ω) k

/-- Sample-wise stochastic gradient oracle `(j, m, x) ↦ ∇f_m(x; ξ_j^m(ω))`. -/
def oracle (S : HeteroAsyncSGDModel Ω Ξ E P M) (ω : Ω) (j : ℕ) (m : Fin M) (x : E) : E :=
  S.gradSample m (x, S.ξ j m ω)

/-- Actual iterate `x_k(ω)` generated by Algorithm 1 / `\eqref{eq:hete_data_algo}`. -/
def x (S : HeteroAsyncSGDModel Ω Ξ E P M) (k : ℕ) (ω : Ω) : E :=
  asyncSGDIter (S.worker ω) (S.γ ω) (S.oracle ω) (S.x₀ ω) k

/-- Virtual iterate `x̂_k(ω)` at horizon `K` from `\eqref{eq:def-xhat}` /
`\eqref{eq:def-xhat-heterogeneous}`. -/
noncomputable def xHat (S : HeteroAsyncSGDModel Ω Ξ E P M) (K k : ℕ) (ω : Ω) : E :=
  virtualIter (S.worker ω) K (S.γ ω) (S.oracle ω) (S.x₀ ω) k

/-- Stochastic gradient `g_k(ω) = ∇f_{m_k}(x_k; ξ_k^{m_k})` evaluated at step `k`. -/
def g (S : HeteroAsyncSGDModel Ω Ξ E P M) (k : ℕ) (ω : Ω) : E :=
  S.gradSample (S.worker ω k) (S.x k ω, S.ξ k (S.worker ω k) ω)

theorem γ_def (S : HeteroAsyncSGDModel Ω Ξ E P M) (ω : Ω) (k : ℕ) :
    S.γ ω k = S.stepRule (S.worker ω) k := by
  unfold γ; rfl

theorem oracle_def (S : HeteroAsyncSGDModel Ω Ξ E P M) (ω : Ω) (j : ℕ) (m : Fin M) (pt : E) :
    S.oracle ω j m pt = S.gradSample m (pt, S.ξ j m ω) := by
  unfold oracle; rfl

theorem x_def (S : HeteroAsyncSGDModel Ω Ξ E P M) (k : ℕ) (ω : Ω) :
    S.x k ω = asyncSGDIter (S.worker ω) (S.γ ω) (S.oracle ω) (S.x₀ ω) k := by
  unfold x; rfl

@[simp]
theorem x_zero (S : HeteroAsyncSGDModel Ω Ξ E P M) (ω : Ω) : S.x 0 ω = S.x₀ ω := by
  rw [x_def, asyncSGDIter_zero]

theorem x_zero_eq (S : HeteroAsyncSGDModel Ω Ξ E P M) : S.x 0 = S.x₀ :=
  funext S.x_zero

theorem xHat_def (S : HeteroAsyncSGDModel Ω Ξ E P M) (K k : ℕ) (ω : Ω) :
    S.xHat K k ω = virtualIter (S.worker ω) K (S.γ ω) (S.oracle ω) (S.x₀ ω) k := by
  unfold xHat; rfl

theorem g_def (S : HeteroAsyncSGDModel Ω Ξ E P M) (k : ℕ) (ω : Ω) :
    S.g k ω = S.gradSample (S.worker ω k) (S.x k ω, S.ξ k (S.worker ω k) ω) := by
  unfold g; rfl

theorem γ_nonneg (S : HeteroAsyncSGDModel Ω Ξ E P M) (ω : Ω) (k : ℕ) : 0 ≤ S.γ ω k :=
  S.stepRule_nonneg (S.worker ω) k

theorem γ_le (S : HeteroAsyncSGDModel Ω Ξ E P M) (ω : Ω) (k : ℕ) : S.γ ω k ≤ S.stepBound :=
  S.stepRule_le (S.worker ω) k

theorem stepBound_nonneg (S : HeteroAsyncSGDModel Ω Ξ E P M) : 0 ≤ S.stepBound := by
  have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  obtain ⟨ω₀⟩ := hne
  exact (S.γ_nonneg ω₀ 0).trans (S.γ_le ω₀ 0)

theorem γHat_def (S : HeteroAsyncSGDModel Ω Ξ E P M) (K : ℕ) (ω : Ω) (k : ℕ) :
    S.γHat K ω k = S.γ ω (nextIter (S.worker ω) K (k + 1) (S.worker ω k)) := by
  unfold γHat
  rw [hatStepSize_def]

theorem γHat_nonneg (S : HeteroAsyncSGDModel Ω Ξ E P M) (K : ℕ) (ω : Ω) (k : ℕ) :
    0 ≤ S.γHat K ω k := by
  rw [γHat_def]; exact S.γ_nonneg ω _

theorem γHat_le (S : HeteroAsyncSGDModel Ω Ξ E P M) (K : ℕ) (ω : Ω) (k : ℕ) :
    S.γHat K ω k ≤ S.stepBound := by
  rw [γHat_def]; exact S.γ_le ω _

/-- Projection `worker ω k` is measurable because `ℕ → Fin M` carries the product σ-algebra. -/
theorem worker_apply_measurable (S : HeteroAsyncSGDModel Ω Ξ E P M) (k : ℕ) :
    Measurable (fun ω ↦ S.worker ω k) :=
  (measurable_pi_apply k).comp S.worker_measurable

omit [NeZero M] in
/-- `prevIter w k m` is measurable as a function of `w : ℕ → Fin M`. -/
theorem prevIter_comp_measurable (k : ℕ) (m : Fin M) :
    Measurable (fun w : ℕ → Fin M ↦ prevIter w k m) := by
  induction k with
  | zero => simp
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · have hfn : (fun w : ℕ → Fin M ↦ prevIter w (t + 1) m) =
          fun w ↦ if w t = m then t else prevIter w t m :=
        funext fun w ↦ prevIter_succ w ht m
      rw [hfn]
      exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply t) measurable_const)
        measurable_const ih

theorem prevIter_measurable (S : HeteroAsyncSGDModel Ω Ξ E P M) (k : ℕ) (m : Fin M) :
    Measurable (fun ω ↦ prevIter (S.worker ω) k m) :=
  (prevIter_comp_measurable k m).comp S.worker_measurable

/-- `extWorker w K k` is measurable as a function of `w : ℕ → Fin M`. -/
theorem extWorker_comp_measurable (K k : ℕ) :
    Measurable (fun w : ℕ → Fin M ↦ extWorker w K k) := by
  by_cases hk : k ≤ K
  · simp_rw [extWorker_of_le _ hk]
    exact measurable_pi_apply k
  · have hfn : (fun w : ℕ → Fin M ↦ extWorker w K k) =
        fun _ ↦ ⟨(k - K - 1) % M, Nat.mod_lt _ (NeZero.pos M)⟩ := by
      ext w
      rw [extWorker_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    rw [hfn]; exact measurable_const

/-- Upper bound `nextIter w K k m ≤ max k (K + 1) + M` for every worker schedule `w`. -/
theorem nextIter_le_bound (w : ℕ → Fin M) (K k : ℕ) (m : Fin M) :
    nextIter w K k m ≤ max k (K + 1) + M := by
  let q := max k (K + 1)
  let a := q - K - 1
  let r := (m.val + M - a % M) % M
  have hr : r < M := Nat.mod_lt _ (NeZero.pos M)
  have hspec : k ≤ q + r ∧ extWorker w K (q + r) = m := by
    refine ⟨le_trans (le_max_left _ _) (Nat.le_add_right _ _), ?_⟩
    have hgt : ¬ q + r ≤ K := by omega
    rw [extWorker_def, ite_eq_right_iff.mpr fun h ↦ absurd h hgt]
    ext
    have hsub : q + r - K - 1 = a + r := by omega
    rw [hsub]
    have hlt : a % M < M := Nat.mod_lt _ (NeZero.pos M)
    have hsum : a % M + (m.val + M - a % M) = m.val + M := by omega
    calc (a + r) % M = (a % M + r) % M := (Nat.mod_add_mod a M r).symm
      _ = (a % M + (m.val + M - a % M)) % M := Nat.add_mod_mod _ _ _
      _ = (m.val + M) % M := by rw [hsum]
      _ = m.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt m.isLt]
  have hle : nextIter w K k m ≤ q + r := by
    rw [nextIter_def]
    exact Nat.find_min' (exists_ge_extWorker_eq w K k m) hspec
  omega

/-- `nextIter w K k m` is measurable as a function of `w : ℕ → Fin M`. -/
theorem nextIter_comp_measurable (K k : ℕ) (m : Fin M) :
    Measurable (fun w : ℕ → Fin M ↦ nextIter w K k m) := by
  classical
  let U := max k (K + 1) + M
  intro s _
  have hrange : (fun w : ℕ → Fin M ↦ nextIter w K k m) ⁻¹' s =
      ⋃ n ∈ (Finset.range (U + 1)).filter (· ∈ s),
        {w : ℕ → Fin M | nextIter w K k m = n} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hmem
      have hb := nextIter_le_bound w K k m
      exact ⟨nextIter w K k m, ⟨by omega, hmem⟩, rfl⟩
    · rintro ⟨n, ⟨_, hns⟩, hne⟩
      have hwn : nextIter w K k m = n := hne
      rwa [hwn]
  rw [hrange]
  refine Finset.measurableSet_biUnion _ fun n _ ↦ ?_
  by_cases hkn : k ≤ n
  · have heq_set : {w : ℕ → Fin M | nextIter w K k m = n} =
        {w | extWorker w K n = m} ∩
          ⋂ i ∈ Finset.Ico k n, {w | extWorker w K i ≠ m} := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ico]
      change nextIter w K k m = n ↔
        extWorker w K n = m ∧ ∀ i, k ≤ i ∧ i < n → extWorker w K i ≠ m
      constructor
      · rintro rfl
        exact ⟨extWorker_nextIter w K k m,
          fun i ⟨hki, hin⟩ ↦ extWorker_ne_of_lt_nextIter w hki hin⟩
      · rintro ⟨hnm, hprev⟩
        apply le_antisymm
        · rw [nextIter_def]
          exact Nat.find_min' (exists_ge_extWorker_eq w K k m) ⟨hkn, hnm⟩
        · by_contra hno
          have hlt : nextIter w K k m < n := by omega
          exact hprev (nextIter w K k m) ⟨le_nextIter w K k m, hlt⟩
            (extWorker_nextIter w K k m)
    rw [heq_set]
    refine (measurableSet_eq_fun (extWorker_comp_measurable K n) measurable_const).inter ?_
    exact Finset.measurableSet_biInter _ fun i _ ↦
      (measurableSet_eq_fun (extWorker_comp_measurable K i) measurable_const).compl
  · have hemp : {w : ℕ → Fin M | nextIter w K k m = n} = ∅ := by
      ext w
      simp only [Set.mem_empty_iff_false, iff_false]
      change nextIter w K k m ≠ n
      have hge := le_nextIter w K k m
      omega
    rw [hemp]
    exact MeasurableSet.empty

theorem nextIter_measurable (S : HeteroAsyncSGDModel Ω Ξ E P M) (K k : ℕ) (m : Fin M) :
    Measurable (fun ω ↦ nextIter (S.worker ω) K k m) :=
  (nextIter_comp_measurable K k m).comp S.worker_measurable

theorem γ_measurable (S : HeteroAsyncSGDModel Ω Ξ E P M) (k : ℕ) :
    Measurable (fun ω ↦ S.γ ω k) :=
  (S.stepRule_measurable k).comp S.worker_measurable

theorem stepRule_nextIter_measurable (S : HeteroAsyncSGDModel Ω Ξ E P M) (K k : ℕ) (m : Fin M) :
    Measurable (fun w : ℕ → Fin M ↦ S.stepRule w (nextIter w K k m)) := by
  let U := max k (K + 1) + M
  have hsum : (fun w : ℕ → Fin M ↦ S.stepRule w (nextIter w K k m)) =
      fun w ↦ ∑ n ∈ Finset.range (U + 1),
        if nextIter w K k m = n then S.stepRule w n else 0 := by
    ext w
    rw [Finset.sum_ite_eq]
    have hb := nextIter_le_bound w K k m
    simp [Finset.mem_range, show nextIter w K k m < U + 1 by omega]
  rw [hsum]
  refine Finset.measurable_sum _ fun n _ ↦ ?_
  exact Measurable.ite
    (measurableSet_eq_fun (nextIter_comp_measurable K k m) measurable_const)
    (S.stepRule_measurable n) measurable_const

theorem γ_nextIter_measurable (S : HeteroAsyncSGDModel Ω Ξ E P M) (K k : ℕ) (m : Fin M) :
    Measurable (fun ω ↦ S.γ ω (nextIter (S.worker ω) K k m)) :=
  (S.stepRule_nextIter_measurable K k m).comp S.worker_measurable

theorem stepRule_hat_measurable (S : HeteroAsyncSGDModel Ω Ξ E P M) (K k : ℕ) :
    Measurable (fun w : ℕ → Fin M ↦ hatStepSize w K (S.stepRule w) k) := by
  have hsum : (fun w : ℕ → Fin M ↦ hatStepSize w K (S.stepRule w) k) =
      fun w ↦ ∑ m : Fin M,
        if w k = m then S.stepRule w (nextIter w K (k + 1) m) else 0 := by
    ext w
    rw [Finset.sum_ite_eq]
    simp [hatStepSize_def]
  rw [hsum]
  refine Finset.measurable_sum _ fun m _ ↦ ?_
  exact Measurable.ite
    (measurableSet_eq_fun (measurable_pi_apply k) measurable_const)
    (S.stepRule_nextIter_measurable K (k + 1) m) measurable_const

theorem γHat_measurable (S : HeteroAsyncSGDModel Ω Ξ E P M) (K k : ℕ) :
    Measurable (fun ω ↦ S.γHat K ω k) :=
  (S.stepRule_hat_measurable K k).comp S.worker_measurable

/-- For any finite set `I : Finset (ℕ × Fin M)` of slots and any slot `(j, m) ∉ I`, the joint
bundle `(S.x₀ ω, S.worker ω, fun p : I ↦ S.ξ p.1.1 p.1.2 ω)` is independent of `S.ξ j m`. -/
theorem indepFun_slots_of_notMem (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {I : Finset (ℕ × Fin M)} {j : ℕ} {m : Fin M} (hnot : (j, m) ∉ I) :
    IndepFun (fun ω ↦ (S.x₀ ω, S.worker ω, fun p : I ↦ S.ξ p.1.1 p.1.2 ω))
      (S.ξ j m) P := by
  classical
  let mFam : Option (ℕ × Fin M) → MeasurableSpace Ω
    | none => MeasurableSpace.comap (fun ω ↦ (S.x₀ ω, S.worker ω)) inferInstance
    | some (i, m') => MeasurableSpace.comap (S.ξ i m') inferInstance
  have hm_le : ∀ idx, mFam idx ≤ ‹MeasurableSpace Ω› := by
    rintro (_ | ⟨i, m'⟩)
    · exact (S.x₀_measurable.prodMk S.worker_measurable).comap_le
    · exact (S.ξ_measurable i m').comap_le
  have hind : iIndep mFam P := by
    have h := S.delay_indep
    rwa [isDelayIndependent_iff] at h
  let A : Set (Option (ℕ × Fin M)) := insert none (some '' (I : Set (ℕ × Fin M)))
  let B : Set (Option (ℕ × Fin M)) := {some (j, m)}
  have hAB : Disjoint A B := by
    rw [Set.disjoint_singleton_right]
    simp [A, hnot]
  have hind_sup : Indep (⨆ idx ∈ A, mFam idx) (⨆ idx ∈ B, mFam idx) P :=
    indep_iSup_of_disjoint hm_le hind hAB
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le hind_sup ?_ ?_
  · have hmeasA : @Measurable Ω (E × (ℕ → Fin M) × (∀ p : I, Ξ))
        (⨆ idx ∈ A, mFam idx) inferInstance
        (fun ω ↦ (S.x₀ ω, S.worker ω, fun p : I ↦ S.ξ p.1.1 p.1.2 ω)) := by
      have h0 : @Measurable Ω (E × (ℕ → Fin M)) (⨆ idx ∈ A, mFam idx) inferInstance
          (fun ω ↦ (S.x₀ ω, S.worker ω)) :=
        Measurable.mono (comap_measurable _)
          (le_biSup mFam (Set.mem_insert none _)) le_rfl
      have hξp : ∀ p : I, @Measurable Ω Ξ (⨆ idx ∈ A, mFam idx) inferInstance
          (S.ξ p.1.1 p.1.2) := fun p ↦ by
        have hpA : (some p.1 : Option (ℕ × Fin M)) ∈ A :=
          Set.mem_insert_of_mem none (Set.mem_image_of_mem some p.2)
        exact Measurable.mono (comap_measurable _) (le_biSup mFam hpA) le_rfl
      have hpi : @Measurable Ω (∀ p : I, Ξ) (⨆ idx ∈ A, mFam idx) inferInstance
          (fun ω (p : I) ↦ S.ξ p.1.1 p.1.2 ω) :=
        @Measurable.of_eval Ω I (fun _ ↦ Ξ) (⨆ idx ∈ A, mFam idx) (fun _ ↦ inferInstance) _ hξp
      exact (measurable_fst.comp h0).prodMk ((measurable_snd.comp h0).prodMk hpi)
    exact hmeasA.comap_le
  · have hmemB : (some (j, m) : Option (ℕ × Fin M)) ∈ B := Set.mem_singleton _
    exact le_biSup mFam hmemB

/-- Measurability of the bundle `(x₀ ω, worker ω, fun p : I ↦ ξ p.1.1 p.1.2 ω)`. -/
theorem slots_bundle_measurable (S : HeteroAsyncSGDModel Ω Ξ E P M) (I : Finset (ℕ × Fin M)) :
    Measurable (fun ω ↦ (S.x₀ ω, S.worker ω, fun p : I ↦ S.ξ p.1.1 p.1.2 ω)) :=
  S.x₀_measurable.prodMk
    (S.worker_measurable.prodMk (Measurable.of_eval fun p ↦ S.ξ_measurable p.1.1 p.1.2))

private theorem stronglyMeasurable_sum_fun {α ι β : Type*} [MeasurableSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, StronglyMeasurable (f i)) :
    StronglyMeasurable (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stronglyMeasurable_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem memLp_sum_fun {α ι F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {q : ENNReal} (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, MemLp (f i) q μ) :
    MemLp (fun a ↦ ∑ i ∈ s, f i a) q μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Deterministic reconstruction of `x_k` from `(pt₀, w, z : ℕ × Fin M → Ξ)`. -/
def evalIterOnSlots (S : HeteroAsyncSGDModel Ω Ξ E P M)
    (pt₀ : E) (w : ℕ → Fin M) (z : ℕ × Fin M → Ξ) (k : ℕ) : E :=
  asyncSGDIter w (S.stepRule w) (fun j m pt ↦ S.gradSample m (pt, z (j, m))) pt₀ k

/-- Whenever `usedSlots (S.worker ω) k ⊆ I`, `S.x k ω` agrees with `S.evalIterOnSlots` on the
masked sample array `(if pm ∈ I then S.ξ pm.1 pm.2 ω else z₀)`. -/
theorem x_eq_evalIterOnSlots (S : HeteroAsyncSGDModel Ω Ξ E P M) {I : Finset (ℕ × Fin M)}
    (z₀ : Ξ) {k : ℕ} {ω : Ω} (hsub : usedSlots (S.worker ω) k ⊆ I) :
    S.x k ω =
      S.evalIterOnSlots (S.x₀ ω) (S.worker ω)
        (fun pm ↦ if pm ∈ I then S.ξ pm.1 pm.2 ω else z₀) k := by
  rw [x_def]
  unfold evalIterOnSlots
  refine asyncSGDIter_congr_usedSlots (S.worker ω) (S.γ ω) (S.x₀ ω) k fun pm hpm pt ↦ ?_
  have hpmI : pm ∈ I := hsub hpm
  rcases pm with ⟨j, m⟩
  dsimp only
  rw [oracle_def, ite_eq_left_iff.mpr fun h ↦ absurd hpmI h]

/-- For any measurable space `α` and maps `pt₀ : α → E`, `w : α → ℕ → Fin M`, and
`z : ℕ × Fin M → α → Ξ`, `a ↦ S.evalIterOnSlots (pt₀ a) (w a) (fun pm ↦ z pm a) k` is
`StronglyMeasurable` with zero separability assumptions on `E`. -/
theorem evalIterOnSlots_comp_stronglyMeasurable {α : Type*} [MeasurableSpace α]
    (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {pt₀ : α → E} {w : α → ℕ → Fin M} {z : ℕ × Fin M → α → Ξ}
    (hpt₀ : StronglyMeasurable pt₀) (hw : Measurable w)
    (hz : ∀ pm, Measurable (z pm)) (k : ℕ) :
    StronglyMeasurable (fun a ↦ S.evalIterOnSlots (pt₀ a) (w a) (fun pm ↦ z pm a) k) := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | t
    · have h0 : (fun a ↦ S.evalIterOnSlots (pt₀ a) (w a) (fun pm ↦ z pm a) 0) = pt₀ := by
        ext a; simp [evalIterOnSlots]
      rw [h0]; exact hpt₀
    · have hstep : (fun a ↦ S.evalIterOnSlots (pt₀ a) (w a) (fun pm ↦ z pm a) (t + 1)) =
          fun a ↦
            S.evalIterOnSlots (pt₀ a) (w a) (fun pm ↦ z pm a) t -
              S.stepRule (w a) (t + 1) •
                ∑ m : Fin M, if w a (t + 1) = m then
                  ∑ p ∈ Finset.range (t + 1), if prevIter (w a) (t + 1) m = p then
                    S.gradSample m (S.evalIterOnSlots (pt₀ a) (w a) (fun pm ↦ z pm a) p,
                      z (p, m) a)
                  else 0
                else 0 := by
        ext a
        simp only [evalIterOnSlots, asyncSGDIter_succ]
        congr 2
        rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h,
          Finset.sum_ite_eq]
        have hp_lt : prevIter (w a) (t + 1) (w a (t + 1)) < t + 1 := prevIter_lt (w a) (by omega) _
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hp_lt) h]
      rw [hstep]
      refine (ih t (by omega)).sub ?_
      refine (((S.stepRule_measurable (t + 1)).comp hw).stronglyMeasurable).smul ?_
      refine stronglyMeasurable_sum_fun _ fun m _ ↦ ?_
      refine StronglyMeasurable.ite
        (measurableSet_eq_fun ((measurable_pi_apply (t + 1)).comp hw) measurable_const)
        ?_ stronglyMeasurable_const
      refine stronglyMeasurable_sum_fun _ fun p hp ↦ ?_
      have hp_lt : p < t + 1 := Finset.mem_range.mp hp
      refine StronglyMeasurable.ite
        (measurableSet_eq_fun ((prevIter_comp_measurable (t + 1) m).comp hw) measurable_const)
        ?_ stronglyMeasurable_const
      exact (S.gradSample_stronglyMeasurable m).comp_measurable
        ((ih p hp_lt).measurable.prodMk (hz (p, m)))

/-- Every actual iterate `S.x k` is strongly measurable (hence measurable). -/
theorem x_stronglyMeasurable (S : HeteroAsyncSGDModel Ω Ξ E P M) (k : ℕ) :
    StronglyMeasurable (S.x k) := by
  have heq : S.x k = fun ω ↦
      S.evalIterOnSlots (S.x₀ ω) (S.worker ω) (fun pm ↦ S.ξ pm.1 pm.2 ω) k := by
    ext ω; rfl
  rw [heq]
  exact S.evalIterOnSlots_comp_stronglyMeasurable S.x₀_stronglyMeasurable
    S.worker_measurable (fun pm ↦ S.ξ_measurable pm.1 pm.2) k

theorem x_measurable (S : HeteroAsyncSGDModel Ω Ξ E P M) (k : ℕ) : Measurable (S.x k) :=
  (S.x_stronglyMeasurable k).measurable

/-- General slot-causality independence: if `(j, m) ∉ I`, then for every `p` and `q`, the
reconstructed iterates `(evalIter I p, evalIter I q, worker)` are jointly independent of
`S.ξ j m`. -/
theorem indepFun_evalIterOnSlots_pair_xi (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {I : Finset (ℕ × Fin M)} (z₀ : Ξ) {j : ℕ} {m : Fin M} (hnot : (j, m) ∉ I) (p q : ℕ) :
    IndepFun
      (fun ω ↦ (S.evalIterOnSlots (S.x₀ ω) (S.worker ω)
          (fun pm ↦ if pm ∈ I then S.ξ pm.1 pm.2 ω else z₀) p,
        S.evalIterOnSlots (S.x₀ ω) (S.worker ω)
          (fun pm ↦ if pm ∈ I then S.ξ pm.1 pm.2 ω else z₀) q,
        S.worker ω))
      (S.ξ j m) P := by
  classical
  have hsep : TopologicalSpace.IsSeparable (Set.range S.x₀) :=
    (stronglyMeasurable_iff_measurable_separable.mp S.x₀_stronglyMeasurable).2
  have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let p₀ : E := S.x₀ (Classical.choice hne)
  let R : Set E := Set.range S.x₀
  have hp₀ : p₀ ∈ R := ⟨Classical.choice hne, rfl⟩
  let clampCl : E × (ℕ → Fin M) × (∀ _r : I, Ξ) → E := fun b ↦
    if b.1 ∈ closure R then b.1 else p₀
  have hclampCl_m : Measurable clampCl :=
    Measurable.ite (measurable_fst isClosed_closure.measurableSet) measurable_fst measurable_const
  have hclampCl_sm : StronglyMeasurable clampCl := by
    rw [stronglyMeasurable_iff_measurable_separable]
    refine ⟨hclampCl_m, hsep.closure.mono ?_⟩
    rintro y ⟨b, rfl⟩
    dsimp [clampCl]
    split_ifs with hb
    · exact hb
    · exact subset_closure hp₀
  have hw_m : Measurable (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦ b.2.1) :=
    measurable_fst.comp measurable_snd
  have hz_m : ∀ pm : ℕ × Fin M,
      Measurable (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦
        if hpm : pm ∈ I then b.2.2 ⟨pm, hpm⟩ else z₀) := by
    intro pm
    by_cases hpm : pm ∈ I
    · have hfn : (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦
          if h : pm ∈ I then b.2.2 ⟨pm, h⟩ else z₀) =
          fun b ↦ b.2.2 ⟨pm, hpm⟩ := by
        ext b; simp [hpm]
      rw [hfn]
      exact (measurable_pi_apply (⟨pm, hpm⟩ : I)).comp (measurable_snd.comp measurable_snd)
    · have hfn : (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦
          if h : pm ∈ I then b.2.2 ⟨pm, h⟩ else z₀) = fun _ ↦ z₀ := by
        ext b; simp [hpm]
      rw [hfn]
      exact measurable_const
  have heval_m : ∀ k, Measurable (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦
      S.evalIterOnSlots (clampCl b) b.2.1
        (fun pm ↦ if hpm : pm ∈ I then b.2.2 ⟨pm, hpm⟩ else z₀) k) :=
    fun k ↦ (S.evalIterOnSlots_comp_stronglyMeasurable hclampCl_sm hw_m hz_m k).measurable
  let Φ : E × (ℕ → Fin M) × (∀ _r : I, Ξ) → E × E × (ℕ → Fin M) := fun b ↦
    (S.evalIterOnSlots (clampCl b) b.2.1
        (fun pm ↦ if hpm : pm ∈ I then b.2.2 ⟨pm, hpm⟩ else z₀) p,
      S.evalIterOnSlots (clampCl b) b.2.1
        (fun pm ↦ if hpm : pm ∈ I then b.2.2 ⟨pm, hpm⟩ else z₀) q,
      b.2.1)
  have hΦ_m : Measurable Φ := (heval_m p).prodMk ((heval_m q).prodMk hw_m)
  have hind := (S.indepFun_slots_of_notMem hnot).comp hΦ_m measurable_id
  have heq : (Φ ∘ fun ω ↦ (S.x₀ ω, S.worker ω, fun r : I ↦ S.ξ r.1.1 r.1.2 ω)) =
      fun ω ↦ (S.evalIterOnSlots (S.x₀ ω) (S.worker ω)
          (fun pm ↦ if pm ∈ I then S.ξ pm.1 pm.2 ω else z₀) p,
        S.evalIterOnSlots (S.x₀ ω) (S.worker ω)
          (fun pm ↦ if pm ∈ I then S.ξ pm.1 pm.2 ω else z₀) q,
        S.worker ω) := by
    ext ω
    · simp only [Function.comp_apply, Φ]
      have hx_mem : S.x₀ ω ∈ closure R := subset_closure ⟨ω, rfl⟩
      have hcl : clampCl (S.x₀ ω, S.worker ω, fun r : I ↦ S.ξ r.1.1 r.1.2 ω) = S.x₀ ω :=
        ite_eq_left_iff.mpr fun h ↦ absurd hx_mem h
      have hmask : (fun pm : ℕ × Fin M ↦
          if hpm : pm ∈ I then S.ξ pm.1 pm.2 ω else z₀) =
          fun pm ↦ if pm ∈ I then S.ξ pm.1 pm.2 ω else z₀ := by
        ext pm; by_cases hpm : pm ∈ I <;> simp [hpm]
      rw [hcl, hmask]
    · simp only [Function.comp_apply, Φ]
      have hx_mem : S.x₀ ω ∈ closure R := subset_closure ⟨ω, rfl⟩
      have hcl : clampCl (S.x₀ ω, S.worker ω, fun r : I ↦ S.ξ r.1.1 r.1.2 ω) = S.x₀ ω :=
        ite_eq_left_iff.mpr fun h ↦ absurd hx_mem h
      have hmask : (fun pm : ℕ × Fin M ↦
          if hpm : pm ∈ I then S.ξ pm.1 pm.2 ω else z₀) =
          fun pm ↦ if pm ∈ I then S.ξ pm.1 pm.2 ω else z₀ := by
        ext pm; by_cases hpm : pm ∈ I <;> simp [hpm]
      rw [hcl, hmask]
    · rfl
  simpa [heq] using hind

/-- For every `p ≤ k` and `m : Fin M`, `(S.x p, S.worker)` is independent of `S.ξ k m` because
`usedSlots (S.worker ω) p ⊆ range p ×ˢ univ` never contains `(k, m)`. -/
theorem indepFun_x_worker_xi_of_le (S : HeteroAsyncSGDModel Ω Ξ E P M) {p k : ℕ}
    (hpk : p ≤ k) (m : Fin M) :
    IndepFun (fun ω ↦ (S.x p ω, S.worker ω)) (S.ξ k m) P := by
  classical
  have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let z₀ : Ξ := S.ξ 0 ⟨0, NeZero.pos M⟩ (Classical.choice hne)
  let I : Finset (ℕ × Fin M) := (Finset.range p) ×ˢ Finset.univ
  have hnot : (k, m) ∉ I := by
    simp [I, Finset.mem_range, show ¬ k < p by omega]
  have hind3 := S.indepFun_evalIterOnSlots_pair_xi z₀ hnot p 0
  have hind2 := hind3.comp
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) measurable_id
  have heq : ((fun abc : E × E × (ℕ → Fin M) ↦ (abc.1, abc.2.2)) ∘
      fun ω ↦ (S.evalIterOnSlots (S.x₀ ω) (S.worker ω)
          (fun pm ↦ if pm ∈ I then S.ξ pm.1 pm.2 ω else z₀) p,
        S.evalIterOnSlots (S.x₀ ω) (S.worker ω)
          (fun pm ↦ if pm ∈ I then S.ξ pm.1 pm.2 ω else z₀) 0,
        S.worker ω)) = fun ω ↦ (S.x p ω, S.worker ω) := by
    ext ω
    · simp only [Function.comp_apply]
      symm
      refine S.x_eq_evalIterOnSlots z₀ fun pm hpm ↦ ?_
      simp only [I, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
      exact fst_lt_of_mem_usedSlots (S.worker ω) hpm
    · rfl
  simpa [heq] using hind2

end HeteroAsyncSGDModel

end Papers.arxiv_2206_07638
