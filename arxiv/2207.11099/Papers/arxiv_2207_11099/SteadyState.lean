module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvin Drent, Poulad Moradi, Joachim Arts,
   "Efficient Emission Reduction Through Dynamic Supply Mode Selection", arXiv:2207.11099,
   https://arxiv.org/abs/2207.11099, DOI: https://doi.org/10.1016/j.ejor.2023.06.004. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11099.Model
public import PaperLib.Probability.MarkovChain.KrylovBogolyubov
public import PaperLib.Probability.Decision.Newsvendor
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Order.Compact

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Dynamic Supply Mode Selection: Stationary Markov Chain, Separability, and Optimal Base-Stock

Formalizes the steady-state stochastic analysis, column generation subproblem structure, and
decomposition of the carbon-priced problem $(\tilde{P})$ from Sections 3.2 and 4 of Melvin Drent,
Poulad Moradi, and Joachim Arts, "Efficient Emission Reduction Through Dynamic Supply Mode
Selection" (`arXiv:2207.11099`).

## Main declarations
- `PipelineSimplex`, `dualIndexSimplexStep`, `dualIndexKernel`,
  `exists_stationary_pipelineMeasure`, `exists_cesaroClusterPt_stationary`: compact convex
  reduced-pipeline state simplex, continuous random-map transition, Feller continuity, and
  existence of stationary invariant probability measures via the Krylov–Bogolyubov theorem.
- `stationaryOvershoot`, `stationaryFastOrder`, `stationarySlowOrder`,
  `stationaryOvershootLaw`, `stationaryFastOrderLaw`, `stationarySlowOrderLaw`,
  `stationary_overshoot_law_indep_baseStockFast`,
  `stationary_fastOrder_law_indep_baseStockFast`,
  `stationary_slowOrder_law_indep_baseStockFast`: Lemma 1, proving
  that stationary overshoot and mode-wise order distributions depend on `Δ` alone and are
  invariant under changes in the fast base-stock level `S_{j,f}`.
- `stationary_expected_slowOrder_eq`, `stationary_expected_slowOrder_eq_div`,
  `stationary_expected_fastOrder_eq`: steady-state order rate identities derived from
  stationarity and Equation (4).
- `productCost`, `productEmission`, `subproblemObj`, `pricedProductCost`,
  `productCost_eq_rvNewsvendorObj_add`, `subproblemObj_eq_rvNewsvendorObj_add`: single-product
  steady-state cost, carbon emissions, column-generation subproblem objective `(SP(j))`, and
  carbon-priced objective reduced via Equation (3) to the
  single-period Newsvendor objective.
- `optimalBaseStockFast`, `optimalBaseStockFast_eq_quantile`,
  `isMinOn_productCost_optimalBaseStockFast`, `isMinOn_subproblemObj_optimalBaseStockFast`,
  `isLeast_minimizers_productCost`, `assortmentPricedCost`, `pricedProblem_decomposes`:
  Lemma 2 critical-fractile characterization of `S_{j,f}^*(Δ_j)` and
  product-by-product decomposition of Problem $(\tilde{P})$ into subproblems `(SP(j))`.

## Source correspondence
- `main.tex`, Section 3.2, Equation (2),
  Equation (3), Equation (4), and Problem
  $(\tilde{P})$ (lines 416–425): `productCost`, `productEmission`, `pricedProductCost`,
  `assortmentPricedCost`, `pricedProblem_decomposes`.
- `main.tex`, Section 4.1 and Section 4.2: `subproblemObj`, `PipelineSimplex`, `dualIndexKernel`,
  `exists_stationary_pipelineMeasure`.
- `main.tex`, Lemma 1 (`\label{lem:seperability}`, lines 470–473):
  `stationaryOvershoot`, `stationaryFastOrder`, `stationarySlowOrder`, `stationaryOvershootLaw`,
  `stationaryFastOrderLaw`, `stationarySlowOrderLaw`,
  `stationary_overshoot_law_indep_baseStockFast`,
  `stationary_fastOrder_law_indep_baseStockFast`,
  `stationary_slowOrder_law_indep_baseStockFast`.
- `main.tex`, Lemma 2 (`\label{lem:optimalS}`, lines 482–488):
  `optimalBaseStockFast`, `optimalBaseStockFast_eq_quantile`,
  `isMinOn_productCost_optimalBaseStockFast`, `isMinOn_subproblemObj_optimalBaseStockFast`,
  `isLeast_minimizers_productCost`.
- `main.tex`, steady-state order rate identities (line 494):
  `stationary_expected_slowOrder_eq`, `stationary_expected_slowOrder_eq_div`,
  `stationary_expected_fastOrder_eq`.

## Formalization Notes
None.
-/

namespace Papers.arxiv_2207_11099

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

public section

/-! ### 1. Compact Convex Pipeline Simplex and Krylov–Bogolyubov Stationarity -/

/-- The compact convex state simplex `{y ∈ ℝ^l | (∀ r, 0 ≤ y r) ∧ ∑ r, y r = Δ}` of reduced
dual-index pipeline states `(O^t, Q_s^t, Q_s^{t-1}, ..., Q_s^{t-l+2})`. -/
@[expose] def PipelineSimplex (l : ℕ) (Δ : ℝ) : Type :=
  {y : Fin l → ℝ // (∀ r, 0 ≤ y r) ∧ ∑ r, y r = Δ}

instance instTopologicalSpacePipelineSimplex (l : ℕ) (Δ : ℝ) :
    TopologicalSpace (PipelineSimplex l Δ) :=
  inferInstanceAs (TopologicalSpace {y : Fin l → ℝ // (∀ r, 0 ≤ y r) ∧ ∑ r, y r = Δ})

instance instT2SpacePipelineSimplex (l : ℕ) (Δ : ℝ) :
    T2Space (PipelineSimplex l Δ) :=
  inferInstanceAs (T2Space {y : Fin l → ℝ // (∀ r, 0 ≤ y r) ∧ ∑ r, y r = Δ})

instance instMeasurableSpacePipelineSimplex (l : ℕ) (Δ : ℝ) :
    MeasurableSpace (PipelineSimplex l Δ) :=
  inferInstanceAs (MeasurableSpace {y : Fin l → ℝ // (∀ r, 0 ≤ y r) ∧ ∑ r, y r = Δ})

instance instBorelSpacePipelineSimplex (l : ℕ) (Δ : ℝ) :
    BorelSpace (PipelineSimplex l Δ) :=
  inferInstanceAs (BorelSpace {y : Fin l → ℝ // (∀ r, 0 ≤ y r) ∧ ∑ r, y r = Δ})

instance instOpensMeasurableSpacePipelineSimplex (l : ℕ) (Δ : ℝ) :
    OpensMeasurableSpace (PipelineSimplex l Δ) :=
  @BorelSpace.opensMeasurable (PipelineSimplex l Δ)
    (instTopologicalSpacePipelineSimplex l Δ)
    (instMeasurableSpacePipelineSimplex l Δ)
    (instBorelSpacePipelineSimplex l Δ)

instance instMetrizableSpacePipelineSimplex (l : ℕ) (Δ : ℝ) :
    TopologicalSpace.MetrizableSpace (PipelineSimplex l Δ) :=
  inferInstanceAs
    (TopologicalSpace.MetrizableSpace {y : Fin l → ℝ // (∀ r, 0 ≤ y r) ∧ ∑ r, y r = Δ})

/-- Componentwise nonnegativity of a reduced pipeline state `y : PipelineSimplex l Δ`. -/
@[simp] theorem PipelineSimplex.val_nonneg {l : ℕ} {Δ : ℝ} (y : PipelineSimplex l Δ)
    (r : Fin l) : 0 ≤ y.1 r :=
  y.2.1 r

/-- Conservation of the base-stock difference `∑ r, y.1 r = Δ` on `PipelineSimplex l Δ`. -/
@[simp] theorem PipelineSimplex.sum_val_eq {l : ℕ} {Δ : ℝ} (y : PipelineSimplex l Δ) :
    ∑ r, y.1 r = Δ :=
  y.2.2

/-- Upper bound `y.1 r ≤ Δ` on every coordinate of `y : PipelineSimplex l Δ`. -/
theorem PipelineSimplex.val_le {l : ℕ} {Δ : ℝ} (y : PipelineSimplex l Δ) (r : Fin l) :
    y.1 r ≤ Δ := by
  calc
    y.1 r ≤ ∑ s, y.1 s :=
      Finset.single_le_sum (fun s _ ↦ y.val_nonneg s) (Finset.mem_univ r)
    _ = Δ := y.sum_val_eq

/-- The carrier set `{y : Fin l → ℝ | (∀ r, 0 ≤ y r) ∧ ∑ r, y r = Δ}` of `PipelineSimplex l Δ`
is convex over `ℝ`. -/
theorem convex_pipelineSimplexSet (l : ℕ) (Δ : ℝ) :
    Convex ℝ {y : Fin l → ℝ | (∀ r, 0 ≤ y r) ∧ ∑ r, y r = Δ} := by
  rintro x ⟨hx0, hxsum⟩ y ⟨hy0, hysum⟩ a b ha hb hab
  refine ⟨fun r ↦ add_nonneg (mul_nonneg ha (hx0 r)) (mul_nonneg hb (hy0 r)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hxsum, hysum]
  linear_combination Δ * hab

/-- The carrier set of `PipelineSimplex l Δ` is closed in `Fin l → ℝ`. -/
theorem isClosed_pipelineSimplexSet (l : ℕ) (Δ : ℝ) :
    IsClosed {y : Fin l → ℝ | (∀ r, 0 ≤ y r) ∧ ∑ r, y r = Δ} := by
  have h1 : IsClosed {y : Fin l → ℝ | ∀ r, 0 ≤ y r} := by
    have heq : {y : Fin l → ℝ | ∀ r, 0 ≤ y r} = ⋂ r : Fin l, {y : Fin l → ℝ | 0 ≤ y r} := by
      ext y; simp
    rw [heq]
    exact isClosed_iInter fun r ↦ isClosed_le continuous_const (continuous_apply r)
  have h2 : IsClosed {y : Fin l → ℝ | ∑ r, y r = Δ} :=
    isClosed_eq (by fun_prop) continuous_const
  exact h1.inter h2

/-- The carrier set of `PipelineSimplex l Δ` is compact in `Fin l → ℝ`. -/
theorem isCompact_pipelineSimplexSet (l : ℕ) (Δ : ℝ) :
    IsCompact {y : Fin l → ℝ | (∀ r, 0 ≤ y r) ∧ ∑ r, y r = Δ} := by
  refine (isCompact_Icc (a := fun _ : Fin l ↦ (0 : ℝ))
    (b := fun _ : Fin l ↦ Δ)).of_isClosed_subset (isClosed_pipelineSimplexSet l Δ) ?_
  rintro y ⟨hy0, hysum⟩
  refine ⟨fun r ↦ hy0 r, fun r ↦ ?_⟩
  calc
    y r ≤ ∑ s, y s := Finset.single_le_sum (fun s _ ↦ hy0 s) (Finset.mem_univ r)
    _ = Δ := hysum

instance instCompactSpacePipelineSimplex (l : ℕ) (Δ : ℝ) : CompactSpace (PipelineSimplex l Δ) :=
  isCompact_iff_compactSpace.mp (isCompact_pipelineSimplexSet l Δ)

/-- Canonical initial reduced pipeline state `(Δ, 0, ..., 0)` in `PipelineSimplex l Δ` for
`[NeZero l]` and `0 ≤ Δ`. -/
def defaultPipelineState {l : ℕ} [NeZero l] {Δ : ℝ} (hΔ : 0 ≤ Δ) : PipelineSimplex l Δ :=
  ⟨fun r ↦ if r.val = 0 then Δ else 0, by
    refine ⟨fun r ↦ ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hΔ
      · exact le_rfl
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro r _ hr0
        have hval : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
        simp [hval]
      · intro hmem
        exact absurd (Finset.mem_univ (0 : Fin l)) hmem⟩

theorem defaultPipelineState_def {l : ℕ} [NeZero l] {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (defaultPipelineState hΔ).1 = fun r : Fin l ↦ if r.val = 0 then Δ else 0 := by
  unfold defaultPipelineState; rfl

@[simp] theorem val_defaultPipelineState {l : ℕ} [NeZero l] {Δ : ℝ} (hΔ : 0 ≤ Δ) (r : Fin l) :
    (defaultPipelineState hΔ).1 r = if r.val = 0 then Δ else 0 :=
  congrFun (defaultPipelineState_def hΔ) r

/-- Nonemptiness of `PipelineSimplex l Δ` whenever `l ≥ 1` (`[NeZero l]`) and `0 ≤ Δ`. -/
theorem nonempty_pipelineSimplex {l : ℕ} [NeZero l] {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Nonempty (PipelineSimplex l Δ) :=
  ⟨defaultPipelineState hΔ⟩

/-- Continuous one-step transition on `PipelineSimplex l Δ` induced by `dualIndexStep` with
nonnegative demand part `max 0 d`. -/
def dualIndexSimplexStep {l : ℕ} [NeZero l] {Δ : ℝ} (_hΔ : 0 ≤ Δ)
    (y : PipelineSimplex l Δ) (d : ℝ) : PipelineSimplex l Δ :=
  ⟨dualIndexStep Δ (max 0 d) y.1,
    ⟨dualIndexStep_nonneg (le_max_left 0 d) y.val_nonneg,
     sum_dualIndexStep_eq Δ (max 0 d) y.1 y.sum_val_eq⟩⟩

theorem dualIndexSimplexStep_def {l : ℕ} [NeZero l] {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (y : PipelineSimplex l Δ) (d : ℝ) :
    (dualIndexSimplexStep hΔ y d).1 = dualIndexStep Δ (max 0 d) y.1 := by
  unfold dualIndexSimplexStep; rfl

@[simp] theorem val_dualIndexSimplexStep {l : ℕ} [NeZero l] {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (y : PipelineSimplex l Δ) (d : ℝ) :
    (dualIndexSimplexStep hΔ y d).1 = dualIndexStep Δ (max 0 d) y.1 :=
  dualIndexSimplexStep_def hΔ y d

/-- For nonnegative realized demand `0 ≤ d`, `dualIndexSimplexStep` agrees coordinatewise with
`dualIndexStep Δ d`. -/
theorem val_dualIndexSimplexStep_of_nonneg {l : ℕ} [NeZero l] {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (y : PipelineSimplex l Δ) {d : ℝ} (hd : 0 ≤ d) :
    (dualIndexSimplexStep hΔ y d).1 = dualIndexStep Δ d y.1 := by
  rw [val_dualIndexSimplexStep, max_eq_right hd]

/-- Joint continuity of `(y, d) ↦ dualIndexSimplexStep hΔ y d` on `PipelineSimplex l Δ × ℝ`. -/
theorem continuous_dualIndexSimplexStep {l : ℕ} [NeZero l] {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Continuous (fun p : PipelineSimplex l Δ × ℝ ↦ dualIndexSimplexStep hΔ p.1 p.2) := by
  refine Continuous.subtype_mk (continuous_pi fun r ↦ ?_) _
  have hy : ∀ s : Fin l, Continuous (fun p : PipelineSimplex l Δ × ℝ ↦ p.1.1 s) :=
    fun s ↦ (continuous_apply s).comp (continuous_subtype_val.comp continuous_fst)
  have hd : Continuous (fun p : PipelineSimplex l Δ × ℝ ↦ max (0 : ℝ) p.2) :=
    continuous_const.max continuous_snd
  simp only [dualIndexStep_def]
  split_ifs with hr0 hl1 hr1
  · exact hy 0
  · exact continuous_const.max (((hy 0).sub hd).add (hy (lastStateIdx l)))
  · exact hd.min ((hy 0).add (hy (lastStateIdx l)))
  · exact hy _

/-- Joint Borel measurability of `(y, d) ↦ dualIndexSimplexStep hΔ y d`. -/
theorem measurable_dualIndexSimplexStep {l : ℕ} [NeZero l] {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Measurable (fun p : PipelineSimplex l Δ × ℝ ↦ dualIndexSimplexStep hΔ p.1 p.2) :=
  (continuous_dualIndexSimplexStep hΔ).measurable

/-- Random-map Markov transition kernel on `PipelineSimplex l Δ` driven by i.i.d. period demand
law `μ_D`. -/
noncomputable def dualIndexKernel (l : ℕ) [NeZero l] {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (μ_D : Measure ℝ) [IsProbabilityMeasure μ_D] :
    Kernel (PipelineSimplex l Δ) (PipelineSimplex l Δ) :=
  ProbabilityTheory.randomMapKernel μ_D
    (fun p : PipelineSimplex l Δ × ℝ ↦ dualIndexSimplexStep hΔ p.1 p.2)
    (measurable_dualIndexSimplexStep hΔ)

theorem dualIndexKernel_def (l : ℕ) [NeZero l] {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (μ_D : Measure ℝ) [IsProbabilityMeasure μ_D] :
    dualIndexKernel l hΔ μ_D =
      ProbabilityTheory.randomMapKernel μ_D
        (fun p : PipelineSimplex l Δ × ℝ ↦ dualIndexSimplexStep hΔ p.1 p.2)
        (measurable_dualIndexSimplexStep hΔ) := by
  unfold dualIndexKernel; rfl

instance instIsMarkovKernelDualIndexKernel (l : ℕ) [NeZero l] {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (μ_D : Measure ℝ) [IsProbabilityMeasure μ_D] :
    IsMarkovKernel (dualIndexKernel l hΔ μ_D) := by
  rw [dualIndexKernel_def]
  infer_instance

@[simp] theorem dualIndexKernel_apply (l : ℕ) [NeZero l] {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (μ_D : Measure ℝ) [IsProbabilityMeasure μ_D] (y : PipelineSimplex l Δ) :
    dualIndexKernel l hΔ μ_D y = μ_D.map (fun d ↦ dualIndexSimplexStep hΔ y d) := by
  rw [dualIndexKernel_def, ProbabilityTheory.randomMapKernel_apply]

/-- `dualIndexKernel l hΔ μ_D` is a Feller transition kernel on `PipelineSimplex l Δ`. -/
theorem isFellerKernel_dualIndexKernel (l : ℕ) [NeZero l] {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (μ_D : Measure ℝ) [IsProbabilityMeasure μ_D] :
    IsFellerKernel (dualIndexKernel l hΔ μ_D) := by
  rw [dualIndexKernel_def]
  exact ProbabilityTheory.isFellerKernel_randomMapKernel_of_continuous μ_D
    (measurable_dualIndexSimplexStep hΔ) (continuous_dualIndexSimplexStep hΔ)

/-- **Existence of a stationary pipeline distribution**: for every `[NeZero l]`, `0 ≤ Δ`, and
demand probability measure `μ_D`, `dualIndexKernel l hΔ μ_D` admits at least one invariant Borel
probability measure `π` on `PipelineSimplex l Δ`. -/
theorem exists_stationary_pipelineMeasure {l : ℕ} [NeZero l] {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (μ_D : Measure ℝ) [IsProbabilityMeasure μ_D] :
    ∃ π : Measure (PipelineSimplex l Δ),
      IsProbabilityMeasure π ∧ (dualIndexKernel l hΔ μ_D).Invariant π := by
  have : Nonempty (PipelineSimplex l Δ) := nonempty_pipelineSimplex hΔ
  have : IsFellerKernel (dualIndexKernel l hΔ μ_D) := isFellerKernel_dualIndexKernel l hΔ μ_D
  exact ProbabilityTheory.exists_invariant_isProbabilityMeasure (dualIndexKernel l hΔ μ_D)

/-- **Cesàro empirical cluster-point stationarity**: every initial distribution `μ₀` on
`PipelineSimplex l Δ` admits a weak cluster point of its Cesàro empirical averages that is
invariant under `dualIndexKernel l hΔ μ_D`. -/
theorem exists_cesaroClusterPt_stationary {l : ℕ} [NeZero l] {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (μ_D : Measure ℝ) [IsProbabilityMeasure μ_D]
    (μ₀ : ProbabilityMeasure (PipelineSimplex l Δ)) :
    ∃ π : ProbabilityMeasure (PipelineSimplex l Δ),
      MapClusterPt π Filter.atTop
        (ProbabilityTheory.cesaroProbMeasure (dualIndexKernel l hΔ μ_D) μ₀) ∧
      (dualIndexKernel l hΔ μ_D).Invariant (π : Measure (PipelineSimplex l Δ)) := by
  have : IsFellerKernel (dualIndexKernel l hΔ μ_D) := isFellerKernel_dualIndexKernel l hΔ μ_D
  exact ProbabilityTheory.exists_mapClusterPt_cesaroProbMeasure_and_invariant
    (dualIndexKernel l hΔ μ_D) μ₀

/-! ### 2. Lemma 1: Stationary Separability in `S_{j,f}` -/

/-- Stationary overshoot random variable `O(y, d) = y_0` on `PipelineSimplex l Δ × ℝ`
(independent of `S_{j,f}`). -/
def stationaryOvershoot {l : ℕ} [NeZero l] {Δ : ℝ} (z : PipelineSimplex l Δ × ℝ) : ℝ :=
  z.1.1 0

theorem stationaryOvershoot_def {l : ℕ} [NeZero l] {Δ : ℝ} :
    (stationaryOvershoot : PipelineSimplex l Δ × ℝ → ℝ) = fun z ↦ z.1.1 0 := by
  unfold stationaryOvershoot; rfl

@[simp] theorem stationaryOvershoot_apply {l : ℕ} [NeZero l] {Δ : ℝ}
    (z : PipelineSimplex l Δ × ℝ) :
    stationaryOvershoot z = z.1.1 0 := by
  rw [stationaryOvershoot_def]

/-- Stationary fast-mode order random variable `Q_f(y, d) = (d - y_0 - y_{l-1})^+` on
`PipelineSimplex l Δ × ℝ` (independent of `S_{j,f}`). -/
def stationaryFastOrder {l : ℕ} [NeZero l] {Δ : ℝ} (z : PipelineSimplex l Δ × ℝ) : ℝ :=
  fastOrderFromState z.2 z.1.1

theorem stationaryFastOrder_def {l : ℕ} [NeZero l] {Δ : ℝ} :
    (stationaryFastOrder : PipelineSimplex l Δ × ℝ → ℝ) =
      fun z ↦ fastOrderFromState z.2 z.1.1 := by
  unfold stationaryFastOrder; rfl

@[simp] theorem stationaryFastOrder_apply {l : ℕ} [NeZero l] {Δ : ℝ}
    (z : PipelineSimplex l Δ × ℝ) :
    stationaryFastOrder z = fastOrderFromState z.2 z.1.1 := by
  rw [stationaryFastOrder_def]

/-- Stationary slow-mode order random variable `Q_s(y, d) = min(d, y_0 + y_{l-1})` on
`PipelineSimplex l Δ × ℝ` (independent of `S_{j,f}`). -/
def stationarySlowOrder {l : ℕ} [NeZero l] {Δ : ℝ} (z : PipelineSimplex l Δ × ℝ) : ℝ :=
  slowOrderFromState z.2 z.1.1

theorem stationarySlowOrder_def {l : ℕ} [NeZero l] {Δ : ℝ} :
    (stationarySlowOrder : PipelineSimplex l Δ × ℝ → ℝ) =
      fun z ↦ slowOrderFromState z.2 z.1.1 := by
  unfold stationarySlowOrder; rfl

@[simp] theorem stationarySlowOrder_apply {l : ℕ} [NeZero l] {Δ : ℝ}
    (z : PipelineSimplex l Δ × ℝ) :
    stationarySlowOrder z = slowOrderFromState z.2 z.1.1 := by
  rw [stationarySlowOrder_def]

theorem continuous_stationaryOvershoot {l : ℕ} [NeZero l] (Δ : ℝ) :
    Continuous (stationaryOvershoot : PipelineSimplex l Δ × ℝ → ℝ) := by
  rw [stationaryOvershoot_def]
  exact (continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)

theorem continuous_stationaryFastOrder {l : ℕ} [NeZero l] (Δ : ℝ) :
    Continuous (stationaryFastOrder : PipelineSimplex l Δ × ℝ → ℝ) := by
  have hy0 : Continuous (fun z : PipelineSimplex l Δ × ℝ ↦ z.1.1 0) :=
    (continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)
  have hyl : Continuous (fun z : PipelineSimplex l Δ × ℝ ↦ z.1.1 (lastStateIdx l)) :=
    (continuous_apply (lastStateIdx l)).comp (continuous_subtype_val.comp continuous_fst)
  simp only [stationaryFastOrder_def, fastOrderFromState_def]
  exact continuous_const.max ((continuous_snd.sub hy0).sub hyl)

theorem continuous_stationarySlowOrder {l : ℕ} [NeZero l] (Δ : ℝ) :
    Continuous (stationarySlowOrder : PipelineSimplex l Δ × ℝ → ℝ) := by
  have hy0 : Continuous (fun z : PipelineSimplex l Δ × ℝ ↦ z.1.1 0) :=
    (continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)
  have hyl : Continuous (fun z : PipelineSimplex l Δ × ℝ ↦ z.1.1 (lastStateIdx l)) :=
    (continuous_apply (lastStateIdx l)).comp (continuous_subtype_val.comp continuous_fst)
  simp only [stationarySlowOrder_def, slowOrderFromState_def]
  exact continuous_snd.min (hy0.add hyl)

/-- Stationary distribution of the overshoot `O_j` under `π × μ_D` (a function of `Δ` only). -/
noncomputable def stationaryOvershootLaw (p : ProductSpec) {Δ : ℝ}
    (π : Measure (PipelineSimplex (p.leadDiff + 1) Δ)) (μ_D : Measure ℝ) : Measure ℝ :=
  (π.prod μ_D).map stationaryOvershoot

theorem stationaryOvershootLaw_def (p : ProductSpec) {Δ : ℝ}
    (π : Measure (PipelineSimplex (p.leadDiff + 1) Δ)) (μ_D : Measure ℝ) :
    stationaryOvershootLaw p π μ_D = (π.prod μ_D).map stationaryOvershoot := by
  unfold stationaryOvershootLaw; rfl

/-- Stationary distribution of the fast-mode order `Q_{j,f}` under `π × μ_D`
(a function of `Δ` only). -/
noncomputable def stationaryFastOrderLaw (p : ProductSpec) {Δ : ℝ}
    (π : Measure (PipelineSimplex (p.leadDiff + 1) Δ)) (μ_D : Measure ℝ) : Measure ℝ :=
  (π.prod μ_D).map stationaryFastOrder

theorem stationaryFastOrderLaw_def (p : ProductSpec) {Δ : ℝ}
    (π : Measure (PipelineSimplex (p.leadDiff + 1) Δ)) (μ_D : Measure ℝ) :
    stationaryFastOrderLaw p π μ_D = (π.prod μ_D).map stationaryFastOrder := by
  unfold stationaryFastOrderLaw; rfl

/-- Stationary distribution of the slow-mode order `Q_{j,s}` under `π × μ_D`
(a function of `Δ` only). -/
noncomputable def stationarySlowOrderLaw (p : ProductSpec) {Δ : ℝ}
    (π : Measure (PipelineSimplex (p.leadDiff + 1) Δ)) (μ_D : Measure ℝ) : Measure ℝ :=
  (π.prod μ_D).map stationarySlowOrder

theorem stationarySlowOrderLaw_def (p : ProductSpec) {Δ : ℝ}
    (π : Measure (PipelineSimplex (p.leadDiff + 1) Δ)) (μ_D : Measure ℝ) :
    stationarySlowOrderLaw p π μ_D = (π.prod μ_D).map stationarySlowOrder := by
  unfold stationarySlowOrderLaw; rfl

/-- **Lemma 1 (`\label{lem:seperability}`, overshoot law invariance)**: for any stochastic demand
process `D : Ω → ℕ → ℝ` and initial inventory offset `initOffset`, the distribution of the
overshoot `O^t_j` at every period `t` is invariant under changing `S_{j,f}`. -/
theorem stationary_overshoot_law_indep_baseStockFast {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (p : ProductSpec) (S_f₁ S_f₂ Δ initOffset : ℝ)
    (D : Ω → ℕ → ℝ) (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) (t : ℕ) :
    P.map (fun ω ↦ overshootSeq p S_f₂ Δ (D ω) (S_f₂ + initOffset) initFast initSlow t) =
      P.map (fun ω ↦ overshootSeq p S_f₁ Δ (D ω) (S_f₁ + initOffset) initFast initSlow t) := by
  congr 1
  ext ω
  exact overshoot_indep_baseStockFast p S_f₁ S_f₂ Δ (D ω) (by ring) initFast initSlow t

/-- **Lemma 1 (`\label{lem:seperability}`, fast-order law invariance)**: the distribution of the
fast-mode shipment size `Q^t_{j,f}` at every period `t` is invariant under changing `S_{j,f}`. -/
theorem stationary_fastOrder_law_indep_baseStockFast {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (p : ProductSpec) (S_f₁ S_f₂ Δ initOffset : ℝ)
    (D : Ω → ℕ → ℝ) (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) (t : ℕ) :
    P.map (fun ω ↦ fastOrderSeq p S_f₂ Δ (D ω) (S_f₂ + initOffset) initFast initSlow t) =
      P.map (fun ω ↦ fastOrderSeq p S_f₁ Δ (D ω) (S_f₁ + initOffset) initFast initSlow t) := by
  congr 1
  ext ω
  exact fastOrder_indep_baseStockFast p S_f₁ S_f₂ Δ (D ω) (by ring) initFast initSlow t

/-- **Lemma 1 (`\label{lem:seperability}`, slow-order law invariance)**: the distribution of the
slow-mode shipment size `Q^t_{j,s}` at every period `t` is invariant under changing `S_{j,f}`. -/
theorem stationary_slowOrder_law_indep_baseStockFast {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (p : ProductSpec) (S_f₁ S_f₂ Δ initOffset : ℝ)
    (D : Ω → ℕ → ℝ) (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) (t : ℕ) :
    P.map (fun ω ↦ slowOrderSeq p S_f₂ Δ (D ω) (S_f₂ + initOffset) initFast initSlow t) =
      P.map (fun ω ↦ slowOrderSeq p S_f₁ Δ (D ω) (S_f₁ + initOffset) initFast initSlow t) := by
  congr 1
  ext ω
  exact slowOrder_indep_baseStockFast p S_f₁ S_f₂ Δ (D ω) (by ring) initFast initSlow t

/-! ### 3. Steady-State Order Rate Identities (Equation (4) and Line 494) -/

/-- Integrability of `stationaryOvershoot` under `π.prod μ_D`. -/
theorem integrable_stationaryOvershoot {l : ℕ} [NeZero l] {Δ : ℝ}
    (π : Measure (PipelineSimplex l Δ)) [IsProbabilityMeasure π]
    (μ_D : Measure ℝ) [IsProbabilityMeasure μ_D] :
    Integrable (stationaryOvershoot : PipelineSimplex l Δ × ℝ → ℝ) (π.prod μ_D) := by
  refine Integrable.of_bound (continuous_stationaryOvershoot Δ).aestronglyMeasurable Δ ?_
  refine Filter.Eventually.of_forall fun z ↦ ?_
  rw [Real.norm_eq_abs, stationaryOvershoot_apply, abs_of_nonneg (z.1.val_nonneg 0)]
  exact z.1.val_le 0

/-- Integrability of `stationarySlowOrder` under `π.prod μ_D` when `μ_D` is supported on
`[0, ∞)`. -/
theorem integrable_stationarySlowOrder {l : ℕ} [NeZero l] {Δ : ℝ}
    (π : Measure (PipelineSimplex l Δ)) [IsProbabilityMeasure π]
    (μ_D : Measure ℝ) [IsProbabilityMeasure μ_D] (hD_nonneg : ∀ᵐ d ∂μ_D, 0 ≤ d) :
    Integrable (stationarySlowOrder : PipelineSimplex l Δ × ℝ → ℝ) (π.prod μ_D) := by
  refine Integrable.of_bound (continuous_stationarySlowOrder Δ).aestronglyMeasurable (2 * Δ) ?_
  have hae : ∀ᵐ z : PipelineSimplex l Δ × ℝ ∂(π.prod μ_D), 0 ≤ z.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := π) (ν := μ_D)).ae hD_nonneg
  filter_upwards [hae] with z hz
  have hnonneg : 0 ≤ stationarySlowOrder z :=
    slowOrderFromState_nonneg hz (add_nonneg (z.1.val_nonneg 0) (z.1.val_nonneg (lastStateIdx l)))
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, stationarySlowOrder_apply, slowOrderFromState_apply]
  exact min_le_of_right_le (by linarith [z.1.val_le 0, z.1.val_le (lastStateIdx l)])

private lemma continuous_pipelineCoord {l : ℕ} (Δ : ℝ) (r : Fin l) :
    Continuous (fun y : PipelineSimplex l Δ ↦ y.1 r) :=
  (continuous_apply r).comp continuous_subtype_val

private lemma coord_integral_eq_prod_step {l : ℕ} [NeZero l] {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {π : Measure (PipelineSimplex l Δ)}
    {μ_D : Measure ℝ} [IsProbabilityMeasure μ_D]
    (hstat : (dualIndexKernel l hΔ μ_D).Invariant π) (r : Fin l) :
    ∫ y, y.1 r ∂π = ∫ z, (dualIndexSimplexStep hΔ z.1 z.2).1 r ∂(π.prod μ_D) := by
  have hmap : (π.prod μ_D).map
      (fun z : PipelineSimplex l Δ × ℝ ↦ dualIndexSimplexStep hΔ z.1 z.2) = π :=
    (ProbabilityTheory.randomMapKernel_invariant_iff μ_D
      (fun z : PipelineSimplex l Δ × ℝ ↦ dualIndexSimplexStep hΔ z.1 z.2)
      (measurable_dualIndexSimplexStep hΔ) π).mp hstat
  calc
    ∫ y, y.1 r ∂π =
        ∫ y, y.1 r ∂((π.prod μ_D).map
          (fun z : PipelineSimplex l Δ × ℝ ↦ dualIndexSimplexStep hΔ z.1 z.2)) := by
      rw [hmap]
    _ = ∫ z, (dualIndexSimplexStep hΔ z.1 z.2).1 r ∂(π.prod μ_D) :=
      integral_map (measurable_dualIndexSimplexStep hΔ).aemeasurable
        (continuous_pipelineCoord Δ r).aestronglyMeasurable

private lemma integral_prod_fst_of_integrable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β} [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf : Integrable f μ) :
    ∫ z : α × β, f z.1 ∂(μ.prod ν) = ∫ x, f x ∂μ := by
  rw [MeasureTheory.integral_prod (fun z : α × β ↦ f z.1) (hf.comp_fst ν)]
  simp [integral_const, probReal_univ]

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, integral_zero]
    exact ⟨integrable_zero α ℝ μ, trivial⟩
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hfs_int, hfs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    refine ⟨hfa.add hfs_int, ?_⟩
    rw [integral_add hfa hfs_int, Finset.sum_insert ha, hfs_eq]

/-- **Steady-state slow-mode order rate identity (multiplicative form, line 494)**: under any
stationary probability measure `π` on `PipelineSimplex (p.leadDiff + 1) Δ` and nonnegative
demand law `μ_D`, `l_j * E[Q_{j,s}] = Δ_j - E[O_j]`. -/
theorem stationary_expected_slowOrder_eq (p : ProductSpec) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {π : Measure (PipelineSimplex (p.leadDiff + 1) Δ)} [IsProbabilityMeasure π]
    {μ_D : Measure ℝ} [IsProbabilityMeasure μ_D] (hD_nonneg : ∀ᵐ d ∂μ_D, 0 ≤ d)
    (hstat : (dualIndexKernel (p.leadDiff + 1) hΔ μ_D).Invariant π) :
    (p.leadDiff : ℝ) * ∫ z, stationarySlowOrder z ∂(π.prod μ_D) =
      Δ - ∫ z, stationaryOvershoot z ∂(π.prod μ_D) := by
  have hl2 : 2 ≤ p.leadDiff + 1 := Nat.succ_le_succ p.one_le_leadDiff
  have hae_d : ∀ᵐ z : PipelineSimplex (p.leadDiff + 1) Δ × ℝ ∂(π.prod μ_D), 0 ≤ z.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := π) (ν := μ_D)).ae hD_nonneg
  have hcoord_int : ∀ r : Fin (p.leadDiff + 1),
      Integrable (fun y : PipelineSimplex (p.leadDiff + 1) Δ ↦ y.1 r) π := fun r ↦
    Integrable.of_bound (continuous_pipelineCoord Δ r).aestronglyMeasurable Δ
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (y.val_nonneg r)]
        exact y.val_le r)
  have h_one : ∫ y, y.1 ⟨1, hl2⟩ ∂π = ∫ z, stationarySlowOrder z ∂(π.prod μ_D) := by
    rw [coord_integral_eq_prod_step hΔ hstat ⟨1, hl2⟩]
    refine integral_congr_ae ?_
    filter_upwards [hae_d] with z hz
    rw [val_dualIndexSimplexStep_of_nonneg hΔ z.1 hz, dualIndexStep_one hl2,
      stationarySlowOrder_apply, slowOrderFromState_apply]
  have h_shift : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkl : k + 1 < p.leadDiff + 1),
      ∫ y, y.1 ⟨k + 1, hkl⟩ ∂π = ∫ y, y.1 ⟨k, Nat.lt_of_succ_lt hkl⟩ ∂π := by
    intro k hk1 hkl
    rw [coord_integral_eq_prod_step hΔ hstat ⟨k + 1, hkl⟩]
    have hae_eq :
        (fun z : PipelineSimplex (p.leadDiff + 1) Δ × ℝ ↦
          (dualIndexSimplexStep hΔ z.1 z.2).1 ⟨k + 1, hkl⟩) =ᵐ[π.prod μ_D]
        fun z ↦ z.1.1 ⟨k, Nat.lt_of_succ_lt hkl⟩ := by
      filter_upwards [hae_d] with z hz
      rw [val_dualIndexSimplexStep_of_nonneg hΔ z.1 hz, dualIndexStep_succ _ _ _ hk1 hkl]
    rw [integral_congr_ae hae_eq,
      integral_prod_fst_of_integrable (hcoord_int ⟨k, Nat.lt_of_succ_lt hkl⟩)]
  have h_all_slow : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkl : k < p.leadDiff + 1),
      ∫ y, y.1 ⟨k, hkl⟩ ∂π = ∫ z, stationarySlowOrder z ∂(π.prod μ_D) := by
    intro k hk1 hkl
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    induction m with
    | zero => exact h_one
    | succ m ihm =>
      rw [h_shift (m + 1) (by omega) hkl]
      exact ihm (by omega) (Nat.lt_of_succ_lt hkl)
  have h_zero : ∫ y, y.1 0 ∂π = ∫ z, stationaryOvershoot z ∂(π.prod μ_D) :=
    (integral_prod_fst_of_integrable (hcoord_int 0)).symm
  have h_sum : ∑ r : Fin (p.leadDiff + 1), ∫ y, y.1 r ∂π = Δ := by
    rw [← (integral_finset_sum_fun π Finset.univ _ fun r _ ↦ hcoord_int r).2]
    have heq : (fun y : PipelineSimplex (p.leadDiff + 1) Δ ↦
        ∑ r : Fin (p.leadDiff + 1), y.1 r) = fun _ ↦ Δ :=
      funext fun y ↦ y.sum_val_eq
    rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [Fin.sum_univ_succ, h_zero] at h_sum
  have htail_sum :
      ∑ i : Fin p.leadDiff, ∫ y, y.1 i.succ ∂π =
        (p.leadDiff : ℝ) * ∫ z, stationarySlowOrder z ∂(π.prod μ_D) := by
    have hterm : ∀ i : Fin p.leadDiff,
        ∫ y, y.1 i.succ ∂π = ∫ z, stationarySlowOrder z ∂(π.prod μ_D) := fun i ↦
      h_all_slow (i.val + 1) (by omega) i.succ.isLt
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- **Steady-state slow-mode order rate identity (division form, line 494)**:
`E[Q_{j,s}] = (Δ_j - E[O_j]) / l_j`. -/
theorem stationary_expected_slowOrder_eq_div (p : ProductSpec) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {π : Measure (PipelineSimplex (p.leadDiff + 1) Δ)} [IsProbabilityMeasure π]
    {μ_D : Measure ℝ} [IsProbabilityMeasure μ_D] (hD_nonneg : ∀ᵐ d ∂μ_D, 0 ≤ d)
    (hstat : (dualIndexKernel (p.leadDiff + 1) hΔ μ_D).Invariant π) :
    ∫ z, stationarySlowOrder z ∂(π.prod μ_D) =
      (Δ - ∫ z, stationaryOvershoot z ∂(π.prod μ_D)) / (p.leadDiff : ℝ) := by
  have hne : (p.leadDiff : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p.leadDiff)
  rw [eq_div_iff hne, mul_comm]
  exact stationary_expected_slowOrder_eq p hΔ hD_nonneg hstat

/-- **Steady-state fast-mode order rate identity (line 494)**: under backlogging and finite mean
demand `E[D_j] < ∞`, `E[Q_{j,f}] = E[D_j] - E[Q_{j,s}]`. -/
theorem stationary_expected_fastOrder_eq (p : ProductSpec) {Δ : ℝ}
    (π : Measure (PipelineSimplex (p.leadDiff + 1) Δ)) [IsProbabilityMeasure π]
    (μ_D : Measure ℝ) [IsProbabilityMeasure μ_D]
    (hD_nonneg : ∀ᵐ d ∂μ_D, 0 ≤ d) (hD_int : Integrable id μ_D) :
    ∫ z, stationaryFastOrder z ∂(π.prod μ_D) =
      (∫ d, d ∂μ_D) - ∫ z, stationarySlowOrder z ∂(π.prod μ_D) := by
  have hqs_int : Integrable
      (stationarySlowOrder : PipelineSimplex (p.leadDiff + 1) Δ × ℝ → ℝ) (π.prod μ_D) :=
    integrable_stationarySlowOrder π μ_D hD_nonneg
  have hz2_int : Integrable (fun z : PipelineSimplex (p.leadDiff + 1) Δ × ℝ ↦ z.2)
      (π.prod μ_D) :=
    hD_int.comp_snd π
  have hqf_int : Integrable
      (stationaryFastOrder : PipelineSimplex (p.leadDiff + 1) Δ × ℝ → ℝ) (π.prod μ_D) := by
    have heq : (stationaryFastOrder : PipelineSimplex (p.leadDiff + 1) Δ × ℝ → ℝ) =
        fun z ↦ z.2 - stationarySlowOrder z := by
      ext z
      rw [stationaryFastOrder_apply, stationarySlowOrder_apply]
      linarith [fastOrderFromState_add_slowOrderFromState z.2 z.1.1]
    rw [heq]
    exact hz2_int.sub hqs_int
  have hsum : (∫ z, stationaryFastOrder z ∂(π.prod μ_D)) +
      (∫ z, stationarySlowOrder z ∂(π.prod μ_D)) = ∫ d, d ∂μ_D := by
    rw [← integral_add hqf_int hqs_int]
    have heq : (fun z : PipelineSimplex (p.leadDiff + 1) Δ × ℝ ↦
        stationaryFastOrder z + stationarySlowOrder z) = fun z ↦ z.2 := by
      ext z
      rw [stationaryFastOrder_apply, stationarySlowOrder_apply]
      exact fastOrderFromState_add_slowOrderFromState z.2 z.1.1
    rw [heq, MeasureTheory.integral_prod (fun z : PipelineSimplex (p.leadDiff + 1) Δ × ℝ ↦ z.2)
      hz2_int]
    simp [integral_const, probReal_univ]
  linarith

/-! ### 4. Single-Product Cost, Emissions, Subproblem `(SP(j))`, and Newsvendor Reduction -/

/-- Single-product steady-state expected holding, backlog, and ordering cost `C_j(S_{j,f}, Δ_j)`
evaluated via Equation (3). -/
noncomputable def productCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D_lead O : Ω → ℝ) (p : ProductSpec) (S_f q_f q_s : ℝ) : ℝ :=
  p.holdingCost * ∫ ω, max (S_f - (D_lead ω - O ω)) 0 ∂P +
    p.penaltyCost * ∫ ω, max ((D_lead ω - O ω) - S_f) 0 ∂P +
    p.costFast * q_f + p.costSlow * q_s

theorem productCost_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D_lead O : Ω → ℝ) (p : ProductSpec) (S_f q_f q_s : ℝ) :
    productCost P D_lead O p S_f q_f q_s =
      p.holdingCost * ∫ ω, max (S_f - (D_lead ω - O ω)) 0 ∂P +
        p.penaltyCost * ∫ ω, max ((D_lead ω - O ω) - S_f) 0 ∂P +
        p.costFast * q_f + p.costSlow * q_s := by
  unfold productCost; rfl

/-- Single-product steady-state expected carbon emissions `E_j(S_{j,f}, Δ_j)`. -/
def productEmission (p : ProductSpec) (q_f q_s : ℝ) : ℝ :=
  p.emissionFast * q_f + p.emissionSlow * q_s

theorem productEmission_def (p : ProductSpec) (q_f q_s : ℝ) :
    productEmission p q_f q_s = p.emissionFast * q_f + p.emissionSlow * q_s := by
  unfold productEmission; rfl

@[simp] theorem productEmission_apply (p : ProductSpec) (q_f q_s : ℝ) :
    productEmission p q_f q_s = p.emissionFast * q_f + p.emissionSlow * q_s := by
  rw [productEmission_def]

/-- Column generation subproblem objective `(SP(j))` at dual multipliers `(η, υ_j)`. -/
noncomputable def subproblemObj {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D_lead O : Ω → ℝ) (p : ProductSpec) (η υ S_f q_f q_s : ℝ) : ℝ :=
  productCost P D_lead O p S_f q_f q_s - η * productEmission p q_f q_s - υ

theorem subproblemObj_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D_lead O : Ω → ℝ) (p : ProductSpec) (η υ S_f q_f q_s : ℝ) :
    subproblemObj P D_lead O p η υ S_f q_f q_s =
      productCost P D_lead O p S_f q_f q_s - η * productEmission p q_f q_s - υ := by
  unfold subproblemObj; rfl

/-- Carbon-priced single-product expected cost `\tilde{C}_j` at carbon price `c^e`
(Problem `(\tilde{P})`). -/
noncomputable def pricedProductCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D_lead O : Ω → ℝ) (p : ProductSpec) (c_e S_f q_f q_s : ℝ) : ℝ :=
  productCost P D_lead O p S_f q_f q_s + c_e * productEmission p q_f q_s

theorem pricedProductCost_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D_lead O : Ω → ℝ) (p : ProductSpec) (c_e S_f q_f q_s : ℝ) :
    pricedProductCost P D_lead O p c_e S_f q_f q_s =
      productCost P D_lead O p S_f q_f q_s + c_e * productEmission p q_f q_s := by
  unfold pricedProductCost; rfl

/-- **Newsvendor reduction of single-product cost**: `productCost` splits into
`ProbabilityTheory.rvNewsvendorObj P (fun ω ↦ D_lead ω - O ω) p.holdingCost p.penaltyCost S_f`
plus an `S_f`-independent ordering cost term. -/
theorem productCost_eq_rvNewsvendorObj_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {D_lead O : Ω → ℝ}
    (hLO : Integrable (fun ω ↦ D_lead ω - O ω) P) (p : ProductSpec) (S_f q_f q_s : ℝ) :
    productCost P D_lead O p S_f q_f q_s =
      ProbabilityTheory.rvNewsvendorObj P (fun ω ↦ D_lead ω - O ω)
        p.holdingCost p.penaltyCost S_f +
        (p.costFast * q_f + p.costSlow * q_s) := by
  rw [productCost_def,
    ProbabilityTheory.rvNewsvendorObj_eq_add hLO p.holdingCost p.penaltyCost S_f]
  ring

/-- **Newsvendor reduction of column-generation subproblem `(SP(j))`**: `subproblemObj` splits
into `rvNewsvendorObj` plus an `S_f`-independent reduced-order-cost term. -/
theorem subproblemObj_eq_rvNewsvendorObj_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {D_lead O : Ω → ℝ}
    (hLO : Integrable (fun ω ↦ D_lead ω - O ω) P) (p : ProductSpec)
    (η υ S_f q_f q_s : ℝ) :
    subproblemObj P D_lead O p η υ S_f q_f q_s =
      ProbabilityTheory.rvNewsvendorObj P (fun ω ↦ D_lead ω - O ω)
        p.holdingCost p.penaltyCost S_f +
        ((p.costFast - η * p.emissionFast) * q_f +
          (p.costSlow - η * p.emissionSlow) * q_s - υ) := by
  rw [subproblemObj_def, productCost_eq_rvNewsvendorObj_add hLO, productEmission_apply]
  ring

/-- Carbon-priced single-product cost coincides with the column-generation subproblem `(SP(j))`
evaluated at `η = -c_e` and `υ = 0`. -/
theorem pricedProductCost_eq_subproblemObj {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D_lead O : Ω → ℝ) (p : ProductSpec) (c_e S_f q_f q_s : ℝ) :
    pricedProductCost P D_lead O p c_e S_f q_f q_s =
      subproblemObj P D_lead O p (-c_e) 0 S_f q_f q_s := by
  rw [pricedProductCost_def, subproblemObj_def]
  ring

/-! ### 5. Lemma 2: Optimal Fast Base-Stock Level and `(\tilde{P})` -/

/-- Optimal fast-mode base-stock level `S_{j,f}^*(Δ_j)` from Lemma 2:
the lower critical-fractile quantile `inf {S | p_j / (p_j + h_j) ≤ P(L_eff ≤ S)}`. -/
noncomputable def optimalBaseStockFast {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (L_eff : Ω → ℝ) (p : ProductSpec) : ℝ :=
  sInf {S : ℝ | p.penaltyCost / (p.penaltyCost + p.holdingCost) ≤ P.real {ω | L_eff ω ≤ S}}

theorem optimalBaseStockFast_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (L_eff : Ω → ℝ) (p : ProductSpec) :
    optimalBaseStockFast P L_eff p =
      sInf {S : ℝ | p.penaltyCost / (p.penaltyCost + p.holdingCost) ≤
        P.real {ω | L_eff ω ≤ S}} := by
  unfold optimalBaseStockFast; rfl

@[simp] theorem optimalBaseStockFast_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (L_eff : Ω → ℝ) (p : ProductSpec) :
    optimalBaseStockFast P L_eff p =
      sInf {S : ℝ | p.penaltyCost / (p.penaltyCost + p.holdingCost) ≤
        P.real {ω | L_eff ω ≤ S}} := by
  rw [optimalBaseStockFast_def]

/-- `optimalBaseStockFast P L_eff p` coincides with the pushforward measure quantile
`(P.map L_eff).quantile (ProbabilityTheory.criticalFractile p.holdingCost p.penaltyCost)`. -/
theorem optimalBaseStockFast_eq_quantile {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L_eff : Ω → ℝ} (hL : Integrable L_eff P) (p : ProductSpec) :
    optimalBaseStockFast P L_eff p =
      (P.map L_eff).quantile
        (ProbabilityTheory.criticalFractile p.holdingCost p.penaltyCost) := by
  rw [optimalBaseStockFast_apply, ProbabilityTheory.map_quantile_criticalFractile_eq_sInf hL]

/-- **Lemma 2 (`\label{lem:optimalS}`, global optimality for `productCost`)**: for fixed `Δ_j`
(hence fixed overshoot `O` and order rates `q_f, q_s`), `optimalBaseStockFast P (D_lead - O) p`
globally minimizes `S_f ↦ productCost P D_lead O p S_f q_f q_s` on `ℝ`. -/
theorem isMinOn_productCost_optimalBaseStockFast {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D_lead O : Ω → ℝ}
    (hLO : Integrable (fun ω ↦ D_lead ω - O ω) P) (p : ProductSpec) (q_f q_s : ℝ) :
    IsMinOn (fun S_f ↦ productCost P D_lead O p S_f q_f q_s) Set.univ
      (optimalBaseStockFast P (fun ω ↦ D_lead ω - O ω) p) := by
  intro S_f _
  simp only [Set.mem_ofPred_eq]
  rw [productCost_eq_rvNewsvendorObj_add hLO, productCost_eq_rvNewsvendorObj_add hLO,
    optimalBaseStockFast_eq_quantile hLO]
  have hmin := ProbabilityTheory.isMinOn_rvNewsvendorObj_quantile hLO
    p.holdingCost_pos p.penaltyCost_pos (Set.mem_univ S_f)
  simp only [Set.mem_ofPred_eq] at hmin
  linarith

/-- **Lemma 2 (`\label{lem:optimalS}`, global optimality for `(SP(j))`)**:
`optimalBaseStockFast P (D_lead - O) p` globally minimizes the column-generation subproblem
objective `S_f ↦ subproblemObj P D_lead O p η υ S_f q_f q_s` on `ℝ`. -/
theorem isMinOn_subproblemObj_optimalBaseStockFast {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D_lead O : Ω → ℝ}
    (hLO : Integrable (fun ω ↦ D_lead ω - O ω) P) (p : ProductSpec)
    (η υ q_f q_s : ℝ) :
    IsMinOn (fun S_f ↦ subproblemObj P D_lead O p η υ S_f q_f q_s) Set.univ
      (optimalBaseStockFast P (fun ω ↦ D_lead ω - O ω) p) := by
  intro S_f _
  simp only [Set.mem_ofPred_eq]
  rw [subproblemObj_eq_rvNewsvendorObj_add hLO, subproblemObj_eq_rvNewsvendorObj_add hLO,
    optimalBaseStockFast_eq_quantile hLO]
  have hmin := ProbabilityTheory.isMinOn_rvNewsvendorObj_quantile hLO
    p.holdingCost_pos p.penaltyCost_pos (Set.mem_univ S_f)
  simp only [Set.mem_ofPred_eq] at hmin
  linarith

/-- **Lemma 2 (`\label{lem:optimalS}`, least global minimizer)**:
`optimalBaseStockFast P (D_lead - O) p` is the least element of the set of global minimizers
of `S_f ↦ productCost P D_lead O p S_f q_f q_s`. -/
theorem isLeast_minimizers_productCost {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D_lead O : Ω → ℝ}
    (hLO : Integrable (fun ω ↦ D_lead ω - O ω) P) (p : ProductSpec) (q_f q_s : ℝ) :
    IsLeast {S_f : ℝ | IsMinOn (fun S ↦ productCost P D_lead O p S q_f q_s) Set.univ S_f}
      (optimalBaseStockFast P (fun ω ↦ D_lead ω - O ω) p) := by
  have hset :
      {S_f : ℝ | IsMinOn (fun S ↦ productCost P D_lead O p S q_f q_s) Set.univ S_f} =
      {S_f : ℝ | IsMinOn (ProbabilityTheory.rvNewsvendorObj P (fun ω ↦ D_lead ω - O ω)
        p.holdingCost p.penaltyCost) Set.univ S_f} := by
    ext S_f
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h S hS
    · have h' := h hS
      simp only [Set.mem_ofPred_eq] at h' ⊢
      rw [productCost_eq_rvNewsvendorObj_add hLO, productCost_eq_rvNewsvendorObj_add hLO] at h'
      linarith
    · have h' := h hS
      simp only [Set.mem_ofPred_eq] at h' ⊢
      rw [productCost_eq_rvNewsvendorObj_add hLO, productCost_eq_rvNewsvendorObj_add hLO]
      linarith
  rw [hset, optimalBaseStockFast_eq_quantile hLO]
  exact ProbabilityTheory.isLeast_minimizers_rvNewsvendorObj hLO
    p.holdingCost_pos p.penaltyCost_pos

/-- Total carbon-priced assortment cost `\tilde{C}(S_f, Δ)` in Problem `(\tilde{P})`
(lines 416–424 of `main.tex`). -/
noncomputable def assortmentPricedCost {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D_lead O : J → Ω → ℝ) (A : AssortmentSpec J) (c_e : ℝ)
    (S_f q_f q_s : J → ℝ) : ℝ :=
  ∑ j : J, pricedProductCost P (D_lead j) (O j) (A.product j) c_e (S_f j) (q_f j) (q_s j)

theorem assortmentPricedCost_def {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D_lead O : J → Ω → ℝ) (A : AssortmentSpec J) (c_e : ℝ)
    (S_f q_f q_s : J → ℝ) :
    assortmentPricedCost P D_lead O A c_e S_f q_f q_s =
      ∑ j : J, pricedProductCost P (D_lead j) (O j) (A.product j) c_e
        (S_f j) (q_f j) (q_s j) := by
  unfold assortmentPricedCost; rfl

/-- **Product-by-product decomposition of Problem `(\tilde{P})`** (lines 420–425 of `main.tex`):
the assortment-wide carbon-priced objective `\tilde{C}` equals the sum over `j ∈ J` of the
column-generation subproblems `(SP(j))` at duals `η = -c^e` and `υ_j = 0`, so product-wise
subproblem minimizers assemble into a global minimizer of Problem `(\tilde{P})`. -/
theorem pricedProblem_decomposes {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D_lead : J → Ω → ℝ) (O : J → ℝ → Ω → ℝ) (A : AssortmentSpec J) (c_e : ℝ)
    (q_f q_s : J → ℝ → ℝ) {S_f_star Δ_star : J → ℝ}
    (hsub : ∀ (j : J) (S_j Δ_j : ℝ), 0 ≤ Δ_j →
      subproblemObj P (D_lead j) (O j (Δ_star j)) (A.product j) (-c_e) 0
        (S_f_star j) (q_f j (Δ_star j)) (q_s j (Δ_star j)) ≤
      subproblemObj P (D_lead j) (O j Δ_j) (A.product j) (-c_e) 0
        S_j (q_f j Δ_j) (q_s j Δ_j)) :
    ∀ (S_f Δ : J → ℝ), (∀ j, 0 ≤ Δ j) →
      assortmentPricedCost P D_lead (fun j ↦ O j (Δ_star j)) A c_e
        S_f_star (fun j ↦ q_f j (Δ_star j)) (fun j ↦ q_s j (Δ_star j)) ≤
      assortmentPricedCost P D_lead (fun j ↦ O j (Δ j)) A c_e
        S_f (fun j ↦ q_f j (Δ j)) (fun j ↦ q_s j (Δ j)) := by
  intro S_f Δ hΔ
  simp only [assortmentPricedCost_def, pricedProductCost_eq_subproblemObj]
  exact Finset.sum_le_sum fun j _ ↦ hsub j (S_f j) (Δ j) (hΔ j)

end

end Papers.arxiv_2207_11099
