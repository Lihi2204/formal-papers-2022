module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James G Ronan, "Markov Kernels in Optimal
   Transport via Extending c-Cyclic Monotonicity", arXiv:2210.03776 (v1),
   https://arxiv.org/abs/2210.03776. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.MeasureTheory.OptimalTransport.Cost.BoundedBelow
public import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.MeasureTheory.OptimalTransport.Duality.CyclicalMonotonicity
import TauCeti.MeasureTheory.OptimalTransport.Duality.SchachermayerTeichmann
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic

/-!
# Optimal Transport Background and Inheritance by Absolutely Continuous Measures

This module formalizes Sections 2 and 3 of James G. Ronan, *Markov Kernels in Optimal Transport
via Extending $c$-Cyclic Monotonicity* (`arXiv:2210.03776v1`), under standard Lean axioms.

Section 2 reviews the primal Kantorovich functional, existence of optimal couplings for lower
semicontinuous costs bounded below on Polish probability spaces, inheritance of optimality (and
uniqueness) under measure restriction and renormalization, $c$-cyclic monotonicity, and the
equivalence between primal optimality, $c$-cyclic monotonicity, and concentration on a measurable
$c$-cyclically monotone set.

Section 3 introduces the moment-restricted probability classes $\mathscr{P}_c(X)$ and establishes
that probability measures absolutely continuous with respect to an optimal coupling inherit
optimality between their marginals. As applications, reweighting an optimal coupling by a
Radon–Nikodym derivative $f = \mathrm{d}\eta / \mathrm{d}\mu$ produces an optimal coupling out of
$\eta$ whenever either $f$ is essentially bounded above or the cost satisfies an affine upper bound
in $c_X$ on a $c$-cyclically monotone supporting set.

## Main declarations

* `Papers.arxiv_2210_03776.ennrealCost` and `Papers.arxiv_2210_03776.kantorovichFunctional`:
  extended-nonnegative cost $\mathrm{ofReal}(c(z))$ and Kantorovich cost functional $C(\gamma)$.
* `Papers.arxiv_2210_03776.erealPlanCost`, `Papers.arxiv_2210_03776.erealTransportCost`,
  `Papers.arxiv_2210_03776.IsERealOptimalCoupling`, and
  `Papers.arxiv_2210_03776.IntegrableEReal`: signed/infinite extended-real plan cost, optimal
  transport value, optimal coupling predicate, and $L^1$ predicate for `EReal`-valued functions,
  together with bridges to `TauCeti.planCostBddBelow` and `TauCeti.transportCostBddBelow`.
* `Papers.arxiv_2210_03776.exists_isERealOptimalCoupling`: existence of an optimal coupling on
  Polish Borel probability spaces for lower semicontinuous costs bounded below by upper
  semicontinuous integrable split functions.
* `Papers.arxiv_2210_03776.isOptimalCoupling_smul_of_le` and
  `Papers.arxiv_2210_03776.isERealOptimalCoupling_smul_of_le`: inheritance of optimality and
  uniqueness by normalized submeasures $\gamma' = \tilde\gamma / \tilde\gamma(X \times Y)$.
* `Papers.arxiv_2210_03776.IsCyclicallyMonotoneMeasure` and
  `Papers.arxiv_2210_03776.kantorovich_duality_cyclicallyMonotone`: measure-level $c$-cyclic
  monotonicity, its topological-support characterization for continuous costs, and the Kantorovich
  duality equivalence between optimality, $c$-cyclic monotonicity, and concentration on a universal
  measurable $c$-cyclically monotone set $\Gamma$ (closed when $a, b, c$ are continuous).
* `Papers.arxiv_2210_03776.ProbWithMoment`,
  `Papers.arxiv_2210_03776.dist_rpow_le_two_rpow_mul_add`, and
  `Papers.arxiv_2210_03776.mem_probWithMoment_dist_rpow_iff`: moment-restricted probability
  measures $\mathscr{P}_c(X)$ and their equivalence with finite $p$-th metric moments.
* `Papers.arxiv_2210_03776.isOptimalCoupling_of_absolutelyContinuous`: optimality inheritance
  for probability measures $\omega \ll \gamma$.
* `Papers.arxiv_2210_03776.pushedCoupling`,
  `Papers.arxiv_2210_03776.isOptimalCoupling_pushedCoupling_of_rnDeriv_lt`, and
  `Papers.arxiv_2210_03776.isOptimalCoupling_pushedCoupling_of_cost_le_on_set`: Radon–Nikodym
  reweighting $\omega(x, y) = f(x)\,\gamma(x, y)$ and its optimality under bounded density or
  on-set affine cost control.
* `Papers.arxiv_2210_03776.rnKernelB_second_claim_counterexample` and
  `Papers.arxiv_2210_03776.pushedCoupling_snd_mem_probWithMoment`: counterexample to the
  unconditional $c_Y$-integrability claim in the second sentence of Corollary 3.3, together with
  the sharp repaired statement under $|c_Y(y)| \le A c_X(x) + B$ on $\Gamma$.

## Source correspondence

* Section 2, Equation `(eq:kantorovich)` and line 109 — `ennrealCost`, `kantorovichFunctional`,
  `erealPlanCost`, `erealTransportCost`, `exists_isERealOptimalCoupling`.
* Section 2, Theorem 2.1 (`thm:restriction`) — `isOptimalCoupling_smul_of_le`,
  `isERealOptimalCoupling_smul_of_le`.
* Section 2, Definition 2.1 (`def:cCM`), Theorem 2.2 (`thm:kantdual`), and line 163 —
  `IsCyclicallyMonotoneMeasure`, `isCyclicallyMonotoneMeasure_iff_support`,
  `kantorovich_duality_cyclicallyMonotone`.
* Section 3, $\mathscr{P}_c(X)$ and Remark 3.1 — `ProbWithMoment`,
  `dist_rpow_le_two_rpow_mul_add`, `mem_probWithMoment_dist_rpow_iff`.
* Section 3, Corollary 3.1 (`corr:rnrestriction`) — `isOptimalCoupling_of_absolutelyContinuous`,
  `transportCost_ne_top_of_kantorovichFunctional_ne_top`.
* Section 3, Corollary 3.2 (`corr:rnkernelA`) — `pushedCoupling`,
  `isOptimalCoupling_pushedCoupling_of_rnDeriv_lt`.
* Section 3, Corollary 3.3 (`corr:rnkernelB`) —
  `isOptimalCoupling_pushedCoupling_of_cost_le_on_set`,
  `rnKernelB_second_claim_counterexample`, `pushedCoupling_snd_mem_probWithMoment`.

## Formalization Notes

* In `arXiv:2210.03776v1`, Section 3, Corollary 3.3 (`corr:rnkernelB`, lines 247 and 263–270), the
  second claim asserts that $\zeta = (\mathrm{proj}_Y)_\# \omega$ has finite $c_Y$-integral merely
  from $c(x, y) \le c_X(x) + c_Y(y)$ and $c(x, y) \le A c_X(x) + B$ on $\Gamma$; in line 267 of
  the proof, $c_Y(y)$ is bounded above by $A c_X(x) + B$ on $\Gamma$, which reverses the direction
  of $c(x, y) \le c_X(x) + c_Y(y)$ when $c$ is bounded while $c_Y$ grows. The theorem
  `rnKernelB_second_claim_counterexample` exhibits a concrete Polish counterexample on $\mathbb{R}$
  satisfying all standing and local hypotheses of Corollary 3.3 where $c_Y \notin L^1(\zeta)$, and
  `pushedCoupling_snd_mem_probWithMoment` proves the sharp repaired conclusion when
  $|c_Y(y)| \le A c_X(x) + B$ on $\Gamma$.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2210_03776

/-! ### Section 2: Kantorovich Cost Functional, Extended-Real Plans, and Existence -/

/-- Extended nonnegative cost attached to a real-valued cost `c : X × Y → ℝ` via
`ENNReal.ofReal`. -/
def ennrealCost {X Y : Type*} (c : X × Y → ℝ) (z : X × Y) : ℝ≥0∞ :=
  ENNReal.ofReal (c z)

/-- Characteristic function-level formula for `ennrealCost`. -/
theorem ennrealCost_def {X Y : Type*} (c : X × Y → ℝ) :
    ennrealCost c = fun z ↦ ENNReal.ofReal (c z) := by
  rfl

/-- Pointwise evaluation of `ennrealCost`. -/
@[simp, grind =]
theorem ennrealCost_apply {X Y : Type*} (c : X × Y → ℝ) (z : X × Y) :
    ennrealCost c z = ENNReal.ofReal (c z) := by
  rfl

/-- Values of `ennrealCost` are finite everywhere. -/
theorem ennrealCost_ne_top {X Y : Type*} (c : X × Y → ℝ) (z : X × Y) :
    ennrealCost c z ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- Measurability of a real cost transfers to `ennrealCost`. -/
theorem measurable_ennrealCost {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ} (hc : Measurable c) : Measurable (ennrealCost c) :=
  hc.ennreal_ofReal

/-- Continuity of a real cost transfers to `ennrealCost`. -/
theorem continuous_ennrealCost {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {c : X × Y → ℝ} (hc : Continuous c) : Continuous (ennrealCost c) :=
  ENNReal.continuous_ofReal.comp hc

/-- Lower semicontinuity of a real cost transfers to `ennrealCost`. -/
theorem lowerSemicontinuous_ennrealCost {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {c : X × Y → ℝ} (hc : LowerSemicontinuous c) : LowerSemicontinuous (ennrealCost c) :=
  ENNReal.continuous_ofReal.comp_lowerSemicontinuous hc fun _ _ h ↦ ENNReal.ofReal_le_ofReal h

/-- The Kantorovich cost functional `C(γ) = ∫⁻ z, ennrealCost c z ∂γ` of a measure on `X × Y`. -/
def kantorovichFunctional {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ) (γ : Measure (X × Y)) : ℝ≥0∞ :=
  ∫⁻ z, ennrealCost c z ∂γ

/-- Characteristic formula for `kantorovichFunctional`. -/
theorem kantorovichFunctional_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ) (γ : Measure (X × Y)) :
    kantorovichFunctional c γ = ∫⁻ z, ennrealCost c z ∂γ := by
  rfl

/-- The Kantorovich functional of the zero measure vanishes. -/
@[simp]
theorem kantorovichFunctional_zero {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ) : kantorovichFunctional c (0 : Measure (X × Y)) = 0 := by
  simp [kantorovichFunctional_def]

/-- The Kantorovich functional is additive in the transport plan. -/
@[simp]
theorem kantorovichFunctional_add {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ) (γ₁ γ₂ : Measure (X × Y)) :
    kantorovichFunctional c (γ₁ + γ₂) =
      kantorovichFunctional c γ₁ + kantorovichFunctional c γ₂ :=
  lintegral_add_measure _ γ₁ γ₂

/-- The Kantorovich functional is homogeneous under scalar multiplication of measures. -/
@[simp]
theorem kantorovichFunctional_smul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ) (a : ℝ≥0∞) (γ : Measure (X × Y)) :
    kantorovichFunctional c (a • γ) = a * kantorovichFunctional c γ := by
  rw [kantorovichFunctional_def, lintegral_smul_measure, smul_eq_mul, kantorovichFunctional_def]

/-- For a nonnegative `γ`-integrable real cost, `ENNReal.ofReal` of the Bochner integral equals
`kantorovichFunctional c γ`. -/
theorem ofReal_integral_eq_kantorovichFunctional {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → ℝ} {γ : Measure (X × Y)} (hc_nn : ∀ z, 0 ≤ c z)
    (hc_int : Integrable c γ) :
    ENNReal.ofReal (∫ z, c z ∂γ) = kantorovichFunctional c γ :=
  ofReal_integral_eq_lintegral_ofReal hc_int (ae_of_all γ hc_nn)

/-- Extended-real signed/infinite plan cost `∫ c⁺ dπ - ∫ c⁻ dπ` for `c : X × Y → EReal`. -/
def erealPlanCost {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → EReal) (π : Measure (X × Y)) : EReal :=
  ((∫⁻ z, (c z).toENNReal ∂π : ℝ≥0∞) : EReal) - ((∫⁻ z, (-c z).toENNReal ∂π : ℝ≥0∞) : EReal)

/-- Characteristic formula for `erealPlanCost`. -/
theorem erealPlanCost_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → EReal) (π : Measure (X × Y)) :
    erealPlanCost c π =
      ((∫⁻ z, (c z).toENNReal ∂π : ℝ≥0∞) : EReal) -
        ((∫⁻ z, (-c z).toENNReal ∂π : ℝ≥0∞) : EReal) := by
  rfl

/-- The extended-real plan cost of the zero measure vanishes. -/
@[simp]
theorem erealPlanCost_zero {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → EReal) : erealPlanCost c (0 : Measure (X × Y)) = 0 := by
  simp [erealPlanCost_def]

/-- Optimal transport value `inf_{π ∈ Π(μ, ν)} erealPlanCost c π` for an `EReal`-valued cost. -/
def erealTransportCost {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → EReal) (μ : Measure X) (ν : Measure Y) : EReal :=
  ⨅ (π : Measure (X × Y)) (_ : TauCeti.IsCoupling π μ ν), erealPlanCost c π

/-- Characteristic formula for `erealTransportCost`. -/
theorem erealTransportCost_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → EReal) (μ : Measure X) (ν : Measure Y) :
    erealTransportCost c μ ν =
      ⨅ (π : Measure (X × Y)) (_ : TauCeti.IsCoupling π μ ν), erealPlanCost c π := by
  rfl

/-- Every feasible coupling bounds `erealTransportCost` from above. -/
theorem erealTransportCost_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → EReal} {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (hπ : TauCeti.IsCoupling π μ ν) : erealTransportCost c μ ν ≤ erealPlanCost c π :=
  iInf₂_le π hπ

/-- A lower bound valid for every coupling bounds `erealTransportCost` from below. -/
theorem le_erealTransportCost {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → EReal} {μ : Measure X} {ν : Measure Y} {d : EReal}
    (hd : ∀ π, TauCeti.IsCoupling π μ ν → d ≤ erealPlanCost c π) :
    d ≤ erealTransportCost c μ ν :=
  le_iInf₂ hd

/-- Optimality predicate for an extended-real cost `c : X × Y → EReal`. -/
def IsERealOptimalCoupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → EReal) (π : Measure (X × Y)) (μ : Measure X) (ν : Measure Y) : Prop :=
  TauCeti.IsCoupling π μ ν ∧ erealPlanCost c π = erealTransportCost c μ ν

/-- Characteristic formula for `IsERealOptimalCoupling`. -/
theorem isERealOptimalCoupling_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → EReal) (π : Measure (X × Y)) (μ : Measure X) (ν : Measure Y) :
    IsERealOptimalCoupling c π μ ν ↔
      TauCeti.IsCoupling π μ ν ∧ erealPlanCost c π = erealTransportCost c μ ν := by
  rfl

/-- Unfolding equivalence for `IsERealOptimalCoupling`. -/
@[simp, grind =]
theorem isERealOptimalCoupling_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → EReal} {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} :
    IsERealOptimalCoupling c π μ ν ↔
      TauCeti.IsCoupling π μ ν ∧ erealPlanCost c π = erealTransportCost c μ ν := by
  rfl

/-- Minimality characterization of `IsERealOptimalCoupling` among all couplings of `μ` and `ν`. -/
theorem isERealOptimalCoupling_iff_forall_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → EReal} {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} :
    IsERealOptimalCoupling c π μ ν ↔
      TauCeti.IsCoupling π μ ν ∧
        ∀ σ, TauCeti.IsCoupling σ μ ν → erealPlanCost c π ≤ erealPlanCost c σ :=
  ⟨fun ⟨hπ, heq⟩ ↦ ⟨hπ, fun _ hσ ↦ heq.trans_le (erealTransportCost_le hσ)⟩,
    fun ⟨hπ, hle⟩ ↦ ⟨hπ, le_antisymm (le_erealTransportCost hle) (erealTransportCost_le hπ)⟩⟩

/-- Integrability predicate `f ∈ L¹(μ)` for extended-real functions `f : α → EReal`. -/
def IntegrableEReal {α : Type*} [MeasurableSpace α] (f : α → EReal) (μ : Measure α) : Prop :=
  AEMeasurable f μ ∧ ∫⁻ x, (f x).toENNReal ∂μ ≠ ⊤ ∧ ∫⁻ x, (-f x).toENNReal ∂μ ≠ ⊤

/-- Characteristic formula for `IntegrableEReal`. -/
theorem integrableEReal_def {α : Type*} [MeasurableSpace α] (f : α → EReal) (μ : Measure α) :
    IntegrableEReal f μ ↔
      AEMeasurable f μ ∧ ∫⁻ x, (f x).toENNReal ∂μ ≠ ⊤ ∧ ∫⁻ x, (-f x).toENNReal ∂μ ≠ ⊤ := by
  rfl

/-- Unfolding equivalence for `IntegrableEReal`. -/
@[simp, grind =]
theorem integrableEReal_iff {α : Type*} [MeasurableSpace α] {f : α → EReal} {μ : Measure α} :
    IntegrableEReal f μ ↔
      AEMeasurable f μ ∧ ∫⁻ x, (f x).toENNReal ∂μ ≠ ⊤ ∧ ∫⁻ x, (-f x).toENNReal ∂μ ≠ ⊤ := by
  rfl

private theorem pointwise_toENNReal_add_ofReal_neg_eq {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → EReal} {μ : Measure X} {ν : Measure Y}
    (h : TauCeti.IntegrableSplitLowerBound c μ ν) (z : X × Y) :
    (c z).toENNReal + ENNReal.ofReal (-(h.fst z.1 + h.snd z.2)) =
      h.residual z + ((-c z).toENNReal + ENNReal.ofReal (h.fst z.1 + h.snd z.2)) := by
  set s : ℝ := h.fst z.1 + h.snd z.2
  by_cases htop : c z = ⊤
  · have hres : h.residual z = ⊤ := by
      rw [h.residual_def, htop, EReal.top_sub_coe, EReal.toENNReal_top]
    simp [htop, hres]
  · have hbot : c z ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot s) (h.le_cost z.1 z.2)
    lift c z to ℝ using ⟨htop, hbot⟩ with r hr
    have hsr : s ≤ r := EReal.coe_le_coe_iff.1 (hr ▸ h.le_cost z.1 z.2)
    have hres : h.residual z = ENNReal.ofReal (r - s) := by
      rw [h.residual_def, ← hr, ← EReal.coe_sub, EReal.real_coe_toENNReal]
    have hpos : (r : EReal).toENNReal = ENNReal.ofReal r := EReal.real_coe_toENNReal r
    have hneg : (-(r : EReal)).toENNReal = ENNReal.ofReal (-r) := by
      rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
    rw [hpos, hneg, hres]
    have hl : ENNReal.ofReal r + ENNReal.ofReal (-s) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
    have hr' : ENNReal.ofReal (r - s) + (ENNReal.ofReal (-r) + ENNReal.ofReal s) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩⟩
    rw [← ENNReal.toReal_eq_toReal_iff' hl hr',
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩),
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_ofReal']
    rw [max_eq_left (sub_nonneg.2 hsr)]
    grind [max_zero_sub_max_neg_zero_eq_self]

/-- On any coupling `π` against which `c` is almost everywhere measurable, `erealPlanCost c π`
agrees with `TauCeti.planCostBddBelow π hπ h` for every integrable split lower bound `h`. -/
theorem erealPlanCost_eq_planCostBddBelow {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → EReal} {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (hπ : TauCeti.IsCoupling π μ ν) (h : TauCeti.IntegrableSplitLowerBound c μ ν)
    (hc : AEMeasurable c π) :
    erealPlanCost c π = TauCeti.planCostBddBelow π hπ h := by
  have hs_int : Integrable (fun z : X × Y ↦ h.fst z.1 + h.snd z.2) π :=
    hπ.integrable_add_split h.integrable_fst h.integrable_snd
  have hs_pos_m : AEMeasurable (fun z : X × Y ↦ ENNReal.ofReal (h.fst z.1 + h.snd z.2)) π :=
    hs_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hs_neg_m : AEMeasurable (fun z : X × Y ↦ ENNReal.ofReal (-(h.fst z.1 + h.snd z.2))) π :=
    hs_int.neg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hc_neg_m : AEMeasurable (fun z ↦ (-c z).toENNReal) π :=
    EReal.continuous_toENNReal.measurable.comp_aemeasurable
      (continuous_neg.measurable.comp_aemeasurable hc)
  have hc_neg_le : ∀ z, (-c z).toENNReal ≤ ENNReal.ofReal (-(h.fst z.1 + h.snd z.2)) := fun z ↦ by
    have hle : -c z ≤ ((-(h.fst z.1 + h.snd z.2) : ℝ) : EReal) := by
      rw [EReal.coe_neg]
      exact EReal.neg_le_neg_iff.2 (h.le_cost z.1 z.2)
    simpa only [EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal hle
  have hIm_fin : ∫⁻ z, (-c z).toENNReal ∂π ≠ ⊤ :=
    ne_top_of_le_ne_top hs_int.neg.lintegral_lt_top.ne (lintegral_mono hc_neg_le)
  have hLp_fin : ∫⁻ z, ENNReal.ofReal (h.fst z.1 + h.snd z.2) ∂π ≠ ⊤ :=
    hs_int.lintegral_lt_top.ne
  have hLm_fin : ∫⁻ z, ENNReal.ofReal (-(h.fst z.1 + h.snd z.2)) ∂π ≠ ⊤ :=
    hs_int.neg.lintegral_lt_top.ne
  have hlin : (∫⁻ z, (c z).toENNReal ∂π) + ∫⁻ z, ENNReal.ofReal (-(h.fst z.1 + h.snd z.2)) ∂π =
      (∫⁻ z, h.residual z ∂π) +
        ((∫⁻ z, (-c z).toENNReal ∂π) + ∫⁻ z, ENNReal.ofReal (h.fst z.1 + h.snd z.2) ∂π) := by
    have hcongr := lintegral_congr (μ := π) (pointwise_toENNReal_add_ofReal_neg_eq h)
    have hadd1 : (∫⁻ z, (c z).toENNReal + ENNReal.ofReal (-(h.fst z.1 + h.snd z.2)) ∂π) =
        (∫⁻ z, (c z).toENNReal ∂π) + ∫⁻ z, ENNReal.ofReal (-(h.fst z.1 + h.snd z.2)) ∂π :=
      lintegral_add_right' _ hs_neg_m
    have hadd2 : (∫⁻ z, h.residual z +
          ((-c z).toENNReal + ENNReal.ofReal (h.fst z.1 + h.snd z.2)) ∂π) =
        (∫⁻ z, h.residual z ∂π) +
          ∫⁻ z, (-c z).toENNReal + ENNReal.ofReal (h.fst z.1 + h.snd z.2) ∂π :=
      lintegral_add_right' _ (hc_neg_m.add hs_pos_m)
    have hadd3 : (∫⁻ z, (-c z).toENNReal + ENNReal.ofReal (h.fst z.1 + h.snd z.2) ∂π) =
        (∫⁻ z, (-c z).toENNReal ∂π) + ∫⁻ z, ENNReal.ofReal (h.fst z.1 + h.snd z.2) ∂π :=
      lintegral_add_right' _ hs_pos_m
    rw [← hadd1, hcongr, hadd2, hadd3]
  have hlinE := congrArg (fun t : ℝ≥0∞ ↦ (t : EReal)) hlin
  rw [EReal.coe_ennreal_add, EReal.coe_ennreal_add, EReal.coe_ennreal_add,
    ← EReal.coe_ennreal_toReal hLm_fin, ← EReal.coe_ennreal_toReal hIm_fin,
    ← EReal.coe_ennreal_toReal hLp_fin, ← EReal.coe_add] at hlinE
  have hint_eq : (∫⁻ z, ENNReal.ofReal (h.fst z.1 + h.snd z.2) ∂π).toReal -
      (∫⁻ z, ENNReal.ofReal (-(h.fst z.1 + h.snd z.2)) ∂π).toReal =
        (∫ x, h.fst x ∂μ) + ∫ y, h.snd y ∂ν := by
    have h1 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hs_int
    rw [integral_add (hπ.integrable_comp_fst h.integrable_fst)
        (hπ.integrable_comp_snd h.integrable_snd),
      hπ.integral_comp_fst h.integrable_fst.aestronglyMeasurable,
      hπ.integral_comp_snd h.integrable_snd.aestronglyMeasurable] at h1
    exact h1.symm
  rw [erealPlanCost_def, TauCeti.planCostBddBelow_def, ← EReal.coe_ennreal_toReal hIm_fin,
    EReal.sub_coe_eq_iff_eq_add_coe]
  have hgoal := EReal.sub_coe_eq_iff_eq_add_coe.2 hlinE.symm
  calc
    ((∫⁻ z, (c z).toENNReal ∂π : ℝ≥0∞) : EReal)
        = ((∫⁻ z, h.residual z ∂π : ℝ≥0∞) : EReal) +
            (((∫⁻ z, (-c z).toENNReal ∂π).toReal +
              (∫⁻ z, ENNReal.ofReal (h.fst z.1 + h.snd z.2) ∂π).toReal : ℝ) : EReal) -
            (((∫⁻ z, ENNReal.ofReal (-(h.fst z.1 + h.snd z.2)) ∂π).toReal : ℝ) : EReal) :=
      hgoal.symm
    _ = ((∫⁻ z, h.residual z ∂π : ℝ≥0∞) : EReal) +
          ((∫ x, h.fst x ∂μ : ℝ) : EReal) + ((∫ y, h.snd y ∂ν : ℝ) : EReal) +
          (((∫⁻ z, (-c z).toENNReal ∂π).toReal : ℝ) : EReal) := by
      rw [sub_eq_add_neg, ← EReal.coe_neg]
      simp only [add_assoc, ← EReal.coe_add]
      congr 2
      linarith [hint_eq]

/-- For a measurable extended-real cost `c` with an integrable split lower bound `h`,
`erealTransportCost c μ ν` agrees with `TauCeti.transportCostBddBelow c μ ν h`. -/
theorem erealTransportCost_eq_transportCostBddBelow {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → EReal} {μ : Measure X} {ν : Measure Y}
    (h : TauCeti.IntegrableSplitLowerBound c μ ν) (hc : Measurable c) :
    erealTransportCost c μ ν = TauCeti.transportCostBddBelow c μ ν h := by
  rw [erealTransportCost_def, TauCeti.transportCostBddBelow_def]
  exact iInf_congr fun π ↦ iInf_congr fun hπ ↦
    erealPlanCost_eq_planCostBddBelow hπ h hc.aemeasurable

/-- Equivalence between `planCostBddBelow π hπ h = transportCostBddBelow c μ ν h` and primal
optimality for the nonnegative residual `h.residual`. -/
theorem planCostBddBelow_eq_transportCostBddBelow_iff {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → EReal} {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (hπ : TauCeti.IsCoupling π μ ν) (h : TauCeti.IntegrableSplitLowerBound c μ ν) :
    TauCeti.planCostBddBelow π hπ h = TauCeti.transportCostBddBelow c μ ν h ↔
      TauCeti.IsOptimalCoupling h.residual π μ ν := by
  rw [TauCeti.planCostBddBelow_def,
    TauCeti.transportCostBddBelow_eq_transportCost_residual_add_integral_add_integral,
    add_assoc, ← EReal.coe_add]
  set K : ℝ := (∫ x, h.fst x ∂μ) + ∫ y, h.snd y ∂ν
  have hinj : (((∫⁻ z, h.residual z ∂π : ℝ≥0∞) : EReal) + (K : EReal) =
      (TauCeti.transportCost h.residual μ ν : EReal) + (K : EReal)) ↔
        ∫⁻ z, h.residual z ∂π = TauCeti.transportCost h.residual μ ν := by
    refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
    have heq' : ((∫⁻ z, h.residual z ∂π : ℝ≥0∞) : EReal) =
        (TauCeti.transportCost h.residual μ ν : EReal) :=
      EReal.add_sub_cancel_right.symm.trans ((congrArg (· - (K : EReal)) heq).trans
        EReal.add_sub_cancel_right)
    simpa only [EReal.toENNReal_coe] using congrArg EReal.toENNReal heq'
  rw [hinj]
  exact ⟨fun heq ↦ ⟨hπ, heq⟩, fun hopt ↦ hopt.lintegral_eq⟩

/-- Existence of an optimal coupling on Polish Borel probability spaces for a lower semicontinuous
extended-real cost bounded below by upper semicontinuous integrable marginal functions. -/
theorem exists_isERealOptimalCoupling {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [PolishSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [PolishSpace Y]
    [BorelSpace Y] (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {c : X × Y → EReal} (hc : LowerSemicontinuous c)
    (h : TauCeti.IntegrableSplitLowerBound c μ ν) (ha : UpperSemicontinuous h.fst)
    (hb : UpperSemicontinuous h.snd) :
    ∃ γ : Measure (X × Y), IsERealOptimalCoupling c γ μ ν ∧
      ∃ hγ : TauCeti.IsCoupling γ μ ν,
        TauCeti.planCostBddBelow γ hγ h = TauCeti.transportCostBddBelow c μ ν h := by
  have hres_lsc : LowerSemicontinuous h.residual := by
    rw [funext h.residual_def]
    exact TauCeti.lowerSemicontinuous_residual h.fst h.snd hc ha hb
  obtain ⟨γ, hγ_opt⟩ := TauCeti.exists_isOptimalCoupling μ ν hres_lsc
  have hplan_eq : TauCeti.planCostBddBelow γ hγ_opt.toIsCoupling h =
      TauCeti.transportCostBddBelow c μ ν h :=
    (planCostBddBelow_eq_transportCostBddBelow_iff hγ_opt.toIsCoupling h).2 hγ_opt
  refine ⟨γ, ⟨hγ_opt.toIsCoupling, ?_⟩, hγ_opt.toIsCoupling, hplan_eq⟩
  rw [erealPlanCost_eq_planCostBddBelow hγ_opt.toIsCoupling h hc.measurable.aemeasurable,
    erealTransportCost_eq_transportCostBddBelow h hc.measurable]
  exact hplan_eq

/-! ### Section 2: Optimality Inherited by Restriction -/

private theorem isCoupling_sub_add_smul_of_le {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {γ γ_tilde σ' : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure γ] (hγ : TauCeti.IsCoupling γ μ ν) (hle : γ_tilde ≤ γ)
    (hpos : 0 < γ_tilde Set.univ)
    (hσ' : TauCeti.IsCoupling σ' ((γ_tilde Set.univ)⁻¹ • γ_tilde).fst
      ((γ_tilde Set.univ)⁻¹ • γ_tilde).snd) :
    TauCeti.IsCoupling (γ - γ_tilde + (γ_tilde Set.univ) • σ') μ ν := by
  set m : ℝ≥0∞ := γ_tilde Set.univ
  set γ' : Measure (X × Y) := m⁻¹ • γ_tilde
  have : IsFiniteMeasure γ_tilde := isFiniteMeasure_of_le γ hle
  have hγ_tilde_eq : m • γ' = γ_tilde := by
    simp [γ', smul_smul, ENNReal.mul_inv_cancel hpos.ne' (measure_ne_top γ_tilde Set.univ)]
  have hs := hσ'.smul m
  have hfst : m • γ'.fst = γ_tilde.fst := by
    rw [← (TauCeti.IsCoupling.mk rfl rfl :
      TauCeti.IsCoupling γ' γ'.fst γ'.snd).smul m |>.fst_eq, hγ_tilde_eq]
  have hsnd : m • γ'.snd = γ_tilde.snd := by
    rw [← (TauCeti.IsCoupling.mk rfl rfl :
      TauCeti.IsCoupling γ' γ'.fst γ'.snd).smul m |>.snd_eq, hγ_tilde_eq]
  rw [hfst, hsnd] at hs
  exact hγ.sub_add hle hs

private theorem eq_inv_smul_of_sub_add_smul_eq {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {γ γ_tilde σ' : Measure (X × Y)} [IsFiniteMeasure γ] (hle : γ_tilde ≤ γ)
    (hpos : 0 < γ_tilde Set.univ) (heq : γ - γ_tilde + (γ_tilde Set.univ) • σ' = γ) :
    σ' = (γ_tilde Set.univ)⁻¹ • γ_tilde := by
  set m : ℝ≥0∞ := γ_tilde Set.univ
  have : IsFiniteMeasure γ_tilde := isFiniteMeasure_of_le γ hle
  have : IsFiniteMeasure (γ - γ_tilde) := isFiniteMeasure_of_le γ Measure.sub_le
  have heq' : (γ - γ_tilde) + m • σ' = (γ - γ_tilde) + γ_tilde :=
    heq.trans (Measure.sub_add_cancel_of_le hle).symm
  have hmσ : m • σ' = γ_tilde := by
    ext s _
    have hs_eq : (γ - γ_tilde) s + (m • σ') s = (γ - γ_tilde) s + γ_tilde s := by
      simpa only [_root_.add_apply] using congrArg (fun ρ : Measure (X × Y) ↦ ρ s) heq'
    exact (ENNReal.add_right_inj (measure_ne_top (γ - γ_tilde) s)).1 hs_eq
  calc
    σ' = (m⁻¹ * m) • σ' := by
      rw [ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top γ_tilde Set.univ), one_smul]
    _ = m⁻¹ • (m • σ') := (smul_smul _ _ _).symm
    _ = m⁻¹ • γ_tilde := by rw [hmσ]

/-- Optimality and uniqueness are inherited by normalizing a nonzero submeasure `γ_tilde ≤ γ` of a
finite optimal coupling of finite transport cost (`ℝ≥0∞`-valued cost interface). -/
theorem isOptimalCoupling_smul_of_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {γ γ_tilde : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure γ] (hγ : TauCeti.IsOptimalCoupling c γ μ ν)
    (hfin : TauCeti.transportCost c μ ν ≠ ⊤) (hle : γ_tilde ≤ γ)
    (hpos : 0 < γ_tilde Set.univ) :
    let γ' := (γ_tilde Set.univ)⁻¹ • γ_tilde
    IsProbabilityMeasure γ' ∧
      TauCeti.IsOptimalCoupling c γ' γ'.fst γ'.snd ∧
      ((∀ π, TauCeti.IsOptimalCoupling c π μ ν → π = γ) →
        ∀ σ', TauCeti.IsOptimalCoupling c σ' γ'.fst γ'.snd → σ' = γ') := by
  set m : ℝ≥0∞ := γ_tilde Set.univ
  set γ' : Measure (X × Y) := m⁻¹ • γ_tilde
  have : IsFiniteMeasure γ_tilde := isFiniteMeasure_of_le γ hle
  have hm0 : m ≠ 0 := hpos.ne'
  have hmtop : m ≠ ⊤ := measure_ne_top γ_tilde Set.univ
  have hminv_mul : m⁻¹ * m = 1 := ENNReal.inv_mul_cancel hm0 hmtop
  have hmul_minv : m * m⁻¹ = 1 := ENNReal.mul_inv_cancel hm0 hmtop
  have hprob : IsProbabilityMeasure γ' := ⟨by simp [γ', m, hminv_mul]⟩
  have hγ_fin : ∫⁻ z, c z ∂γ ≠ ⊤ := hγ.lintegral_eq ▸ hfin
  have hsub_fin : ∫⁻ z, c z ∂(γ - γ_tilde) ≠ ⊤ :=
    ne_top_of_le_ne_top hγ_fin (lintegral_mono' Measure.sub_le le_rfl)
  have hγ_tilde_eq : m • γ' = γ_tilde := by simp [γ', smul_smul, hmul_minv]
  have hγ_decomp : ∫⁻ z, c z ∂γ = ∫⁻ z, c z ∂(γ - γ_tilde) + m * ∫⁻ z, c z ∂γ' := by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le hle]
    rw [lintegral_add_measure]
    congr 1
    rw [← hγ_tilde_eq, lintegral_smul_measure, smul_eq_mul]
  have hopt' : TauCeti.IsOptimalCoupling c γ' γ'.fst γ'.snd := by
    refine TauCeti.isOptimalCoupling_iff.2 ⟨⟨rfl, rfl⟩, fun σ' hσ' ↦ ?_⟩
    have hle_cost : ∫⁻ z, c z ∂γ ≤ ∫⁻ z, c z ∂(γ - γ_tilde + m • σ') :=
      hγ.lintegral_le (isCoupling_sub_add_smul_of_le hγ.toIsCoupling hle hpos hσ')
    rw [hγ_decomp, lintegral_add_measure, lintegral_smul_measure (μ := σ') m c,
      smul_eq_mul] at hle_cost
    have h1 := (ENNReal.add_le_add_iff_left hsub_fin).1 hle_cost
    calc
      ∫⁻ z, c z ∂γ' = m⁻¹ * (m * ∫⁻ z, c z ∂γ') := by rw [← mul_assoc, hminv_mul, one_mul]
      _ ≤ m⁻¹ * (m * ∫⁻ z, c z ∂σ') := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ∫⁻ z, c z ∂σ' := by rw [← mul_assoc, hminv_mul, one_mul]
  refine ⟨hprob, hopt', fun huniq σ' hσ' ↦ ?_⟩
  have hσ'_cost : ∫⁻ z, c z ∂σ' = ∫⁻ z, c z ∂γ' :=
    hσ'.lintegral_eq.trans hopt'.lintegral_eq.symm
  have hπ_opt : TauCeti.IsOptimalCoupling c (γ - γ_tilde + m • σ') μ ν := by
    refine ⟨isCoupling_sub_add_smul_of_le hγ.toIsCoupling hle hpos hσ'.toIsCoupling, ?_⟩
    rw [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul, hσ'_cost, ← hγ_decomp]
    exact hγ.lintegral_eq
  exact eq_inv_smul_of_sub_add_smul_eq hle hpos (huniq _ hπ_opt)

private theorem toENNReal_neg_le_add_of_add_le {u v w : EReal} (h : u + v ≤ w) :
    (-w).toENNReal ≤ (-u).toENNReal + (-v).toENNReal := by
  induction u <;> induction v <;> induction w
  case coe.coe.coe r s t =>
    have hrt : r + s ≤ t := by exact_mod_cast h
    simp only [← EReal.coe_neg, EReal.real_coe_toENNReal]
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
  all_goals simp_all [← EReal.coe_add]

private theorem lintegral_neg_toENNReal_ne_top {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {a : X → EReal} {b : Y → EReal} {c : X × Y → EReal}
    {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} (hπ : TauCeti.IsCoupling π μ ν)
    (ha_int : IntegrableEReal a μ) (hb_int : IntegrableEReal b ν)
    (hbound : ∀ x y, a x + b y ≤ c (x, y)) :
    ∫⁻ z, (-c z).toENNReal ∂π ≠ ⊤ := by
  have ha_m : AEMeasurable (fun x ↦ (-a x).toENNReal) μ :=
    EReal.continuous_toENNReal.measurable.comp_aemeasurable
      (continuous_neg.measurable.comp_aemeasurable ha_int.1)
  have hb_m : AEMeasurable (fun y ↦ (-b y).toENNReal) ν :=
    EReal.continuous_toENNReal.measurable.comp_aemeasurable
      (continuous_neg.measurable.comp_aemeasurable hb_int.1)
  have ha_π : AEMeasurable (fun z : X × Y ↦ (-a z.1).toENNReal) π :=
    ha_m.comp_quasiMeasurePreserving hπ.measurePreserving_fst.quasiMeasurePreserving
  have hle : ∫⁻ z, (-c z).toENNReal ∂π ≤
      (∫⁻ x, (-a x).toENNReal ∂μ) + ∫⁻ y, (-b y).toENNReal ∂ν := by
    calc
      ∫⁻ z, (-c z).toENNReal ∂π
          ≤ ∫⁻ z, ((-a z.1).toENNReal + (-b z.2).toENNReal) ∂π :=
        lintegral_mono fun z ↦ toENNReal_neg_le_add_of_add_le (hbound z.1 z.2)
      _ = (∫⁻ z, (-a z.1).toENNReal ∂π) + ∫⁻ z, (-b z.2).toENNReal ∂π :=
        lintegral_add_left' ha_π _
      _ = (∫⁻ x, (-a x).toENNReal ∂μ) + ∫⁻ y, (-b y).toENNReal ∂ν := by
        rw [hπ.lintegral_comp_fst ha_m, hπ.lintegral_comp_snd hb_m]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ha_int.2.2, hb_int.2.2⟩) hle

/-- Optimality and uniqueness are inherited by normalizing a nonzero submeasure `γ_tilde ≤ γ` of an
optimal coupling for an extended-real cost `c` bounded below by `a(x) + b(y)` with `a ∈ L¹(μ)` and
`b ∈ L¹(ν)`. -/
theorem isERealOptimalCoupling_smul_of_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {a : X → EReal} {b : Y → EReal} {c : X × Y → EReal} {γ γ_tilde : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
    (ha_int : IntegrableEReal a μ) (hb_int : IntegrableEReal b ν)
    (hbound : ∀ x y, a x + b y ≤ c (x, y)) (hfin : erealTransportCost c μ ν ≠ ⊤)
    (hγ : IsERealOptimalCoupling c γ μ ν) (hle : γ_tilde ≤ γ) (hpos : 0 < γ_tilde Set.univ) :
    let γ' := (γ_tilde Set.univ)⁻¹ • γ_tilde
    IsProbabilityMeasure γ' ∧
      IsERealOptimalCoupling c γ' γ'.fst γ'.snd ∧
      ((∀ π, IsERealOptimalCoupling c π μ ν → π = γ) →
        ∀ σ', IsERealOptimalCoupling c σ' γ'.fst γ'.snd → σ' = γ') := by
  set m : ℝ≥0∞ := γ_tilde Set.univ
  set γ' : Measure (X × Y) := m⁻¹ • γ_tilde
  set ρ₀ : Measure (X × Y) := γ - γ_tilde
  have : IsFiniteMeasure γ := hγ.1.isFiniteMeasure
  have : IsFiniteMeasure γ_tilde := isFiniteMeasure_of_le γ hle
  have hm0 : m ≠ 0 := hpos.ne'
  have hmtop : m ≠ ⊤ := measure_ne_top γ_tilde Set.univ
  have hminv_top : m⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hm0
  have hprob : IsProbabilityMeasure γ' := ⟨by simp [γ', m, ENNReal.inv_mul_cancel hm0 hmtop]⟩
  have hγ_tilde_eq : m • γ' = γ_tilde := by simp [γ', smul_smul, ENNReal.mul_inv_cancel hm0 hmtop]
  have hNγ : ∫⁻ z, (-c z).toENNReal ∂γ ≠ ⊤ :=
    lintegral_neg_toENNReal_ne_top hγ.1 ha_int hb_int hbound
  have hPγ : ∫⁻ z, (c z).toENNReal ∂γ ≠ ⊤ := by
    intro htop
    apply hfin
    rw [← hγ.2, erealPlanCost_def, htop, EReal.coe_ennreal_top,
      ← EReal.coe_ennreal_toReal hNγ, EReal.top_sub_coe]
  have hPρ : ∫⁻ z, (c z).toENNReal ∂ρ₀ ≠ ⊤ :=
    ne_top_of_le_ne_top hPγ (lintegral_mono' Measure.sub_le le_rfl)
  have hNρ : ∫⁻ z, (-c z).toENNReal ∂ρ₀ ≠ ⊤ :=
    ne_top_of_le_ne_top hNγ (lintegral_mono' Measure.sub_le le_rfl)
  have hPγ' : ∫⁻ z, (c z).toENNReal ∂γ' ≠ ⊤ := by
    rw [lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.mul_ne_top hminv_top (ne_top_of_le_ne_top hPγ (lintegral_mono' hle le_rfl))
  have hNγ' : ∫⁻ z, (-c z).toENNReal ∂γ' ≠ ⊤ := by
    rw [lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.mul_ne_top hminv_top (ne_top_of_le_ne_top hNγ (lintegral_mono' hle le_rfl))
  have hcost_formula : ∀ {σ' : Measure (X × Y)},
      ∫⁻ z, (c z).toENNReal ∂σ' ≠ ⊤ → ∫⁻ z, (-c z).toENNReal ∂σ' ≠ ⊤ →
        erealPlanCost c (ρ₀ + m • σ') =
          ((((∫⁻ z, (c z).toENNReal ∂ρ₀).toReal - (∫⁻ z, (-c z).toENNReal ∂ρ₀).toReal) +
            m.toReal * ((∫⁻ z, (c z).toENNReal ∂σ').toReal -
              (∫⁻ z, (-c z).toENNReal ∂σ').toReal) : ℝ) : EReal) := by
    intro σ' hPσ hNσ
    have hPsum : ∫⁻ z, (c z).toENNReal ∂(ρ₀ + m • σ') ≠ ⊤ := by
      rw [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
      exact ENNReal.add_ne_top.2 ⟨hPρ, ENNReal.mul_ne_top hmtop hPσ⟩
    have hNsum : ∫⁻ z, (-c z).toENNReal ∂(ρ₀ + m • σ') ≠ ⊤ := by
      rw [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
      exact ENNReal.add_ne_top.2 ⟨hNρ, ENNReal.mul_ne_top hmtop hNσ⟩
    rw [erealPlanCost_def, ← EReal.coe_ennreal_toReal hPsum, ← EReal.coe_ennreal_toReal hNsum,
      ← EReal.coe_sub]
    congr 1
    simp only [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
    rw [ENNReal.toReal_add hPρ (ENNReal.mul_ne_top hmtop hPσ),
      ENNReal.toReal_add hNρ (ENNReal.mul_ne_top hmtop hNσ),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    ring
  have hγ_cost : erealPlanCost c γ =
      ((((∫⁻ z, (c z).toENNReal ∂ρ₀).toReal - (∫⁻ z, (-c z).toENNReal ∂ρ₀).toReal) +
        m.toReal * ((∫⁻ z, (c z).toENNReal ∂γ').toReal -
          (∫⁻ z, (-c z).toENNReal ∂γ').toReal) : ℝ) : EReal) := by
    have hγ_eq_sum : γ = ρ₀ + m • γ' := by
      rw [hγ_tilde_eq]
      exact (Measure.sub_add_cancel_of_le hle).symm
    rw [hγ_eq_sum]
    exact hcost_formula hPγ' hNγ'
  have hγ'_cost_coe : erealPlanCost c γ' =
      (((∫⁻ z, (c z).toENNReal ∂γ').toReal -
        (∫⁻ z, (-c z).toENNReal ∂γ').toReal : ℝ) : EReal) := by
    rw [erealPlanCost_def, ← EReal.coe_ennreal_toReal hPγ', ← EReal.coe_ennreal_toReal hNγ',
      ← EReal.coe_sub]
  have hm_real_pos : 0 < m.toReal := ENNReal.toReal_pos hm0 hmtop
  have hNσ'_ne_top : ∀ {σ' : Measure (X × Y)}, TauCeti.IsCoupling σ' γ'.fst γ'.snd →
      ∫⁻ z, (-c z).toENNReal ∂σ' ≠ ⊤ := by
    intro σ' hσ' htop
    apply lintegral_neg_toENNReal_ne_top (isCoupling_sub_add_smul_of_le hγ.1 hle hpos hσ')
      ha_int hb_int hbound
    rw [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul, htop,
      ENNReal.mul_top hm0, add_top]
  have hopt' : IsERealOptimalCoupling c γ' γ'.fst γ'.snd := by
    refine isERealOptimalCoupling_iff_forall_le.2 ⟨⟨rfl, rfl⟩, fun σ' hσ' ↦ ?_⟩
    have hNσ' := hNσ'_ne_top hσ'
    by_cases hPσ' : ∫⁻ z, (c z).toENNReal ∂σ' = ⊤
    · rw [erealPlanCost_def c σ', hPσ', EReal.coe_ennreal_top,
        ← EReal.coe_ennreal_toReal hNσ', EReal.top_sub_coe]
      exact le_top
    · have hle_π : erealPlanCost c γ ≤ erealPlanCost c (ρ₀ + m • σ') :=
        hγ.2.trans_le (erealTransportCost_le (isCoupling_sub_add_smul_of_le hγ.1 hle hpos hσ'))
      rw [hγ_cost, hcost_formula hPσ' hNσ', EReal.coe_le_coe_iff] at hle_π
      have hreal_le : (∫⁻ z, (c z).toENNReal ∂γ').toReal - (∫⁻ z, (-c z).toENNReal ∂γ').toReal ≤
          (∫⁻ z, (c z).toENNReal ∂σ').toReal - (∫⁻ z, (-c z).toENNReal ∂σ').toReal :=
        le_of_mul_le_mul_left (by linarith) hm_real_pos
      rw [hγ'_cost_coe, erealPlanCost_def c σ', ← EReal.coe_ennreal_toReal hPσ',
        ← EReal.coe_ennreal_toReal hNσ', ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact hreal_le
  refine ⟨hprob, hopt', fun huniq σ' hσ' ↦ ?_⟩
  have hσ'_eq : erealPlanCost c σ' = erealPlanCost c γ' := hσ'.2.trans hopt'.2.symm
  have hNσ' := hNσ'_ne_top hσ'.1
  have hPσ' : ∫⁻ z, (c z).toENNReal ∂σ' ≠ ⊤ := by
    intro htop
    rw [erealPlanCost_def c σ', htop, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hNσ',
      EReal.top_sub_coe, hγ'_cost_coe] at hσ'_eq
    exact EReal.coe_ne_top _ hσ'_eq.symm
  have hσ'_real_eq : (∫⁻ z, (c z).toENNReal ∂σ').toReal - (∫⁻ z, (-c z).toENNReal ∂σ').toReal =
      (∫⁻ z, (c z).toENNReal ∂γ').toReal - (∫⁻ z, (-c z).toENNReal ∂γ').toReal := by
    rw [erealPlanCost_def c σ', ← EReal.coe_ennreal_toReal hPσ', ← EReal.coe_ennreal_toReal hNσ',
      ← EReal.coe_sub, hγ'_cost_coe] at hσ'_eq
    exact EReal.coe_eq_coe_iff.1 hσ'_eq
  have hπ_opt : IsERealOptimalCoupling c (ρ₀ + m • σ') μ ν := by
    refine ⟨isCoupling_sub_add_smul_of_le hγ.1 hle hpos hσ'.1, ?_⟩
    rw [hcost_formula hPσ' hNσ', hσ'_real_eq, ← hγ_cost, hγ.2]
  exact eq_inv_smul_of_sub_add_smul_eq hle hpos (huniq _ hπ_opt)

/-! ### Section 2: `c`-Cyclic Monotonicity and Kantorovich Duality -/

/-- A measure `γ` on `X × Y` is `c`-cyclically monotone if it is concentrated on a
`c`-cyclically monotone subset of `X × Y`. -/
def IsCyclicallyMonotoneMeasure {X Y M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [AddCommMonoid M] [LE M] (c : X × Y → M) (γ : Measure (X × Y)) : Prop :=
  ∃ S : Set (X × Y), TauCeti.IsCyclicallyMonotone c S ∧ ∀ᵐ z ∂γ, z ∈ S

/-- Characteristic formula for `IsCyclicallyMonotoneMeasure`. -/
theorem isCyclicallyMonotoneMeasure_def {X Y M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [AddCommMonoid M] [LE M] (c : X × Y → M) (γ : Measure (X × Y)) :
    IsCyclicallyMonotoneMeasure c γ ↔
      ∃ S : Set (X × Y), TauCeti.IsCyclicallyMonotone c S ∧ ∀ᵐ z ∂γ, z ∈ S := by
  rfl

/-- Unfolding equivalence for `IsCyclicallyMonotoneMeasure`. -/
@[simp, grind =]
theorem isCyclicallyMonotoneMeasure_iff {X Y M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [AddCommMonoid M] [LE M] {c : X × Y → M} {γ : Measure (X × Y)} :
    IsCyclicallyMonotoneMeasure c γ ↔
      ∃ S : Set (X × Y), TauCeti.IsCyclicallyMonotone c S ∧ ∀ᵐ z ∂γ, z ∈ S := by
  rfl

/-- On second-countable spaces, a measure is `c`-cyclically monotone for a continuous real cost `c`
if and only if its topological support `γ.support` is `c`-cyclically monotone. -/
theorem isCyclicallyMonotoneMeasure_iff_support {X Y : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [TopologicalSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] {c : X × Y → ℝ} (hc : Continuous c)
    (γ : Measure (X × Y)) :
    IsCyclicallyMonotoneMeasure c γ ↔ TauCeti.IsCyclicallyMonotone c γ.support := by
  refine ⟨fun ⟨S, hS, hae⟩ ↦ ?_, fun hsupp ↦ ⟨γ.support, hsupp, Measure.support_mem_ae⟩⟩
  exact (hS.closure hc).mono
    (Measure.support_subset_of_isClosed isClosed_closure (hae.mono fun _ hz ↦ subset_closure hz))

/-- Split lower bound `TauCeti.IntegrableSplitLowerBound` induced by real functions `a ∈ L¹(μ)`
and `b ∈ L¹(ν)` satisfying `a x + b y ≤ c (x, y)`. -/
def realSplitLowerBound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {a : X → ℝ} {b : Y → ℝ} {c : X × Y → ℝ}
    (ha : Integrable a μ) (hb : Integrable b ν) (hbound : ∀ x y, a x + b y ≤ c (x, y)) :
    TauCeti.IntegrableSplitLowerBound (fun z ↦ (c z : EReal)) μ ν where
  fst := a
  snd := b
  integrable_fst := ha
  integrable_snd := hb
  le_cost x y := EReal.coe_le_coe_iff.2 (hbound x y)

/-- Characteristic formula for `realSplitLowerBound`. -/
theorem realSplitLowerBound_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {a : X → ℝ} {b : Y → ℝ} {c : X × Y → ℝ}
    (ha : Integrable a μ) (hb : Integrable b ν) (hbound : ∀ x y, a x + b y ≤ c (x, y)) :
    realSplitLowerBound ha hb hbound =
      ⟨a, b, ha, hb, fun x y ↦ EReal.coe_le_coe_iff.2 (hbound x y)⟩ := by
  rfl

/-- First marginal component of `realSplitLowerBound`. -/
@[simp, grind =]
theorem fst_realSplitLowerBound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {a : X → ℝ} {b : Y → ℝ} {c : X × Y → ℝ}
    (ha : Integrable a μ) (hb : Integrable b ν) (hbound : ∀ x y, a x + b y ≤ c (x, y)) :
    (realSplitLowerBound ha hb hbound).fst = a := by
  rfl

/-- Second marginal component of `realSplitLowerBound`. -/
@[simp, grind =]
theorem snd_realSplitLowerBound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {a : X → ℝ} {b : Y → ℝ} {c : X × Y → ℝ}
    (ha : Integrable a μ) (hb : Integrable b ν) (hbound : ∀ x y, a x + b y ≤ c (x, y)) :
    (realSplitLowerBound ha hb hbound).snd = b := by
  rfl

/-- Kantorovich duality characterization of optimal couplings on Polish probability spaces: for a
finite-valued lower semicontinuous cost `c` bounded below by upper semicontinuous `a ∈ L¹(μ)` and
`b ∈ L¹(ν)` with finite optimal transport cost, there exists a universal measurable `c`-cyclically
monotone set `Γ` (closed when `a, b, c` are continuous) such that for every coupling `γ` of `μ` and
`ν`, primal optimality, `c`-cyclic monotonicity of `γ`, and concentration on `Γ` (`γ Γᶜ = 0`) are
equivalent. -/
theorem kantorovich_duality_cyclicallyMonotone {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [PolishSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [PolishSpace Y] [BorelSpace Y] (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (a : X → ℝ) (b : Y → ℝ) (c : X × Y → ℝ)
    (ha_int : Integrable a μ) (hb_int : Integrable b ν) (ha_usc : UpperSemicontinuous a)
    (hb_usc : UpperSemicontinuous b) (hc_lsc : LowerSemicontinuous c)
    (hbound : ∀ x y, a x + b y ≤ c (x, y))
    (hfin : TauCeti.transportCostBddBelow (fun z ↦ (c z : EReal)) μ ν
      (realSplitLowerBound ha_int hb_int hbound) ≠ ⊤) :
    let hsplit := realSplitLowerBound ha_int hb_int hbound
    ∃ Γ : Set (X × Y),
      MeasurableSet Γ ∧
        TauCeti.IsCyclicallyMonotone c Γ ∧
        ((Continuous a ∧ Continuous b ∧ Continuous c) → IsClosed Γ) ∧
        ∀ (γ : Measure (X × Y)) (hγ : TauCeti.IsCoupling γ μ ν),
          ((TauCeti.planCostBddBelow γ hγ hsplit =
              TauCeti.transportCostBddBelow (fun z ↦ (c z : EReal)) μ ν hsplit) ↔
            IsCyclicallyMonotoneMeasure c γ) ∧
            (IsCyclicallyMonotoneMeasure c γ ↔ γ Γᶜ = 0) := by
  classical
  set hsplit := realSplitLowerBound ha_int hb_int hbound
  set r : X × Y → ℝ≥0∞ := hsplit.residual
  have hr_eq : ∀ z, r z = ENNReal.ofReal (c z - (a z.1 + b z.2)) := fun z ↦ by
    change hsplit.residual z = ENNReal.ofReal (c z - (a z.1 + b z.2))
    rw [hsplit.residual_def, fst_realSplitLowerBound, snd_realSplitLowerBound,
      ← EReal.coe_sub, EReal.real_coe_toENNReal]
  have hr_nn : ∀ z, 0 ≤ c z - (a z.1 + b z.2) := fun z ↦ sub_nonneg.2 (hbound z.1 z.2)
  have hr_ne_top : ∀ z, r z ≠ ⊤ := fun z ↦ by
    rw [hr_eq z]
    exact ENNReal.ofReal_ne_top
  have hcE_lsc : LowerSemicontinuous (fun z : X × Y ↦ (c z : EReal)) :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous hc_lsc EReal.coe_strictMono.monotone
  have hr_lsc : LowerSemicontinuous r := by
    change LowerSemicontinuous hsplit.residual
    rw [funext hsplit.residual_def]
    exact TauCeti.lowerSemicontinuous_residual a b hcE_lsc ha_usc hb_usc
  have hr_fin : TauCeti.transportCost r μ ν ≠ ⊤ := by
    intro htop
    apply hfin
    rw [TauCeti.transportCostBddBelow_eq_transportCost_residual_add_integral_add_integral,
      show hsplit.residual = r from rfl, htop, EReal.coe_ennreal_top, EReal.top_add_coe]
  have hr_cm_iff : ∀ {S : Set (X × Y)},
      TauCeti.IsCyclicallyMonotone r S ↔ TauCeti.IsCyclicallyMonotone c S := by
    intro S
    have hfun : r = fun z ↦ ENNReal.ofReal (c z - (a z.1 + b z.2)) := funext hr_eq
    have hadd : (fun z : X × Y ↦ c z - (a z.1 + b z.2) + a z.1 + b z.2) = c := by ext z; ring
    rw [hfun, TauCeti.isCyclicallyMonotone_ofReal_iff hr_nn,
      ← TauCeti.isCyclicallyMonotone_add_add_iff (fun z : X × Y ↦ c z - (a z.1 + b z.2)) a b,
      hadd]
  have hlub := TauCeti.isLUB_ofReal_kantorovichDualValue_boundedContinuous_of_lowerSemicontinuous
    (μ := μ) (ν := ν) hr_lsc
  set Cr : ℝ := (TauCeti.transportCost r μ ν).toReal
  have hex_pot : ∀ k : ℕ, ∃ (φ : X →ᵇ ℝ) (ψ : Y →ᵇ ℝ),
      TauCeti.DualFeasible (fun z ↦ (r z : EReal)) φ ψ ∧
        Cr - (1 / 2 : ℝ) ^ k ≤ TauCeti.kantorovichDualValue μ ν φ ψ := by
    intro k
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    by_cases hle0 : Cr - (1 / 2 : ℝ) ^ k ≤ 0
    · refine ⟨0, 0, TauCeti.dualFeasible_zero r, ?_⟩
      change Cr - (1 / 2 : ℝ) ^ k ≤ TauCeti.kantorovichDualValue μ ν (fun _ ↦ 0) (fun _ ↦ 0)
      rwa [TauCeti.kantorovichDualValue_zero]
    · push Not at hle0
      have hlt : ENNReal.ofReal (Cr - (1 / 2 : ℝ) ^ k) < TauCeti.transportCost r μ ν := by
        rw [← ENNReal.ofReal_toReal hr_fin, ENNReal.ofReal_lt_ofReal_iff']
        exact ⟨sub_lt_self Cr hpow_pos, hle0.trans (sub_lt_self Cr hpow_pos)⟩
      obtain ⟨_, ⟨φ, ψ, hfeas, rfl⟩, hr_lt⟩ := (lt_isLUB_iff hlub).1 hlt
      exact ⟨φ, ψ, hfeas, ((ENNReal.ofReal_lt_ofReal_iff').1 hr_lt).1.le⟩
  choose φ ψ hfeas hval using hex_pot
  let g : ℕ → X × Y → ℝ≥0∞ := fun k z ↦ ENNReal.ofReal ((r z).toReal - (φ k z.1 + ψ k z.2))
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦
    (hr_lsc.measurable.ennreal_toReal.sub
      (((φ k).continuous.measurable.comp measurable_fst).add
        ((ψ k).continuous.measurable.comp measurable_snd))).ennreal_ofReal
  have hg_nn : ∀ k z, 0 ≤ (r z).toReal - (φ k z.1 + ψ k z.2) := fun k z ↦
    sub_nonneg.2 <| (ENNReal.ofReal_le_iff_le_toReal (hr_ne_top z)).1 ((hfeas k).ofReal_add_le _ _)
  let S₀ : Set (X × Y) := {z | (∑' k : ℕ, g k z) ≠ ⊤}
  have hS₀_meas : MeasurableSet S₀ :=
    (Measurable.tsum hg_meas) (measurableSet_singleton ⊤).compl
  have hS₀_r_cm : TauCeti.IsCyclicallyMonotone r S₀ := by
    refine (TauCeti.isCyclicallyMonotone_setOf_tendsto (l := atTop) hfeas).mono fun z hz ↦ ?_
    refine ⟨hr_ne_top z, ?_⟩
    have ht0 : Tendsto (fun k ↦ g k z) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz
    have htr : Tendsto (fun k ↦ (g k z).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht0
    have htr' : Tendsto (fun k ↦ (r z).toReal - (φ k z.1 + ψ k z.2)) atTop (𝓝 0) :=
      htr.congr' (Eventually.of_forall fun k ↦ ENNReal.toReal_ofReal (hg_nn k z))
    simpa only [sub_sub_cancel, sub_zero] using tendsto_const_nhds (x := (r z).toReal).sub htr'
  have hS₀_cm : TauCeti.IsCyclicallyMonotone c S₀ := hr_cm_iff.1 hS₀_r_cm
  have hS₀_conull : ∀ {γ : Measure (X × Y)}, TauCeti.IsOptimalCoupling r γ μ ν → γ S₀ᶜ = 0 := by
    intro γ hopt
    have hγ := hopt.toIsCoupling
    have hγ_fin : ∫⁻ z, r z ∂γ ≠ ⊤ := hopt.lintegral_eq ▸ hr_fin
    have hr_int : Integrable (fun z ↦ (r z).toReal) γ :=
      integrable_toReal_of_lintegral_ne_top hr_lsc.measurable.aemeasurable hγ_fin
    have htsum_lt : ∫⁻ z, (∑' k : ℕ, g k z) ∂γ < ⊤ := by
      rw [lintegral_tsum fun k ↦ (hg_meas k).aemeasurable]
      have hterm_le : ∀ k : ℕ, ∫⁻ z, g k z ∂γ ≤ ((1 / 2 : ℝ≥0∞)) ^ k := by
        intro k
        have hφ_int : Integrable (φ k) μ := (φ k).integrable μ
        have hψ_int : Integrable (ψ k) ν := (ψ k).integrable ν
        have hsum_int : Integrable (fun z : X × Y ↦ φ k z.1 + ψ k z.2) γ :=
          hγ.integrable_add_split hφ_int hψ_int
        have hgk_eq : ∫⁻ z, g k z ∂γ =
            ENNReal.ofReal (Cr - TauCeti.kantorovichDualValue μ ν (φ k) (ψ k)) := by
          dsimp [g]
          rw [← ofReal_integral_eq_lintegral_ofReal
              (f := fun z ↦ (r z).toReal - (φ k z.1 + ψ k z.2)) (hr_int.sub hsum_int)
              (ae_of_all γ (hg_nn k)),
            integral_sub hr_int hsum_int,
            integral_toReal hr_lsc.measurable.aemeasurable
              (ae_of_all γ fun z ↦ (hr_ne_top z).lt_top),
            hopt.lintegral_eq, ← TauCeti.kantorovichDualValue_eq_integral hγ hφ_int hψ_int]
        have hpow_eq : ENNReal.ofReal ((1 / 2 : ℝ) ^ k) = ((1 / 2 : ℝ≥0∞)) ^ k := by
          rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos zero_lt_two,
            ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        rw [hgk_eq, ← hpow_eq]
        exact ENNReal.ofReal_le_ofReal (by linarith [hval k])
      calc
        ∑' k : ℕ, ∫⁻ z, g k z ∂γ ≤ ∑' k : ℕ, ((1 / 2 : ℝ≥0∞)) ^ k := tsum_le_tsum hterm_le
        _ < ⊤ := by
          rw [ENNReal.tsum_geometric]
          have hsub_ne : (1 : ℝ≥0∞) - 1 / 2 ≠ 0 := by norm_num
          exact ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hsub_ne)
    have hae : ∀ᵐ z ∂γ, (∑' k : ℕ, g k z) < ⊤ :=
      ae_lt_top (Measurable.tsum hg_meas) htsum_lt.ne
    exact ae_iff.1 (hae.mono fun _ hz ↦ hz.ne)
  let Γ : Set (X × Y) := if Continuous c then closure S₀ else S₀
  have hS₀_sub : S₀ ⊆ Γ := by dsimp [Γ]; split_ifs; exacts [subset_closure, Subset.rfl]
  have hΓ_meas : MeasurableSet Γ := by
    dsimp [Γ]; split_ifs; exacts [isClosed_closure.measurableSet, hS₀_meas]
  have hΓ_cm : TauCeti.IsCyclicallyMonotone c Γ := by
    dsimp [Γ]; split_ifs with hc_cont; exacts [hS₀_cm.closure hc_cont, hS₀_cm]
  have hΓ_closed : (Continuous a ∧ Continuous b ∧ Continuous c) → IsClosed Γ := by
    intro hcont
    dsimp [Γ]
    rw [ite_eq_left_iff.2 fun h ↦ absurd hcont.2.2 h]
    exact isClosed_closure
  refine ⟨Γ, hΓ_meas, hΓ_cm, hΓ_closed, fun γ hγ ↦ ?_⟩
  have h12 : TauCeti.planCostBddBelow γ hγ hsplit =
      TauCeti.transportCostBddBelow (fun z ↦ (c z : EReal)) μ ν hsplit → γ Γᶜ = 0 := fun hplan ↦
    measure_mono_null (compl_subset_compl.2 hS₀_sub)
      (hS₀_conull ((planCostBddBelow_eq_transportCostBddBelow_iff hγ hsplit).1 hplan))
  have h23 : γ Γᶜ = 0 → IsCyclicallyMonotoneMeasure c γ := fun hnull ↦
    ⟨Γ, hΓ_cm, ae_iff.2 hnull⟩
  have h31 : IsCyclicallyMonotoneMeasure c γ →
      TauCeti.planCostBddBelow γ hγ hsplit =
        TauCeti.transportCostBddBelow (fun z ↦ (c z : EReal)) μ ν hsplit := by
    rintro ⟨S, hS_cm, hγS⟩
    exact (planCostBddBelow_eq_transportCostBddBelow_iff hγ hsplit).2
      (hγ.isOptimalCoupling_of_isCyclicallyMonotone hr_lsc.measurable hr_ne_top
        (hr_cm_iff.2 hS_cm) hγS)
  exact ⟨⟨fun h ↦ h23 (h12 h), h31⟩, ⟨fun h ↦ h12 (h31 h), h23⟩⟩

/-! ### Section 3: Moment-Restricted Probabilities and Absolutely Continuous Couplings -/

/-- The class `𝒫_c(X)` of probability measures on `X` with finite `cX`-moment (`cX ∈ L¹(μ)`). -/
def ProbWithMoment {X : Type*} [MeasurableSpace X] (cX : X → ℝ) : Set (Measure X) :=
  {μ | IsProbabilityMeasure μ ∧ Integrable cX μ}

/-- Characteristic set-builder formula for `ProbWithMoment`. -/
theorem probWithMoment_def {X : Type*} [MeasurableSpace X] (cX : X → ℝ) :
    ProbWithMoment cX = {μ | IsProbabilityMeasure μ ∧ Integrable cX μ} := by
  rfl

/-- Membership equivalence for `ProbWithMoment`. -/
@[simp, grind =]
theorem mem_probWithMoment_iff {X : Type*} [MeasurableSpace X] {cX : X → ℝ} {μ : Measure X} :
    μ ∈ ProbWithMoment cX ↔ IsProbabilityMeasure μ ∧ Integrable cX μ := by
  rfl

/-- First projection: every element of `ProbWithMoment cX` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_probWithMoment {X : Type*} [MeasurableSpace X]
    {cX : X → ℝ} {μ : Measure X} (hμ : μ ∈ ProbWithMoment cX) : IsProbabilityMeasure μ :=
  hμ.1

/-- Second projection: `cX` is integrable against every element of `ProbWithMoment cX`. -/
theorem integrable_of_mem_probWithMoment {X : Type*} [MeasurableSpace X]
    {cX : X → ℝ} {μ : Measure X} (hμ : μ ∈ ProbWithMoment cX) : Integrable cX μ :=
  hμ.2

/-- Elementary `p`-th power triangle bound `dist x y ^ p ≤ 2 ^ p * (dist x x₀ ^ p + dist y x₀ ^ p)`
underlying the Wasserstein moment specialization of `ProbWithMoment`. -/
theorem dist_rpow_le_two_rpow_mul_add {X : Type*} [PseudoMetricSpace X] (x y x₀ : X)
    {p : ℝ} (hp : 0 ≤ p) :
    dist x y ^ p ≤ (2 : ℝ) ^ p * (dist x x₀ ^ p + dist y x₀ ^ p) := by
  let m := max (dist x x₀) (dist y x₀)
  have hm_nn : 0 ≤ m := le_trans dist_nonneg (le_max_left _ _)
  have hdist_le : dist x y ≤ 2 * m := by
    linarith [dist_triangle x x₀ y, dist_comm x₀ y, le_max_left (dist x x₀) (dist y x₀),
      le_max_right (dist x x₀) (dist y x₀)]
  have h1 : dist x y ^ p ≤ (2 * m) ^ p := Real.rpow_le_rpow dist_nonneg hdist_le hp
  rw [Real.mul_rpow zero_le_two hm_nn] at h1
  have hm_pow : m ^ p ≤ dist x x₀ ^ p + dist y x₀ ^ p := by
    rcases max_cases (dist x x₀) (dist y x₀) with ⟨heq, _⟩ | ⟨heq, _⟩
    · dsimp [m]; rw [heq]; exact le_add_of_nonneg_right (Real.rpow_nonneg dist_nonneg p)
    · dsimp [m]; rw [heq]; exact le_add_of_nonneg_left (Real.rpow_nonneg dist_nonneg p)
  exact h1.trans (mul_le_mul_of_nonneg_left hm_pow (Real.rpow_nonneg zero_le_two p))

/-- Membership in `ProbWithMoment (fun x ↦ 2 ^ p * dist x x₀ ^ p)` is equivalent to being a
probability measure with finite `p`-th metric moment `∫ dist(x, x₀)^p dμ < ∞`. -/
theorem mem_probWithMoment_dist_rpow_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (x₀ : X) (p : ℝ) {μ : Measure X} :
    μ ∈ ProbWithMoment (fun x ↦ (2 : ℝ) ^ p * dist x x₀ ^ p) ↔
      IsProbabilityMeasure μ ∧ Integrable (fun x ↦ dist x x₀ ^ p) μ := by
  rw [mem_probWithMoment_iff,
    integrable_const_mul_iff (isUnit_iff_ne_zero.2 (Real.rpow_pos_of_pos zero_lt_two p).ne')]

/-- Any probability measure `ω` absolutely continuous with respect to an optimal coupling `γ` of
finite cost for a nonnegative continuous real cost `c` on Polish Borel probability spaces is an
optimal coupling between its marginals `ω.fst` and `ω.snd`. -/
theorem isOptimalCoupling_of_absolutelyContinuous {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [PolishSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [PolishSpace Y] [BorelSpace Y] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    {c : X × Y → ℝ} (hc_cont : Continuous c) (hc_nn : ∀ z, 0 ≤ c z)
    {γ ω : Measure (X × Y)} (hγ : TauCeti.IsOptimalCoupling (ennrealCost c) γ μ ν)
    (hfin : kantorovichFunctional c γ ≠ ⊤) [IsProbabilityMeasure ω] (hωγ : ω ≪ γ) :
    IsProbabilityMeasure ω.fst ∧
      IsProbabilityMeasure ω.snd ∧
      TauCeti.IsOptimalCoupling (ennrealCost c) ω ω.fst ω.snd := by
  have hfst : IsProbabilityMeasure ω.fst := ⟨by simp⟩
  have hsnd : IsProbabilityMeasure ω.snd := ⟨by simp⟩
  have hcost_fin : TauCeti.transportCost (ennrealCost c) μ ν ≠ ⊤ := hγ.lintegral_eq ▸ hfin
  have hsupp_enn : TauCeti.IsCyclicallyMonotone (ennrealCost c) γ.support :=
    hγ.isCyclicallyMonotone_support (continuous_ennrealCost hc_cont) hcost_fin
  have hsupp_real : TauCeti.IsCyclicallyMonotone c γ.support :=
    (TauCeti.isCyclicallyMonotone_ofReal_iff hc_nn).1 hsupp_enn
  have hω_enn : TauCeti.IsCyclicallyMonotone (ennrealCost c) ω.support :=
    (TauCeti.isCyclicallyMonotone_ofReal_iff hc_nn).2 (hsupp_real.mono hωγ.support_mono)
  have hω_coup : TauCeti.IsCoupling ω ω.fst ω.snd := ⟨rfl, rfl⟩
  refine ⟨hfst, hsnd, ?_⟩
  exact hω_coup.isOptimalCoupling_of_isCyclicallyMonotone
    (measurable_ennrealCost hc_cont.measurable) (ennrealCost_ne_top c) hω_enn Measure.support_mem_ae

/-- Companion bound: if `ω` has finite Kantorovich functional `kantorovichFunctional c ω ≠ ⊤`,
then the optimal transport cost between `ω.fst` and `ω.snd` is finite. -/
theorem transportCost_ne_top_of_kantorovichFunctional_ne_top {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → ℝ} {ω : Measure (X × Y)}
    (hfin : kantorovichFunctional c ω ≠ ⊤) :
    TauCeti.transportCost (ennrealCost c) ω.fst ω.snd ≠ ⊤ :=
  ne_top_of_le_ne_top hfin (TauCeti.transportCost_le_lintegral ⟨rfl, rfl⟩ (ennrealCost c))

/-- Reweighting of a coupling `γ` by the Radon–Nikodym derivative `dη/dμ` pulled back along the
first coordinate: `ω(dz) = (dη/dμ)(z.1) γ(dz)`. -/
def pushedCoupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (γ : Measure (X × Y)) (μ η : Measure X) : Measure (X × Y) :=
  γ.withDensity (fun z ↦ η.rnDeriv μ z.1)

/-- Characteristic formula for `pushedCoupling`. -/
theorem pushedCoupling_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (γ : Measure (X × Y)) (μ η : Measure X) :
    pushedCoupling γ μ η = γ.withDensity (fun z ↦ η.rnDeriv μ z.1) := by
  rfl

/-- Set evaluation of `pushedCoupling` on measurable sets. -/
@[simp, grind =]
theorem pushedCoupling_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (γ : Measure (X × Y)) (μ η : Measure X) {s : Set (X × Y)} (hs : MeasurableSet s) :
    pushedCoupling γ μ η s = ∫⁻ z in s, η.rnDeriv μ z.1 ∂γ :=
  withDensity_apply _ hs

/-- `pushedCoupling γ μ η` is always absolutely continuous with respect to `γ`. -/
theorem pushedCoupling_absolutelyContinuous {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (γ : Measure (X × Y)) (μ η : Measure X) : pushedCoupling γ μ η ≪ γ :=
  withDensity_absolutelyContinuous γ _

/-- When `γ` is a finite coupling with first marginal `μ` and `η` is a finite measure with
`η ≪ μ`, the first marginal of `pushedCoupling γ μ η` is `η`. -/
theorem fst_pushedCoupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {γ : Measure (X × Y)} {μ η : Measure X} {ν : Measure Y} [IsFiniteMeasure γ]
    [IsFiniteMeasure η] (hγ : TauCeti.IsCoupling γ μ ν) (hημ : η ≪ μ) :
    (pushedCoupling γ μ η).fst = η := by
  have : IsFiniteMeasure μ := by rw [← hγ.fst_eq]; infer_instance
  ext s hs
  have hpre : (Prod.fst ⁻¹' s).indicator (fun z : X × Y ↦ η.rnDeriv μ z.1) =
      fun z ↦ s.indicator (η.rnDeriv μ) z.1 := rfl
  rw [Measure.fst_apply hs, pushedCoupling_apply γ μ η (hs.preimage measurable_fst),
    ← lintegral_indicator (hs.preimage measurable_fst), hpre,
    hγ.lintegral_comp_fst ((η.measurable_rnDeriv μ).indicator hs).aemeasurable,
    lintegral_indicator hs, ← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq η μ hημ]

/-- Under `η ≪ μ`, `pushedCoupling γ μ η` couples `η` with its second marginal. -/
theorem isCoupling_pushedCoupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {γ : Measure (X × Y)} {μ η : Measure X} {ν : Measure Y} [IsFiniteMeasure γ]
    [IsFiniteMeasure η] (hγ : TauCeti.IsCoupling γ μ ν) (hημ : η ≪ μ) :
    TauCeti.IsCoupling (pushedCoupling γ μ η) η (pushedCoupling γ μ η).snd :=
  ⟨fst_pushedCoupling hγ hημ, rfl⟩

/-- When `η` is a probability measure with `η ≪ μ`, `pushedCoupling γ μ η` is a probability
measure. -/
theorem isProbabilityMeasure_pushedCoupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {γ : Measure (X × Y)} {μ η : Measure X} {ν : Measure Y} [IsFiniteMeasure γ]
    [IsProbabilityMeasure η] (hγ : TauCeti.IsCoupling γ μ ν) (hημ : η ≪ μ) :
    IsProbabilityMeasure (pushedCoupling γ μ η) :=
  (isCoupling_pushedCoupling hγ hημ).isProbabilityMeasure

/-- When `η` is a probability measure with `η ≪ μ`, the second marginal of `pushedCoupling γ μ η`
is a probability measure. -/
theorem isProbabilityMeasure_snd_pushedCoupling {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {γ : Measure (X × Y)} {μ η : Measure X} {ν : Measure Y}
    [IsFiniteMeasure γ] [IsProbabilityMeasure η] (hγ : TauCeti.IsCoupling γ μ ν) (hημ : η ≪ μ) :
    IsProbabilityMeasure (pushedCoupling γ μ η).snd :=
  (isCoupling_pushedCoupling hγ hημ).isProbabilityMeasure_right

/-- Lebesgue integral against `pushedCoupling γ μ η` for an almost everywhere measurable
nonnegative integrand. -/
theorem lintegral_pushedCoupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (γ : Measure (X × Y)) (μ η : Measure X) {f : X × Y → ℝ≥0∞} (hf : AEMeasurable f γ) :
    ∫⁻ z, f z ∂pushedCoupling γ μ η = ∫⁻ z, η.rnDeriv μ z.1 * f z ∂γ :=
  lintegral_withDensity_eq_lintegral_mul₀
    ((η.measurable_rnDeriv μ).comp measurable_fst).aemeasurable hf

private theorem kantorovichFunctional_ne_top_of_probWithMoment {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → ℝ} {cX : X → ℝ} {cY : Y → ℝ}
    (hc_le : ∀ x y, c (x, y) ≤ cX x + cY y) {μ : Measure X} {ν : Measure Y}
    {γ : Measure (X × Y)} (hμ : μ ∈ ProbWithMoment cX) (hν : ν ∈ ProbWithMoment cY)
    (hγ : TauCeti.IsCoupling γ μ ν) : kantorovichFunctional c γ ≠ ⊤ := by
  have hx_m : AEMeasurable (fun x ↦ ENNReal.ofReal |cX x|) μ :=
    hμ.2.abs.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hy_m : AEMeasurable (fun y ↦ ENNReal.ofReal |cY y|) ν :=
    hν.2.abs.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hx_γ : AEMeasurable (fun z : X × Y ↦ ENNReal.ofReal |cX z.1|) γ :=
    hx_m.comp_quasiMeasurePreserving hγ.measurePreserving_fst.quasiMeasurePreserving
  have hle : kantorovichFunctional c γ ≤
      (∫⁻ x, ENNReal.ofReal |cX x| ∂μ) + ∫⁻ y, ENNReal.ofReal |cY y| ∂ν := by
    calc
      kantorovichFunctional c γ
          ≤ ∫⁻ z, (ENNReal.ofReal |cX z.1| + ENNReal.ofReal |cY z.2|) ∂γ := by
        refine lintegral_mono fun z ↦ ?_
        have hz : c z ≤ |cX z.1| + |cY z.2| :=
          (hc_le z.1 z.2).trans (add_le_add (le_abs_self _) (le_abs_self _))
        exact (ENNReal.ofReal_le_ofReal hz).trans ENNReal.ofReal_add_le
      _ = (∫⁻ z, ENNReal.ofReal |cX z.1| ∂γ) + ∫⁻ z, ENNReal.ofReal |cY z.2| ∂γ :=
        lintegral_add_left' hx_γ _
      _ = (∫⁻ x, ENNReal.ofReal |cX x| ∂μ) + ∫⁻ y, ENNReal.ofReal |cY y| ∂ν := by
        rw [hγ.lintegral_comp_fst hx_m, hγ.lintegral_comp_snd hy_m]
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨hμ.2.abs.lintegral_lt_top.ne, hν.2.abs.lintegral_lt_top.ne⟩) hle

/-- Reweighting an optimal coupling `γ` between `μ ∈ 𝒫_c(X)` and `ν ∈ 𝒫_c(Y)` by `dη/dμ` for
`η ∈ 𝒫_c(X)` with `η ≪ μ` and essentially bounded Radon–Nikodym derivative `(dη/dμ)(x) < M` yields
an optimal probability coupling `ω = pushedCoupling γ μ η` of finite transport cost between `η` and
`ω.snd`. -/
theorem isOptimalCoupling_pushedCoupling_of_rnDeriv_lt {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [PolishSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [PolishSpace Y] [BorelSpace Y] {c : X × Y → ℝ} {cX : X → ℝ} {cY : Y → ℝ}
    (hc_cont : Continuous c) (hc_nn : ∀ z, 0 ≤ c z) (hc_le : ∀ x y, c (x, y) ≤ cX x + cY y)
    {μ : Measure X} {ν : Measure Y} {γ : Measure (X × Y)} (hμ : μ ∈ ProbWithMoment cX)
    (hν : ν ∈ ProbWithMoment cY) (hγ : TauCeti.IsOptimalCoupling (ennrealCost c) γ μ ν)
    {η : Measure X} (hη : η ∈ ProbWithMoment cX) (hημ : η ≪ μ) {M : ℝ}
    (hM : ∀ᵐ x ∂μ, (η.rnDeriv μ x).toReal < M) :
    let ω := pushedCoupling γ μ η
    IsProbabilityMeasure ω ∧
      kantorovichFunctional c ω ≠ ⊤ ∧
      TauCeti.IsOptimalCoupling (ennrealCost c) ω η ω.snd := by
  have : IsProbabilityMeasure μ := hμ.1
  have : IsProbabilityMeasure ν := hν.1
  have : IsProbabilityMeasure η := hη.1
  have : IsFiniteMeasure γ := hγ.toIsCoupling.isFiniteMeasure
  set ω : Measure (X × Y) := pushedCoupling γ μ η
  have hω_coup : TauCeti.IsCoupling ω η ω.snd := isCoupling_pushedCoupling hγ.toIsCoupling hημ
  have hω_prob : IsProbabilityMeasure ω := hω_coup.isProbabilityMeasure
  have hγ_fin : kantorovichFunctional c γ ≠ ⊤ :=
    kantorovichFunctional_ne_top_of_probWithMoment hc_le hμ hν hγ.toIsCoupling
  have hω_le_meas : ω ≤ ENNReal.ofReal M • γ := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    have hrn_μ : ∀ᵐ x ∂μ, η.rnDeriv μ x ≤ ENNReal.ofReal M := by
      filter_upwards [Measure.rnDeriv_lt_top η μ, hM] with x hx_top hx_lt
      rw [← ENNReal.ofReal_toReal hx_top.ne]
      exact ENNReal.ofReal_le_ofReal hx_lt.le
    have hrn_γ := hγ.toIsCoupling.measurePreserving_fst.quasiMeasurePreserving.ae hrn_μ
    calc
      ω s = ∫⁻ z in s, η.rnDeriv μ z.1 ∂γ := pushedCoupling_apply γ μ η hs
      _ ≤ ∫⁻ _ in s, ENNReal.ofReal M ∂γ :=
        setLIntegral_mono_ae' hs (hrn_γ.mono fun _ hz _ ↦ hz)
      _ = (ENNReal.ofReal M • γ) s := by simp [lintegral_const]
  have hω_fin : kantorovichFunctional c ω ≠ ⊤ := by
    have hx_m : AEMeasurable (fun x ↦ ENNReal.ofReal |cX x|) η :=
      hη.2.abs.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hy_m : AEMeasurable (fun y ↦ ENNReal.ofReal |cY y|) ν :=
      hν.2.abs.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hx_ω : AEMeasurable (fun z : X × Y ↦ ENNReal.ofReal |cX z.1|) ω :=
      hx_m.comp_quasiMeasurePreserving hω_coup.measurePreserving_fst.quasiMeasurePreserving
    have hy_bound : ∫⁻ z, ENNReal.ofReal |cY z.2| ∂ω ≤
        ENNReal.ofReal M * ∫⁻ y, ENNReal.ofReal |cY y| ∂ν := by
      calc
        ∫⁻ z, ENNReal.ofReal |cY z.2| ∂ω
            ≤ ∫⁻ z, ENNReal.ofReal |cY z.2| ∂(ENNReal.ofReal M • γ) :=
          lintegral_mono' hω_le_meas le_rfl
        _ = ENNReal.ofReal M * ∫⁻ y, ENNReal.ofReal |cY y| ∂ν := by
          rw [lintegral_smul_measure, smul_eq_mul, hγ.toIsCoupling.lintegral_comp_snd hy_m]
    have hle : kantorovichFunctional c ω ≤
        (∫⁻ x, ENNReal.ofReal |cX x| ∂η) +
          ENNReal.ofReal M * ∫⁻ y, ENNReal.ofReal |cY y| ∂ν := by
      calc
        kantorovichFunctional c ω
            ≤ ∫⁻ z, (ENNReal.ofReal |cX z.1| + ENNReal.ofReal |cY z.2|) ∂ω := by
          refine lintegral_mono fun z ↦ ?_
          have hz : c z ≤ |cX z.1| + |cY z.2| :=
            (hc_le z.1 z.2).trans (add_le_add (le_abs_self _) (le_abs_self _))
          exact (ENNReal.ofReal_le_ofReal hz).trans ENNReal.ofReal_add_le
        _ = (∫⁻ z, ENNReal.ofReal |cX z.1| ∂ω) + ∫⁻ z, ENNReal.ofReal |cY z.2| ∂ω :=
          lintegral_add_left' hx_ω _
        _ ≤ (∫⁻ x, ENNReal.ofReal |cX x| ∂η) +
            ENNReal.ofReal M * ∫⁻ y, ENNReal.ofReal |cY y| ∂ν := by
          rw [hω_coup.lintegral_comp_fst hx_m]
          exact add_le_add le_rfl hy_bound
    exact ne_top_of_le_ne_top
      (ENNReal.add_ne_top.2 ⟨hη.2.abs.lintegral_lt_top.ne,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν.2.abs.lintegral_lt_top.ne⟩) hle
  obtain ⟨_, _, hω_opt⟩ := isOptimalCoupling_of_absolutelyContinuous hc_cont hc_nn hγ hγ_fin
    (pushedCoupling_absolutelyContinuous γ μ η)
  rw [hω_coup.fst_eq] at hω_opt
  exact ⟨hω_prob, hω_fin, hω_opt⟩

/-- If a coupling `γ` of `μ` and `ν` is concentrated on a `c`-cyclically monotone set `Γ` on which
`c(x, y) ≤ A * cX(x) + B`, then for any `η ∈ 𝒫_c(X)` with `η ≪ μ`, `ω = pushedCoupling γ μ η` has
finite transport cost and is an optimal probability coupling between `η` and `ω.snd`. -/
theorem isOptimalCoupling_pushedCoupling_of_cost_le_on_set {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [PolishSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [PolishSpace Y] [BorelSpace Y] {c : X × Y → ℝ} (hc_cont : Continuous c) (hc_nn : ∀ z, 0 ≤ c z)
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    {γ : Measure (X × Y)} (hγ : TauCeti.IsCoupling γ μ ν) {Γ : Set (X × Y)}
    (hΓ : TauCeti.IsCyclicallyMonotone c Γ) (hγΓ : γ Γᶜ = 0) {cX : X → ℝ} {η : Measure X}
    (hη : η ∈ ProbWithMoment cX) (hημ : η ≪ μ) {A B : ℝ}
    (hbound : ∀ z ∈ Γ, c z ≤ A * cX z.1 + B) :
    let ω := pushedCoupling γ μ η
    IsProbabilityMeasure ω ∧
      kantorovichFunctional c ω ≠ ⊤ ∧
      TauCeti.IsOptimalCoupling (ennrealCost c) ω η ω.snd := by
  have : IsProbabilityMeasure η := hη.1
  have : IsFiniteMeasure γ := hγ.isFiniteMeasure
  set ω : Measure (X × Y) := pushedCoupling γ μ η
  have hω_coup : TauCeti.IsCoupling ω η ω.snd := isCoupling_pushedCoupling hγ hημ
  have hω_prob : IsProbabilityMeasure ω := hω_coup.isProbabilityMeasure
  have : IsProbabilityMeasure ω.snd := hω_coup.isProbabilityMeasure_right
  have hω_ae : ∀ᵐ z ∂ω, z ∈ Γ := ae_iff.2 (pushedCoupling_absolutelyContinuous γ μ η hγΓ)
  have hω_fin : kantorovichFunctional c ω ≠ ⊤ := by
    let g : X → ℝ := fun x ↦ |A| * |cX x| + |B|
    have hg_int : Integrable g η := (hη.2.abs.const_mul |A|).add (integrable_const |B|)
    have hg_m : AEMeasurable (fun x ↦ ENNReal.ofReal (g x)) η :=
      hg_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hle : kantorovichFunctional c ω ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂η := by
      rw [← hω_coup.lintegral_comp_fst hg_m]
      refine lintegral_mono_ae (hω_ae.mono fun z hz ↦ ?_)
      have hz_le : c z ≤ g z.1 := calc
        c z ≤ A * cX z.1 + B := hbound z hz
        _ ≤ |A * cX z.1 + B| := le_abs_self _
        _ ≤ |A * cX z.1| + |B| := abs_add_le _ _
        _ = |A| * |cX z.1| + |B| := by rw [abs_mul]
      exact ENNReal.ofReal_le_ofReal hz_le
    exact ne_top_of_le_ne_top hg_int.lintegral_lt_top.ne hle
  have hΓ_enn : TauCeti.IsCyclicallyMonotone (ennrealCost c) Γ :=
    (TauCeti.isCyclicallyMonotone_ofReal_iff hc_nn).2 hΓ
  have hω_opt : TauCeti.IsOptimalCoupling (ennrealCost c) ω η ω.snd :=
    hω_coup.isOptimalCoupling_of_isCyclicallyMonotone (measurable_ennrealCost hc_cont.measurable)
      (ennrealCost_ne_top c) hΓ_enn hω_ae
  exact ⟨hω_prob, hω_fin, hω_opt⟩

/-- Concrete Polish counterexample on `ℝ` showing that the hypotheses of the affine-cost-bound
reweighting theorem (`c(x, y) ≤ cX(x) + cY(y)` everywhere and `c(x, y) ≤ A * cX(x) + B` on a
closed `c`-cyclically monotone set `Γ` carrying `γ`) do not imply
`cY ∈ L¹((pushedCoupling γ μ η).snd)` without an upper bound on `|cY|` itself along `Γ`. -/
theorem rnKernelB_second_claim_counterexample :
    ∃ (c : ℝ × ℝ → ℝ) (cX cY : ℝ → ℝ) (μ ν η : Measure ℝ) (γ : Measure (ℝ × ℝ))
      (Γ : Set (ℝ × ℝ)) (A B : ℝ),
      Continuous c ∧ (∀ z, 0 ≤ c z) ∧ (∀ x y, c (x, y) ≤ cX x + cY y) ∧
        μ ∈ ProbWithMoment cX ∧ ν ∈ ProbWithMoment cY ∧
        TauCeti.IsOptimalCoupling (ennrealCost c) γ μ ν ∧
        MeasurableSet Γ ∧ IsClosed Γ ∧ TauCeti.IsCyclicallyMonotone c Γ ∧ γ Γᶜ = 0 ∧
        η ∈ ProbWithMoment cX ∧ η ≪ μ ∧ (∀ z ∈ Γ, c z ≤ A * cX z.1 + B) ∧
        ¬ Integrable cY (pushedCoupling γ μ η).snd := by
  let c : ℝ × ℝ → ℝ := fun z ↦ min |z.1 - z.2| 1
  let cX : ℝ → ℝ := fun x ↦ |x|
  let cY : ℝ → ℝ := fun y ↦ |y|
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let T : ℝ → ℝ := fun x ↦ 3 + |x| ^ (-(1 / 2 : ℝ))
  let ν : Measure ℝ := μ.map T
  let γ : Measure (ℝ × ℝ) := μ.map (fun x ↦ (x, T x))
  let Γ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Ici (3 : ℝ)
  let w : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * |x| ^ (-(1 / 2 : ℝ))
  let η : Measure ℝ := μ.withDensity (fun x ↦ ENNReal.ofReal (w x))
  have hc_cont : Continuous c := (continuous_fst.sub continuous_snd).abs.min continuous_const
  have hc_nn : ∀ z, 0 ≤ c z := fun _ ↦ le_min (abs_nonneg _) zero_le_one
  have hc_le : ∀ x y, c (x, y) ≤ cX x + cY y := fun x y ↦
    (min_le_left _ _).trans ((abs_sub_le x 0 y).trans (by simp [cX, cY]))
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  have hμ_cX : Integrable cX μ :=
    (continuous_abs.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hT_meas : Measurable T := measurable_const.add (continuous_abs.measurable.pow_const _)
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hT_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hrpow_int : Integrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) μ :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by norm_num)
  have hrpow_abs_int : Integrable (fun x : ℝ ↦ |x| ^ (-(1 / 2 : ℝ))) μ :=
    hrpow_int.congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by dsimp only; rw [abs_of_pos hx.1])
  have hT_nn : ∀ x, 0 ≤ T x := fun x ↦ by
    dsimp [T]; linarith [Real.rpow_nonneg (abs_nonneg x) (-(1 / 2 : ℝ))]
  have hν_cY : Integrable cY ν := by
    rw [integrable_map_measure continuous_abs.aestronglyMeasurable hT_meas.aemeasurable]
    exact ((integrable_const (3 : ℝ)).add hrpow_abs_int).congr
      (ae_of_all μ fun x ↦ (abs_of_nonneg (hT_nn x)).symm)
  have hΓ_closed : IsClosed Γ := isClosed_Icc.prod isClosed_Ici
  have hΓ_meas : MeasurableSet Γ := hΓ_closed.measurableSet
  have hc_on_Γ : ∀ {x y : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Ici (3 : ℝ) → c (x, y) = 1 := by
    intro x y hx hy
    dsimp [c]
    have hdiff : 1 ≤ |x - y| := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2, mem_Ici.1 hy])]
      linarith [hx.2, mem_Ici.1 hy]
    exact min_eq_right hdiff
  have hΓ_cm : TauCeti.IsCyclicallyMonotone c Γ := by
    rw [TauCeti.isCyclicallyMonotone_iff]
    intro n x y hmem σ
    have h1 : ∀ i, c (x i, y i) = 1 := fun i ↦ hc_on_Γ (hmem i).1 (hmem i).2
    have h2 : ∀ i, c (x i, y (σ i)) = 1 := fun i ↦ hc_on_Γ (hmem i).1 (hmem (σ i)).2
    simp [h1, h2]
  have hγ_coup : TauCeti.IsCoupling γ μ ν :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable aemeasurable_id hT_meas.aemeasurable
      Measure.map_id rfl
  have hγΓ : γ Γᶜ = 0 := by
    dsimp only [γ, μ]
    rw [Measure.map_apply (measurable_id'.prodMk hT_meas) hΓ_meas.compl,
      Measure.restrict_apply ((measurable_id'.prodMk hT_meas) hΓ_meas.compl)]
    have hempty : (fun x ↦ (x, T x)) ⁻¹' Γᶜ ∩ Set.Ioo 0 1 = ∅ := by
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro x ⟨hxnot, hx0, hx1⟩
      exact hxnot ⟨⟨hx0.le, hx1.le⟩, mem_Ici.2 (by
        dsimp [T]; linarith [Real.rpow_nonneg (abs_nonneg x) (-(1 / 2 : ℝ))])⟩
    rw [hempty, measure_empty]
  have hγ_opt : TauCeti.IsOptimalCoupling (ennrealCost c) γ μ ν :=
    hγ_coup.isOptimalCoupling_of_isCyclicallyMonotone (measurable_ennrealCost hc_cont.measurable)
      (ennrealCost_ne_top c) ((TauCeti.isCyclicallyMonotone_ofReal_iff hc_nn).2 hΓ_cm)
      (ae_iff.2 hγΓ)
  have hw_meas : Measurable w := measurable_const.mul (continuous_abs.measurable.pow_const _)
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦
    mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg x) _)
  have hw_int : Integrable w μ := hrpow_abs_int.const_mul (1 / 2 : ℝ)
  have hημ : η ≪ μ := withDensity_absolutelyContinuous μ _
  have hη_prob : IsProbabilityMeasure η := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hw_int (ae_of_all μ hw_nn)]
    have hint_eq : ∫ x, w x ∂μ = (1 / 2 : ℝ) * ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (-(1 / 2 : ℝ)) := by
      dsimp [w, μ]
      rw [integral_const_mul]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [abs_of_pos hx.1]
    have hIoo_val : ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (-(1 / 2 : ℝ)) = 2 := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
      have h0 : (0 : ℝ) ^ (-(1 / 2 : ℝ) + 1) = 0 := by norm_num
      norm_num [h0]
    rw [hint_eq, hIoo_val]
    norm_num
  have hη_cX : Integrable cX η := by
    refine Integrable.of_bound continuous_abs.aestronglyMeasurable 1 ?_
    have hμ_le : ∀ᵐ x ∂μ, ‖cX x‖ ≤ 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp [cX, abs_of_pos hx.1, hx.2.le]
    exact hημ.ae_le hμ_le
  have hbound : ∀ z ∈ Γ, c z ≤ (0 : ℝ) * cX z.1 + 1 := fun z _ ↦ by
    dsimp [c]; linarith [min_le_right |z.1 - z.2| 1]
  have hnot_int : ¬ Integrable cY (pushedCoupling γ μ η).snd := by
    intro hint
    set ω := pushedCoupling γ μ η
    have : IsFiniteMeasure γ := hγ_coup.isFiniteMeasure
    have hω_coup : TauCeti.IsCoupling ω η ω.snd := isCoupling_pushedCoupling hγ_coup hημ
    have hcomp_int : Integrable (fun z : ℝ × ℝ ↦ cY z.2) ω := hω_coup.integrable_comp_snd hint
    have hfin_lin : ∫⁻ z, ENNReal.ofReal (cY z.2) ∂ω < ⊤ := by
      simpa only [cY, abs_abs] using hcomp_int.abs.lintegral_lt_top
    have hf_meas : Measurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal (cY z.2)) :=
      (continuous_abs.comp continuous_snd).measurable.ennreal_ofReal
    have hrn_eq : η.rnDeriv μ =ᵐ[μ] fun x ↦ ENNReal.ofReal (w x) :=
      Measure.rnDeriv_withDensity μ hw_meas.ennreal_ofReal
    have hlin_eq : ∫⁻ z, ENNReal.ofReal (cY z.2) ∂ω =
        ∫⁻ x, ENNReal.ofReal (w x) * ENNReal.ofReal (cY (T x)) ∂μ := by
      rw [lintegral_pushedCoupling γ μ η hf_meas.aemeasurable]
      dsimp only [γ]
      rw [lintegral_map (f := fun z : ℝ × ℝ ↦ η.rnDeriv μ z.1 * ENNReal.ofReal (cY z.2))
        (((η.measurable_rnDeriv μ).comp measurable_fst).mul hf_meas)
        (measurable_id'.prodMk hT_meas)]
      exact lintegral_congr_ae (hrn_eq.mono fun x hx ↦ by simp [hx])
    have hdom : ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 / 2 : ℝ) * x ^ (-1 : ℝ)) < ⊤ := by
      refine lt_of_le_of_lt ?_ hfin_lin
      rw [hlin_eq]
      refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun x hx ↦ ?_)
      rw [← ENNReal.ofReal_mul (hw_nn x)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hx_abs : |x| = x := abs_of_pos hx.1
      have hT_ge : x ^ (-(1 / 2 : ℝ)) ≤ cY (T x) := by
        change x ^ (-(1 / 2 : ℝ)) ≤ |T x|
        rw [abs_of_nonneg (hT_nn x)]
        dsimp [T]
        rw [hx_abs]
        linarith
      have hmul : (1 / 2 : ℝ) * x ^ (-1 : ℝ) =
          (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add hx.1]
        norm_num
      rw [hmul]
      dsimp [w]
      rw [hx_abs]
      exact mul_le_mul_of_nonneg_left hT_ge
        (mul_nonneg (by norm_num) (Real.rpow_nonneg hx.1.le _))
    have hhalf_ne : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := by norm_num
    have hdom' : ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-1 : ℝ)) < ⊤ := by
      have heq : ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 / 2 : ℝ) * x ^ (-1 : ℝ)) =
          ENNReal.ofReal (1 / 2 : ℝ) *
            ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-1 : ℝ)) := by
        calc
          ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 / 2 : ℝ) * x ^ (-1 : ℝ))
              = ∫⁻ x in Set.Ioo (0 : ℝ) 1,
                  ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (x ^ (-1 : ℝ)) :=
            setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ENNReal.ofReal_mul (by norm_num)
          _ = ENNReal.ofReal (1 / 2 : ℝ) *
                ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-1 : ℝ)) :=
            lintegral_const_mul _ ((measurable_id.pow_const (-1 : ℝ)).ennreal_ofReal)
      rw [heq] at hdom
      by_contra htop
      push Not at htop
      rw [top_unique htop, ENNReal.mul_top hhalf_ne] at hdom
      exact lt_irrefl ⊤ hdom
    have hint_inv : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Set.Ioo 0 1) volume := by
      refine ⟨(measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal]
      · exact hdom'
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact Real.rpow_nonneg hx.1.le _
    linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).1 hint_inv]
  exact ⟨c, cX, cY, μ, ν, η, γ, Γ, 0, 1, hc_cont, hc_nn, hc_le, ⟨hμ_prob, hμ_cX⟩,
    ⟨hν_prob, hν_cY⟩, hγ_opt, hΓ_meas, hΓ_closed, hΓ_cm, hγΓ, ⟨hη_prob, hη_cX⟩, hημ,
    hbound, hnot_int⟩

/-- Sharp repaired second conclusion: if `γ` couples `μ` and `ν` and is concentrated on `Γ`,
`η ∈ 𝒫_c(X)` with `η ≪ μ`, and `|cY(y)| ≤ A * cX(x) + B` on `Γ`, then the pushed-forward second
marginal `(pushedCoupling γ μ η).snd` belongs to `𝒫_c(Y)`. -/
theorem pushedCoupling_snd_mem_probWithMoment {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {cX : X → ℝ} {cY : Y → ℝ} (hcY : Measurable cY)
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    {γ : Measure (X × Y)} (hγ : TauCeti.IsCoupling γ μ ν) {Γ : Set (X × Y)} (hγΓ : γ Γᶜ = 0)
    {η : Measure X} (hη : η ∈ ProbWithMoment cX) (hημ : η ≪ μ) {A B : ℝ}
    (hboundY : ∀ z ∈ Γ, |cY z.2| ≤ A * cX z.1 + B) :
    (pushedCoupling γ μ η).snd ∈ ProbWithMoment cY := by
  have : IsProbabilityMeasure η := hη.1
  have : IsFiniteMeasure γ := hγ.isFiniteMeasure
  set ω : Measure (X × Y) := pushedCoupling γ μ η
  have hω_coup : TauCeti.IsCoupling ω η ω.snd := isCoupling_pushedCoupling hγ hημ
  refine ⟨hω_coup.isProbabilityMeasure_right, ?_⟩
  rw [← hω_coup.measurePreserving_snd.integrable_comp hcY.aestronglyMeasurable]
  let g : X → ℝ := fun x ↦ |A| * |cX x| + |B|
  have hg_int : Integrable g η := (hη.2.abs.const_mul |A|).add (integrable_const |B|)
  have hωΓ : ∀ᵐ z ∂ω, z ∈ Γ := ae_iff.2 (pushedCoupling_absolutelyContinuous γ μ η hγΓ)
  refine (hω_coup.integrable_comp_fst hg_int).mono'
    (hcY.comp measurable_snd).aestronglyMeasurable (hωΓ.mono fun z hz ↦ ?_)
  rw [Function.comp_apply, Real.norm_eq_abs]
  calc
    |cY z.2| ≤ A * cX z.1 + B := hboundY z hz
    _ ≤ |A * cX z.1 + B| := le_abs_self _
    _ ≤ |A * cX z.1| + |B| := abs_add_le _ _
    _ = g z.1 := by simp [g, abs_mul]

end Papers.arxiv_2210_03776

end

end
