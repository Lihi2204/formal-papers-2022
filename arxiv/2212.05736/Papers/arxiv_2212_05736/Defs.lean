module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Stability analysis of
   mean field type control system with major agent", arXiv:2212.05736v1,
   https://arxiv.org/abs/2212.05736. Original paper copyright (c) 2022 Yurii Averboukh, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2212_05736.Appendix
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Core Carriers, Relaxed Controls, Dynamics, and Motion Definitions

This module formalizes the foundational objects of Sections 2–4 of Yurii Averboukh,
*"Stability analysis of mean field type control system with major agent"* (`arXiv:2212.05736v1`):

1. **State, curve, and Wasserstein spaces (Section 2)**:
   Euclidean state spaces `StateSpace d`, continuous curve spaces `CurveSpace T d` with evaluation
   maps `evalAt`, finite-moment Wasserstein spaces `WassSpace p d`, the $p$-th moment norm
   `momentNorm`, and balls `stateBall`, `wassersteinBall`.
2. **Marginal sets and relaxed controls (Sections 2–3)**:
   marginal measure sets `MarginalSet`, relaxed controls `RelaxedControl T U` and
   `RelaxedControl T V`, compactness and metric structure on `RelaxedControl T U`, and minor-agent
   control distributions `MinorControlDist T p d U m₀`.
3. **Sublinear locally Lipschitz dynamics and trajectory operators (Sections 3–4)**:
   `MinorDynamics`, `IsSLLL0`, `MajorDynamics`, `IsSLLL0Major`, trajectory predicates
   `IsMinorTraj` ($\mathscr{T}_0$) and `IsMajorTraj` ($\mathscr{T}^0$), motion predicate
   `IsMotion` (Definition 3.1), restricted dynamics distances `edistMinor`, `edistMajor`,
   `distMajor` (Definition 4.2), and growth bounds `growthBound` / `paperGrowthBound` `(6)`.

## Main declarations

* `StateSpace`, `TimeInterval`, `CurveSpace`, `evalAt`, `WassSpace`, `momentNorm`, `diracWass`,
  `wassersteinBall`, `stateBall`: canonical Euclidean, path, and $p$-Wasserstein carriers.
* `MarginalSet`, `timeLebesgue`, `RelaxedControlSet`, `RelaxedControl`, `MinorControlDistSet`,
  `MinorControlDist`: marginal distributions, relaxed controls, and control distributions.
* `MinorDynamics`, `IsSLLL0`, `MajorDynamics`, `IsSLLL0Major`: minor and major agent dynamics
  classes $\mathrm{SLLL}_0[A]$ and $\mathrm{SLLL}^0[A]$.
* `IsMinorTraj`, `IsMajorTraj`, `IsMotion`: auxiliary trajectory equations $\mathscr{T}_0$,
  $\mathscr{T}^0$ and motion definition (Definition 3.1).
* `edistMinor`, `edistMajor`, `distMajor`, `growthBound`, `paperGrowthBound`: restricted dynamics
  distances (Definition 4.2) and growth function `(6)`.

## Source correspondence

Source file: `averboukh-stability_DI_ab.tex` (`arXiv:2212.05736v1`).

* Section 2: `MarginalSet`, `WassSpace`, `momentNorm`, `CurveSpace`,
  `evalAt`, `stateBall`, `wassersteinBall`.
* Section 3: `RelaxedControl`, `MinorControlDist`, `IsMinorTraj`,
  `IsMajorTraj`, `IsMotion` (Definition 3.1, `averboukh-stability_DI_ab.tex:132-139`).
* Section 4: `IsSLLL0`, `IsSLLL0Major`, `edistMinor`, `edistMajor`,
  `distMajor` (Definition 4.2, `averboukh-stability_DI_ab.tex:175-182`), `growthBound` (Eq. `(6)`,
  `averboukh-stability_DI_ab.tex:185-186`).

## Formalization Notes

* In `arXiv:2212.05736v1`, equation `(6)` (`averboukh-stability_DI_ab.tex:185-186`) defines
  $\mathscr{G}(c_1, c_2, c_3) \triangleq (1 + c_1 + c_2) e^{2 c_3 T}$ with exponent $2 c_3 T$,
  whereas coupling minor-agent moments and major-agent states yields the sharp exponent $3 c_3 T$.
  `growthBound` uses $3 c_3 T$, while `paperGrowthBound` preserves $(1 + c_1 + c_2) e^{2 c_3 T}$ for
  counterexamples.
* Definition 4.2 (`averboukh-stability_DI_ab.tex:175-182`) takes a maximum of
  $\|f(t, x, m, y, u, v) - f'(t, x, m, y, u, v)\|$ over unbounded $x \in \mathbb{R}^d$; `edistMinor`
  uses `ℝ≥0∞` supremum so unbounded differences evaluate to `⊤` rather than totalized `0`.
-/

public section

namespace Papers.arxiv_2212_05736

/-- Euclidean state space $\mathbb{R}^d$. -/
abbrev StateSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Compact time interval $[0, T]$. -/
abbrev TimeInterval (T : ℝ) := Set.Icc (0 : ℝ) T

/-- Space of continuous curves $\Gamma_T = C([0, T]; \mathbb{R}^d)$. -/
abbrev CurveSpace (T : ℝ) (d : ℕ) := C(TimeInterval T, StateSpace d)

/-- Space $\mathcal{P}^p(\mathbb{R}^d)$ of Borel probabilities with finite $p$-th moment. -/
abbrev WassSpace (p : ENNReal) (d : ℕ) := TauCeti.WassersteinSpace p (StateSpace d)

end Papers.arxiv_2212_05736

public section

noncomputable section

open Filter Set MeasureTheory TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_05736

section BasicCarriers

/-- Evaluation map $e_t(x(\cdot)) = x(t)$ from $\Gamma_T$ to $\mathbb{R}^d$. -/
@[expose] def evalAt {T : ℝ} {d : ℕ} (t : TimeInterval T) (x : CurveSpace T d) : StateSpace d :=
  x t

theorem evalAt_def {T : ℝ} {d : ℕ} (t : TimeInterval T) :
    evalAt t = fun x : CurveSpace T d ↦ x t := by
  unfold evalAt; rfl

@[simp, grind =]
theorem evalAt_apply {T : ℝ} {d : ℕ} (t : TimeInterval T) (x : CurveSpace T d) :
    evalAt t x = x t := by
  unfold evalAt; rfl

/-- Evaluation at time `t` is `1`-Lipschitz on `CurveSpace T d`. -/
theorem lipschitzWith_evalAt {T : ℝ} {d : ℕ} (t : TimeInterval T) :
    LipschitzWith 1 (evalAt t : CurveSpace T d → StateSpace d) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [NNReal.coe_one, one_mul, evalAt_apply] using ContinuousMap.dist_apply_le_dist t

/-- Evaluation at time `t` is continuous on `CurveSpace T d`. -/
theorem continuous_evalAt {T : ℝ} {d : ℕ} (t : TimeInterval T) :
    Continuous (evalAt t : CurveSpace T d → StateSpace d) :=
  (lipschitzWith_evalAt t).continuous

/-- The Dirac measure $\delta_x$ as an element of $\mathcal{P}^p(\mathbb{R}^d)$. -/
noncomputable def diracWass {d : ℕ} (p : ℝ≥0∞) (x : StateSpace d) : WassSpace p d :=
  TauCeti.WassersteinSpace.mk (diracProba x) (hasFiniteMoment_dirac p x)

@[simp]
theorem coe_diracWass {d : ℕ} (p : ℝ≥0∞) (x : StateSpace d) :
    (diracWass p x : ProbabilityMeasure (StateSpace d)) = diracProba x := by
  unfold diracWass
  exact TauCeti.WassersteinSpace.coe_mk (diracProba x) _

/-- The $p$-th moment norm $\varsigma_p(m) = (\int_{\mathbb{R}^d} \|x\|^p \, dm(x))^{1/p}$,
expressed via the $p$-Wasserstein distance from the Dirac mass at `0`. -/
noncomputable def momentNorm {d : ℕ} (p : ℝ≥0∞) (m : WassSpace p d) : ℝ :=
  (TauCeti.wassersteinEDist p (Measure.dirac (0 : StateSpace d))
    ((m : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d))).toReal

theorem momentNorm_def {d : ℕ} (p : ℝ≥0∞) (m : WassSpace p d) :
    momentNorm p m =
      (TauCeti.wassersteinEDist p (Measure.dirac (0 : StateSpace d))
        ((m : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d))).toReal := by
  unfold momentNorm; rfl

/-- $\varsigma_p(m)$ is always nonnegative. -/
theorem momentNorm_nonneg {d : ℕ} (p : ℝ≥0∞) (m : WassSpace p d) : 0 ≤ momentNorm p m := by
  rw [momentNorm_def]
  exact ENNReal.toReal_nonneg

/-- For $1 \le p$, $\varsigma_p(m)$ equals the $p$-Wasserstein distance from `diracWass p 0`. -/
theorem momentNorm_eq_dist_dirac {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : WassSpace p d) :
    momentNorm p m = dist (diracWass p 0) m := by
  rw [momentNorm_def, TauCeti.WassersteinSpace.dist_def, coe_diracWass]
  simp [diracProba]

/-- $\varsigma_p(\delta_0) = 0$. -/
@[simp]
theorem momentNorm_dirac_zero {d : ℕ} (p : ℝ≥0∞) :
    momentNorm p (diracWass (d := d) p 0) = 0 := by
  rw [momentNorm_def, coe_diracWass]
  simp [diracProba]

/-- For $1 \le p < \infty$, $\varsigma_p(\delta_x) = \|x\|$. -/
@[simp]
theorem momentNorm_dirac {d : ℕ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (x : StateSpace d) :
    momentNorm p (diracWass p x) = ‖x‖ := by
  have _ := hp
  simp [momentNorm_def, coe_diracWass, diracProba,
    TauCeti.wassersteinEDist_dirac_left measurable_edist,
    eLpNorm_dirac (fun y : StateSpace d ↦ (‖y‖₊ : ℝ≥0∞)) x hp0]

/-- Reverse triangle inequality $|\varsigma_p(m_1) - \varsigma_p(m_2)| \le W_p(m_1, m_2)$. -/
theorem abs_momentNorm_sub_le_dist {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (m₁ m₂ : WassSpace p d) :
    |momentNorm p m₁ - momentNorm p m₂| ≤ dist m₁ m₂ := by
  rw [momentNorm_eq_dist_dirac m₁, momentNorm_eq_dist_dirac m₂,
    dist_comm (diracWass p 0) m₁, dist_comm (diracWass p 0) m₂]
  exact abs_dist_sub_le m₁ m₂ (diracWass p 0)

/-- Triangle inequality $\varsigma_p(m_1) \le \varsigma_p(m_2) + W_p(m_1, m_2)$. -/
theorem momentNorm_le_momentNorm_add_dist {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (m₁ m₂ : WassSpace p d) :
    momentNorm p m₁ ≤ momentNorm p m₂ + dist m₁ m₂ := by
  have h := (abs_le.mp (abs_momentNorm_sub_le_dist m₁ m₂)).2
  linarith

/-- Closed ball $\mathbb{B}^d_c = \{x \in \mathbb{R}^d : \|x\| \le c\}$. -/
def stateBall (d : ℕ) (c : ℝ) : Set (StateSpace d) :=
  Metric.closedBall (0 : StateSpace d) c

theorem stateBall_def (d : ℕ) (c : ℝ) :
    stateBall d c = Metric.closedBall (0 : StateSpace d) c := by
  unfold stateBall; rfl

@[simp, grind =]
theorem mem_stateBall_iff {d : ℕ} {c : ℝ} {x : StateSpace d} :
    x ∈ stateBall d c ↔ ‖x‖ ≤ c := by
  simp [stateBall_def]

/-- Closed moment ball
$\mathbb{B}_{p,c} = \{m \in \mathcal{P}^p(\mathbb{R}^d) : \varsigma_p(m) \le c\}$. -/
def wassersteinBall {d : ℕ} (p : ℝ≥0∞) (c : ℝ) : Set (WassSpace p d) :=
  {m : WassSpace p d | momentNorm p m ≤ c}

theorem wassersteinBall_def {d : ℕ} (p : ℝ≥0∞) (c : ℝ) :
    wassersteinBall p c = {m : WassSpace p d | momentNorm p m ≤ c} := by
  unfold wassersteinBall; rfl

@[simp, grind =]
theorem mem_wassersteinBall_iff {d : ℕ} {p : ℝ≥0∞} {c : ℝ} {m : WassSpace p d} :
    m ∈ wassersteinBall p c ↔ momentNorm p m ≤ c := by
  unfold wassersteinBall; rfl

end BasicCarriers

section MarginalsAndControls

/-- The set $\Lambda(X, m, Y)$ of finite Borel measures on $X \times Y$ with first marginal `m`. -/
@[expose] def MarginalSet {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : FiniteMeasure X) : Set (FiniteMeasure (X × Y)) :=
  {α : FiniteMeasure (X × Y) | α.map Prod.fst = m}

theorem marginalSet_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : FiniteMeasure X) :
    MarginalSet (Y := Y) m = {α : FiniteMeasure (X × Y) | α.map Prod.fst = m} := by
  unfold MarginalSet; rfl

@[simp, grind =]
theorem mem_marginalSet_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : FiniteMeasure X} {α : FiniteMeasure (X × Y)} :
    α ∈ MarginalSet m ↔ α.map Prod.fst = m := by
  unfold MarginalSet; rfl

/-- `MarginalSet m` is closed in the narrow topology on `FiniteMeasure (X × Y)`. -/
theorem isClosed_marginalSet {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [HasOuterApproxClosed X] [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X]
    [OpensMeasurableSpace (X × Y)] (m : FiniteMeasure X) :
    IsClosed (MarginalSet (Y := Y) m) :=
  isClosed_eq (FiniteMeasure.continuous_map continuous_fst) continuous_const

/-- On compact metric spaces `X` and `Y`, `MarginalSet m` is compact in the narrow topology. -/
theorem isCompact_marginalSet {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] (m : FiniteMeasure X) :
    IsCompact (MarginalSet (Y := Y) m) := by
  have hclosed : IsClosed (MarginalSet (Y := Y) m) := isClosed_marginalSet m
  have htight : IsTightMeasureSet {(α : Measure (X × Y)) | α ∈ MarginalSet (Y := Y) m} :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
      fun _ _ ↦ ⟨Set.univ, isCompact_univ, fun _ _ ↦ by simp⟩
  have hmass : ∀ α ∈ MarginalSet (Y := Y) m, α.mass ≤ m.mass := by
    intro α hα
    have h1 : (α.map Prod.fst).mass = α.mass :=
      FiniteMeasure.map_apply α measurable_fst MeasurableSet.univ
    rw [← h1, mem_marginalSet_iff.mp hα]
  exact (TauCeti.isCompact_closure_of_isTightMeasureSet_of_mass_le htight hmass).of_isClosed_subset
    hclosed subset_closure

/-- `MarginalSet m` is nonempty whenever `Y` is nonempty. -/
theorem nonempty_marginalSet {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty Y] (m : FiniteMeasure X) :
    (MarginalSet (Y := Y) m).Nonempty := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  refine ⟨m.map (fun x ↦ (x, y₀)), ?_⟩
  rw [mem_marginalSet_iff]
  ext s hs
  rw [FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_map,
    Measure.map_apply measurable_fst hs,
    Measure.map_apply (by fun_prop : Measurable fun x : X ↦ (x, y₀)) (measurable_fst hs)]
  rfl

/-- Lebesgue measure $\lambda$ on $[0, T]$ as a `FiniteMeasure (TimeInterval T)`. -/
@[expose] noncomputable def timeLebesgue (T : ℝ) : FiniteMeasure (TimeInterval T) :=
  ⟨volume.comap Subtype.val, by
    refine ⟨?_⟩
    have hle : volume.comap (Subtype.val : TimeInterval T → ℝ) univ ≤
        volume (Subtype.val '' (univ : Set (TimeInterval T))) :=
      Measure.comap_apply_le (μ := volume) Subtype.val MeasurableSet.univ.nullMeasurableSet
    rw [image_univ, Subtype.range_val] at hle
    exact lt_of_le_of_lt hle measure_Icc_lt_top⟩

/-- The set $\mathcal{U} = \Lambda([0, T], \lambda, U)$ of relaxed controls. -/
@[expose] def RelaxedControlSet (T : ℝ) (U : Type*) [MeasurableSpace U] :
    Set (FiniteMeasure (TimeInterval T × U)) :=
  MarginalSet (timeLebesgue T)

theorem relaxedControlSet_def (T : ℝ) (U : Type*) [MeasurableSpace U] :
    RelaxedControlSet T U = MarginalSet (timeLebesgue T) := by
  unfold RelaxedControlSet; rfl

@[simp, grind =]
theorem mem_relaxedControlSet_iff {T : ℝ} {U : Type*} [MeasurableSpace U]
    {ξ : FiniteMeasure (TimeInterval T × U)} :
    ξ ∈ RelaxedControlSet T U ↔ ξ.map Prod.fst = timeLebesgue T := by
  unfold RelaxedControlSet; rfl

/-- A relaxed control $\xi \in \mathcal{U} = \Lambda([0, T], \lambda, U)$. -/
@[expose] def RelaxedControl (T : ℝ) (U : Type*) [MeasurableSpace U] :=
  {ξ : FiniteMeasure (TimeInterval T × U) // ξ ∈ RelaxedControlSet T U}

namespace RelaxedControl

variable {T : ℝ} {U : Type*} [MeasurableSpace U]

/-- Underlying finite measure of a relaxed control. -/
@[expose, coe]
def toFiniteMeasure (ξ : RelaxedControl T U) : FiniteMeasure (TimeInterval T × U) := ξ.1

instance : CoeOut (RelaxedControl T U) (FiniteMeasure (TimeInterval T × U)) :=
  ⟨toFiniteMeasure⟩

theorem toFiniteMeasure_injective :
    Function.Injective
      (toFiniteMeasure : RelaxedControl T U → FiniteMeasure (TimeInterval T × U)) :=
  fun _ _ h ↦ Subtype.ext h

@[ext]
theorem ext {ξ₁ ξ₂ : RelaxedControl T U}
    (h : (ξ₁ : FiniteMeasure (TimeInterval T × U)) = ξ₂) : ξ₁ = ξ₂ :=
  toFiniteMeasure_injective h

theorem fst_eq (ξ : RelaxedControl T U) :
    (ξ : FiniteMeasure (TimeInterval T × U)).map Prod.fst = timeLebesgue T :=
  ξ.2

instance [TopologicalSpace U] [OpensMeasurableSpace U] :
    TopologicalSpace (RelaxedControl T U) :=
  TopologicalSpace.induced toFiniteMeasure inferInstance

instance : MeasurableSpace (RelaxedControl T U) :=
  MeasurableSpace.comap toFiniteMeasure inferInstance

end RelaxedControl

section RelaxedControlCompact

variable {T : ℝ} {U : Type*} [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

/-- `RelaxedControlSet T U` is compact in the narrow topology when `U` is compact metric. -/
theorem isCompact_relaxedControlSet : IsCompact (RelaxedControlSet T U) :=
  isCompact_marginalSet (timeLebesgue T)

/-- `RelaxedControl T U` is a compact topological space. -/
@[expose] instance instCompactSpaceRelaxedControl : CompactSpace (RelaxedControl T U) :=
  isCompact_iff_compactSpace.mp isCompact_relaxedControlSet

/-- Auxiliary exposed narrow metric on `RelaxedControl T U` induced by `narrowDistMetricSpace`. -/
@[expose, instance_reducible] noncomputable def RelaxedControl.metricSpace :
    MetricSpace (RelaxedControl T U) :=
  @MetricSpace.induced (RelaxedControl T U) (FiniteMeasure (TimeInterval T × U))
    RelaxedControl.toFiniteMeasure RelaxedControl.toFiniteMeasure_injective
    (Papers.arxiv_2212_05736.MeasureTheory.narrowDistMetricSpace
      (Papers.arxiv_2212_05736.MeasureTheory.defaultUnitLipschitzNet (TimeInterval T × U)))

/-- Canonical narrow metric on `RelaxedControl T U` induced by `narrowDistMetricSpace`. -/
noncomputable instance instMetricSpaceRelaxedControl :
    MetricSpace (RelaxedControl T U) :=
  RelaxedControl.metricSpace

/-- `RelaxedControl T U` is nonempty whenever `U` is nonempty. -/
@[expose] instance instNonemptyRelaxedControl [Nonempty U] : Nonempty (RelaxedControl T U) := by
  obtain ⟨ξ, hξ⟩ := nonempty_marginalSet (Y := U) (timeLebesgue T)
  exact ⟨⟨ξ, hξ⟩⟩

end RelaxedControlCompact

/-- The set $\mathcal{A}[m_0] = \Lambda(\mathbb{R}^d, m_0, \mathcal{U})$ of minor-agent control
distributions compatible with initial distribution $m_0 \in \mathcal{P}^p(\mathbb{R}^d)$. -/
@[expose] def MinorControlDistSet (T : ℝ) (p : ℝ≥0∞) (d : ℕ) (U : Type*)
    [MeasurableSpace U]
    (m₀ : WassSpace p d) : Set (ProbabilityMeasure (StateSpace d × RelaxedControl T U)) :=
  {α : ProbabilityMeasure (StateSpace d × RelaxedControl T U) |
    α.map Prod.fst = (m₀ : ProbabilityMeasure (StateSpace d))}

theorem minorControlDistSet_def (T : ℝ) (p : ℝ≥0∞) (d : ℕ) (U : Type*)
    [MeasurableSpace U]
    (m₀ : WassSpace p d) :
    MinorControlDistSet T p d U m₀ =
      {α : ProbabilityMeasure (StateSpace d × RelaxedControl T U) |
        α.map Prod.fst = (m₀ : ProbabilityMeasure (StateSpace d))} := by
  unfold MinorControlDistSet; rfl

@[simp, grind =]
theorem mem_minorControlDistSet_iff {T : ℝ} {p : ℝ≥0∞} {d : ℕ} {U : Type*}
    [MeasurableSpace U]
    {m₀ : WassSpace p d} {α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)} :
    α ∈ MinorControlDistSet T p d U m₀ ↔
      α.map Prod.fst = (m₀ : ProbabilityMeasure (StateSpace d)) := by
  unfold MinorControlDistSet; rfl

/-- A distribution $\alpha \in \mathcal{A}[m_0]$ of minor-agent relaxed controls. -/
@[expose] def MinorControlDist (T : ℝ) (p : ℝ≥0∞) (d : ℕ) (U : Type*)
    [MeasurableSpace U]
    (m₀ : WassSpace p d) :=
  {α : ProbabilityMeasure (StateSpace d × RelaxedControl T U) //
    α ∈ MinorControlDistSet T p d U m₀}

namespace MinorControlDist

variable {T : ℝ} {p : ℝ≥0∞} {d : ℕ} {U : Type*}
  [MeasurableSpace U]
  {m₀ : WassSpace p d}

/-- Underlying probability measure on $\mathbb{R}^d \times \mathcal{U}$. -/
@[expose, coe]
def toProbabilityMeasure (α : MinorControlDist T p d U m₀) :
    ProbabilityMeasure (StateSpace d × RelaxedControl T U) := α.1

instance : CoeOut (MinorControlDist T p d U m₀)
    (ProbabilityMeasure (StateSpace d × RelaxedControl T U)) :=
  ⟨toProbabilityMeasure⟩

@[ext]
theorem ext {α₁ α₂ : MinorControlDist T p d U m₀}
    (h : (α₁ : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) = α₂) : α₁ = α₂ :=
  Subtype.ext h

theorem fst_eq (α : MinorControlDist T p d U m₀) :
    (α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)).map Prod.fst =
      (m₀ : ProbabilityMeasure (StateSpace d)) :=
  α.2

/-- Product measure $m_0 \otimes \delta_{\xi_0} \in \mathcal{A}[m_0]$ when $U$ is nonempty. -/
noncomputable def prodDirac
    (m₀ : WassSpace p d) (ξ₀ : RelaxedControl T U) :
    MinorControlDist T p d U m₀ :=
  ⟨(m₀ : ProbabilityMeasure (StateSpace d)).map (fun x ↦ (x, ξ₀)), by
    rw [mem_minorControlDistSet_iff]
    ext s hs
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply measurable_fst hs,
      Measure.map_apply (by fun_prop : Measurable fun x : StateSpace d ↦ (x, ξ₀))
        (measurable_fst hs)]
    rfl⟩

instance [Nonempty U] :
    Nonempty (MinorControlDist T p d U m₀) :=
  ⟨prodDirac m₀ (Classical.arbitrary (RelaxedControl T U))⟩

end MinorControlDist

end MarginalsAndControls

section DynamicsAndMotion

/-- Minor-agent drift $f(t, x, m, y, u, v) = f_I(t, x, m, y, u) + f_{II}(t, x, m, y, v)$. -/
@[ext]
structure MinorDynamics (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (d d' : ℕ) (U V : Type*)
    [TopologicalSpace U] [TopologicalSpace V] where
  /-- Component depending on the minor-agent control `u ∈ U`. -/
  fI : TimeInterval T → StateSpace d → WassSpace p d → StateSpace d' → U → StateSpace d
  /-- Component depending on the major-agent control `v ∈ V`. -/
  fII : TimeInterval T → StateSpace d → WassSpace p d → StateSpace d' → V → StateSpace d
  /-- Joint continuity of `fI`. -/
  continuous_fI : Continuous fun q :
      TimeInterval T × StateSpace d × WassSpace p d × StateSpace d' × U ↦
    fI q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  /-- Joint continuity of `fII`. -/
  continuous_fII : Continuous fun q :
      TimeInterval T × StateSpace d × WassSpace p d × StateSpace d' × V ↦
    fII q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

/-- Combined minor-agent drift $f(t, x, m, y, u, v) = f_I(t, x, m, y, u) + f_{II}(t, x, m, y, v)$.
-/
@[expose] def MinorDynamics.eval {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] (f : MinorDynamics T p d d' U V)
    (t : TimeInterval T) (x : StateSpace d) (m : WassSpace p d) (y : StateSpace d')
    (u : U) (v : V) : StateSpace d :=
  f.fI t x m y u + f.fII t x m y v

@[simp, grind =]
theorem MinorDynamics.eval_apply {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] (f : MinorDynamics T p d d' U V)
    (t : TimeInterval T) (x : StateSpace d) (m : WassSpace p d) (y : StateSpace d')
    (u : U) (v : V) :
    f.eval t x m y u v = f.fI t x m y u + f.fII t x m y v :=
  rfl

/-- The class $\mathrm{SLLL}_0[A]$ of sublinear-growth, ball-locally Lipschitz minor-agent
dynamics. -/
@[expose] def IsSLLL0 {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] (A : ℝ) (f : MinorDynamics T p d d' U V) : Prop :=
  (∀ t x m y u v,
    ‖f.fI t x m y u‖ + ‖f.fII t x m y v‖ ≤ A * (1 + ‖x‖ + momentNorm p m + ‖y‖)) ∧
  (∀ c : ℝ, ∃ BI BII : ℝ, 0 ≤ BI ∧ 0 ≤ BII ∧
    (∀ t x₁ x₂ m₁ m₂ y₁ y₂ u,
      momentNorm p m₁ ≤ c → momentNorm p m₂ ≤ c → ‖y₁‖ ≤ c → ‖y₂‖ ≤ c →
      ‖f.fI t x₁ m₁ y₁ u - f.fI t x₂ m₂ y₂ u‖ ≤
        BI * (‖x₁ - x₂‖ + dist m₁ m₂ + ‖y₁ - y₂‖)) ∧
    (∀ t x₁ x₂ m₁ m₂ y₁ y₂ v,
      momentNorm p m₁ ≤ c → momentNorm p m₂ ≤ c → ‖y₁‖ ≤ c → ‖y₂‖ ≤ c →
      ‖f.fII t x₁ m₁ y₁ v - f.fII t x₂ m₂ y₂ v‖ ≤
        BII * (‖x₁ - x₂‖ + dist m₁ m₂ + ‖y₁ - y₂‖)))

/-- Major-agent drift $g(t, y, m, v)$. -/
@[ext]
structure MajorDynamics (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (d d' : ℕ) (V : Type*)
    [TopologicalSpace V] where
  /-- Major-agent vector field. -/
  g : TimeInterval T → StateSpace d' → WassSpace p d → V → StateSpace d'
  /-- Joint continuity of `g`. -/
  continuous_g : Continuous fun q : TimeInterval T × StateSpace d' × WassSpace p d × V ↦
    g q.1 q.2.1 q.2.2.1 q.2.2.2

/-- The class $\mathrm{SLLL}^0[A]$ of sublinear-growth, ball-locally Lipschitz major-agent
dynamics. -/
@[expose] def IsSLLL0Major {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {V : Type*}
    [TopologicalSpace V] (A : ℝ) (g : MajorDynamics T p d d' V) : Prop :=
  (∀ t y m v, ‖g.g t y m v‖ ≤ A * (1 + ‖y‖ + momentNorm p m)) ∧
  (∀ c : ℝ, ∃ B' : ℝ, 0 ≤ B' ∧
    ∀ t y₁ y₂ m₁ m₂ v,
      ‖y₁‖ ≤ c → ‖y₂‖ ≤ c → momentNorm p m₁ ≤ c → momentNorm p m₂ ≤ c →
      ‖g.g t y₁ m₁ v - g.g t y₂ m₂ v‖ ≤ B' * (‖y₁ - y₂‖ + dist m₁ m₂))

/-- Integral equation defining the minor-agent trajectory
$x = \mathscr{T}_0[f, m, y, x_0, \xi, \zeta]$ on $[0, T]$. -/
@[expose] def IsMinorTraj {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] [MeasurableSpace U] [MeasurableSpace V]
    (f : MinorDynamics T p d d' U V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') (x₀ : StateSpace d)
    (ξ : RelaxedControl T U) (ζ : RelaxedControl T V) (x : CurveSpace T d) : Prop :=
  ∀ t : TimeInterval T,
    x t = x₀ +
      (∫ q : TimeInterval T × U in {q | q.1.1 ≤ t.1},
        f.fI q.1 (x q.1) (m q.1) (y q.1) q.2
          ∂((ξ : FiniteMeasure (TimeInterval T × U)) : Measure (TimeInterval T × U))) +
      (∫ q : TimeInterval T × V in {q | q.1.1 ≤ t.1},
        f.fII q.1 (x q.1) (m q.1) (y q.1) q.2
          ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure (TimeInterval T × V)))

/-- Integral equation defining the major-agent trajectory $y = \mathscr{T}^0[g, m, y_0, \zeta]$
on $[0, T]$. -/
@[expose] def IsMajorTraj {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {V : Type*}
    [TopologicalSpace V] [MeasurableSpace V]
    (g : MajorDynamics T p d d' V) (m : C(TimeInterval T, WassSpace p d))
    (y₀ : StateSpace d') (ζ : RelaxedControl T V) (y : CurveSpace T d') : Prop :=
  ∀ t : TimeInterval T,
    y t = y₀ +
      ∫ q : TimeInterval T × V in {q | q.1.1 ≤ t.1},
        g.g q.1 (y q.1) (m q.1) q.2
          ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure (TimeInterval T × V))

/-- Definition 3.1: a pair $(m(\cdot), y(\cdot))$ is a motion for
$(f, g, m_0, y_0, \alpha, \zeta)$ if there exists $\chi \in \mathcal{P}^p(\Gamma)$ such that
$y = \mathscr{T}^0[g, m, y_0, \zeta]$, $m(t) = e_t \sharp \chi$, and
$\chi = \mathscr{T}_0[f, m, y, \cdot, \cdot, \zeta] \sharp \alpha$. -/
@[expose] def IsMotion {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [TopologicalSpace U] [MeasurableSpace U]
    [TopologicalSpace V] [MeasurableSpace V]
    (f : MinorDynamics T p d d' U V) (g : MajorDynamics T p d d' V)
    (m₀ : WassSpace p d) (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V)
    (m : C(TimeInterval T, WassSpace p d)) (y : CurveSpace T d') : Prop :=
  ∃ χ : TauCeti.WassersteinSpace p (CurveSpace T d),
    IsMajorTraj g m y₀ ζ y ∧
    (∀ t : TimeInterval T,
      ((m t : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d)) =
        ((χ : ProbabilityMeasure (CurveSpace T d)) : Measure (CurveSpace T d)).map (evalAt t)) ∧
    ∃ T₀ : StateSpace d × RelaxedControl T U → CurveSpace T d,
      Measurable T₀ ∧
      (∀ q : StateSpace d × RelaxedControl T U, IsMinorTraj f m y q.1 q.2 ζ (T₀ q)) ∧
      ((χ : ProbabilityMeasure (CurveSpace T d)) : Measure (CurveSpace T d)) =
        (((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) :
          Measure (StateSpace d × RelaxedControl T U)).map T₀)

/-- Extended restricted distance $\mathrm{dist}_c(f, f') \in [0, \infty]$ on
$[0, T] \times \mathbb{R}^d \times \mathbb{B}_{p,c} \times \mathbb{B}^{d'}_c \times U \times V$
(Definition 4.2). -/
@[expose] noncomputable def edistMinor {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V]
    (c : ℝ) (f f' : MinorDynamics T p d d' U V) : ℝ≥0∞ :=
  ⨆ (t : TimeInterval T) (x : StateSpace d)
    (m : WassSpace p d) (_ : m ∈ wassersteinBall p c)
    (y : StateSpace d') (_ : y ∈ stateBall d' c)
    (u : U) (v : V),
    ‖f.eval t x m y u v - f'.eval t x m y u v‖ₑ

/-- Extended restricted distance $\mathrm{dist}_c(g, g') \in [0, \infty]$ on
$[0, T] \times \mathbb{B}^{d'}_c \times \mathbb{B}_{p,c} \times V$
(Definition 4.2). -/
@[expose] noncomputable def edistMajor {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {V : Type*}
    [TopologicalSpace V]
    (c : ℝ) (g g' : MajorDynamics T p d d' V) : ℝ≥0∞ :=
  ⨆ (t : TimeInterval T) (y : StateSpace d') (_ : y ∈ stateBall d' c)
    (m : WassSpace p d) (_ : m ∈ wassersteinBall p c) (v : V),
    ‖g.g t y m v - g'.g t y m v‖ₑ

/-- Real-valued restricted distance $\mathrm{dist}_c(g, g')$. -/
@[expose] noncomputable def distMajor {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {V : Type*}
    [TopologicalSpace V]
    (c : ℝ) (g g' : MajorDynamics T p d d' V) : ℝ :=
  (edistMajor c g g').toReal

/-- Repaired growth function $\mathscr{G}(c_1, c_2, c_3) = (1 + c_1 + c_2) e^{3 c_3 T}$
corresponding to equation `(6)`. -/
@[expose] def growthBound (c₁ c₂ c₃ T : ℝ) : ℝ :=
  (1 + c₁ + c₂) * Real.exp (3 * c₃ * T)

/-- Original growth expression $(1 + c_1 + c_2) e^{2 c_3 T}$ from `(6)`,
retained for counterexamples demonstrating why exponent `2` is insufficient. -/
@[expose] def paperGrowthBound (c₁ c₂ c₃ T : ℝ) : ℝ :=
  (1 + c₁ + c₂) * Real.exp (2 * c₃ * T)

end DynamicsAndMotion

attribute [nolint defsWithUnderscore] StateSpace TimeInterval CurveSpace WassSpace evalAt diracWass
  momentNorm stateBall wassersteinBall MarginalSet timeLebesgue RelaxedControlSet RelaxedControl
  RelaxedControl.toFiniteMeasure
  RelaxedControl.instCoeOutFiniteMeasureProdElemRealTimeInterval
  RelaxedControl.instTopologicalSpaceOfOpensMeasurableSpace
  RelaxedControl.instMeasurableSpace
  RelaxedControl.metricSpace instMetricSpaceRelaxedControl MinorControlDistSet MinorControlDist
  MinorControlDist.toProbabilityMeasure
  MinorControlDist.instCoeOutProbabilityMeasureProdStateSpaceRelaxedControl
  MinorControlDist.prodDirac MinorDynamics.fI MinorDynamics.fII MinorDynamics.eval IsSLLL0
  MajorDynamics.g IsSLLL0Major IsMinorTraj IsMajorTraj IsMotion edistMinor edistMajor distMajor
  growthBound paperGrowthBound

end Papers.arxiv_2212_05736
