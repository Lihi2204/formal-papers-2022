module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Wu, Mario E. Villanueva, Boris Houska,
   "Ambiguity Tube MPC", arXiv:2206.09085, https://arxiv.org/abs/2206.09085. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.OptionalStopping
public import Papers.arxiv_2206_09085.Supermartingale

import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Target Sets, Robust Stability Definitions, Bucy's Inequality, and Singleton Stability

This module develops the stability notions and Bucy supermartingale maximal inequality for
Section 3.4 (`paper.tex`, lines 711–762) of Wu–Villanueva–Houska (`arXiv:2206.09085`) under
standard Lean axioms:

1. **Optimal target set and neighborhoods**:
   `mpcMinValue` ($\mathcal{V}^\star = \min_{y \in X} \mathcal{V}(y)$), `mpcArgminSetState`
   ($Y^\star = \mathrm{argmin}_{y \in X} \mathcal{V}(y)$), its compact Euclidean domain wrapper
   `mpcArgminDomain`, and `targetNeighborhood` ($\mathcal{N}_\varepsilon(Y^\star)$).
2. **Stability and stage-cost regularity predicates**:
   `IsRobustlyStable`, `IsRobustlyAsymptoticallyStable`, `IsPositiveDefiniteStageCost`, and the
   repaired neighborhood / almost-sure convergence notion `IsNeighborhoodAsympStable`.
3. **Bucy's supermartingale maximal inequality and repaired Theorem 3**:
   `prob_exists_le_supermartingale` proves Bucy's maximal tail bound for any nonnegative
   discrete-time `Supermartingale` on a finite measure space using mathlib's optional stopping
   theorem and hitting times. `prob_forall_mem_nhds_singleton` and `isRobustlyStable_singleton`
   establish pathwise exit bounds and robust stability when the disturbance ambiguity set
   $\Omega = \{\omega\}$ is a singleton.

## Main declarations

- `Papers.«arxiv-2206.09085».mpcMinValue`, `Papers.«arxiv-2206.09085».mpcArgminSetState`,
  `Papers.«arxiv-2206.09085».mpcArgminDomain`, `Papers.«arxiv-2206.09085».targetNeighborhood`.
- `Papers.«arxiv-2206.09085».IsRobustlyStable`,
  `Papers.«arxiv-2206.09085».IsRobustlyAsymptoticallyStable`,
  `Papers.«arxiv-2206.09085».IsPositiveDefiniteStageCost`,
  `Papers.«arxiv-2206.09085».IsNeighborhoodAsympStable`.
- `Papers.«arxiv-2206.09085».prob_exists_le_supermartingale`,
  `Papers.«arxiv-2206.09085».prob_forall_mem_nhds_singleton`,
  `Papers.«arxiv-2206.09085».isRobustlyStable_singleton`.

## Source correspondence

- `paper.tex` (`arXiv:2206.09085`), Section 3.4 (lines 711–762):
  `\eqref{eq::Ydef}`, $\mathcal{N}_\varepsilon(Y^\star)$, robust stability, robust asymptotic
  stability, Theorem 3 (`\label{thm::stability}`), Remark 6 (`\label{rem::bucy}`), and positive
  definiteness of $L$ with respect to $Y^\star$.

## Formalization notes

See `README.md#formalization-notes` and `StabilityCounterexample.lean`:
1. Theorem 3 (`\label{thm::stability}`) depends on Theorem 2 (`\label{thm::martingale}`) and fails
   in general for non-singleton disturbance ambiguity sets $\Omega$; it holds for singleton
   $\Omega = \{\omega\}$ (`isRobustlyStable_singleton`) without assuming $\mathcal{V}^\star = 0$
   via constant-shifted supermartingale maximal inequality.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_09085

/-! ### 1. Minimum MPC value, argmin target set, and target neighborhoods -/

section TargetSetAndDefs

/-- Minimum of the MPC value function $\mathcal{V}^\star = \min_{y \in X} \mathcal{V}(y)$. -/
def mpcMinValue {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    (L : AmbiguitySet ↥X → LipPolicy X U → ℝ) (M : AmbiguitySet ↥X → ℝ) : ℝ :=
  ⨅ y : ↥X, mpcValue f hf ℱ Ω N L M y

theorem mpcMinValue_def {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    (L : AmbiguitySet ↥X → LipPolicy X U → ℝ) (M : AmbiguitySet ↥X → ℝ) :
    mpcMinValue f hf ℱ Ω N L M = ⨅ y : ↥X, mpcValue f hf ℱ Ω N L M y := by
  unfold mpcMinValue; rfl

/-- Optimal target set $Y^\star = \mathrm{argmin}_{y \in X} \mathcal{V}(y) \subseteq \uparrow X$.
-/
def mpcArgminSetState {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    (L : AmbiguitySet ↥X → LipPolicy X U → ℝ) (M : AmbiguitySet ↥X → ℝ) : Set ↥X :=
  {y : ↥X | mpcValue f hf ℱ Ω N L M y = mpcMinValue f hf ℱ Ω N L M}

@[simp]
theorem mem_mpcArgminSetState_iff {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    (L : AmbiguitySet ↥X → LipPolicy X U → ℝ) (M : AmbiguitySet ↥X → ℝ) (y : ↥X) :
    y ∈ mpcArgminSetState f hf ℱ Ω N L M ↔
      mpcValue f hf ℱ Ω N L M y = mpcMinValue f hf ℱ Ω N L M := Iff.rfl

section ArgminProperties

variable {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu} {W : EuclideanDomain nw}
  {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
  (hf : LipschitzWith K_f
    (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
  (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
  {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}

/-- Every state value `mpcValue ... y` dominates `mpcMinValue` whenever `mpcValue` is continuous.
-/
theorem mpcMinValue_le (hV : Continuous (mpcValue f hf ℱ Ω N L M)) (y : ↥X) :
    mpcMinValue f hf ℱ Ω N L M ≤ mpcValue f hf ℱ Ω N L M y := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have : Nonempty ↥X := X.nonempty.to_subtype
  exact ciInf_le (isCompact_univ.bddBelow_image hV.continuousOn |>.mono (by simp)) y

/-- Nonemptiness of the argmin target set `mpcArgminSetState` when `mpcValue` is continuous. -/
theorem mpcArgminSetState_nonempty (hV : Continuous (mpcValue f hf ℱ Ω N L M)) :
    (mpcArgminSetState f hf ℱ Ω N L M).Nonempty := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have : Nonempty ↥X := X.nonempty.to_subtype
  obtain ⟨y₀, _, hy₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hV.continuousOn
  refine ⟨y₀, le_antisymm ?_ (mpcMinValue_le hf ℱ Ω N hV y₀)⟩
  rw [mpcMinValue_def]
  exact le_ciInf fun y ↦ hy₀ (Set.mem_univ y)

/-- Closedness of `mpcArgminSetState` when `mpcValue` is continuous. -/
theorem isClosed_mpcArgminSetState (hV : Continuous (mpcValue f hf ℱ Ω N L M)) :
    IsClosed (mpcArgminSetState f hf ℱ Ω N L M) :=
  isClosed_singleton.preimage hV

/-- Measurability of `mpcArgminSetState` when `mpcValue` is continuous. -/
theorem measurableSet_mpcArgminSetState (hV : Continuous (mpcValue f hf ℱ Ω N L M)) :
    MeasurableSet (mpcArgminSetState f hf ℱ Ω N L M) :=
  (isClosed_mpcArgminSetState hf ℱ Ω N hV).measurableSet

/-- Compactness of `mpcArgminSetState` when `mpcValue` is continuous. -/
theorem isCompact_mpcArgminSetState (hV : Continuous (mpcValue f hf ℱ Ω N L M)) :
    IsCompact (mpcArgminSetState f hf ℱ Ω N L M) := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  exact (isClosed_mpcArgminSetState hf ℱ Ω N hV).isCompact

/-- Target set $Y^\star = \mathrm{argmin}_{y \in X} \mathcal{V}(y)$ packaged as a nonempty compact
`EuclideanDomain nx`. -/
def mpcArgminDomain (hV : Continuous (mpcValue f hf ℱ Ω N L M)) : EuclideanDomain nx where
  carrier := Subtype.val '' mpcArgminSetState f hf ℱ Ω N L M
  isCompact' := (isCompact_mpcArgminSetState hf ℱ Ω N hV).image continuous_subtype_val
  nonempty' := (mpcArgminSetState_nonempty hf ℱ Ω N hV).image Subtype.val

@[simp]
theorem coe_mpcArgminDomain (hV : Continuous (mpcValue f hf ℱ Ω N L M)) :
    (mpcArgminDomain hf ℱ Ω N hV : Set (EuclideanSpace ℝ (Fin nx))) =
      Subtype.val '' mpcArgminSetState f hf ℱ Ω N L M := by
  unfold mpcArgminDomain; rfl

/-- Euclidean distance in `↥X` to `mpcArgminSetState` agrees with `holderDist 2` to
`mpcArgminDomain`. -/
theorem infDist_mpcArgminSetState_eq_holderDist (hV : Continuous (mpcValue f hf ℱ Ω N L M))
    (x : ↥X) :
    Metric.infDist x (mpcArgminSetState f hf ℱ Ω N L M) =
      holderDist 2 x.1.ofLp (mpcArgminDomain hf ℱ Ω N hV) := by
  rw [holderDist_two_eq_infDist, coe_mpcArgminDomain, Metric.infDist_eq_iInf,
    Metric.infDist_eq_iInf]
  have hne : (mpcArgminSetState f hf ℱ Ω N L M).Nonempty :=
    mpcArgminSetState_nonempty hf ℱ Ω N hV
  have : Nonempty (mpcArgminSetState f hf ℱ Ω N L M) := hne.to_subtype
  have hne2 : (Subtype.val '' mpcArgminSetState f hf ℱ Ω N L M).Nonempty := hne.image Subtype.val
  have : Nonempty (Subtype.val '' mpcArgminSetState f hf ℱ Ω N L M) := hne2.to_subtype
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun z ↦ ?_
    rcases z.2 with ⟨y, hy, hy_eq⟩
    refine ciInf_le_of_le ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩ ⟨y, hy⟩ ?_
    simp [Subtype.dist_eq, hy_eq]
  · refine le_ciInf fun y ↦ ?_
    refine ciInf_le_of_le ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩
      ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩ ?_
    simp [Subtype.dist_eq]

end ArgminProperties

/-- Open $\varepsilon$-neighborhood $\mathcal{N}_\varepsilon(Y^\star) =
\{x \mid \mathrm{dist}_2(x, Y^\star) < \varepsilon\}$ of a target set `Ystar`. -/
def targetNeighborhood {X : Type*} [PseudoMetricSpace X] (Ystar : Set X) (ε : ℝ) : Set X :=
  {x : X | Metric.infDist x Ystar < ε}

@[simp]
theorem mem_targetNeighborhood_iff {X : Type*} [PseudoMetricSpace X] (Ystar : Set X) (ε : ℝ)
    (x : X) :
    x ∈ targetNeighborhood Ystar ε ↔ Metric.infDist x Ystar < ε := Iff.rfl

theorem isOpen_targetNeighborhood {X : Type*} [PseudoMetricSpace X] (Ystar : Set X) (ε : ℝ) :
    IsOpen (targetNeighborhood Ystar ε) :=
  isOpen_Iio.preimage (Metric.continuous_infDist_pt Ystar)

theorem measurableSet_targetNeighborhood {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (Ystar : Set X) (ε : ℝ) :
    MeasurableSet (targetNeighborhood Ystar ε) :=
  (isOpen_targetNeighborhood Ystar ε).measurableSet

theorem targetNeighborhood_mono {X : Type*} [PseudoMetricSpace X] (Ystar : Set X)
    {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    targetNeighborhood Ystar ε₁ ⊆ targetNeighborhood Ystar ε₂ :=
  fun _ hx ↦ lt_of_lt_of_le hx h

/-- Robust stability of the closed-loop system with respect to a target set `Ystar`: for every
$\varepsilon > 0$ there exists $\delta > 0$ such that every trajectory starting in
$\mathcal{N}_\delta(Y^\star)$ satisfies $p_k(\mathcal{N}_\varepsilon(Y^\star)) > 1 - \varepsilon$
for all $k \in \mathbb{N}$ and all disturbance measure sequences $\omega_0, \omega_1, \ldots \in
\Omega$. -/
@[expose] def IsRobustlyStable {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (Ω : AmbiguitySet ↥W) (μ : ↥X → ↥U) (hμ : Measurable μ) (Ystar : Set ↥X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ y₀ ∈ targetNeighborhood Ystar δ,
      ∀ ω : ℕ → ProbSpace ↥W, (∀ k, ω k ∈ (Ω : Set (ProbSpace ↥W))) →
        ∀ k : ℕ, 1 - ε < ((measurableProbOrbit f (continuous_of_lipschitzWith_triple hf)
          (diracProb y₀) μ hμ ω k : ProbabilityMeasure ↥X) : Measure ↥X).real
          (targetNeighborhood Ystar ε)

/-- Definitional characterization of `IsRobustlyStable`. -/
theorem isRobustlyStable_def {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (Ω : AmbiguitySet ↥W) (μ : ↥X → ↥U) (hμ : Measurable μ) (Ystar : Set ↥X) :
    IsRobustlyStable f hf Ω μ hμ Ystar ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ y₀ ∈ targetNeighborhood Ystar δ,
          ∀ ω : ℕ → ProbSpace ↥W, (∀ k, ω k ∈ (Ω : Set (ProbSpace ↥W))) →
            ∀ k : ℕ, 1 - ε < ((measurableProbOrbit f (continuous_of_lipschitzWith_triple hf)
              (diracProb y₀) μ hμ ω k : ProbabilityMeasure ↥X) : Measure ↥X).real
              (targetNeighborhood Ystar ε) := Iff.rfl

/-- Robust asymptotic stability in the exact target-set sense: `IsRobustlyStable` together with
$\lim_{k \to \infty} p_k(Y^\star) = 1$ for every initial state and disturbance sequence in `Ω`. -/
@[expose] def IsRobustlyAsymptoticallyStable {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (Ω : AmbiguitySet ↥W) (μ : ↥X → ↥U) (hμ : Measurable μ) (Ystar : Set ↥X) : Prop :=
  IsRobustlyStable f hf Ω μ hμ Ystar ∧
    ∀ y₀ : ↥X, ∀ ω : ℕ → ProbSpace ↥W, (∀ k, ω k ∈ (Ω : Set (ProbSpace ↥W))) →
      Tendsto (fun k ↦ ((measurableProbOrbit f (continuous_of_lipschitzWith_triple hf)
        (diracProb y₀) μ hμ ω k : ProbabilityMeasure ↥X) : Measure ↥X).real Ystar)
        atTop (𝓝 1)

/-- Definitional characterization of `IsRobustlyAsymptoticallyStable`. -/
theorem isRobustlyAsymptoticallyStable_def {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (Ω : AmbiguitySet ↥W) (μ : ↥X → ↥U) (hμ : Measurable μ) (Ystar : Set ↥X) :
    IsRobustlyAsymptoticallyStable f hf Ω μ hμ Ystar ↔
      IsRobustlyStable f hf Ω μ hμ Ystar ∧
        ∀ y₀ : ↥X, ∀ ω : ℕ → ProbSpace ↥W, (∀ k, ω k ∈ (Ω : Set (ProbSpace ↥W))) →
          Tendsto (fun k ↦ ((measurableProbOrbit f (continuous_of_lipschitzWith_triple hf)
            (diracProb y₀) μ hμ ω k : ProbabilityMeasure ↥X) : Measure ↥X).real Ystar)
            atTop (𝓝 1) := Iff.rfl

/-- Positive definiteness of the stage cost `L` with respect to a target set `Ystar`:
`L P μ > 0` whenever $\min_{p \in P} p(Y^\star) < 1$ (equivalently $\exists p \in P,
p(Y^\star) < 1$) and $\mu \in \mathcal{U}$. -/
@[expose] def IsPositiveDefiniteStageCost {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (ℱ : AncillaryFamily X U)
    (L : AmbiguitySet ↥X → LipPolicy X U → ℝ) (Ystar : Set ↥X) : Prop :=
  ∀ P : AmbiguitySet ↥X,
    (∃ p ∈ (P : Set (ProbSpace ↥X)),
      ((p : ProbabilityMeasure ↥X) : Measure ↥X).real Ystar < 1) →
    ∀ μ ∈ ℱ.carrier, 0 < L P μ

/-- Definitional characterization of `IsPositiveDefiniteStageCost`. -/
theorem isPositiveDefiniteStageCost_def {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (ℱ : AncillaryFamily X U)
    (L : AmbiguitySet ↥X → LipPolicy X U → ℝ) (Ystar : Set ↥X) :
    IsPositiveDefiniteStageCost ℱ L Ystar ↔
      ∀ P : AmbiguitySet ↥X,
        (∃ p ∈ (P : Set (ProbSpace ↥X)),
          ((p : ProbabilityMeasure ↥X) : Measure ↥X).real Ystar < 1) →
        ∀ μ ∈ ℱ.carrier, 0 < L P μ := Iff.rfl

/-- Repaired robust asymptotic stability notion: robust stability together with neighborhood
convergence $p_k(\mathcal{N}_\varepsilon(Y^\star)) \to 1$ for every $\varepsilon > 0$ and
almost-sure convergence $\mathrm{dist}_2(y_k, Y^\star) \to 0$. -/
@[expose] def IsNeighborhoodAsympStable {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (Ω : AmbiguitySet ↥W) (μ : ↥X → ↥U) (hμ : Measurable μ) (Ystar : Set ↥X) : Prop :=
  IsRobustlyStable f hf Ω μ hμ Ystar ∧
    (∀ ε : ℝ, 0 < ε → ∀ y₀ : ↥X, ∀ ω : ℕ → ProbSpace ↥W,
      (∀ k, ω k ∈ (Ω : Set (ProbSpace ↥W))) →
        Tendsto (fun k ↦ ((measurableProbOrbit f (continuous_of_lipschitzWith_triple hf)
          (diracProb y₀) μ hμ ω k : ProbabilityMeasure ↥X) : Measure ↥X).real
          (targetNeighborhood Ystar ε)) atTop (𝓝 1)) ∧
    (∀ y₀ : ↥X, ∀ ω : ℕ → ProbSpace ↥W, (∀ k, ω k ∈ (Ω : Set (ProbSpace ↥W))) →
      ∀ᵐ w ∂pathMeasure ω,
        Tendsto (fun k ↦ Metric.infDist (closedLoopState f μ y₀ k w) Ystar) atTop (𝓝 0))

/-- Definitional characterization of `IsNeighborhoodAsympStable`. -/
theorem isNeighborhoodAsympStable_def {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (Ω : AmbiguitySet ↥W) (μ : ↥X → ↥U) (hμ : Measurable μ) (Ystar : Set ↥X) :
    IsNeighborhoodAsympStable f hf Ω μ hμ Ystar ↔
      IsRobustlyStable f hf Ω μ hμ Ystar ∧
        (∀ ε : ℝ, 0 < ε → ∀ y₀ : ↥X, ∀ ω : ℕ → ProbSpace ↥W,
          (∀ k, ω k ∈ (Ω : Set (ProbSpace ↥W))) →
            Tendsto (fun k ↦ ((measurableProbOrbit f (continuous_of_lipschitzWith_triple hf)
              (diracProb y₀) μ hμ ω k : ProbabilityMeasure ↥X) : Measure ↥X).real
              (targetNeighborhood Ystar ε)) atTop (𝓝 1)) ∧
        (∀ y₀ : ↥X, ∀ ω : ℕ → ProbSpace ↥W, (∀ k, ω k ∈ (Ω : Set (ProbSpace ↥W))) →
          ∀ᵐ w ∂pathMeasure ω,
            Tendsto (fun k ↦ Metric.infDist (closedLoopState f μ y₀ k w) Ystar) atTop (𝓝 0)) :=
  Iff.rfl

end TargetSetAndDefs

/-! ### 2. Bucy's supermartingale maximal inequality and singleton robust stability -/

section BucyAndSingletonStability

/-- Bucy's supermartingale maximal inequality: for any nonnegative supermartingale `S` on a finite
measure space and any threshold `c : ℝ`,
$c \cdot \mu\{\exists k,\, S_k \ge c\} \le \int S_0\, \mathrm{d}\mu$. -/
theorem prob_exists_le_supermartingale {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {S : ℕ → Ω → ℝ}
    (hS : Supermartingale S ℱ μ) (hS_nonneg : ∀ k w, 0 ≤ S k w) (c : ℝ) :
    c * μ.real {w : Ω | ∃ k : ℕ, c ≤ S k w} ≤ ∫ w, S 0 w ∂μ := by
  let E : ℕ → Set Ω := fun n ↦ {w : Ω | ∃ k ≤ n, c ≤ S k w}
  have hE_mono : Monotone E := fun m n hmn w ⟨k, hk, hkc⟩ ↦ ⟨k, hk.trans hmn, hkc⟩
  have hE_union : (⋃ n : ℕ, E n) = {w : Ω | ∃ k : ℕ, c ≤ S k w} := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E]
    exact ⟨fun ⟨_, k, _, hkc⟩ ↦ ⟨k, hkc⟩, fun ⟨k, hkc⟩ ↦ ⟨k, k, le_rfl, hkc⟩⟩
  have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦ by
    have heq : E n = ⋃ k ∈ Set.Icc (0 : ℕ) n, S k ⁻¹' Set.Ici c := by
      ext w; simp [E]
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
      ((hS.stronglyMeasurable k).measurable.le (ℱ.le k)) measurableSet_Ici
  have hE_bound : ∀ n : ℕ, c * μ.real (E n) ≤ ∫ w, S 0 w ∂μ := fun n ↦ by
    let τ : Ω → ℕ := hittingBtwn S (Set.Ici c) 0 n
    have hτ_stop : IsStoppingTime ℱ (fun w ↦ (τ w : WithTop ℕ)) :=
      hS.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
    have h0_stop : IsStoppingTime ℱ (fun _ ↦ (0 : WithTop ℕ)) := isStoppingTime_const ℱ 0
    have hopt := hS.neg.expected_stoppedValue_mono h0_stop hτ_stop
      (fun w ↦ WithTop.coe_le_coe.2 (Nat.zero_le _))
      (fun w ↦ WithTop.coe_le_coe.2 (hittingBtwn_le w))
    have hstopped_neg_eq : stoppedValue (-S) (fun w ↦ (τ w : WithTop ℕ)) =
        fun w ↦ -(S (τ w) w) := rfl
    have h0_eq : (fun _ : Ω ↦ (0 : WithTop ℕ)) = fun _ ↦ ((0 : ℕ) : WithTop ℕ) := by
      simp
    rw [h0_eq, hstopped_neg_eq] at hopt
    change ∫ x, -(S 0 x) ∂μ ≤ ∫ x, -(S (τ x) x) ∂μ at hopt
    rw [integral_neg, integral_neg, neg_le_neg_iff] at hopt
    have hneg_stopped_eq : -(stoppedValue (-S) (fun w ↦ (τ w : WithTop ℕ))) =
        fun w ↦ S (τ w) w := by
      ext w; simp [hstopped_neg_eq]
    have hint_τ : Integrable (fun w ↦ S (τ w) w) μ := by
      rw [← hneg_stopped_eq]
      exact (hS.neg.integrable_stoppedValue hτ_stop
        (fun w ↦ WithTop.coe_le_coe.2 (hittingBtwn_le w))).neg
    have hpt_ind : (E n).indicator (fun _ ↦ c) ≤ fun w ↦ S (τ w) w := fun w ↦ by
      by_cases hw : w ∈ E n
      · rw [Set.indicator_of_mem hw]
        obtain ⟨k, hk, hkc⟩ := hw
        have hex : ∃ j ∈ Set.Icc (0 : ℕ) n, S j w ∈ Set.Ici c := ⟨k, ⟨Nat.zero_le k, hk⟩, hkc⟩
        exact stoppedValue_hittingBtwn_mem hex
      · rw [Set.indicator_of_notMem hw]
        exact hS_nonneg (τ w) w
    have hmono := integral_mono ((integrable_const c).indicator (hE_meas n)) hint_τ hpt_ind
    rw [integral_indicator_const c (hE_meas n), smul_eq_mul, mul_comm] at hmono
    exact hmono.trans hopt
  have htend_meas : Tendsto (fun n ↦ μ (E n)) atTop (𝓝 (μ (⋃ n : ℕ, E n))) :=
    tendsto_measure_iUnion_atTop hE_mono
  have htend_real : Tendsto (fun n ↦ c * μ.real (E n)) atTop
      (𝓝 (c * μ.real {w : Ω | ∃ k : ℕ, c ≤ S k w})) := by
    rw [← hE_union]
    exact tendsto_const_nhds.mul
      ((ENNReal.tendsto_toReal (measure_ne_top μ (⋃ n : ℕ, E n))).comp htend_meas)
  exact le_of_tendsto htend_real (Eventually.of_forall hE_bound)

private theorem exists_shifted_gap_pos {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hV : Continuous (mpcValue f hf ℱ Ω N L M)) {ε : ℝ} (hε : 0 < ε)
    (hne : ({x : ↥X | ε ≤ Metric.infDist x (mpcArgminSetState f hf ℱ Ω N L M)}).Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ↥X,
      ε ≤ Metric.infDist x (mpcArgminSetState f hf ℱ Ω N L M) →
      c ≤ mpcValue f hf ℱ Ω N L M x - mpcMinValue f hf ℱ Ω N L M := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  let Kε : Set ↥X := {x : ↥X | ε ≤ Metric.infDist x (mpcArgminSetState f hf ℱ Ω N L M)}
  have hKε_cpt : IsCompact Kε :=
    (isClosed_Ici.preimage (Metric.continuous_infDist_pt _)).isCompact
  let Wf : ↥X → ℝ := fun x ↦ mpcValue f hf ℱ Ω N L M x - mpcMinValue f hf ℱ Ω N L M
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hKε_cpt.exists_isMinOn hne (hV.sub continuous_const).continuousOn
  have hnot_arg : x₀ ∉ mpcArgminSetState f hf ℱ Ω N L M := fun h ↦ by
    have h0 : Metric.infDist x₀ (mpcArgminSetState f hf ℱ Ω N L M) = 0 :=
      Metric.infDist_zero_of_mem h
    have hx₀_ge : ε ≤ 0 := h0 ▸ hx₀_mem
    linarith
  have hpos : 0 < Wf x₀ := by
    refine sub_pos.2 (lt_of_le_of_ne (mpcMinValue_le hf ℱ Ω N hV x₀) ?_)
    intro heq
    exact hnot_arg heq.symm
  exact ⟨Wf x₀, hpos, fun x hx ↦ hx₀_min hx⟩

/-- Pathwise Bucy maximal bound for singleton disturbance ambiguity: for every $\varepsilon > 0$,
every trajectory starting in a sufficiently small $\delta$-neighborhood of $Y^\star$ stays inside
$\mathcal{N}_\varepsilon(Y^\star)$ at all times $k \in \mathbb{N}$ with path probability strictly
greater than $1 - \varepsilon$. -/
theorem prob_forall_mem_nhds_singleton {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (ω : ProbSpace ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M)
    (hterm : IsAdmissibleTerminalCost f hf ℱ (singletonAmbiguity ω) L M) :
    let Ω := singletonAmbiguity ω
    let hV := hLM.continuous_mpcValue hf Ω (N + 1)
    let μMPC := mpcFeedbackLaw hf ℱ Ω N hLM.continuous_stage hLM.continuous_terminal hV
    let Ystar := mpcArgminSetState f hf ℱ Ω (N + 1) L M
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y₀ ∈ targetNeighborhood Ystar δ,
        ∀ ω_seq : ℕ → ProbSpace ↥W, (∀ k, ω_seq k ∈ (Ω : Set (ProbSpace ↥W))) →
          1 - ε < (pathMeasure ω_seq).real
            {w : ℕ → ↥W | ∀ k : ℕ, closedLoopState f μMPC y₀ k w ∈ targetNeighborhood Ystar ε} := by
  intro Ω hV μMPC Ystar ε hε
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have : Nonempty ↥X := X.nonempty.to_subtype
  let V := mpcValue f hf ℱ Ω (N + 1) L M
  let Vstar := mpcMinValue f hf ℱ Ω (N + 1) L M
  let Wf : ↥X → ℝ := fun x ↦ V x - Vstar
  have hWf_cont : Continuous Wf := hV.sub continuous_const
  by_cases hK_ne : ({x : ↥X | ε ≤ Metric.infDist x Ystar}).Nonempty
  · obtain ⟨c, hc_pos, hc_le⟩ := exists_shifted_gap_pos hf ℱ Ω (N + 1) hV hε hK_ne
    have huc : UniformContinuous Wf := CompactSpace.uniformContinuous_of_continuous hWf_cont
    obtain ⟨δ, hδ_pos, hδ_unif⟩ := Metric.uniformContinuous_iff.1 huc (c * ε) (mul_pos hc_pos hε)
    refine ⟨δ, hδ_pos, fun y₀ hy₀ ω_seq hω_seq ↦ ?_⟩
    have hω_const : ω_seq = fun _ ↦ ω := by
      funext k
      have hk := hω_seq k
      rw [show (Ω : Set (ProbSpace ↥W)) = {ω} from coe_singletonAmbiguity ω,
        Set.mem_singleton_iff] at hk
      exact hk
    subst hω_const
    obtain ⟨z₀, hz₀_arg, hz₀_dist⟩ :=
      (isCompact_mpcArgminSetState hf ℱ Ω (N + 1) hV).exists_infDist_eq_dist
        (mpcArgminSetState_nonempty hf ℱ Ω (N + 1) hV) y₀
    have hy₀_lt : dist y₀ z₀ < δ := by
      rw [← hz₀_dist]
      exact hy₀
    have hWz₀ : Wf z₀ = 0 := sub_eq_zero.2 hz₀_arg
    have hWy₀_lt : Wf y₀ < c * ε := by
      have hd := hδ_unif hy₀_lt
      rw [hWz₀, Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.2
        (mpcMinValue_le hf ℱ Ω (N + 1) hV y₀))] at hd
      exact hd
    let ℱst := stateFiltration (W := W) f μMPC y₀
    let S : ℕ → (ℕ → ↥W) → ℝ := fun k w ↦ Wf (closedLoopState f μMPC y₀ k w)
    have hsup_V := supermartingale_mpcValue_singleton hf ℱ ω N hLM hterm y₀
    have hsup_S : Supermartingale S ℱst (pathMeasure (fun _ ↦ ω)) := by
      have hconst_mart : Martingale (fun _ (_ : ℕ → ↥W) ↦ Vstar) ℱst
          (pathMeasure (fun _ ↦ ω)) :=
        martingale_const ℱst (pathMeasure (fun _ ↦ ω)) Vstar
      have hS_eq : S = (fun k w ↦ mpcValue f hf ℱ Ω (N + 1) L M
          (closedLoopState f μMPC y₀ k w)) - fun _ _ ↦ Vstar := rfl
      rw [hS_eq]
      exact hsup_V.sub_martingale hconst_mart
    have hS_nonneg : ∀ k w, 0 ≤ S k w := fun k w ↦
      sub_nonneg.2 (mpcMinValue_le hf ℱ Ω (N + 1) hV _)
    have hbucy := prob_exists_le_supermartingale hsup_S hS_nonneg c
    have hS0 : ∫ w, S 0 w ∂pathMeasure (fun _ ↦ ω) = Wf y₀ := by
      simp [S, closedLoopState_zero, integral_const]
    rw [hS0] at hbucy
    let A_exit : Set (ℕ → ↥W) := {w : ℕ → ↥W | ∃ k : ℕ, c ≤ S k w}
    have hA_exit_lt : (pathMeasure (fun _ ↦ ω)).real A_exit < ε := by
      have h1 : c * (pathMeasure (fun _ ↦ ω)).real A_exit < c * ε := lt_of_le_of_lt hbucy hWy₀_lt
      exact (mul_lt_mul_iff_right₀ hc_pos).1 h1
    have hsub : {w : ℕ → ↥W | ∀ k : ℕ, c ≤ S k w → False} ⊆
        {w : ℕ → ↥W | ∀ k : ℕ, closedLoopState f μMPC y₀ k w ∈ targetNeighborhood Ystar ε} := by
      intro w hw k
      by_contra hnot
      rw [mem_targetNeighborhood_iff, not_lt] at hnot
      exact hw k (hc_le _ hnot)
    have hA_exit_meas : MeasurableSet A_exit := by
      have heq : A_exit = ⋃ k : ℕ, (fun w ↦ S k w) ⁻¹' Set.Ici c := by
        ext w; simp [A_exit]
      rw [heq]
      exact MeasurableSet.iUnion fun k ↦
        (hsup_S.stronglyMeasurable k).measurable.le (ℱst.le k) measurableSet_Ici
    have hcomp_eq : A_exitᶜ = {w : ℕ → ↥W | ∀ k : ℕ, c ≤ S k w → False} := by
      ext w; simp [A_exit]
    have hcomp_real : (pathMeasure (fun _ ↦ ω)).real (A_exitᶜ) =
        1 - (pathMeasure (fun _ ↦ ω)).real A_exit := by
      rw [measureReal_compl hA_exit_meas, measureReal_def, measure_univ, ENNReal.toReal_one]
    have hmono_real : (pathMeasure (fun _ ↦ ω)).real (A_exitᶜ) ≤
        (pathMeasure (fun _ ↦ ω)).real
          {w : ℕ → ↥W | ∀ k : ℕ, closedLoopState f μMPC y₀ k w ∈ targetNeighborhood Ystar ε} := by
      rw [hcomp_eq]
      exact measureReal_mono hsub
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    refine ⟨1, zero_lt_one, fun y₀ _ ω_seq _ ↦ ?_⟩
    have huniv : {w : ℕ → ↥W | ∀ k : ℕ, closedLoopState f μMPC y₀ k w ∈
        targetNeighborhood Ystar ε} = Set.univ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro k
      by_contra hnot
      rw [mem_targetNeighborhood_iff, not_lt] at hnot
      have hmem : closedLoopState f μMPC y₀ k w ∈ {x : ↥X | ε ≤ Metric.infDist x Ystar} := hnot
      rw [hK_ne] at hmem
      exact hmem
    rw [huniv]
    simp [measureReal_def]
    linarith

/-- Repaired robust stability theorem for singleton disturbance ambiguity sets
$\Omega = \{\omega\}$: under Lipschitz dynamics, `IsProperStageTerminalCost`, and
`IsAdmissibleTerminalCost`, the closed-loop MPC system is robustly stable with respect to
$Y^\star = \mathrm{argmin}_{y \in X} \mathcal{V}(y)$. -/
theorem isRobustlyStable_singleton {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (ω : ProbSpace ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M)
    (hterm : IsAdmissibleTerminalCost f hf ℱ (singletonAmbiguity ω) L M) :
    let Ω := singletonAmbiguity ω
    let hV := hLM.continuous_mpcValue hf Ω (N + 1)
    let μMPC := mpcFeedbackLaw hf ℱ Ω N hLM.continuous_stage hLM.continuous_terminal hV
    IsRobustlyStable f hf Ω μMPC
      (measurable_mpcFeedbackLaw hf ℱ Ω N hLM.continuous_stage hLM.continuous_terminal hV)
      (mpcArgminSetState f hf ℱ Ω (N + 1) L M) := by
  intro Ω hV μMPC ε hε
  obtain ⟨δ, hδ_pos, hpath⟩ := prob_forall_mem_nhds_singleton hf ℱ ω N hLM hterm ε hε
  refine ⟨δ, hδ_pos, fun y₀ hy₀ ω_seq hω_seq k ↦ ?_⟩
  have hμ := measurable_mpcFeedbackLaw hf ℱ Ω N hLM.continuous_stage hLM.continuous_terminal hV
  have hp := hpath y₀ hy₀ ω_seq hω_seq
  have hmap := map_closedLoopState_eq_measurableProbOrbit (continuous_of_lipschitzWith_triple hf) hμ
    y₀ ω_seq k
  have hmeas_nb : MeasurableSet (targetNeighborhood (mpcArgminSetState f hf ℱ Ω (N + 1) L M) ε) :=
    measurableSet_targetNeighborhood _ ε
  have hsub : {w : ℕ → ↥W | ∀ j : ℕ, closedLoopState f μMPC y₀ j w ∈
        targetNeighborhood (mpcArgminSetState f hf ℱ Ω (N + 1) L M) ε} ⊆
      (closedLoopState f μMPC y₀ k) ⁻¹'
        targetNeighborhood (mpcArgminSetState f hf ℱ Ω (N + 1) L M) ε :=
    fun w hw ↦ hw k
  have hle := measureReal_mono (μ := pathMeasure ω_seq) hsub
  have hmeas_ev : ((measurableProbOrbit f (continuous_of_lipschitzWith_triple hf)
      (diracProb y₀) μMPC hμ ω_seq k : ProbabilityMeasure ↥X) : Measure ↥X).real
      (targetNeighborhood (mpcArgminSetState f hf ℱ Ω (N + 1) L M) ε) =
      (pathMeasure ω_seq).real
        ((closedLoopState f μMPC y₀ k) ⁻¹'
          targetNeighborhood (mpcArgminSetState f hf ℱ Ω (N + 1) L M) ε) := by
    rw [← hmap, measureReal_def, measureReal_def,
      Measure.map_apply (measurable_closedLoopState (continuous_of_lipschitzWith_triple hf) hμ y₀ k)
        hmeas_nb]
  rw [hmeas_ev]
  exact lt_of_lt_of_le hp hle

end BucyAndSingletonStability

end Papers.arxiv_2206_09085

end
