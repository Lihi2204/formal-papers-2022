module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushi Shi, Ting Li, Jiandong Zhu, "A
   Necessary and Sufficient Condition for Complete phase synchronization of high-dimensional
   nonidentical Kuramoto oscillators", arXiv:2208.09995, https://arxiv.org/abs/2208.09995v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yushi Shi, Ting Li, and Jiandong Zhu,
"A Necessary and Sufficient Condition for Complete phase synchronization of high-dimensional
nonidentical Kuramoto oscillators", arXiv:2208.09995 (v1), https://arxiv.org/abs/2208.09995v1.
Original paper copyright (c) 2022 Yushi Shi, Ting Li, and Jiandong Zhu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Analysis.ODE.QuasiFejer

/-!
# High-Dimensional Nonidentical Kuramoto Oscillators: Core Definitions

Foundational dynamical-systems definitions, classical and high-dimensional Kuramoto oscillator
vector fields, complete phase synchronization, planar `2 × 2` skew-symmetric matrices and unit
phase vectors, unit semispheres, and the frequency agreement subspace $W$ from Yushi Shi,
Ting Li, and Jiandong Zhu, *A Necessary and Sufficient Condition for Complete phase synchronization
of high-dimensional nonidentical Kuramoto oscillators* (`arXiv:2208.09995v1`).

## Main declarations

* Autonomous ODEs, limit sets, set approach, and invariance:
  `Papers.arxiv_2208_09995.positiveLimitSet`,
  `Papers.arxiv_2208_09995.positiveLimitSet_subset_omegaLimitSet`,
  `Papers.arxiv_2208_09995.positiveLimitSet_eq_omegaLimitSet`,
  `Papers.arxiv_2208_09995.ApproachesSet`,
  `Papers.arxiv_2208_09995.approachesSet_iff_nonempty_and_tendsto_infDist`,
  `Papers.arxiv_2208_09995.IsODESolution`,
  `Papers.arxiv_2208_09995.IsForwardODESolution`,
  `Papers.arxiv_2208_09995.IsInvariantSet`,
  `Papers.arxiv_2208_09995.IsPosInvariantSet`,
  `Papers.arxiv_2208_09995.largestInvariantSetIn`,
  `Papers.arxiv_2208_09995.isInvariantSet_largestInvariantSetIn`.
* Kuramoto models and complete phase synchronization:
  `Papers.arxiv_2208_09995.classicalKuramotoField`,
  `Papers.arxiv_2208_09995.IsClassicalKuramotoSolution`,
  `Papers.arxiv_2208_09995.kuramotoGeneralField`,
  `Papers.arxiv_2208_09995.IsKuramotoGeneralSolution`,
  `Papers.arxiv_2208_09995.kuramotoSphereField`,
  `Papers.arxiv_2208_09995.IsKuramotoSphereSolution`,
  `Papers.arxiv_2208_09995.kuramotoAugmentedField`,
  `Papers.arxiv_2208_09995.HasCompletePhaseSync`.
* Planar generators, circle phase vectors, and unit semispheres:
  `Papers.arxiv_2208_09995.planarSkewMatrix`,
  `Papers.arxiv_2208_09995.transpose_planarSkewMatrix`,
  `Papers.arxiv_2208_09995.eq_planarSkewMatrix_of_skewSymm`,
  `Papers.arxiv_2208_09995.det_planarSkewMatrix`,
  `Papers.arxiv_2208_09995.circlePhaseVec`,
  `Papers.arxiv_2208_09995.norm_circlePhaseVec`,
  `Papers.arxiv_2208_09995.unitSemisphere`,
  `Papers.arxiv_2208_09995.IsUnitSemisphere`.
* Frequency agreement subspace $W$:
  `Papers.arxiv_2208_09995.freqSyncSubspace`,
  `Papers.arxiv_2208_09995.rank_freqSyncSubspace_pos_iff_ne_bot`,
  `Papers.arxiv_2208_09995.toEuclideanLin_eq_of_mem_freqSyncSubspace`.

## Source correspondence

* Section 1 (`Shi_Zhu_820.tex`, lines 97–114):
  Eq. `\label{eq1}` (`classicalKuramotoField`, `IsClassicalKuramotoSolution`), Eq. `\label{eq01}`
  (`kuramotoGeneralField`, `IsKuramotoGeneralSolution`), Eq. `\label{eq001}`
  (`kuramotoSphereField`, `IsKuramotoSphereSolution`).
* Section 2 (lines 126–155, 211–229): Eq. `\label{eqn001}` & Definition 1 (`positiveLimitSet`,
  `ApproachesSet`, `IsODESolution`, `IsForwardODESolution`, `IsInvariantSet`, `IsPosInvariantSet`,
  `largestInvariantSetIn`), Definition 2 (`\label{def1}`,
  `HasCompletePhaseSync`), planar $n = 2$ embedding (`planarSkewMatrix`, `circlePhaseVec`).
* Section 3 (lines 254–257, 341–345, 418–425): Eq. `\label{eqn006}` (`freqSyncSubspace`,
  `rank_freqSyncSubspace_pos_iff_ne_bot`, `toEuclideanLin_eq_of_mem_freqSyncSubspace`),
  Eqs. `\label{eqn007}`–`\label{eqn008}` (`kuramotoAugmentedField`), Corollary 4 (`\label{cor4}`,
  `unitSemisphere`, `IsUnitSemisphere`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_09995

open Filter Matrix Set Topology

/-! ### 1. Autonomous ODEs, Positive Limit Sets, Set Approach, and Invariance -/

section AutonomousODE

/-- The sequential positive limit set of a curve `x : ℝ → X` in a topological space `X`: the set
of points `η` admitting a sequence of times `t k → +∞` with `x (t k) → η`. -/
def positiveLimitSet {X : Type*} [TopologicalSpace X] (x : ℝ → X) : Set X :=
  {η | ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun k ↦ x (t k)) atTop (nhds η)}
/-- Defining formula for `Papers.arxiv_2208_09995.positiveLimitSet`. -/
theorem positiveLimitSet_def {X : Type*} [TopologicalSpace X] (x : ℝ → X) :
    positiveLimitSet x =
      {η | ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun k ↦ x (t k)) atTop (nhds η)} := by rfl
@[simp, grind =]
theorem mem_positiveLimitSet_iff {X : Type*} [TopologicalSpace X] {x : ℝ → X} {η : X} :
    η ∈ positiveLimitSet x ↔
      ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun k ↦ x (t k)) atTop (nhds η) := Iff.rfl

/-- Every sequential positive limit point of `x` belongs to `ODE.omegaLimitSet x`. -/
theorem positiveLimitSet_subset_omegaLimitSet {X : Type*} [TopologicalSpace X] (x : ℝ → X) :
    positiveLimitSet x ⊆ ODE.omegaLimitSet x :=
  fun _ ⟨_, ht, hlim⟩ ↦ hlim.mapClusterPt.of_comp ht

/-- In any first-countable topological space, `positiveLimitSet x` equals `ODE.omegaLimitSet x`. -/
theorem positiveLimitSet_eq_omegaLimitSet {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] (x : ℝ → X) : positiveLimitSet x = ODE.omegaLimitSet x := by
  ext η; rw [mem_positiveLimitSet_iff, ODE.mem_omegaLimitSet_iff_exists_seq]; rfl

/-- A curve `x : ℝ → X` in a pseudometric space approaches a set `S` as `t → +∞` if for every
`ε > 0`, eventually `x t` lies within distance `ε` of some point of `S`. -/
def ApproachesSet {X : Type*} [PseudoMetricSpace X] (x : ℝ → X) (S : Set X) : Prop :=
  ∀ ε > 0, ∀ᶠ t in atTop, ∃ y ∈ S, dist (x t) y < ε
/-- Defining formula for `Papers.arxiv_2208_09995.ApproachesSet`. -/
theorem approachesSet_def {X : Type*} [PseudoMetricSpace X] (x : ℝ → X) (S : Set X) :
    ApproachesSet x S = (∀ ε > 0, ∀ᶠ t in atTop, ∃ y ∈ S, dist (x t) y < ε) := by rfl
/-- Unfolding equivalence for `Papers.arxiv_2208_09995.ApproachesSet`. -/
@[grind =]
theorem approachesSet_iff {X : Type*} [PseudoMetricSpace X] {x : ℝ → X} {S : Set X} :
    ApproachesSet x S ↔ ∀ ε > 0, ∀ᶠ t in atTop, ∃ y ∈ S, dist (x t) y < ε := Iff.rfl

/-- No curve can approach the empty set. -/
@[simp]
theorem not_approachesSet_empty {X : Type*} [PseudoMetricSpace X] (x : ℝ → X) :
    ¬ ApproachesSet x ∅ := fun h ↦ by obtain ⟨_, _, hy, _⟩ := (h 1 zero_lt_one).exists; exact hy

/-- Any set approached by a curve as `t → +∞` is nonempty. -/
theorem ApproachesSet.nonempty {X : Type*} [PseudoMetricSpace X] {x : ℝ → X} {S : Set X}
    (h : ApproachesSet x S) : S.Nonempty := by
  obtain ⟨_, y, hy, _⟩ := (h 1 zero_lt_one).exists; exact ⟨y, hy⟩

/-- Monotonicity of `Papers.arxiv_2208_09995.ApproachesSet` in the target set. -/
theorem ApproachesSet.mono {X : Type*} [PseudoMetricSpace X] {x : ℝ → X} {S T : Set X}
    (h : ApproachesSet x S) (hST : S ⊆ T) : ApproachesSet x T :=
  fun ε hε ↦ (h ε hε).mono fun _ ⟨y, hy, hd⟩ ↦ ⟨y, hST hy, hd⟩

/-- A curve `x` approaches `S` as `t → +∞` if and only if `S` is nonempty and the infimum distance
`Metric.infDist (x t) S` tends to `0` as `t → +∞`. -/
theorem approachesSet_iff_nonempty_and_tendsto_infDist {X : Type*} [PseudoMetricSpace X]
    {x : ℝ → X} {S : Set X} :
    ApproachesSet x S ↔ S.Nonempty ∧ Tendsto (fun t ↦ Metric.infDist (x t) S) atTop (nhds 0) := by
  refine ⟨fun h ↦ ⟨h.nonempty, Metric.tendsto_nhds.mpr fun ε hε ↦ (h ε hε).mono fun t ⟨y, hy, hd⟩ ↦
    ?_⟩, fun ⟨hne, hlim⟩ ε hε ↦ (Metric.tendsto_nhds.mp hlim ε hε).mono fun t ht ↦ ?_⟩
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    exact (Metric.infDist_le_dist_of_mem hy).trans_lt hd
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at ht
    exact (Metric.infDist_lt_iff hne).mp ht

end AutonomousODE

section ODESolutionsAndInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A two-sided global solution `x : ℝ → E` of `x' = f(x)` remaining in `D` for all `t ∈ ℝ`. -/
def IsODESolution (D : Set E) (f : E → E) (x : ℝ → E) : Prop :=
  ∀ t : ℝ, x t ∈ D ∧ HasDerivAt x (f (x t)) t
/-- Defining formula for `Papers.arxiv_2208_09995.IsODESolution`. -/
theorem isODESolution_def (D : Set E) (f : E → E) (x : ℝ → E) :
    IsODESolution D f x = (∀ t : ℝ, x t ∈ D ∧ HasDerivAt x (f (x t)) t) := by rfl
@[simp, grind =]
theorem isODESolution_iff {D : Set E} {f : E → E} {x : ℝ → E} :
    IsODESolution D f x ↔ ∀ t : ℝ, x t ∈ D ∧ HasDerivAt x (f (x t)) t := Iff.rfl

/-- Monotonicity of `Papers.arxiv_2208_09995.IsODESolution` with respect to the state domain
`D`. -/
theorem IsODESolution.mono {D₁ D₂ : Set E} {f : E → E} {x : ℝ → E}
    (hx : IsODESolution D₁ f x) (hD : D₁ ⊆ D₂) : IsODESolution D₂ f x :=
  fun t ↦ ⟨hD (hx t).1, (hx t).2⟩

/-- A forward solution `x : ℝ → E` of `x' = f(x)` on `[0, +∞)` remaining in `D` for all `t ≥ 0`. -/
def IsForwardODESolution (D : Set E) (f : E → E) (x : ℝ → E) : Prop :=
  ∀ t ≥ 0, x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Ici 0) t
/-- Defining formula for `Papers.arxiv_2208_09995.IsForwardODESolution`. -/
theorem isForwardODESolution_def (D : Set E) (f : E → E) (x : ℝ → E) :
    IsForwardODESolution D f x =
      (∀ t ≥ 0, x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Ici 0) t) := by rfl
@[simp, grind =]
theorem isForwardODESolution_iff {D : Set E} {f : E → E} {x : ℝ → E} :
    IsForwardODESolution D f x ↔
      ∀ t ≥ 0, x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Ici 0) t := Iff.rfl

/-- Monotonicity of `Papers.arxiv_2208_09995.IsForwardODESolution` with respect to the state
domain `D`. -/
theorem IsForwardODESolution.mono {D₁ D₂ : Set E} {f : E → E} {x : ℝ → E}
    (hx : IsForwardODESolution D₁ f x) (hD : D₁ ⊆ D₂) : IsForwardODESolution D₂ f x :=
  fun t ht ↦ ⟨hD (hx t ht).1, (hx t ht).2⟩

/-- Every two-sided solution of `x' = f(x)` in `D` restricts to a forward solution on `[0, +∞)`. -/
theorem IsODESolution.isForwardODESolution {D : Set E} {f : E → E} {x : ℝ → E}
    (hx : IsODESolution D f x) : IsForwardODESolution D f x :=
  fun t _ ↦ ⟨(hx t).1, (hx t).2.hasDerivWithinAt⟩

/-- A subset `M ⊆ D` is invariant for `x' = f(x)` on `D` if every initial state in `M` admits a
two-sided solution in `M` and every two-sided solution in `D` starting in `M` stays in `M`. -/
def IsInvariantSet (D : Set E) (f : E → E) (M : Set E) : Prop :=
  M ⊆ D ∧ (∀ x₀ ∈ M, ∃ x : ℝ → E, x 0 = x₀ ∧ IsODESolution M f x) ∧
    (∀ x : ℝ → E, IsODESolution D f x → x 0 ∈ M → ∀ t : ℝ, x t ∈ M)
/-- Defining formula for `Papers.arxiv_2208_09995.IsInvariantSet`. -/
theorem isInvariantSet_def (D : Set E) (f : E → E) (M : Set E) :
    IsInvariantSet D f M = (M ⊆ D ∧ (∀ x₀ ∈ M, ∃ x : ℝ → E, x 0 = x₀ ∧ IsODESolution M f x) ∧
      (∀ x : ℝ → E, IsODESolution D f x → x 0 ∈ M → ∀ t : ℝ, x t ∈ M)) := by rfl
/-- Unfolding equivalence for `Papers.arxiv_2208_09995.IsInvariantSet`. -/
@[grind =]
theorem isInvariantSet_iff {D : Set E} {f : E → E} {M : Set E} :
    IsInvariantSet D f M ↔ M ⊆ D ∧ (∀ x₀ ∈ M, ∃ x : ℝ → E, x 0 = x₀ ∧ IsODESolution M f x) ∧
      (∀ x : ℝ → E, IsODESolution D f x → x 0 ∈ M → ∀ t : ℝ, x t ∈ M) := Iff.rfl

/-- The empty set is invariant for every autonomous system. -/
@[simp]
theorem isInvariantSet_empty (D : Set E) (f : E → E) : IsInvariantSet D f ∅ :=
  ⟨empty_subset D, fun _ hx ↦ False.elim hx, fun _ _ hx ↦ False.elim hx⟩
/-- Domain inclusion projection from `Papers.arxiv_2208_09995.IsInvariantSet`. -/
theorem IsInvariantSet.subset {D : Set E} {f : E → E} {M : Set E} (h : IsInvariantSet D f M) :
    M ⊆ D := h.1
/-- Existence of a two-sided trajectory in `M` starting from any point `x₀ ∈ M`. -/
theorem IsInvariantSet.exists_solution {D : Set E} {f : E → E} {M : Set E}
    (h : IsInvariantSet D f M) {x₀ : E} (hx₀ : x₀ ∈ M) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ IsODESolution M f x := h.2.1 x₀ hx₀
/-- Any two-sided solution in `D` initialized in an invariant set `M` stays in `M` for all time. -/
theorem IsInvariantSet.mem_of_solution {D : Set E} {f : E → E} {M : Set E}
    (h : IsInvariantSet D f M) {x : ℝ → E} (hx : IsODESolution D f x) (hx0 : x 0 ∈ M) (t : ℝ) :
    x t ∈ M := h.2.2 x hx hx0 t

/-- A subset `M ⊆ D` is positively invariant for `x' = f(x)` on `D` if every initial state in `M`
admits a forward solution in `M` and every forward solution in `D` starting in `M` stays in `M`. -/
def IsPosInvariantSet (D : Set E) (f : E → E) (M : Set E) : Prop :=
  M ⊆ D ∧ (∀ x₀ ∈ M, ∃ x : ℝ → E, x 0 = x₀ ∧ IsForwardODESolution M f x) ∧
    (∀ x : ℝ → E, IsForwardODESolution D f x → x 0 ∈ M → ∀ t ≥ 0, x t ∈ M)
/-- Defining formula for `Papers.arxiv_2208_09995.IsPosInvariantSet`. -/
theorem isPosInvariantSet_def (D : Set E) (f : E → E) (M : Set E) :
    IsPosInvariantSet D f M =
      (M ⊆ D ∧ (∀ x₀ ∈ M, ∃ x : ℝ → E, x 0 = x₀ ∧ IsForwardODESolution M f x) ∧
        (∀ x : ℝ → E, IsForwardODESolution D f x → x 0 ∈ M → ∀ t ≥ 0, x t ∈ M)) := by rfl
/-- Unfolding equivalence for `Papers.arxiv_2208_09995.IsPosInvariantSet`. -/
@[grind =]
theorem isPosInvariantSet_iff {D : Set E} {f : E → E} {M : Set E} :
    IsPosInvariantSet D f M ↔
      M ⊆ D ∧ (∀ x₀ ∈ M, ∃ x : ℝ → E, x 0 = x₀ ∧ IsForwardODESolution M f x) ∧
        (∀ x : ℝ → E, IsForwardODESolution D f x → x 0 ∈ M → ∀ t ≥ 0, x t ∈ M) := Iff.rfl

/-- The empty set is positively invariant for every autonomous system. -/
@[simp]
theorem isPosInvariantSet_empty (D : Set E) (f : E → E) : IsPosInvariantSet D f ∅ :=
  ⟨empty_subset D, fun _ hx ↦ False.elim hx, fun _ _ hx ↦ False.elim hx⟩
/-- Domain inclusion projection from `Papers.arxiv_2208_09995.IsPosInvariantSet`. -/
theorem IsPosInvariantSet.subset {D : Set E} {f : E → E} {M : Set E}
    (h : IsPosInvariantSet D f M) : M ⊆ D := h.1
/-- Existence of a forward trajectory in `M` starting from any point `x₀ ∈ M`. -/
theorem IsPosInvariantSet.exists_solution {D : Set E} {f : E → E} {M : Set E}
    (h : IsPosInvariantSet D f M) {x₀ : E} (hx₀ : x₀ ∈ M) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ IsForwardODESolution M f x := h.2.1 x₀ hx₀
/-- Any forward solution in `D` initialized in a positively invariant set `M` stays in `M` for all
`t ≥ 0`. -/
theorem IsPosInvariantSet.mem_of_solution {D : Set E} {f : E → E} {M : Set E}
    (h : IsPosInvariantSet D f M) {x : ℝ → E} (hx : IsForwardODESolution D f x) (hx0 : x 0 ∈ M)
    {t : ℝ} (ht : t ≥ 0) : x t ∈ M := h.2.2 x hx hx0 t ht

/-- The largest invariant subset contained in `S` with respect to `x' = f(x)` on `D`. -/
def largestInvariantSetIn (D : Set E) (f : E → E) (S : Set E) : Set E :=
  ⋃₀ {N : Set E | N ⊆ S ∧ IsInvariantSet D f N}
/-- Defining formula for `Papers.arxiv_2208_09995.largestInvariantSetIn`. -/
theorem largestInvariantSetIn_def (D : Set E) (f : E → E) (S : Set E) :
    largestInvariantSetIn D f S = ⋃₀ {N : Set E | N ⊆ S ∧ IsInvariantSet D f N} := by rfl
@[simp, grind =]
theorem mem_largestInvariantSetIn_iff {D : Set E} {f : E → E} {S : Set E} {x : E} :
    x ∈ largestInvariantSetIn D f S ↔ ∃ N : Set E, (N ⊆ S ∧ IsInvariantSet D f N) ∧ x ∈ N :=
  mem_sUnion

/-- `largestInvariantSetIn D f S` is contained in `S`. -/
theorem largestInvariantSetIn_subset (D : Set E) (f : E → E) (S : Set E) :
    largestInvariantSetIn D f S ⊆ S := sUnion_subset fun _ hN ↦ hN.1

/-- Every invariant subset `N ⊆ S` is contained in `largestInvariantSetIn D f S`. -/
theorem subset_largestInvariantSetIn {D : Set E} {f : E → E} {S N : Set E}
    (hNS : N ⊆ S) (hN : IsInvariantSet D f N) : N ⊆ largestInvariantSetIn D f S :=
  subset_sUnion_of_mem ⟨hNS, hN⟩

/-- `largestInvariantSetIn D f S` is itself an invariant set for `x' = f(x)` on `D`. -/
theorem isInvariantSet_largestInvariantSetIn (D : Set E) (f : E → E) (S : Set E) :
    IsInvariantSet D f (largestInvariantSetIn D f S) := by
  refine ⟨sUnion_subset fun _ hN ↦ hN.2.subset, ?_, ?_⟩
  · rintro x₀ ⟨N, hN, hx₀⟩
    obtain ⟨x, hx0, hx⟩ := hN.2.exists_solution hx₀
    exact ⟨x, hx0, hx.mono (subset_sUnion_of_mem hN)⟩
  · rintro x hx ⟨N, hN, hx0⟩ t
    exact subset_sUnion_of_mem hN (hN.2.mem_of_solution hx hx0 t)

end ODESolutionsAndInvariance

/-! ### 2. Kuramoto Models and Complete Phase Synchronization -/

section KuramotoModels

/-- Vector field of the classical `m`-oscillator Kuramoto phase model
`θ'_i = ω_i + k * ∑_j a_{ij} sin(θ_j - θ_i)`. -/
noncomputable def classicalKuramotoField {m : ℕ} (ω : Fin m → ℝ) (k : ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (θ : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ ω i + k * ∑ j, A i j * Real.sin (θ j - θ i)
/-- Defining formula for `Papers.arxiv_2208_09995.classicalKuramotoField`. -/
theorem classicalKuramotoField_def {m : ℕ} (ω : Fin m → ℝ) (k : ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (θ : Fin m → ℝ) :
    classicalKuramotoField ω k A θ = fun i ↦ ω i + k * ∑ j, A i j * Real.sin (θ j - θ i) := by rfl
@[simp, grind =]
theorem classicalKuramotoField_apply {m : ℕ} (ω : Fin m → ℝ) (k : ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (θ : Fin m → ℝ) (i : Fin m) :
    classicalKuramotoField ω k A θ i = ω i + k * ∑ j, A i j * Real.sin (θ j - θ i) := by rfl

/-- Forward solution on `[0, +∞)` of the classical `m`-oscillator Kuramoto phase model. -/
def IsClassicalKuramotoSolution {m : ℕ} (ω : Fin m → ℝ) (k : ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (θ : ℝ → Fin m → ℝ) : Prop :=
  ∀ t ≥ 0, HasDerivWithinAt θ (classicalKuramotoField ω k A (θ t)) (Ici 0) t
/-- Defining formula for `Papers.arxiv_2208_09995.IsClassicalKuramotoSolution`. -/
theorem isClassicalKuramotoSolution_def {m : ℕ} (ω : Fin m → ℝ) (k : ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (θ : ℝ → Fin m → ℝ) :
    IsClassicalKuramotoSolution ω k A θ =
      (∀ t ≥ 0, HasDerivWithinAt θ (classicalKuramotoField ω k A (θ t)) (Ici 0) t) := by rfl
@[simp, grind =]
theorem isClassicalKuramotoSolution_iff {m : ℕ} {ω : Fin m → ℝ} {k : ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} {θ : ℝ → Fin m → ℝ} :
    IsClassicalKuramotoSolution ω k A θ ↔
      ∀ t ≥ 0, HasDerivWithinAt θ (classicalKuramotoField ω k A (θ t)) (Ici 0) t := Iff.rfl

/-- Vector field of the general high-dimensional Kuramoto (Lohe) model on `ℝⁿ \ {0}`:
`r'_i = Ω_i r_i + k * ∑_j a_{ij} (r_j - (⟪r_i, r_j⟫ / ⟪r_i, r_i⟫) r_i)`. -/
noncomputable def kuramotoGeneralField {m n : ℕ} (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → EuclideanSpace ℝ (Fin n)) :
    Fin m → EuclideanSpace ℝ (Fin n) :=
  fun i ↦ (Ω i).toEuclideanLin (r i) +
    k • ∑ j, A i j • (r j - (inner ℝ (r i) (r j) / inner ℝ (r i) (r i)) • r i)
/-- Defining formula for `Papers.arxiv_2208_09995.kuramotoGeneralField`. -/
theorem kuramotoGeneralField_def {m n : ℕ} (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → EuclideanSpace ℝ (Fin n)) :
    kuramotoGeneralField Ω k A r = fun i ↦ (Ω i).toEuclideanLin (r i) +
      k • ∑ j, A i j • (r j - (inner ℝ (r i) (r j) / inner ℝ (r i) (r i)) • r i) := by rfl
@[simp, grind =]
theorem kuramotoGeneralField_apply {m n : ℕ} (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    kuramotoGeneralField Ω k A r i = (Ω i).toEuclideanLin (r i) +
      k • ∑ j, A i j • (r j - (inner ℝ (r i) (r j) / inner ℝ (r i) (r i)) • r i) := by rfl

/-- Forward solution on `[0, +∞)` of the general high-dimensional Kuramoto model with nonzero
oscillator states `r t i ≠ 0`. -/
def IsKuramotoGeneralSolution {m n : ℕ} (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (r : ℝ → Fin m → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t ≥ 0, (∀ i, r t i ≠ 0) ∧ HasDerivWithinAt r (kuramotoGeneralField Ω k A (r t)) (Ici 0) t
/-- Defining formula for `Papers.arxiv_2208_09995.IsKuramotoGeneralSolution`. -/
theorem isKuramotoGeneralSolution_def {m n : ℕ} (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (r : ℝ → Fin m → EuclideanSpace ℝ (Fin n)) :
    IsKuramotoGeneralSolution Ω k A r = (∀ t ≥ 0, (∀ i, r t i ≠ 0) ∧
      HasDerivWithinAt r (kuramotoGeneralField Ω k A (r t)) (Ici 0) t) := by rfl
@[simp, grind =]
theorem isKuramotoGeneralSolution_iff {m n : ℕ} {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} {r : ℝ → Fin m → EuclideanSpace ℝ (Fin n)} :
    IsKuramotoGeneralSolution Ω k A r ↔ ∀ t ≥ 0, (∀ i, r t i ≠ 0) ∧
      HasDerivWithinAt r (kuramotoGeneralField Ω k A (r t)) (Ici 0) t := Iff.rfl

/-- Vector field of the high-dimensional Kuramoto model restricted to the unit sphere:
`r'_i = Ω_i r_i + k * ∑_j a_{ij} (r_j - ⟪r_i, r_j⟫ r_i)`. -/
noncomputable def kuramotoSphereField {m n : ℕ} (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → EuclideanSpace ℝ (Fin n)) :
    Fin m → EuclideanSpace ℝ (Fin n) :=
  fun i ↦ (Ω i).toEuclideanLin (r i) + k • ∑ j, A i j • (r j - inner ℝ (r i) (r j) • r i)
/-- Defining formula for `Papers.arxiv_2208_09995.kuramotoSphereField`. -/
theorem kuramotoSphereField_def {m n : ℕ} (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → EuclideanSpace ℝ (Fin n)) :
    kuramotoSphereField Ω k A r =
      fun i ↦ (Ω i).toEuclideanLin (r i) + k • ∑ j, A i j • (r j - inner ℝ (r i) (r j) • r i) := by
  rfl
@[simp, grind =]
theorem kuramotoSphereField_apply {m n : ℕ} (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    kuramotoSphereField Ω k A r i =
      (Ω i).toEuclideanLin (r i) + k • ∑ j, A i j • (r j - inner ℝ (r i) (r j) • r i) := by rfl

/-- Forward solution on `[0, +∞)` of the high-dimensional Kuramoto model on the unit sphere
(`‖r t i‖ = 1` for all `t ≥ 0` and `i`). -/
def IsKuramotoSphereSolution {m n : ℕ} (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (r : ℝ → Fin m → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t ≥ 0, (∀ i, ‖r t i‖ = 1) ∧ HasDerivWithinAt r (kuramotoSphereField Ω k A (r t)) (Ici 0) t
/-- Defining formula for `Papers.arxiv_2208_09995.IsKuramotoSphereSolution`. -/
theorem isKuramotoSphereSolution_def {m n : ℕ} (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (r : ℝ → Fin m → EuclideanSpace ℝ (Fin n)) :
    IsKuramotoSphereSolution Ω k A r = (∀ t ≥ 0, (∀ i, ‖r t i‖ = 1) ∧
      HasDerivWithinAt r (kuramotoSphereField Ω k A (r t)) (Ici 0) t) := by rfl
@[simp, grind =]
theorem isKuramotoSphereSolution_iff {m n : ℕ} {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {k : ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} {r : ℝ → Fin m → EuclideanSpace ℝ (Fin n)} :
    IsKuramotoSphereSolution Ω k A r ↔ ∀ t ≥ 0, (∀ i, ‖r t i‖ = 1) ∧
      HasDerivWithinAt r (kuramotoSphereField Ω k A (r t)) (Ici 0) t := Iff.rfl

/-- Augmented autonomous vector field `(r, η) ↦ (kuramotoSphereField Ω k A r, Ω_0 η)` coupling the
unit-sphere Kuramoto system with the reference linear oscillator `η' = Ω_0 η`. -/
noncomputable def kuramotoAugmentedField {m n : ℕ} [NeZero m]
    (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (p : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) :
    (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) :=
  (kuramotoSphereField Ω k A p.1, (Ω 0).toEuclideanLin p.2)
/-- Defining formula for `Papers.arxiv_2208_09995.kuramotoAugmentedField`. -/
theorem kuramotoAugmentedField_def {m n : ℕ} [NeZero m]
    (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (p : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) :
    kuramotoAugmentedField Ω k A p = (kuramotoSphereField Ω k A p.1, (Ω 0).toEuclideanLin p.2) := by
  rfl
@[simp, grind =]
theorem kuramotoAugmentedField_fst {m n : ℕ} [NeZero m]
    (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (p : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) :
    (kuramotoAugmentedField Ω k A p).1 = kuramotoSphereField Ω k A p.1 := by rfl
@[simp, grind =]
theorem kuramotoAugmentedField_snd {m n : ℕ} [NeZero m]
    (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (p : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) :
    (kuramotoAugmentedField Ω k A p).2 = (Ω 0).toEuclideanLin p.2 := by rfl

/-- Complete phase synchronization of an `m`-agent trajectory `r : ℝ → Fin m → E`: every pairwise
state difference `r t i - r t j` converges to `0` as `t → +∞`. -/
def HasCompletePhaseSync {m : ℕ} {E : Type*} [NormedAddCommGroup E] (r : ℝ → Fin m → E) : Prop :=
  ∀ i j : Fin m, Tendsto (fun t ↦ r t i - r t j) atTop (nhds 0)
/-- Defining formula for `Papers.arxiv_2208_09995.HasCompletePhaseSync`. -/
theorem hasCompletePhaseSync_def {m : ℕ} {E : Type*} [NormedAddCommGroup E] (r : ℝ → Fin m → E) :
    HasCompletePhaseSync r = (∀ i j : Fin m, Tendsto (fun t ↦ r t i - r t j) atTop (nhds 0)) := by
      rfl
@[simp, grind =]
theorem hasCompletePhaseSync_iff {m : ℕ} {E : Type*} [NormedAddCommGroup E] {r : ℝ → Fin m → E} :
    HasCompletePhaseSync r ↔ ∀ i j : Fin m, Tendsto (fun t ↦ r t i - r t j) atTop (nhds 0) :=
  Iff.rfl

end KuramotoModels

/-! ### 3. Planar `n = 2` Generators, Circle Phase Vectors, and Unit Semispheres -/

section PlanarAndSemisphere

/-- Canonical `2 × 2` real skew-symmetric generator `[[0, -ω], [ω, 0]]` with angular frequency
`ω : ℝ`. -/
def planarSkewMatrix (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -ω], ![ω, 0]]
/-- Defining formula for `Papers.arxiv_2208_09995.planarSkewMatrix`. -/
theorem planarSkewMatrix_def (ω : ℝ) : planarSkewMatrix ω = Matrix.of ![![0, -ω], ![ω, 0]] := by rfl
/-- Entry evaluation formula for `Papers.arxiv_2208_09995.planarSkewMatrix`. -/
@[simp, grind =]
theorem planarSkewMatrix_apply (ω : ℝ) (i j : Fin 2) :
    planarSkewMatrix ω i j = ![![0, -ω], ![ω, 0]] i j := by rfl

/-- `planarSkewMatrix ω` is skew-symmetric for every `ω : ℝ`. -/
@[simp] theorem transpose_planarSkewMatrix (ω : ℝ) :
    (planarSkewMatrix ω)ᵀ = -planarSkewMatrix ω := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planarSkewMatrix]

/-- Every `2 × 2` real skew-symmetric matrix `M` equals `planarSkewMatrix (M 1 0)`. -/
theorem eq_planarSkewMatrix_of_skewSymm {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Mᵀ = -M) :
    M = planarSkewMatrix (M 1 0) := by
  have hentry : ∀ i j : Fin 2, M j i = -M i j := fun i j ↦ by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hM i) j
  ext i j; fin_cases i <;> fin_cases j
  · simp only [planarSkewMatrix, of_apply]; dsimp; linarith [hentry 0 0]
  · simp only [planarSkewMatrix, of_apply]; dsimp; linarith [hentry 1 0]
  · simp [planarSkewMatrix]
  · simp only [planarSkewMatrix, of_apply]; dsimp; linarith [hentry 1 1]

/-- The determinant of `planarSkewMatrix ω` is `ω ^ 2`. -/
@[simp] theorem det_planarSkewMatrix (ω : ℝ) : (planarSkewMatrix ω).det = ω ^ 2 := by
  rw [Matrix.det_fin_two]; simp only [planarSkewMatrix, of_apply]; dsimp; ring

/-- Planar unit phase vector `(cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def circlePhaseVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos θ, Real.sin θ]
/-- Defining formula for `Papers.arxiv_2208_09995.circlePhaseVec`. -/
theorem circlePhaseVec_def (θ : ℝ) :
    circlePhaseVec θ = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos θ, Real.sin θ] := by rfl
/-- `circlePhaseVec θ` lies on the unit circle in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem norm_circlePhaseVec (θ : ℝ) : ‖circlePhaseVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [circlePhaseVec, Real.cos_sq_add_sin_sq]

/-- Open unit semisphere `{x ∈ ℝⁿ | ‖x‖ = 1 ∧ 0 < ⟪p, x⟫}` centered at a pole `p`. -/
def unitSemisphere {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x‖ = 1 ∧ 0 < inner ℝ p x}
/-- Defining formula for `Papers.arxiv_2208_09995.unitSemisphere`. -/
theorem unitSemisphere_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    unitSemisphere p = {x | ‖x‖ = 1 ∧ 0 < inner ℝ p x} := by rfl
@[simp, grind =]
theorem mem_unitSemisphere_iff {n : ℕ} {p x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitSemisphere p ↔ ‖x‖ = 1 ∧ 0 < inner ℝ p x := Iff.rfl

/-- Any unit vector `p` belongs to `unitSemisphere p`. -/
theorem self_mem_unitSemisphere {n : ℕ} {p : EuclideanSpace ℝ (Fin n)} (hp : ‖p‖ = 1) :
    p ∈ unitSemisphere p := by
  rw [mem_unitSemisphere_iff, real_inner_self_eq_norm_sq, hp]; norm_num

/-- Predicate characterizing open unit semispheres in `EuclideanSpace ℝ (Fin n)` with unit pole
`‖p‖ = 1`. -/
def IsUnitSemisphere {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ p : EuclideanSpace ℝ (Fin n), ‖p‖ = 1 ∧ S = unitSemisphere p
/-- Defining formula for `Papers.arxiv_2208_09995.IsUnitSemisphere`. -/
theorem isUnitSemisphere_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsUnitSemisphere S = (∃ p : EuclideanSpace ℝ (Fin n), ‖p‖ = 1 ∧ S = unitSemisphere p) := by rfl
@[simp, grind =]
theorem isUnitSemisphere_iff {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} :
    IsUnitSemisphere S ↔ ∃ p : EuclideanSpace ℝ (Fin n), ‖p‖ = 1 ∧ S = unitSemisphere p := Iff.rfl

/-- Every unit semisphere is nonempty. -/
theorem IsUnitSemisphere.nonempty {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsUnitSemisphere S) : S.Nonempty := by
  obtain ⟨p, hp, rfl⟩ := hS; exact ⟨p, self_mem_unitSemisphere hp⟩

end PlanarAndSemisphere

/-! ### 4. Frequency Agreement Subspace `W` -/

section FreqSyncSubspace

/-- The frequency agreement subspace
`W = ⋂_{l=1}^n {ξ ∈ ℝⁿ | ∀ i j, Ω_i^l ξ = Ω_j^l ξ}` of a family of `m` natural-frequency matrices
`Ω : Fin m → Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def freqSyncSubspace {m n : ℕ} (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  ⨅ (l ∈ Finset.Icc 1 n), ⨅ i : Fin m, ⨅ j : Fin m,
    LinearMap.ker (((Ω i ^ l) - (Ω j ^ l)).toEuclideanLin)
/-- Defining formula for `Papers.arxiv_2208_09995.freqSyncSubspace`. -/
theorem freqSyncSubspace_def {m n : ℕ} (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    freqSyncSubspace Ω = ⨅ (l ∈ Finset.Icc 1 n), ⨅ i : Fin m, ⨅ j : Fin m,
      LinearMap.ker (((Ω i ^ l) - (Ω j ^ l)).toEuclideanLin) := by rfl
@[simp, grind =]
theorem mem_freqSyncSubspace_iff {m n : ℕ} {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ freqSyncSubspace Ω ↔ ∀ l ∈ Finset.Icc 1 n, ∀ i j : Fin m,
      (Ω i ^ l).toEuclideanLin ξ = (Ω j ^ l).toEuclideanLin ξ := by
  simp only [freqSyncSubspace, Submodule.mem_iInf, LinearMap.mem_ker, map_sub,
    LinearMap.sub_apply, sub_eq_zero]

/-- `freqSyncSubspace Ω` has positive dimension (`0 < Module.rank ℝ (freqSyncSubspace Ω)`) if and
only if it is nontrivial (`freqSyncSubspace Ω ≠ ⊥`). -/
theorem rank_freqSyncSubspace_pos_iff_ne_bot {m n : ℕ} (Ω : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    0 < Module.rank ℝ (freqSyncSubspace Ω) ↔ freqSyncSubspace Ω ≠ ⊥ :=
  rank_pos_iff_nontrivial.trans Submodule.nontrivial_iff_ne_bot

/-- On `freqSyncSubspace Ω`, all frequency matrices `Ω i` and `Ω j` induce the same linear
action. -/
theorem toEuclideanLin_eq_of_mem_freqSyncSubspace {m n : ℕ}
    {Ω : Fin m → Matrix (Fin n) (Fin n) ℝ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ freqSyncSubspace Ω) (i j : Fin m) :
    (Ω i).toEuclideanLin ξ = (Ω j).toEuclideanLin ξ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · simpa [pow_one] using mem_freqSyncSubspace_iff.mp hξ 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) i j

end FreqSyncSubspace

end Papers.arxiv_2208_09995
