module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh and T. D. Narang,
   "Round and sleek subspaces of linear metric spaces and metric spaces",
   arXiv:2209.03101 (v1), https://arxiv.org/abs/2209.03101. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Topology.MetricSpace.RoundMetric.Extremum
public import PaperLib.Topology.MetricSpace.RoundMetric.LinearMetric
public import PaperLib.Topology.MetricSpace.RoundMetric.MetricConvexity
public import PaperLib.Topology.MetricSpace.RoundMetric.Witnesses
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment

import Mathlib.Analysis.Convex.Topology

/-!
# Linear Metric Subspaces and Foundational Criteria (`arXiv:2209.03101v1`)

This module formalizes Section 2 (`\label{sec1}`, lines 95--139) and the linear/normed subspace
theorems from the first half of Section 3 (`\label{sec2}`, lines 140--273) of Jitender Singh and
T. D. Narang, *"Round and sleek subspaces of linear metric spaces and metric spaces"*
(`arXiv:2209.03101v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Section 2 preliminary results**: Sastry--Naidu radial strict monotonicity
   (`strictMonoOn_radial_of_strictlyConvex`, `\label{thA0}`), Wong's completeness theorem
   (`isRoundMetricSpace_of_metricallyConvex_complete`, `\label{thA}`), roundness of compact
   Riemannian manifolds (`isRoundMetricSpace_of_compact_riemannianManifold`), Singh--Narang
   open-set minimum and maximum characterizations (`not_isRoundMetricSpace_iff_exists_open_min`,
   `not_isSleekMetricSpace_iff_exists_open_max`, `\label{thB}`/`\label{Ba}`/`\label{Bb}`), and
   isolated-point obstructions (`not_isRoundSpace_and_not_isSleekSpace_of_isolated`).
2. **Round subsets of normed and linear metric spaces**: Kiventidis open/dense permanence,
   difference-set radial monotonicity criteria (`\label{th4}`), convex subsets of normed and
   strictly convex linear metric spaces (`\label{th1}`, `\label{th2}`), separating witness
   `Metric.TruncatedReal` with explicit ball/closure identity at radius `1`, intermediate closures
   $C \subseteq Y \subseteq \overline{C}$, convex subsets of round strictly ball-convex linear
   metric spaces, Sastry--Naidu root-taxicab plane `Metric.RootTaxicabPlane`, and the
   standing-assumption counterexample `truncatedRealOpenUnitInterval`
   (`counterexample_th4_fixed_metric`).
3. **Sleek subsets of normed and linear metric spaces**: externally convex subsets of normed spaces,
   the affine-extrapolation condition (`HasAffineExtrapolation`), affine-extrapolating subsets of
   strictly convex (`\label{STH2}`) and sleek strictly ball-convex linear metric spaces,
   difference-set radial monotonicity criteria (`\label{STH3}`) with standing-assumption
   counterexample (`counterexample_sth3`), and simultaneous roundness and sleekness for linear
   subspaces under global radial monotonicity.

## Main declarations

- `Papers.«arxiv-2209.03101».strictMonoOn_radial_of_strictlyConvex`,
  `Papers.«arxiv-2209.03101».isRoundMetricSpace_of_metricallyConvex_complete`,
  `Papers.«arxiv-2209.03101».isRoundMetricSpace_of_compact_riemannianManifold`,
  `Papers.«arxiv-2209.03101».not_isRoundMetricSpace_iff_exists_open_min`,
  `Papers.«arxiv-2209.03101».not_isSleekMetricSpace_iff_exists_open_max`,
  `Papers.«arxiv-2209.03101».not_isRoundSpace_and_not_isSleekSpace_of_isolated`.
- `Papers.«arxiv-2209.03101».HasAffineExtrapolation`,
  `Papers.«arxiv-2209.03101».hasAffineExtrapolation_def`,
  `Papers.«arxiv-2209.03101».hasAffineExtrapolation_iff`,
  `Papers.«arxiv-2209.03101».hasAffineExtrapolation_univ`,
  `Papers.«arxiv-2209.03101».hasAffineExtrapolation_submodule`,
  `Papers.«arxiv-2209.03101».hasAffineExtrapolation_affineSubspace`,
  `Papers.«arxiv-2209.03101».hasAffineExtrapolation_of_isOpen`.
- `Papers.«arxiv-2209.03101».isRoundMetricSpace_open_or_dense`,
  `Papers.«arxiv-2209.03101».isSleekMetricSpace_open_or_dense`,
  `Papers.«arxiv-2209.03101».isRound_convex_normed`,
  `Papers.«arxiv-2209.03101».isRound_normedSpace`,
  `Papers.«arxiv-2209.03101».isRound_convex_strictlyConvexLinearMetric`,
  `Papers.«arxiv-2209.03101».isRound_strictlyConvexLinearMetric`,
  `Papers.«arxiv-2209.03101».truncatedReal_strictBallConvex_not_strictConvex_not_round`,
  `Papers.«arxiv-2209.03101».truncatedReal_ball_and_closure_ne_closedBall`,
  `Papers.«arxiv-2209.03101».isRoundMetricSpace_intermediate_closure`,
  `Papers.«arxiv-2209.03101».isRoundMetricSpace_convex_of_strictlyBallConvex_round`,
  `Papers.«arxiv-2209.03101».rootTaxicabPlane_radialStrictMono_round_not_strictConvex`.
- `Papers.«arxiv-2209.03101».isRound_convex_of_strictMonoOn_sub`,
  `Papers.«arxiv-2209.03101».isRound_convex_of_strictMonoOn_all`,
  `Papers.«arxiv-2209.03101».isRound_submodule_of_strictMonoOn`,
  `Papers.«arxiv-2209.03101».truncatedRealOpenUnitInterval`,
  `Papers.«arxiv-2209.03101».counterexample_th4_fixed_metric`,
  `Papers.«arxiv-2209.03101».isSleek_externallyConvexSet_normed`,
  `Papers.«arxiv-2209.03101».isSleek_normedSpace`,
  `Papers.«arxiv-2209.03101».isSleekMetricSpace_of_extrapolation_strictlyConvex`,
  `Papers.«arxiv-2209.03101».isSleekMetricSpace_of_extrapolation_strictlyBallConvex`,
  `Papers.«arxiv-2209.03101».isSleekMetricSpace_of_strictMonoOn_sub_and_extrapolation`,
  `Papers.«arxiv-2209.03101».isSleekMetricSpace_submodule_of_strictMonoOn`,
  `Papers.«arxiv-2209.03101».counterexample_sth3`,
  `Papers.«arxiv-2209.03101».isRound_and_isSleek_submodule_of_strictMonoOn_Ici`.

## Source correspondence

- `articleII-2022v1.tex` (`arXiv:2209.03101v1`):
  - `\label{sec1}` (Section 2, lines 95--139): `\label{thA0}`, `\label{thA}`, lines 131--132,
    `\label{thB}` (`\label{Ba}`, `\label{Bb}`), and line 139.
  - `\label{sec2}` (Section 3, lines 140--273): line 141, `\label{th1}`, `\label{th2}`,
    lines 182--210, `\label{th4}`, line 226, `\label{STH2}`, line 247, `\label{STH3}`,
    and lines 271--273. See `README.md#formalization-notes` for notes on difference-set radial
    monotonicity in Theorems 3.5 and 3.9.
-/

@[expose] public section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Pointwise Topology

namespace Papers.arxiv_2209_03101

private def univIsometryEquiv (X : Type*) [PseudoMetricSpace X] : (univ : Set X) ≃ᵢ X :=
  { Equiv.Set.univ X with isometry_toFun := fun _ _ ↦ rfl }

/-! ### 1. Section 2: Preliminary Definitions and Foundational Theorems -/

/-- **Sastry--Naidu radial strict monotonicity** (`\label{thA0}`): in a strictly convex real
linear metric space, $t \mapsto \mathrm{dist}(0, t \cdot x)$ is strictly increasing on
$[0, \infty)$ for every nonzero vector $x \neq 0$. -/
theorem strictMonoOn_radial_of_strictlyConvex {X : Type*} [MetricSpace X] [AddCommGroup X]
    [Module ℝ X] [ContinuousSMul ℝ X] [Metric.IsStrictlyConvexLinearMetric X] {x : X}
    (hx : x ≠ 0) : StrictMonoOn (fun t : ℝ ↦ dist (0 : X) (t • x)) (Ici 0) :=
  Metric.strictMonoOn_dist_zero_smul hx

/-- **Wong's theorem** (`\label{thA}`): every complete Menger-convex metric space is round. -/
theorem isRoundMetricSpace_of_metricallyConvex_complete {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Metric.IsMengerConvex X] : Metric.IsRoundMetricSpace X :=
  inferInstance

/-- Every compact boundaryless smooth Riemannian manifold (with its Riemannian metric) is
Menger-convex, a round metric space, and a round topological space. -/
theorem isRoundMetricSpace_of_compact_riemannianManifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompactSpace M] :
    Metric.IsMengerConvex M ∧ Metric.IsRoundMetricSpace M ∧
      TopologicalSpace.IsRoundSpace M := by
  have hcomp : CompleteSpace M := complete_of_compact
  have hgeod : TauCeti.IsGeodesicSpace M := TauCeti.Manifold.isGeodesicSpace_of_completeSpace I
  have _ : Metric.IsMengerConvex M := inferInstance
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- **Singh--Narang open-set minimum characterization** (`\label{thB}`, `\label{Ba}`): a metric
space fails to be round if and only if there exist an open set $U \subseteq X$, an exterior point
$x \in U^{\mathrm{c}}$, and $y \in U$ minimizing $\mathrm{dist}(x, \cdot)$ on $U$. -/
theorem not_isRoundMetricSpace_iff_exists_open_min {X : Type*} [MetricSpace X] :
    ¬ Metric.IsRoundMetricSpace X ↔
      ∃ U : Set X, IsOpen U ∧ ∃ x ∈ Uᶜ, ∃ y ∈ U, IsMinOn (dist x) U y :=
  Metric.not_isRoundMetricSpace_iff_isMinOn

/-- **Singh--Narang open-set maximum characterization** (`\label{thB}`, `\label{Bb}`): a
nontrivial metric space fails to be sleek if and only if there exist an open set $U \subseteq X$
and points $x, y \in U$ such that $y$ maximizes $\mathrm{dist}(x, \cdot)$ on $U$. -/
theorem not_isSleekMetricSpace_iff_exists_open_max {X : Type*} [MetricSpace X] [Nontrivial X] :
    ¬ Metric.IsSleekMetricSpace X ↔
      ∃ U : Set X, IsOpen U ∧ ∃ x ∈ U, ∃ y ∈ U, IsMaxOn (dist x) U y :=
  Metric.not_isSleekMetricSpace_iff_isMaxOn

/-- Every nontrivial topological space containing an isolated point is neither a round space nor a
sleek space. -/
theorem not_isRoundSpace_and_not_isSleekSpace_of_isolated {X : Type*} [TopologicalSpace X]
    [Nontrivial X] {x : X} (hx : IsOpen ({x} : Set X)) :
    ¬ TopologicalSpace.IsRoundSpace X ∧ ¬ TopologicalSpace.IsSleekSpace X :=
  ⟨TopologicalSpace.not_isRoundSpace_of_isOpen_singleton hx,
    TopologicalSpace.not_isSleekSpace_of_isOpen_singleton hx⟩

/-! ### 2. Affine Extrapolation Condition for Sleek Subsets -/

/-- A subset $C \subseteq X$ of a topological real module satisfies the *affine-extrapolation
condition* (from `\label{STH2}` / `\label{STH3}`) if for all distinct $x, y \in C$, there exist
sequences $(z_n)$ in $C$ and $(t_n)$ in $(0, 1)$ with $z_n = (1 + t_n) y - t_n x$ and
$z_n \to y$. -/
def HasAffineExtrapolation {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    (C : Set X) : Prop :=
  ∀ ⦃x : X⦄, x ∈ C → ∀ ⦃y : X⦄, y ∈ C → x ≠ y →
    ∃ (z : ℕ → X) (t : ℕ → ℝ),
      (∀ n, z n ∈ C ∧ t n ∈ Ioo (0 : ℝ) 1 ∧ z n = (1 + t n) • y - t n • x) ∧
      Tendsto z atTop (nhds y)

theorem hasAffineExtrapolation_def {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    (C : Set X) :
    HasAffineExtrapolation C = (∀ ⦃x : X⦄, x ∈ C → ∀ ⦃y : X⦄, y ∈ C → x ≠ y →
      ∃ (z : ℕ → X) (t : ℕ → ℝ),
        (∀ n, z n ∈ C ∧ t n ∈ Ioo (0 : ℝ) 1 ∧ z n = (1 + t n) • y - t n • x) ∧
        Tendsto z atTop (nhds y)) := rfl

@[simp, grind =]
theorem hasAffineExtrapolation_iff {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    {C : Set X} :
    HasAffineExtrapolation C ↔ ∀ ⦃x : X⦄, x ∈ C → ∀ ⦃y : X⦄, y ∈ C → x ≠ y →
      ∃ (z : ℕ → X) (t : ℕ → ℝ),
        (∀ n, z n ∈ C ∧ t n ∈ Ioo (0 : ℝ) 1 ∧ z n = (1 + t n) • y - t n • x) ∧
        Tendsto z atTop (nhds y) := Iff.rfl

section AffineExtrapolationInstances

variable {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
  [ContinuousConstVAdd X X] [ContinuousSMul ℝ X]

private lemma tendsto_standard_extrapolation (x y : X) :
    Tendsto (fun n : ℕ ↦ (1 + (1 / ((n : ℝ) + 2))) • y - (1 / ((n : ℝ) + 2)) • x)
      atTop (nhds y) := by
  have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsmul : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) • (y - x)) atTop (nhds (0 : X)) := by
    simpa only [zero_smul] using ht.smul_const (y - x)
  have hadd : Tendsto (fun n : ℕ ↦ y + (1 / ((n : ℝ) + 2)) • (y - x)) atTop (nhds y) := by
    simpa only [vadd_eq_add, add_zero, Function.comp_def] using
      (continuous_const_vadd y).continuousAt.tendsto.comp hsmul
  exact hadd.congr fun n ↦ by rw [add_smul, one_smul, add_sub_assoc, ← smul_sub]

private lemma standard_extrapolation_param_mem_Ioo (n : ℕ) :
    (1 : ℝ) / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  exact ⟨by positivity, (div_lt_one hpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

/-- The ambient space `Set.univ` satisfies `HasAffineExtrapolation`. -/
theorem hasAffineExtrapolation_univ : HasAffineExtrapolation (univ : Set X) :=
  fun x _ y _ _ ↦ ⟨fun n ↦ (1 + (1 / ((n : ℝ) + 2))) • y - (1 / ((n : ℝ) + 2)) • x,
    fun n ↦ 1 / ((n : ℝ) + 2),
    fun n ↦ ⟨mem_univ _, standard_extrapolation_param_mem_Ioo n, rfl⟩,
    tendsto_standard_extrapolation x y⟩

/-- Every real linear subspace satisfies `HasAffineExtrapolation`. -/
theorem hasAffineExtrapolation_submodule (S : Submodule ℝ X) :
    HasAffineExtrapolation (S : Set X) :=
  fun x hx y hy _ ↦ ⟨fun n ↦ (1 + (1 / ((n : ℝ) + 2))) • y - (1 / ((n : ℝ) + 2)) • x,
    fun n ↦ 1 / ((n : ℝ) + 2),
    fun n ↦ ⟨S.sub_mem (S.smul_mem _ hy) (S.smul_mem _ hx),
      standard_extrapolation_param_mem_Ioo n, rfl⟩,
    tendsto_standard_extrapolation x y⟩

/-- Every real affine subspace satisfies `HasAffineExtrapolation`. -/
theorem hasAffineExtrapolation_affineSubspace (A : AffineSubspace ℝ X) :
    HasAffineExtrapolation (A : Set X) := by
  intro x hx y hy _
  refine ⟨fun n ↦ (1 + (1 / ((n : ℝ) + 2))) • y - (1 / ((n : ℝ) + 2)) • x,
    fun n ↦ 1 / ((n : ℝ) + 2), fun n ↦ ⟨?_, standard_extrapolation_param_mem_Ioo n, rfl⟩,
    tendsto_standard_extrapolation x y⟩
  have hvadd : ((1 / ((n : ℝ) + 2)) • (y -ᵥ x)) +ᵥ y ∈ A :=
    AffineSubspace.vadd_mem_of_mem_direction
      (A.direction.smul_mem _ (A.vsub_mem_direction hy hx)) hy
  have heq : ((1 / ((n : ℝ) + 2)) • (y -ᵥ x)) +ᵥ y =
      (1 + (1 / ((n : ℝ) + 2))) • y - (1 / ((n : ℝ) + 2)) • x := by
    rw [vsub_eq_sub, vadd_eq_add, add_comm, add_smul, one_smul, add_sub_assoc, ← smul_sub]
  change (1 + (1 / ((n : ℝ) + 2))) • y - (1 / ((n : ℝ) + 2)) • x ∈ (A : Set X)
  rwa [← heq]

/-- Every open subset of a topological real module with continuous scalar multiplication and
translations satisfies `HasAffineExtrapolation`. -/
theorem hasAffineExtrapolation_of_isOpen {O : Set X} (hO : IsOpen O) :
    HasAffineExtrapolation O := by
  intro x _ y hy _
  let z₀ : ℕ → X := fun n ↦ (1 + (1 / ((n : ℝ) + 2))) • y - (1 / ((n : ℝ) + 2)) • x
  have hz₀ : Tendsto z₀ atTop (nhds y) := tendsto_standard_extrapolation x y
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hz₀.eventually (hO.mem_nhds hy))
  exact ⟨fun n ↦ z₀ (n + N), fun n ↦ 1 / (((n + N : ℕ) : ℝ) + 2),
    fun n ↦ ⟨hN (n + N) (Nat.le_add_left N n), standard_extrapolation_param_mem_Ioo (n + N), rfl⟩,
    hz₀.comp (tendsto_add_atTop_nat N)⟩

end AffineExtrapolationInstances

/-! ### 3. Section 3 (First Half): Round Subsets of Normed and Linear Metric Spaces -/

/-- Every open or dense subset of a round metric space is round in the induced metric. -/
theorem isRoundMetricSpace_open_or_dense {X : Type*} [MetricSpace X] [Metric.IsRoundMetricSpace X]
    {S : Set X} (hS : IsOpen S ∨ Dense S) : Metric.IsRoundMetricSpace S :=
  hS.elim Metric.isRoundMetricSpace_of_isOpen Metric.isRoundMetricSpace_of_dense

/-- Every open or dense subset of a sleek metric space is sleek in the induced metric. -/
theorem isSleekMetricSpace_open_or_dense {X : Type*} [MetricSpace X] [Metric.IsSleekMetricSpace X]
    {S : Set X} (hS : IsOpen S ∨ Dense S) : Metric.IsSleekMetricSpace S :=
  hS.elim Metric.isSleekMetricSpace_of_isOpen Metric.isSleekMetricSpace_of_dense

private lemma isRoundMetricSpace_of_convex_of_strictMonoOn_sub_aux {X : Type*} [MetricSpace X]
    [AddCommGroup X] [Module ℝ X] [IsIsometricVAdd X X] [ContinuousSMul ℝ X] {C : Set X}
    (hC : Convex ℝ C)
    (hmono : ∀ v ∈ C - C, v ≠ 0 →
      StrictMonoOn (fun t : ℝ ↦ dist (0 : X) (t • v)) (Icc 0 1)) :
    Metric.IsRoundMetricSpace C := by
  refine Metric.isRoundMetricSpace_iff.mpr fun x r hr ↦
    Subset.antisymm Metric.closure_ball_subset_closedBall fun y hy ↦ ?_
  by_cases hyx : (y : X) = (x : X)
  · exact subset_closure (Subtype.ext hyx ▸ Metric.mem_ball_self hr)
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let w : X := (y : X) - (x : X)
    have h0 : dist (0 : X) ((0 : ℝ) • w) < ε := by simpa only [zero_smul, dist_self] using hε
    obtain ⟨δ, hδ, hδ_lt⟩ :=
      Metric.isOpen_iff.mp (isOpen_lt (Metric.continuous_dist_zero_smul w) continuous_const) 0 h0
    let s : ℝ := min (2⁻¹ : ℝ) (δ / 2)
    have hs_pos : 0 < s := lt_min (by norm_num) (half_pos hδ)
    have hs_lt1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hs_ball : s ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    let z_val : X := s • (x : X) + (1 - s) • (y : X)
    have hz_mem : z_val ∈ C := hC x.2 y.2 hs_pos.le (sub_nonneg.mpr hs_lt1.le) (add_sub_cancel _ _)
    refine ⟨⟨z_val, hz_mem⟩, ?_, ?_⟩
    · rw [Metric.mem_ball]
      have hzx : z_val - (x : X) = (1 - s) • w := by
        simp only [z_val, w, sub_smul, one_smul, smul_sub]; abel
      have hlt : dist (0 : X) ((1 - s) • w) < dist (0 : X) ((1 : ℝ) • w) :=
        hmono w (sub_mem_sub y.2 x.2) (sub_ne_zero.mpr hyx) ⟨by linarith, by linarith⟩
          ⟨zero_le_one, le_rfl⟩ (by linarith)
      have hd1 : dist (⟨z_val, hz_mem⟩ : C) x = dist (0 : X) ((1 - s) • w) := by
        change dist z_val (x : X) = _; rw [Metric.dist_eq_dist_zero_sub, hzx]
      have hd2 : dist (0 : X) ((1 : ℝ) • w) = dist y x := by
        rw [one_smul, ← Metric.dist_eq_dist_zero_sub]; rfl
      exact (hd1.trans_lt (hlt.trans_eq hd2)).trans_le (Metric.mem_closedBall.mp hy)
    · have hyz : (y : X) - z_val = s • w := by
        simp only [z_val, w, sub_smul, one_smul, smul_sub]; abel
      change dist (y : X) z_val < ε
      rw [Metric.dist_eq_dist_zero_sub, hyz]; exact hδ_lt hs_ball

private lemma isRoundMetricSpace_of_subset_closure_aux {X : Type*} [PseudoMetricSpace X]
    {C Y : Set X} (hcl : Metric.IsRoundMetricSpace (closure C)) (hCY : C ⊆ Y)
    (hYcl : Y ⊆ closure C) : Metric.IsRoundMetricSpace Y := by
  let D : Set (closure C) := {p : closure C | (p : X) ∈ Y}
  have hD_dense : Dense D := fun p ↦ _root_.mem_closure_iff.mpr fun V hV hpV ↦ by
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
    obtain ⟨c, hcW, hcC⟩ := _root_.mem_closure_iff.mp p.2 W hW hpV
    exact ⟨⟨c, subset_closure hcC⟩, hcW, hCY hcC⟩
  have : Metric.IsRoundMetricSpace D := Metric.isRoundMetricSpace_of_dense hD_dense
  exact (Metric.isRoundMetricSpace_iff_of_isometryEquiv
    ({ toFun := fun q : D ↦ (⟨(q.1 : X), q.2⟩ : Y)
       invFun := fun y : Y ↦ (⟨⟨(y : X), hYcl y.2⟩, y.2⟩ : D)
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl
       isometry_toFun := fun _ _ ↦ rfl } : D ≃ᵢ Y)).mp inferInstance

/-- **Theorem `\label{th1}` (subset part)**: every convex subset of a real normed vector space is
round in the induced metric and in the subspace topology. -/
theorem isRound_convex_normed {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X}
    (hC : Convex ℝ C) : Metric.IsRoundMetricSpace C ∧ TopologicalSpace.IsRoundSpace C := by
  have hR : Metric.IsRoundMetricSpace C := by
    refine isRoundMetricSpace_of_convex_of_strictMonoOn_sub_aux hC fun v _ hv s hs t ht hst ↦ ?_
    simp only [dist_zero_left, norm_smul, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ht.1]
    exact mul_lt_mul_of_pos_right hst (norm_pos_iff.mpr hv)
  exact ⟨hR, inferInstance⟩

/-- **Theorem `\label{th1}` (ambient part)**: every real normed vector space is both a round metric
space and a round topological space. -/
theorem isRound_normedSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Metric.IsRoundMetricSpace X ∧ TopologicalSpace.IsRoundSpace X :=
  ⟨inferInstance, inferInstance⟩

/-- **Theorem `\label{th2}` (subset part)**: every convex subset of a strictly convex linear metric
space is round in the induced metric and in the subspace topology. -/
theorem isRound_convex_strictlyConvexLinearMetric {X : Type*} [MetricSpace X] [AddCommGroup X]
    [Module ℝ X] [IsIsometricVAdd X X] [ContinuousSMul ℝ X] [Metric.IsStrictlyConvexLinearMetric X]
    {C : Set X} (hC : Convex ℝ C) :
    Metric.IsRoundMetricSpace C ∧ TopologicalSpace.IsRoundSpace C := by
  have hR : Metric.IsRoundMetricSpace C :=
    isRoundMetricSpace_of_convex_of_strictMonoOn_sub_aux hC fun _ _ hv ↦
      (Metric.strictMonoOn_dist_zero_smul hv).mono Icc_subset_Ici_self
  exact ⟨hR, inferInstance⟩

/-- **Theorem `\label{th2}` (ambient part)**: every strictly convex linear metric space is both a
round metric space and a round topological space. -/
theorem isRound_strictlyConvexLinearMetric {X : Type*} [MetricSpace X] [AddCommGroup X]
    [Module ℝ X] [IsIsometricVAdd X X] [ContinuousSMul ℝ X]
    [Metric.IsStrictlyConvexLinearMetric X] :
    Metric.IsRoundMetricSpace X ∧ TopologicalSpace.IsRoundSpace X := by
  have hU : Metric.IsRoundMetricSpace (univ : Set X) :=
    (isRound_convex_strictlyConvexLinearMetric convex_univ).1
  have hR : Metric.IsRoundMetricSpace X :=
    (Metric.isRoundMetricSpace_iff_of_isometryEquiv (univIsometryEquiv X)).mp hU
  exact ⟨hR, inferInstance⟩

/-- The truncated real line $(\mathbb{R}, \min\{1, |x - y|\})$ (`Metric.TruncatedReal`) is a
complete strictly ball-convex linear metric space that is neither strictly convex nor round in its
metric. -/
theorem truncatedReal_strictBallConvex_not_strictConvex_not_round :
    CompleteSpace Metric.TruncatedReal ∧
      Metric.IsStrictlyBallConvexLinearMetric Metric.TruncatedReal ∧
      ¬ Metric.IsStrictlyConvexLinearMetric Metric.TruncatedReal ∧
      ¬ Metric.IsRoundMetricSpace Metric.TruncatedReal :=
  ⟨inferInstance, inferInstance, Metric.not_isStrictlyConvexLinearMetric_truncatedReal,
    Metric.not_isRoundMetricSpace_truncatedReal⟩

/-- Explicit unit-ball non-roundness calculation on `Metric.TruncatedReal`:
$B(0, 1) = (-1, 1)$, $\overline{B(0, 1)} = [-1, 1]$, $\overline{B}[0, 1] = \mathbb{R}$, and
$\overline{B(0, 1)} \neq \overline{B}[0, 1]$. -/
theorem truncatedReal_ball_and_closure_ne_closedBall :
    Metric.ball (0 : Metric.TruncatedReal) 1 = {x | x.toReal ∈ Ioo (-1 : ℝ) 1} ∧
      closure (Metric.ball (0 : Metric.TruncatedReal) 1) = {x | x.toReal ∈ Icc (-1 : ℝ) 1} ∧
      Metric.closedBall (0 : Metric.TruncatedReal) 1 = univ ∧
      closure (Metric.ball (0 : Metric.TruncatedReal) 1) ≠
        Metric.closedBall (0 : Metric.TruncatedReal) 1 := by
  have hball : Metric.ball (0 : Metric.TruncatedReal) 1 = {x | x.toReal ∈ Ioo (-1 : ℝ) 1} := by
    ext x
    simp only [Metric.mem_ball, Metric.TruncatedReal.dist_eq, Metric.TruncatedReal.toReal_zero,
      sub_zero, min_lt_iff, lt_self_iff_false, false_or, abs_lt, mem_Ioo, Set.mem_ofPred_eq]
  have hclosed : Metric.closedBall (0 : Metric.TruncatedReal) 1 = univ :=
    eq_univ_of_forall fun x ↦ Metric.mem_closedBall.mpr (min_le_left _ _)
  have hcl : closure (Metric.ball (0 : Metric.TruncatedReal) 1) =
      {x | x.toReal ∈ Icc (-1 : ℝ) 1} := by
    have hpre : Metric.ball (0 : Metric.TruncatedReal) 1 =
        Metric.truncatedRealHomeomorph ⁻¹' Ioo (-1 : ℝ) 1 := by
      rw [hball]; rfl
    rw [hpre, ← Metric.truncatedRealHomeomorph.preimage_closure, closure_Ioo (by norm_num)]
    rfl
  refine ⟨hball, hcl, hclosed, fun h ↦ ?_⟩
  have hmem : Metric.TruncatedReal.ofReal 2 ∈
      closure (Metric.ball (0 : Metric.TruncatedReal) 1) := by
    rw [h, hclosed]; exact mem_univ _
  rw [hcl] at hmem
  exact (by norm_num : ¬ (2 : ℝ) ∈ Icc (-1 : ℝ) 1) hmem

/-- If $C$ is a convex subset of a strictly convex linear metric space $X$ and
$C \subseteq Y \subseteq \overline{C}$, then the induced metric on $Y$ is round. -/
theorem isRoundMetricSpace_intermediate_closure {X : Type*} [MetricSpace X] [AddCommGroup X]
    [Module ℝ X] [IsIsometricVAdd X X] [ContinuousSMul ℝ X] [Metric.IsStrictlyConvexLinearMetric X]
    {C Y : Set X} (hC : Convex ℝ C) (hCY : C ⊆ Y) (hYcl : Y ⊆ closure C) :
    Metric.IsRoundMetricSpace Y :=
  have _ : IsUniformAddGroup X := Metric.isUniformAddGroup_of_isIsometricVAdd
  have _ : IsTopologicalAddGroup X := inferInstance
  isRoundMetricSpace_of_subset_closure_aux
    (isRound_convex_strictlyConvexLinearMetric hC.closure).1 hCY hYcl

/-- In a round linear metric space having strict ball convexity, every convex subset $C$ is round in
the induced metric. -/
theorem isRoundMetricSpace_convex_of_strictlyBallConvex_round {X : Type*} [MetricSpace X]
    [AddCommGroup X] [Module ℝ X] [IsIsometricVAdd X X] [ContinuousSMul ℝ X]
    [Metric.IsStrictlyBallConvexLinearMetric X] [Metric.IsRoundMetricSpace X] {C : Set X}
    (hC : Convex ℝ C) : Metric.IsRoundMetricSpace C := by
  have _ : Metric.IsStrictlyConvexLinearMetric X :=
    Metric.isStrictlyConvexLinearMetric_of_isStrictlyBallConvex_of_isRound
  exact (isRound_convex_strictlyConvexLinearMetric hC).1

/-- The Sastry--Naidu root-taxicab plane $(\mathbb{R}^2, \sqrt{|x_1 - x_2| + |y_1 - y_2|})$
(`Metric.RootTaxicabPlane`) has strictly increasing radial distance on $[0, \infty)$ for all
nonzero vectors and is a round metric space, yet is not strictly convex. -/
theorem rootTaxicabPlane_radialStrictMono_round_not_strictConvex :
    (∀ v : Metric.RootTaxicabPlane, v ≠ 0 →
      StrictMonoOn (fun t : ℝ ↦ dist (0 : Metric.RootTaxicabPlane) (t • v)) (Ici 0)) ∧
      Metric.IsRoundMetricSpace Metric.RootTaxicabPlane ∧
      ¬ Metric.IsStrictlyConvexLinearMetric Metric.RootTaxicabPlane :=
  ⟨Metric.strictMonoOn_dist_zero_smul_rootTaxicabPlane, inferInstance,
    Metric.not_isStrictlyConvexLinearMetric_rootTaxicabPlane⟩

/-- **Theorem `\label{th4}` (repaired fixed-metric/subspace form)**: if $C$ is a convex subset of
a linear metric space $X$ such that $t \mapsto \mathrm{dist}(0, t \cdot x)$ is strictly increasing
on $[0, 1]$ for every nonzero vector $x \in C - C$, then $C$ is round in the induced metric and in
the subspace topology. -/
theorem isRound_convex_of_strictMonoOn_sub {X : Type*} [MetricSpace X] [AddCommGroup X]
    [Module ℝ X] [IsIsometricVAdd X X] [ContinuousSMul ℝ X] {C : Set X} (hC : Convex ℝ C)
    (hmono : ∀ x ∈ C - C, x ≠ 0 →
      StrictMonoOn (fun t : ℝ ↦ dist (0 : X) (t • x)) (Icc 0 1)) :
    Metric.IsRoundMetricSpace C ∧ TopologicalSpace.IsRoundSpace C := by
  have hR : Metric.IsRoundMetricSpace C :=
    isRoundMetricSpace_of_convex_of_strictMonoOn_sub_aux hC hmono
  exact ⟨hR, inferInstance⟩

/-- Ambient radial monotonicity specialization of `\label{th4}`: if
$t \mapsto \mathrm{dist}(0, t \cdot x)$ is strictly increasing on $[0, 1]$ for every nonzero
$x \in X$, then every convex subset $C \subseteq X$ is round in the induced metric and subspace
topology. -/
theorem isRound_convex_of_strictMonoOn_all {X : Type*} [MetricSpace X] [AddCommGroup X]
    [Module ℝ X] [IsIsometricVAdd X X] [ContinuousSMul ℝ X]
    (hmono : ∀ x : X, x ≠ 0 → StrictMonoOn (fun t : ℝ ↦ dist (0 : X) (t • x)) (Icc 0 1))
    {C : Set X} (hC : Convex ℝ C) :
    Metric.IsRoundMetricSpace C ∧ TopologicalSpace.IsRoundSpace C :=
  isRound_convex_of_strictMonoOn_sub hC fun x _ hx ↦ hmono x hx

/-- Linear-subspace specialization of `\label{th4}`: every linear subspace $S$ where
$t \mapsto \mathrm{dist}(0, t \cdot x)$ is strictly increasing on $[0, 1]$ at all nonzero $x \in S$
is round in the induced metric and subspace topology. -/
theorem isRound_submodule_of_strictMonoOn {X : Type*} [MetricSpace X] [AddCommGroup X]
    [Module ℝ X] [IsIsometricVAdd X X] [ContinuousSMul ℝ X] (S : Submodule ℝ X)
    (hmono : ∀ x ∈ (S : Set X), x ≠ 0 →
      StrictMonoOn (fun t : ℝ ↦ dist (0 : X) (t • x)) (Icc 0 1)) :
    Metric.IsRoundMetricSpace S ∧ TopologicalSpace.IsRoundSpace S := by
  refine isRound_convex_of_strictMonoOn_sub S.convex fun v hv hv0 ↦ ?_
  rcases mem_sub.mp hv with ⟨a, ha, b, hb, rfl⟩
  exact hmono (a - b) (S.sub_mem ha hb) hv0

/-! #### Counterexample Open Interval $(-1, 1) \subseteq \mathrm{TruncatedReal}$ -/

/-- The open unit interval $(-1, 1)$ inside `Metric.TruncatedReal`. -/
def truncatedRealOpenUnitInterval : Set Metric.TruncatedReal :=
  Metric.truncatedRealHomeomorph.symm '' Ioo (-1 : ℝ) 1

theorem truncatedRealOpenUnitInterval_def :
    truncatedRealOpenUnitInterval = Metric.truncatedRealHomeomorph.symm '' Ioo (-1 : ℝ) 1 := rfl

@[simp, grind =]
theorem mem_truncatedRealOpenUnitInterval_iff {x : Metric.TruncatedReal} :
    x ∈ truncatedRealOpenUnitInterval ↔ x.toReal ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun hx ↦ ⟨x.toReal, hx, rfl⟩⟩

/-- `truncatedRealOpenUnitInterval` is open in `Metric.TruncatedReal`. -/
theorem isOpen_truncatedRealOpenUnitInterval : IsOpen truncatedRealOpenUnitInterval := by
  have heq : truncatedRealOpenUnitInterval =
      Metric.truncatedRealHomeomorph ⁻¹' Ioo (-1 : ℝ) 1 := by
    ext x; simp only [mem_truncatedRealOpenUnitInterval_iff, mem_preimage,
      Metric.truncatedRealHomeomorph_apply]
  exact heq ▸ isOpen_Ioo.preimage Metric.truncatedRealHomeomorph.continuous

/-- `truncatedRealOpenUnitInterval` contains at least two distinct points. -/
theorem nontrivial_truncatedRealOpenUnitInterval : Nontrivial truncatedRealOpenUnitInterval := by
  refine ⟨⟨Metric.TruncatedReal.ofReal 0, mem_truncatedRealOpenUnitInterval_iff.mpr (by norm_num)⟩,
    ⟨Metric.TruncatedReal.ofReal (2⁻¹ : ℝ),
      mem_truncatedRealOpenUnitInterval_iff.mpr (by norm_num)⟩, fun h ↦ ?_⟩
  have hval := congrArg (fun p : truncatedRealOpenUnitInterval ↦ p.1.toReal) h
  norm_num at hval

/-- `truncatedRealOpenUnitInterval` has no isolated points. -/
theorem not_isOpen_singleton_truncatedRealOpenUnitInterval (p : truncatedRealOpenUnitInterval) :
    ¬ IsOpen ({p} : Set truncatedRealOpenUnitInterval) := fun hp ↦ by
  have hnt : Nontrivial truncatedRealOpenUnitInterval := nontrivial_truncatedRealOpenUnitInterval
  exact TopologicalSpace.not_isRoundSpace_of_isOpen_singleton hp
    (TopologicalSpace.isRoundSpace_of_isOpen isOpen_truncatedRealOpenUnitInterval)

/-- `truncatedRealOpenUnitInterval` is convex in `Metric.TruncatedReal`. -/
theorem convex_truncatedRealOpenUnitInterval : Convex ℝ truncatedRealOpenUnitInterval := by
  intro x hx y hy a b ha hb hab
  rw [mem_truncatedRealOpenUnitInterval_iff] at hx hy ⊢
  rw [Metric.TruncatedReal.toReal_add, Metric.TruncatedReal.toReal_smul,
    Metric.TruncatedReal.toReal_smul]
  exact convex_Ioo (-1 : ℝ) 1 hx hy ha hb hab

/-- `truncatedRealOpenUnitInterval` satisfies `HasAffineExtrapolation`. -/
theorem hasAffineExtrapolation_truncatedRealOpenUnitInterval :
    HasAffineExtrapolation truncatedRealOpenUnitInterval :=
  hasAffineExtrapolation_of_isOpen isOpen_truncatedRealOpenUnitInterval

/-- Every nonzero point $x \in (-1, 1)$ in `Metric.TruncatedReal` has strictly increasing radial
distance $t \mapsto d_{\mathrm{tr}}(0, t \cdot x)$ on $[0, 1]$. -/
theorem strictMonoOn_truncatedRealOpenUnitInterval :
    ∀ x ∈ truncatedRealOpenUnitInterval, x ≠ 0 →
      StrictMonoOn (fun t : ℝ ↦ dist (0 : Metric.TruncatedReal) (t • x)) (Icc 0 1) := by
  intro x hx hx0 s hs t ht hst
  rw [mem_truncatedRealOpenUnitInterval_iff] at hx
  have hx_abs_pos : 0 < |x.toReal| := abs_pos.mpr fun h ↦ hx0 (Metric.TruncatedReal.ext h)
  have hx_abs_lt : |x.toReal| < 1 := abs_lt.mpr hx
  have h_eval : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 →
      dist (0 : Metric.TruncatedReal) (u • x) = u * |x.toReal| := fun {u} hu ↦ by
    rw [Metric.TruncatedReal.dist_eq, Metric.TruncatedReal.toReal_zero, zero_sub, abs_neg,
      Metric.TruncatedReal.toReal_smul, abs_mul, abs_of_nonneg hu.1]
    exact min_eq_right (by nlinarith [hu.2])
  change dist (0 : Metric.TruncatedReal) (s • x) < dist (0 : Metric.TruncatedReal) (t • x)
  rw [h_eval hs, h_eval ht]
  exact mul_lt_mul_of_pos_right hst hx_abs_pos

/-- `truncatedRealOpenUnitInterval` is not round in the induced metric of
`Metric.TruncatedReal`. -/
theorem not_isRoundMetricSpace_truncatedRealOpenUnitInterval :
    ¬ Metric.IsRoundMetricSpace truncatedRealOpenUnitInterval := by
  intro hR
  let c : truncatedRealOpenUnitInterval :=
    ⟨Metric.TruncatedReal.ofReal (-2⁻¹), mem_truncatedRealOpenUnitInterval_iff.mpr (by norm_num)⟩
  let q : truncatedRealOpenUnitInterval :=
    ⟨Metric.TruncatedReal.ofReal (3 / 4), mem_truncatedRealOpenUnitInterval_iff.mpr (by norm_num)⟩
  have hq_cl : q ∈ closure (Metric.ball c 1) := by
    rw [Metric.closure_ball_eq_closedBall c zero_lt_one, Metric.mem_closedBall]
    exact min_le_left _ _
  obtain ⟨u, hu_ball, hu_near⟩ := Metric.mem_closure_iff.mp hq_cl (1 / 4) (by norm_num)
  have hu_lt : |u.1.toReal - (-2⁻¹)| < 1 := by
    have hb : min 1 |u.1.toReal - (-2⁻¹)| < 1 := hu_ball
    exact not_le.mp fun h1 ↦ hb.not_ge (min_eq_left h1).ge
  have hu_half : u.1.toReal < 2⁻¹ := by rw [abs_lt] at hu_lt; linarith
  have hq_u : (1 / 4 : ℝ) ≤ |(3 / 4 : ℝ) - u.1.toReal| := by
    rw [abs_of_pos (by linarith)]; linarith
  exact (show min 1 |(3 / 4 : ℝ) - u.1.toReal| < 1 / 4 from hu_near).not_ge
    (le_min (by norm_num) hq_u)

/-- `truncatedRealOpenUnitInterval` is not sleek in the induced metric of
`Metric.TruncatedReal`. -/
theorem not_isSleekMetricSpace_truncatedRealOpenUnitInterval :
    ¬ Metric.IsSleekMetricSpace truncatedRealOpenUnitInterval := by
  intro hS
  let c : truncatedRealOpenUnitInterval :=
    ⟨Metric.TruncatedReal.ofReal (-2⁻¹), mem_truncatedRealOpenUnitInterval_iff.mpr (by norm_num)⟩
  let q : truncatedRealOpenUnitInterval :=
    ⟨Metric.TruncatedReal.ofReal (3 / 4), mem_truncatedRealOpenUnitInterval_iff.mpr (by norm_num)⟩
  have huniv : Metric.closedBall c 1 = univ :=
    eq_univ_of_forall fun u ↦ Metric.mem_closedBall.mpr (min_le_left _ _)
  have hq_int : q ∈ interior (Metric.closedBall c 1) := by
    rw [huniv, interior_univ]; exact mem_univ q
  rw [Metric.interior_closedBall_eq_ball c zero_lt_one, Metric.mem_ball] at hq_int
  change min 1 |(3 / 4 : ℝ) - (-2⁻¹)| < 1 at hq_int; norm_num at hq_int

/-- Sharpness witness for difference-set radial monotonicity in roundness: `(-1, 1)` inside
`Metric.TruncatedReal` satisfies all standing assumptions and radial monotonicity on $C \setminus
\{0\}$, yet is not round in the induced metric of `Metric.TruncatedReal`. -/
theorem counterexample_th4_fixed_metric :
    Nontrivial truncatedRealOpenUnitInterval ∧
      (∀ p : truncatedRealOpenUnitInterval,
        ¬ IsOpen ({p} : Set truncatedRealOpenUnitInterval)) ∧
      Convex ℝ truncatedRealOpenUnitInterval ∧
      (∀ x ∈ truncatedRealOpenUnitInterval, x ≠ 0 →
        StrictMonoOn (fun t : ℝ ↦ dist (0 : Metric.TruncatedReal) (t • x)) (Icc 0 1)) ∧
      ¬ Metric.IsRoundMetricSpace truncatedRealOpenUnitInterval :=
  ⟨nontrivial_truncatedRealOpenUnitInterval,
    not_isOpen_singleton_truncatedRealOpenUnitInterval,
    convex_truncatedRealOpenUnitInterval,
    strictMonoOn_truncatedRealOpenUnitInterval,
    not_isRoundMetricSpace_truncatedRealOpenUnitInterval⟩

/-! ### 4. Section 3 (First Half): Sleek Subsets of Normed and Linear Metric Spaces -/

/-- Every externally convex subset of a real normed vector space is sleek in the induced metric and
in the subspace topology. -/
theorem isSleek_externallyConvexSet_normed {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} (hC : Metric.IsExternallyConvexSet C) :
    Metric.IsSleekMetricSpace C ∧ TopologicalSpace.IsSleekSpace C := by
  have hS : Metric.IsSleekMetricSpace C := by
    refine Metric.isSleekMetricSpace_iff.mpr fun x r hr ↦
      Subset.antisymm (fun y hy ↦ ?_) Metric.ball_subset_interior_closedBall
    by_contra hy_nb
    have hy_cb : dist y x ≤ r := Metric.mem_closedBall.mp (interior_subset hy)
    have hy_ge : r ≤ dist y x := not_lt.mp (Metric.mem_ball.not.mp hy_nb)
    have hr_eq : ‖(x : X) - (y : X)‖ = r := by
      rw [← dist_eq_norm, dist_comm]; exact le_antisymm hy_cb hy_ge
    have hxy : (x : X) ≠ (y : X) := fun h ↦ hr.ne' (by simpa [h] using hr_eq.symm)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hε hr)
    let t : ℝ := 1 / ((n : ℝ) + 1)
    have ht_pos : 0 < t := by positivity
    let z_val : X := (1 + t) • (y : X) - t • (x : X)
    have hyz : (y : X) - z_val = t • ((x : X) - (y : X)) := by
      simp only [z_val, add_smul, one_smul, smul_sub]; abel
    have hxz : (x : X) - z_val = (1 + t) • ((x : X) - (y : X)) := by
      simp only [z_val, add_smul, one_smul, smul_sub]; abel
    have hsum : dist (x : X) (y : X) + dist (y : X) z_val = dist (x : X) z_val := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hyz, hxz, norm_smul, norm_smul,
        Real.norm_of_nonneg ht_pos.le, Real.norm_of_nonneg (by positivity)]; ring
    have hz_mem : z_val ∈ C := (Metric.isExternallyConvexSet_iff.mp hC).2 x.2 y.2 hxy hsum
    have hz_in_ball : (⟨z_val, hz_mem⟩ : C) ∈ Metric.ball y ε := by
      rw [Metric.mem_ball]; change dist z_val (y : X) < ε
      rw [dist_comm, dist_eq_norm, hyz, norm_smul, Real.norm_of_nonneg ht_pos.le, hr_eq]
      exact (lt_div_iff₀ hr).mp hn
    have hz_cb : dist (⟨z_val, hz_mem⟩ : C) x ≤ r := Metric.mem_closedBall.mp (hball hz_in_ball)
    have hz_gt : r < dist (⟨z_val, hz_mem⟩ : C) x := by
      change r < dist z_val (x : X)
      rw [dist_comm, dist_eq_norm, hxz, norm_smul, Real.norm_of_nonneg (by positivity), hr_eq]
      nlinarith
    exact hz_gt.not_ge hz_cb
  exact ⟨hS, inferInstance⟩

/-- Every real normed vector space is both a sleek metric space and a sleek topological space. -/
theorem isSleek_normedSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Metric.IsSleekMetricSpace X ∧ TopologicalSpace.IsSleekSpace X :=
  ⟨inferInstance, inferInstance⟩

/-- **Theorem `\label{STH3}` (repaired)**: in a translation-invariant real metric module $X$, if
$t \mapsto \mathrm{dist}(0, t \cdot x)$ is strictly increasing on $[0, 1]$ for every nonzero
$x \in C - C$ and $C$ satisfies the affine-extrapolation sequence condition, then the induced
metric on $C$ is sleek. -/
theorem isSleekMetricSpace_of_strictMonoOn_sub_and_extrapolation {X : Type*} [MetricSpace X]
    [AddCommGroup X] [Module ℝ X] [IsIsometricVAdd X X] {C : Set X}
    (hmono : ∀ x ∈ C - C, x ≠ 0 →
      StrictMonoOn (fun t : ℝ ↦ dist (0 : X) (t • x)) (Icc 0 1))
    (hextrap : ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      ∃ (z : ℕ → X) (t : ℕ → ℝ),
        (∀ n, z n ∈ C ∧ t n ∈ Ioo (0 : ℝ) 1 ∧ z n = (1 + t n) • y - t n • x) ∧
        Tendsto z atTop (nhds y)) :
    Metric.IsSleekMetricSpace C := by
  refine Metric.isSleekMetricSpace_iff.mpr fun x r hr ↦
    Subset.antisymm (fun y hy ↦ ?_) Metric.ball_subset_interior_closedBall
  by_contra hy_nb
  have hy_cb : dist y x ≤ r := Metric.mem_closedBall.mp (interior_subset hy)
  have hy_ge : r ≤ dist y x := not_lt.mp (Metric.mem_ball.not.mp hy_nb)
  have hr_eq : dist (x : X) (y : X) = r := by
    rw [dist_comm]; exact le_antisymm hy_cb hy_ge
  have hxy : (x : X) ≠ (y : X) := fun h ↦ hr.ne' (by simpa [h] using hr_eq.symm)
  obtain ⟨z, t, hzt, hz_tend⟩ := hextrap x.1 x.2 y.1 y.2 hxy
  have hz'_tend : Tendsto (fun n ↦ (⟨z n, (hzt n).1⟩ : C)) atTop (nhds y) :=
    tendsto_subtype_rng.mpr hz_tend
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hz'_tend.eventually (mem_interior_iff_mem_nhds.mp hy))
  have hzN_cb : dist (z N) (x : X) ≤ r := Metric.mem_closedBall.mp (hN N le_rfl)
  obtain ⟨hzN_mem, htN, hzN_eq⟩ := hzt N
  let w : X := (x : X) - z N
  have hw_eq : w = (1 + t N) • ((x : X) - (y : X)) := by
    simp only [w, hzN_eq, add_smul, one_smul, smul_sub]; abel
  have h1t_pos : 0 < 1 + t N := by linarith [htN.1]
  have hw_ne : w ≠ 0 := hw_eq ▸ smul_ne_zero h1t_pos.ne' (sub_ne_zero.mpr hxy)
  have hlt : dist (0 : X) ((1 + t N)⁻¹ • w) < dist (0 : X) ((1 : ℝ) • w) :=
    hmono w (sub_mem_sub x.2 hzN_mem) hw_ne
      ⟨inv_nonneg.mpr h1t_pos.le, inv_le_one_of_one_le₀ (by linarith [htN.1])⟩
      ⟨zero_le_one, le_rfl⟩ (inv_lt_one_of_one_lt₀ (by linarith [htN.1]))
  have h_inv_w : (1 + t N)⁻¹ • w = (x : X) - (y : X) := by
    rw [hw_eq, smul_smul, inv_mul_cancel₀ h1t_pos.ne', one_smul]
  rw [h_inv_w, ← Metric.dist_eq_dist_zero_sub, hr_eq, one_smul, ← Metric.dist_eq_dist_zero_sub,
    dist_comm (x : X) (z N)] at hlt
  exact hlt.not_ge hzN_cb

/-- **Theorem `\label{STH2}`**: in a strictly convex linear metric space $X$, if every pair of
distinct points $x, y \in C$ admits sequences $(z_n)$ in $C$ and $(t_n)$ in $(0, 1)$ with
$z_n = (1 + t_n) y - t_n x$ and $z_n \to y$, then the induced metric on $C$ is sleek. -/
theorem isSleekMetricSpace_of_extrapolation_strictlyConvex {X : Type*} [MetricSpace X]
    [AddCommGroup X] [Module ℝ X] [IsIsometricVAdd X X] [ContinuousSMul ℝ X]
    [Metric.IsStrictlyConvexLinearMetric X] {C : Set X}
    (hextrap : ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      ∃ (z : ℕ → X) (t : ℕ → ℝ),
        (∀ n, z n ∈ C ∧ t n ∈ Ioo (0 : ℝ) 1 ∧ z n = (1 + t n) • y - t n • x) ∧
        Tendsto z atTop (nhds y)) :
    Metric.IsSleekMetricSpace C :=
  isSleekMetricSpace_of_strictMonoOn_sub_and_extrapolation
    (fun _ _ hv ↦ (Metric.strictMonoOn_dist_zero_smul hv).mono Icc_subset_Ici_self) hextrap

/-- In a sleek strictly ball-convex linear metric space $X$, affine extrapolation on $C$ implies
that the induced metric on $C$ is sleek. -/
theorem isSleekMetricSpace_of_extrapolation_strictlyBallConvex {X : Type*} [MetricSpace X]
    [AddCommGroup X] [Module ℝ X] [IsIsometricVAdd X X] [ContinuousSMul ℝ X]
    [Metric.IsStrictlyBallConvexLinearMetric X] [Metric.IsSleekMetricSpace X] {C : Set X}
    (hextrap : ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      ∃ (z : ℕ → X) (t : ℕ → ℝ),
        (∀ n, z n ∈ C ∧ t n ∈ Ioo (0 : ℝ) 1 ∧ z n = (1 + t n) • y - t n • x) ∧
        Tendsto z atTop (nhds y)) :
    Metric.IsSleekMetricSpace C := by
  have _ : Metric.IsStrictlyConvexLinearMetric X :=
    Metric.isStrictlyConvexLinearMetric_of_isStrictlyBallConvex_of_isSleek
  exact isSleekMetricSpace_of_extrapolation_strictlyConvex hextrap

/-- Linear-subspace specialization of `\label{STH3}`: every linear subspace $S$ where
$t \mapsto \mathrm{dist}(0, t \cdot x)$ is strictly increasing on $[0, 1]$ at all nonzero $x \in S$
is sleek in the induced metric. -/
theorem isSleekMetricSpace_submodule_of_strictMonoOn {X : Type*} [MetricSpace X] [AddCommGroup X]
    [Module ℝ X] [IsIsometricVAdd X X] [ContinuousSMul ℝ X] (S : Submodule ℝ X)
    (hmono : ∀ x ∈ (S : Set X), x ≠ 0 →
      StrictMonoOn (fun t : ℝ ↦ dist (0 : X) (t • x)) (Icc 0 1)) :
    Metric.IsSleekMetricSpace S := by
  refine isSleekMetricSpace_of_strictMonoOn_sub_and_extrapolation (fun v hv hv0 ↦ ?_)
    fun _ hx _ hy hxy ↦ (hasAffineExtrapolation_submodule S) hx hy hxy
  rcases mem_sub.mp hv with ⟨a, ha, b, hb, rfl⟩
  exact hmono (a - b) (S.sub_mem ha hb) hv0

/-- Sharpness witness for difference-set radial monotonicity in `\label{STH3}`: `(-1, 1)` inside
`Metric.TruncatedReal` satisfies all standing assumptions, radial monotonicity on
$C \setminus \{0\}$, and affine extrapolation on $C$, yet is not sleek in the induced metric. -/
theorem counterexample_sth3 :
    Nontrivial truncatedRealOpenUnitInterval ∧
      (∀ p : truncatedRealOpenUnitInterval,
        ¬ IsOpen ({p} : Set truncatedRealOpenUnitInterval)) ∧
      (∀ x ∈ truncatedRealOpenUnitInterval, x ≠ 0 →
        StrictMonoOn (fun t : ℝ ↦ dist (0 : Metric.TruncatedReal) (t • x)) (Icc 0 1)) ∧
      (∀ x ∈ truncatedRealOpenUnitInterval, ∀ y ∈ truncatedRealOpenUnitInterval, x ≠ y →
        ∃ (z : ℕ → Metric.TruncatedReal) (t : ℕ → ℝ),
          (∀ n, z n ∈ truncatedRealOpenUnitInterval ∧ t n ∈ Ioo (0 : ℝ) 1 ∧
            z n = (1 + t n) • y - t n • x) ∧
          Tendsto z atTop (nhds y)) ∧
      ¬ Metric.IsSleekMetricSpace truncatedRealOpenUnitInterval :=
  ⟨nontrivial_truncatedRealOpenUnitInterval,
    not_isOpen_singleton_truncatedRealOpenUnitInterval,
    strictMonoOn_truncatedRealOpenUnitInterval,
    fun _ hx _ hy hxy ↦
      (hasAffineExtrapolation_iff.mp hasAffineExtrapolation_truncatedRealOpenUnitInterval)
        hx hy hxy,
    not_isSleekMetricSpace_truncatedRealOpenUnitInterval⟩

/-- If $t \mapsto \mathrm{dist}(0, t \cdot x)$ is strictly increasing on $[0, \infty)$ for all
nonzero $x \in X$, then $X$ and every linear subspace $S \subseteq X$ are both round and sleek in
the induced metric. -/
theorem isRound_and_isSleek_submodule_of_strictMonoOn_Ici {X : Type*} [MetricSpace X]
    [AddCommGroup X] [Module ℝ X] [IsIsometricVAdd X X] [ContinuousSMul ℝ X]
    (hmono : ∀ x : X, x ≠ 0 → StrictMonoOn (fun t : ℝ ↦ dist (0 : X) (t • x)) (Ici 0)) :
    Metric.IsRoundMetricSpace X ∧ Metric.IsSleekMetricSpace X ∧
      ∀ S : Submodule ℝ X, Metric.IsRoundMetricSpace S ∧ Metric.IsSleekMetricSpace S := by
  have hIcc : ∀ v : X, v ≠ 0 → StrictMonoOn (fun t : ℝ ↦ dist (0 : X) (t • v)) (Icc 0 1) :=
    fun v hv ↦ (hmono v hv).mono Icc_subset_Ici_self
  have hR_univ : Metric.IsRoundMetricSpace (univ : Set X) :=
    (isRound_convex_of_strictMonoOn_all hIcc convex_univ).1
  have hS_univ : Metric.IsSleekMetricSpace (univ : Set X) :=
    isSleekMetricSpace_of_strictMonoOn_sub_and_extrapolation (fun v _ hv ↦ hIcc v hv)
      fun _ hx _ hy hxy ↦ (hasAffineExtrapolation_univ (X := X)) hx hy hxy
  exact ⟨(Metric.isRoundMetricSpace_iff_of_isometryEquiv (univIsometryEquiv X)).mp hR_univ,
    (Metric.isSleekMetricSpace_iff_of_isometryEquiv (univIsometryEquiv X)).mp hS_univ,
    fun S ↦ ⟨(isRound_submodule_of_strictMonoOn S fun v _ hv ↦ hIcc v hv).1,
      isSleekMetricSpace_submodule_of_strictMonoOn S fun v _ hv ↦ hIcc v hv⟩⟩

end Papers.arxiv_2209_03101
