module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato, Enrico Le Donne,
   "Intrinsically Lipschitz sections and applications to metric groups", arXiv:2205.02086v2,
   https://arxiv.org/abs/2205.02086v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import Papers.arxiv_2205_02086.Defs

import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Equicontinuity and Ascoli–Arzelà Compactness of Intrinsically Lipschitz Sections

This module formalizes the Equicontinuity and Compactness Theorem from Section 1 (`\label{thm1}`)
and Section 3 (`\label{sec3}`) of Daniela Di Donato and Enrico Le Donne, *Intrinsically Lipschitz
sections and applications to metric groups* (`arXiv:2205.02086`, `2023_10_02-DD_LD.tex`).

For an open quotient map $\pi : X \to Y$ from a proper (boundedly compact) metric space $X$ to a
topological space $Y$, a constant $L \ge 1$, a compact set $K \subseteq X$, and a basepoint
$y_0 \in Y$, we study the family of intrinsically $L$-Lipschitz sections $\phi : Y \to X$ with
$\phi(y_0) \in K$ (which are automatically continuous by `IsIntrinsicallyLipschitz.continuous`).
Pointwise values are contained in compact closed balls, uniform openness of $\pi$ on compact
intersections with fibers yields global equicontinuity, and closedness combined with the
Arzelà–Ascoli theorem establishes compactness in both the compact-open topology on `C(Y, X)` and
the topology of uniform convergence on compact subsets `Y →ᵤ[{s | IsCompact s}] X`. Pushing
forward along continuous restriction to any compact $K' \subseteq Y$ gives equiboundedness,
equicontinuity, closedness, and compactness of the restricted family in `K' →ᵤ X`.

## Main declarations

- `sectionFamily`, `sectionFamily_def`, `mem_sectionFamily_iff`, `sectionFamily_mono`,
  `image_toUniformOnFunIsCompact_sectionFamily`: the family of continuous intrinsically
  `L`-Lipschitz sections sending `y₀` into `K`.
- `restrictedSectionFamily`, `restrictedSectionFamily_def`, `mem_restrictedSectionFamily_iff`,
  `mem_restrictedSectionFamily_iff_exists_section`: restrictions of `sectionFamily` to `K' ⊆ Y`
  equipped with the uniform-convergence topology `K' →ᵤ X`.
- `exists_isCompact_range_eval_sectionFamily`, `isCompact_closure_eval_sectionFamily`,
  `isBounded_eval_sectionFamily`: pointwise relative compactness and boundedness.
- `equicontinuous_sectionFamily`: global equicontinuity of `sectionFamily`.
- `isClosed_sectionFamily`: closedness of `sectionFamily` in the compact-open topology.
- `isCompact_sectionFamily`, `isCompact_sectionFamily_uniformOnFun`,
  `isCompact_setOf_isIntrinsicallyLipschitz_uniformOnFun`: Ascoli–Arzelà compactness in the
  compact-open topology and in the topology of uniform convergence on compact sets.
- `isCompact_restrictedSectionFamily`, `isCompact_iUnion_range_restrictedSectionFamily`,
  `isBounded_iUnion_range_restrictedSectionFamily`, `isBounded_eval_restrictedSectionFamily`,
  `equicontinuous_restrictedSectionFamily`, `isClosed_restrictedSectionFamily`,
  `restrictedSectionFamily_properties`: equiboundedness, equicontinuity, closedness, and
  compactness of the restricted family on any compact `K' ⊆ Y`.
- `equicontinuity_and_compactness_thm`: combined Equicontinuity and Compactness Theorem.

## Source correspondence

In `2023_10_02-DD_LD.tex` (`arXiv:2205.02086`):
- `\label{set1}`, `\label{set1'}`: `sectionFamily`, `image_toUniformOnFunIsCompact_sectionFamily`.
- `\label{set2}`, `\label{set2'}`: `restrictedSectionFamily`.
- `\label{sec3}` part `(i)(a)` (`\label{set3}`): `exists_isCompact_range_eval_sectionFamily`,
  `isCompact_closure_eval_sectionFamily`, `isBounded_eval_sectionFamily`,
  `isBounded_iUnion_range_restrictedSectionFamily`, `isBounded_eval_restrictedSectionFamily`.
- `\label{sec3}` part `(i)(b)` (`\eqref{puntob}`): `equicontinuous_sectionFamily`,
  `equicontinuous_restrictedSectionFamily`.
- `\label{sec3}` part `(i)(c)`: `isClosed_sectionFamily`, `isClosed_restrictedSectionFamily`.
- `\label{thm1}` part `(ii)` / `\label{sec3}` Compactness Theorem `(i)`:
  `restrictedSectionFamily_properties`.
- `\label{thm1}` part `(iii)` / `\label{sec3}` Compactness Theorem `(ii)`:
  `isCompact_sectionFamily`, `isCompact_sectionFamily_uniformOnFun`,
  `isCompact_setOf_isIntrinsicallyLipschitz_uniformOnFun`.
- `\label{thm1}`: `equicontinuity_and_compactness_thm`.
-/

public section

namespace Papers.arxiv_2205_02086

open Filter Function Metric Set Topology
open scoped UniformConvergence

/-! ### Families of Intrinsically Lipschitz Sections -/

section Families

variable {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]

/-- The set of continuous intrinsically `L`-Lipschitz sections `φ : C(Y, X)` of `π : X → Y`
sending a basepoint `y₀ : Y` into a subset `K : Set X`. -/
def sectionFamily (π : X → Y) (L : ℝ) (K : Set X) (y₀ : Y) : Set C(Y, X) :=
  {φ : C(Y, X) | IsIntrinsicallyLipschitz π φ L ∧ φ y₀ ∈ K}

/-- Definitional unfolding of `sectionFamily`. -/
theorem sectionFamily_def (π : X → Y) (L : ℝ) (K : Set X) (y₀ : Y) :
    sectionFamily π L K y₀ = {φ : C(Y, X) | IsIntrinsicallyLipschitz π φ L ∧ φ y₀ ∈ K} := by
  rw [sectionFamily]

/-- Membership characterization for `sectionFamily`. -/
@[simp, grind =]
theorem mem_sectionFamily_iff {π : X → Y} {L : ℝ} {K : Set X} {y₀ : Y} {φ : C(Y, X)} :
    φ ∈ sectionFamily π L K y₀ ↔ IsIntrinsicallyLipschitz π φ L ∧ φ y₀ ∈ K := by
  rw [sectionFamily_def]
  rfl

/-- `sectionFamily` is monotone in both the Lipschitz constant `L` and the basepoint set `K`. -/
theorem sectionFamily_mono {π : X → Y} {L₁ L₂ : ℝ} {K₁ K₂ : Set X} {y₀ : Y}
    (hL : L₁ ≤ L₂) (hK : K₁ ⊆ K₂) :
    sectionFamily π L₁ K₁ y₀ ⊆ sectionFamily π L₂ K₂ y₀ := by
  intro φ hφ
  rw [mem_sectionFamily_iff] at hφ ⊢
  exact ⟨hφ.1.mono hL, hK hφ.2⟩

/-- When `L < 1`, `sectionFamily π L K y₀` is empty. -/
theorem sectionFamily_eq_empty_of_lt_one {π : X → Y} {L : ℝ} {K : Set X} {y₀ : Y}
    (hL : L < 1) : sectionFamily π L K y₀ = ∅ := by
  ext φ
  simp only [mem_sectionFamily_iff, mem_empty_iff_false, iff_false, not_and]
  intro hφ
  exact (hL.not_ge hφ.one_le).elim

/-- The image of `sectionFamily π L K y₀` under the embedding into
`Y →ᵤ[{s : Set Y | IsCompact s}] X` coincides with the set of all (not a priori continuous)
intrinsically `L`-Lipschitz sections of an open quotient map `π` mapping `y₀` into `K`. -/
theorem image_toUniformOnFunIsCompact_sectionFamily {π : X → Y} (hπ : IsOpenQuotientMap π)
    (L : ℝ) (K : Set X) (y₀ : Y) :
    ContinuousMap.toUniformOnFunIsCompact '' sectionFamily π L K y₀ =
      {f : Y →ᵤ[{s : Set Y | IsCompact s}] X |
        IsIntrinsicallyLipschitz π (UniformOnFun.toFun {s : Set Y | IsCompact s} f) L ∧
          UniformOnFun.toFun {s : Set Y | IsCompact s} f y₀ ∈ K} := by
  ext f
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    rw [mem_sectionFamily_iff] at hφ
    simpa only [mem_ofPred_eq, ContinuousMap.toUniformOnFun_toFun] using hφ
  · rintro ⟨hφ, hφK⟩
    refine ⟨⟨UniformOnFun.toFun {s : Set Y | IsCompact s} f, hφ.continuous hπ⟩,
      mem_sectionFamily_iff.mpr ⟨hφ, hφK⟩, ?_⟩
    exact UniformOnFun.ofFun_toFun f

/-- The family of restrictions to `K' : Set Y` of sections in `sectionFamily π L K y₀`, viewed
in `K' →ᵤ X` with the uniform-convergence topology. -/
def restrictedSectionFamily (π : X → Y) (L : ℝ) (K : Set X) (y₀ : Y) (K' : Set Y) :
    Set (K' →ᵤ X) :=
  (fun φ : C(Y, X) ↦ UniformFun.ofFun (fun y : K' ↦ φ y.1)) '' sectionFamily π L K y₀

/-- Definitional unfolding of `restrictedSectionFamily`. -/
theorem restrictedSectionFamily_def (π : X → Y) (L : ℝ) (K : Set X) (y₀ : Y) (K' : Set Y) :
    restrictedSectionFamily π L K y₀ K' =
      (fun φ : C(Y, X) ↦ UniformFun.ofFun (fun y : K' ↦ φ y.1)) '' sectionFamily π L K y₀ := by
  rw [restrictedSectionFamily]

/-- Membership characterization for `restrictedSectionFamily`. -/
@[simp, grind =]
theorem mem_restrictedSectionFamily_iff {π : X → Y} {L : ℝ} {K : Set X} {y₀ : Y} {K' : Set Y}
    {f : K' →ᵤ X} :
    f ∈ restrictedSectionFamily π L K y₀ K' ↔
      ∃ φ ∈ sectionFamily π L K y₀, UniformFun.ofFun (fun y : K' ↦ φ y.1) = f := by
  rw [restrictedSectionFamily_def]
  rfl

/-- Membership in `restrictedSectionFamily` for an open quotient map `π` in terms of arbitrary
(not a priori continuous) intrinsically `L`-Lipschitz sections `φ : Y → X`. -/
theorem mem_restrictedSectionFamily_iff_exists_section {π : X → Y} (hπ : IsOpenQuotientMap π)
    {L : ℝ} {K : Set X} {y₀ : Y} {K' : Set Y} {f : K' →ᵤ X} :
    f ∈ restrictedSectionFamily π L K y₀ K' ↔
      ∃ φ : Y → X, IsIntrinsicallyLipschitz π φ L ∧ φ y₀ ∈ K ∧
        UniformFun.ofFun (fun y : K' ↦ φ y.1) = f := by
  rw [mem_restrictedSectionFamily_iff]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    rw [mem_sectionFamily_iff] at hφ
    exact ⟨φ, hφ.1, hφ.2, rfl⟩
  · rintro ⟨φ, hφ, hφK, rfl⟩
    exact ⟨⟨φ, hφ.continuous hπ⟩, mem_sectionFamily_iff.mpr ⟨hφ, hφK⟩, rfl⟩

end Families

/-! ### Pointwise Relative Compactness and Global Equicontinuity -/

section PointwiseAndEquicontinuity

/-- Pointwise values of `sectionFamily π L K y₀` at any `y : Y` lie inside a single compact
subset `K_y : Set X` when `X` is a proper metric space and `K` is compact. -/
theorem exists_isCompact_range_eval_sectionFamily
    {X Y : Type*} [MetricSpace X] [ProperSpace X] [TopologicalSpace Y]
    (π : X → Y) {L : ℝ} (hL : 1 ≤ L) {K : Set X} (hK : IsCompact K) (y₀ y : Y) :
    ∃ K_y : Set X, IsCompact K_y ∧ ∀ φ ∈ sectionFamily π L K y₀, φ y ∈ K_y := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨∅, isCompact_empty, fun φ hφ ↦ ?_⟩
    exact (mem_sectionFamily_iff.mp hφ).2
  · obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall x₀
    obtain ⟨x_m, _, hmax⟩ :=
      hK.exists_isMaxOn ⟨x₀, hx₀⟩ (Metric.continuous_infDist_pt (s := π ⁻¹' {y})).continuousOn
    refine ⟨Metric.closedBall x₀ (R + L * infDist x_m (π ⁻¹' {y})), isCompact_closedBall x₀ _,
      fun φ hφ ↦ ?_⟩
    rw [mem_sectionFamily_iff] at hφ
    rw [Metric.mem_closedBall, dist_comm]
    have hφy₀_dist : dist x₀ (φ y₀) ≤ R := by
      have hmem := hKR hφ.2
      rwa [Metric.mem_closedBall, dist_comm] at hmem
    have hinf_le : infDist (φ y₀) (π ⁻¹' {y}) ≤ infDist x_m (π ⁻¹' {y}) := hmax hφ.2
    calc
      dist x₀ (φ y) ≤ dist x₀ (φ y₀) + dist (φ y₀) (φ y) := dist_triangle x₀ (φ y₀) (φ y)
      _ ≤ R + L * infDist (φ y₀) (π ⁻¹' {y}) :=
        add_le_add hφy₀_dist (hφ.1.dist_le_mul_infDist y₀ y)
      _ ≤ R + L * infDist x_m (π ⁻¹' {y}) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hinf_le (zero_le_one.trans hL))

/-- For every `y : Y`, the pointwise evaluation set `{φ y | φ ∈ sectionFamily π L K y₀}` is
relatively compact in `X`. -/
theorem isCompact_closure_eval_sectionFamily
    {X Y : Type*} [MetricSpace X] [ProperSpace X] [TopologicalSpace Y]
    (π : X → Y) {L : ℝ} (hL : 1 ≤ L) {K : Set X} (hK : IsCompact K) (y₀ y : Y) :
    IsCompact (closure ((fun φ : C(Y, X) ↦ φ y) '' sectionFamily π L K y₀)) := by
  obtain ⟨K_y, hKy, hmem⟩ := exists_isCompact_range_eval_sectionFamily π hL hK y₀ y
  refine hKy.of_isClosed_subset isClosed_closure (closure_minimal ?_ hKy.isClosed)
  rintro _ ⟨φ, hφ, rfl⟩
  exact hmem φ hφ

/-- For every `y : Y`, the pointwise evaluation set `{φ y | φ ∈ sectionFamily π L K y₀}` is
bounded in `X`. -/
theorem isBounded_eval_sectionFamily
    {X Y : Type*} [MetricSpace X] [ProperSpace X] [TopologicalSpace Y]
    (π : X → Y) {L : ℝ} (hL : 1 ≤ L) {K : Set X} (hK : IsCompact K) (y₀ y : Y) :
    Bornology.IsBounded ((fun φ : C(Y, X) ↦ φ y) '' sectionFamily π L K y₀) :=
  (isCompact_closure_eval_sectionFamily π hL hK y₀ y).isBounded.subset subset_closure

/-- Global equicontinuity of `sectionFamily π L K y₀` when `π : X → Y` is an open quotient map
from a proper metric space `X`. -/
theorem equicontinuous_sectionFamily
    {X Y : Type*} [MetricSpace X] [ProperSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : IsOpenQuotientMap π) {L : ℝ} (hL : 1 ≤ L)
    {K : Set X} (hK : IsCompact K) (y₀ : Y) :
    Equicontinuous (fun φ : sectionFamily π L K y₀ ↦ (φ.1 : Y → X)) := by
  intro y
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨K_y, hKy, hmem⟩ := exists_isCompact_range_eval_sectionFamily π hL hK y₀ y
  obtain ⟨U, hU_nhds, hU_sub⟩ := uniformOpen_on_inter hπ.isOpenMap hKy y (div_pos hε hL_pos)
  filter_upwards [hU_nhds] with y' hy' φ
  have hφ := mem_sectionFamily_iff.mp φ.2
  have hφy_mem : φ.1 y ∈ K_y ∩ π ⁻¹' {y} := ⟨hmem φ.1 φ.2, hφ.1.leftInverse y⟩
  obtain ⟨x', hx'_ball, hx'_eq⟩ := hU_sub (φ.1 y) hφy_mem hy'
  rw [Metric.mem_ball, dist_comm] at hx'_ball
  calc
    dist (φ.1 y) (φ.1 y') = dist (φ.1 y) (φ.1 (π x')) := by rw [hx'_eq]
    _ ≤ L * dist (φ.1 y) x' := hφ.1.dist_le_mul_dist y x'
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hx'_ball hL_pos
    _ = ε := mul_div_cancel₀ ε hL_pos.ne'

end PointwiseAndEquicontinuity

/-! ### Closedness and Compactness in `C(Y, X)` and `UniformOnFun` -/

section GlobalCompactness

/-- `sectionFamily π L K y₀` is closed in `C(Y, X)` (with the compact-open topology) whenever
`π : X → Y` is an open quotient map from a metric space `X` and `K : Set X` is compact. -/
theorem isClosed_sectionFamily
    {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : IsOpenQuotientMap π) {L : ℝ} {K : Set X} (hK : IsCompact K) (y₀ : Y) :
    IsClosed (sectionFamily π L K y₀) := by
  rcases (sectionFamily π L K y₀).eq_empty_or_nonempty with hemp | ⟨φ₀, hφ₀⟩
  · rw [hemp]
    exact isClosed_empty
  · have hφ₀' := mem_sectionFamily_iff.mp hφ₀
    have : T2Space Y := hφ₀'.1.t2Space_codomain hπ
    have hL : 1 ≤ L := hφ₀'.1.one_le
    have hset : sectionFamily π L K y₀ =
        (⋂ y : Y, {φ : C(Y, X) | π (φ y) = y}) ∩
        (⋂ y₁ : Y, ⋂ y₂ : Y,
          {φ : C(Y, X) | dist (φ y₁) (φ y₂) ≤ L * infDist (φ y₁) (π ⁻¹' {y₂})}) ∩
        {φ : C(Y, X) | φ y₀ ∈ K} := by
      ext φ
      simp only [mem_sectionFamily_iff, isIntrinsicallyLipschitz_iff, Function.LeftInverse,
        mem_inter_iff, mem_iInter, mem_ofPred_eq, hL, true_and, and_assoc]
    rw [hset]
    refine ((isClosed_iInter fun y ↦ ?_).inter
      (isClosed_iInter fun y₁ ↦ isClosed_iInter fun y₂ ↦ ?_)).inter ?_
    · exact isClosed_eq (hπ.continuous.comp (continuous_eval_const y)) continuous_const
    · exact isClosed_le ((continuous_eval_const y₁).dist (continuous_eval_const y₂))
        (continuous_const.mul
          ((Metric.continuous_infDist_pt (s := π ⁻¹' {y₂})).comp (continuous_eval_const y₁)))
    · exact hK.isClosed.preimage (continuous_eval_const y₀)

/-- Ascoli–Arzelà compactness of `sectionFamily π L K y₀` in `C(Y, X)` equipped with the
compact-open topology. -/
theorem isCompact_sectionFamily
    {X Y : Type*} [MetricSpace X] [ProperSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : IsOpenQuotientMap π) {L : ℝ} (hL : 1 ≤ L)
    {K : Set X} (hK : IsCompact K) (y₀ : Y) :
    IsCompact (sectionFamily π L K y₀) := by
  have hcl : IsCompact (closure (Set.range (Subtype.val : sectionFamily π L K y₀ → C(Y, X)))) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous
      (equicontinuous_sectionFamily hπ hL hK y₀)
      fun y ↦ by
        obtain ⟨K_y, hKy, hmem⟩ := exists_isCompact_range_eval_sectionFamily π hL hK y₀ y
        exact ⟨K_y, hKy, fun φ ↦ hmem φ.1 φ.2⟩
  simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq,
    (isClosed_sectionFamily hπ hK y₀).closure_eq] using hcl

/-- Ascoli–Arzelà compactness of `sectionFamily π L K y₀` in the topology of uniform convergence
on compact subsets `Y →ᵤ[{s : Set Y | IsCompact s}] X`. -/
theorem isCompact_sectionFamily_uniformOnFun
    {X Y : Type*} [MetricSpace X] [ProperSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : IsOpenQuotientMap π) {L : ℝ} (hL : 1 ≤ L)
    {K : Set X} (hK : IsCompact K) (y₀ : Y) :
    IsCompact (ContinuousMap.toUniformOnFunIsCompact '' sectionFamily π L K y₀) :=
  (isCompact_sectionFamily hπ hL hK y₀).image
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.uniformContinuous.continuous

/-- Unbundled Ascoli–Arzelà compactness in `Y →ᵤ[{s : Set Y | IsCompact s}] X`: the set of all
intrinsically `L`-Lipschitz sections `φ : Y → X` with `φ y₀ ∈ K` is compact in the topology of
uniform convergence on compact subsets. -/
theorem isCompact_setOf_isIntrinsicallyLipschitz_uniformOnFun
    {X Y : Type*} [MetricSpace X] [ProperSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : IsOpenQuotientMap π) {L : ℝ} (hL : 1 ≤ L)
    {K : Set X} (hK : IsCompact K) (y₀ : Y) :
    IsCompact {f : Y →ᵤ[{s : Set Y | IsCompact s}] X |
      IsIntrinsicallyLipschitz π (UniformOnFun.toFun {s : Set Y | IsCompact s} f) L ∧
        UniformOnFun.toFun {s : Set Y | IsCompact s} f y₀ ∈ K} := by
  rw [← image_toUniformOnFunIsCompact_sectionFamily hπ L K y₀]
  exact isCompact_sectionFamily_uniformOnFun hπ hL hK y₀

end GlobalCompactness

/-! ### Properties of Restricted Families on Compact Subsets -/

section RestrictedCompactness

private lemma continuous_restrictToUniformFun {X Y : Type*} [PseudoMetricSpace X]
    [TopologicalSpace Y] {K' : Set Y} (hK' : IsCompact K') :
    Continuous (fun φ : C(Y, X) ↦ UniformFun.ofFun (fun y : K' ↦ φ y.1)) :=
  ((UniformOnFun.uniformContinuous_restrict (α := Y) (β := X)
      (𝔖 := {s : Set Y | IsCompact s}) (s := K') hK').comp
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.uniformContinuous).continuous

private lemma continuousAt_uniformFun_eval {X Y : Type*} [UniformSpace X] [TopologicalSpace Y]
    {f : Y →ᵤ X} (hf : Continuous (UniformFun.toFun f)) (y : Y) :
    ContinuousAt (fun p : (Y →ᵤ X) × Y ↦ UniformFun.toFun p.1 p.2) (f, y) :=
  (UniformFun.tendsto_iff_tendstoUniformly.mp continuous_fst.continuousAt).tendsto_comp
    hf.continuousAt continuous_snd.continuousAt

/-- For any compact `K' : Set Y`, the restricted family `restrictedSectionFamily π L K y₀ K'` is
compact in the uniform-convergence topology `K' →ᵤ X`. -/
theorem isCompact_restrictedSectionFamily
    {X Y : Type*} [MetricSpace X] [ProperSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : IsOpenQuotientMap π) {L : ℝ} (hL : 1 ≤ L)
    {K : Set X} (hK : IsCompact K) (y₀ : Y) {K' : Set Y} (hK' : IsCompact K') :
    IsCompact (restrictedSectionFamily π L K y₀ K') :=
  (isCompact_sectionFamily hπ hL hK y₀).image (continuous_restrictToUniformFun hK')

/-- For any compact `K' : Set Y`, the union of images of all functions in
`restrictedSectionFamily π L K y₀ K'` is compact in `X`. -/
theorem isCompact_iUnion_range_restrictedSectionFamily
    {X Y : Type*} [MetricSpace X] [ProperSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : IsOpenQuotientMap π) {L : ℝ} (hL : 1 ≤ L)
    {K : Set X} (hK : IsCompact K) (y₀ : Y) {K' : Set Y} (hK' : IsCompact K') :
    IsCompact (⋃ f ∈ restrictedSectionFamily π L K y₀ K', Set.range (UniformFun.toFun f)) := by
  have : CompactSpace K' := isCompact_iff_compactSpace.mp hK'
  have hprod : IsCompact (restrictedSectionFamily π L K y₀ K' ×ˢ (Set.univ : Set K')) :=
    (isCompact_restrictedSectionFamily hπ hL hK y₀ hK').prod isCompact_univ
  have hcont : ContinuousOn (fun p : (K' →ᵤ X) × K' ↦ UniformFun.toFun p.1 p.2)
      (restrictedSectionFamily π L K y₀ K' ×ˢ Set.univ) := by
    intro p hp
    obtain ⟨φ, -, hφ_eq⟩ := mem_restrictedSectionFamily_iff.mp hp.1
    have hf_cont : Continuous (UniformFun.toFun p.1) := by
      rw [← hφ_eq]
      exact φ.continuous.comp continuous_subtype_val
    exact (continuousAt_uniformFun_eval hf_cont p.2).continuousWithinAt
  have himg : (fun p : (K' →ᵤ X) × K' ↦ UniformFun.toFun p.1 p.2) ''
      (restrictedSectionFamily π L K y₀ K' ×ˢ Set.univ) =
      ⋃ f ∈ restrictedSectionFamily π L K y₀ K', Set.range (UniformFun.toFun f) := by
    ext x
    simp
  rw [← himg]
  exact hprod.image_of_continuousOn hcont

/-- Uniform equiboundedness of `restrictedSectionFamily π L K y₀ K'` on any compact `K' : Set Y`:
the union of the ranges of all restricted sections is bounded in `X`. -/
theorem isBounded_iUnion_range_restrictedSectionFamily
    {X Y : Type*} [MetricSpace X] [ProperSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : IsOpenQuotientMap π) {L : ℝ} (hL : 1 ≤ L)
    {K : Set X} (hK : IsCompact K) (y₀ : Y) {K' : Set Y} (hK' : IsCompact K') :
    Bornology.IsBounded
      (⋃ f ∈ restrictedSectionFamily π L K y₀ K', Set.range (UniformFun.toFun f)) :=
  (isCompact_iUnion_range_restrictedSectionFamily hπ hL hK y₀ hK').isBounded

/-- Pointwise boundedness of `restrictedSectionFamily π L K y₀ K'` at every point `y : K'`. -/
theorem isBounded_eval_restrictedSectionFamily
    {X Y : Type*} [MetricSpace X] [ProperSpace X] [TopologicalSpace Y]
    (π : X → Y) {L : ℝ} (hL : 1 ≤ L) {K : Set X} (hK : IsCompact K) (y₀ : Y) (K' : Set Y)
    (y : K') :
    Bornology.IsBounded
      ((fun f : K' →ᵤ X ↦ UniformFun.toFun f y) '' restrictedSectionFamily π L K y₀ K') := by
  refine (isBounded_eval_sectionFamily π hL hK y₀ y.1).subset ?_
  rintro x ⟨f, hf, rfl⟩
  obtain ⟨φ, hφ, rfl⟩ := mem_restrictedSectionFamily_iff.mp hf
  exact ⟨φ, hφ, rfl⟩

/-- Equicontinuity of `restrictedSectionFamily π L K y₀ K'` on any subset `K' : Set Y`. -/
theorem equicontinuous_restrictedSectionFamily
    {X Y : Type*} [MetricSpace X] [ProperSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : IsOpenQuotientMap π) {L : ℝ} (hL : 1 ≤ L)
    {K : Set X} (hK : IsCompact K) (y₀ : Y) (K' : Set Y) :
    Equicontinuous (fun f : restrictedSectionFamily π L K y₀ K' ↦ UniformFun.toFun f.1) := by
  have hequi := equicontinuous_sectionFamily hπ hL hK y₀
  intro y
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have hEv := (Metric.equicontinuousAt_iff_right.mp (hequi y.1)) ε hε
  have hEv' : ∀ᶠ y' : K' in 𝓝 y, ∀ φ : sectionFamily π L K y₀,
      dist (φ.1 y.1) (φ.1 y'.1) < ε :=
    continuous_subtype_val.continuousAt.eventually hEv
  filter_upwards [hEv'] with y' hy' f
  obtain ⟨φ, hφ, hφ_eq⟩ := mem_restrictedSectionFamily_iff.mp f.2
  have hfun : UniformFun.toFun f.1 = fun z : K' ↦ φ z.1 := by
    rw [← hφ_eq]
    rfl
  rw [hfun]
  exact hy' ⟨φ, hφ⟩

/-- Closedness of `restrictedSectionFamily π L K y₀ K'` in the uniform-convergence topology
`K' →ᵤ X` for any compact `K' : Set Y`. -/
theorem isClosed_restrictedSectionFamily
    {X Y : Type*} [MetricSpace X] [ProperSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : IsOpenQuotientMap π) {L : ℝ} (hL : 1 ≤ L)
    {K : Set X} (hK : IsCompact K) (y₀ : Y) {K' : Set Y} (hK' : IsCompact K') :
    IsClosed (restrictedSectionFamily π L K y₀ K') := by
  have : T2Space (K' →ᵤ X) :=
    T2Space.of_injective_continuous UniformFun.ofFun.symm.injective
      UniformFun.uniformContinuous_toFun.continuous
  exact (isCompact_restrictedSectionFamily hπ hL hK y₀ hK').isClosed

/-- For any compact `K' : Set Y`, `L ≥ 1`, compact `K : Set X`, and `y₀ : Y`, the restricted
family `restrictedSectionFamily π L K y₀ K'` is equibounded, equicontinuous, and closed in the
uniform-convergence topology `K' →ᵤ X`. -/
theorem restrictedSectionFamily_properties
    {X Y : Type*} [MetricSpace X] [ProperSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : IsOpenQuotientMap π) {L : ℝ} (hL : 1 ≤ L)
    {K : Set X} (hK : IsCompact K) (y₀ : Y) {K' : Set Y} (hK' : IsCompact K') :
    Bornology.IsBounded
        (⋃ f ∈ restrictedSectionFamily π L K y₀ K', Set.range (UniformFun.toFun f)) ∧
      Equicontinuous (fun f : restrictedSectionFamily π L K y₀ K' ↦ UniformFun.toFun f.1) ∧
      IsClosed (restrictedSectionFamily π L K y₀ K') :=
  ⟨isBounded_iUnion_range_restrictedSectionFamily hπ hL hK y₀ hK',
    equicontinuous_restrictedSectionFamily hπ hL hK y₀ K',
    isClosed_restrictedSectionFamily hπ hL hK y₀ hK'⟩

end RestrictedCompactness

/-! ### Combined Equicontinuity and Compactness Theorem -/

section MainTheorem

/-- The Equicontinuity and Compactness Theorem for an open quotient map `π : X → Y` from a proper
metric space `X` to a topological space `Y`:
1. Every intrinsically Lipschitz section of `π` is continuous.
2. For all compact `K' : Set Y`, `L ≥ 1`, compact `K : Set X`, and `y₀ : Y`, the restricted family
   `restrictedSectionFamily π L K y₀ K'` is equibounded, equicontinuous, and closed in the
   uniform-convergence topology `K' →ᵤ X`.
3. For all `L ≥ 1`, compact `K : Set X`, and `y₀ : Y`, the family of intrinsically `L`-Lipschitz
   sections sending `y₀` into `K` is compact in the topology of uniform convergence on compact
   subsets `Y →ᵤ[{s : Set Y | IsCompact s}] X`. -/
theorem equicontinuity_and_compactness_thm
    {X Y : Type*} [MetricSpace X] [ProperSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : IsOpenQuotientMap π) :
    (∀ (φ : Y → X) (L : ℝ), IsIntrinsicallyLipschitz π φ L → Continuous φ) ∧
      (∀ (K' : Set Y), IsCompact K' → ∀ (L : ℝ), 1 ≤ L → ∀ (K : Set X), IsCompact K →
        ∀ (y₀ : Y),
          Bornology.IsBounded
              (⋃ f ∈ restrictedSectionFamily π L K y₀ K', Set.range (UniformFun.toFun f)) ∧
            Equicontinuous
              (fun f : restrictedSectionFamily π L K y₀ K' ↦ UniformFun.toFun f.1) ∧
            IsClosed (restrictedSectionFamily π L K y₀ K')) ∧
      (∀ (L : ℝ), 1 ≤ L → ∀ (K : Set X), IsCompact K → ∀ (y₀ : Y),
        IsCompact (ContinuousMap.toUniformOnFunIsCompact '' sectionFamily π L K y₀)) :=
  ⟨fun _ _ hφ ↦ hφ.continuous hπ,
    fun _ hK' _ hL _ hK y₀ ↦ restrictedSectionFamily_properties hπ hL hK y₀ hK',
    fun _ hL _ hK y₀ ↦ isCompact_sectionFamily_uniformOnFun hπ hL hK y₀⟩

end MainTheorem

end Papers.arxiv_2205_02086
