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

public import PaperLib.Topology.MetricSpace.LipschitzQuotient
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Maps.OpenQuotient

/-!
# Intrinsically Lipschitz Sections: Core Definitions, Cones, and Continuity

This module formalizes the core definitions and foundational properties from Sections 1, 2.1–2.2,
and 2.4 of Daniela Di Donato and Enrico Le Donne, *Intrinsically Lipschitz sections and
applications to metric groups* (`arXiv:2205.02086`, `2023_10_02-DD_LD.tex`).

An *intrinsically $L$-Lipschitz section* of a map $\pi : X \to Y$ from a metric space $X$ to a
topological space $Y$ is a section $\phi : Y \to X$ ($\pi \circ \phi = \mathrm{id}_Y$) with
constant $L \ge 1$ satisfying
$$
  d\bigl(\phi(y_1), \phi(y_2)\bigr) \le L \, d\bigl(\phi(y_1), \pi^{-1}(y_2)\bigr)
  \qquad \forall y_1, y_2 \in Y.
$$

## Main declarations

- `uniformOpen_on_inter`: uniform openness of an open map on `K ∩ π ⁻¹' {y}` for compact `K`.
- `IsFiberSection`, `IsIntrinsicallyLipschitzWith`, `IsIntrinsicallyLipschitz`,
  `isIntrinsicallyLipschitz_def`, `isIntrinsicallyLipschitz_iff_isIntrinsicallyLipschitzWith`,
  `isIntrinsicallyLipschitz_coe_iff_isIntrinsicallyLipschitzWith`,
  `isIntrinsicallyLipschitz_iff`, `isIntrinsicallyLipschitz_iff_mem_range`, and
  projection/monotonicity/injectivity lemmas.
- `intrinsicCone`, `intrinsicCone_def`, `mem_intrinsicCone_iff`, and
  `isIntrinsicallyLipschitz_iff_disjoint_intrinsicCone`: intrinsic cone characterization.
- `exists_isIntrinsicallyLipschitz_iff_exists_biLipschitzWith` and
  `exists_isIntrinsicallyLipschitz_iff_exists_biLipschitzWith_of_replaceTopology`:
  equivalence with bi-Lipschitz embeddings when $\pi$ is a Lipschitz quotient.
- `IsIntrinsicallyLipschitz.continuous_of_isOpenMap`, `IsIntrinsicallyLipschitz.continuous`,
  `IsIntrinsicallyLipschitz.t2Space_codomain`, and `IsIntrinsicallyLipschitz.isClosed_range`:
  continuity, Hausdorff codomain, and closed graph property when $\pi$ is an open quotient map.

## Source correspondence

In `2023_10_02-DD_LD.tex` (`arXiv:2205.02086`):
- `\label{def_ILS}`, `\label{Intrinsic Lipschitz section}`: `IsIntrinsicallyLipschitz`,
  `isIntrinsicallyLipschitz_iff_mem_range`.
- `\label{remnewok}`: `uniformOpen_on_inter`.
- `\label{propo_ovvia}`: `intrinsicCone`, `isIntrinsicallyLipschitz_iff_disjoint_intrinsicCone`.
- `\label{tivial_Lip_quo}`: `exists_isIntrinsicallyLipschitz_iff_exists_biLipschitzWith`,
  `exists_isIntrinsicallyLipschitz_iff_exists_biLipschitzWith_of_replaceTopology`.
- `\label{thm1}` part `(i)` / `\label{sec_cont}`: `IsIntrinsicallyLipschitz.continuous`,
  `IsIntrinsicallyLipschitz.t2Space_codomain`, `IsIntrinsicallyLipschitz.isClosed_range`.
-/

@[expose] public section

namespace Papers.arxiv_2205_02086

open Filter Function Metric Set Topology
open scoped ENNReal NNReal

/-! ### Uniform Openness on Compact Intersections -/

section UniformOpen

/-- An open map `π : X → Y` from a pseudometric space to a topological space is uniformly open on
`K ∩ π ⁻¹' {y}` for every compact `K : Set X` and `y : Y`: for every `ε > 0`, there is a
neighborhood `U ∈ 𝓝 y` contained in `π '' Metric.ball x ε` for all `x ∈ K ∩ π ⁻¹' {y}`. When
`K ∩ π ⁻¹' {y}` is empty, `U = Set.univ` witnesses this vacuously. -/
theorem uniformOpen_on_inter {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : IsOpenMap π) {K : Set X} (hK : IsCompact K) (y : Y) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ U ∈ 𝓝 y, ∀ x ∈ K ∩ π ⁻¹' {y}, U ⊆ π '' Metric.ball x ε := by
  have htb : TotallyBounded (K ∩ π ⁻¹' {y}) := hK.totallyBounded.subset inter_subset_left
  obtain ⟨N, hN_sub, hN_fin, hN_cov⟩ :=
    Metric.finite_approx_of_totallyBounded htb (ε / 2) (half_pos hε)
  refine ⟨⋂ x₀ ∈ N, π '' Metric.ball x₀ (ε / 2), ?_, ?_⟩
  · refine (biInter_mem hN_fin).mpr fun x₀ hx₀ ↦ ?_
    have hx₀_eq : π x₀ = y := (hN_sub hx₀).2
    refine (hπ _ Metric.isOpen_ball).mem_nhds ?_
    exact ⟨x₀, Metric.mem_ball_self (half_pos hε), hx₀_eq⟩
  · intro x hx z hz
    obtain ⟨x₀, hx₀_N, hx_ball⟩ := mem_iUnion₂.mp (hN_cov hx)
    have hz_ball : z ∈ π '' Metric.ball x₀ (ε / 2) := mem_iInter₂.mp hz x₀ hx₀_N
    obtain ⟨w, hw_ball, rfl⟩ := hz_ball
    refine ⟨w, ?_, rfl⟩
    rw [Metric.mem_ball] at hw_ball hx_ball ⊢
    calc
      dist w x ≤ dist w x₀ + dist x₀ x := dist_triangle w x₀ x
      _ < ε / 2 + ε / 2 := add_lt_add hw_ball (by simpa only [dist_comm] using hx_ball)
      _ = ε := add_halves ε

end UniformOpen

/-! ### Intrinsically Lipschitz Sections -/

section Defs

/-- A map `φ : Y → X` is a *fiber section* of `π : X → Y` if `π (φ y) = y` for all `y : Y`. -/
def IsFiberSection {X Y : Type*} (π : X → Y) (φ : Y → X) : Prop :=
  Function.LeftInverse π φ

/-- Characterization of `IsFiberSection`. -/
theorem isFiberSection_iff {X Y : Type*} {π : X → Y} {φ : Y → X} :
    IsFiberSection π φ ↔ Function.LeftInverse π φ :=
  Iff.rfl

/-- Application of `IsFiberSection`. -/
theorem IsFiberSection.apply {X Y : Type*} {π : X → Y} {φ : Y → X}
    (h : IsFiberSection π φ) (y : Y) : π (φ y) = y :=
  h y

/-- Injectivity of a fiber section. -/
theorem IsFiberSection.injective {X Y : Type*} {π : X → Y} {φ : Y → X}
    (h : IsFiberSection π φ) : Function.Injective φ :=
  Function.LeftInverse.injective h

/-- A map `φ : Y → X` is *intrinsically `L`-Lipschitz* with respect to `π : X → Y` if it is a
fiber section, `1 ≤ L`, and `dist (φ y₁) (φ y₂) ≤ (L : ℝ) * infDist (φ y₁) (π ⁻¹' {y₂})` for
all `y₁, y₂ : Y`. -/
def IsIntrinsicallyLipschitzWith {X Y : Type*} [PseudoMetricSpace X] (π : X → Y) (L : ℝ≥0)
    (φ : Y → X) : Prop :=
  IsFiberSection π φ ∧ 1 ≤ L ∧
    ∀ y₁ y₂ : Y, dist (φ y₁) (φ y₂) ≤ (L : ℝ) * infDist (φ y₁) (π ⁻¹' {y₂})

/-- Characterization of `IsIntrinsicallyLipschitzWith`. -/
theorem isIntrinsicallyLipschitzWith_iff {X Y : Type*} [PseudoMetricSpace X] {π : X → Y}
    {L : ℝ≥0} {φ : Y → X} :
    IsIntrinsicallyLipschitzWith π L φ ↔
      IsFiberSection π φ ∧ 1 ≤ L ∧
        ∀ y₁ y₂ : Y, dist (φ y₁) (φ y₂) ≤ (L : ℝ) * infDist (φ y₁) (π ⁻¹' {y₂}) :=
  Iff.rfl

/-- Extracts `IsFiberSection` from `IsIntrinsicallyLipschitzWith`. -/
theorem IsIntrinsicallyLipschitzWith.isFiberSection {X Y : Type*} [PseudoMetricSpace X]
    {π : X → Y} {L : ℝ≥0} {φ : Y → X} (h : IsIntrinsicallyLipschitzWith π L φ) :
    IsFiberSection π φ :=
  h.1

/-- Extracts `1 ≤ L` from `IsIntrinsicallyLipschitzWith`. -/
theorem IsIntrinsicallyLipschitzWith.one_le {X Y : Type*} [PseudoMetricSpace X]
    {π : X → Y} {L : ℝ≥0} {φ : Y → X} (h : IsIntrinsicallyLipschitzWith π L φ) :
    1 ≤ L :=
  h.2.1

/-- Extracts the distance-to-fiber inequality from `IsIntrinsicallyLipschitzWith`. -/
theorem IsIntrinsicallyLipschitzWith.dist_le {X Y : Type*} [PseudoMetricSpace X]
    {π : X → Y} {L : ℝ≥0} {φ : Y → X} (h : IsIntrinsicallyLipschitzWith π L φ)
    (y₁ y₂ : Y) :
    dist (φ y₁) (φ y₂) ≤ (L : ℝ) * infDist (φ y₁) (π ⁻¹' {y₂}) :=
  h.2.2 y₁ y₂

/-- Monotonicity of `IsIntrinsicallyLipschitzWith` in `L`. -/
theorem IsIntrinsicallyLipschitzWith.mono {X Y : Type*} [PseudoMetricSpace X]
    {π : X → Y} {L L' : ℝ≥0} {φ : Y → X} (h : IsIntrinsicallyLipschitzWith π L φ) (hL : L ≤ L') :
    IsIntrinsicallyLipschitzWith π L' φ :=
  ⟨h.1, h.2.1.trans hL, fun y₁ y₂ ↦
    (h.2.2 y₁ y₂).trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hL) infDist_nonneg)⟩

variable {X Y : Type*} [PseudoMetricSpace X] {π : X → Y} {φ : Y → X} {L L' : ℝ}

/-- A map `φ : Y → X` is an *intrinsically `L`-Lipschitz section* of `π : X → Y` if `1 ≤ L` and
`IsIntrinsicallyLipschitzWith π L.toNNReal φ` holds (i.e., `π ∘ φ = id` and
`dist (φ y₁) (φ y₂) ≤ L * infDist (φ y₁) (π ⁻¹' {y₂})` for all `y₁, y₂ : Y`). -/
def IsIntrinsicallyLipschitz (π : X → Y) (φ : Y → X) (L : ℝ) : Prop :=
  1 ≤ L ∧ IsIntrinsicallyLipschitzWith π L.toNNReal φ

/-- Definitional unfolding of `IsIntrinsicallyLipschitz`. -/
theorem isIntrinsicallyLipschitz_def :
    IsIntrinsicallyLipschitz π φ L =
      (1 ≤ L ∧ IsIntrinsicallyLipschitzWith π L.toNNReal φ) :=
  rfl

/-- Equivalence between `IsIntrinsicallyLipschitz` and `IsIntrinsicallyLipschitzWith`. -/
theorem isIntrinsicallyLipschitz_iff_isIntrinsicallyLipschitzWith :
    IsIntrinsicallyLipschitz π φ L ↔
      1 ≤ L ∧ IsIntrinsicallyLipschitzWith π L.toNNReal φ :=
  Iff.rfl

/-- For `L : ℝ≥0`, `IsIntrinsicallyLipschitz π φ (L : ℝ)` is equivalent to
`IsIntrinsicallyLipschitzWith π L φ`. -/
theorem isIntrinsicallyLipschitz_coe_iff_isIntrinsicallyLipschitzWith {L : ℝ≥0} :
    IsIntrinsicallyLipschitz π φ (L : ℝ) ↔ IsIntrinsicallyLipschitzWith π L φ := by
  rw [isIntrinsicallyLipschitz_iff_isIntrinsicallyLipschitzWith, Real.toNNReal_coe]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨NNReal.one_le_coe.mpr h.one_le, h⟩⟩

/-- Extracts `IsIntrinsicallyLipschitzWith π L.toNNReal φ` from
`IsIntrinsicallyLipschitz π φ L`. -/
theorem IsIntrinsicallyLipschitz.isIntrinsicallyLipschitzWith
    (hφ : IsIntrinsicallyLipschitz π φ L) :
    IsIntrinsicallyLipschitzWith π L.toNNReal φ :=
  hφ.2

/-- Characterization of `IsIntrinsicallyLipschitz` in terms of section property, `1 ≤ L`, and the
distance-to-fiber inequality. -/
@[simp, grind =]
theorem isIntrinsicallyLipschitz_iff :
    IsIntrinsicallyLipschitz π φ L ↔
      Function.LeftInverse π φ ∧ 1 ≤ L ∧
        ∀ y₁ y₂ : Y, dist (φ y₁) (φ y₂) ≤ L * infDist (φ y₁) (π ⁻¹' {y₂}) := by
  rw [isIntrinsicallyLipschitz_iff_isIntrinsicallyLipschitzWith,
    isIntrinsicallyLipschitzWith_iff, isFiberSection_iff]
  constructor
  · rintro ⟨hL, hsec, _, hdist⟩
    have hcoe : (L.toNNReal : ℝ) = L := Real.coe_toNNReal L (zero_le_one.trans hL)
    exact ⟨hsec, hL, fun y₁ y₂ ↦ hcoe ▸ hdist y₁ y₂⟩
  · rintro ⟨hsec, hL, hdist⟩
    have hcoe : (L.toNNReal : ℝ) = L := Real.coe_toNNReal L (zero_le_one.trans hL)
    refine ⟨hL, hsec, ?_, fun y₁ y₂ ↦ hcoe.symm ▸ hdist y₁ y₂⟩
    exact NNReal.one_le_coe.mp (hcoe.symm ▸ hL)

/-- Characterization of `IsIntrinsicallyLipschitz` on points of the graph `Set.range φ`. -/
theorem isIntrinsicallyLipschitz_iff_mem_range :
    IsIntrinsicallyLipschitz π φ L ↔
      Function.LeftInverse π φ ∧ 1 ≤ L ∧
        ∀ x₁ ∈ Set.range φ, ∀ x₂ ∈ Set.range φ,
          dist x₁ x₂ ≤ L * infDist x₁ (π ⁻¹' {π x₂}) := by
  rw [isIntrinsicallyLipschitz_iff]
  refine and_congr_right fun hsec ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro h _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩
    simpa only [hsec y₂] using h y₁ y₂
  · intro h y₁ y₂
    simpa only [hsec y₂] using h (φ y₁) ⟨y₁, rfl⟩ (φ y₂) ⟨y₂, rfl⟩

/-- Extracts the section property `Function.LeftInverse π φ` from `IsIntrinsicallyLipschitz`. -/
theorem IsIntrinsicallyLipschitz.leftInverse (hφ : IsIntrinsicallyLipschitz π φ L) :
    Function.LeftInverse π φ :=
  hφ.2.isFiberSection.apply

/-- Extracts `1 ≤ L` from `IsIntrinsicallyLipschitz π φ L`. -/
theorem IsIntrinsicallyLipschitz.one_le (hφ : IsIntrinsicallyLipschitz π φ L) : 1 ≤ L :=
  hφ.1

/-- Positivity `0 < L` of the intrinsic Lipschitz constant. -/
theorem IsIntrinsicallyLipschitz.pos (hφ : IsIntrinsicallyLipschitz π φ L) : 0 < L :=
  zero_lt_one.trans_le hφ.one_le

/-- An intrinsically Lipschitz section is injective. -/
theorem IsIntrinsicallyLipschitz.injective (hφ : IsIntrinsicallyLipschitz π φ L) :
    Function.Injective φ :=
  hφ.2.isFiberSection.injective

/-- Monotonicity of `IsIntrinsicallyLipschitz` in the constant `L`. -/
theorem IsIntrinsicallyLipschitz.mono (hφ : IsIntrinsicallyLipschitz π φ L) (hL : L ≤ L') :
    IsIntrinsicallyLipschitz π φ L' :=
  ⟨hφ.1.trans hL, hφ.2.mono (Real.toNNReal_le_toNNReal hL)⟩

/-- Distance-to-fiber upper bound extracted from `IsIntrinsicallyLipschitz`. -/
theorem IsIntrinsicallyLipschitz.dist_le_mul_infDist (hφ : IsIntrinsicallyLipschitz π φ L)
    (y₁ y₂ : Y) :
    dist (φ y₁) (φ y₂) ≤ L * infDist (φ y₁) (π ⁻¹' {y₂}) := by
  have hcoe : (L.toNNReal : ℝ) = L := Real.coe_toNNReal L (zero_le_one.trans hφ.1)
  simpa only [hcoe] using hφ.2.dist_le y₁ y₂

/-- Pointwise fiber comparison: for any `y₁ : Y` and `x₂ : X`,
`dist (φ y₁) (φ (π x₂)) ≤ L * dist (φ y₁) x₂`. -/
theorem IsIntrinsicallyLipschitz.dist_le_mul_dist (hφ : IsIntrinsicallyLipschitz π φ L)
    (y₁ : Y) (x₂ : X) :
    dist (φ y₁) (φ (π x₂)) ≤ L * dist (φ y₁) x₂ :=
  (hφ.dist_le_mul_infDist y₁ (π x₂)).trans
    (mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem (Set.mem_preimage.mpr rfl)) hφ.pos.le)

/-- Membership in the graph `Set.range φ` is characterized by `φ (π x) = x`. -/
theorem IsIntrinsicallyLipschitz.mem_range_iff (hφ : IsIntrinsicallyLipschitz π φ L) {x : X} :
    x ∈ Set.range φ ↔ φ (π x) = x :=
  ⟨fun ⟨y, hy⟩ ↦ by rw [← hy, hφ.leftInverse y], fun hx ↦ ⟨π x, hx⟩⟩

end Defs

/-! ### Intrinsic Cones -/

section IntrinsicCone

variable {X Y : Type*} [PseudoMetricSpace X]

/-- The intrinsic cone `R_{x, L}` centered at `x : X` with constant `L` relative to `π : X → Y`:
`{x' : X | L * infDist x' (π ⁻¹' {π x}) < dist x' x}`. -/
def intrinsicCone (π : X → Y) (x : X) (L : ℝ) : Set X :=
  {x' : X | L * infDist x' (π ⁻¹' {π x}) < dist x' x}

/-- Definitional unfolding of `intrinsicCone`. -/
theorem intrinsicCone_def (π : X → Y) (x : X) (L : ℝ) :
    intrinsicCone π x L = {x' : X | L * infDist x' (π ⁻¹' {π x}) < dist x' x} :=
  rfl

/-- Membership characterization for `intrinsicCone`. -/
@[simp, grind =]
theorem mem_intrinsicCone_iff {π : X → Y} {x x' : X} {L : ℝ} :
    x' ∈ intrinsicCone π x L ↔ L * infDist x' (π ⁻¹' {π x}) < dist x' x :=
  Iff.rfl

/-- A section `φ : Y → X` of `π : X → Y` is intrinsically `L`-Lipschitz (`1 ≤ L`) if and only if
its graph `Set.range φ` is disjoint from `intrinsicCone π x L` for every `x ∈ Set.range φ`. -/
theorem isIntrinsicallyLipschitz_iff_disjoint_intrinsicCone {π : X → Y} {φ : Y → X} {L : ℝ}
    (hφ : Function.LeftInverse π φ) (hL : 1 ≤ L) :
    IsIntrinsicallyLipschitz π φ L ↔
      ∀ x ∈ Set.range φ, Disjoint (Set.range φ) (intrinsicCone π x L) := by
  rw [isIntrinsicallyLipschitz_iff_mem_range]
  refine ⟨fun ⟨_, _, h⟩ x hx ↦ ?_, fun h ↦ ⟨hφ, hL, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩⟩
  · rw [Set.disjoint_left]
    intro x' hx' hx'_cone
    rw [mem_intrinsicCone_iff] at hx'_cone
    exact hx'_cone.not_ge (h x' hx' x hx)
  · by_contra hlt
    exact (Set.disjoint_left.mp (h x₂ hx₂) hx₁) (mem_intrinsicCone_iff.mpr (lt_of_not_ge hlt))

end IntrinsicCone

/-! ### Equivalence with Bi-Lipschitz Embeddings for Lipschitz Quotients -/

section LipschitzQuotient

/-- Lower comparison between `infDist` to a fiber and base distance for a `k`-Lipschitz quotient. -/
theorem isLipschitzQuotientWith_inv_mul_dist_le_infDist {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {k : ℝ≥0} {π : X → Y} (hk : IsLipschitzQuotientWith k π)
    (x₁ x₂ : X) :
    (k : ℝ)⁻¹ * dist (π x₁) (π x₂) ≤ infDist x₁ (π ⁻¹' {π x₂}) := by
  have hk_pos : (0 : ℝ) < k := NNReal.coe_pos.mpr hk.pos
  rw [le_infDist ⟨x₂, Set.mem_preimage.mpr rfl⟩]
  intro z hz
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
  rw [inv_mul_le_iff₀ hk_pos, ← hz]
  exact hk.dist_le x₁ z

/-- Upper comparison between `infDist` to a fiber and base distance for a `k`-Lipschitz quotient. -/
theorem isLipschitzQuotientWith_infDist_le_mul_dist {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {k : ℝ≥0} {π : X → Y} (hk : IsLipschitzQuotientWith k π)
    (x₁ x₂ : X) :
    infDist x₁ (π ⁻¹' {π x₂}) ≤ (k : ℝ) * dist (π x₁) (π x₂) := by
  have hk_pos : (0 : ℝ) < k := NNReal.coe_pos.mpr hk.pos
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let r : ℝ := (k : ℝ) * dist (π x₁) (π x₂) + ε
  have hr_pos : 0 < r := add_pos_of_nonneg_of_pos (mul_nonneg hk_pos.le dist_nonneg) hε
  have hmem : π x₂ ∈ Metric.ball (π x₁) ((k : ℝ)⁻¹ * r) := by
    rw [Metric.mem_ball, dist_comm]
    dsimp [r]
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]
    exact lt_add_of_pos_right _ (mul_pos (inv_pos.mpr hk_pos) hε)
  obtain ⟨z, hz_ball, hz_eq⟩ := hk.ball_subset_image_ball x₁ hr_pos hmem
  have hinf_le : infDist x₁ (π ⁻¹' {π x₂}) ≤ dist x₁ z :=
    infDist_le_dist_of_mem (Set.mem_preimage.mpr hz_eq)
  rw [Metric.mem_ball, dist_comm] at hz_ball
  exact hinf_le.trans_lt hz_ball

/-- When `π : X → Y` is a `k`-Lipschitz quotient map, a section `φ : Y → X` of `π` is
intrinsically Lipschitz (for some `L ≥ 1`) if and only if `φ` is globally bi-Lipschitz. -/
theorem exists_isIntrinsicallyLipschitz_iff_exists_biLipschitzWith {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {k : ℝ≥0} {π : X → Y} {φ : Y → X}
    (hk : IsLipschitzQuotientWith k π) (hφ : Function.LeftInverse π φ) :
    (∃ L, IsIntrinsicallyLipschitz π φ L) ↔ ∃ K₁ K₂ : ℝ≥0, BiLipschitzWith K₁ K₂ φ := by
  have hk_pos : (0 : ℝ) < k := NNReal.coe_pos.mpr hk.pos
  constructor
  · rintro ⟨L, hL⟩
    let K₂ : ℝ≥0 := Real.toNNReal (L * (k : ℝ))
    have hK₂_coe : (K₂ : ℝ) = L * (k : ℝ) :=
      Real.coe_toNNReal _ (mul_nonneg hL.pos.le hk_pos.le)
    refine ⟨k, K₂, ?_, ?_⟩
    · refine AntilipschitzWith.of_le_mul_dist fun y₁ y₂ ↦ ?_
      simpa only [hφ y₁, hφ y₂] using hk.dist_le (φ y₁) (φ y₂)
    · refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
      have h1 : dist (φ y₁) (φ y₂) ≤ L * infDist (φ y₁) (π ⁻¹' {y₂}) :=
        hL.dist_le_mul_infDist y₁ y₂
      have h2 : infDist (φ y₁) (π ⁻¹' {y₂}) ≤ (k : ℝ) * dist y₁ y₂ := by
        simpa only [hφ y₁, hφ y₂] using
          isLipschitzQuotientWith_infDist_le_mul_dist hk (φ y₁) (φ y₂)
      calc
        dist (φ y₁) (φ y₂) ≤ L * ((k : ℝ) * dist y₁ y₂) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hL.pos.le)
        _ = (K₂ : ℝ) * dist y₁ y₂ := by rw [hK₂_coe, mul_assoc]
  · rintro ⟨K₁, K₂, hbi⟩
    refine ⟨max 1 ((K₂ : ℝ) * k), isIntrinsicallyLipschitz_iff.mpr ⟨hφ, le_max_left 1 _,
      fun y₁ y₂ ↦ ?_⟩⟩
    have h1 : dist (φ y₁) (φ y₂) ≤ (K₂ : ℝ) * dist y₁ y₂ :=
      (biLipschitzWith_iff_dist.mp hbi y₁ y₂).2
    have h2 : dist y₁ y₂ ≤ (k : ℝ) * infDist (φ y₁) (π ⁻¹' {y₂}) := by
      have hinv := isLipschitzQuotientWith_inv_mul_dist_le_infDist hk (φ y₁) (φ y₂)
      rw [hφ y₁, hφ y₂] at hinv
      exact (inv_mul_le_iff₀ hk_pos).mp hinv
    calc
      dist (φ y₁) (φ y₂) ≤ (K₂ : ℝ) * ((k : ℝ) * infDist (φ y₁) (π ⁻¹' {y₂})) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 K₂.coe_nonneg)
      _ = ((K₂ : ℝ) * k) * infDist (φ y₁) (π ⁻¹' {y₂}) := (mul_assoc _ _ _).symm
      _ ≤ max 1 ((K₂ : ℝ) * k) * infDist (φ y₁) (π ⁻¹' {y₂}) :=
        mul_le_mul_of_nonneg_right (le_max_right 1 _) infDist_nonneg

/-- Topological-space variant of `exists_isIntrinsicallyLipschitz_iff_exists_biLipschitzWith`:
if `Y` has a topology `tY` induced by a metric `mY` making `π : X → Y` a Lipschitz quotient, then
a section `φ` of `π` is intrinsically Lipschitz if and only if it is bi-Lipschitz with respect to
`mY`. -/
theorem exists_isIntrinsicallyLipschitz_iff_exists_biLipschitzWith_of_replaceTopology
    {X Y : Type*} [PseudoMetricSpace X] [tY : TopologicalSpace Y] (mY : MetricSpace Y)
    (hmY : tY = mY.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    {k : ℝ≥0} {π : X → Y} {φ : Y → X}
    (hk : @IsLipschitzQuotientWith X Y _ (mY.replaceTopology hmY).toPseudoMetricSpace k π)
    (hφ : Function.LeftInverse π φ) :
    (∃ L, IsIntrinsicallyLipschitz π φ L) ↔
      ∃ K₁ K₂ : ℝ≥0,
        @BiLipschitzWith Y X (mY.replaceTopology hmY).toPseudoEMetricSpace _ K₁ K₂ φ :=
  let _ := mY.replaceTopology hmY
  exists_isIntrinsicallyLipschitz_iff_exists_biLipschitzWith hk hφ

end LipschitzQuotient

/-! ### Continuity, Hausdorff Codomain, and Closed Graph -/

section Continuity

/-- An intrinsically Lipschitz section of an open map is continuous. -/
theorem IsIntrinsicallyLipschitz.continuous_of_isOpenMap {X Y : Type*} [PseudoMetricSpace X]
    [TopologicalSpace Y] {π : X → Y} {φ : Y → X} {L : ℝ}
    (hφ : IsIntrinsicallyLipschitz π φ L) (hπ : IsOpenMap π) : Continuous φ := by
  rw [Metric.continuous_iff']
  intro y ε hε
  let U : Set Y := π '' Metric.ball (φ y) (ε / L)
  have hU_open : IsOpen U := hπ _ Metric.isOpen_ball
  have hy_mem : y ∈ U := ⟨φ y, Metric.mem_ball_self (div_pos hε hφ.pos), hφ.leftInverse y⟩
  filter_upwards [hU_open.mem_nhds hy_mem] with y' hy'
  obtain ⟨x', hx'_ball, rfl⟩ := hy'
  rw [Metric.mem_ball, dist_comm] at hx'_ball
  rw [dist_comm]
  calc
    dist (φ y) (φ (π x')) ≤ L * dist (φ y) x' := hφ.dist_le_mul_dist y x'
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hx'_ball hφ.pos
    _ = ε := mul_div_cancel₀ ε hφ.pos.ne'

/-- Every intrinsically Lipschitz section of an open quotient map is continuous. -/
protected theorem IsIntrinsicallyLipschitz.continuous {X Y : Type*} [PseudoMetricSpace X]
    [TopologicalSpace Y] {π : X → Y} {φ : Y → X} {L : ℝ}
    (hφ : IsIntrinsicallyLipschitz π φ L) (hπ : IsOpenQuotientMap π) : Continuous φ :=
  hφ.continuous_of_isOpenMap hπ.isOpenMap

/-- If `π : X → Y` from a metric space admits an intrinsically Lipschitz section and is an open
quotient map, then the topological space `Y` is Hausdorff (`T2Space`). -/
theorem IsIntrinsicallyLipschitz.t2Space_codomain {X Y : Type*} [MetricSpace X]
    [TopologicalSpace Y] {π : X → Y} {φ : Y → X} {L : ℝ}
    (hφ : IsIntrinsicallyLipschitz π φ L) (hπ : IsOpenQuotientMap π) : T2Space Y :=
  T2Space.of_injective_continuous hφ.injective (hφ.continuous hπ)

/-- The image `Set.range φ` of an intrinsically Lipschitz section of an open quotient map into a
metric space is closed. -/
theorem IsIntrinsicallyLipschitz.isClosed_range {X Y : Type*} [MetricSpace X]
    [TopologicalSpace Y] {π : X → Y} {φ : Y → X} {L : ℝ}
    (hφ : IsIntrinsicallyLipschitz π φ L) (hπ : IsOpenQuotientMap π) :
    IsClosed (Set.range φ) := by
  have hset : Set.range φ = {x : X | φ (π x) = x} := by
    ext x
    exact hφ.mem_range_iff
  rw [hset]
  exact isClosed_eq ((hφ.continuous hπ).comp hπ.continuous) continuous_id

end Continuity

end Papers.arxiv_2205_02086
