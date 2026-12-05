module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Akshay Kumar and Varun Jindal, "The finest locally convex topology of an extended locally convex
space", arXiv:2208.00389 (v1), https://arxiv.org/abs/2208.00389. Original paper copyright (c) 2022
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Extended Seminorms, Extended Norms, and Extended Minkowski Functionals

This module formalizes extended seminorms $\rho : X \to [0, \infty]$, extended norms, induced
group and extended-metric topologies, finite subspaces $X_{\mathrm{fin}}^\rho$, extended Banach
spaces (including their Baire property via the uniformly equivalent bounded metric), and the
extended Minkowski functional $\rho_U$ of an absolutely convex set over $\mathbb{K} \in
\{\mathbb{R}, \mathbb{C}\}$.

## Main declarations

- `ExtendedSeminorm`, `ExtendedSeminorm.toPseudoEMetricSpace`, `ExtendedSeminorm.topology`,
  `ExtendedSeminorm.finiteSubmodule`, `ExtendedSeminorm.toSeminormOnFinite`,
  `ExtendedSeminorm.ofSeminorm`, `ExtendedSeminorm.toSeminorm`, `ExtendedSeminorm.comp`:
  extended seminorms, induced group topologies, and finite subspaces.
- `ExtendedNorm`, `ExtendedNorm.toEMetricSpace`, `ExtendedNorm.toBoundedMetricSpace`,
  `ExtendedNorm.baireSpace`, `ExtendedNorm.ofNormedSpace`,
  `ExtendedNorm.toNormedAddCommGroupOnFinite`, `ExtendedNorm.toNormedSpaceOnFinite`:
  extended norms, extended Banach spaces, and their Baire property.
- `extendedGauge`, `minkowskiExtendedSeminorm`, `continuous_minkowskiExtendedSeminorm_iff`,
  `minkowskiExtendedSeminorm_ball_subset`, `extendedGauge_eq_ofReal_gauge`:
  the extended Minkowski functional $\rho_U$ and its continuity and unit-ball properties.

## Source correspondence

`reference_file.tex` (`arXiv:2208.00389v1`):
- Section 2 (Definition 2.1, extended norms/Banach spaces, Definition 2.4
  , and properties (1)--(4) of Minkowski functionals):
  `ExtendedSeminorm`, `ExtendedNorm`, `extendedGauge`, `minkowskiExtendedSeminorm`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2208_00389

/-! ### Extended seminorms -/

/-- An extended seminorm on a `𝕜`-vector space `X` is a map `ρ : X → ℝ≥0∞` that is absolutely
homogeneous (`ρ (a • x) = ‖a‖ₑ * ρ x`, with `0 * ⊤ = 0`) and subadditive. -/
structure ExtendedSeminorm (𝕜 : Type*) (X : Type*) [SeminormedRing 𝕜] [AddCommGroup X]
    [Module 𝕜 X] where
  /-- The underlying function `X → ℝ≥0∞`. -/
  toFun : X → ℝ≥0∞
  /-- Absolute homogeneity with respect to `𝕜`. -/
  map_smul' : ∀ (a : 𝕜) (x : X), toFun (a • x) = ‖a‖ₑ * toFun x
  /-- Subadditivity (triangle inequality). -/
  map_add_le' : ∀ x y : X, toFun (x + y) ≤ toFun x + toFun y

namespace ExtendedSeminorm

section Basic

variable {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- Coercion of an `ExtendedSeminorm` to a function `X → ℝ≥0∞`. -/
instance instFunLike : FunLike (ExtendedSeminorm 𝕜 X) X ℝ≥0∞ where
  coe := ExtendedSeminorm.toFun
  coe_injective p q h := by cases p; cases q; congr

@[ext]
theorem ext {p q : ExtendedSeminorm 𝕜 X} (h : ∀ x, p x = q x) : p = q :=
  DFunLike.ext p q h

@[simp]
theorem coe_mk (f : X → ℝ≥0∞) (hsmul : ∀ a x, f (a • x) = ‖a‖ₑ * f x)
    (hadd : ∀ x y, f (x + y) ≤ f x + f y) :
    ((ExtendedSeminorm.mk f hsmul hadd : ExtendedSeminorm 𝕜 X) : X → ℝ≥0∞) = f :=
  rfl

/-- Absolute homogeneity of an extended seminorm. -/
@[simp]
theorem map_smul_eq_mul (p : ExtendedSeminorm 𝕜 X) (a : 𝕜) (x : X) :
    p (a • x) = ‖a‖ₑ * p x :=
  p.map_smul' a x

/-- Subadditivity of an extended seminorm. -/
theorem map_add_le_add (p : ExtendedSeminorm 𝕜 X) (x y : X) :
    p (x + y) ≤ p x + p y :=
  p.map_add_le' x y

/-- Every extended seminorm maps `0` to `0`. -/
@[simp]
theorem map_zero (p : ExtendedSeminorm 𝕜 X) : p 0 = 0 := by
  have h := p.map_smul_eq_mul 0 (0 : X)
  simpa using h

/-- Every extended seminorm is invariant under negation (over a normed ring with `‖1‖ = 1`). -/
@[simp]
theorem map_neg [NormOneClass 𝕜] (p : ExtendedSeminorm 𝕜 X) (x : X) : p (-x) = p x := by
  have h := p.map_smul_eq_mul (-1 : 𝕜) x
  simpa using h

/-- Triangle inequality for subtraction. -/
theorem map_sub_le_add [NormOneClass 𝕜] (p : ExtendedSeminorm 𝕜 X) (x y : X) :
    p (x - y) ≤ p x + p y := by
  rw [sub_eq_add_neg]
  exact (p.map_add_le_add x (-y)).trans (by rw [p.map_neg])

/-- Symmetry of `p (x - y)`. -/
theorem map_sub_rev [NormOneClass 𝕜] (p : ExtendedSeminorm 𝕜 X) (x y : X) :
    p (x - y) = p (y - x) := by
  rw [← p.map_neg (x - y), neg_sub]

/-- Triangle inequality across a midpoint `y`. -/
theorem map_sub_le_map_sub_add_map_sub (p : ExtendedSeminorm 𝕜 X) (x y z : X) :
    p (x - z) ≤ p (x - y) + p (y - z) := by
  have h : x - z = (x - y) + (y - z) := by abel
  rw [h]
  exact p.map_add_le_add _ _

/-- Order on extended seminorms given by pointwise comparison. -/
instance instPartialOrder : PartialOrder (ExtendedSeminorm 𝕜 X) :=
  PartialOrder.lift (fun p : ExtendedSeminorm 𝕜 X ↦ (p : X → ℝ≥0∞)) DFunLike.coe_injective

@[simp]
theorem le_def {p q : ExtendedSeminorm 𝕜 X} : p ≤ q ↔ ∀ x, p x ≤ q x :=
  Iff.rfl

/-- The open ball of an extended seminorm `p` centered at `x` of radius `r : ℝ≥0∞`. -/
def ball (p : ExtendedSeminorm 𝕜 X) (x : X) (r : ℝ≥0∞) : Set X :=
  {y : X | p (y - x) < r}

theorem ball_def (p : ExtendedSeminorm 𝕜 X) (x : X) (r : ℝ≥0∞) :
    p.ball x r = {y : X | p (y - x) < r} :=
  rfl

@[simp]
theorem mem_ball {p : ExtendedSeminorm 𝕜 X} {x y : X} {r : ℝ≥0∞} :
    y ∈ p.ball x r ↔ p (y - x) < r :=
  Iff.rfl

theorem mem_ball_zero {p : ExtendedSeminorm 𝕜 X} {x : X} {r : ℝ≥0∞} :
    x ∈ p.ball 0 r ↔ p x < r := by
  simp [ball]

/-- The open ball `p.ball 0 r` is balanced over `𝕜`. -/
theorem balanced_ball_zero (p : ExtendedSeminorm 𝕜 X) (r : ℝ≥0∞) :
    Balanced 𝕜 (p.ball 0 r) := by
  intro a ha y hy
  rcases hy with ⟨x, hx, rfl⟩
  simp only [mem_ball_zero] at hx ⊢
  rw [p.map_smul_eq_mul]
  have ha' : ‖a‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ha
  calc ‖a‖ₑ * p x ≤ 1 * p x := mul_le_mul_left ha' (p x)
    _ = p x := one_mul _
    _ < r := hx

/-- Embedding a real-valued `Seminorm` as an `ExtendedSeminorm`. -/
noncomputable def ofSeminorm (p : Seminorm 𝕜 X) : ExtendedSeminorm 𝕜 X where
  toFun x := ENNReal.ofReal (p x)
  map_smul' a x := by
    rw [SeminormClass.map_smul_eq_mul p a x, ENNReal.ofReal_mul (norm_nonneg a), ofReal_norm]
  map_add_le' x y := by
    calc ENNReal.ofReal (p (x + y)) ≤ ENNReal.ofReal (p x + p y) :=
          ENNReal.ofReal_le_ofReal (p.add_le' x y)
      _ = ENNReal.ofReal (p x) + ENNReal.ofReal (p y) :=
          ENNReal.ofReal_add (apply_nonneg p x) (apply_nonneg p y)

@[simp]
theorem ofSeminorm_apply (p : Seminorm 𝕜 X) (x : X) :
    ofSeminorm p x = ENNReal.ofReal (p x) :=
  rfl

/-- Convert a finite-valued extended seminorm back into a `Seminorm`. -/
noncomputable def toSeminorm (p : ExtendedSeminorm 𝕜 X) (hfin : ∀ x, p x ≠ ⊤) :
    Seminorm 𝕜 X :=
  Seminorm.of (fun x ↦ (p x).toReal)
    (fun x y ↦ by
      calc (p (x + y)).toReal ≤ (p x + p y).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin x, hfin y⟩) (p.map_add_le_add x y)
        _ = (p x).toReal + (p y).toReal := ENNReal.toReal_add (hfin x) (hfin y))
    (fun a x ↦ by
      rw [p.map_smul_eq_mul, ENNReal.toReal_mul, toReal_eNorm])

@[simp]
theorem toSeminorm_apply (p : ExtendedSeminorm 𝕜 X) (hfin : ∀ x, p x ≠ ⊤) (x : X) :
    p.toSeminorm hfin x = (p x).toReal :=
  rfl

/-- Continuity of `ofSeminorm p` into `ℝ≥0∞` is equivalent to continuity of `p` into `ℝ`. -/
theorem ofSeminorm_continuous_iff {τ : TopologicalSpace X} (p : Seminorm 𝕜 X) :
    @Continuous X ℝ≥0∞ τ _ (ofSeminorm p) ↔ @Continuous X ℝ τ _ p := by
  let _ : TopologicalSpace X := τ
  constructor
  · intro h
    rw [continuous_iff_continuousAt] at h ⊢
    intro x
    have hcomp : ContinuousAt (fun y : X ↦ (ofSeminorm p y).toReal) x :=
      (ENNReal.continuousAt_toReal (by simp)).comp (h x)
    refine hcomp.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    simp [ENNReal.toReal_ofReal (apply_nonneg p y)]
  · intro h
    exact ENNReal.continuous_ofReal.comp h

/-- Pullback of an extended seminorm along a linear map. -/
def comp {Y : Type*} [AddCommGroup Y] [Module 𝕜 Y] (p : ExtendedSeminorm 𝕜 X) (f : Y →ₗ[𝕜] X) :
    ExtendedSeminorm 𝕜 Y where
  toFun y := p (f y)
  map_smul' a y := by rw [map_smul, p.map_smul_eq_mul]
  map_add_le' y₁ y₂ := by rw [map_add]; exact p.map_add_le_add _ _

@[simp]
theorem comp_apply {Y : Type*} [AddCommGroup Y] [Module 𝕜 Y] (p : ExtendedSeminorm 𝕜 X)
    (f : Y →ₗ[𝕜] X) (y : Y) : p.comp f y = p (f y) :=
  rfl

section Topology

variable [NormOneClass 𝕜]

/-- The pseudo-extended-metric space structure induced by an extended seminorm `p`, with
`edist x y = p (x - y)`. -/
@[instance_reducible]
noncomputable def toPseudoEMetricSpace (p : ExtendedSeminorm 𝕜 X) : PseudoEMetricSpace X where
  edist x y := p (x - y)
  edist_self x := by simp
  edist_comm x y := p.map_sub_rev x y
  edist_triangle x y z := p.map_sub_le_map_sub_add_map_sub x y z

/-- The group topology induced by an extended seminorm `p`. -/
@[instance_reducible]
noncomputable def topology (p : ExtendedSeminorm 𝕜 X) : TopologicalSpace X :=
  p.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace

theorem topology_def (p : ExtendedSeminorm 𝕜 X) :
    p.topology = p.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace :=
  rfl

/-- Neighborhood basis at `x` for the topology induced by `p`. -/
theorem hasBasis_nhds (p : ExtendedSeminorm 𝕜 X) (x : X) :
    (@nhds X p.topology x).HasBasis (fun r : ℝ≥0∞ ↦ 0 < r) (fun r ↦ p.ball x r) := by
  let _ : PseudoEMetricSpace X := p.toPseudoEMetricSpace
  exact Metric.nhds_basis_eball (x := x)

/-- Neighborhood basis at `0` for the topology induced by `p`. -/
theorem hasBasis_nhds_zero (p : ExtendedSeminorm 𝕜 X) :
    (@nhds X p.topology 0).HasBasis (fun r : ℝ≥0∞ ↦ 0 < r) (fun r ↦ p.ball 0 r) :=
  p.hasBasis_nhds 0

/-- The topology induced by an extended seminorm makes `X` a topological additive group. -/
theorem isTopologicalAddGroup (p : ExtendedSeminorm 𝕜 X) :
    @IsTopologicalAddGroup X p.topology _ := by
  let _ : PseudoEMetricSpace X := p.toPseudoEMetricSpace
  have hcont_add : Continuous (fun q : X × X ↦ q.1 + q.2) := by
    rw [continuous_iff_continuousAt]
    intro ⟨x, y⟩
    rw [EMetric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧ δ + δ ≤ ε := by
      refine ⟨min (ε / 2) 1, lt_min (ENNReal.half_pos hε.ne') zero_lt_one, ?_⟩
      calc min (ε / 2) 1 + min (ε / 2) 1
          ≤ ε / 2 + ε / 2 := add_le_add (min_le_left _ _) (min_le_left _ _)
        _ = ε := ENNReal.add_halves ε
    refine ⟨δ, hδ0, fun ⟨x', y'⟩ hxy ↦ ?_⟩
    have h1 : edist x' x < δ := lt_of_le_of_lt (le_max_left _ _) hxy
    have h2 : edist y' y < δ := lt_of_le_of_lt (le_max_right _ _) hxy
    change p ((x' + y') - (x + y)) < ε
    rw [show (x' + y') - (x + y) = (x' - x) + (y' - y) by abel]
    calc p ((x' - x) + (y' - y)) ≤ p (x' - x) + p (y' - y) := p.map_add_le_add _ _
      _ < δ + δ := ENNReal.add_lt_add h1 h2
      _ ≤ ε := hδ
  have hcont_neg : Continuous (fun x : X ↦ -x) := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [EMetric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    change p (-y - -x) < ε
    rw [show -y - -x = -(y - x) by abel, p.map_neg]
    exact hy
  exact { continuous_add := hcont_add, continuous_neg := hcont_neg }

/-- An extended seminorm `p` is continuous into `ℝ≥0∞` under its induced topology `p.topology`. -/
theorem continuous_self (p : ExtendedSeminorm 𝕜 X) :
    @Continuous X ℝ≥0∞ p.topology _ p := by
  let _ : PseudoEMetricSpace X := p.toPseudoEMetricSpace
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : p x = ⊤
  · have hmem : p.ball x 1 ∈ 𝓝 x := (p.hasBasis_nhds x).mem_of_mem zero_lt_one
    have hev : ∀ᶠ y in 𝓝 x, p y = ⊤ := by
      filter_upwards [hmem] with y hy
      by_contra hne
      have hle : p x ≤ p (x - y) + p y := by
        simpa [sub_add_cancel] using p.map_add_le_add (x - y) y
      rw [hx, p.map_sub_rev] at hle
      have hfin : p (y - x) + p y < ⊤ :=
        ENNReal.add_lt_top.mpr ⟨hy.trans ENNReal.one_lt_top, lt_top_iff_ne_top.mpr hne⟩
      exact hfin.not_ge (top_le_iff.mp hle ▸ le_rfl)
    have hconst : Tendsto (fun _ : X ↦ (⊤ : ℝ≥0∞)) (𝓝 x) (𝓝 (p x)) := by
      rw [hx]; exact tendsto_const_nhds
    exact hconst.congr' (hev.mono fun y hy ↦ hy.symm)
  · change Tendsto p (𝓝 x) (𝓝 (p x))
    rw [ENNReal.tendsto_nhds hx]
    intro ε hε
    have hmem : p.ball x ε ∈ 𝓝 x := (p.hasBasis_nhds x).mem_of_mem hε
    filter_upwards [hmem] with y hy
    constructor
    · have hle : p x ≤ p (x - y) + p y := by
        simpa [sub_add_cancel] using p.map_add_le_add (x - y) y
      rw [p.map_sub_rev] at hle
      exact tsub_le_iff_left.mpr (hle.trans (add_le_add_left hy.le (p y)))
    · have hle : p y ≤ p (y - x) + p x := by
        simpa [sub_add_cancel] using p.map_add_le_add (y - x) x
      rw [add_comm] at hle
      exact hle.trans (add_le_add_right hy.le (p x))

/-- Under any group topology `τ` on `X`, an extended seminorm `p` is continuous iff `p.topology`
is coarser than `τ` (i.e. `τ ≤ p.topology`). -/
theorem continuous_iff_le_topology {τ : TopologicalSpace X}
    (hadd : @IsTopologicalAddGroup X τ _) (p : ExtendedSeminorm 𝕜 X) :
    @Continuous X ℝ≥0∞ τ _ p ↔ τ ≤ p.topology := by
  constructor
  · intro hp
    rw [← @continuous_id_iff_le X τ p.topology, @continuous_iff_continuousAt X X τ p.topology]
    intro x
    change Tendsto id (@nhds X τ x) (@nhds X p.topology x)
    rw [(p.hasBasis_nhds x).tendsto_right_iff]
    intro r hr
    let _ : TopologicalSpace X := τ
    have _ : IsTopologicalAddGroup X := hadd
    have hopen : IsOpen (p ⁻¹' Iio r) := hp.isOpen_preimage (Iio r) isOpen_Iio
    have hnhds : p ⁻¹' Iio r ∈ 𝓝 (0 : X) := hopen.mem_nhds (by simpa using hr)
    have hcont : ContinuousAt (fun y : X ↦ y - x) x :=
      (continuous_id.sub continuous_const).continuousAt
    exact hcont.preimage_mem_nhds (by simpa [sub_self] using hnhds)
  · intro hle
    rw [@continuous_def X ℝ≥0∞ τ _]
    intro U hU
    exact hle (p ⁻¹' U) (@Continuous.isOpen_preimage X ℝ≥0∞ p.topology _ p p.continuous_self U hU)

/-- Under any group topology `τ`, an extended seminorm `p` is continuous iff `p.ball 0 r` is a
neighborhood of `0` for every `0 < r`. -/
theorem continuous_iff_forall_ball_mem_nhds {τ : TopologicalSpace X}
    (hadd : @IsTopologicalAddGroup X τ _) (p : ExtendedSeminorm 𝕜 X) :
    @Continuous X ℝ≥0∞ τ _ p ↔ ∀ r : ℝ≥0∞, 0 < r → p.ball 0 r ∈ @nhds X τ 0 := by
  rw [p.continuous_iff_le_topology hadd]
  constructor
  · intro hle r hr
    exact (nhds_mono hle) ((p.hasBasis_nhds_zero).mem_of_mem hr)
  · intro hball
    rw [← @continuous_id_iff_le X τ p.topology, @continuous_iff_continuousAt X X τ p.topology]
    intro x
    change Tendsto id (@nhds X τ x) (@nhds X p.topology x)
    rw [(p.hasBasis_nhds x).tendsto_right_iff]
    intro r hr
    let _ : TopologicalSpace X := τ
    have _ : IsTopologicalAddGroup X := hadd
    have hcont : ContinuousAt (fun y : X ↦ y - x) x :=
      (continuous_id.sub continuous_const).continuousAt
    have h0 : p.ball 0 r ∈ 𝓝 (x - x) := by simpa [sub_self] using hball r hr
    have hpre : (fun y : X ↦ y - x) ⁻¹' p.ball 0 r ∈ 𝓝 x := hcont.preimage_mem_nhds h0
    refine Filter.mem_of_superset hpre fun y hy ↦ ?_
    simpa [ExtendedSeminorm.mem_ball, ExtendedSeminorm.mem_ball_zero] using hy

/-- If `p ≤ c • q` (pointwise `p x ≤ c * q x`) for some `c ≠ ⊤`, then `q.topology ≤ p.topology`. -/
theorem topology_le_of_le_mul {p q : ExtendedSeminorm 𝕜 X} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hle : ∀ x, p x ≤ c * q x) :
    q.topology ≤ p.topology := by
  rw [← p.continuous_iff_le_topology q.isTopologicalAddGroup]
  rw [p.continuous_iff_forall_ball_mem_nhds q.isTopologicalAddGroup]
  intro r hr
  by_cases hc0 : c = 0
  · refine Filter.mem_of_superset Filter.univ_mem fun x _ ↦ ?_
    have h0 : p x = 0 := le_antisymm (by simpa [hc0] using hle x) zero_le
    simp [h0, hr]
  · have hpos : 0 < r / c := ENNReal.div_pos hr.ne' hc
    refine Filter.mem_of_superset ((q.hasBasis_nhds_zero).mem_of_mem hpos) fun x hx ↦ ?_
    simp only [mem_ball_zero] at hx ⊢
    calc p x ≤ c * q x := hle x
      _ < c * (r / c) := ENNReal.mul_lt_mul_right hc0 hc hx
      _ = r := ENNReal.mul_div_cancel hc0 hc

/-- Monotonicity of induced topologies: `p ≤ q` implies `q.topology` is finer than `p.topology`. -/
theorem topology_anti {p q : ExtendedSeminorm 𝕜 X} (h : p ≤ q) :
    q.topology ≤ p.topology :=
  topology_le_of_le_mul ENNReal.one_ne_top fun x ↦ by simpa using h x

end Topology

end Basic

section RCLike

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- The open ball `p.ball 0 r` is convex over `ℝ`. -/
theorem convex_ball_zero [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    (p : ExtendedSeminorm 𝕜 X) (r : ℝ≥0∞) :
    Convex ℝ (p.ball 0 r) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ball_zero] at hx hy ⊢
  have h1 : p (a • x) = ENNReal.ofReal a * p x := by
    rw [← algebraMap_smul 𝕜 a x, p.map_smul_eq_mul, ← ofReal_norm,
      RCLike.norm_ofReal, abs_of_nonneg ha]
  have h2 : p (b • y) = ENNReal.ofReal b * p y := by
    rw [← algebraMap_smul 𝕜 b y, p.map_smul_eq_mul, ← ofReal_norm,
      RCLike.norm_ofReal, abs_of_nonneg hb]
  calc p (a • x + b • y) ≤ p (a • x) + p (b • y) := p.map_add_le_add _ _
    _ = ENNReal.ofReal a * p x + ENNReal.ofReal b * p y := by rw [h1, h2]
    _ < ENNReal.ofReal a * r + ENNReal.ofReal b * r := by
        by_cases ha0 : a = 0
        · subst ha0
          have hb1 : b = 1 := by linarith
          subst hb1
          simpa using hy
        · by_cases hb0 : b = 0
          · subst hb0
            have ha1 : a = 1 := by linarith
            subst ha1
            simpa using hx
          · have ha_pos : (0 : ℝ≥0∞) < ENNReal.ofReal a :=
              ENNReal.ofReal_pos.mpr (lt_of_le_of_ne ha (Ne.symm ha0))
            have hb_pos : (0 : ℝ≥0∞) < ENNReal.ofReal b :=
              ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hb (Ne.symm hb0))
            exact ENNReal.add_lt_add
              (ENNReal.mul_lt_mul_right ha_pos.ne' ENNReal.ofReal_ne_top hx)
              (ENNReal.mul_lt_mul_right hb_pos.ne' ENNReal.ofReal_ne_top hy)
    _ = (ENNReal.ofReal a + ENNReal.ofReal b) * r := (add_mul _ _ _).symm
    _ = r := by rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul]

/-- Over `𝕜 ∈ {ℝ, ℂ}`, an extended seminorm `p` is continuous under a group topology `τ` iff
`p.ball 0 1 ∈ 𝓝 0`. -/
theorem continuous_iff_ball_one_mem_nhds {τ : TopologicalSpace X}
    (hadd : @IsTopologicalAddGroup X τ _) (p : ExtendedSeminorm 𝕜 X) :
    @Continuous X ℝ≥0∞ τ _ p ↔ p.ball 0 1 ∈ @nhds X τ 0 := by
  rw [p.continuous_iff_forall_ball_mem_nhds hadd]
  constructor
  · intro h; exact h 1 zero_lt_one
  · intro h1 r hr
    by_cases hr_top : r = ⊤
    · subst hr_top
      exact Filter.mem_of_superset h1 fun x hx ↦ hx.trans ENNReal.one_lt_top
    · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hr_top
      obtain ⟨n, hn⟩ := exists_nat_gt (r.toReal)⁻¹
      have hn_pos : (0 : ℝ) < n := lt_trans (inv_pos.mpr hr_pos) hn
      have hn0 : (n : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (show n ≠ 0 by exact_mod_cast hn_pos.ne')
      have hmul_cont : @Continuous X X τ τ (fun x ↦ n • x) := by
        let _ : TopologicalSpace X := τ
        have _ : IsTopologicalAddGroup X := hadd
        exact continuous_nsmul n
      have hpre : (fun x : X ↦ n • x) ⁻¹' p.ball 0 1 ∈ @nhds X τ 0 := by
        let _ : TopologicalSpace X := τ
        have _ : IsTopologicalAddGroup X := hadd
        exact hmul_cont.continuousAt.preimage_mem_nhds (by simpa using h1)
      refine Filter.mem_of_superset hpre fun x hx ↦ ?_
      simp only [mem_preimage, mem_ball_zero] at hx ⊢
      have hnsmul : p (n • x) = (n : ℝ≥0∞) * p x := by
        rw [← Nat.cast_smul_eq_nsmul 𝕜 n x, p.map_smul_eq_mul, ← ofReal_norm,
          RCLike.norm_natCast, ENNReal.ofReal_natCast]
      rw [hnsmul] at hx
      have hpx_ne_top : p x ≠ ⊤ := by
        intro htop
        rw [htop, ENNReal.mul_top hn0] at hx
        exact hx.not_ge le_top
      have hreal : (n : ℝ) * (p x).toReal < 1 := by
        have hlt := (ENNReal.toReal_lt_toReal
          (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hpx_ne_top) ENNReal.one_ne_top).mpr hx
        simpa [ENNReal.toReal_mul] using hlt
      have hpx_lt : (p x).toReal < r.toReal := by
        have h1' : (p x).toReal < (n : ℝ)⁻¹ := by
          have := mul_lt_mul_of_pos_left hreal (inv_pos.mpr hn_pos)
          rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul, mul_one] at this
        have h2' : (n : ℝ)⁻¹ < r.toReal := (inv_lt_comm₀ hn_pos hr_pos).mpr hn
        exact h1'.trans h2'
      rw [← ENNReal.ofReal_toReal hpx_ne_top, ← ENNReal.ofReal_toReal hr_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hpx_lt

/-- The finite submodule `X_{fin}^p = {x ∈ X | p x < ⊤}` of an extended seminorm `p`. -/
def finiteSubmodule (p : ExtendedSeminorm 𝕜 X) : Submodule 𝕜 X where
  carrier := {x : X | p x < ⊤}
  zero_mem' := by simp
  add_mem' {x y} hx hy := lt_of_le_of_lt (p.map_add_le_add x y) (ENNReal.add_lt_top.mpr ⟨hx, hy⟩)
  smul_mem' a x hx := by
    change p (a • x) < ⊤
    rw [p.map_smul_eq_mul]
    exact ENNReal.mul_lt_top eNorm_lt_top hx

@[simp]
theorem mem_finiteSubmodule {p : ExtendedSeminorm 𝕜 X} {x : X} :
    x ∈ p.finiteSubmodule ↔ p x < ⊤ :=
  Iff.rfl

/-- `p.finiteSubmodule` is open in `p.topology`. -/
theorem isOpen_finiteSubmodule (p : ExtendedSeminorm 𝕜 X) :
    @IsOpen X p.topology (p.finiteSubmodule : Set X) := by
  let _ : TopologicalSpace X := p.topology
  rw [isOpen_iff_mem_nhds]
  intro x hx
  refine Filter.mem_of_superset ((p.hasBasis_nhds x).mem_of_mem zero_lt_one) fun y hy ↦ ?_
  change p y < ⊤
  have hle : p y ≤ p (y - x) + p x := by
    simpa [sub_add_cancel] using p.map_add_le_add (y - x) x
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hy.trans ENNReal.one_lt_top, hx⟩)

/-- The restriction of an extended seminorm `p` to its finite submodule is a real `Seminorm`. -/
noncomputable def toSeminormOnFinite (p : ExtendedSeminorm 𝕜 X) :
    Seminorm 𝕜 p.finiteSubmodule :=
  Seminorm.of (fun x ↦ (p x.1).toReal)
    (fun x y ↦ by
      have hx : p x.1 ≠ ⊤ := x.2.ne
      have hy : p y.1 ≠ ⊤ := y.2.ne
      calc (p (x.1 + y.1)).toReal ≤ (p x.1 + p y.1).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx, hy⟩) (p.map_add_le_add x.1 y.1)
        _ = (p x.1).toReal + (p y.1).toReal := ENNReal.toReal_add hx hy)
    (fun a x ↦ by
      change (p (a • x.1)).toReal = ‖a‖ * (p x.1).toReal
      rw [p.map_smul_eq_mul, ENNReal.toReal_mul, toReal_eNorm])

@[simp]
theorem toSeminormOnFinite_apply (p : ExtendedSeminorm 𝕜 X) (x : p.finiteSubmodule) :
    p.toSeminormOnFinite x = (p x.1).toReal :=
  rfl

/-- The subspace topology on `p.finiteSubmodule` induced by `p.topology` is generated by the
single seminorm `p.toSeminormOnFinite`. -/
theorem withSeminorms_toSeminormOnFinite (p : ExtendedSeminorm 𝕜 X) :
    @WithSeminorms 𝕜 p.finiteSubmodule Unit _ _ _
      (fun _ ↦ p.toSeminormOnFinite)
      (@instTopologicalSpaceSubtype X (· ∈ p.finiteSubmodule) p.topology) := by
  let _ : TopologicalSpace X := p.topology
  have _ : IsTopologicalAddGroup X := p.isTopologicalAddGroup
  refine SeminormFamily.withSeminorms_of_hasBasis (fun _ : Unit ↦ p.toSeminormOnFinite) ?_
  have hsub : (𝓝 (0 : p.finiteSubmodule)).HasBasis (fun r : ℝ≥0∞ ↦ 0 < r)
      (fun r ↦ Subtype.val ⁻¹' p.ball 0 r) := by
    rw [nhds_induced]
    exact (p.hasBasis_nhds_zero).comap Subtype.val
  refine hsub.to_hasBasis' ?_ ?_
  · intro r hr
    by_cases hr_top : r = ⊤
    · refine ⟨Set.univ, SeminormFamily.basisSets_univ_mem _, fun x _ ↦ ?_⟩
      simp only [mem_preimage, mem_ball_zero, hr_top]
      exact x.2
    · refine ⟨p.toSeminormOnFinite.ball 0 r.toReal,
        SeminormFamily.basisSets_singleton_mem (fun _ : Unit ↦ p.toSeminormOnFinite) ()
          (ENNReal.toReal_pos hr.ne' hr_top), fun x hx ↦ ?_⟩
      simp only [id_eq, Seminorm.mem_ball_zero, toSeminormOnFinite_apply] at hx
      simp only [mem_preimage, mem_ball_zero]
      rw [← ENNReal.ofReal_toReal x.2.ne, ← ENNReal.ofReal_toReal hr_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hr.ne' hr_top)).mpr hx
  · intro U hU
    rw [SeminormFamily.basisSets_iff] at hU
    rcases hU with ⟨s, r, hr, rfl⟩
    refine Filter.mem_of_superset (hsub.mem_of_mem (ENNReal.ofReal_pos.mpr hr)) fun x hx ↦ ?_
    simp only [mem_preimage, mem_ball_zero] at hx
    rcases s.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp [hr]
    · have hs_eq : s = {()} := by ext v; cases v; cases u; simp [hu]
      rw [hs_eq]
      simp only [id_eq, Finset.sup_singleton, Seminorm.mem_ball_zero, toSeminormOnFinite_apply]
      have hlt := (ENNReal.toReal_lt_toReal x.2.ne ENNReal.ofReal_ne_top).mpr hx
      simpa [ENNReal.toReal_ofReal hr.le] using hlt

/-- For a real-valued `Seminorm p`, `(ofSeminorm p).topology` coincides with the standard
seminorm topology `WithSeminorms (fun _ : Unit ↦ p)`. -/
theorem withSeminorms_ofSeminorm (p : Seminorm 𝕜 X) :
    @WithSeminorms 𝕜 X Unit _ _ _ (fun _ ↦ p) (ofSeminorm p).topology := by
  let _ : TopologicalSpace X := (ofSeminorm p).topology
  have _ : IsTopologicalAddGroup X := (ofSeminorm p).isTopologicalAddGroup
  refine SeminormFamily.withSeminorms_of_hasBasis (fun _ : Unit ↦ p) ?_
  refine (ofSeminorm p).hasBasis_nhds_zero.to_hasBasis' ?_ ?_
  · intro r hr
    by_cases hr_top : r = ⊤
    · refine ⟨Set.univ, SeminormFamily.basisSets_univ_mem _, fun x _ ↦ ?_⟩
      simp [hr_top]
    · refine ⟨p.ball 0 r.toReal,
        SeminormFamily.basisSets_singleton_mem (fun _ : Unit ↦ p) ()
          (ENNReal.toReal_pos hr.ne' hr_top), fun x hx ↦ ?_⟩
      simp only [id_eq, Seminorm.mem_ball_zero] at hx
      simp only [mem_ball_zero, ofSeminorm_apply]
      rw [← ENNReal.ofReal_toReal hr_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hr.ne' hr_top)).mpr hx
  · intro U hU
    rw [SeminormFamily.basisSets_iff] at hU
    rcases hU with ⟨s, r, hr, rfl⟩
    refine Filter.mem_of_superset
      ((ofSeminorm p).hasBasis_nhds_zero.mem_of_mem (ENNReal.ofReal_pos.mpr hr)) fun x hx ↦ ?_
    simp only [mem_ball_zero, ofSeminorm_apply] at hx
    rcases s.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp [hr]
    · have hs_eq : s = {()} := by ext v; cases v; cases u; simp [hu]
      rw [hs_eq]
      simp only [id_eq, Finset.sup_singleton, Seminorm.mem_ball_zero]
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mp hx

/-- The topology of a real-valued `Seminorm` `p` makes `X` a locally convex TVS. -/
theorem locallyConvexSpace_ofSeminorm [Module ℝ X] [IsScalarTower ℝ 𝕜 X] (p : Seminorm 𝕜 X) :
    @LocallyConvexSpace ℝ X _ _ _ _ (ofSeminorm p).topology := by
  let _ : TopologicalSpace X := (ofSeminorm p).topology
  exact (withSeminorms_ofSeminorm p).toLocallyConvexSpace

/-- For a real-valued `Seminorm` `p`, scalar multiplication is continuous under
`(ofSeminorm p).topology`. -/
theorem continuousSMul_ofSeminorm (p : Seminorm 𝕜 X) :
    @ContinuousSMul 𝕜 X _ _ (ofSeminorm p).topology := by
  let _ : TopologicalSpace X := (ofSeminorm p).topology
  exact (withSeminorms_ofSeminorm p).continuousSMul

/-- For any extended seminorm `p` over `𝕜 ∈ {ℝ, ℂ}`, scalar multiplication by a fixed scalar is
continuous under `p.topology`. -/
theorem continuousConstSMul (p : ExtendedSeminorm 𝕜 X) :
    @ContinuousConstSMul 𝕜 X p.topology _ := by
  let _ : TopologicalSpace X := p.topology
  refine ⟨fun c ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_⟩
  rw [ContinuousAt, (p.hasBasis_nhds (c • x)).tendsto_right_iff]
  intro r hr
  by_cases hc : c = 0
  · subst hc
    exact Filter.Eventually.of_forall fun y ↦ by simpa [ExtendedSeminorm.mem_ball] using hr
  · have hc0 : (‖c‖ₑ : ℝ≥0∞) ≠ 0 := by simp [hc]
    have hc_top : (‖c‖ₑ : ℝ≥0∞) ≠ ⊤ := eNorm_lt_top.ne
    have hdiv : 0 < r / ‖c‖ₑ := ENNReal.div_pos hr.ne' hc_top
    refine Filter.mem_of_superset ((p.hasBasis_nhds x).mem_of_mem hdiv) fun y hy ↦ ?_
    rw [ExtendedSeminorm.mem_ball] at hy
    rw [Set.mem_ofPred_eq, ExtendedSeminorm.mem_ball, ← smul_sub, p.map_smul_eq_mul]
    calc ‖c‖ₑ * p (y - x) < ‖c‖ₑ * (r / ‖c‖ₑ) := ENNReal.mul_lt_mul_right hc0 hc_top hy
      _ = r := ENNReal.mul_div_cancel hc0 hc_top

end RCLike

end ExtendedSeminorm

/-! ### Extended norms and extended Banach spaces -/

/-- An extended norm on a `𝕜`-vector space `X` is an extended seminorm `N` such that
`N x = 0 → x = 0`. -/
structure ExtendedNorm (𝕜 : Type*) (X : Type*) [SeminormedRing 𝕜] [AddCommGroup X]
    [Module 𝕜 X] extends ExtendedSeminorm 𝕜 X where
  /-- Definiteness: only `0` has extended norm `0`. -/
  eq_zero_of_map_eq_zero' : ∀ x : X, toFun x = 0 → x = 0

namespace ExtendedNorm

section Basic

variable {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- Coercion of an `ExtendedNorm` to a function `X → ℝ≥0∞`. -/
instance instFunLike : FunLike (ExtendedNorm 𝕜 X) X ℝ≥0∞ where
  coe N := N.toExtendedSeminorm
  coe_injective N M h := by
    cases N
    cases M
    congr
    exact DFunLike.ext' h

@[ext]
theorem ext {N M : ExtendedNorm 𝕜 X} (h : ∀ x, N x = M x) : N = M :=
  DFunLike.ext N M h

@[simp]
theorem coe_toExtendedSeminorm (N : ExtendedNorm 𝕜 X) (x : X) :
    N.toExtendedSeminorm x = N x :=
  rfl

/-- Definiteness of an extended norm. -/
theorem eq_zero_of_map_eq_zero (N : ExtendedNorm 𝕜 X) {x : X} (hx : N x = 0) : x = 0 :=
  N.eq_zero_of_map_eq_zero' x hx

@[simp]
theorem map_zero (N : ExtendedNorm 𝕜 X) : N 0 = 0 :=
  N.toExtendedSeminorm.map_zero

@[simp]
theorem map_eq_zero_iff (N : ExtendedNorm 𝕜 X) {x : X} : N x = 0 ↔ x = 0 :=
  ⟨N.eq_zero_of_map_eq_zero, fun h ↦ by subst h; exact N.map_zero⟩

section Metric

variable [NormOneClass 𝕜]

/-- The `EMetricSpace` structure induced by an extended norm `N`, with `edist x y = N (x - y)`. -/
@[instance_reducible]
noncomputable def toEMetricSpace (N : ExtendedNorm 𝕜 X) : EMetricSpace X where
  toPseudoEMetricSpace := N.toExtendedSeminorm.toPseudoEMetricSpace
  eq_of_edist_eq_zero h := sub_eq_zero.mp (N.eq_zero_of_map_eq_zero h)

/-- The topology induced by an extended norm `N` (equal to `N.toExtendedSeminorm.topology`). -/
@[instance_reducible]
noncomputable def topology (N : ExtendedNorm 𝕜 X) : TopologicalSpace X :=
  N.toExtendedSeminorm.topology

@[simp]
theorem topology_def (N : ExtendedNorm 𝕜 X) :
    N.topology = N.toExtendedSeminorm.topology :=
  rfl

theorem topology_eq_emetric (N : ExtendedNorm 𝕜 X) :
    N.topology = N.toEMetricSpace.toUniformSpace.toTopologicalSpace :=
  rfl

/-- Every extended normed space is Hausdorff. -/
theorem t2Space (N : ExtendedNorm 𝕜 X) : @T2Space X N.topology := by
  let _ : EMetricSpace X := N.toEMetricSpace
  infer_instance

/-- The bounded metric `d(x, y) = (min (N (x - y)) 1).toReal` induces the same uniform space
(hence same topology and completeness) as `N.toEMetricSpace`. -/
@[instance_reducible]
noncomputable def toBoundedMetricSpace (N : ExtendedNorm 𝕜 X) : MetricSpace X where
  dist x y := (min (N (x - y)) 1).toReal
  dist_self x := by simp
  dist_comm x y := by
    change (min (N.toExtendedSeminorm (x - y)) 1).toReal =
      (min (N.toExtendedSeminorm (y - x)) 1).toReal
    rw [N.toExtendedSeminorm.map_sub_rev]
  dist_triangle x y z := by
    have hfin1 : min (N (x - y)) 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hfin2 : min (N (y - z)) 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    rw [← ENNReal.toReal_add hfin1 hfin2]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) ?_
    by_cases h1 : N (x - y) ≤ 1
    · by_cases h2 : N (y - z) ≤ 1
      · rw [min_eq_left h1, min_eq_left h2]
        exact (min_le_left _ _).trans (N.toExtendedSeminorm.map_sub_le_map_sub_add_map_sub x y z)
      · rw [min_eq_right (le_of_not_ge h2)]
        exact (min_le_right _ _).trans le_add_self
    · rw [min_eq_right (le_of_not_ge h1)]
      exact (min_le_right _ _).trans le_self_add
  eq_of_dist_eq_zero {x y} h := by
    have hfin : min (N (x - y)) 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have h0 : min (N (x - y)) 1 = 0 := (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right hfin
    have hN0 : N (x - y) = 0 := by
      rcases min_eq_iff.mp h0 with ⟨hleft, _⟩ | ⟨hright, _⟩
      · exact hleft
      · exact absurd hright one_ne_zero
    exact sub_eq_zero.mp (N.eq_zero_of_map_eq_zero hN0)
  edist x y := min (N (x - y)) 1
  edist_dist x y := by
    have hfin : min (N (x - y)) 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    exact (ENNReal.ofReal_toReal hfin).symm

/-- The bounded metric `N.toBoundedMetricSpace` has the exact same uniformity as
`N.toEMetricSpace`. -/
theorem toBoundedMetricSpace_uniformSpace_eq (N : ExtendedNorm 𝕜 X) :
    N.toBoundedMetricSpace.toUniformSpace = N.toEMetricSpace.toUniformSpace := by
  apply UniformSpace.ext
  have h1 := @uniformity_basis_edist X N.toEMetricSpace.toPseudoEMetricSpace
  have h2 := @Metric.uniformity_basis_dist X N.toBoundedMetricSpace.toPseudoMetricSpace
  refine le_antisymm ?_ ?_
  · rw [h1.ge_iff]
    intro ε hε
    rw [h2.mem_iff]
    refine ⟨(min ε 1).toReal, ENNReal.toReal_pos (lt_min hε zero_lt_one).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)), fun ⟨x, y⟩ hxy ↦ ?_⟩
    change (min (N (x - y)) 1).toReal < (min ε 1).toReal at hxy
    have hfin_lhs : min (N (x - y)) 1 ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hfin_rhs : min ε 1 ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hlt : min (N (x - y)) 1 < min ε 1 :=
      (ENNReal.toReal_lt_toReal hfin_lhs hfin_rhs).mp hxy
    have hlt1 : min (N (x - y)) 1 < 1 := lt_of_lt_of_le hlt (min_le_right _ _)
    have hN_lt1 : N (x - y) < 1 := by
      by_contra hge
      rw [min_eq_right (le_of_not_gt hge)] at hlt1
      exact hlt1.false
    rw [min_eq_left hN_lt1.le] at hlt
    exact lt_of_lt_of_le hlt (min_le_left _ _)
  · rw [h2.ge_iff]
    intro ε hε
    rw [h1.mem_iff]
    refine ⟨ENNReal.ofReal ε, ENNReal.ofReal_pos.mpr hε, fun ⟨x, y⟩ hxy ↦ ?_⟩
    change (min (N (x - y)) 1).toReal < ε
    have hfin : min (N (x - y)) 1 ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hlt : min (N (x - y)) 1 < ENNReal.ofReal ε :=
      lt_of_le_of_lt (min_le_left _ _) hxy
    have hreal := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hlt
    simpa [ENNReal.toReal_ofReal hε.le] using hreal

/-- An extended Banach space (a complete extended normed space) is a Baire space. -/
theorem baireSpace (N : ExtendedNorm 𝕜 X)
    (hcomp : @CompleteSpace X N.toEMetricSpace.toUniformSpace) :
    @BaireSpace X N.topology := by
  have heq : N.toBoundedMetricSpace.toUniformSpace = N.toEMetricSpace.toUniformSpace :=
    N.toBoundedMetricSpace_uniformSpace_eq
  have hcomp_m : @CompleteSpace X N.toBoundedMetricSpace.toUniformSpace := heq.symm ▸ hcomp
  have htop : N.toBoundedMetricSpace.toUniformSpace.toTopologicalSpace = N.topology := by
    rw [heq]; rfl
  rw [← htop]
  let _ : MetricSpace X := N.toBoundedMetricSpace
  have _ : CompleteSpace X := hcomp_m
  exact BaireSpace.of_completelyPseudoMetrizable

end Metric

end Basic

section OfNormed

/-- Convert an ordinary `NormedAddCommGroup` / `NormedSpace` into an `ExtendedNorm`. -/
noncomputable def ofNormedSpace (𝕜 X : Type*) [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : ExtendedNorm 𝕜 X where
  toExtendedSeminorm := ExtendedSeminorm.ofSeminorm (normSeminorm 𝕜 X)
  eq_zero_of_map_eq_zero' x hx := by
    change ENNReal.ofReal ‖x‖ = 0 at hx
    exact norm_le_zero_iff.mp (ENNReal.ofReal_eq_zero.mp hx)

@[simp]
theorem ofNormedSpace_apply (𝕜 X : Type*) [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (x : X) :
    ofNormedSpace 𝕜 X x = ‖x‖ₑ := by
  change ENNReal.ofReal ‖x‖ = ‖x‖ₑ
  exact ofReal_norm x

end OfNormed

section RCLike

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- The `Norm` instance on `N.toExtendedSeminorm.finiteSubmodule`. -/
@[instance_reducible]
noncomputable def toNormOnFinite (N : ExtendedNorm 𝕜 X) :
    Norm N.toExtendedSeminorm.finiteSubmodule :=
  ⟨fun x ↦ (N x.1).toReal⟩

/-- The `NormedSpace.Core` on `N.toExtendedSeminorm.finiteSubmodule`. -/
theorem toNormedSpaceCoreOnFinite (N : ExtendedNorm 𝕜 X) :
    let _ : Norm N.toExtendedSeminorm.finiteSubmodule := N.toNormOnFinite
    NormedSpace.Core 𝕜 N.toExtendedSeminorm.finiteSubmodule :=
  let _ : Norm N.toExtendedSeminorm.finiteSubmodule := N.toNormOnFinite
  { norm_nonneg := fun _ ↦ ENNReal.toReal_nonneg
    norm_eq_zero_iff := fun x ↦ by
      change (N x.1).toReal = 0 ↔ x = 0
      have hfin : N x.1 ≠ ⊤ := x.2.ne
      rw [ENNReal.toReal_eq_zero_iff]
      constructor
      · rintro (h0 | htop)
        · exact Subtype.ext (N.eq_zero_of_map_eq_zero h0)
        · exact absurd htop hfin
      · rintro rfl
        exact Or.inl N.map_zero
    norm_smul := fun a x ↦ by
      change (N.toExtendedSeminorm (a • x.1)).toReal = ‖a‖ * (N.toExtendedSeminorm x.1).toReal
      rw [N.toExtendedSeminorm.map_smul_eq_mul, ENNReal.toReal_mul, toReal_eNorm]
    norm_triangle := fun x y ↦ by
      change (N (x.1 + y.1)).toReal ≤ (N x.1).toReal + (N y.1).toReal
      have hx : N x.1 ≠ ⊤ := x.2.ne
      have hy : N y.1 ≠ ⊤ := y.2.ne
      calc (N (x.1 + y.1)).toReal ≤ (N x.1 + N y.1).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx, hy⟩)
              (N.toExtendedSeminorm.map_add_le_add x.1 y.1)
        _ = (N x.1).toReal + (N y.1).toReal := ENNReal.toReal_add hx hy }

/-- The finite subspace of an extended normed space `N` carries a canonical `NormedAddCommGroup`. -/
@[instance_reducible]
noncomputable def toNormedAddCommGroupOnFinite (N : ExtendedNorm 𝕜 X) :
    NormedAddCommGroup N.toExtendedSeminorm.finiteSubmodule :=
  let _ : Norm N.toExtendedSeminorm.finiteSubmodule := N.toNormOnFinite
  NormedAddCommGroup.ofCore (𝕜 := 𝕜) N.toNormedSpaceCoreOnFinite

/-- The `NormedSpace` structure on `N.toExtendedSeminorm.finiteSubmodule`. -/
@[instance_reducible]
noncomputable def toNormedSpaceOnFinite (N : ExtendedNorm 𝕜 X) :
    @NormedSpace 𝕜 N.toExtendedSeminorm.finiteSubmodule _
      N.toNormedAddCommGroupOnFinite.toSeminormedAddCommGroup :=
  let _ : Norm N.toExtendedSeminorm.finiteSubmodule := N.toNormOnFinite
  let _ : NormedAddCommGroup N.toExtendedSeminorm.finiteSubmodule := N.toNormedAddCommGroupOnFinite
  NormedSpace.ofCore N.toNormedSpaceCoreOnFinite

end RCLike

end ExtendedNorm

/-! ### Extended Minkowski functional -/

section MinkowskiFunctional

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X]

/-- The extended Minkowski functional `ρ_U(x) = inf {λ > 0 : x ∈ λ U}` valued in `[0, ∞]`. -/
noncomputable def extendedGauge (U : Set X) (x : X) : ℝ≥0∞ :=
  ⨅ (t : ℝ) (_ : 0 < t) (_ : x ∈ t • U), ENNReal.ofReal t

theorem extendedGauge_def (U : Set X) (x : X) :
    extendedGauge U x = ⨅ (t : ℝ) (_ : 0 < t) (_ : x ∈ t • U), ENNReal.ofReal t :=
  rfl

theorem extendedGauge_le_of_mem {U : Set X} {x : X} {t : ℝ} (ht : 0 < t) (hx : x ∈ t • U) :
    extendedGauge U x ≤ ENNReal.ofReal t :=
  iInf₂_le_of_le t ht (iInf_le _ hx)

theorem extendedGauge_le_one_of_mem {U : Set X} {x : X} (hx : x ∈ U) :
    extendedGauge U x ≤ 1 := by
  simpa using extendedGauge_le_of_mem zero_lt_one (by simpa using hx)

theorem exists_lt_of_extendedGauge_lt {U : Set X} {x : X} {r : ℝ≥0∞}
    (h : extendedGauge U x < r) :
    ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal t < r ∧ x ∈ t • U := by
  simp only [extendedGauge, iInf_lt_iff] at h
  rcases h with ⟨t, ht, hx, htr⟩
  exact ⟨t, ht, htr, hx⟩

/-- Monotonicity of `extendedGauge`: `U ⊆ V → ρ_V ≤ ρ_U`. -/
theorem extendedGauge_anti {U V : Set X} (hUV : U ⊆ V) (x : X) :
    extendedGauge V x ≤ extendedGauge U x := by
  refine le_iInf fun t ↦ le_iInf fun ht ↦ le_iInf fun hx ↦ ?_
  exact extendedGauge_le_of_mem ht (smul_set_mono hUV hx)

/-- If `0 ∈ U`, then `extendedGauge U 0 = 0`. -/
theorem extendedGauge_zero {U : Set X} (h0 : (0 : X) ∈ U) : extendedGauge U 0 = 0 := by
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  have hmem : (0 : X) ∈ (ε : ℝ) • U := ⟨0, h0, smul_zero _⟩
  exact (extendedGauge_le_of_mem (NNReal.coe_pos.mpr hε) hmem).trans (by simp)

/-- If `U` is `𝕜`-balanced, then `ρ_U(x) < 1 → x ∈ U`. -/
theorem mem_of_extendedGauge_lt_one {U : Set X} (hbal : Balanced 𝕜 U)
    {x : X} (hx : extendedGauge U x < 1) : x ∈ U := by
  obtain ⟨t, ht, ht1, ⟨u, hu, rfl⟩⟩ := exists_lt_of_extendedGauge_lt hx
  have ht_lt1 : t < 1 := (ENNReal.ofReal_lt_one).mp ht1
  have hnorm : ‖(t : 𝕜)‖ ≤ 1 := by
    rw [RCLike.norm_ofReal, abs_of_pos ht]
    exact ht_lt1.le
  change t • u ∈ U
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) t u]
  exact hbal (t : 𝕜) hnorm (smul_mem_smul_set hu)

/-- If `U` is `𝕜`-balanced, then `x ∈ r • U` whenever `extendedGauge U x < ENNReal.ofReal r`
for `0 < r`. -/
theorem mem_smul_of_extendedGauge_lt {U : Set X} (hbal : Balanced 𝕜 U)
    {x : X} {r : ℝ} (hr : 0 < r) (hx : extendedGauge U x < ENNReal.ofReal r) :
    x ∈ r • U := by
  obtain ⟨t, ht, htr, ⟨u, hu, rfl⟩⟩ := exists_lt_of_extendedGauge_lt hx
  have ht_lt : t < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp htr
  refine ⟨(t / r) • u, ?_, ?_⟩
  · have hnorm : ‖((t / r : ℝ) : 𝕜)‖ ≤ 1 := by
      rw [RCLike.norm_ofReal, abs_of_nonneg (div_nonneg ht.le hr.le)]
      exact (div_le_one hr).mpr ht_lt.le
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) (t / r) u]
    exact hbal ((t / r : ℝ) : 𝕜) hnorm (smul_mem_smul_set hu)
  · change r • ((t / r) • u) = t • u
    rw [smul_smul, mul_div_cancel₀ _ hr.ne']

/-- Homogeneity of `extendedGauge U` for `𝕜`-balanced sets `U` containing `0`. -/
theorem extendedGauge_smul {U : Set X} (hbal : Balanced 𝕜 U) (h0 : (0 : X) ∈ U) (a : 𝕜) (x : X) :
    extendedGauge U (a • x) = ‖a‖ₑ * extendedGauge U x := by
  by_cases ha : a = 0
  · subst ha
    simp [extendedGauge_zero h0]
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hle : ∀ (c : 𝕜) (y : X), c ≠ 0 →
        extendedGauge U (c • y) ≤ ‖c‖ₑ * extendedGauge U y := by
      intro c y hc
      have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [extendedGauge_def U y, ENNReal.mul_iInf (by simp)]
      refine le_iInf fun t ↦ ?_
      by_cases ht : 0 < t
      · simp only [ht, ciInf_unique]
        by_cases hy : y ∈ t • U
        · simp only [hy, ciInf_unique]
          rcases hy with ⟨u, hu, rfl⟩
          have hct : 0 < ‖c‖ * t := mul_pos hc_pos ht
          have hunit : ‖(c / (‖c‖ : 𝕜))‖ = 1 := by
            rw [norm_div, RCLike.norm_ofReal, abs_of_pos hc_pos, div_self hc_pos.ne']
          have hmem : c • (t • u) ∈ (‖c‖ * t) • U := by
            refine ⟨(c / (‖c‖ : 𝕜)) • u, hbal _ hunit.le (smul_mem_smul_set hu), ?_⟩
            change (‖c‖ * t) • ((c / (‖c‖ : 𝕜)) • u) = c • (t • u)
            rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) (‖c‖ * t), smul_smul,
              RCLike.real_smul_eq_coe_smul (K := 𝕜) t u, smul_smul]
            congr 1
            have hcoe_ne : (‖c‖ : 𝕜) ≠ 0 := by exact_mod_cast hc_pos.ne'
            push_cast
            field_simp [hcoe_ne]
          calc extendedGauge U (c • (t • u)) ≤ ENNReal.ofReal (‖c‖ * t) :=
                extendedGauge_le_of_mem hct hmem
            _ = ‖c‖ₑ * ENNReal.ofReal t := by
                rw [ENNReal.ofReal_mul hc_pos.le, ofReal_norm]
        · simp [hy, ENNReal.mul_top (by simp [hc] : ‖c‖ₑ ≠ 0)]
      · simp [ht, ENNReal.mul_top (by simp [hc] : ‖c‖ₑ ≠ 0)]
    refine le_antisymm (hle a x ha) ?_
    have h2 := hle a⁻¹ (a • x) (inv_ne_zero ha)
    rw [inv_smul_smul₀ ha] at h2
    have hmul := mul_le_mul_right h2 ‖a‖ₑ
    have hcancel : ‖a‖ₑ * ‖a⁻¹‖ₑ = 1 := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg a), norm_inv,
        mul_inv_cancel₀ ha_pos.ne', ENNReal.ofReal_one]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul

/-- Subadditivity of `extendedGauge U` for `ℝ`-convex sets `U`. -/
theorem extendedGauge_add_le {U : Set X} (hconv : Convex ℝ U) (x y : X) :
    extendedGauge U (x + y) ≤ extendedGauge U x + extendedGauge U y := by
  by_cases hx : extendedGauge U x = ⊤
  · simp [hx]
  by_cases hy : extendedGauge U y = ⊤
  · simp [hy]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_pos.mpr hε).ne'
  obtain ⟨s, hs0, hsr, ⟨u, hu, rfl⟩⟩ := exists_lt_of_extendedGauge_lt
    (ENNReal.lt_add_right hx hε2.ne')
  obtain ⟨t, ht0, htr, ⟨v, hv, rfl⟩⟩ := exists_lt_of_extendedGauge_lt
    (ENNReal.lt_add_right hy hε2.ne')
  have hst : 0 < s + t := add_pos hs0 ht0
  have hmem : s • u + t • v ∈ (s + t) • U := by
    refine ⟨(s / (s + t)) • u + (t / (s + t)) • v,
      hconv hu hv (div_nonneg hs0.le hst.le) (div_nonneg ht0.le hst.le)
        (by rw [← add_div, div_self hst.ne']), ?_⟩
    change (s + t) • ((s / (s + t)) • u + (t / (s + t)) • v) = s • u + t • v
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hst.ne', mul_div_cancel₀ _ hst.ne']
  calc extendedGauge U (s • u + t • v) ≤ ENNReal.ofReal (s + t) :=
        extendedGauge_le_of_mem hst hmem
    _ = ENNReal.ofReal s + ENNReal.ofReal t := ENNReal.ofReal_add hs0.le ht0.le
    _ ≤ (extendedGauge U (s • u) + (ε : ℝ≥0∞) / 2) +
          (extendedGauge U (t • v) + (ε : ℝ≥0∞) / 2) :=
        add_le_add hsr.le htr.le
    _ = extendedGauge U (s • u) + extendedGauge U (t • v) +
          ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by
        abel
    _ = extendedGauge U (s • u) + extendedGauge U (t • v) + ε := by
        rw [ENNReal.add_halves]

/-- The Minkowski functional `ρ_U` of an absolutely convex subset `U ⊆ X` containing `0` as an
`ExtendedSeminorm 𝕜 X`. -/
noncomputable def minkowskiExtendedSeminorm {U : Set X} (h0 : (0 : X) ∈ U)
    (hbal : Balanced 𝕜 U) (hconv : Convex ℝ U) : ExtendedSeminorm 𝕜 X where
  toFun := extendedGauge U
  map_smul' := extendedGauge_smul hbal h0
  map_add_le' := extendedGauge_add_le hconv

@[simp]
theorem minkowskiExtendedSeminorm_apply {U : Set X} (h0 : (0 : X) ∈ U)
    (hbal : Balanced 𝕜 U) (hconv : Convex ℝ U) (x : X) :
    minkowskiExtendedSeminorm h0 hbal hconv x = extendedGauge U x :=
  rfl

/-- If `U` is `ℝ`-absorbing, then `extendedGauge U x` is finite and agrees with Mathlib's
`ENNReal.ofReal (gauge U x)`. -/
theorem extendedGauge_eq_ofReal_gauge {U : Set X} (habs : Absorbent ℝ U) (x : X) :
    extendedGauge U x = ENNReal.ofReal (gauge U x) := by
  have hne : {r : ℝ | 0 < r ∧ x ∈ r • U}.Nonempty := habs.gauge_set_nonempty
  refine le_antisymm ?_ ?_
  · rw [gauge_def]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hlt : sInf {r : ℝ | 0 < r ∧ x ∈ r • U} < sInf {r : ℝ | 0 < r ∧ x ∈ r • U} + ε := by
      linarith [NNReal.coe_pos.mpr hε]
    obtain ⟨t, ⟨ht0, htx⟩, htle⟩ := exists_lt_of_csInf_lt hne hlt
    calc extendedGauge U x ≤ ENNReal.ofReal t := extendedGauge_le_of_mem ht0 htx
      _ ≤ ENNReal.ofReal (sInf {r : ℝ | 0 < r ∧ x ∈ r • U} + ε) :=
            ENNReal.ofReal_le_ofReal htle.le
      _ = ENNReal.ofReal (sInf {r : ℝ | 0 < r ∧ x ∈ r • U}) + ε := by
            rw [ENNReal.ofReal_add (le_csInf hne fun r hr ↦ hr.1.le) (NNReal.coe_nonneg ε),
              ENNReal.ofReal_coe_nnreal]
  · refine le_iInf fun t ↦ le_iInf fun ht ↦ le_iInf fun hx ↦ ?_
    exact ENNReal.ofReal_le_ofReal (gauge_le_of_mem ht.le hx)

/-- The unit-ball inclusions for the Minkowski functional:
`{x | ρ_U(x) < 1} ⊆ U ⊆ {x | ρ_U(x) ≤ 1}`. -/
theorem minkowskiExtendedSeminorm_ball_subset {U : Set X} (h0 : (0 : X) ∈ U)
    (hbal : Balanced 𝕜 U) (hconv : Convex ℝ U) :
    (minkowskiExtendedSeminorm h0 hbal hconv).ball 0 1 ⊆ U ∧
      U ⊆ {x : X | minkowskiExtendedSeminorm h0 hbal hconv x ≤ 1} := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ extendedGauge_le_one_of_mem hx⟩
  rw [ExtendedSeminorm.mem_ball_zero, minkowskiExtendedSeminorm_apply] at hx
  exact mem_of_extendedGauge_lt_one hbal hx

/-- Characterization of continuity of `minkowskiExtendedSeminorm`: in a topological additive group,
`ρ_U` is continuous iff `U ∈ 𝓝 0`. -/
theorem continuous_minkowskiExtendedSeminorm_iff [TopologicalSpace X] [IsTopologicalAddGroup X]
    {U : Set X} (h0 : (0 : X) ∈ U) (hbal : Balanced 𝕜 U) (hconv : Convex ℝ U) :
    Continuous (minkowskiExtendedSeminorm h0 hbal hconv) ↔ U ∈ 𝓝 (0 : X) := by
  rw [(minkowskiExtendedSeminorm h0 hbal hconv).continuous_iff_ball_one_mem_nhds inferInstance]
  constructor
  · intro hball
    exact Filter.mem_of_superset hball (minkowskiExtendedSeminorm_ball_subset h0 hbal hconv).1
  · intro hU
    have hmul : Continuous (fun x : X ↦ (2 : ℕ) • x) := continuous_nsmul 2
    have hpre : (fun x : X ↦ (2 : ℕ) • x) ⁻¹' U ∈ 𝓝 (0 : X) :=
      hmul.continuousAt.preimage_mem_nhds (by simpa using hU)
    refine Filter.mem_of_superset hpre fun x hx ↦ ?_
    simp only [mem_preimage] at hx
    rw [ExtendedSeminorm.mem_ball_zero, minkowskiExtendedSeminorm_apply]
    have hmem : x ∈ ((1 / 2 : ℝ)) • U := by
      refine ⟨(2 : ℕ) • x, hx, ?_⟩
      change (1 / 2 : ℝ) • ((2 : ℕ) • x) = x
      rw [← Nat.cast_smul_eq_nsmul ℝ 2 x, smul_smul]
      norm_num
    calc extendedGauge U x ≤ ENNReal.ofReal (1 / 2) :=
          extendedGauge_le_of_mem (by norm_num) hmem
      _ < 1 := by norm_num

end MinkowskiFunctional

end Papers.arxiv_2208_00389
