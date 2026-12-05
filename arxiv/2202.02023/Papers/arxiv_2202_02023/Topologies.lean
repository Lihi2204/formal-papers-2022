module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tarun Kumar Chauhan, Varun Jindal,
   "Cardinal Functions, Bornologies and Strong Whitney convergence", arXiv:2202.02023 (v1),
   https://arxiv.org/abs/2202.02023. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Bornology.Base
public import PaperLib.Topology.Bornology.Order
public import PaperLib.Topology.Homeomorph.Homogeneous
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import Mathlib.Topology.UrysohnsLemma

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.UniformFilterBasis
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Positive Continuous Functions and Bornology Convergence Topologies on $C(X, \mathbb{R})$

Foundational function-space infrastructure for `arXiv:2202.02023v1` proved under standard Lean
axioms: strictly positive continuous real-valued functions `PosContinuousMap X` ($C^+(X)$),
entourages and balls for uniform, Whitney, strong uniform, and strong Whitney convergence on a
bornology (`\tau_{\mathcal{B}}`, `\tau_{\mathcal{B}}^w`, `\tau_{\mathcal{B}}^s`,
`\tau_{\mathcal{B}}^{sw}`, and `\tau^w`), additive uniform/topological group structures, topology
inclusions, compact-enlargement boundedness, closed-discrete sequence extraction, and positive
continuous extension from `$C$-embedded` subsets.

## Main declarations

- `Papers.arxiv_2202_02023.PosContinuousMap`, `Papers.arxiv_2202_02023.divPos`
- `Papers.arxiv_2202_02023.uniformEntourage`, `Papers.arxiv_2202_02023.whitneyEntourage`,
  `Papers.arxiv_2202_02023.strongUniformEntourage`,
  `Papers.arxiv_2202_02023.strongWhitneyEntourage`,
  `Papers.arxiv_2202_02023.uniformBall`, `Papers.arxiv_2202_02023.whitneyBall`,
  `Papers.arxiv_2202_02023.strongUniformBall`, `Papers.arxiv_2202_02023.strongWhitneyBall`
- `Papers.arxiv_2202_02023.bornologyUniformSpace`, `Papers.arxiv_2202_02023.tauB`,
  `Papers.arxiv_2202_02023.whitneyBornologyUniformSpace`, `Papers.arxiv_2202_02023.tauBw`,
  `Papers.arxiv_2202_02023.whitneyUniformSpace`, `Papers.arxiv_2202_02023.tauW`,
  `Papers.arxiv_2202_02023.strongUniformBornologyUniformSpace`,
  `Papers.arxiv_2202_02023.tauBs`,
  `Papers.arxiv_2202_02023.strongWhitneyBornologyUniformSpace`,
  `Papers.arxiv_2202_02023.tauBsw`
- `Papers.arxiv_2202_02023.tauBs_le_tauB`, `Papers.arxiv_2202_02023.tauBsw_le_tauBs`,
  `Papers.arxiv_2202_02023.tauBw_le_tauB`, `Papers.arxiv_2202_02023.tauBsw_le_tauBw`,
  `Papers.arxiv_2202_02023.tauW_le_tauBsw`
- `Papers.arxiv_2202_02023.isBounded_image_of_isCompact_continuous`,
  `Papers.arxiv_2202_02023.exists_closed_discrete_nat_of_not_isCompact_closed`,
  `Papers.arxiv_2202_02023.IsCEmbedded`,
  `Papers.arxiv_2202_02023.exists_posContinuousMap_eq_on_isCEmbedded`

## Source correspondence

- Source paper: `arXiv:2202.02023v1` (`Cardinal_Functions_bornologies_SWC.tex`).
- Preliminaries L111–136: `PosContinuousMap`, `uniformEntourage`, `whitneyEntourage`,
  `strongUniformEntourage`, `strongWhitneyEntourage`, `tauB`, `tauBw`, `tauW`, `tauBs`, `tauBsw`,
  `tauBs_le_tauB`, `tauBsw_le_tauBs`, `tauBw_le_tauB`, `tauBsw_le_tauBw`, `tauW_le_tauBsw`.
-  (L262):
  `isBounded_image_of_isCompact_continuous`.
-  (L339): `IsCEmbedded`,
  `exists_posContinuousMap_eq_on_isCEmbedded`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Set Topology
open scoped Pointwise Uniformity

namespace Papers.arxiv_2202_02023

/-! ### Positive Continuous Functions (`C^+(X)`) -/

/-- The type `C^+(X)` of strictly positive continuous real-valued functions on `X`. -/
structure PosContinuousMap (X : Type*) [TopologicalSpace X] where
  /-- Underlying continuous real-valued function. -/
  toContinuousMap : C(X, ℝ)
  /-- Strict positivity at every point of `X`. -/
  pos : ∀ x, 0 < toContinuousMap x

namespace PosContinuousMap

/-- Constant positive continuous function on `X`. -/
def const (X : Type*) [TopologicalSpace X] (c : ℝ) (hc : 0 < c) : PosContinuousMap X :=
  ⟨ContinuousMap.const X c, fun _ ↦ hc⟩

section Basic
variable {X : Type*} [TopologicalSpace X]

/-- Coercion of `PosContinuousMap X` to functions `X → ℝ`. -/
instance instFunLike : FunLike (PosContinuousMap X) X ℝ where
  coe f := f.toContinuousMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
/-- Continuity class instance for `PosContinuousMap X`. -/
instance instContinuousMapClass : ContinuousMapClass (PosContinuousMap X) X ℝ where
  map_continuous f := f.toContinuousMap.continuous

/-- Pointwise extensionality for positive continuous functions. -/
@[ext] theorem ext {f g : PosContinuousMap X} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h
/-- The underlying `ContinuousMap` projection on `PosContinuousMap X` is injective. -/
theorem toContinuousMap_injective :
    Function.Injective (toContinuousMap : PosContinuousMap X → C(X, ℝ)) :=
  fun f g h ↦ by cases f; cases g; cases h; rfl
@[simp] theorem coe_mk (f : C(X, ℝ)) (hf : ∀ x, 0 < f x) : ⇑(mk f hf) = f := rfl
theorem toContinuousMap_apply (f : PosContinuousMap X) (x : X) : f.toContinuousMap x = f x := rfl
/-- Every `f : PosContinuousMap X` takes strictly positive values at every point. -/
theorem apply_pos (f : PosContinuousMap X) (x : X) : 0 < f x := f.pos x
/-- Every `f : PosContinuousMap X` takes nonnegative values at every point. -/
theorem apply_nonneg (f : PosContinuousMap X) (x : X) : 0 ≤ f x := (f.pos x).le
/-- Every `f : PosContinuousMap X` is nonzero at every point. -/
theorem apply_ne_zero (f : PosContinuousMap X) (x : X) : f x ≠ 0 := (f.pos x).ne'
@[simp] theorem toContinuousMap_const (c : ℝ) (hc : 0 < c) :
    (const X c hc).toContinuousMap = ContinuousMap.const X c := by rfl
@[simp] theorem const_apply (c : ℝ) (hc : 0 < c) (x : X) : const X c hc x = c := by rfl

/-- Pointwise halving `x ↦ f x / 2` on `PosContinuousMap X`. -/
def half (f : PosContinuousMap X) : PosContinuousMap X :=
  ⟨⟨fun x ↦ f x / 2, (map_continuous f).div_const 2⟩, fun x ↦ half_pos (f.pos x)⟩
@[simp] theorem half_apply (f : PosContinuousMap X) (x : X) : f.half x = f x / 2 := by rfl

/-- Pointwise reciprocal `x ↦ (f x)⁻¹` on `PosContinuousMap X`. -/
def inv (f : PosContinuousMap X) : PosContinuousMap X :=
  ⟨⟨fun x ↦ (f x)⁻¹, (map_continuous f).inv₀ f.apply_ne_zero⟩, fun x ↦ inv_pos.mpr (f.pos x)⟩
@[simp] theorem inv_apply (f : PosContinuousMap X) (x : X) : f.inv x = (f x)⁻¹ := by rfl
@[simp] theorem inv_inv (f : PosContinuousMap X) : f.inv.inv = f := by ext x; simp

/-- Pointwise minimum of two positive continuous functions. -/
def min (f g : PosContinuousMap X) : PosContinuousMap X :=
  ⟨⟨fun x ↦ Min.min (f x) (g x), (map_continuous f).min (map_continuous g)⟩,
    fun x ↦ lt_min (f.pos x) (g.pos x)⟩
@[simp] theorem min_apply (f g : PosContinuousMap X) (x : X) :
    (f.min g) x = Min.min (f x) (g x) := by rfl

/-- Positive continuous function `x ↦ 1 + |g x|` dominating `g : C(X, ℝ)`. -/
def oneAddAbs (g : C(X, ℝ)) : PosContinuousMap X :=
  ⟨⟨fun x ↦ 1 + |g x|, continuous_const.add g.continuous.abs⟩,
    fun x ↦ add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg (g x))⟩
@[simp] theorem oneAddAbs_apply (g : C(X, ℝ)) (x : X) : oneAddAbs g x = 1 + |g x| := by rfl
/-- Every `g : C(X, ℝ)` is bounded above pointwise by `oneAddAbs g`. -/
theorem le_oneAddAbs (g : C(X, ℝ)) (x : X) : g x ≤ oneAddAbs g x :=
  (le_abs_self (g x)).trans (by simp only [oneAddAbs_apply]; linarith)
/-- Strict pointwise bound `|g x| < oneAddAbs g x`. -/
theorem abs_lt_oneAddAbs (g : C(X, ℝ)) (x : X) : |g x| < oneAddAbs g x := by
  simp only [oneAddAbs_apply]; linarith
/-- Pointwise lower bound `1 ≤ oneAddAbs g x`. -/
theorem one_le_oneAddAbs (g : C(X, ℝ)) (x : X) : 1 ≤ oneAddAbs g x :=
  le_add_of_nonneg_right (abs_nonneg (g x))

/-- Pointwise product of two positive continuous functions. -/
def mul (f g : PosContinuousMap X) : PosContinuousMap X :=
  ⟨f.toContinuousMap * g.toContinuousMap, fun x ↦ mul_pos (f.pos x) (g.pos x)⟩
@[simp] theorem mul_apply (f g : PosContinuousMap X) (x : X) : (f.mul g) x = f x * g x := by rfl

/-- Pointwise quotient of two positive continuous functions. -/
def div (f g : PosContinuousMap X) : PosContinuousMap X :=
  ⟨⟨fun x ↦ f x / g x, (map_continuous f).div (map_continuous g) g.apply_ne_zero⟩,
    fun x ↦ div_pos (f.pos x) (g.pos x)⟩
@[simp] theorem div_apply (f g : PosContinuousMap X) (x : X) : (f.div g) x = f x / g x := by rfl

/-- Restriction of a positive continuous function to a subset `s : Set X`. -/
def restrict (s : Set X) (f : PosContinuousMap X) : PosContinuousMap s :=
  ⟨f.toContinuousMap.restrict s, fun x ↦ f.pos x.1⟩
@[simp] theorem toContinuousMap_restrict (s : Set X) (f : PosContinuousMap X) :
    (f.restrict s).toContinuousMap = f.toContinuousMap.restrict s := by rfl
@[simp] theorem restrict_apply (s : Set X) (f : PosContinuousMap X) (x : s) :
    f.restrict s x = f x := by rfl

end Basic
end PosContinuousMap

/-- Pointwise division of `f : C(X, ℝ)` by `ε : PosContinuousMap X`. -/
def divPos {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) (ε : PosContinuousMap X) : C(X, ℝ) :=
  ⟨fun x ↦ f x / ε x, f.continuous.div (map_continuous ε) ε.apply_ne_zero⟩
@[simp] theorem divPos_apply {X : Type*} [TopologicalSpace X] (f : C(X, ℝ))
    (ε : PosContinuousMap X) (x : X) : divPos f ε x = f x / ε x := by rfl

/-! ### Basic Entourages and Balls on `C(X, ℝ)` -/

section EntouragesAndBalls
section TopSpace
variable {X : Type*} [TopologicalSpace X]

/-- Uniform entourage `[B, ε]` on `C(X, ℝ)`. -/
def uniformEntourage (B : Set X) (ε : ℝ) : Set (C(X, ℝ) × C(X, ℝ)) :=
  {p | ∀ x ∈ B, |p.1 x - p.2 x| < ε}
@[simp] theorem mem_uniformEntourage {B : Set X} {ε : ℝ} {p : C(X, ℝ) × C(X, ℝ)} :
    p ∈ uniformEntourage B ε ↔ ∀ x ∈ B, |p.1 x - p.2 x| < ε := by rfl

/-- Whitney entourage `[B, ε]^w` on `C(X, ℝ)`. -/
def whitneyEntourage (B : Set X) (ε : PosContinuousMap X) : Set (C(X, ℝ) × C(X, ℝ)) :=
  {p | ∀ x ∈ B, |p.1 x - p.2 x| < ε x}
@[simp] theorem mem_whitneyEntourage {B : Set X} {ε : PosContinuousMap X}
    {p : C(X, ℝ) × C(X, ℝ)} : p ∈ whitneyEntourage B ε ↔ ∀ x ∈ B, |p.1 x - p.2 x| < ε x := by rfl

/-- Uniform ball `[B, ε](f)` centered at `f : C(X, ℝ)`. -/
def uniformBall (B : Set X) (ε : ℝ) (f : C(X, ℝ)) : Set C(X, ℝ) := {g | ∀ x ∈ B, |f x - g x| < ε}
@[simp] theorem mem_uniformBall {B : Set X} {ε : ℝ} {f g : C(X, ℝ)} :
    g ∈ uniformBall B ε f ↔ ∀ x ∈ B, |f x - g x| < ε := by rfl
/-- Membership in the zero-centered uniform ball `uniformBall B ε 0`. -/
theorem mem_uniformBall_zero {B : Set X} {ε : ℝ} {g : C(X, ℝ)} :
    g ∈ uniformBall B ε 0 ↔ ∀ x ∈ B, |g x| < ε := by simp
/-- Every `f : C(X, ℝ)` belongs to `uniformBall B ε f` when `0 < ε`. -/
theorem self_mem_uniformBall {B : Set X} {ε : ℝ} (hε : 0 < ε) (f : C(X, ℝ)) :
    f ∈ uniformBall B ε f := by simp [hε]

/-- Whitney ball `[B, ε]^w(f)` centered at `f : C(X, ℝ)`. -/
def whitneyBall (B : Set X) (ε : PosContinuousMap X) (f : C(X, ℝ)) : Set C(X, ℝ) :=
  {g | ∀ x ∈ B, |f x - g x| < ε x}
@[simp] theorem mem_whitneyBall {B : Set X} {ε : PosContinuousMap X} {f g : C(X, ℝ)} :
    g ∈ whitneyBall B ε f ↔ ∀ x ∈ B, |f x - g x| < ε x := by rfl
/-- Membership in the zero-centered Whitney ball `whitneyBall B ε 0`. -/
theorem mem_whitneyBall_zero {B : Set X} {ε : PosContinuousMap X} {g : C(X, ℝ)} :
    g ∈ whitneyBall B ε 0 ↔ ∀ x ∈ B, |g x| < ε x := by simp
/-- Every `f : C(X, ℝ)` belongs to `whitneyBall B ε f`. -/
theorem self_mem_whitneyBall (B : Set X) (ε : PosContinuousMap X) (f : C(X, ℝ)) :
    f ∈ whitneyBall B ε f := by rw [mem_whitneyBall]; intro x _; simpa using ε.apply_pos x
/-- A uniform ball of positive radius `ε` equals the Whitney ball with constant radius `ε`. -/
theorem uniformBall_eq_whitneyBall_const (B : Set X) {ε : ℝ} (hε : 0 < ε) (f : C(X, ℝ)) :
    uniformBall B ε f = whitneyBall B (PosContinuousMap.const X ε hε) f := by ext g; simp

end TopSpace

section PseudoEMetric
variable {X : Type*} [PseudoEMetricSpace X]

/-- Strong uniform entourage `[B, ε]^s` on `C(X, ℝ)`. -/
def strongUniformEntourage (B : Set X) (ε : ℝ) : Set (C(X, ℝ) × C(X, ℝ)) :=
  {p | ∃ δ > 0, ∀ x ∈ Metric.thickening δ B, |p.1 x - p.2 x| < ε}
@[simp] theorem mem_strongUniformEntourage {B : Set X} {ε : ℝ} {p : C(X, ℝ) × C(X, ℝ)} :
    p ∈ strongUniformEntourage B ε ↔
      ∃ δ > 0, ∀ x ∈ Metric.thickening δ B, |p.1 x - p.2 x| < ε := by rfl

/-- Strong Whitney entourage `[B, ε]^{sw}` on `C(X, ℝ)`. -/
def strongWhitneyEntourage (B : Set X) (ε : PosContinuousMap X) : Set (C(X, ℝ) × C(X, ℝ)) :=
  {p | ∃ δ > 0, ∀ x ∈ Metric.thickening δ B, |p.1 x - p.2 x| < ε x}
@[simp] theorem mem_strongWhitneyEntourage {B : Set X} {ε : PosContinuousMap X}
    {p : C(X, ℝ) × C(X, ℝ)} : p ∈ strongWhitneyEntourage B ε ↔
      ∃ δ > 0, ∀ x ∈ Metric.thickening δ B, |p.1 x - p.2 x| < ε x := by rfl

/-- Strong uniform ball `[B, ε]^s(f)` centered at `f : C(X, ℝ)`. -/
def strongUniformBall (B : Set X) (ε : ℝ) (f : C(X, ℝ)) : Set C(X, ℝ) :=
  {g | ∃ δ > 0, ∀ x ∈ Metric.thickening δ B, |f x - g x| < ε}
@[simp] theorem mem_strongUniformBall {B : Set X} {ε : ℝ} {f g : C(X, ℝ)} :
    g ∈ strongUniformBall B ε f ↔
      ∃ δ > 0, ∀ x ∈ Metric.thickening δ B, |f x - g x| < ε := by rfl
/-- Membership in the zero-centered strong uniform ball `strongUniformBall B ε 0`. -/
theorem mem_strongUniformBall_zero {B : Set X} {ε : ℝ} {g : C(X, ℝ)} :
    g ∈ strongUniformBall B ε 0 ↔ ∃ δ > 0, ∀ x ∈ Metric.thickening δ B, |g x| < ε := by simp
/-- Every `f : C(X, ℝ)` belongs to `strongUniformBall B ε f` when `0 < ε`. -/
theorem self_mem_strongUniformBall {B : Set X} {ε : ℝ} (hε : 0 < ε) (f : C(X, ℝ)) :
    f ∈ strongUniformBall B ε f := ⟨1, zero_lt_one, fun _ _ ↦ by simp [hε]⟩
@[simp] theorem strongUniformBall_closure (B : Set X) (ε : ℝ) (f : C(X, ℝ)) :
    strongUniformBall (closure B) ε f = strongUniformBall B ε f := by
  ext g; simp [Metric.thickening_closure]
/-- Every strong uniform ball is contained in the corresponding uniform ball. -/
theorem strongUniformBall_subset_uniformBall (B : Set X) (ε : ℝ) (f : C(X, ℝ)) :
    strongUniformBall B ε f ⊆ uniformBall B ε f :=
  fun _ ⟨_, hδ, hg⟩ x hx ↦ hg x (Metric.self_subset_thickening hδ B hx)

/-- Strong Whitney ball `[B, ε]^{sw}(f)` centered at `f : C(X, ℝ)`. -/
def strongWhitneyBall (B : Set X) (ε : PosContinuousMap X) (f : C(X, ℝ)) : Set C(X, ℝ) :=
  {g | ∃ δ > 0, ∀ x ∈ Metric.thickening δ B, |f x - g x| < ε x}
@[simp] theorem mem_strongWhitneyBall {B : Set X} {ε : PosContinuousMap X} {f g : C(X, ℝ)} :
    g ∈ strongWhitneyBall B ε f ↔
      ∃ δ > 0, ∀ x ∈ Metric.thickening δ B, |f x - g x| < ε x := by rfl
/-- Membership in the zero-centered strong Whitney ball `strongWhitneyBall B ε 0`. -/
theorem mem_strongWhitneyBall_zero {B : Set X} {ε : PosContinuousMap X} {g : C(X, ℝ)} :
    g ∈ strongWhitneyBall B ε 0 ↔ ∃ δ > 0, ∀ x ∈ Metric.thickening δ B, |g x| < ε x := by simp
/-- Every `f : C(X, ℝ)` belongs to `strongWhitneyBall B ε f`. -/
theorem self_mem_strongWhitneyBall (B : Set X) (ε : PosContinuousMap X) (f : C(X, ℝ)) :
    f ∈ strongWhitneyBall B ε f := ⟨1, zero_lt_one, fun x _ ↦ by simpa using ε.apply_pos x⟩
@[simp] theorem strongWhitneyBall_closure (B : Set X) (ε : PosContinuousMap X) (f : C(X, ℝ)) :
    strongWhitneyBall (closure B) ε f = strongWhitneyBall B ε f := by
  ext g; simp [Metric.thickening_closure]
/-- Every strong Whitney ball is contained in the corresponding Whitney ball. -/
theorem strongWhitneyBall_subset_whitneyBall (B : Set X) (ε : PosContinuousMap X)
    (f : C(X, ℝ)) : strongWhitneyBall B ε f ⊆ whitneyBall B ε f :=
  fun _ ⟨_, hδ, hg⟩ x hx ↦ hg x (Metric.self_subset_thickening hδ B hx)
/-- A strong uniform ball of positive radius `ε` equals the strong Whitney ball with constant
radius `ε`. -/
theorem strongUniformBall_eq_strongWhitneyBall_const (B : Set X) {ε : ℝ} (hε : 0 < ε)
    (f : C(X, ℝ)) :
    strongUniformBall B ε f = strongWhitneyBall B (PosContinuousMap.const X ε hε) f := by
  ext g; simp

end PseudoEMetric
end EntouragesAndBalls

/-! ### Four Uniformities and Topologies on `C(X, ℝ)` -/

section UniformitiesAndTopologies
section Helpers
variable {X : Type*} [TopologicalSpace X]

@[instance_reducible]
private def mkCondFB {ι : Type*} (P : ι → Prop) (B : ι → Set X) (rad : ι → X → ℝ)
    (ball : ι → C(X, ℝ) → Set C(X, ℝ)) (cond : Set X → (X → ℝ) → (X → ℝ) → Prop)
    (hball : ∀ i f g, g ∈ ball i f ↔ cond (B i) (rad i) (fun x ↦ |f x - g x|))
    (hmono : ∀ B₁ B₂ r₁ r₂ d₁ d₂, B₁ ⊆ B₂ → (∀ x, r₂ x ≤ r₁ x) → (∀ x, d₁ x ≤ d₂ x) →
      cond B₂ r₂ d₂ → cond B₁ r₁ d₁)
    (hzero : ∀ B r, (∀ x, 0 < r x) → cond B r (fun _ ↦ 0))
    (hadd : ∀ B r d₁ d₂, cond B r d₁ → cond B r d₂ →
      cond B (fun x ↦ r x + r x) (fun x ↦ d₁ x + d₂ x))
    (hne : ∃ i, P i) (hinter : ∀ i j, P i → P j → ∃ k, P k ∧
      B i ∪ B j ⊆ B k ∧ ∀ x, rad k x ≤ Min.min (rad i x) (rad j x))
    (hpos : ∀ i, P i → ∀ x, 0 < rad i x)
    (hhalf : ∀ i, P i → ∃ j, P j ∧ B i ⊆ B j ∧ ∀ x, rad j x ≤ rad i x / 2) :
    AddGroupFilterBasis C(X, ℝ) :=
  addGroupFilterBasisOfComm {V | ∃ i, P i ∧ V = ball i 0}
    (let ⟨i, hi⟩ := hne; ⟨ball i 0, i, hi, rfl⟩)
    (fun _ _ ⟨i, hi, e1⟩ ⟨j, hj, e2⟩ ↦ let ⟨k, hk, hB, hr⟩ := hinter i j hi hj
      ⟨ball k 0, ⟨k, hk, rfl⟩, e1 ▸ e2 ▸ fun g hg ↦
        ⟨(hball i 0 g).mpr (hmono (B i) (B k) (rad i) (rad k) _ _ (subset_union_left.trans hB)
          (fun x ↦ (hr x).trans (min_le_left _ _)) (fun _ ↦ le_rfl) ((hball k 0 g).mp hg)),
         (hball j 0 g).mpr (hmono (B j) (B k) (rad j) (rad k) _ _ (subset_union_right.trans hB)
          (fun x ↦ (hr x).trans (min_le_right _ _)) (fun _ ↦ le_rfl) ((hball k 0 g).mp hg))⟩⟩)
    (fun _ ⟨i, hi, e⟩ ↦ e ▸ (hball i 0 0).mpr (hmono _ _ _ _ _ _ Subset.rfl (fun _ ↦ le_rfl)
      (fun x ↦ by simp) (hzero (B i) (rad i) (hpos i hi))))
    (fun _ ⟨i, hi, e⟩ ↦ let ⟨j, hj, hB, hr⟩ := hhalf i hi
      ⟨ball j 0, ⟨j, hj, rfl⟩, e ▸ fun g ⟨g₁, hg₁, g₂, hg₂, eg⟩ ↦ (hball i 0 g).mpr
        (hmono (B i) (B j) (rad i) (fun x ↦ rad j x + rad j x) _ _ hB
          (fun x ↦ by linarith [hr x]) (fun x ↦ by
            simp only [ContinuousMap.zero_apply, zero_sub, abs_neg, ← eg, ContinuousMap.add_apply]
            exact abs_add_le _ _)
          (hadd (B j) (rad j) _ _ ((hball j 0 g₁).mp hg₁) ((hball j 0 g₂).mp hg₂)))⟩)
    (fun _ ⟨i, hi, e⟩ ↦ ⟨ball i 0, ⟨i, hi, rfl⟩, fun g hg ↦ e ▸ (hball i 0 (-g)).mpr
      (hmono _ _ _ _ _ _ Subset.rfl (fun _ ↦ le_rfl) (fun x ↦ by simp)
        ((hball i 0 g).mp (e ▸ hg)))⟩)

private lemma hasBasis_nhds_cond {ι : Type*} {P : ι → Prop} {B : ι → Set X} {rad : ι → X → ℝ}
    {ball : ι → C(X, ℝ) → Set C(X, ℝ)} {cond hball hmono hzero hadd hne hinter hpos hhalf}
    (f : C(X, ℝ)) :
    (@nhds C(X, ℝ) (mkCondFB P B rad ball cond hball hmono hzero hadd hne hinter hpos
      hhalf).topology f).HasBasis P (fun i ↦ ball i f) := by
  have heq : ∀ i, (fun g ↦ f + g) '' ball i 0 = ball i f := fun i ↦ by
    ext h; constructor
    · rintro ⟨g, hg, rfl⟩; rw [hball] at hg ⊢
      exact hmono _ _ _ _ _ _ Subset.rfl (fun _ ↦ le_rfl) (fun x ↦ by simp) hg
    · intro hh; refine ⟨h - f, ?_, add_sub_cancel f h⟩; rw [hball] at hh ⊢
      exact hmono _ _ _ _ _ _ Subset.rfl (fun _ ↦ le_rfl) (fun x ↦ by simp) hh
  refine ((mkCondFB P B rad ball cond hball hmono hzero hadd hne hinter hpos
    hhalf).nhds_hasBasis f).to_hasBasis
    (fun _ ⟨i, hi, e⟩ ↦ ⟨i, hi, e ▸ (heq i).symm.subset⟩)
    (fun i hi ↦ ⟨ball i 0, ⟨i, hi, rfl⟩, (heq i).subset⟩)

private lemma hasBasis_unif_cond {ι : Type*} {F : AddGroupFilterBasis C(X, ℝ)}
    {P : ι → Prop} {ball0 : ι → Set C(X, ℝ)} {ent : ι → Set (C(X, ℝ) × C(X, ℝ))}
    (hb : (@nhds C(X, ℝ) F.topology 0).HasBasis P ball0)
    (hent : ∀ i f g, (f, g) ∈ ent i ↔ f - g ∈ ball0 i) :
    (@uniformity C(X, ℝ) F.uniformSpace).HasBasis P ent := by
  let _u := F.uniformSpace; have _hu := F.isUniformAddGroup
  exact hb.uniformity_of_nhds_zero_swapped.to_hasBasis
    (fun i hi ↦ ⟨i, hi, fun ⟨f, g⟩ h ↦ (hent i f g).mp h⟩)
    (fun i hi ↦ ⟨i, hi, fun ⟨f, g⟩ h ↦ (hent i f g).mpr h⟩)

private lemma mem_nhds_zero_closed_of_antitone (b : Bornology X)
    [@Bornology.IsClosedBornology X _ b] {α : Type*} (P : α → Prop)
    (ball0 : Set X → α → Set C(X, ℝ)) (hmono : ∀ B ε, ball0 (closure B) ε ⊆ ball0 B ε)
    {t : TopologicalSpace C(X, ℝ)} {U : Set C(X, ℝ)}
    (hiff : U ∈ @nhds C(X, ℝ) t 0 ↔ ∃ B ε, @Bornology.IsBounded X b B ∧ P ε ∧ ball0 B ε ⊆ U) :
    U ∈ @nhds C(X, ℝ) t 0 ↔
      ∃ B ε, IsClosed B ∧ @Bornology.IsBounded X b B ∧ P ε ∧ ball0 B ε ⊆ U := by
  rw [hiff]
  exact ⟨fun ⟨B, ε, hB, hP, h⟩ ↦ ⟨closure B, ε, isClosed_closure,
    @Bornology.IsBounded.closure_of_isClosedBornology X _ b _ _ hB, hP, (hmono B ε).trans h⟩,
    fun ⟨B, ε, _, hB, hP, h⟩ ↦ ⟨B, ε, hB, hP, h⟩⟩

private lemma zero_mem_closure_of_half {t : TopologicalSpace C(X, ℝ)}
    (ht : ∀ U ∈ @nhds C(X, ℝ) t 0, ∃ ε : PosContinuousMap X, ε.half.toContinuousMap ∈ U) :
    (0 : C(X, ℝ)) ∈ @closure C(X, ℝ) t (Set.range PosContinuousMap.toContinuousMap) := by
  rw [@mem_closure_iff_nhds C(X, ℝ) t]; intro U hU
  obtain ⟨ε, hε⟩ := ht U hU; exact ⟨ε.half.toContinuousMap, hε, Set.mem_range_self _⟩

private lemma t2Space_of_le {α : Type*} {t₁ t₂ : TopologicalSpace α} (hle : t₁ ≤ t₂)
    (ht₂ : @T2Space α t₂) : @T2Space α t₁ :=
  @T2Space.mk α t₁ fun x y hxy ↦
    let ⟨u, v, hu, hv, hxu, hyv, huv⟩ := @T2Space.t2 α t₂ ht₂ x y hxy
    ⟨u, v, hle u hu, hle v hv, hxu, hyv, huv⟩

private lemma closure_subset_of_le {α : Type*} {t₁ t₂ : TopologicalSpace α} (hle : t₁ ≤ t₂)
    {s : Set α} : @closure α t₁ s ⊆ @closure α t₂ s := fun x hx ↦
  (@mem_closure_iff_nhds α t₂ x s).mpr fun U hU ↦
    (@mem_closure_iff_nhds α t₁ x s).mp hx U (@nhds_mono α t₁ t₂ x hle U hU)

private lemma us_le {α ι₁ ι₂ : Type*} {u₁ u₂ : UniformSpace α} {P₁ : ι₁ → Prop} {P₂ : ι₂ → Prop}
    {s₁ : ι₁ → Set (α × α)} {s₂ : ι₂ → Set (α × α)} (h₁ : (@uniformity α u₁).HasBasis P₁ s₁)
    (h₂ : (@uniformity α u₂).HasBasis P₂ s₂) (h : ∀ j, P₂ j → ∃ i, P₁ i ∧ s₁ i ⊆ s₂ j) :
    u₁ ≤ u₂ := by rw [UniformSpace.le_def, h₁.le_basis_iff h₂]; exact h

private lemma top_le_of_us_le {α : Type*} {u₁ u₂ : UniformSpace α} (h : u₁ ≤ u₂) :
    u₁.toTopologicalSpace ≤ u₂.toTopologicalSpace :=
  (@continuous_id_iff_le α u₁.toTopologicalSpace u₂.toTopologicalSpace).mp
    (@UniformContinuous.continuous α α u₁ u₂ id fun _ hs ↦ h hs)

end Helpers

section FilterBases
variable {X : Type*}

@[instance_reducible]
private def mkUnifFB (X : Type*) [TopologicalSpace X] (b : Bornology X)
    (ball : Set X × ℝ → C(X, ℝ) → Set C(X, ℝ)) (cond : Set X → (X → ℝ) → (X → ℝ) → Prop)
    (hball : ∀ p f g, g ∈ ball p f ↔ cond p.1 (fun _ ↦ p.2) (fun x ↦ |f x - g x|))
    (hmono : ∀ B₁ B₂ r₁ r₂ d₁ d₂, B₁ ⊆ B₂ → (∀ x, r₂ x ≤ r₁ x) → (∀ x, d₁ x ≤ d₂ x) →
      cond B₂ r₂ d₂ → cond B₁ r₁ d₁)
    (hzero : ∀ B r, (∀ x, 0 < r x) → cond B r (fun _ ↦ 0))
    (hadd : ∀ B r d₁ d₂, cond B r d₁ → cond B r d₂ →
      cond B (fun x ↦ r x + r x) (fun x ↦ d₁ x + d₂ x)) : AddGroupFilterBasis C(X, ℝ) :=
  mkCondFB (fun p : Set X × ℝ ↦ @Bornology.IsBounded X b p.1 ∧ 0 < p.2)
    Prod.fst (fun p _ ↦ p.2) ball cond hball hmono hzero hadd
    ⟨(∅, 1), @Bornology.isBounded_empty X b, zero_lt_one⟩
    (fun p q hp hq ↦ ⟨(p.1 ∪ q.1, min p.2 q.2),
      ⟨@Bornology.IsBounded.union X b _ _ hp.1 hq.1, lt_min hp.2 hq.2⟩, Subset.rfl, fun _ ↦ le_rfl⟩)
    (fun _ hp _ ↦ hp.2)
    (fun p hp ↦ ⟨(p.1, p.2 / 2), ⟨hp.1, half_pos hp.2⟩, Subset.rfl, fun _ ↦ le_rfl⟩)

@[instance_reducible]
private def mkWhitFB (X : Type*) [TopologicalSpace X] (b : Bornology X)
    (ball : Set X × PosContinuousMap X → C(X, ℝ) → Set C(X, ℝ))
    (cond : Set X → (X → ℝ) → (X → ℝ) → Prop)
    (hball : ∀ p f g, g ∈ ball p f ↔ cond p.1 (fun x ↦ p.2 x) (fun x ↦ |f x - g x|))
    (hmono : ∀ B₁ B₂ r₁ r₂ d₁ d₂, B₁ ⊆ B₂ → (∀ x, r₂ x ≤ r₁ x) → (∀ x, d₁ x ≤ d₂ x) →
      cond B₂ r₂ d₂ → cond B₁ r₁ d₁)
    (hzero : ∀ B r, (∀ x, 0 < r x) → cond B r (fun _ ↦ 0))
    (hadd : ∀ B r d₁ d₂, cond B r d₁ → cond B r d₂ →
      cond B (fun x ↦ r x + r x) (fun x ↦ d₁ x + d₂ x)) : AddGroupFilterBasis C(X, ℝ) :=
  mkCondFB (fun p : Set X × PosContinuousMap X ↦ @Bornology.IsBounded X b p.1)
    Prod.fst (fun p x ↦ p.2 x) ball cond hball hmono hzero hadd
    ⟨(∅, PosContinuousMap.const X 1 zero_lt_one), @Bornology.isBounded_empty X b⟩
    (fun p q hp hq ↦ ⟨(p.1 ∪ q.1, p.2.min q.2), @Bornology.IsBounded.union X b _ _ hp hq,
      Subset.rfl, fun _ ↦ le_rfl⟩)
    (fun p _ x ↦ p.2.apply_pos x)
    (fun p hp ↦ ⟨(p.1, p.2.half), hp, Subset.rfl, fun _ ↦ le_rfl⟩)

private lemma hasBasis_nhds_unif {X : Type*} [TopologicalSpace X] {b : Bornology X}
    {ball cond hball hmono hzero hadd} (f : C(X, ℝ)) :
    (@nhds C(X, ℝ) (mkUnifFB X b ball cond hball hmono hzero hadd).topology f).HasBasis
      (fun p : Set X × ℝ ↦ @Bornology.IsBounded X b p.1 ∧ 0 < p.2) (fun p ↦ ball p f) :=
  hasBasis_nhds_cond f

private lemma hasBasis_nhds_whit {X : Type*} [TopologicalSpace X] {b : Bornology X}
    {ball cond hball hmono hzero hadd} (f : C(X, ℝ)) :
    (@nhds C(X, ℝ) (mkWhitFB X b ball cond hball hmono hzero hadd).topology f).HasBasis
      (fun p : Set X × PosContinuousMap X ↦ @Bornology.IsBounded X b p.1) (fun p ↦ ball p f) :=
  hasBasis_nhds_cond f

private lemma pt_mono : ∀ (B₁ B₂ : Set X) (r₁ r₂ d₁ d₂ : X → ℝ), B₁ ⊆ B₂ →
    (∀ x, r₂ x ≤ r₁ x) → (∀ x, d₁ x ≤ d₂ x) → (∀ x ∈ B₂, d₂ x < r₂ x) →
    ∀ x ∈ B₁, d₁ x < r₁ x :=
  fun _ _ _ _ _ _ hB hr hd h x hx ↦ ((hd x).trans_lt (h x (hB hx))).trans_le (hr x)

private lemma st_mono [PseudoMetricSpace X] : ∀ (B₁ B₂ : Set X) (r₁ r₂ d₁ d₂ : X → ℝ), B₁ ⊆ B₂ →
    (∀ x, r₂ x ≤ r₁ x) → (∀ x, d₁ x ≤ d₂ x) →
    (∃ δ > 0, ∀ x ∈ Metric.thickening δ B₂, d₂ x < r₂ x) →
    ∃ δ > 0, ∀ x ∈ Metric.thickening δ B₁, d₁ x < r₁ x :=
  fun _ _ _ _ _ _ hB hr hd ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun x hx ↦
    ((hd x).trans_lt (h x (Metric.thickening_subset_of_subset δ hB hx))).trans_le (hr x)⟩

private lemma st_add [PseudoMetricSpace X] : ∀ (B : Set X) (r d₁ d₂ : X → ℝ),
    (∃ δ > 0, ∀ x ∈ Metric.thickening δ B, d₁ x < r x) →
    (∃ δ > 0, ∀ x ∈ Metric.thickening δ B, d₂ x < r x) →
    ∃ δ > 0, ∀ x ∈ Metric.thickening δ B, d₁ x + d₂ x < r x + r x :=
  fun _ _ _ _ ⟨δ₁, hδ₁, h₁⟩ ⟨δ₂, hδ₂, h₂⟩ ↦ ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦
    add_lt_add (h₁ x (Metric.thickening_mono (min_le_left _ _) _ hx))
      (h₂ x (Metric.thickening_mono (min_le_right _ _) _ hx))⟩

@[instance_reducible]
private def bornologyFilterBasis (X : Type*) [TopologicalSpace X] (b : Bornology X) :
    AddGroupFilterBasis C(X, ℝ) :=
  mkUnifFB X b (fun p f ↦ uniformBall p.1 p.2 f) (fun B r d ↦ ∀ x ∈ B, d x < r x)
    (fun _ _ _ ↦ mem_uniformBall) pt_mono (fun _ _ hr _ _ ↦ hr _)
    (fun _ _ _ _ h₁ h₂ x hx ↦ add_lt_add (h₁ x hx) (h₂ x hx))

@[instance_reducible]
private def whitneyFilterBasis (X : Type*) [TopologicalSpace X] (b : Bornology X) :
    AddGroupFilterBasis C(X, ℝ) :=
  mkWhitFB X b (fun p f ↦ whitneyBall p.1 p.2 f) (fun B r d ↦ ∀ x ∈ B, d x < r x)
    (fun _ _ _ ↦ mem_whitneyBall) pt_mono (fun _ _ hr _ _ ↦ hr _)
    (fun _ _ _ _ h₁ h₂ x hx ↦ add_lt_add (h₁ x hx) (h₂ x hx))

@[instance_reducible]
private def strongUniformFilterBasis (X : Type*) [PseudoMetricSpace X] (b : Bornology X) :
    AddGroupFilterBasis C(X, ℝ) :=
  mkUnifFB X b (fun p f ↦ strongUniformBall p.1 p.2 f)
    (fun B r d ↦ ∃ δ > 0, ∀ x ∈ Metric.thickening δ B, d x < r x)
    (fun _ _ _ ↦ mem_strongUniformBall) st_mono (fun _ _ hr ↦ ⟨1, zero_lt_one, fun x _ ↦ hr x⟩)
    st_add

@[instance_reducible]
private def strongWhitneyFilterBasis (X : Type*) [PseudoMetricSpace X] (b : Bornology X) :
    AddGroupFilterBasis C(X, ℝ) :=
  mkWhitFB X b (fun p f ↦ strongWhitneyBall p.1 p.2 f)
    (fun B r d ↦ ∃ δ > 0, ∀ x ∈ Metric.thickening δ B, d x < r x)
    (fun _ _ _ ↦ mem_strongWhitneyBall) st_mono (fun _ _ hr ↦ ⟨1, zero_lt_one, fun x _ ↦ hr x⟩)
    st_add

end FilterBases

section TauB
variable (X : Type*) [TopologicalSpace X] (b : Bornology X)

/-- Uniformity of uniform convergence on `b`-bounded sets on `C(X, ℝ)`. -/
@[instance_reducible]
def bornologyUniformSpace : UniformSpace C(X, ℝ) := (bornologyFilterBasis X b).uniformSpace
/-- Topology `\tau_{\mathcal{B}}` of uniform convergence on `b`-bounded sets on `C(X, ℝ)`. -/
@[instance_reducible]
def tauB : TopologicalSpace C(X, ℝ) := (bornologyUniformSpace X b).toTopologicalSpace

/-- The topology underlying `bornologyUniformSpace X b` is `tauB X b`. -/
theorem bornologyUniformSpace_toTopologicalSpace :
    (bornologyUniformSpace X b).toTopologicalSpace = tauB X b := by rfl
/-- `(C(X, ℝ), bornologyUniformSpace X b)` is a uniform additive group. -/
theorem isUniformAddGroup_tauB : @IsUniformAddGroup C(X, ℝ) (bornologyUniformSpace X b) _ :=
  (bornologyFilterBasis X b).isUniformAddGroup
/-- `(C(X, ℝ), tauB X b)` is a topological additive group. -/
theorem isTopologicalAddGroup_tauB : @IsTopologicalAddGroup C(X, ℝ) (tauB X b) _ :=
  (bornologyFilterBasis X b).isTopologicalAddGroup
/-- `(C(X, ℝ), tauB X b)` is topologically homogeneous. -/
theorem isTopologicallyHomogeneous_tauB :
    @TopologicalSpace.IsTopologicallyHomogeneous C(X, ℝ) (tauB X b) :=
  @TopologicalSpace.instIsTopologicallyHomogeneousOfIsTopologicalAddGroup C(X, ℝ) (tauB X b) _
    (isTopologicalAddGroup_tauB X b)
/-- `(C(X, ℝ), tauB X b)` is Hausdorff (`T2Space`). -/
theorem t2Space_tauB : @T2Space C(X, ℝ) (tauB X b) := by
  let _ := tauB X b
  refine ((bornologyFilterBasis X b).t2Space_iff_sInter_subset rfl).mpr fun f hf ↦ ?_
  ext x; by_contra hx
  have hmem := hf (uniformBall {x} |f x| 0)
    ⟨({x}, |f x|), ⟨@Bornology.isBounded_singleton X b x, abs_pos.mpr hx⟩, rfl⟩
  exact lt_irrefl |f x| (mem_uniformBall_zero.mp hmem x rfl)
/-- Neighborhood basis at `f` in `tauB X b` formed by uniform balls on `b`-bounded sets. -/
theorem hasBasis_nhds_tauB (f : C(X, ℝ)) :
    (@nhds C(X, ℝ) (tauB X b) f).HasBasis
      (fun p : Set X × ℝ ↦ @Bornology.IsBounded X b p.1 ∧ 0 < p.2)
      (fun p ↦ uniformBall p.1 p.2 f) := hasBasis_nhds_unif f
/-- Entourage basis for `bornologyUniformSpace X b` formed by `uniformEntourage`. -/
theorem hasBasis_uniformity_bornology :
    (@uniformity C(X, ℝ) (bornologyUniformSpace X b)).HasBasis
      (fun p : Set X × ℝ ↦ @Bornology.IsBounded X b p.1 ∧ 0 < p.2)
      (fun p ↦ uniformEntourage p.1 p.2) :=
  hasBasis_unif_cond (hasBasis_nhds_tauB X b 0) fun _ _ _ ↦ by
    simp [ContinuousMap.sub_apply, abs_sub_comm]
/-- `bornologyUniformSpace X b` agrees with the pullback of `UniformOnFun` along `b`-bounded
sets. -/
theorem bornologyUniformSpace_eq_comap_uniformOnFun :
    bornologyUniformSpace X b = UniformSpace.comap
      (UniformOnFun.ofFun {B : Set X | @Bornology.IsBounded X b B} ∘ DFunLike.coe)
      inferInstance := by
  apply UniformSpace.ext
  let S : Set (Set X) := {B : Set X | @Bornology.IsBounded X b B}
  have hrhs : (@uniformity C(X, ℝ)
      (UniformSpace.comap (UniformOnFun.ofFun S ∘ DFunLike.coe) inferInstance)).HasBasis
      (fun p : Set X × ℝ ↦ @Bornology.IsBounded X b p.1 ∧ 0 < p.2)
      (fun p ↦ uniformEntourage p.1 p.2) := by
    rw [uniformity_comap]
    refine ((UniformOnFun.hasBasis_uniformity_of_basis X ℝ S ⟨∅, @Bornology.isBounded_empty X b⟩
      (fun s hs t ht ↦ ⟨s ∪ t, @Bornology.IsBounded.union X b _ _ hs ht, subset_union_left,
        subset_union_right⟩) Metric.uniformity_basis_dist).comap _).to_hasBasis
      (fun ⟨B, ε⟩ h ↦ ⟨(B, ε), h, fun ⟨_, _⟩ hf x hx ↦ by simpa [Real.dist_eq] using hf x hx⟩)
      (fun ⟨B, ε⟩ h ↦ ⟨(B, ε), h, fun ⟨_, _⟩ hf x hx ↦ by simpa [Real.dist_eq] using hf x hx⟩)
  exact (hasBasis_uniformity_bornology X b).eq_of_same_basis hrhs
theorem mem_nhds_tauB_iff (f : C(X, ℝ)) (U : Set C(X, ℝ)) :
    U ∈ @nhds C(X, ℝ) (tauB X b) f ↔
      ∃ (B : Set X) (ε : ℝ), @Bornology.IsBounded X b B ∧ 0 < ε ∧ uniformBall B ε f ⊆ U := by
  rw [(hasBasis_nhds_tauB X b f).mem_iff, Prod.exists]; simp_rw [and_assoc]
theorem mem_nhds_tauB_zero_iff (U : Set C(X, ℝ)) :
    U ∈ @nhds C(X, ℝ) (tauB X b) 0 ↔
      ∃ (B : Set X) (ε : ℝ), @Bornology.IsBounded X b B ∧ 0 < ε ∧ uniformBall B ε 0 ⊆ U :=
  mem_nhds_tauB_iff X b 0 U
/-- Closed-bounded neighborhood characterization at `0` in `tauB X b` for a closed bornology. -/
theorem mem_nhds_tauB_zero_iff_closed [@Bornology.IsClosedBornology X _ b] (U : Set C(X, ℝ)) :
    U ∈ @nhds C(X, ℝ) (tauB X b) 0 ↔ ∃ (B : Set X) (ε : ℝ),
      IsClosed B ∧ @Bornology.IsBounded X b B ∧ 0 < ε ∧ uniformBall B ε 0 ⊆ U :=
  mem_nhds_zero_closed_of_antitone b (fun ε : ℝ ↦ 0 < ε) (fun B ε ↦ uniformBall B ε 0)
    (fun _ _ _ hg x hx ↦ hg x (subset_closure hx)) (mem_nhds_tauB_zero_iff X b U)
/-- Every uniform ball on a `b`-bounded set with positive radius is a `tauB X b`-neighborhood. -/
theorem uniformBall_mem_nhds_tauB {B : Set X} {ε : ℝ} (hB : @Bornology.IsBounded X b B)
    (hε : 0 < ε) (f : C(X, ℝ)) : uniformBall B ε f ∈ @nhds C(X, ℝ) (tauB X b) f :=
  (mem_nhds_tauB_iff X b f _).mpr ⟨B, ε, hB, hε, Subset.rfl⟩
/-- The `tauB X b`-interior of `uniformBall B ε f` is a neighborhood of `f`. -/
theorem interior_uniformBall_mem_nhds_tauB {B : Set X} {ε : ℝ}
    (hB : @Bornology.IsBounded X b B) (hε : 0 < ε) (f : C(X, ℝ)) :
    @interior C(X, ℝ) (tauB X b) (uniformBall B ε f) ∈ @nhds C(X, ℝ) (tauB X b) f :=
  @interior_mem_nhds C(X, ℝ) (tauB X b) f _ |>.mpr (uniformBall_mem_nhds_tauB X b hB hε f)

end TauB

section TauBw
variable (X : Type*) [TopologicalSpace X] (b : Bornology X)

/-- Uniformity of Whitney convergence on `b`-bounded sets on `C(X, ℝ)`. -/
@[instance_reducible]
def whitneyBornologyUniformSpace : UniformSpace C(X, ℝ) := (whitneyFilterBasis X b).uniformSpace
/-- Topology `\tau_{\mathcal{B}}^w` of Whitney convergence on `b`-bounded sets on `C(X, ℝ)`. -/
@[instance_reducible]
def tauBw : TopologicalSpace C(X, ℝ) := (whitneyBornologyUniformSpace X b).toTopologicalSpace
/-- Global Whitney uniformity `\tau^w` on `C(X, ℝ)`. -/
@[instance_reducible]
def whitneyUniformSpace : UniformSpace C(X, ℝ) := whitneyBornologyUniformSpace X ⊤
/-- Global Whitney topology `\tau^w` on `C(X, ℝ)`. -/
@[instance_reducible]
def tauW : TopologicalSpace C(X, ℝ) := tauBw X ⊤

/-- `(C(X, ℝ), whitneyBornologyUniformSpace X b)` is a uniform additive group. -/
theorem isUniformAddGroup_tauBw :
    @IsUniformAddGroup C(X, ℝ) (whitneyBornologyUniformSpace X b) _ :=
  (whitneyFilterBasis X b).isUniformAddGroup
/-- `(C(X, ℝ), tauBw X b)` is a topological additive group. -/
theorem isTopologicalAddGroup_tauBw : @IsTopologicalAddGroup C(X, ℝ) (tauBw X b) _ :=
  (whitneyFilterBasis X b).isTopologicalAddGroup
/-- `(C(X, ℝ), tauBw X b)` is topologically homogeneous. -/
theorem isTopologicallyHomogeneous_tauBw :
    @TopologicalSpace.IsTopologicallyHomogeneous C(X, ℝ) (tauBw X b) :=
  @TopologicalSpace.instIsTopologicallyHomogeneousOfIsTopologicalAddGroup C(X, ℝ) (tauBw X b) _
    (isTopologicalAddGroup_tauBw X b)
/-- `(C(X, ℝ), whitneyUniformSpace X)` is a uniform additive group. -/
theorem isUniformAddGroup_tauW : @IsUniformAddGroup C(X, ℝ) (whitneyUniformSpace X) _ :=
  isUniformAddGroup_tauBw X ⊤
/-- `(C(X, ℝ), tauW X)` is a topological additive group. -/
theorem isTopologicalAddGroup_tauW : @IsTopologicalAddGroup C(X, ℝ) (tauW X) _ :=
  isTopologicalAddGroup_tauBw X ⊤
/-- `(C(X, ℝ), tauW X)` is topologically homogeneous. -/
theorem isTopologicallyHomogeneous_tauW :
    @TopologicalSpace.IsTopologicallyHomogeneous C(X, ℝ) (tauW X) :=
  isTopologicallyHomogeneous_tauBw X ⊤
/-- Neighborhood basis at `f` in `tauBw X b` formed by Whitney balls on `b`-bounded sets. -/
theorem hasBasis_nhds_tauBw (f : C(X, ℝ)) :
    (@nhds C(X, ℝ) (tauBw X b) f).HasBasis
      (fun p : Set X × PosContinuousMap X ↦ @Bornology.IsBounded X b p.1)
      (fun p ↦ whitneyBall p.1 p.2 f) := hasBasis_nhds_whit f
/-- Entourage basis for `whitneyBornologyUniformSpace X b` formed by `whitneyEntourage`. -/
theorem hasBasis_uniformity_whitneyBornology :
    (@uniformity C(X, ℝ) (whitneyBornologyUniformSpace X b)).HasBasis
      (fun p : Set X × PosContinuousMap X ↦ @Bornology.IsBounded X b p.1)
      (fun p ↦ whitneyEntourage p.1 p.2) :=
  hasBasis_unif_cond (hasBasis_nhds_tauBw X b 0) fun _ _ _ ↦ by
    simp [ContinuousMap.sub_apply, abs_sub_comm]
theorem mem_nhds_tauBw_iff (f : C(X, ℝ)) (U : Set C(X, ℝ)) :
    U ∈ @nhds C(X, ℝ) (tauBw X b) f ↔ ∃ (B : Set X) (ε : PosContinuousMap X),
      @Bornology.IsBounded X b B ∧ whitneyBall B ε f ⊆ U := by
  rw [(hasBasis_nhds_tauBw X b f).mem_iff, Prod.exists]
theorem mem_nhds_tauBw_zero_iff (U : Set C(X, ℝ)) :
    U ∈ @nhds C(X, ℝ) (tauBw X b) 0 ↔ ∃ (B : Set X) (ε : PosContinuousMap X),
      @Bornology.IsBounded X b B ∧ whitneyBall B ε 0 ⊆ U := mem_nhds_tauBw_iff X b 0 U
/-- Closed-bounded neighborhood characterization at `0` in `tauBw X b` for a closed bornology. -/
theorem mem_nhds_tauBw_zero_iff_closed [@Bornology.IsClosedBornology X _ b] (U : Set C(X, ℝ)) :
    U ∈ @nhds C(X, ℝ) (tauBw X b) 0 ↔ ∃ (B : Set X) (ε : PosContinuousMap X),
      IsClosed B ∧ @Bornology.IsBounded X b B ∧ whitneyBall B ε 0 ⊆ U := by
  simpa using mem_nhds_zero_closed_of_antitone b (fun _ : PosContinuousMap X ↦ True)
    (fun B ε ↦ whitneyBall B ε 0) (fun _ _ _ hg x hx ↦ hg x (subset_closure hx))
    (by simpa using mem_nhds_tauBw_zero_iff X b U)
theorem mem_nhds_tauW_iff (f : C(X, ℝ)) (U : Set C(X, ℝ)) :
    U ∈ @nhds C(X, ℝ) (tauW X) f ↔ ∃ ε : PosContinuousMap X, whitneyBall Set.univ ε f ⊆ U := by
  change U ∈ @nhds C(X, ℝ) (tauBw X ⊤) f ↔ _; rw [mem_nhds_tauBw_iff]
  exact ⟨fun ⟨_, ε, _, h⟩ ↦ ⟨ε, fun g hg ↦ h fun x _ ↦ hg x trivial⟩,
    fun ⟨ε, h⟩ ↦ ⟨Set.univ, ε, @Bornology.isBounded_top X Set.univ, h⟩⟩
theorem mem_nhds_tauW_zero_iff (U : Set C(X, ℝ)) :
    U ∈ @nhds C(X, ℝ) (tauW X) 0 ↔ ∃ ε : PosContinuousMap X, whitneyBall Set.univ ε 0 ⊆ U :=
  mem_nhds_tauW_iff X 0 U
/-- Every Whitney ball on a `b`-bounded set is a `tauBw X b`-neighborhood. -/
theorem whitneyBall_mem_nhds_tauBw {B : Set X} (hB : @Bornology.IsBounded X b B)
    (ε : PosContinuousMap X) (f : C(X, ℝ)) : whitneyBall B ε f ∈ @nhds C(X, ℝ) (tauBw X b) f :=
  (mem_nhds_tauBw_iff X b f _).mpr ⟨B, ε, hB, Subset.rfl⟩
/-- The `tauBw X b`-interior of `whitneyBall B ε f` is a neighborhood of `f`. -/
theorem interior_whitneyBall_mem_nhds_tauBw {B : Set X} (hB : @Bornology.IsBounded X b B)
    (ε : PosContinuousMap X) (f : C(X, ℝ)) :
    @interior C(X, ℝ) (tauBw X b) (whitneyBall B ε f) ∈ @nhds C(X, ℝ) (tauBw X b) f :=
  @interior_mem_nhds C(X, ℝ) (tauBw X b) f _ |>.mpr (whitneyBall_mem_nhds_tauBw X b hB ε f)
/-- Every global Whitney ball `whitneyBall Set.univ ε f` is a `tauW X`-neighborhood of `f`. -/
theorem whitneyBall_mem_nhds_tauW (ε : PosContinuousMap X) (f : C(X, ℝ)) :
    whitneyBall Set.univ ε f ∈ @nhds C(X, ℝ) (tauW X) f :=
  (mem_nhds_tauW_iff X f _).mpr ⟨ε, Subset.rfl⟩
/-- The `tauW X`-interior of `whitneyBall Set.univ ε f` is a neighborhood of `f`. -/
theorem interior_whitneyBall_mem_nhds_tauW (ε : PosContinuousMap X) (f : C(X, ℝ)) :
    @interior C(X, ℝ) (tauW X) (whitneyBall Set.univ ε f) ∈ @nhds C(X, ℝ) (tauW X) f :=
  @interior_mem_nhds C(X, ℝ) (tauW X) f _ |>.mpr (whitneyBall_mem_nhds_tauW X ε f)

end TauBw

section TauBs
variable (X : Type*) [PseudoMetricSpace X] (b : Bornology X)

/-- Uniformity of strong uniform convergence on `b`-bounded sets on `C(X, ℝ)`. -/
@[instance_reducible]
def strongUniformBornologyUniformSpace : UniformSpace C(X, ℝ) :=
  (strongUniformFilterBasis X b).uniformSpace
/-- Topology `\tau_{\mathcal{B}}^s` of strong uniform convergence on `b`-bounded sets. -/
@[instance_reducible]
def tauBs : TopologicalSpace C(X, ℝ) := (strongUniformBornologyUniformSpace X b).toTopologicalSpace

/-- `(C(X, ℝ), strongUniformBornologyUniformSpace X b)` is a uniform additive group. -/
theorem isUniformAddGroup_tauBs :
    @IsUniformAddGroup C(X, ℝ) (strongUniformBornologyUniformSpace X b) _ :=
  (strongUniformFilterBasis X b).isUniformAddGroup
/-- `(C(X, ℝ), tauBs X b)` is a topological additive group. -/
theorem isTopologicalAddGroup_tauBs : @IsTopologicalAddGroup C(X, ℝ) (tauBs X b) _ :=
  (strongUniformFilterBasis X b).isTopologicalAddGroup
/-- `(C(X, ℝ), tauBs X b)` is topologically homogeneous. -/
theorem isTopologicallyHomogeneous_tauBs :
    @TopologicalSpace.IsTopologicallyHomogeneous C(X, ℝ) (tauBs X b) :=
  @TopologicalSpace.instIsTopologicallyHomogeneousOfIsTopologicalAddGroup C(X, ℝ) (tauBs X b) _
    (isTopologicalAddGroup_tauBs X b)
/-- Neighborhood basis at `f` in `tauBs X b` formed by strong uniform balls on `b`-bounded sets. -/
theorem hasBasis_nhds_tauBs (f : C(X, ℝ)) :
    (@nhds C(X, ℝ) (tauBs X b) f).HasBasis
      (fun p : Set X × ℝ ↦ @Bornology.IsBounded X b p.1 ∧ 0 < p.2)
      (fun p ↦ strongUniformBall p.1 p.2 f) := hasBasis_nhds_unif f
/-- Entourage basis for `strongUniformBornologyUniformSpace X b` formed by
`strongUniformEntourage`. -/
theorem hasBasis_uniformity_strongUniformBornology :
    (@uniformity C(X, ℝ) (strongUniformBornologyUniformSpace X b)).HasBasis
      (fun p : Set X × ℝ ↦ @Bornology.IsBounded X b p.1 ∧ 0 < p.2)
      (fun p ↦ strongUniformEntourage p.1 p.2) :=
  hasBasis_unif_cond (hasBasis_nhds_tauBs X b 0) fun _ _ _ ↦ by
    simp [ContinuousMap.sub_apply, abs_sub_comm]
theorem mem_nhds_tauBs_iff (f : C(X, ℝ)) (U : Set C(X, ℝ)) :
    U ∈ @nhds C(X, ℝ) (tauBs X b) f ↔ ∃ (B : Set X) (ε : ℝ),
      @Bornology.IsBounded X b B ∧ 0 < ε ∧ strongUniformBall B ε f ⊆ U := by
  rw [(hasBasis_nhds_tauBs X b f).mem_iff, Prod.exists]; simp_rw [and_assoc]
theorem mem_nhds_tauBs_zero_iff (U : Set C(X, ℝ)) :
    U ∈ @nhds C(X, ℝ) (tauBs X b) 0 ↔ ∃ (B : Set X) (ε : ℝ),
      @Bornology.IsBounded X b B ∧ 0 < ε ∧ strongUniformBall B ε 0 ⊆ U :=
  mem_nhds_tauBs_iff X b 0 U
/-- Closed-bounded neighborhood characterization at `0` in `tauBs X b` for a closed bornology. -/
theorem mem_nhds_tauBs_zero_iff_closed [@Bornology.IsClosedBornology X _ b] (U : Set C(X, ℝ)) :
    U ∈ @nhds C(X, ℝ) (tauBs X b) 0 ↔ ∃ (B : Set X) (ε : ℝ),
      IsClosed B ∧ @Bornology.IsBounded X b B ∧ 0 < ε ∧ strongUniformBall B ε 0 ⊆ U :=
  mem_nhds_zero_closed_of_antitone b (fun ε : ℝ ↦ 0 < ε) (fun B ε ↦ strongUniformBall B ε 0)
    (fun B ε ↦ (strongUniformBall_closure B ε 0).subset) (mem_nhds_tauBs_zero_iff X b U)
/-- Every strong uniform ball on a `b`-bounded set with positive radius is a `tauBs X b`-nhd. -/
theorem strongUniformBall_mem_nhds_tauBs {B : Set X} {ε : ℝ}
    (hB : @Bornology.IsBounded X b B) (hε : 0 < ε) (f : C(X, ℝ)) :
    strongUniformBall B ε f ∈ @nhds C(X, ℝ) (tauBs X b) f :=
  (mem_nhds_tauBs_iff X b f _).mpr ⟨B, ε, hB, hε, Subset.rfl⟩
/-- The `tauBs X b`-interior of `strongUniformBall B ε f` is a neighborhood of `f`. -/
theorem interior_strongUniformBall_mem_nhds_tauBs {B : Set X} {ε : ℝ}
    (hB : @Bornology.IsBounded X b B) (hε : 0 < ε) (f : C(X, ℝ)) :
    @interior C(X, ℝ) (tauBs X b) (strongUniformBall B ε f) ∈ @nhds C(X, ℝ) (tauBs X b) f :=
  @interior_mem_nhds C(X, ℝ) (tauBs X b) f _ |>.mpr (strongUniformBall_mem_nhds_tauBs X b hB hε f)

end TauBs

section TauBsw
variable (X : Type*) [PseudoMetricSpace X] (b : Bornology X)

/-- Uniformity of strong Whitney convergence on `b`-bounded sets on `C(X, ℝ)`. -/
@[instance_reducible]
def strongWhitneyBornologyUniformSpace : UniformSpace C(X, ℝ) :=
  (strongWhitneyFilterBasis X b).uniformSpace
/-- Topology `\tau_{\mathcal{B}}^{sw}` of strong Whitney convergence on `b`-bounded sets. -/
@[instance_reducible]
def tauBsw : TopologicalSpace C(X, ℝ) := (strongWhitneyBornologyUniformSpace X b).toTopologicalSpace

/-- `(C(X, ℝ), strongWhitneyBornologyUniformSpace X b)` is a uniform additive group. -/
theorem isUniformAddGroup_tauBsw :
    @IsUniformAddGroup C(X, ℝ) (strongWhitneyBornologyUniformSpace X b) _ :=
  (strongWhitneyFilterBasis X b).isUniformAddGroup
/-- `(C(X, ℝ), tauBsw X b)` is a topological additive group. -/
theorem isTopologicalAddGroup_tauBsw : @IsTopologicalAddGroup C(X, ℝ) (tauBsw X b) _ :=
  (strongWhitneyFilterBasis X b).isTopologicalAddGroup
/-- `(C(X, ℝ), tauBsw X b)` is topologically homogeneous. -/
theorem isTopologicallyHomogeneous_tauBsw :
    @TopologicalSpace.IsTopologicallyHomogeneous C(X, ℝ) (tauBsw X b) :=
  @TopologicalSpace.instIsTopologicallyHomogeneousOfIsTopologicalAddGroup C(X, ℝ) (tauBsw X b) _
    (isTopologicalAddGroup_tauBsw X b)
/-- Neighborhood basis at `f` in `tauBsw X b` formed by strong Whitney balls on `b`-bounded sets. -/
theorem hasBasis_nhds_tauBsw (f : C(X, ℝ)) :
    (@nhds C(X, ℝ) (tauBsw X b) f).HasBasis
      (fun p : Set X × PosContinuousMap X ↦ @Bornology.IsBounded X b p.1)
      (fun p ↦ strongWhitneyBall p.1 p.2 f) := hasBasis_nhds_whit f
/-- Entourage basis for `strongWhitneyBornologyUniformSpace X b` formed by
`strongWhitneyEntourage`. -/
theorem hasBasis_uniformity_strongWhitneyBornology :
    (@uniformity C(X, ℝ) (strongWhitneyBornologyUniformSpace X b)).HasBasis
      (fun p : Set X × PosContinuousMap X ↦ @Bornology.IsBounded X b p.1)
      (fun p ↦ strongWhitneyEntourage p.1 p.2) :=
  hasBasis_unif_cond (hasBasis_nhds_tauBsw X b 0) fun _ _ _ ↦ by
    simp [ContinuousMap.sub_apply, abs_sub_comm]
theorem mem_nhds_tauBsw_iff (f : C(X, ℝ)) (U : Set C(X, ℝ)) :
    U ∈ @nhds C(X, ℝ) (tauBsw X b) f ↔ ∃ (B : Set X) (ε : PosContinuousMap X),
      @Bornology.IsBounded X b B ∧ strongWhitneyBall B ε f ⊆ U := by
  rw [(hasBasis_nhds_tauBsw X b f).mem_iff, Prod.exists]
theorem mem_nhds_tauBsw_zero_iff (U : Set C(X, ℝ)) :
    U ∈ @nhds C(X, ℝ) (tauBsw X b) 0 ↔ ∃ (B : Set X) (ε : PosContinuousMap X),
      @Bornology.IsBounded X b B ∧ strongWhitneyBall B ε 0 ⊆ U := mem_nhds_tauBsw_iff X b 0 U
/-- Closed-bounded neighborhood characterization at `0` in `tauBsw X b` for a closed bornology. -/
theorem mem_nhds_tauBsw_zero_iff_closed [@Bornology.IsClosedBornology X _ b] (U : Set C(X, ℝ)) :
    U ∈ @nhds C(X, ℝ) (tauBsw X b) 0 ↔ ∃ (B : Set X) (ε : PosContinuousMap X),
      IsClosed B ∧ @Bornology.IsBounded X b B ∧ strongWhitneyBall B ε 0 ⊆ U := by
  simpa using mem_nhds_zero_closed_of_antitone b (fun _ : PosContinuousMap X ↦ True)
    (fun B ε ↦ strongWhitneyBall B ε 0) (fun B ε ↦ (strongWhitneyBall_closure B ε 0).subset)
    (by simpa using mem_nhds_tauBsw_zero_iff X b U)
/-- Every strong Whitney ball on a `b`-bounded set is a `tauBsw X b`-neighborhood. -/
theorem strongWhitneyBall_mem_nhds_tauBsw {B : Set X} (hB : @Bornology.IsBounded X b B)
    (ε : PosContinuousMap X) (f : C(X, ℝ)) :
    strongWhitneyBall B ε f ∈ @nhds C(X, ℝ) (tauBsw X b) f :=
  (mem_nhds_tauBsw_iff X b f _).mpr ⟨B, ε, hB, Subset.rfl⟩
/-- The `tauBsw X b`-interior of `strongWhitneyBall B ε f` is a neighborhood of `f`. -/
theorem interior_strongWhitneyBall_mem_nhds_tauBsw {B : Set X}
    (hB : @Bornology.IsBounded X b B) (ε : PosContinuousMap X) (f : C(X, ℝ)) :
    @interior C(X, ℝ) (tauBsw X b) (strongWhitneyBall B ε f) ∈ @nhds C(X, ℝ) (tauBsw X b) f :=
  @interior_mem_nhds C(X, ℝ) (tauBsw X b) f _ |>.mpr
    (strongWhitneyBall_mem_nhds_tauBsw X b hB ε f)

end TauBsw
end UniformitiesAndTopologies

/-! ### Comparison of Topologies -/

section Comparisons
section TopSpace
variable (X : Type*) [TopologicalSpace X] (b : Bornology X)

/-- `whitneyBornologyUniformSpace X b` refines `bornologyUniformSpace X b`. -/
theorem whitneyBornologyUniformSpace_le_bornologyUniformSpace :
    whitneyBornologyUniformSpace X b ≤ bornologyUniformSpace X b :=
  us_le (hasBasis_uniformity_whitneyBornology X b) (hasBasis_uniformity_bornology X b)
    fun ⟨B, ε⟩ ⟨hB, hε⟩ ↦ ⟨(B, PosContinuousMap.const X ε hε), hB, fun _ hp ↦ hp⟩
/-- `\tau_{\mathcal{B}} \subseteq \tau_{\mathcal{B}}^w`. -/
theorem tauBw_le_tauB : tauBw X b ≤ tauB X b :=
  top_le_of_us_le (whitneyBornologyUniformSpace_le_bornologyUniformSpace X b)
/-- Every `tauB X b`-open subset of `C(X, ℝ)` is open in `tauBw X b`. -/
theorem isOpen_tauBw_of_tauB {U : Set C(X, ℝ)} (hU : @IsOpen C(X, ℝ) (tauB X b) U) :
    @IsOpen C(X, ℝ) (tauBw X b) U := tauBw_le_tauB X b U hU
/-- `\tau_{\mathcal{B}}^w \subseteq \tau^w`. -/
theorem tauW_le_tauBw : tauW X ≤ tauBw X b := top_le_of_us_le <| us_le
  (hasBasis_uniformity_whitneyBornology X ⊤) (hasBasis_uniformity_whitneyBornology X b)
  fun ⟨B, ε⟩ _ ↦ ⟨(B, ε), @Bornology.isBounded_top X B, Subset.rfl⟩
/-- Every `tauBw X b`-open subset of `C(X, ℝ)` is open in `tauW X`. -/
theorem isOpen_tauW_of_tauBw {U : Set C(X, ℝ)} (hU : @IsOpen C(X, ℝ) (tauBw X b) U) :
    @IsOpen C(X, ℝ) (tauW X) U := tauW_le_tauBw X b U hU
/-- `\tau_{\mathcal{B}} \subseteq \tau^w`. -/
theorem tauW_le_tauB : tauW X ≤ tauB X b := (tauW_le_tauBw X b).trans (tauBw_le_tauB X b)
/-- Every `tauB X b`-open subset of `C(X, ℝ)` is open in `tauW X`. -/
theorem isOpen_tauW_of_tauB {U : Set C(X, ℝ)} (hU : @IsOpen C(X, ℝ) (tauB X b) U) :
    @IsOpen C(X, ℝ) (tauW X) U := tauW_le_tauB X b U hU
/-- `(C(X, ℝ), tauBw X b)` is Hausdorff (`T2Space`). -/
theorem t2Space_tauBw : @T2Space C(X, ℝ) (tauBw X b) :=
  t2Space_of_le (tauBw_le_tauB X b) (t2Space_tauB X b)
/-- `(C(X, ℝ), tauW X)` is Hausdorff (`T2Space`). -/
theorem t2Space_tauW : @T2Space C(X, ℝ) (tauW X) := t2Space_tauBw X ⊤

end TopSpace

section PseudoMetric
variable (X : Type*) [PseudoMetricSpace X] (b : Bornology X)

/-- `strongUniformBornologyUniformSpace X b` refines `bornologyUniformSpace X b`. -/
theorem strongUniformBornologyUniformSpace_le_bornologyUniformSpace :
    strongUniformBornologyUniformSpace X b ≤ bornologyUniformSpace X b :=
  us_le (hasBasis_uniformity_strongUniformBornology X b) (hasBasis_uniformity_bornology X b)
    fun ⟨B, ε⟩ ⟨hB, hε⟩ ↦
      ⟨(B, ε), ⟨hB, hε⟩, fun _ ⟨_, hδ, hp⟩ x hx ↦ hp x (Metric.self_subset_thickening hδ B hx)⟩
/-- `\tau_{\mathcal{B}} \subseteq \tau_{\mathcal{B}}^s`. -/
theorem tauBs_le_tauB : tauBs X b ≤ tauB X b :=
  top_le_of_us_le (strongUniformBornologyUniformSpace_le_bornologyUniformSpace X b)
/-- Every `tauB X b`-open subset of `C(X, ℝ)` is open in `tauBs X b`. -/
theorem isOpen_tauBs_of_tauB {U : Set C(X, ℝ)} (hU : @IsOpen C(X, ℝ) (tauB X b) U) :
    @IsOpen C(X, ℝ) (tauBs X b) U := tauBs_le_tauB X b U hU
/-- `strongWhitneyBornologyUniformSpace X b` refines `strongUniformBornologyUniformSpace X b`. -/
theorem strongWhitneyBornologyUniformSpace_le_strongUniformBornologyUniformSpace :
    strongWhitneyBornologyUniformSpace X b ≤ strongUniformBornologyUniformSpace X b :=
  us_le (hasBasis_uniformity_strongWhitneyBornology X b)
    (hasBasis_uniformity_strongUniformBornology X b)
    fun ⟨B, ε⟩ ⟨hB, hε⟩ ↦ ⟨(B, PosContinuousMap.const X ε hε), hB, fun _ hp ↦ hp⟩
/-- `\tau_{\mathcal{B}}^s \subseteq \tau_{\mathcal{B}}^{sw}`. -/
theorem tauBsw_le_tauBs : tauBsw X b ≤ tauBs X b :=
  top_le_of_us_le (strongWhitneyBornologyUniformSpace_le_strongUniformBornologyUniformSpace X b)
/-- Every `tauBs X b`-open subset of `C(X, ℝ)` is open in `tauBsw X b`. -/
theorem isOpen_tauBsw_of_tauBs {U : Set C(X, ℝ)} (hU : @IsOpen C(X, ℝ) (tauBs X b) U) :
    @IsOpen C(X, ℝ) (tauBsw X b) U := tauBsw_le_tauBs X b U hU
/-- `strongWhitneyBornologyUniformSpace X b` refines `whitneyBornologyUniformSpace X b`. -/
theorem strongWhitneyBornologyUniformSpace_le_whitneyBornologyUniformSpace :
    strongWhitneyBornologyUniformSpace X b ≤ whitneyBornologyUniformSpace X b :=
  us_le (hasBasis_uniformity_strongWhitneyBornology X b) (hasBasis_uniformity_whitneyBornology X b)
    fun ⟨B, ε⟩ hB ↦ ⟨(B, ε), hB, fun _ ⟨_, hδ, hp⟩ x hx ↦
      hp x (Metric.self_subset_thickening hδ B hx)⟩
/-- `\tau_{\mathcal{B}}^w \subseteq \tau_{\mathcal{B}}^{sw}`. -/
theorem tauBsw_le_tauBw : tauBsw X b ≤ tauBw X b :=
  top_le_of_us_le (strongWhitneyBornologyUniformSpace_le_whitneyBornologyUniformSpace X b)
/-- Every `tauBw X b`-open subset of `C(X, ℝ)` is open in `tauBsw X b`. -/
theorem isOpen_tauBsw_of_tauBw {U : Set C(X, ℝ)} (hU : @IsOpen C(X, ℝ) (tauBw X b) U) :
    @IsOpen C(X, ℝ) (tauBsw X b) U := tauBsw_le_tauBw X b U hU
/-- `whitneyUniformSpace X` refines `strongWhitneyBornologyUniformSpace X b`. -/
theorem whitneyUniformSpace_le_strongWhitneyBornologyUniformSpace :
    whitneyUniformSpace X ≤ strongWhitneyBornologyUniformSpace X b :=
  us_le (hasBasis_uniformity_whitneyBornology X ⊤)
    (hasBasis_uniformity_strongWhitneyBornology X b)
    fun ⟨_, ε⟩ _ ↦ ⟨(Set.univ, ε), @Bornology.isBounded_top X Set.univ,
      fun _ hp ↦ ⟨1, zero_lt_one, fun x _ ↦ hp x trivial⟩⟩
/-- `\tau_{\mathcal{B}}^{sw} \subseteq \tau^w`. -/
theorem tauW_le_tauBsw : tauW X ≤ tauBsw X b :=
  top_le_of_us_le (whitneyUniformSpace_le_strongWhitneyBornologyUniformSpace X b)
/-- Every `tauBsw X b`-open subset of `C(X, ℝ)` is open in `tauW X`. -/
theorem isOpen_tauW_of_tauBsw {U : Set C(X, ℝ)} (hU : @IsOpen C(X, ℝ) (tauBsw X b) U) :
    @IsOpen C(X, ℝ) (tauW X) U := tauW_le_tauBsw X b U hU
/-- `\tau_{\mathcal{B}} \subseteq \tau_{\mathcal{B}}^{sw}`. -/
theorem tauBsw_le_tauB : tauBsw X b ≤ tauB X b := (tauBsw_le_tauBs X b).trans (tauBs_le_tauB X b)
/-- Every `tauB X b`-open subset of `C(X, ℝ)` is open in `tauBsw X b`. -/
theorem isOpen_tauBsw_of_tauB {U : Set C(X, ℝ)} (hU : @IsOpen C(X, ℝ) (tauB X b) U) :
    @IsOpen C(X, ℝ) (tauBsw X b) U := tauBsw_le_tauB X b U hU
/-- `(C(X, ℝ), tauBs X b)` is Hausdorff (`T2Space`). -/
theorem t2Space_tauBs : @T2Space C(X, ℝ) (tauBs X b) :=
  t2Space_of_le (tauBs_le_tauB X b) (t2Space_tauB X b)
/-- `(C(X, ℝ), tauBsw X b)` is Hausdorff (`T2Space`). -/
theorem t2Space_tauBsw : @T2Space C(X, ℝ) (tauBsw X b) :=
  t2Space_of_le (tauBsw_le_tauB X b) (t2Space_tauB X b)

end PseudoMetric
end Comparisons

/-! ### Elementary Metric, Density, Discrete Sequence, and Extension Lemmas -/

section MetricAndExtensionLemmas

/-- In any pseudometric space, `closure (thickening (δ / 2) B) ⊆ thickening δ B` for `δ > 0`. -/
theorem closure_thickening_half_subset {X : Type*} [PseudoMetricSpace X] (B : Set X) {δ : ℝ}
    (hδ : 0 < δ) : closure (Metric.thickening (δ / 2) B) ⊆ Metric.thickening δ B :=
  (Metric.closure_thickening_subset_cthickening (δ / 2) B).trans
    (Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) B)

/-- Every continuous real-valued function on a pseudometric space is bounded on some enlargement
of every compact subset. -/
theorem isBounded_image_of_isCompact_continuous {X : Type*} [PseudoMetricSpace X] {K : Set X}
    (hK : IsCompact K) (f : C(X, ℝ)) :
    ∃ δ > 0, Bornology.IsBounded (f '' Metric.thickening δ K) := by
  have hKU : K ⊆ f ⁻¹' Metric.thickening 1 (f '' K) := fun x hx ↦
    Metric.self_subset_thickening zero_lt_one _ (Set.mem_image_of_mem f hx)
  obtain ⟨δ, hδ, hthick⟩ :=
    hK.exists_thickening_subset_open (Metric.isOpen_thickening.preimage f.continuous) hKU
  exact ⟨δ, hδ, (hK.image f.continuous).isBounded.thickening.subset
    (Set.image_subset_iff.mpr hthick)⟩

/-- The zero function lies in the `\tau_{\mathcal{B}}^w`-closure of `C^+(X)`. -/
theorem zero_mem_closure_posContinuousMap_tauBw (X : Type*) [TopologicalSpace X]
    (b : Bornology X) :
    (0 : C(X, ℝ)) ∈ @closure C(X, ℝ) (tauBw X b) (Set.range PosContinuousMap.toContinuousMap) :=
  zero_mem_closure_of_half fun U hU ↦ by
    obtain ⟨_, ε, _, hsub⟩ := (mem_nhds_tauBw_zero_iff X b U).mp hU
    exact ⟨ε, hsub (mem_whitneyBall_zero.mpr fun x _ ↦
      (abs_of_pos (half_pos (ε.pos x))).trans_lt (half_lt_self (ε.pos x)))⟩

/-- The zero function lies in the `\tau_{\mathcal{B}}`-closure of `C^+(X)`. -/
theorem zero_mem_closure_posContinuousMap_tauB (X : Type*) [TopologicalSpace X]
    (b : Bornology X) :
    (0 : C(X, ℝ)) ∈ @closure C(X, ℝ) (tauB X b) (Set.range PosContinuousMap.toContinuousMap) :=
  closure_subset_of_le (tauBw_le_tauB X b) (zero_mem_closure_posContinuousMap_tauBw X b)

/-- The zero function lies in the `\tau^w`-closure of `C^+(X)`. -/
theorem zero_mem_closure_posContinuousMap_tauW (X : Type*) [TopologicalSpace X] :
    (0 : C(X, ℝ)) ∈ @closure C(X, ℝ) (tauW X) (Set.range PosContinuousMap.toContinuousMap) :=
  zero_mem_closure_posContinuousMap_tauBw X ⊤

/-- The zero function lies in the `\tau_{\mathcal{B}}^{sw}`-closure of `C^+(X)`. -/
theorem zero_mem_closure_posContinuousMap_tauBsw (X : Type*) [PseudoMetricSpace X]
    (b : Bornology X) :
    (0 : C(X, ℝ)) ∈ @closure C(X, ℝ) (tauBsw X b)
      (Set.range PosContinuousMap.toContinuousMap) :=
  zero_mem_closure_of_half fun U hU ↦ by
    obtain ⟨_, ε, _, hsub⟩ := (mem_nhds_tauBsw_zero_iff X b U).mp hU
    refine ⟨ε, hsub ⟨1, zero_lt_one, fun x _ ↦ ?_⟩⟩
    simp only [ContinuousMap.zero_apply, zero_sub, abs_neg,
      PosContinuousMap.toContinuousMap_apply, PosContinuousMap.half_apply]
    exact (abs_of_pos (half_pos (ε.apply_pos x))).trans_lt (half_lt_self (ε.apply_pos x))

/-- The zero function lies in the `\tau_{\mathcal{B}}^s`-closure of `C^+(X)`. -/
theorem zero_mem_closure_posContinuousMap_tauBs (X : Type*) [PseudoMetricSpace X]
    (b : Bornology X) :
    (0 : C(X, ℝ)) ∈ @closure C(X, ℝ) (tauBs X b) (Set.range PosContinuousMap.toContinuousMap) :=
  closure_subset_of_le (tauBsw_le_tauBs X b) (zero_mem_closure_posContinuousMap_tauBsw X b)

/-- A closed non-compact subset of a metric space contains a closed, discrete, countably infinite
sequence. -/
theorem exists_closed_discrete_nat_of_not_isCompact_closed {X : Type*} [MetricSpace X]
    {B : Set X} (hB_closed : IsClosed B) (hB_nc : ¬ IsCompact B) :
    ∃ x : ℕ → X, Function.Injective x ∧ (∀ n, x n ∈ B) ∧
      IsClosed (Set.range x) ∧ DiscreteTopology (Set.range x) := by
  rw [isCompact_iff_isSeqCompact, IsSeqCompact] at hB_nc
  push Not at hB_nc; obtain ⟨x, hxB, hx_no⟩ := hB_nc
  have h_away : ∀ p : X, ∃ r > 0, ∃ N : ℕ, ∀ n ≥ N, r ≤ dist (x n) p := by
    intro p; by_contra! h_close
    let φ : ℕ → ℕ := Nat.rec (h_close 1 zero_lt_one 0).choose
      fun k m ↦ (h_close (1 / (k + 2 : ℝ)) (by positivity) (m + 1)).choose
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (h_close _ (by positivity) (φ k + 1)).choose_spec.1
    have hφ_dist : ∀ k : ℕ, dist (x (φ k)) p < 1 / (k + 1 : ℝ) := by
      rintro (_ | k)
      · dsimp [φ]; simpa using (h_close 1 zero_lt_one 0).choose_spec.2
      · simpa [φ, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
          (h_close (1 / (k + 2 : ℝ)) (by positivity) (φ k + 1)).choose_spec.2
    have hφ_tendsto : Tendsto (x ∘ φ) atTop (𝓝 p) := by
      rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      exact ⟨N, fun n hn ↦ (hφ_dist n).trans_le ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le)⟩
    exact hx_no p (hB_closed.mem_of_tendsto hφ_tendsto
      (Eventually.of_forall fun k ↦ hxB (φ k))) φ hφ_mono hφ_tendsto
  let N_bound : ℕ → ℕ := fun m ↦ (h_away (x m)).choose_spec.2.choose
  have h_ne_of_ge : ∀ m n : ℕ, N_bound m ≤ n → x n ≠ x m := fun m n hn heq ↦ by
    have := (h_away (x m)).choose_spec
    linarith [this.1, this.2.choose_spec n hn, show dist (x n) (x m) = 0 from heq ▸ dist_self _]
  let pair : ℕ → ℕ × ℕ := Nat.rec (0, N_bound 0) fun _ p ↦
    let next := max (p.1 + 1) p.2; (next, max p.2 (N_bound next))
  let ψ : ℕ → ℕ := fun k ↦ (pair k).1
  have hψ_mono : StrictMono ψ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hM_ge : ∀ k j : ℕ, j ≤ k → N_bound (ψ j) ≤ (pair k).2 := fun k ↦ by
    induction k with
    | zero => intro j hj; obtain rfl : j = 0 := Nat.le_zero.mp hj; exact le_rfl
    | succ k ih =>
      intro j hj; exact (Nat.lt_or_eq_of_le hj).elim
        (fun hjk ↦ (ih j (Nat.lt_succ_iff.mp hjk)).trans (le_max_left _ _))
        (fun hjk ↦ by subst hjk; exact le_max_right _ _)
  let y : ℕ → X := x ∘ ψ
  have hy_inj : Function.Injective y := by
    intro j k heq; by_contra hne; wlog hjk : j < k generalizing j k
    · exact this heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hjk) (Ne.symm hne))
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hjk)
    exact h_ne_of_ge (ψ j) (ψ (k' + 1))
      ((hM_ge k' j (Nat.lt_succ_iff.mp hjk)).trans (le_max_right _ _)) heq.symm
  have h_sep : ∀ (p : X) (P : ℕ → Prop), (∀ n, P n → y n ≠ p) →
      ∃ ρ > 0, ∀ n, P n → ρ ≤ dist (y n) p := by
    classical
    intro p P hne; obtain ⟨r, hr, N, hN⟩ := h_away p
    have hfin : ∀ K : ℕ, ∃ ρ > 0, ∀ n < K, P n → ρ ≤ dist (y n) p := Nat.rec
      ⟨1, zero_lt_one, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩ fun K ⟨ρ, hρ, hK⟩ ↦
      if hPK : P K then ⟨min ρ (dist (y K) p), lt_min hρ (dist_pos.mpr (hne K hPK)),
        fun n hn hPn ↦ (Nat.lt_succ_iff_lt_or_eq.mp hn).elim
          (fun h ↦ (min_le_left _ _).trans (hK n h hPn)) (fun h ↦ h ▸ min_le_right _ _)⟩
      else ⟨ρ, hρ, fun n hn hPn ↦ (Nat.lt_succ_iff_lt_or_eq.mp hn).elim
        (fun h ↦ hK n h hPn) (fun h ↦ absurd (h ▸ hPn) hPK)⟩
    obtain ⟨ρ, hρ, hlt⟩ := hfin N
    exact ⟨min r ρ, lt_min hr hρ, fun n hPn ↦ (lt_or_ge n N).elim
      (fun hn ↦ (min_le_right _ _).trans (hlt n hn hPn))
      (fun hn ↦ (min_le_left _ _).trans (hN (ψ n) (hn.trans (hψ_mono.id_le n))))⟩
  refine ⟨y, hy_inj, fun n ↦ hxB (ψ n), ?_, ?_⟩
  · rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro p hp
    obtain ⟨ρ, hρ, hle⟩ := h_sep p (fun _ ↦ True) (fun n _ heq ↦ hp ⟨n, heq⟩)
    exact ⟨ρ, hρ, fun z hz ⟨n, hn⟩ ↦
      absurd (by simpa [Metric.mem_ball, hn] using hz) (not_lt.mpr (hle n trivial))⟩
  · rw [discreteTopology_subtype_iff']; rintro z ⟨m, rfl⟩
    obtain ⟨ρ, hρ, hle⟩ := h_sep (y m) (fun n ↦ n ≠ m) (fun n hnm heq ↦ hnm (hy_inj heq))
    refine ⟨Metric.ball (y m) ρ, Metric.isOpen_ball, ?_⟩; ext w
    refine ⟨fun ⟨hw_ball, n, hn⟩ ↦ ?_, fun hw ↦ ?_⟩
    · rw [Set.mem_singleton_iff]; rw [Metric.mem_ball, ← hn] at hw_ball
      by_contra hnm; exact absurd hw_ball (not_lt.mpr (hle n fun h ↦ hnm (by rw [← hn, h])))
    · rw [Set.mem_singleton_iff] at hw; subst hw
      exact ⟨Metric.mem_ball_self hρ, Set.mem_range_self m⟩

/-- Tietze extension theorem for `PosContinuousMap`: every positive continuous function on a
closed subset of a normal space extends to a positive continuous function on the whole space. -/
theorem exists_posContinuousMap_eq_on_closed {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {D : Set X} (hD : IsClosed D) (f : PosContinuousMap D) :
    ∃ F : PosContinuousMap X, F.restrict D = f := by
  obtain ⟨G, hG_pos, hG_res⟩ :=
    ContinuousMap.exists_restrict_eq_forall_mem_of_closed (t := Set.Ioi (0 : ℝ))
      f.toContinuousMap f.pos ⟨1, zero_lt_one⟩ hD
  exact ⟨⟨G, hG_pos⟩, PosContinuousMap.ext fun x ↦ DFunLike.congr_fun hG_res x⟩

/-- A subset `A ⊆ X` is `$C$-embedded` if every continuous real-valued function on `A` extends to
a continuous real-valued function on `X`. -/
def IsCEmbedded {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ g : C(A, ℝ), ∃ G : C(X, ℝ), G.restrict A = g
theorem isCEmbedded_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    IsCEmbedded A ↔ ∀ g : C(A, ℝ), ∃ G : C(X, ℝ), G.restrict A = g := by rfl
/-- Continuous extension of `g : C(A, ℝ)` to `C(X, ℝ)` from a `$C$-embedded` subset `A ⊆ X`. -/
theorem IsCEmbedded.exists_restrict_eq {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsCEmbedded A) (g : C(A, ℝ)) : ∃ G : C(X, ℝ), G.restrict A = g := hA g
/-- Every closed subset of a normal space is `$C$-embedded` by the Tietze extension theorem. -/
theorem IsCEmbedded.of_isClosed {X : Type*} [TopologicalSpace X] [NormalSpace X] {D : Set X}
    (hD : IsClosed D) : IsCEmbedded D := fun g ↦ g.exists_restrict_eq hD

/-- Any positive continuous function on a `$C$-embedded` subset of `X` extends to a positive
continuous function on `X` via `Real.exp ∘ G` and `Real.log ∘ f`. -/
theorem exists_posContinuousMap_eq_on_isCEmbedded {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsCEmbedded A) (f : PosContinuousMap A) :
    ∃ F : PosContinuousMap X, F.restrict A = f := by
  let g : C(A, ℝ) := ⟨fun x ↦ Real.log (f x), (map_continuous f).log f.apply_ne_zero⟩
  obtain ⟨G, hG⟩ := hA.exists_restrict_eq g
  refine ⟨⟨⟨fun x ↦ Real.exp (G x), Real.continuous_exp.comp G.continuous⟩,
    fun x ↦ Real.exp_pos (G x)⟩, PosContinuousMap.ext fun x ↦ ?_⟩
  change Real.exp (G x.1) = f x
  have hx := DFunLike.congr_fun hG x; rw [ContinuousMap.restrict_apply] at hx
  rw [hx]; exact Real.exp_log (f.pos x)

end MetricAndExtensionLemmas
end Papers.arxiv_2202_02023
