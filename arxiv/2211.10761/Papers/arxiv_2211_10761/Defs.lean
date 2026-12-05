module

/- Source paper attribution (adapted work):
Author: Mykhailo Zarichnyi
Title: There is no universal proper metric spaces for asymptotic dimension 1
Source: arXiv:2211.10761 (2022-11-19), https://arxiv.org/abs/2211.10761
Copyright © 2022 Mykhailo Zarichnyi (retained under the license).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
Distributed without warranties (see Section 5 of CC BY 4.0).
Modifications: this Lean 4 module is an AI-generated formalization adapted from the source
preprint; no endorsement by the original author is implied. -/

public import PaperLib.Geometry.Metric.TreeGraded.Proper
public import PaperLib.Topology.Coarse.GeodesicMaps
public import PaperLib.Topology.MetricSpace.SeparatedSet
public import Mathlib.Data.Set.Card

/-!
# Core Definitions for Zarichnyi's Non-Universality Theorem (`arXiv:2211.10761`)

Shared definitions and equational unfolding lemmas for Mykhailo Zarichnyi,
*There is no universal proper metric spaces for asymptotic dimension 1* (`arXiv:2211.10761`,
2022-11-19), strictly inside `namespace Papers.arxiv_2211_10761`.
-/

public section

open Filter Set

namespace Papers.arxiv_2211_10761

/-- A family `𝒰 : Set (Set X)` is uniformly bounded if there exists `M > 0` with every `A ∈ 𝒰`
bounded and `Metric.diam A ≤ M`. -/
def IsUniformlyBoundedFamily {X : Type*} [PseudoMetricSpace X] (𝒰 : Set (Set X)) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ A ∈ 𝒰, Bornology.IsBounded A ∧ Metric.diam A ≤ M

theorem isUniformlyBoundedFamily_def {X : Type*} [PseudoMetricSpace X] (𝒰 : Set (Set X)) :
    IsUniformlyBoundedFamily 𝒰 ↔
      ∃ M : ℝ, 0 < M ∧ ∀ A ∈ 𝒰, Bornology.IsBounded A ∧ Metric.diam A ≤ M := Iff.rfl

/-- A family `𝒰 : Set (Set X)` is `D`-discrete if distinct members `A, B ∈ 𝒰` satisfy
`D ≤ dist a b` for all `a ∈ A` and `b ∈ B`. -/
def IsDDiscreteFamily {X : Type*} [PseudoMetricSpace X] (D : ℝ) (𝒰 : Set (Set X)) : Prop :=
  𝒰.Pairwise fun A B ↦ ∀ a ∈ A, ∀ b ∈ B, D ≤ dist a b

@[simp, grind =]
theorem isDDiscreteFamily_iff {X : Type*} [PseudoMetricSpace X] {D : ℝ} {𝒰 : Set (Set X)} :
    IsDDiscreteFamily D 𝒰 ↔
      ∀ A ∈ 𝒰, ∀ B ∈ 𝒰, A ≠ B → ∀ a ∈ A, ∀ b ∈ B, D ≤ dist a b := Iff.rfl

/-- A pseudometric space `X` has asymptotic dimension at most `n` (`asdim X ≤ n`). -/
def HasAsdimLE (n : ℕ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ D : ℝ, 0 < D → ∃ 𝒰 : Fin (n + 1) → Set (Set X),
    IsUniformlyBoundedFamily (⋃ i, 𝒰 i) ∧
    (∀ i, IsDDiscreteFamily D (𝒰 i)) ∧ Metric.IsCoverFamily (⋃ i, 𝒰 i)

theorem hasAsdimLE_def (n : ℕ) (X : Type*) [PseudoMetricSpace X] :
    HasAsdimLE n X ↔
      ∀ D : ℝ, 0 < D → ∃ 𝒰 : Fin (n + 1) → Set (Set X),
        IsUniformlyBoundedFamily (⋃ i, 𝒰 i) ∧
        (∀ i, IsDDiscreteFamily D (𝒰 i)) ∧ Metric.IsCoverFamily (⋃ i, 𝒰 i) := Iff.rfl

/-- A metric space `X` is geodesic if every pair `x, y : X` is joined by an isometric interval. -/
def IsGeodesicMetricSpace (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ α : Set.Icc (0 : ℝ) (dist x y) → X,
    Isometry α ∧ α ⟨0, le_rfl, dist_nonneg⟩ = x ∧ α ⟨dist x y, dist_nonneg, le_rfl⟩ = y

theorem isGeodesicMetricSpace_def (X : Type*) [MetricSpace X] :
    IsGeodesicMetricSpace X ↔
      ∀ x y : X, ∃ α : Set.Icc (0 : ℝ) (dist x y) → X,
        Isometry α ∧ α ⟨0, le_rfl, dist_nonneg⟩ = x ∧ α ⟨dist x y, dist_nonneg, le_rfl⟩ = y :=
  Iff.rfl

/-- A map `f : X → Y` is asymptotically Lipschitz if `dist (f x) (f y) ≤ λ * dist x y + s`
for some `λ, s > 0`. -/
def IsAsymptoticallyLipschitz {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : Prop :=
  ∃ lam s : ℝ, 0 < lam ∧ 0 < s ∧ ∀ x y : X, dist (f x) (f y) ≤ lam * dist x y + s

theorem isAsymptoticallyLipschitz_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) :
    IsAsymptoticallyLipschitz f ↔
      ∃ lam s : ℝ, 0 < lam ∧ 0 < s ∧ ∀ x y : X, dist (f x) (f y) ≤ lam * dist x y + s := Iff.rfl

/-- A map `f : X → Y` is coarsely uniform via a monotone control function on `[0, ∞)`. -/
def IsCoarselyUniform {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : Prop :=
  ∃ φ : ℝ → ℝ, MonotoneOn φ (Set.Ici 0) ∧ Set.MapsTo φ (Set.Ici 0) (Set.Ici 0) ∧
    Tendsto φ atTop atTop ∧ ∀ x y : X, dist (f x) (f y) ≤ φ (dist x y)

theorem isCoarselyUniform_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) :
    IsCoarselyUniform f ↔
      ∃ φ : ℝ → ℝ, MonotoneOn φ (Set.Ici 0) ∧ Set.MapsTo φ (Set.Ici 0) (Set.Ici 0) ∧
        Tendsto φ atTop atTop ∧ ∀ x y : X, dist (f x) (f y) ≤ φ (dist x y) := Iff.rfl

/-- A map `f : X → Y` is a metric coarse embedding. -/
def IsMetricCoarseEmbedding {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : Prop :=
  IsCoarselyUniform f ∧
    ∃ ψ : ℝ → ℝ, MonotoneOn ψ (Set.Ici 0) ∧ Set.MapsTo ψ (Set.Ici 0) (Set.Ici 0) ∧
      Tendsto ψ atTop atTop ∧ ∀ x y : X, ψ (dist x y) ≤ dist (f x) (f y)

theorem isMetricCoarseEmbedding_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) :
    IsMetricCoarseEmbedding f ↔
      IsCoarselyUniform f ∧
        ∃ ψ : ℝ → ℝ, MonotoneOn ψ (Set.Ici 0) ∧ Set.MapsTo ψ (Set.Ici 0) (Set.Ici 0) ∧
          Tendsto ψ atTop atTop ∧ ∀ x y : X, ψ (dist x y) ≤ dist (f x) (f y) := Iff.rfl

/-- Unit-scale bounded geometry (`main.tex` line 163). -/
def HasBoundedGeometryAtOne (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C : ℕ, ∀ (x : X) (A : Set X),
    A ⊆ Metric.ball x R → Metric.IsSeparatedBy 1 A → A.encard ≤ C

theorem hasBoundedGeometryAtOne_def (X : Type*) [PseudoMetricSpace X] :
    HasBoundedGeometryAtOne X ↔
      ∀ R : ℝ, 0 < R → ∃ C : ℕ, ∀ (x : X) (A : Set X),
        A ⊆ Metric.ball x R → Metric.IsSeparatedBy 1 A → A.encard ≤ C := Iff.rfl

/-- Integer-radius sphere `{t : T | dist t₀ t = n}`. -/
@[expose] def treeSphere (T : Type*) [MetricSpace T] (t₀ : T) (n : ℕ) : Set T :=
  {t : T | dist t₀ t = n}

@[simp, grind =] theorem mem_treeSphere {T : Type*} [MetricSpace T] {t₀ t : T} {n : ℕ} :
    t ∈ treeSphere T t₀ n ↔ dist t₀ t = n := Iff.rfl

/-- Sphere cardinality `Ξ(n) = |{t ∈ T | d(t₀, t) = n}|`. -/
@[expose] noncomputable def xiCount (T : Type*) [MetricSpace T] (t₀ : T) (n : ℕ) : ℕ :=
  (treeSphere T t₀ n).ncard

theorem xiCount_def (T : Type*) [MetricSpace T] (t₀ : T) (n : ℕ) :
    xiCount T t₀ n = (treeSphere T t₀ n).ncard := rfl

/-- Vertex index type for the unit-edge branching tree `T₁(ψ)`. -/
inductive TreeOneIdx (ψ : ℕ → ℕ) : Type
  | spine (m : ℕ) : TreeOneIdx ψ
  | leaf (n : ℕ) (hn : 1 ≤ n) (a : Fin (ψ n)) : TreeOneIdx ψ

instance instDecidableEqTreeOneIdx (ψ : ℕ → ℕ) : DecidableEq (TreeOneIdx ψ)
  | .spine m₁, .spine m₂ =>
    if hm : m₁ = m₂ then isTrue (hm ▸ rfl)
    else isFalse fun h ↦ by injection h with h'; exact hm h'
  | .spine _, .leaf _ _ _ => isFalse fun h ↦ by cases h
  | .leaf _ _ _, .spine _ => isFalse fun h ↦ by cases h
  | .leaf n₁ _ a₁, .leaf n₂ _ a₂ =>
    if hn : n₁ = n₂ then by
      subst hn
      exact if ha : a₁ = a₂ then isTrue (ha ▸ rfl)
      else isFalse fun h ↦ by cases h; exact ha rfl
    else isFalse fun h ↦ by injection h with hn'; exact hn hn'

/-- Rooted tree index structure on `TreeOneIdx ψ`. -/
@[expose] def treeOneRootedTree (ψ : ℕ → ℕ) : Metric.RootedTreeIndex (TreeOneIdx ψ) where
  root := .spine 0
  parent | .spine 0 => .spine 0 | .spine (m + 1) => .spine m | .leaf n _ _ => .spine (n - 1)
  depth | .spine m => m | .leaf n _ _ => n
  parent_root := rfl
  depth_root := rfl
  depth_parent v hv := by
    cases v with
    | spine m => cases m with | zero => exact absurd rfl hv | succ _ => rfl
    | leaf n hn _ => exact Nat.sub_add_cancel hn
  eq_root_of_depth_zero v hv := by
    cases v with
    | spine m => change m = 0 at hv; subst hv; rfl
    | leaf n _ _ => change n = 0 at hv; omega

/-- Unit-edge tree-gluing specification of `T₁(ψ)`. -/
@[expose] def treeOneGluing (ψ : ℕ → ℕ) : Metric.TreeGluing (TreeOneIdx ψ) where
  tree := treeOneRootedTree ψ
  X _ := PUnit
  instMetric _ := inferInstance
  attachChild _ := PUnit.unit
  attachParent _ := PUnit.unit
  edgeLen _ := 1
  edgeLen_pos _ _ := zero_lt_one

/-- The geodesic unit-edge branching metric tree `T₁(ψ)`. -/
abbrev TreeOneSpace (ψ : ℕ → ℕ) : Type := Metric.TreeGluedSpace (treeOneGluing ψ)

/-- Root basepoint `0 ∈ ℝ₊ ⊂ T₁(ψ)`. -/
@[expose] def treeOneRoot (ψ : ℕ → ℕ) : TreeOneSpace ψ :=
  Metric.TreeGluedSpace.piecePt (.spine 0) PUnit.unit

/-- Endpoint of the `a`-th unit segment attached at `n - 1 ∈ ℝ₊` in `T₁(ψ)` (`n ≥ 1`). -/
@[expose] def treeOneLeaf (ψ : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (a : Fin (ψ n)) : TreeOneSpace ψ :=
  Metric.TreeGluedSpace.piecePt (.leaf n hn a) PUnit.unit

/-- Vertex index type for Zarichnyi's glued tree `S(ψ)`. -/
inductive ZarichnyiSIdx (ψ : ℕ → ℕ) : Type
  | mainSpine (m : ℕ) : ZarichnyiSIdx ψ
  | branch (n : ℕ) (hn : 1 ≤ n) (v : TreeOneIdx ψ) (hv : v ≠ .spine 0) : ZarichnyiSIdx ψ

/-- Rooted tree index structure on `ZarichnyiSIdx ψ`. -/
@[expose] def zarichnyiSRootedTree (ψ : ℕ → ℕ) : Metric.RootedTreeIndex (ZarichnyiSIdx ψ) where
  root := .mainSpine 0
  parent
    | .mainSpine 0 => .mainSpine 0
    | .mainSpine (m + 1) => .mainSpine m
    | .branch n hn v _ =>
      if hpar : (treeOneRootedTree ψ).parent v = .spine 0 then .mainSpine (n - 1)
      else .branch n hn ((treeOneRootedTree ψ).parent v) hpar
  depth | .mainSpine m => m | .branch n _ v _ => (n - 1) + (treeOneRootedTree ψ).depth v
  parent_root := rfl
  depth_root := rfl
  depth_parent i hi := by
    cases i with
    | mainSpine m => cases m with | zero => exact absurd rfl hi | succ _ => rfl
    | branch n hn v hv =>
      have hdp := (treeOneRootedTree ψ).depth_parent v hv
      by_cases hpar : (treeOneRootedTree ψ).parent v = .spine 0
      · simp only [hpar]; change (n - 1) + 1 = (n - 1) + (treeOneRootedTree ψ).depth v
        have hdv : (treeOneRootedTree ψ).depth ((treeOneRootedTree ψ).parent v) = 0 := by
          rw [hpar]; rfl
        omega
      · simp only [hpar]
        change (n - 1) + (treeOneRootedTree ψ).depth ((treeOneRootedTree ψ).parent v) + 1 =
          (n - 1) + (treeOneRootedTree ψ).depth v; omega
  eq_root_of_depth_zero i hi := by
    cases i with
    | mainSpine m => change m = 0 at hi; subst hi; rfl
    | branch n _ v hv =>
      have hpos := (treeOneRootedTree ψ).depth_pos_of_ne_root hv
      change (n - 1) + (treeOneRootedTree ψ).depth v = 0 at hi; omega

/-- Tree-gluing specification of Zarichnyi's space `S(ψ)`. -/
@[expose] def zarichnyiSGluing (ψ : ℕ → ℕ) : Metric.TreeGluing (ZarichnyiSIdx ψ) where
  tree := zarichnyiSRootedTree ψ
  X _ := PUnit
  instMetric _ := inferInstance
  attachChild _ := PUnit.unit
  attachParent _ := PUnit.unit
  edgeLen | .mainSpine _ => 1 | .branch n _ _ _ => (n : ℝ)
  edgeLen_pos i _ := by
    cases i with | mainSpine _ => exact zero_lt_one | branch n hn _ _ => exact Nat.cast_pos.mpr hn

/-- Zarichnyi's glued scaled branching tree `S(ψ)`. -/
abbrev ZarichnyiTreeS (ψ : ℕ → ℕ) : Type := Metric.TreeGluedSpace (zarichnyiSGluing ψ)

/-- Attaching root `y_k = 0_{T_k} = k - 1 ∈ ℝ₊` of the `k`-th scaled branch in `S(ψ)`. -/
@[expose] def branchRoot (ψ : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) : ZarichnyiTreeS ψ :=
  let _ := hk; Metric.TreeGluedSpace.piecePt (.mainSpine (k - 1)) PUnit.unit

/-- The `a`-th leaf at level `n ≥ 1` of the `k`-th scaled branch `T_k` in `S(ψ)`. -/
@[expose] def branchLeaf (ψ : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hn : 1 ≤ n) (a : Fin (ψ n)) :
    ZarichnyiTreeS ψ :=
  Metric.TreeGluedSpace.piecePt (.branch k hk (.leaf n hn a) (by intro h; cases h)) PUnit.unit

end Papers.arxiv_2211_10761

end
