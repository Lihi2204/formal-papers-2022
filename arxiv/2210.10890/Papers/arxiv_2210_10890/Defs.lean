module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinliang Liu, Bo Xu, Shuhao Cao, Lei Zhang,
   "Mitigating spectral bias for the multiscale operator learning", arXiv:2210.10890 (v1),
   https://arxiv.org/abs/2210.10890v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Foundational Definitions for Hierarchical Attention Neural Operators

This module formalizes the core mathematical definitions from Sections 2.1, 2.3, and 2.4 of
Xinliang Liu, Bo Xu, Shuhao Cao, and Lei Zhang, *"Mitigating spectral bias for the multiscale
operator learning"* (`arXiv:2210.10890v1`):

1. **Operator learning objective (`Section 2.1`)**: expected risk `expectedRisk` and optimal
   parameter predicate `IsOptimalParam` for learning a parameter-to-solution operator `𝒮 : A → U`
   by a parametric neural operator `𝒩 : A → Θ → U` under loss `ℒ : U → U → ℝ` and input measure `μ`.
2. **Hierarchical index trees (`Sections 2.1.1, 2.3.1, 2.3.4`)**: `b`-ary tree index sets
   `TreeIndex b m` (`Fin m → Fin b`, with `b = 4` for 2D quadtrees and `b = 2` for 1D binary
   trees), child concatenation `childIndex`, parent projection `parentIndex`, child sets `childSet`,
   ancestor restrictions `ancestorAt`, and descendant sets `descendantSet`.
3. **HANO architecture configuration and parameters (`Sections 2.3--2.4`)**: `HierarchyConfig`
   (depth `r = depthPred + 1`, branching factor `b`, levelwise channel dimensions `𝒞^{(m)}`, and
   local attention neighborhoods `𝒩^{(m)}(i)`) and `HanoWeights` (finest-level query/key/value
   projections `W^Q, W^K, W^V`, level-transition reduce matrices
   `R_s^{(m)} ∈ ℝ^{𝒞^{(m)} × 𝒞^{(m+1)}}`, decompose matrices
   `D_s^{(m)} ∈ ℝ^{𝒞^{(m)} × 𝒞^{(m+1)}}`, and attention scaling factors), together with
   non-degenerate instantiations `paperVaryingChannelConfig` and `uniformAveragingWeights`.

## Source correspondence

- Section 2.1 (`v2_jcp.tex`, lines 265--270): `expectedRisk`, `IsOptimalParam`.
- Section 2.1.1 (`v2_jcp.tex`, lines 287--298) & Section 2.3.1 (`v2_jcp.tex`, lines 386--396):
  `TreeIndex`, `childIndex`, `parentIndex`, `childSlot`, `childSet`, `ancestorAt`, `descendantSet`.
- Sections 2.3.1--2.4 (`v2_jcp.tex`, lines 386--430, 636--675): `HierarchyConfig`, `HanoWeights`,
  `paperVaryingChannelConfig`, `uniformAveragingWeights`.

## Formalization Notes

In `v2_jcp.tex` Section 2.3.1 (line 395) and Section 2.3.4 (line 510), the reduce matrices
`R_s^{(m)}` mapping level-`(m+1)` tokens in `ℝ^{𝒞^{(m+1)}}` to level-`m` tokens in `ℝ^{𝒞^{(m)}}`
are written as belonging to `ℝ^{𝒞^{(m-1)} × 𝒞^{(m)}}` rather than `ℝ^{𝒞^{(m)} × 𝒞^{(m+1)}}`.
`HanoWeights.reduceQ`, `HanoWeights.reduceK`, and `HanoWeights.reduceV` use the dimensionally
consistent matrix space `Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ`
(matching `HanoWeights.decompose`, `v2_jcp.tex` line 413).
-/

@[expose] public section

namespace Papers.arxiv_2210_10890

section OperatorLearning

variable {A U Θ : Type*} [MeasurableSpace A]

/-- Expected risk `𝔼_{a ~ μ}[ℒ(𝒩(a, θ), 𝒮(a))]` of a parametric neural operator `𝒩`
approximating a solution operator `𝒮` under loss functional `ℒ` and input measure `μ`. -/
noncomputable def expectedRisk (S : A → U) (N : A → Θ → U) (L : U → U → ℝ)
    (μ : MeasureTheory.Measure A) (θ : Θ) : ℝ :=
  ∫ a, L (N a θ) (S a) ∂μ

/-- Unfolding lemma for `expectedRisk`. -/
theorem expectedRisk_def (S : A → U) (N : A → Θ → U) (L : U → U → ℝ)
    (μ : MeasureTheory.Measure A) (θ : Θ) :
    expectedRisk S N L μ θ = ∫ a, L (N a θ) (S a) ∂μ :=
  rfl

/-- A parameter `θ* ∈ Θ` is optimal for the operator learning problem if it minimizes the
expected risk `expectedRisk S N L μ` over all `θ ∈ Θ`. -/
def IsOptimalParam (S : A → U) (N : A → Θ → U) (L : U → U → ℝ)
    (μ : MeasureTheory.Measure A) (θStar : Θ) : Prop :=
  ∀ θ : Θ, expectedRisk S N L μ θStar ≤ expectedRisk S N L μ θ

/-- Unfolding lemma for `IsOptimalParam`. -/
theorem isOptimalParam_def (S : A → U) (N : A → Θ → U) (L : U → U → ℝ)
    (μ : MeasureTheory.Measure A) (θStar : Θ) :
    IsOptimalParam S N L μ θStar ↔
      ∀ θ : Θ, expectedRisk S N L μ θStar ≤ expectedRisk S N L μ θ :=
  Iff.rfl

/-- Expected risk is nonnegative whenever the loss functional is pointwise nonnegative. -/
theorem expectedRisk_nonneg {S : A → U} {N : A → Θ → U} {L : U → U → ℝ}
    (hL : ∀ u v : U, 0 ≤ L u v) (μ : MeasureTheory.Measure A) (θ : Θ) :
    0 ≤ expectedRisk S N L μ θ := by
  rw [expectedRisk_def]
  exact MeasureTheory.integral_nonneg fun a ↦ hL (N a θ) (S a)

/-- Exact operator recovery achieves zero expected risk when diagonal loss vanishes. -/
theorem expectedRisk_eq_zero_of_eq {S : A → U} {N : A → Θ → U} {L : U → U → ℝ}
    (hL0 : ∀ u : U, L u u = 0) (μ : MeasureTheory.Measure A) {θ : Θ}
    (hN : ∀ a : A, N a θ = S a) :
    expectedRisk S N L μ θ = 0 := by
  rw [expectedRisk_def]
  simp [hN, hL0]

/-- Any parameter that reproduces `𝒮` pointwise is optimal for any nonnegative loss vanishing on
the diagonal. -/
theorem isOptimalParam_of_eq {S : A → U} {N : A → Θ → U} {L : U → U → ℝ}
    (hL0 : ∀ u : U, L u u = 0) (hL : ∀ u v : U, 0 ≤ L u v)
    (μ : MeasureTheory.Measure A) {θStar : Θ} (hN : ∀ a : A, N a θStar = S a) :
    IsOptimalParam S N L μ θStar := by
  intro θ
  rw [expectedRisk_eq_zero_of_eq hL0 μ hN]
  exact expectedRisk_nonneg hL μ θ

end OperatorLearning

section TreeIndex

/-- Index set `ℐ^{(m)} = {0, ..., b - 1}^m` of level-`m` tokens in a `b`-ary hierarchical
discretization (`b = 4` for a 2D quadtree, `b = 2` for a 1D binary tree). -/
def TreeIndex (b m : ℕ) : Type :=
  Fin m → Fin b

instance instFintypeTreeIndex (b m : ℕ) : Fintype (TreeIndex b m) :=
  Pi.instFintype

instance instDecidableEqTreeIndex (b m : ℕ) : DecidableEq (TreeIndex b m) :=
  inferInstanceAs (DecidableEq (Fin m → Fin b))

/-- Unfolding lemma for `TreeIndex`. -/
theorem treeIndex_def (b m : ℕ) : TreeIndex b m = (Fin m → Fin b) :=
  rfl

/-- Extensionality for `TreeIndex b m`. -/
@[ext]
theorem treeIndex_ext {b m : ℕ} {i j : TreeIndex b m} (h : ∀ k : Fin m, i k = j k) :
    i = j :=
  funext h

/-- The cardinality of the level-`m` `b`-ary tree index set `ℐ^{(m)}` is `b ^ m`. -/
@[simp]
theorem card_treeIndex (b m : ℕ) : Fintype.card (TreeIndex b m) = b ^ m := by
  change Fintype.card (Fin m → Fin b) = b ^ m
  simp

/-- Concatenation `(i, s) ∈ ℐ^{(m + 1)}` of a level-`m` index `i` and child slot `s ∈ Fin b`. -/
def childIndex {b m : ℕ} (i : TreeIndex b m) (s : Fin b) : TreeIndex b (m + 1) :=
  Fin.snoc i s

/-- Parent index `i ∈ ℐ^{(m)}` obtained by dropping the finest coordinate of `j ∈ ℐ^{(m + 1)}`. -/
def parentIndex {b m : ℕ} (j : TreeIndex b (m + 1)) : TreeIndex b m :=
  Fin.init j

/-- Child slot `s ∈ Fin b` (last coordinate) of a level-`(m + 1)` index `j ∈ ℐ^{(m + 1)}`. -/
def childSlot {b m : ℕ} (j : TreeIndex b (m + 1)) : Fin b :=
  j (Fin.last m)

/-- The parent of `childIndex i s` is `i`. -/
@[simp]
theorem parentIndex_childIndex {b m : ℕ} (i : TreeIndex b m) (s : Fin b) :
    parentIndex (childIndex i s) = i :=
  Fin.init_snoc (α := fun _ ↦ Fin b) s i

/-- The child slot of `childIndex i s` is `s`. -/
@[simp]
theorem childSlot_childIndex {b m : ℕ} (i : TreeIndex b m) (s : Fin b) :
    childSlot (childIndex i s) = s :=
  Fin.snoc_last (α := fun _ ↦ Fin b) s i

/-- Every level-`(m + 1)` index decomposes uniquely as
`childIndex (parentIndex j) (childSlot j)`. -/
@[simp]
theorem childIndex_parentIndex_childSlot {b m : ℕ} (j : TreeIndex b (m + 1)) :
    childIndex (parentIndex j) (childSlot j) = j :=
  Fin.snoc_init_self j

/-- `childIndex` is injective in the pair `(i, s)`. -/
theorem childIndex_injective {b m : ℕ} :
    Function.Injective (fun p : TreeIndex b m × Fin b ↦ childIndex p.1 p.2) := by
  intro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ h
  have hi : i₁ = i₂ := by
    simpa only [parentIndex_childIndex] using congrArg parentIndex h
  have hs : s₁ = s₂ := by
    simpa only [childSlot_childIndex] using congrArg childSlot h
  exact Prod.ext hi hs

/-- The child index set `i^{(m, m + 1)} = {(i, 0), ..., (i, b - 1)} ⊆ ℐ^{(m + 1)}` of `i`. -/
def childSet {b m : ℕ} (i : TreeIndex b m) : Finset (TreeIndex b (m + 1)) :=
  Finset.univ.image (childIndex i)

/-- Unfolding lemma for `childSet`. -/
theorem childSet_def {b m : ℕ} (i : TreeIndex b m) :
    childSet i = Finset.univ.image (childIndex i) :=
  rfl

/-- Membership in `childSet i` is characterized by equality of `parentIndex`. -/
@[simp]
theorem mem_childSet_iff {b m : ℕ} (i : TreeIndex b m) (j : TreeIndex b (m + 1)) :
    j ∈ childSet i ↔ parentIndex j = i := by
  simp only [childSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, rfl⟩
    exact parentIndex_childIndex i s
  · intro h
    refine ⟨childSlot j, ?_⟩
    rw [← h, childIndex_parentIndex_childSlot]

/-- Each node `i ∈ ℐ^{(m)}` has exactly `b` children in `ℐ^{(m + 1)}`. -/
@[simp]
theorem card_childSet {b m : ℕ} (i : TreeIndex b m) : (childSet i).card = b := by
  rw [childSet, Finset.card_image_of_injective _ (fun s₁ s₂ h ↦ ?_), Finset.card_univ,
    Fintype.card_fin]
  simpa only [childSlot_childIndex] using congrArg childSlot h

/-- Level-`m` ancestor of a level-`k` index (`m ≤ k`), obtained by keeping the first `m`
coordinates. -/
def ancestorAt {b m k : ℕ} (hmk : m ≤ k) (j : TreeIndex b k) : TreeIndex b m :=
  fun t ↦ j (Fin.castLE hmk t)

/-- At equal levels, `ancestorAt` is the identity. -/
@[simp]
theorem ancestorAt_refl {b m : ℕ} (hm : m ≤ m) (i : TreeIndex b m) :
    ancestorAt hm i = i := by
  ext t
  rfl

/-- Taking the level-`m` ancestor (`m ≤ k`) of `childIndex j s` (`j : TreeIndex b k`) drops the
finest coordinate `s` and takes `ancestorAt hmk j`. -/
@[simp]
theorem ancestorAt_childIndex {b m k : ℕ} (hmk : m ≤ k) (j : TreeIndex b k) (s : Fin b) :
    ancestorAt (Nat.le_succ_of_le hmk) (childIndex j s) = ancestorAt hmk j :=
  funext fun t ↦ Fin.snoc_castSucc (α := fun _ ↦ Fin b) s j (Fin.castLE hmk t)

/-- Ancestor restriction is transitive across levels `m ≤ k ≤ l`. -/
theorem ancestorAt_trans {b m k l : ℕ} (hmk : m ≤ k) (hkl : k ≤ l) (x : TreeIndex b l) :
    ancestorAt hmk (ancestorAt hkl x) = ancestorAt (Nat.le_trans hmk hkl) x := by
  ext t
  rfl

/-- Set of level-`k` descendants of a level-`m` node `i` (`m ≤ k`). -/
def descendantSet {b m k : ℕ} (hmk : m ≤ k) (i : TreeIndex b m) : Finset (TreeIndex b k) :=
  Finset.univ.filter (fun j ↦ ancestorAt hmk j = i)

/-- A level-`k` node belongs to `descendantSet hmk i` iff its level-`m` ancestor is `i`. -/
@[simp]
theorem mem_descendantSet_iff {b m k : ℕ} (hmk : m ≤ k) (i : TreeIndex b m)
    (j : TreeIndex b k) :
    j ∈ descendantSet hmk i ↔ ancestorAt hmk j = i := by
  simp [descendantSet]

/-- At equal levels, `descendantSet` is the singleton `{i}`. -/
@[simp]
theorem descendantSet_refl {b m : ℕ} (hm : m ≤ m) (i : TreeIndex b m) :
    descendantSet hm i = {i} := by
  ext j
  simp

end TreeIndex

section HanoStructure

/-- Configuration of a hierarchical attention tree with `depth = depthPred + 1 ≥ 1` levels,
branching factor `branching ≥ 1`, levelwise channel dimensions `channels l` (`𝒞^{(l + 1)}`),
and local attention neighbor sets `neighbors l i` (`𝒩^{(l + 1)}(i)`). -/
@[ext]
structure HierarchyConfig where
  /-- One less than the total number of hierarchical levels (`r = depthPred + 1 ≥ 1`). -/
  depthPred : ℕ
  /-- Tree branching factor `b` (`b = 4` for a 2D quadtree, `b = 2` for a 1D binary tree). -/
  branching : ℕ
  /-- Positivity of the branching factor (`b ≥ 1`). -/
  branching_pos : 1 ≤ branching
  /-- Feature channel dimension `𝒞^{(l + 1)}` at level `l : Fin (depthPred + 1)`. -/
  channels : Fin (depthPred + 1) → ℕ
  /-- Local attention neighbor set `𝒩^{(l + 1)}(i)` (excluding or including `i`, before taking
  `∪ {i}`) for each level `l` and token `i ∈ ℐ^{(l + 1)}`. -/
  neighbors : ∀ l : Fin (depthPred + 1),
    TreeIndex branching (l.val + 1) → Finset (TreeIndex branching (l.val + 1))

/-- Total number of hierarchical levels `r = depthPred + 1 ≥ 1`. -/
def HierarchyConfig.depth (cfg : HierarchyConfig) : ℕ :=
  cfg.depthPred + 1

/-- The number of levels `r` is always at least `1`. -/
theorem HierarchyConfig.depth_pos (cfg : HierarchyConfig) : 1 ≤ cfg.depth :=
  Nat.le_add_left 1 cfg.depthPred

/-- Level-`(l + 1)` tree index type `ℐ^{(l + 1)}` for `l : Fin (cfg.depthPred + 1)`. -/
abbrev HierarchyConfig.LevelIndex (cfg : HierarchyConfig) (l : Fin (cfg.depthPred + 1)) : Type :=
  TreeIndex cfg.branching (l.val + 1)

/-- Unfolding lemma for `HierarchyConfig.LevelIndex`. -/
theorem HierarchyConfig.levelIndex_def (cfg : HierarchyConfig) (l : Fin (cfg.depthPred + 1)) :
    cfg.LevelIndex l = TreeIndex cfg.branching (l.val + 1) :=
  rfl

/-- Cardinality of `cfg.LevelIndex l` is `cfg.branching ^ (l.val + 1)`. -/
theorem HierarchyConfig.card_levelIndex (cfg : HierarchyConfig) (l : Fin (cfg.depthPred + 1)) :
    Fintype.card (cfg.LevelIndex l) = cfg.branching ^ (l.val + 1) :=
  card_treeIndex cfg.branching (l.val + 1)

/-- Finest-level index `Fin.last cfg.depthPred` corresponding to level `r = depthPred + 1`. -/
def HierarchyConfig.finestLevel (cfg : HierarchyConfig) : Fin (cfg.depthPred + 1) :=
  Fin.last cfg.depthPred

/-- Coarsest-level index `0` corresponding to level `1`. -/
def HierarchyConfig.coarsestLevel (cfg : HierarchyConfig) : Fin (cfg.depthPred + 1) :=
  0

/-- Unfolding lemma for `HierarchyConfig.depth`. -/
theorem HierarchyConfig.depth_def (cfg : HierarchyConfig) : cfg.depth = cfg.depthPred + 1 :=
  rfl

/-- Unfolding lemma for `HierarchyConfig.finestLevel`. -/
theorem HierarchyConfig.finestLevel_def (cfg : HierarchyConfig) :
    cfg.finestLevel = Fin.last cfg.depthPred :=
  rfl

/-- Unfolding lemma for `HierarchyConfig.coarsestLevel`. -/
theorem HierarchyConfig.coarsestLevel_def (cfg : HierarchyConfig) :
    cfg.coarsestLevel = 0 :=
  rfl

/-- Learnable parameters of a single Hierarchical Attention Neural Operator (HANO) V-cycle
(`v2_jcp.tex`, Algorithm 1 and Sections 2.3.1--2.3.4):
- finest-level linear projections `wQ, wK, wV ∈ ℝ^{𝒞^{(r)} × 𝒞^{(r)}}`;
- level-transition reduce matrices `reduceQ, reduceK, reduceV` with blocks
  `R_s^{(m)} ∈ ℝ^{𝒞^{(m)} × 𝒞^{(m + 1)}}` for `1 ≤ m ≤ r - 1` and `s ∈ Fin b`;
- level-transition decompose matrices `decompose` with blocks
  `D_s^{(m)} ∈ ℝ^{𝒞^{(m)} × 𝒞^{(m + 1)}}`;
- levelwise dot-product scaling factors `scale l` (typically `√𝒞^{(l + 1)}` or `1`). -/
@[ext]
structure HanoWeights (cfg : HierarchyConfig) where
  /-- Finest-level query projection matrix `W^Q ∈ ℝ^{𝒞^{(r)} × 𝒞^{(r)}}`. -/
  wQ : Matrix (Fin (cfg.channels cfg.finestLevel)) (Fin (cfg.channels cfg.finestLevel)) ℝ
  /-- Finest-level key projection matrix `W^K ∈ ℝ^{𝒞^{(r)} × 𝒞^{(r)}}`. -/
  wK : Matrix (Fin (cfg.channels cfg.finestLevel)) (Fin (cfg.channels cfg.finestLevel)) ℝ
  /-- Finest-level value projection matrix `W^V ∈ ℝ^{𝒞^{(r)} × 𝒞^{(r)}}`. -/
  wV : Matrix (Fin (cfg.channels cfg.finestLevel)) (Fin (cfg.channels cfg.finestLevel)) ℝ
  /-- Query reduce matrices `R_{Q,s}^{(m)} ∈ ℝ^{𝒞^{(m)} × 𝒞^{(m + 1)}}`. -/
  reduceQ : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
    Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ
  /-- Key reduce matrices `R_{K,s}^{(m)} ∈ ℝ^{𝒞^{(m)} × 𝒞^{(m + 1)}}`. -/
  reduceK : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
    Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ
  /-- Value reduce matrices `R_{V,s}^{(m)} ∈ ℝ^{𝒞^{(m)} × 𝒞^{(m + 1)}}`. -/
  reduceV : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
    Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ
  /-- Decompose matrices `D_s^{(m)} ∈ ℝ^{𝒞^{(m)} × 𝒞^{(m + 1)}}`. -/
  decompose : ∀ t : Fin cfg.depthPred, Fin cfg.branching →
    Matrix (Fin (cfg.channels t.castSucc)) (Fin (cfg.channels t.succ)) ℝ
  /-- Levelwise attention dot-product denominator `scale l` (e.g. `√𝒞^{(l + 1)}` or `1`). -/
  scale : Fin (cfg.depthPred + 1) → ℝ

/-- Three-level quadtree configuration (`r = 3`, `b = 4`) with varying channel schedule
`𝒞^{(1)} = 4 C`, `𝒞^{(2)} = 2 C`, `𝒞^{(3)} = C` as described in `v2_jcp.tex` Section 2.4
(lines 643--649). -/
def paperVaryingChannelConfig (baseChannels : ℕ) : HierarchyConfig where
  depthPred := 2
  branching := 4
  branching_pos := by decide
  channels := fun l ↦
    match l.val with
    | 0 => 4 * baseChannels
    | 1 => 2 * baseChannels
    | _ => baseChannels
  neighbors := fun _ _ ↦ Finset.univ

/-- Depth parameter `depthPred = 2` for `paperVaryingChannelConfig`. -/
@[simp]
theorem paperVaryingChannelConfig_depthPred (baseChannels : ℕ) :
    (paperVaryingChannelConfig baseChannels).depthPred = 2 :=
  rfl

/-- Branching factor `4` for `paperVaryingChannelConfig`. -/
@[simp]
theorem paperVaryingChannelConfig_branching (baseChannels : ℕ) :
    (paperVaryingChannelConfig baseChannels).branching = 4 :=
  rfl

/-- Channel dimension schedule for `paperVaryingChannelConfig`. -/
@[simp]
theorem paperVaryingChannelConfig_channels (baseChannels : ℕ) (l : Fin 3) :
    (paperVaryingChannelConfig baseChannels).channels l =
      match l.val with
      | 0 => 4 * baseChannels
      | 1 => 2 * baseChannels
      | _ => baseChannels :=
  rfl

/-- Channel dimension schedule for `paperVaryingChannelConfig` with dependent `Fin` index. -/
@[simp]
theorem paperVaryingChannelConfig_channels_apply (baseChannels : ℕ)
    (l : Fin ((paperVaryingChannelConfig baseChannels).depthPred + 1)) :
    (paperVaryingChannelConfig baseChannels).channels l =
      match l.val with
      | 0 => 4 * baseChannels
      | 1 => 2 * baseChannels
      | _ => baseChannels :=
  rfl

/-- Non-degenerate HANO weights on any uniform-channel `HierarchyConfig` with channel dimension
`C` and neighbor family `neighbors`, using identity projections at the finest level, `1 / b`
child averaging for `reduce`, broadcasting (`1`) for `decompose`, and `√C` dot-product scaling. -/
noncomputable def uniformAveragingWeights (depthPred branching : ℕ) (hb : 1 ≤ branching)
    (C : ℕ)
    (neighbors : ∀ l : Fin (depthPred + 1),
      TreeIndex branching (l.val + 1) → Finset (TreeIndex branching (l.val + 1))) :
    HanoWeights
      { depthPred := depthPred
        branching := branching
        branching_pos := hb
        channels := fun _ ↦ C
        neighbors := neighbors } where
  wQ := 1
  wK := 1
  wV := 1
  reduceQ := fun _ _ ↦ ((1 : ℝ) / (branching : ℝ)) • (1 : Matrix (Fin C) (Fin C) ℝ)
  reduceK := fun _ _ ↦ ((1 : ℝ) / (branching : ℝ)) • (1 : Matrix (Fin C) (Fin C) ℝ)
  reduceV := fun _ _ ↦ ((1 : ℝ) / (branching : ℝ)) • (1 : Matrix (Fin C) (Fin C) ℝ)
  decompose := fun _ _ ↦ (1 : Matrix (Fin C) (Fin C) ℝ)
  scale := fun _ ↦ Real.sqrt C

end HanoStructure

end Papers.arxiv_2210_10890
