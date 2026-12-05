module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Thompson, Davin Hemmila, "Collapsing
   Maps and Quasi-Isometries", arXiv:2202.05915, https://arxiv.org/abs/2202.05915. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Topology.MetricSpace.Intrinsic.Basic
public import Papers.arxiv_2202_05915.BCMetric

import Mathlib.Tactic

/-!
# Collapsing Sets, Quotient Equivalence Relations, and Collapsed Semimetrics

This module formalizes Section 1.2 of Thompson and Hemmila, *Collapsing Maps and Quasi-Isometries*
(`arXiv:2202.05915`), covering Lipschitz graphs, collapsing sets and maps, the collapsing
equivalence relation (Lemma 1.2), the deformed quotient distance $\rho_\phi$, and Theorem 1:

1. **Lipschitz graph examples**: `lipschitzWith_sineShift` ($y = \sin x + 1$, Example 1.5),
   `lipschitzWith_cosineTwo` ($y = \cos(2x)$, Example 1.7), and `lipschitzWith_sineCurve`
   ($y = \sin x$, Example 2.1).
2. **Collapsing spaces (`CollapsingSpace` and `MetricCollapsingSpace`)**:
   - `CollapsingSpace X d`: models a space $(X, d)$ with collapsing subset $S \subseteq X$,
     transverse retract $T \subseteq S$, fiber retraction $\pi_T : S \to T$, distance-to-set
     $r_x$, closest-point map $x \mapsto x_S \in S$ with unique closest-fiber invariance, fiber
     bound $f \ge 0$, and intrinsic path semimetric $d_T$ on $T$ satisfying
     $d(u, v) \le d_T(u, v) \le L \, d(u, v)$.
   - `MetricCollapsingSpace X`: specializes `CollapsingSpace` to any `[MetricSpace X]` using
     Mathlib's `Metric.infDist x S` for $r_x$ and TauCeti's `TauCeti.intrinsicEDist` on $T$ for
     $d_T$, deriving $d(u, v) \le d_T(u, v)$ automatically from `TauCeti.edist_le_intrinsicEDist`.
3. **Collapsing relation and Theorem 1**:
   - `collapsingRel` and `equivalence_collapsingRel` (Lemma 1.2): $x \sim y$ iff $x = y$ or both
     $x, y \in S$ map to the same point of $T$.
   - `CollapsingSpace.CollapsedSpace` ($X^* = X / \sim$), `CollapsingSpace.collapsingMap`
     ($\phi(x) = [x]$), and `CollapsingSpace.collapsedDist` ($\rho_\phi$).
   - `CollapsingSpace.isSemimetric_collapsedDist` (Theorem 1): if $(X, d)$ is a semimetric
     space, then $(X^*, \rho_\phi)$ is a semimetric space.

## Main declarations

- `lipschitzWith_sineShift`, `lipschitzWith_cosineTwo`, `lipschitzWith_sineCurve`.
- `collapsingRel`, `equivalence_collapsingRel`.
- `CollapsingSpace`, `MetricCollapsingSpace`, `MetricCollapsingSpace.toCollapsingSpace`.
- `CollapsingSpace.CollapsedSpace`, `CollapsingSpace.collapsingMap`,
  `CollapsingSpace.collapsedDist`, `CollapsingSpace.isSemimetric_collapsedDist`.
-/

@[expose] public section

open Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2202_05915

/-! ### Lipschitz Graph Witnesses (Section 1.2) -/

section GraphLipschitz

/-- Example 1.5: $x \mapsto \sin x + 1$ is globally $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_sineShift : LipschitzWith 1 (fun x : ℝ ↦ Real.sin x + 1) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa [Real.dist_eq, one_mul] using Real.abs_sin_sub_sin_le x y

/-- Example 1.7: $x \mapsto \cos(2x)$ is globally $2$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_cosineTwo : LipschitzWith 2 (fun x : ℝ ↦ Real.cos (2 * x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hcos : |Real.cos (2 * x) - Real.cos (2 * y)| ≤ |2 * x - 2 * y| :=
    Real.abs_cos_sub_cos_le (2 * x) (2 * y)
  have hmul : |2 * x - 2 * y| = 2 * |x - y| := by
    rw [← mul_sub, abs_mul, abs_of_pos two_pos]
  simpa [Real.dist_eq, NNReal.coe_ofNat] using hcos.trans_eq hmul

/-- Example 2.1: $x \mapsto \sin x$ is globally $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_sineCurve : LipschitzWith 1 (fun x : ℝ ↦ Real.sin x) :=
  Real.lipschitzWith_sin

end GraphLipschitz

/-! ### Collapsing Relation (Lemma 1.2) -/

section CollapsingRelation

variable {X : Type*}

/-- The collapsing relation $\sim$ associated to a subset $S \subseteq X$ and fiber retraction
$\pi : S \to T$: two points $x, y \in X$ satisfy $x \sim y$ if and only if $x = y$, or both
$x, y \in S$ lie in the same fiber ($\pi(x) = \pi(y)$). -/
def collapsingRel {S T : Set X} (retract : S → T) (x y : X) : Prop :=
  x = y ∨ ∃ (hx : x ∈ S) (hy : y ∈ S), retract ⟨x, hx⟩ = retract ⟨y, hy⟩

/-- Definitional unfolding of `collapsingRel`. -/
lemma collapsingRel_def {S T : Set X} (retract : S → T) (x y : X) :
    collapsingRel retract x y =
      (x = y ∨ ∃ (hx : x ∈ S) (hy : y ∈ S), retract ⟨x, hx⟩ = retract ⟨y, hy⟩) :=
  rfl

/-- Logical characterization of `collapsingRel`. -/
@[simp, grind =]
lemma collapsingRel_iff {S T : Set X} {retract : S → T} {x y : X} :
    collapsingRel retract x y ↔
      x = y ∨ ∃ (hx : x ∈ S) (hy : y ∈ S), retract ⟨x, hx⟩ = retract ⟨y, hy⟩ :=
  Iff.rfl

/-- **Lemma 1.2**: the collapsing relation is an equivalence relation on $X$. -/
theorem equivalence_collapsingRel {S T : Set X} (retract : S → T) :
    Equivalence (collapsingRel retract) where
  refl x := Or.inl rfl
  symm {x y} h := by
    rcases h with rfl | ⟨hx, hy, heq⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hy, hx, heq.symm⟩
  trans {x y z} hxy hyz := by
    rcases hxy with rfl | ⟨hx, hy, h1⟩
    · exact hyz
    · rcases hyz with rfl | ⟨hy', hz, h2⟩
      · exact Or.inr ⟨hx, hy, h1⟩
      · exact Or.inr ⟨hx, hz, h1.trans h2⟩

/-- Points outside $S$ have singleton equivalence classes under `collapsingRel`. -/
lemma eq_of_notMem_of_collapsingRel {S T : Set X} {retract : S → T} {x y : X}
    (hx : x ∉ S) (h : collapsingRel retract x y) : x = y := by
  rcases h with rfl | ⟨hx', -, -⟩
  · rfl
  · exact absurd hx' hx

/-- Membership in $S$ is invariant under `collapsingRel`. -/
lemma mem_iff_of_collapsingRel {S T : Set X} {retract : S → T} {x y : X}
    (h : collapsingRel retract x y) : x ∈ S ↔ y ∈ S := by
  rcases h with rfl | ⟨hx, hy, -⟩
  · exact Iff.rfl
  · exact iff_of_true hx hy

end CollapsingRelation

/-! ### Collapsing Spaces, Quotient Semimetric, and Theorem 1 -/

section CollapsingSpaceDef

/-- A space $(X, d)$ equipped with a collapsing subset $S \subseteq X$, transverse retract
$T \subseteq S$, fiber retraction $\pi : S \to T$, distance-to-set function $r_x$, closest-point
projection $x \mapsto x_S \in S$ with unique closest-fiber invariance, fiber bound $f \ge 0$, and
an intrinsic path semimetric $d_T$ on $T$ satisfying $d(u, v) \le d_T(u, v) \le L d(u, v)$. -/
@[ext]
structure CollapsingSpace (X : Type*) (d : X → X → ℝ) where
  /-- The collapsing subset $S \subseteq X$. -/
  collapseSet : Set X
  /-- Nonemptiness of $S$. -/
  collapseSet_nonempty : collapseSet.Nonempty
  /-- The transverse retract subset $T \subseteq S$. -/
  retractSet : Set X
  /-- Inclusion $T \subseteq S$. -/
  retractSet_subset : retractSet ⊆ collapseSet
  /-- Fiber retraction $\pi : S \to T$ assigning each $x \in S$ to $x' = T \cap [x]$. -/
  retract : collapseSet → retractSet
  /-- `retract` fixes every point of $T$. -/
  retract_self : ∀ t : retractSet, retract ⟨t.1, retractSet_subset t.2⟩ = t
  /-- Distance $r_x$ from $x \in X$ to $S$. -/
  distToSet : X → ℝ
  /-- Nonnegativity $r_x \ge 0$. -/
  distToSet_nonneg : ∀ x : X, 0 ≤ distToSet x
  /-- Vanishing characterization $r_x = 0 \iff x \in S$ (encoding closedness of $S$). -/
  distToSet_eq_zero_iff : ∀ x : X, distToSet x = 0 ↔ x ∈ collapseSet
  /-- Infimal bound $r_x \le d(x, s)$ for all $s \in S$. -/
  distToSet_le : ∀ x : X, ∀ s ∈ collapseSet, distToSet x ≤ d x s
  /-- Closest-point projection $x \mapsto x_S \in S$ realizing $d(x, x_S) = r_x$. -/
  projS : X → collapseSet
  /-- Realization of $r_x$: $d(x, x_S) = r_x$. -/
  dist_projS : ∀ x : X, d x (projS x).1 = distToSet x
  /-- Unique closest-fiber invariance: every point $s \in S$ achieving $d(x, s) = r_x$ lies in
  the same fiber as $x_S$. -/
  unique_closest_fiber : ∀ (x : X) (s : collapseSet),
    d x s.1 = distToSet x → retract s = retract (projS x)
  /-- Intrinsic path distance $d_T$ on $T$. -/
  pathDist : retractSet → retractSet → ℝ
  /-- $d_T$ is a semimetric on $T$. -/
  isSemimetric_pathDist : Metric.IsSemimetric pathDist
  /-- Path distance dominates ambient distance on $T$: $d(u, v) \le d_T(u, v)$. -/
  dist_le_pathDist : ∀ u v : retractSet, d u.1 v.1 ≤ pathDist u v
  /-- Upper bound $f \ge 0$ on fiber lengths. -/
  fiberBound : ℝ
  /-- Nonnegativity $f \ge 0$. -/
  fiberBound_nonneg : 0 ≤ fiberBound
  /-- Every point $s \in S$ has distance at most $f$ to its fiber representative $\pi(s) \in T$. -/
  dist_retract_le : ∀ s : collapseSet, d s.1 (retract s).1 ≤ fiberBound
  /-- Lipschitz constant $L \ge 0$ of $(T, d) \to (T, d_T)$. -/
  pathLipschitz : ℝ
  /-- Nonnegativity $L \ge 0$. -/
  pathLipschitz_nonneg : 0 ≤ pathLipschitz
  /-- $L$-Lipschitz bound $d_T(u, v) \le L \cdot d(u, v)$ on $T$. -/
  pathDist_le : ∀ u v : retractSet, pathDist u v ≤ pathLipschitz * d u.1 v.1

namespace CollapsingSpace

variable {X : Type*} {d : X → X → ℝ} (C : CollapsingSpace X d)

/-- The canonical `Setoid X` determined by `C.retract`. -/
def setoid : Setoid X :=
  ⟨collapsingRel C.retract, equivalence_collapsingRel C.retract⟩

/-- The collapsed quotient space $X^* = X / \sim$. -/
def CollapsedSpace : Type _ := Quotient C.setoid

/-- The collapsing quotient map $\phi : X \to X^*$, $\phi(x) = [x]$. -/
def collapsingMap (x : X) : C.CollapsedSpace := Quotient.mk C.setoid x

/-- Surjectivity of the collapsing map $\phi : X \to X^*$. -/
theorem surjective_collapsingMap : Function.Surjective C.collapsingMap :=
  Quotient.mk_surjective

/-- The projected representative $x' = \pi(x_S) \in T$ for any $x \in X$. -/
def rep (x : X) : C.retractSet := C.retract (C.projS x)

/-- For $x \in S$, `C.projS x` equals `⟨x, hx⟩` whenever $d$ is a semimetric. -/
lemma projS_of_mem (hd : Metric.IsSemimetric d) {x : X} (hx : x ∈ C.collapseSet) :
    C.projS x = ⟨x, hx⟩ := by
  have hr : C.distToSet x = 0 := (C.distToSet_eq_zero_iff x).mpr hx
  have hd0 : d x (C.projS x).1 = 0 := (C.dist_projS x).trans hr
  exact Subtype.ext (hd.eq_zero_iff.mp hd0).symm

/-- For $x \in S$, `C.rep x` agrees with `C.retract ⟨x, hx⟩`. -/
lemma rep_of_mem (hd : Metric.IsSemimetric d) {x : X} (hx : x ∈ C.collapseSet) :
    C.rep x = C.retract ⟨x, hx⟩ := by
  dsimp only [rep]
  rw [C.projS_of_mem hd hx]

/-- `C.distToSet` is invariant under the collapsing relation. -/
lemma distToSet_congr {x y : X} (h : collapsingRel C.retract x y) :
    C.distToSet x = C.distToSet y := by
  rcases h with rfl | ⟨hx, hy, -⟩
  · rfl
  · rw [(C.distToSet_eq_zero_iff x).mpr hx, (C.distToSet_eq_zero_iff y).mpr hy]

/-- `C.rep` is invariant under the collapsing relation. -/
lemma rep_congr (hd : Metric.IsSemimetric d) {x y : X} (h : collapsingRel C.retract x y) :
    C.rep x = C.rep y := by
  rcases h with rfl | ⟨hx, hy, hre⟩
  · rfl
  · rw [C.rep_of_mem hd hx, C.rep_of_mem hd hy, hre]

/-- Unquotiented collapsed distance formula on $X \times X$: equals $d(x, y)$ outside the
vicinity of $S$ ($d(x, y) \le r_x + r_y$) and $d_T(x', y') + r_x + r_y$ in the vicinity of $S$
($d(x, y) > r_x + r_y$). -/
noncomputable def collapsedDistRaw (x y : X) : ℝ :=
  if d x y ≤ C.distToSet x + C.distToSet y then d x y
  else C.pathDist (C.rep x) (C.rep y) + C.distToSet x + C.distToSet y

/-- Definitional unfolding of `collapsedDistRaw`. -/
lemma collapsedDistRaw_def (x y : X) :
    C.collapsedDistRaw x y =
      if d x y ≤ C.distToSet x + C.distToSet y then d x y
      else C.pathDist (C.rep x) (C.rep y) + C.distToSet x + C.distToSet y :=
  rfl

lemma collapsedDistRaw_self (hd : Metric.IsSemimetric d) (x : X) :
    C.collapsedDistRaw x x = 0 := by
  have hle : d x x ≤ C.distToSet x + C.distToSet x := by
    rw [hd.self]
    linarith [C.distToSet_nonneg x]
  rw [collapsedDistRaw_def]
  split_ifs
  exact hd.self x

lemma collapsedDistRaw_symm (hd : Metric.IsSemimetric d) (x y : X) :
    C.collapsedDistRaw x y = C.collapsedDistRaw y x := by
  rw [collapsedDistRaw_def, collapsedDistRaw_def]
  have hd_symm : d x y = d y x := hd.comm x y
  have hp_symm : C.pathDist (C.rep x) (C.rep y) = C.pathDist (C.rep y) (C.rep x) :=
    C.isSemimetric_pathDist.comm _ _
  by_cases h : d x y ≤ C.distToSet x + C.distToSet y
  · have h' : d y x ≤ C.distToSet y + C.distToSet x := by linarith
    split_ifs
    exact hd_symm
  · have h' : ¬ d y x ≤ C.distToSet y + C.distToSet x := by linarith
    split_ifs
    rw [hp_symm]
    ring

/-- On $S \times S$, `collapsedDistRaw x y` always equals `C.pathDist (C.rep x) (C.rep y)`. -/
lemma collapsedDistRaw_of_mem_of_mem (hd : Metric.IsSemimetric d) {x y : X}
    (hx : x ∈ C.collapseSet) (hy : y ∈ C.collapseSet) :
    C.collapsedDistRaw x y = C.pathDist (C.rep x) (C.rep y) := by
  have hrx : C.distToSet x = 0 := (C.distToSet_eq_zero_iff x).mpr hx
  have hry : C.distToSet y = 0 := (C.distToSet_eq_zero_iff y).mpr hy
  rw [collapsedDistRaw_def]
  split_ifs with h
  · have hd0 : d x y = 0 := le_antisymm (by linarith) (hd.nonneg x y)
    obtain rfl : x = y := hd.eq_zero_iff.mp hd0
    rw [hd.self, C.isSemimetric_pathDist.self]
  · rw [hrx, hry, add_zero, add_zero]

/-- When $x \in S$, `collapsedDistRaw x y` always equals
`C.pathDist (C.rep x) (C.rep y) + C.distToSet y`. -/
lemma collapsedDistRaw_of_mem_left (hd : Metric.IsSemimetric d) {x : X}
    (hx : x ∈ C.collapseSet) (y : X) :
    C.collapsedDistRaw x y = C.pathDist (C.rep x) (C.rep y) + C.distToSet y := by
  have hrx : C.distToSet x = 0 := (C.distToSet_eq_zero_iff x).mpr hx
  have hry_le : C.distToSet y ≤ d y x := C.distToSet_le y x hx
  rw [collapsedDistRaw_def]
  split_ifs with h
  · have hd_eq : d y x = C.distToSet y := le_antisymm (by rw [hd.comm]; linarith) hry_le
    have hfib : C.retract ⟨x, hx⟩ = C.retract (C.projS y) := C.unique_closest_fiber y ⟨x, hx⟩ hd_eq
    have hrep : C.rep x = C.rep y := (C.rep_of_mem hd hx).trans hfib
    rw [hrep, C.isSemimetric_pathDist.self, zero_add, hd.comm, hd_eq]
  · rw [hrx, add_zero]

/-- Well-definedness of `collapsedDistRaw` in the first argument under `collapsingRel`. -/
lemma collapsedDistRaw_congr_left (hd : Metric.IsSemimetric d) {x₁ x₂ y : X}
    (hx : collapsingRel C.retract x₁ x₂) :
    C.collapsedDistRaw x₁ y = C.collapsedDistRaw x₂ y := by
  rcases hx with rfl | ⟨hx₁, hx₂, hre⟩
  · rfl
  · rw [C.collapsedDistRaw_of_mem_left hd hx₁ y, C.collapsedDistRaw_of_mem_left hd hx₂ y,
      C.rep_of_mem hd hx₁, C.rep_of_mem hd hx₂, hre]

/-- Well-definedness of `collapsedDistRaw` in both arguments under `collapsingRel`. -/
lemma collapsedDistRaw_congr (hd : Metric.IsSemimetric d) {x₁ y₁ x₂ y₂ : X}
    (hx : collapsingRel C.retract x₁ x₂) (hy : collapsingRel C.retract y₁ y₂) :
    C.collapsedDistRaw x₁ y₁ = C.collapsedDistRaw x₂ y₂ := by
  calc
    C.collapsedDistRaw x₁ y₁ = C.collapsedDistRaw x₂ y₁ := C.collapsedDistRaw_congr_left hd hx
    _ = C.collapsedDistRaw y₁ x₂ := C.collapsedDistRaw_symm hd x₂ y₁
    _ = C.collapsedDistRaw y₂ x₂ := C.collapsedDistRaw_congr_left hd hy
    _ = C.collapsedDistRaw x₂ y₂ := C.collapsedDistRaw_symm hd y₂ x₂

/-- Definition 1.7: the collapsed distance $\rho_\phi : X^* \times X^* \to \mathbb{R}$ on the
quotient space $X^* = X / \sim$. -/
noncomputable def collapsedDist (hd : Metric.IsSemimetric d) :
    C.CollapsedSpace → C.CollapsedSpace → ℝ :=
  Quotient.lift₂ C.collapsedDistRaw fun _ _ _ _ hx hy ↦ C.collapsedDistRaw_congr hd hx hy

/-- Evaluation of `collapsedDist` on quotient classes `[x]` and `[y]`. -/
@[simp]
lemma collapsedDist_mk (hd : Metric.IsSemimetric d) (x y : X) :
    C.collapsedDist hd (C.collapsingMap x) (C.collapsingMap y) = C.collapsedDistRaw x y :=
  rfl

/-- Outside the vicinity of $S$ ($d(x, y) \le r_x + r_y$), the collapsed distance equals
$d(x, y)$. -/
theorem collapsedDist_eq_of_le (hd : Metric.IsSemimetric d) {x y : X}
    (h : d x y ≤ C.distToSet x + C.distToSet y) :
    C.collapsedDist hd (C.collapsingMap x) (C.collapsingMap y) = d x y := by
  rw [collapsedDist_mk, collapsedDistRaw_def]
  split_ifs
  rfl

/-- Inside the vicinity of $S$ ($r_x + r_y < d(x, y)$), the collapsed distance equals
$d_T(x', y') + r_x + r_y$. -/
theorem collapsedDist_eq_of_lt (hd : Metric.IsSemimetric d) {x y : X}
    (h : C.distToSet x + C.distToSet y < d x y) :
    C.collapsedDist hd (C.collapsingMap x) (C.collapsingMap y) =
      C.pathDist (C.rep x) (C.rep y) + C.distToSet x + C.distToSet y := by
  rw [collapsedDist_mk, collapsedDistRaw_def]
  split_ifs with hle
  · linarith
  · rfl

/-- For $x, y \in S$, the collapsed distance equals $d_T(x', y')$. -/
theorem collapsedDist_of_mem_of_mem (hd : Metric.IsSemimetric d) {x y : X}
    (hx : x ∈ C.collapseSet) (hy : y ∈ C.collapseSet) :
    C.collapsedDist hd (C.collapsingMap x) (C.collapsingMap y) =
      C.pathDist (C.rep x) (C.rep y) :=
  C.collapsedDistRaw_of_mem_of_mem hd hx hy

/-- For $x \in T$, its representative `C.rep x` has underlying point $x$. -/
lemma rep_val_of_mem_retractSet (hd : Metric.IsSemimetric d) {x : X}
    (hx : x ∈ C.retractSet) :
    (C.rep x).1 = x := by
  rw [C.rep_of_mem hd (C.retractSet_subset hx), C.retract_self ⟨x, hx⟩]

/-- Distance from `C.projS x` to `C.rep x` is bounded by `C.fiberBound`. -/
lemma dist_projS_rep_le (x : X) :
    d (C.projS x).1 (C.rep x).1 ≤ C.fiberBound :=
  C.dist_retract_le (C.projS x)

/-- **Theorem 1**: if $(X, d)$ is a semimetric space, then $(X^*, \rho_\phi)$ is a semimetric
space. -/
theorem isSemimetric_collapsedDist (hd : Metric.IsSemimetric d) :
    Metric.IsSemimetric (C.collapsedDist hd) := by
  rw [Metric.isSemimetric_iff]
  refine ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · refine Quotient.inductionOn₂ u v fun x y ↦ ?_
    change 0 ≤ C.collapsedDistRaw x y
    rw [collapsedDistRaw_def]
    split_ifs
    · exact hd.nonneg x y
    · have hp := C.isSemimetric_pathDist.nonneg (C.rep x) (C.rep y)
      have hrx := C.distToSet_nonneg x
      have hry := C.distToSet_nonneg y
      linarith
  · refine Quotient.inductionOn₂ u v fun x y ↦ ?_
    change C.collapsedDistRaw x y = 0 ↔ Quotient.mk C.setoid x = Quotient.mk C.setoid y
    constructor
    · intro h0
      rw [collapsedDistRaw_def] at h0
      split_ifs at h0 with hvic
      · obtain rfl : x = y := hd.eq_zero_iff.mp h0
        rfl
      · have hp := C.isSemimetric_pathDist.nonneg (C.rep x) (C.rep y)
        have hrx := C.distToSet_nonneg x
        have hry := C.distToSet_nonneg y
        have hrx0 : C.distToSet x = 0 := by linarith
        have hry0 : C.distToSet y = 0 := by linarith
        have hp0 : C.pathDist (C.rep x) (C.rep y) = 0 := by linarith
        have hxS : x ∈ C.collapseSet := (C.distToSet_eq_zero_iff x).mp hrx0
        have hyS : y ∈ C.collapseSet := (C.distToSet_eq_zero_iff y).mp hry0
        have hrep_eq : C.rep x = C.rep y := C.isSemimetric_pathDist.eq_zero_iff.mp hp0
        rw [C.rep_of_mem hd hxS, C.rep_of_mem hd hyS] at hrep_eq
        exact Quotient.sound (Or.inr ⟨hxS, hyS, hrep_eq⟩)
    · intro hq
      have hrel : collapsingRel C.retract x y := Quotient.exact hq
      rw [C.collapsedDistRaw_congr hd hrel (Or.inl rfl), C.collapsedDistRaw_self hd y]
  · refine Quotient.inductionOn₂ u v fun x y ↦ ?_
    exact C.collapsedDistRaw_symm hd x y

end CollapsingSpace

end CollapsingSpaceDef

/-! ### Canonical Metric-Space Specialization via `Metric.infDist` and `TauCeti.intrinsicEDist` -/

section MetricCollapsingSpace

/-- A collapsing structure on a genuine metric space $(X, \mathrm{dist})$ where $S \subseteq X$ is
nonempty and closed, $r_x = \mathrm{Metric.infDist}(x, S)$, and $d_T$ is TauCeti's canonical
intrinsic path metric `(TauCeti.intrinsicEDist u v).toReal` on the subtype `T`. -/
@[ext]
structure MetricCollapsingSpace (X : Type*) [MetricSpace X] where
  /-- The collapsing subset $S \subseteq X$. -/
  collapseSet : Set X
  /-- Nonemptiness of $S$. -/
  collapseSet_nonempty : collapseSet.Nonempty
  /-- Closedness of $S$ (ensuring `Metric.infDist x S = 0 ↔ x ∈ S`). -/
  collapseSet_isClosed : IsClosed collapseSet
  /-- The transverse retract subset $T \subseteq S$. -/
  retractSet : Set X
  /-- Inclusion $T \subseteq S$. -/
  retractSet_subset : retractSet ⊆ collapseSet
  /-- Fiber retraction $\pi : S \to T$. -/
  retract : collapseSet → retractSet
  /-- `retract` fixes every point of $T$. -/
  retract_self : ∀ t : retractSet, retract ⟨t.1, retractSet_subset t.2⟩ = t
  /-- Closest-point projection $x \mapsto x_S \in S$ achieving `Metric.infDist x S`. -/
  projS : X → collapseSet
  /-- Realization of `Metric.infDist x S`. -/
  dist_projS : ∀ x : X, dist x (projS x).1 = Metric.infDist x collapseSet
  /-- Unique closest-fiber invariance across all closest points in $S$. -/
  unique_closest_fiber : ∀ (x : X) (s : collapseSet),
    dist x s.1 = Metric.infDist x collapseSet → retract s = retract (projS x)
  /-- Upper bound $f \ge 0$ on fiber lengths. -/
  fiberBound : ℝ
  /-- Nonnegativity $f \ge 0$. -/
  fiberBound_nonneg : 0 ≤ fiberBound
  /-- Fiber length bound $\mathrm{dist}(s, \pi(s)) \le f$. -/
  dist_retract_le : ∀ s : collapseSet, dist s.1 (retract s).1 ≤ fiberBound
  /-- Lipschitz constant $L \ge 0$ of $(T, \mathrm{dist}) \to (T, \rho_p)$. -/
  pathLipschitz : ℝ
  /-- Nonnegativity $L \ge 0$. -/
  pathLipschitz_nonneg : 0 ≤ pathLipschitz
  /-- Intrinsic path-distance Lipschitz bound on $T$ using `TauCeti.intrinsicEDist`. -/
  intrinsicEDist_le : ∀ u v : retractSet,
    TauCeti.intrinsicEDist u v ≤ ENNReal.ofReal (pathLipschitz * dist u.1 v.1)

namespace MetricCollapsingSpace

variable {X : Type*} [MetricSpace X] (M : MetricCollapsingSpace X)

/-- Real-valued intrinsic path metric
$\rho_p(u, v) = (\mathrm{intrinsicEDist}(u, v)).\mathrm{toReal}$ on the transverse retract $T$. -/
noncomputable def intrinsicPathDist (u v : M.retractSet) : ℝ :=
  (TauCeti.intrinsicEDist u v).toReal

lemma intrinsicEDist_ne_top (u v : M.retractSet) : TauCeti.intrinsicEDist u v ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (M.intrinsicEDist_le u v)

lemma dist_le_intrinsicPathDist (u v : M.retractSet) :
    dist u.1 v.1 ≤ M.intrinsicPathDist u v := by
  have hed : ENNReal.ofReal (dist u.1 v.1) ≤ TauCeti.intrinsicEDist u v := by
    calc
      ENNReal.ofReal (dist u.1 v.1) = edist u.1 v.1 := (edist_dist u.1 v.1).symm
      _ = edist u v := (Subtype.edist_eq u v).symm
      _ ≤ TauCeti.intrinsicEDist u v := TauCeti.edist_le_intrinsicEDist u v
  exact (ENNReal.ofReal_le_iff_le_toReal (M.intrinsicEDist_ne_top u v)).mp hed

lemma intrinsicPathDist_le (u v : M.retractSet) :
    M.intrinsicPathDist u v ≤ M.pathLipschitz * dist u.1 v.1 := by
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (M.intrinsicEDist_le u v)
  have hnn : 0 ≤ M.pathLipschitz * dist u.1 v.1 :=
    mul_nonneg M.pathLipschitz_nonneg dist_nonneg
  rwa [ENNReal.toReal_ofReal hnn] at h1

lemma isSemimetric_intrinsicPathDist : Metric.IsSemimetric M.intrinsicPathDist := by
  rw [Metric.isSemimetric_iff]
  refine ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · constructor
    · intro h0
      have hd0 : dist u.1 v.1 = 0 :=
        le_antisymm ((M.dist_le_intrinsicPathDist u v).trans_eq h0) dist_nonneg
      exact Subtype.ext (dist_eq_zero.mp hd0)
    · rintro rfl
      simp [intrinsicPathDist]
  · simp [intrinsicPathDist, TauCeti.intrinsicEDist_comm]

/-- Canonical conversion of a `MetricCollapsingSpace X` into a `CollapsingSpace X dist`. -/
noncomputable def toCollapsingSpace : CollapsingSpace X dist where
  collapseSet := M.collapseSet
  collapseSet_nonempty := M.collapseSet_nonempty
  retractSet := M.retractSet
  retractSet_subset := M.retractSet_subset
  retract := M.retract
  retract_self := M.retract_self
  distToSet := fun x ↦ Metric.infDist x M.collapseSet
  distToSet_nonneg := fun _ ↦ Metric.infDist_nonneg
  distToSet_eq_zero_iff := fun _ ↦
    (M.collapseSet_isClosed.mem_iff_infDist_zero M.collapseSet_nonempty).symm
  distToSet_le := fun _ _ hs ↦ Metric.infDist_le_dist_of_mem hs
  projS := M.projS
  dist_projS := M.dist_projS
  unique_closest_fiber := M.unique_closest_fiber
  pathDist := M.intrinsicPathDist
  isSemimetric_pathDist := M.isSemimetric_intrinsicPathDist
  dist_le_pathDist := M.dist_le_intrinsicPathDist
  fiberBound := M.fiberBound
  fiberBound_nonneg := M.fiberBound_nonneg
  dist_retract_le := M.dist_retract_le
  pathLipschitz := M.pathLipschitz
  pathLipschitz_nonneg := M.pathLipschitz_nonneg
  pathDist_le := M.intrinsicPathDist_le

@[simp] lemma toCollapsingSpace_collapseSet : M.toCollapsingSpace.collapseSet = M.collapseSet := rfl
@[simp] lemma toCollapsingSpace_retractSet : M.toCollapsingSpace.retractSet = M.retractSet := rfl
@[simp] lemma toCollapsingSpace_retract : M.toCollapsingSpace.retract = M.retract := rfl
@[simp] lemma toCollapsingSpace_projS : M.toCollapsingSpace.projS = M.projS := rfl
@[simp] lemma toCollapsingSpace_distToSet (x : X) :
    M.toCollapsingSpace.distToSet x = Metric.infDist x M.collapseSet := rfl
@[simp] lemma toCollapsingSpace_pathDist :
    M.toCollapsingSpace.pathDist = M.intrinsicPathDist := rfl
@[simp] lemma toCollapsingSpace_fiberBound :
    M.toCollapsingSpace.fiberBound = M.fiberBound := rfl
@[simp] lemma toCollapsingSpace_pathLipschitz :
    M.toCollapsingSpace.pathLipschitz = M.pathLipschitz := rfl

end MetricCollapsingSpace

end MetricCollapsingSpace

end Papers.arxiv_2202_05915
