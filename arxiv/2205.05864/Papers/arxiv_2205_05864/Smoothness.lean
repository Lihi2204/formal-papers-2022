module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Zhang, Jiyuan Zhang, Zhi-zhong Sun,
   "Optimal convergence rate of the explicit Euler method for convection-diffusion equations II:
   high dimensional cases", arXiv:2205.05864v1, https://arxiv.org/abs/2205.05864. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2205_05864.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Anisotropic Smoothness Spaces, Compact Bounds, and Slice Regularity

This module defines the within-domain coordinate partial derivatives and anisotropic regularity
classes $\mathcal{C}^{6,6,4}(\bar{\Omega} \times [0, T])$ (`MemC664`) and
$\mathcal{C}^{6,6,6,4}(\bar{\Omega} \times [0, T])$ (`MemC6664`), proves uniform supremum
bounds on compact space-time cylinders, and bridges anisotropic regularity to one-dimensional
`ContDiffOn` slices along every coordinate axis.

## Main declarations

* `Papers.arxiv_2205_05864.sderivX`, `Papers.arxiv_2205_05864.sderivY`
* `Papers.arxiv_2205_05864.pderivX`, `Papers.arxiv_2205_05864.pderivY`,
  `Papers.arxiv_2205_05864.pderivT`, `Papers.arxiv_2205_05864.wordDeriv2D`
* `Papers.arxiv_2205_05864.MemSmooth2D`, `Papers.arxiv_2205_05864.MemC664`,
  `Papers.arxiv_2205_05864.MemSpatialSmooth2D`
* `Papers.arxiv_2205_05864.pderivX3`, `Papers.arxiv_2205_05864.pderivY3`,
  `Papers.arxiv_2205_05864.pderivZ3`, `Papers.arxiv_2205_05864.pderivT3`,
  `Papers.arxiv_2205_05864.wordDeriv3D`
* `Papers.arxiv_2205_05864.MemSmooth3D`, `Papers.arxiv_2205_05864.MemC6664`
* `Papers.arxiv_2205_05864.exists_bound_on_closedCylinder2D`,
  `Papers.arxiv_2205_05864.exists_bound_on_closedCylinder3D`
* `Papers.arxiv_2205_05864.memSmooth2D_contDiffOn_x`,
  `Papers.arxiv_2205_05864.memSmooth2D_contDiffOn_y`,
  `Papers.arxiv_2205_05864.memSmooth2D_contDiffOn_t`
* `Papers.arxiv_2205_05864.memSmooth3D_contDiffOn_x`,
  `Papers.arxiv_2205_05864.memSmooth3D_contDiffOn_y`,
  `Papers.arxiv_2205_05864.memSmooth3D_contDiffOn_z`,
  `Papers.arxiv_2205_05864.memSmooth3D_contDiffOn_t`

## Source correspondence

* `Optimal_convergence_rate_high_dimension.tex`, Section 1 (line 149: standing regularity
  $\mathcal{C}^{6,6,4}(\bar{\Omega} \times [0, T])$ and
  $\mathcal{C}^{6,6,6,4}(\bar{\Omega} \times [0, T])$), Section 2 (lines 204--215), and
  Section 6 (lines 615--624), `arXiv:2205.05864v1`.
-/

public section

namespace Papers.arxiv_2205_05864

open Set

/-! ### Within-Domain Partial Derivatives and Smoothness Spaces -/

/-- Spatial $x$-partial derivative on $[L_1, R_1]$ for time-independent coefficients $c(x, y)$. -/
noncomputable def sderivX (L₁ R₁ : ℝ) (c : (ℝ × ℝ) → ℝ) (xy : ℝ × ℝ) : ℝ :=
  derivWithin (fun x ↦ c (x, xy.2)) (Icc L₁ R₁) xy.1

theorem sderivX_def (L₁ R₁ : ℝ) (c : (ℝ × ℝ) → ℝ) :
    sderivX L₁ R₁ c = fun xy ↦ derivWithin (fun x ↦ c (x, xy.2)) (Icc L₁ R₁) xy.1 := by rfl

@[simp]
theorem sderivX_apply (L₁ R₁ : ℝ) (c : (ℝ × ℝ) → ℝ) (x y : ℝ) :
    sderivX L₁ R₁ c (x, y) = derivWithin (fun s ↦ c (s, y)) (Icc L₁ R₁) x := by rfl

/-- Spatial $y$-partial derivative on $[L_2, R_2]$ for time-independent coefficients $c(x, y)$. -/
noncomputable def sderivY (L₂ R₂ : ℝ) (c : (ℝ × ℝ) → ℝ) (xy : ℝ × ℝ) : ℝ :=
  derivWithin (fun y ↦ c (xy.1, y)) (Icc L₂ R₂) xy.2

theorem sderivY_def (L₂ R₂ : ℝ) (c : (ℝ × ℝ) → ℝ) :
    sderivY L₂ R₂ c = fun xy ↦ derivWithin (fun y ↦ c (xy.1, y)) (Icc L₂ R₂) xy.2 := by rfl

@[simp]
theorem sderivY_apply (L₂ R₂ : ℝ) (c : (ℝ × ℝ) → ℝ) (x y : ℝ) :
    sderivY L₂ R₂ c (x, y) = derivWithin (fun s ↦ c (x, s)) (Icc L₂ R₂) y := by rfl

/-- Space-time $x$-partial derivative on $[L_1, R_1]$. -/
noncomputable def pderivX (L₁ R₁ : ℝ) (u : (ℝ × ℝ) → ℝ → ℝ) (xy : ℝ × ℝ) (t : ℝ) : ℝ :=
  derivWithin (fun x ↦ u (x, xy.2) t) (Icc L₁ R₁) xy.1

theorem pderivX_def (L₁ R₁ : ℝ) (u : (ℝ × ℝ) → ℝ → ℝ) :
    pderivX L₁ R₁ u = fun xy t ↦ derivWithin (fun x ↦ u (x, xy.2) t) (Icc L₁ R₁) xy.1 := by rfl

@[simp]
theorem pderivX_apply (L₁ R₁ : ℝ) (u : (ℝ × ℝ) → ℝ → ℝ) (x y t : ℝ) :
    pderivX L₁ R₁ u (x, y) t = derivWithin (fun s ↦ u (s, y) t) (Icc L₁ R₁) x := by rfl

/-- Space-time $y$-partial derivative on $[L_2, R_2]$. -/
noncomputable def pderivY (L₂ R₂ : ℝ) (u : (ℝ × ℝ) → ℝ → ℝ) (xy : ℝ × ℝ) (t : ℝ) : ℝ :=
  derivWithin (fun y ↦ u (xy.1, y) t) (Icc L₂ R₂) xy.2

theorem pderivY_def (L₂ R₂ : ℝ) (u : (ℝ × ℝ) → ℝ → ℝ) :
    pderivY L₂ R₂ u = fun xy t ↦ derivWithin (fun y ↦ u (xy.1, y) t) (Icc L₂ R₂) xy.2 := by rfl

@[simp]
theorem pderivY_apply (L₂ R₂ : ℝ) (u : (ℝ × ℝ) → ℝ → ℝ) (x y t : ℝ) :
    pderivY L₂ R₂ u (x, y) t = derivWithin (fun s ↦ u (x, s) t) (Icc L₂ R₂) y := by rfl

/-- Space-time $t$-partial derivative on $[0, T]$. -/
noncomputable def pderivT (T : ℝ) (u : (ℝ × ℝ) → ℝ → ℝ) (xy : ℝ × ℝ) (t : ℝ) : ℝ :=
  derivWithin (fun s ↦ u xy s) (Icc 0 T) t

theorem pderivT_def (T : ℝ) (u : (ℝ × ℝ) → ℝ → ℝ) :
    pderivT T u = fun xy t ↦ derivWithin (fun s ↦ u xy s) (Icc 0 T) t := by rfl

@[simp]
theorem pderivT_apply (T : ℝ) (u : (ℝ × ℝ) → ℝ → ℝ) (xy : ℝ × ℝ) (t : ℝ) :
    pderivT T u xy t = derivWithin (fun s ↦ u xy s) (Icc 0 T) t := by rfl

/-- Coordinate directions for two-dimensional space-time partial derivative words. -/
inductive Coord2D where
  /-- Spatial $x$-direction. -/
  | x
  /-- Spatial $y$-direction. -/
  | y
  /-- Temporal $t$-direction. -/
  | t
  deriving DecidableEq

/-- Iterated partial derivative along a word of coordinate directions in 2D space-time. -/
noncomputable def wordDeriv2D (L₁ R₁ L₂ R₂ T : ℝ) :
    List Coord2D → ((ℝ × ℝ) → ℝ → ℝ) → ((ℝ × ℝ) → ℝ → ℝ)
  | [], u => u
  | .x :: ds, u => pderivX L₁ R₁ (wordDeriv2D L₁ R₁ L₂ R₂ T ds u)
  | .y :: ds, u => pderivY L₂ R₂ (wordDeriv2D L₁ R₁ L₂ R₂ T ds u)
  | .t :: ds, u => pderivT T (wordDeriv2D L₁ R₁ L₂ R₂ T ds u)

@[simp]
theorem wordDeriv2D_nil (L₁ R₁ L₂ R₂ T : ℝ) (u : (ℝ × ℝ) → ℝ → ℝ) :
    wordDeriv2D L₁ R₁ L₂ R₂ T [] u = u := by rfl

@[simp]
theorem wordDeriv2D_cons_x (L₁ R₁ L₂ R₂ T : ℝ) (ds : List Coord2D) (u : (ℝ × ℝ) → ℝ → ℝ) :
    wordDeriv2D L₁ R₁ L₂ R₂ T (.x :: ds) u =
      pderivX L₁ R₁ (wordDeriv2D L₁ R₁ L₂ R₂ T ds u) := by rfl

@[simp]
theorem wordDeriv2D_cons_y (L₁ R₁ L₂ R₂ T : ℝ) (ds : List Coord2D) (u : (ℝ × ℝ) → ℝ → ℝ) :
    wordDeriv2D L₁ R₁ L₂ R₂ T (.y :: ds) u =
      pderivY L₂ R₂ (wordDeriv2D L₁ R₁ L₂ R₂ T ds u) := by rfl

@[simp]
theorem wordDeriv2D_cons_t (L₁ R₁ L₂ R₂ T : ℝ) (ds : List Coord2D) (u : (ℝ × ℝ) → ℝ → ℝ) :
    wordDeriv2D L₁ R₁ L₂ R₂ T (.t :: ds) u =
      pderivT T (wordDeriv2D L₁ R₁ L₂ R₂ T ds u) := by rfl

/-- Anisotropic smoothness class $\mathcal{C}^{p_x, p_y, p_t}(\bar{\Omega} \times [0, T])$: all
mixed coordinate partial derivatives up to orders $(p_x, p_y, p_t)$ exist within the closed box
and are continuous on $\bar{\Omega} \times [0, T]$. -/
def MemSmooth2D (L₁ R₁ L₂ R₂ T : ℝ) (px py pt : ℕ) (u : (ℝ × ℝ) → ℝ → ℝ) : Prop :=
  ∀ ds : List Coord2D,
    ds.count .x ≤ px → ds.count .y ≤ py → ds.count .t ≤ pt →
      ContinuousOn (Function.uncurry (wordDeriv2D L₁ R₁ L₂ R₂ T ds u))
        (closedCylinder2D L₁ R₁ L₂ R₂ T) ∧
      (ds.count .x < px → ∀ y ∈ Icc L₂ R₂, ∀ t ∈ Icc 0 T,
        DifferentiableOn ℝ (fun x ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (x, y) t) (Icc L₁ R₁)) ∧
      (ds.count .y < py → ∀ x ∈ Icc L₁ R₁, ∀ t ∈ Icc 0 T,
        DifferentiableOn ℝ (fun y ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (x, y) t) (Icc L₂ R₂)) ∧
      (ds.count .t < pt → ∀ x ∈ Icc L₁ R₁, ∀ y ∈ Icc L₂ R₂,
        DifferentiableOn ℝ (fun t ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (x, y) t) (Icc 0 T))

theorem memSmooth2D_def (L₁ R₁ L₂ R₂ T : ℝ) (px py pt : ℕ) (u : (ℝ × ℝ) → ℝ → ℝ) :
    MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u = ∀ ds : List Coord2D,
      ds.count .x ≤ px → ds.count .y ≤ py → ds.count .t ≤ pt →
        ContinuousOn (Function.uncurry (wordDeriv2D L₁ R₁ L₂ R₂ T ds u))
          (closedCylinder2D L₁ R₁ L₂ R₂ T) ∧
        (ds.count .x < px → ∀ y ∈ Icc L₂ R₂, ∀ t ∈ Icc 0 T,
          DifferentiableOn ℝ (fun x ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (x, y) t) (Icc L₁ R₁)) ∧
        (ds.count .y < py → ∀ x ∈ Icc L₁ R₁, ∀ t ∈ Icc 0 T,
          DifferentiableOn ℝ (fun y ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (x, y) t) (Icc L₂ R₂)) ∧
        (ds.count .t < pt → ∀ x ∈ Icc L₁ R₁, ∀ y ∈ Icc L₂ R₂,
          DifferentiableOn ℝ (fun t ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (x, y) t) (Icc 0 T)) := by
  rfl

/-- Standing two-dimensional solution regularity
$\mathcal{C}^{6,6,4}(\bar{\Omega} \times [0, T])$. -/
def MemC664 (L₁ R₁ L₂ R₂ T : ℝ) (u : (ℝ × ℝ) → ℝ → ℝ) : Prop :=
  MemSmooth2D L₁ R₁ L₂ R₂ T 6 6 4 u

theorem memC664_def (L₁ R₁ L₂ R₂ T : ℝ) (u : (ℝ × ℝ) → ℝ → ℝ) :
    MemC664 L₁ R₁ L₂ R₂ T u = MemSmooth2D L₁ R₁ L₂ R₂ T 6 6 4 u := by rfl

@[simp]
theorem memC664_iff {L₁ R₁ L₂ R₂ T : ℝ} {u : (ℝ × ℝ) → ℝ → ℝ} :
    MemC664 L₁ R₁ L₂ R₂ T u ↔ MemSmooth2D L₁ R₁ L₂ R₂ T 6 6 4 u := by rfl

/-- Spatial $\mathcal{C}^{2, 2}(\bar{\Omega})$ regularity for variable convection coefficients
$c(\mathbf{x}), d(\mathbf{x})$. -/
def MemSpatialSmooth2D (L₁ R₁ L₂ R₂ : ℝ) (px py : ℕ) (c : (ℝ × ℝ) → ℝ) : Prop :=
  MemSmooth2D L₁ R₁ L₂ R₂ 1 px py 0 (fun xy _ ↦ c xy)

theorem memSpatialSmooth2D_def (L₁ R₁ L₂ R₂ : ℝ) (px py : ℕ) (c : (ℝ × ℝ) → ℝ) :
    MemSpatialSmooth2D L₁ R₁ L₂ R₂ px py c =
      MemSmooth2D L₁ R₁ L₂ R₂ 1 px py 0 (fun xy _ ↦ c xy) := by rfl

/-- Space-time $x$-partial derivative on $[L_1, R_1]$ in 3D. -/
noncomputable def pderivX3 (L₁ R₁ : ℝ) (u : (ℝ × ℝ × ℝ) → ℝ → ℝ)
    (xyz : ℝ × ℝ × ℝ) (t : ℝ) : ℝ :=
  derivWithin (fun x ↦ u (x, xyz.2.1, xyz.2.2) t) (Icc L₁ R₁) xyz.1

theorem pderivX3_def (L₁ R₁ : ℝ) (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) :
    pderivX3 L₁ R₁ u =
      fun xyz t ↦ derivWithin (fun x ↦ u (x, xyz.2.1, xyz.2.2) t) (Icc L₁ R₁) xyz.1 := by rfl

@[simp]
theorem pderivX3_apply (L₁ R₁ : ℝ) (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) (x y z t : ℝ) :
    pderivX3 L₁ R₁ u (x, y, z) t = derivWithin (fun s ↦ u (s, y, z) t) (Icc L₁ R₁) x := by rfl

/-- Space-time $y$-partial derivative on $[L_2, R_2]$ in 3D. -/
noncomputable def pderivY3 (L₂ R₂ : ℝ) (u : (ℝ × ℝ × ℝ) → ℝ → ℝ)
    (xyz : ℝ × ℝ × ℝ) (t : ℝ) : ℝ :=
  derivWithin (fun y ↦ u (xyz.1, y, xyz.2.2) t) (Icc L₂ R₂) xyz.2.1

theorem pderivY3_def (L₂ R₂ : ℝ) (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) :
    pderivY3 L₂ R₂ u =
      fun xyz t ↦ derivWithin (fun y ↦ u (xyz.1, y, xyz.2.2) t) (Icc L₂ R₂) xyz.2.1 := by rfl

@[simp]
theorem pderivY3_apply (L₂ R₂ : ℝ) (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) (x y z t : ℝ) :
    pderivY3 L₂ R₂ u (x, y, z) t = derivWithin (fun s ↦ u (x, s, z) t) (Icc L₂ R₂) y := by rfl

/-- Space-time $z$-partial derivative on $[L_3, R_3]$ in 3D. -/
noncomputable def pderivZ3 (L₃ R₃ : ℝ) (u : (ℝ × ℝ × ℝ) → ℝ → ℝ)
    (xyz : ℝ × ℝ × ℝ) (t : ℝ) : ℝ :=
  derivWithin (fun z ↦ u (xyz.1, xyz.2.1, z) t) (Icc L₃ R₃) xyz.2.2

theorem pderivZ3_def (L₃ R₃ : ℝ) (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) :
    pderivZ3 L₃ R₃ u =
      fun xyz t ↦ derivWithin (fun z ↦ u (xyz.1, xyz.2.1, z) t) (Icc L₃ R₃) xyz.2.2 := by rfl

@[simp]
theorem pderivZ3_apply (L₃ R₃ : ℝ) (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) (x y z t : ℝ) :
    pderivZ3 L₃ R₃ u (x, y, z) t = derivWithin (fun s ↦ u (x, y, s) t) (Icc L₃ R₃) z := by rfl

/-- Space-time $t$-partial derivative on $[0, T]$ in 3D. -/
noncomputable def pderivT3 (T : ℝ) (u : (ℝ × ℝ × ℝ) → ℝ → ℝ)
    (xyz : ℝ × ℝ × ℝ) (t : ℝ) : ℝ :=
  derivWithin (fun s ↦ u xyz s) (Icc 0 T) t

theorem pderivT3_def (T : ℝ) (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) :
    pderivT3 T u = fun xyz t ↦ derivWithin (fun s ↦ u xyz s) (Icc 0 T) t := by rfl

@[simp]
theorem pderivT3_apply (T : ℝ) (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) (xyz : ℝ × ℝ × ℝ) (t : ℝ) :
    pderivT3 T u xyz t = derivWithin (fun s ↦ u xyz s) (Icc 0 T) t := by rfl

/-- Coordinate directions for three-dimensional space-time partial derivative words. -/
inductive Coord3D where
  /-- Spatial $x$-direction. -/
  | x
  /-- Spatial $y$-direction. -/
  | y
  /-- Spatial $z$-direction. -/
  | z
  /-- Temporal $t$-direction. -/
  | t
  deriving DecidableEq

/-- Iterated partial derivative along a word of coordinate directions in 3D space-time. -/
noncomputable def wordDeriv3D (L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ) :
    List Coord3D → ((ℝ × ℝ × ℝ) → ℝ → ℝ) → ((ℝ × ℝ × ℝ) → ℝ → ℝ)
  | [], u => u
  | .x :: ds, u => pderivX3 L₁ R₁ (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u)
  | .y :: ds, u => pderivY3 L₂ R₂ (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u)
  | .z :: ds, u => pderivZ3 L₃ R₃ (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u)
  | .t :: ds, u => pderivT3 T (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u)

@[simp]
theorem wordDeriv3D_nil (L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ) (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) :
    wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [] u = u := by rfl

@[simp]
theorem wordDeriv3D_cons_x (L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ) (ds : List Coord3D)
    (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) :
    wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.x :: ds) u =
      pderivX3 L₁ R₁ (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u) := by rfl

@[simp]
theorem wordDeriv3D_cons_y (L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ) (ds : List Coord3D)
    (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) :
    wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.y :: ds) u =
      pderivY3 L₂ R₂ (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u) := by rfl

@[simp]
theorem wordDeriv3D_cons_z (L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ) (ds : List Coord3D)
    (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) :
    wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.z :: ds) u =
      pderivZ3 L₃ R₃ (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u) := by rfl

@[simp]
theorem wordDeriv3D_cons_t (L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ) (ds : List Coord3D)
    (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) :
    wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (.t :: ds) u =
      pderivT3 T (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u) := by rfl

/-- Anisotropic smoothness class $\mathcal{C}^{p_x, p_y, p_z, p_t}(\bar{\Omega} \times [0, T])$. -/
def MemSmooth3D (L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ) (px py pz pt : ℕ)
    (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) : Prop :=
  ∀ ds : List Coord3D,
    ds.count .x ≤ px → ds.count .y ≤ py → ds.count .z ≤ pz → ds.count .t ≤ pt →
      ContinuousOn (Function.uncurry (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u))
        (closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T) ∧
      (ds.count .x < px → ∀ y ∈ Icc L₂ R₂, ∀ z ∈ Icc L₃ R₃, ∀ t ∈ Icc 0 T,
        DifferentiableOn ℝ (fun x ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, y, z) t)
          (Icc L₁ R₁)) ∧
      (ds.count .y < py → ∀ x ∈ Icc L₁ R₁, ∀ z ∈ Icc L₃ R₃, ∀ t ∈ Icc 0 T,
        DifferentiableOn ℝ (fun y ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, y, z) t)
          (Icc L₂ R₂)) ∧
      (ds.count .z < pz → ∀ x ∈ Icc L₁ R₁, ∀ y ∈ Icc L₂ R₂, ∀ t ∈ Icc 0 T,
        DifferentiableOn ℝ (fun z ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, y, z) t)
          (Icc L₃ R₃)) ∧
      (ds.count .t < pt → ∀ x ∈ Icc L₁ R₁, ∀ y ∈ Icc L₂ R₂, ∀ z ∈ Icc L₃ R₃,
        DifferentiableOn ℝ (fun t ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, y, z) t) (Icc 0 T))

theorem memSmooth3D_def (L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ) (px py pz pt : ℕ)
    (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) :
    MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u = ∀ ds : List Coord3D,
      ds.count .x ≤ px → ds.count .y ≤ py → ds.count .z ≤ pz → ds.count .t ≤ pt →
        ContinuousOn (Function.uncurry (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u))
          (closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T) ∧
        (ds.count .x < px → ∀ y ∈ Icc L₂ R₂, ∀ z ∈ Icc L₃ R₃, ∀ t ∈ Icc 0 T,
          DifferentiableOn ℝ (fun x ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, y, z) t)
            (Icc L₁ R₁)) ∧
        (ds.count .y < py → ∀ x ∈ Icc L₁ R₁, ∀ z ∈ Icc L₃ R₃, ∀ t ∈ Icc 0 T,
          DifferentiableOn ℝ (fun y ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, y, z) t)
            (Icc L₂ R₂)) ∧
        (ds.count .z < pz → ∀ x ∈ Icc L₁ R₁, ∀ y ∈ Icc L₂ R₂, ∀ t ∈ Icc 0 T,
          DifferentiableOn ℝ (fun z ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, y, z) t)
            (Icc L₃ R₃)) ∧
        (ds.count .t < pt → ∀ x ∈ Icc L₁ R₁, ∀ y ∈ Icc L₂ R₂, ∀ z ∈ Icc L₃ R₃,
          DifferentiableOn ℝ (fun t ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, y, z) t)
            (Icc 0 T)) := by rfl

/-- Standing three-dimensional solution regularity
$\mathcal{C}^{6,6,6,4}(\bar{\Omega} \times [0, T])$. -/
def MemC6664 (L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ) (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) : Prop :=
  MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T 6 6 6 4 u

theorem memC6664_def (L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ) (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) :
    MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u = MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T 6 6 6 4 u := by rfl

@[simp]
theorem memC6664_iff {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} :
    MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u ↔ MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T 6 6 6 4 u := by rfl

/-! ### Slice Regularity, Iterated Derivatives, and Mixed Partial Commutativity -/

private lemma contDiffOn_Icc_of_derivWithin_chain {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (n : ℕ) (J : ℕ → ℝ → ℝ) (hzero : EqOn (J 0) f (Icc a b))
    (hc : ∀ j ≤ n, ContinuousOn (J j) (Icc a b))
    (hd : ∀ j < n, DifferentiableOn ℝ (J j) (Icc a b) ∧
      EqOn (derivWithin (J j) (Icc a b)) (J (j + 1)) (Icc a b)) :
    ContDiffOn ℝ n f (Icc a b) ∧
      ∀ j ≤ n, EqOn (iteratedDerivWithin j f (Icc a b)) (J j) (Icc a b) := by
  have hJ : ∀ j < n, ∀ x ∈ Ioo a b, HasDerivAt (J j) (J (j + 1) x) x := by
    intro j hj x hx
    have hdiff : DifferentiableAt ℝ (J j) x :=
      ((hd j hj).1 x ⟨hx.1.le, hx.2.le⟩).differentiableAt (Icc_mem_nhds hx.1 hx.2)
    have hderiv : deriv (J j) x = J (j + 1) x := by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
      exact (hd j hj).2 ⟨hx.1.le, hx.2.le⟩
    rw [← hderiv]
    exact hdiff.hasDerivAt
  refine ⟨TauCeti.contDiffOn_Icc_of_continuous_jet hzero hc hJ, fun j hj ↦ ?_⟩
  exact TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet hab hzero hc hJ hj

/-- Helper lemma extracting a uniform supremum bound on `|g x|` over a closed box in `ℝ² × ℝ`. -/
theorem exists_bound_on_closedCylinder2D {L₁ R₁ L₂ R₂ T : ℝ}
    {g : ((ℝ × ℝ) × ℝ) → ℝ} (hg : ContinuousOn g (closedCylinder2D L₁ R₁ L₂ R₂ T)) :
    ∃ M ≥ 0, ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T, |g q| ≤ M := by
  have hcomp : IsCompact (closedCylinder2D L₁ R₁ L₂ R₂ T) := by
    rw [closedCylinder2D_def]
    exact (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  rcases (closedCylinder2D L₁ R₁ L₂ R₂ T).eq_empty_or_nonempty with hemp | hne
  · refine ⟨0, le_rfl, fun q hq ↦ ?_⟩
    rw [hemp] at hq
    exact False.elim hq
  · obtain ⟨q₀, _, hmax⟩ := hcomp.exists_isMaxOn hne hg.norm
    refine ⟨|g q₀|, abs_nonneg _, fun q hq ↦ hmax hq⟩

/-- Helper lemma extracting a uniform supremum bound on `|g x|` over a closed 3D cylinder. -/
theorem exists_bound_on_closedCylinder3D {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ}
    {g : ((ℝ × ℝ × ℝ) × ℝ) → ℝ} (hg : ContinuousOn g (closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T)) :
    ∃ M ≥ 0, ∀ q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T, |g q| ≤ M := by
  have hcomp : IsCompact (closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T) := by
    rw [closedCylinder3D_def]
    exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_Icc
  rcases (closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T).eq_empty_or_nonempty with hemp | hne
  · refine ⟨0, le_rfl, fun q hq ↦ ?_⟩
    rw [hemp] at hq
    exact False.elim hq
  · obtain ⟨q₀, _, hmax⟩ := hcomp.exists_isMaxOn hne hg.norm
    refine ⟨|g q₀|, abs_nonneg _, fun q hq ↦ hmax hq⟩

private lemma count_replicate_x (k : ℕ) (ds : List Coord2D) :
    (List.replicate k Coord2D.x ++ ds).count .x = k + ds.count .x ∧
      (List.replicate k Coord2D.x ++ ds).count .y = ds.count .y ∧
      (List.replicate k Coord2D.x ++ ds).count .t = ds.count .t := by
  simp [List.count_append, List.count_replicate]

private lemma count_replicate_y (k : ℕ) (ds : List Coord2D) :
    (List.replicate k Coord2D.y ++ ds).count .x = ds.count .x ∧
      (List.replicate k Coord2D.y ++ ds).count .y = k + ds.count .y ∧
      (List.replicate k Coord2D.y ++ ds).count .t = ds.count .t := by
  simp [List.count_append, List.count_replicate]

private lemma count_replicate_t (k : ℕ) (ds : List Coord2D) :
    (List.replicate k Coord2D.t ++ ds).count .x = ds.count .x ∧
      (List.replicate k Coord2D.t ++ ds).count .y = ds.count .y ∧
      (List.replicate k Coord2D.t ++ ds).count .t = k + ds.count .t := by
  simp [List.count_append, List.count_replicate]

/-- Along any fixed `(y, t)` slice, a function in `MemSmooth2D` has `ContDiffOn ℝ m` in `x`,
with `iteratedDerivWithin k` matching repeated `Coord2D.x` prefixes of `wordDeriv2D`. -/
theorem memSmooth2D_contDiffOn_x {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u)
    {ds : List Coord2D} {m : ℕ}
    (hx : ds.count .x + m ≤ px) (hy : ds.count .y ≤ py) (ht : ds.count .t ≤ pt)
    {y : ℝ} (hy_mem : y ∈ Icc L₂ R₂) {t : ℝ} (ht_mem : t ∈ Icc 0 T) :
    ContDiffOn ℝ m (fun x ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (x, y) t) (Icc L₁ R₁) ∧
      ∀ k ≤ m, ∀ x ∈ Icc L₁ R₁,
        iteratedDerivWithin k (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (s, y) t) (Icc L₁ R₁) x =
          wordDeriv2D L₁ R₁ L₂ R₂ T (List.replicate k Coord2D.x ++ ds) u (x, y) t := by
  let J : ℕ → ℝ → ℝ := fun j x ↦
    wordDeriv2D L₁ R₁ L₂ R₂ T (List.replicate j Coord2D.x ++ ds) u (x, y) t
  have hzero : EqOn (J 0) (fun x ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (x, y) t) (Icc L₁ R₁) := by
    intro x _; rfl
  have hc : ∀ j ≤ m, ContinuousOn (J j) (Icc L₁ R₁) := by
    intro j hj
    have hcnt := count_replicate_x j ds
    have hcont := (hu (List.replicate j Coord2D.x ++ ds)
      (by omega) (by omega) (by omega)).1
    exact hcont.comp (continuous_id.prodMk continuous_const |>.prodMk continuous_const).continuousOn
      fun x hx' ↦ mem_closedCylinder2D_iff.mpr ⟨⟨hx', hy_mem⟩, ht_mem⟩
  have hd : ∀ j < m, DifferentiableOn ℝ (J j) (Icc L₁ R₁) ∧
      EqOn (derivWithin (J j) (Icc L₁ R₁)) (J (j + 1)) (Icc L₁ R₁) := by
    intro j hj
    have hcnt := count_replicate_x j ds
    have hdiff := (hu (List.replicate j Coord2D.x ++ ds)
      (by omega) (by omega) (by omega)).2.1 (by omega) y hy_mem t ht_mem
    refine ⟨hdiff, fun x _ ↦ ?_⟩
    simp only [J, List.replicate_succ, List.cons_append, wordDeriv2D_cons_x, pderivX_apply]
  have res := contDiffOn_Icc_of_derivWithin_chain h₁ m J hzero hc hd
  exact ⟨res.1, fun k hk x hx_mem ↦ res.2 k hk hx_mem⟩

/-- Along any fixed `(x, t)` slice, a function in `MemSmooth2D` has `ContDiffOn ℝ m` in `y`. -/
theorem memSmooth2D_contDiffOn_y {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₂ : L₂ < R₂) (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u)
    {ds : List Coord2D} {m : ℕ}
    (hx : ds.count .x ≤ px) (hy : ds.count .y + m ≤ py) (ht : ds.count .t ≤ pt)
    {x : ℝ} (hx_mem : x ∈ Icc L₁ R₁) {t : ℝ} (ht_mem : t ∈ Icc 0 T) :
    ContDiffOn ℝ m (fun y ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (x, y) t) (Icc L₂ R₂) ∧
      ∀ k ≤ m, ∀ y ∈ Icc L₂ R₂,
        iteratedDerivWithin k (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (x, s) t) (Icc L₂ R₂) y =
          wordDeriv2D L₁ R₁ L₂ R₂ T (List.replicate k Coord2D.y ++ ds) u (x, y) t := by
  let J : ℕ → ℝ → ℝ := fun j y ↦
    wordDeriv2D L₁ R₁ L₂ R₂ T (List.replicate j Coord2D.y ++ ds) u (x, y) t
  have hzero : EqOn (J 0) (fun y ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (x, y) t) (Icc L₂ R₂) := by
    intro y _; rfl
  have hc : ∀ j ≤ m, ContinuousOn (J j) (Icc L₂ R₂) := by
    intro j hj
    have hcnt := count_replicate_y j ds
    have hcont := (hu (List.replicate j Coord2D.y ++ ds)
      (by omega) (by omega) (by omega)).1
    exact hcont.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
      fun y hy' ↦ mem_closedCylinder2D_iff.mpr ⟨⟨hx_mem, hy'⟩, ht_mem⟩
  have hd : ∀ j < m, DifferentiableOn ℝ (J j) (Icc L₂ R₂) ∧
      EqOn (derivWithin (J j) (Icc L₂ R₂)) (J (j + 1)) (Icc L₂ R₂) := by
    intro j hj
    have hcnt := count_replicate_y j ds
    have hdiff := (hu (List.replicate j Coord2D.y ++ ds)
      (by omega) (by omega) (by omega)).2.2.1 (by omega) x hx_mem t ht_mem
    refine ⟨hdiff, fun y _ ↦ ?_⟩
    simp only [J, List.replicate_succ, List.cons_append, wordDeriv2D_cons_y, pderivY_apply]
  have res := contDiffOn_Icc_of_derivWithin_chain h₂ m J hzero hc hd
  exact ⟨res.1, fun k hk y hy_mem ↦ res.2 k hk hy_mem⟩

/-- Along any fixed `(x, y)` slice, a function in `MemSmooth2D` has `ContDiffOn ℝ m` in `t`. -/
theorem memSmooth2D_contDiffOn_t {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (hT : 0 < T) (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u)
    {ds : List Coord2D} {m : ℕ}
    (hx : ds.count .x ≤ px) (hy : ds.count .y ≤ py) (ht : ds.count .t + m ≤ pt)
    {x : ℝ} (hx_mem : x ∈ Icc L₁ R₁) {y : ℝ} (hy_mem : y ∈ Icc L₂ R₂) :
    ContDiffOn ℝ m (fun t ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (x, y) t) (Icc 0 T) ∧
      ∀ k ≤ m, ∀ t ∈ Icc 0 T,
        iteratedDerivWithin k (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (x, y) s) (Icc 0 T) t =
          wordDeriv2D L₁ R₁ L₂ R₂ T (List.replicate k Coord2D.t ++ ds) u (x, y) t := by
  let J : ℕ → ℝ → ℝ := fun j t ↦
    wordDeriv2D L₁ R₁ L₂ R₂ T (List.replicate j Coord2D.t ++ ds) u (x, y) t
  have hzero : EqOn (J 0) (fun t ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (x, y) t) (Icc 0 T) := by
    intro t _; rfl
  have hc : ∀ j ≤ m, ContinuousOn (J j) (Icc 0 T) := by
    intro j hj
    have hcnt := count_replicate_t j ds
    have hcont := (hu (List.replicate j Coord2D.t ++ ds)
      (by omega) (by omega) (by omega)).1
    exact hcont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht' ↦ mem_closedCylinder2D_iff.mpr ⟨⟨hx_mem, hy_mem⟩, ht'⟩
  have hd : ∀ j < m, DifferentiableOn ℝ (J j) (Icc 0 T) ∧
      EqOn (derivWithin (J j) (Icc 0 T)) (J (j + 1)) (Icc 0 T) := by
    intro j hj
    have hcnt := count_replicate_t j ds
    have hdiff := (hu (List.replicate j Coord2D.t ++ ds)
      (by omega) (by omega) (by omega)).2.2.2 (by omega) x hx_mem y hy_mem
    refine ⟨hdiff, fun t _ ↦ ?_⟩
    simp only [J, List.replicate_succ, List.cons_append, wordDeriv2D_cons_t, pderivT_apply]
  have res := contDiffOn_Icc_of_derivWithin_chain hT m J hzero hc hd
  exact ⟨res.1, fun k hk _ ht_mem ↦ res.2 k hk ht_mem⟩

private lemma count_replicate_x3 (k : ℕ) (ds : List Coord3D) :
    (List.replicate k Coord3D.x ++ ds).count .x = k + ds.count .x ∧
      (List.replicate k Coord3D.x ++ ds).count .y = ds.count .y ∧
      (List.replicate k Coord3D.x ++ ds).count .z = ds.count .z ∧
      (List.replicate k Coord3D.x ++ ds).count .t = ds.count .t := by
  simp [List.count_append, List.count_replicate]

private lemma count_replicate_y3 (k : ℕ) (ds : List Coord3D) :
    (List.replicate k Coord3D.y ++ ds).count .x = ds.count .x ∧
      (List.replicate k Coord3D.y ++ ds).count .y = k + ds.count .y ∧
      (List.replicate k Coord3D.y ++ ds).count .z = ds.count .z ∧
      (List.replicate k Coord3D.y ++ ds).count .t = ds.count .t := by
  simp [List.count_append, List.count_replicate]

private lemma count_replicate_z3 (k : ℕ) (ds : List Coord3D) :
    (List.replicate k Coord3D.z ++ ds).count .x = ds.count .x ∧
      (List.replicate k Coord3D.z ++ ds).count .y = ds.count .y ∧
      (List.replicate k Coord3D.z ++ ds).count .z = k + ds.count .z ∧
      (List.replicate k Coord3D.z ++ ds).count .t = ds.count .t := by
  simp [List.count_append, List.count_replicate]

private lemma count_replicate_t3 (k : ℕ) (ds : List Coord3D) :
    (List.replicate k Coord3D.t ++ ds).count .x = ds.count .x ∧
      (List.replicate k Coord3D.t ++ ds).count .y = ds.count .y ∧
      (List.replicate k Coord3D.t ++ ds).count .z = ds.count .z ∧
      (List.replicate k Coord3D.t ++ ds).count .t = k + ds.count .t := by
  simp [List.count_append, List.count_replicate]

/-- Along any fixed `(y, z, t)` slice, `MemSmooth3D` gives `ContDiffOn ℝ m` in `x`. -/
theorem memSmooth3D_contDiffOn_x {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁)
    (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u)
    {ds : List Coord3D} {m : ℕ} (hx : ds.count .x + m ≤ px) (hy : ds.count .y ≤ py)
    (hz : ds.count .z ≤ pz) (ht : ds.count .t ≤ pt)
    {y : ℝ} (hy_mem : y ∈ Icc L₂ R₂) {z : ℝ} (hz_mem : z ∈ Icc L₃ R₃)
    {t : ℝ} (ht_mem : t ∈ Icc 0 T) :
    ContDiffOn ℝ m (fun x ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, y, z) t) (Icc L₁ R₁) ∧
      ∀ k ≤ m, ∀ x ∈ Icc L₁ R₁,
        iteratedDerivWithin k
            (fun s ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (s, y, z) t) (Icc L₁ R₁) x =
          wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (List.replicate k Coord3D.x ++ ds) u (x, y, z) t := by
  let J : ℕ → ℝ → ℝ := fun j x ↦
    wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (List.replicate j Coord3D.x ++ ds) u (x, y, z) t
  have hzero : EqOn (J 0) (fun x ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, y, z) t)
      (Icc L₁ R₁) := fun _ _ ↦ rfl
  have hc : ∀ j ≤ m, ContinuousOn (J j) (Icc L₁ R₁) := by
    intro j hj
    have hcnt := count_replicate_x3 j ds
    have hcont := (hu (List.replicate j Coord3D.x ++ ds)
      (by omega) (by omega) (by omega) (by omega)).1
    exact hcont.comp ((continuous_id.prodMk (continuous_const.prodMk continuous_const)).prodMk
      continuous_const).continuousOn
      fun x hx' ↦ mem_closedCylinder3D_iff.mpr ⟨⟨hx', hy_mem, hz_mem⟩, ht_mem⟩
  have hd : ∀ j < m, DifferentiableOn ℝ (J j) (Icc L₁ R₁) ∧
      EqOn (derivWithin (J j) (Icc L₁ R₁)) (J (j + 1)) (Icc L₁ R₁) := by
    intro j hj
    have hcnt := count_replicate_x3 j ds
    have hdiff := (hu (List.replicate j Coord3D.x ++ ds)
      (by omega) (by omega) (by omega) (by omega)).2.1 (by omega) y hy_mem z hz_mem t ht_mem
    refine ⟨hdiff, fun x _ ↦ ?_⟩
    simp only [J, List.replicate_succ, List.cons_append, wordDeriv3D_cons_x, pderivX3_apply]
  have res := contDiffOn_Icc_of_derivWithin_chain h₁ m J hzero hc hd
  exact ⟨res.1, fun k hk x hx_mem ↦ res.2 k hk hx_mem⟩

/-- Along any fixed `(x, z, t)` slice, `MemSmooth3D` gives `ContDiffOn ℝ m` in `y`. -/
theorem memSmooth3D_contDiffOn_y {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₂ : L₂ < R₂)
    (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u)
    {ds : List Coord3D} {m : ℕ} (hx : ds.count .x ≤ px) (hy : ds.count .y + m ≤ py)
    (hz : ds.count .z ≤ pz) (ht : ds.count .t ≤ pt)
    {x : ℝ} (hx_mem : x ∈ Icc L₁ R₁) {z : ℝ} (hz_mem : z ∈ Icc L₃ R₃)
    {t : ℝ} (ht_mem : t ∈ Icc 0 T) :
    ContDiffOn ℝ m (fun y ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, y, z) t) (Icc L₂ R₂) ∧
      ∀ k ≤ m, ∀ y ∈ Icc L₂ R₂,
        iteratedDerivWithin k
            (fun s ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, s, z) t) (Icc L₂ R₂) y =
          wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (List.replicate k Coord3D.y ++ ds) u (x, y, z) t := by
  let J : ℕ → ℝ → ℝ := fun j y ↦
    wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (List.replicate j Coord3D.y ++ ds) u (x, y, z) t
  have hzero : EqOn (J 0) (fun y ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, y, z) t)
      (Icc L₂ R₂) := fun _ _ ↦ rfl
  have hc : ∀ j ≤ m, ContinuousOn (J j) (Icc L₂ R₂) := by
    intro j hj
    have hcnt := count_replicate_y3 j ds
    have hcont := (hu (List.replicate j Coord3D.y ++ ds)
      (by omega) (by omega) (by omega) (by omega)).1
    exact hcont.comp ((continuous_const.prodMk (continuous_id.prodMk continuous_const)).prodMk
      continuous_const).continuousOn
      fun y hy' ↦ mem_closedCylinder3D_iff.mpr ⟨⟨hx_mem, hy', hz_mem⟩, ht_mem⟩
  have hd : ∀ j < m, DifferentiableOn ℝ (J j) (Icc L₂ R₂) ∧
      EqOn (derivWithin (J j) (Icc L₂ R₂)) (J (j + 1)) (Icc L₂ R₂) := by
    intro j hj
    have hcnt := count_replicate_y3 j ds
    have hdiff := (hu (List.replicate j Coord3D.y ++ ds)
      (by omega) (by omega) (by omega) (by omega)).2.2.1 (by omega) x hx_mem z hz_mem t ht_mem
    refine ⟨hdiff, fun y _ ↦ ?_⟩
    simp only [J, List.replicate_succ, List.cons_append, wordDeriv3D_cons_y, pderivY3_apply]
  have res := contDiffOn_Icc_of_derivWithin_chain h₂ m J hzero hc hd
  exact ⟨res.1, fun k hk y hy_mem ↦ res.2 k hk hy_mem⟩

/-- Along any fixed `(x, y, t)` slice, `MemSmooth3D` gives `ContDiffOn ℝ m` in `z`. -/
theorem memSmooth3D_contDiffOn_z {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₃ : L₃ < R₃)
    (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u)
    {ds : List Coord3D} {m : ℕ} (hx : ds.count .x ≤ px) (hy : ds.count .y ≤ py)
    (hz : ds.count .z + m ≤ pz) (ht : ds.count .t ≤ pt)
    {x : ℝ} (hx_mem : x ∈ Icc L₁ R₁) {y : ℝ} (hy_mem : y ∈ Icc L₂ R₂)
    {t : ℝ} (ht_mem : t ∈ Icc 0 T) :
    ContDiffOn ℝ m (fun z ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, y, z) t) (Icc L₃ R₃) ∧
      ∀ k ≤ m, ∀ z ∈ Icc L₃ R₃,
        iteratedDerivWithin k
            (fun s ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, y, s) t) (Icc L₃ R₃) z =
          wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (List.replicate k Coord3D.z ++ ds) u (x, y, z) t := by
  let J : ℕ → ℝ → ℝ := fun j z ↦
    wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (List.replicate j Coord3D.z ++ ds) u (x, y, z) t
  have hzero : EqOn (J 0) (fun z ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, y, z) t)
      (Icc L₃ R₃) := fun _ _ ↦ rfl
  have hc : ∀ j ≤ m, ContinuousOn (J j) (Icc L₃ R₃) := by
    intro j hj
    have hcnt := count_replicate_z3 j ds
    have hcont := (hu (List.replicate j Coord3D.z ++ ds)
      (by omega) (by omega) (by omega) (by omega)).1
    exact hcont.comp ((continuous_const.prodMk (continuous_const.prodMk continuous_id)).prodMk
      continuous_const).continuousOn
      fun z hz' ↦ mem_closedCylinder3D_iff.mpr ⟨⟨hx_mem, hy_mem, hz'⟩, ht_mem⟩
  have hd : ∀ j < m, DifferentiableOn ℝ (J j) (Icc L₃ R₃) ∧
      EqOn (derivWithin (J j) (Icc L₃ R₃)) (J (j + 1)) (Icc L₃ R₃) := by
    intro j hj
    have hcnt := count_replicate_z3 j ds
    have hdiff := (hu (List.replicate j Coord3D.z ++ ds)
      (by omega) (by omega) (by omega) (by omega)).2.2.2.1
      (by omega) x hx_mem y hy_mem t ht_mem
    refine ⟨hdiff, fun z _ ↦ ?_⟩
    simp only [J, List.replicate_succ, List.cons_append, wordDeriv3D_cons_z, pderivZ3_apply]
  have res := contDiffOn_Icc_of_derivWithin_chain h₃ m J hzero hc hd
  exact ⟨res.1, fun k hk _ hz_mem ↦ res.2 k hk hz_mem⟩

/-- Along any fixed `(x, y, z)` slice, `MemSmooth3D` gives `ContDiffOn ℝ m` in `t`. -/
theorem memSmooth3D_contDiffOn_t {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (hT : 0 < T)
    (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u)
    {ds : List Coord3D} {m : ℕ} (hx : ds.count .x ≤ px) (hy : ds.count .y ≤ py)
    (hz : ds.count .z ≤ pz) (ht : ds.count .t + m ≤ pt)
    {x : ℝ} (hx_mem : x ∈ Icc L₁ R₁) {y : ℝ} (hy_mem : y ∈ Icc L₂ R₂)
    {z : ℝ} (hz_mem : z ∈ Icc L₃ R₃) :
    ContDiffOn ℝ m (fun t ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, y, z) t) (Icc 0 T) ∧
      ∀ k ≤ m, ∀ t ∈ Icc 0 T,
        iteratedDerivWithin k
            (fun s ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, y, z) s) (Icc 0 T) t =
          wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (List.replicate k Coord3D.t ++ ds) u (x, y, z) t := by
  let J : ℕ → ℝ → ℝ := fun j t ↦
    wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (List.replicate j Coord3D.t ++ ds) u (x, y, z) t
  have hzero : EqOn (J 0) (fun t ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u (x, y, z) t)
      (Icc 0 T) := fun _ _ ↦ rfl
  have hc : ∀ j ≤ m, ContinuousOn (J j) (Icc 0 T) := by
    intro j hj
    have hcnt := count_replicate_t3 j ds
    have hcont := (hu (List.replicate j Coord3D.t ++ ds)
      (by omega) (by omega) (by omega) (by omega)).1
    exact hcont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht' ↦ mem_closedCylinder3D_iff.mpr ⟨⟨hx_mem, hy_mem, hz_mem⟩, ht'⟩
  have hd : ∀ j < m, DifferentiableOn ℝ (J j) (Icc 0 T) ∧
      EqOn (derivWithin (J j) (Icc 0 T)) (J (j + 1)) (Icc 0 T) := by
    intro j hj
    have hcnt := count_replicate_t3 j ds
    have hdiff := (hu (List.replicate j Coord3D.t ++ ds)
      (by omega) (by omega) (by omega) (by omega)).2.2.2.2
      (by omega) x hx_mem y hy_mem z hz_mem
    refine ⟨hdiff, fun t _ ↦ ?_⟩
    simp only [J, List.replicate_succ, List.cons_append, wordDeriv3D_cons_t, pderivT3_apply]
  have res := contDiffOn_Icc_of_derivWithin_chain hT m J hzero hc hd
  exact ⟨res.1, fun k hk _ ht_mem ↦ res.2 k hk ht_mem⟩

end Papers.arxiv_2205_05864
