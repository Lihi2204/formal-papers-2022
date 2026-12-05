module

/- Source paper attribution (adapted work):
   Adapted from: Vladimir Zolotov, "Scalar product and distance in barycentric
   coordinates", arXiv:2212.11712, https://arxiv.org/abs/2212.11712.
   Copyright (c) 2022 Vladimir Zolotov. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization; no
   endorsement by the original author is implied.
-/

public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Core Definitions for `arXiv:2212.11712`

Shared mathematical definitions and basic simp APIs for Vladimir Zolotov, *"Scalar product and
distance in barycentric coordinates"* (`arXiv:2212.11712`,
`BaryProduct.tex`):

- `sqNorm`, `sqDistMatrix`: bilinear squared-norm functional and pairwise squared-distance matrix
  (Section 2).
- `IsNonnormBaryCoords`, `IsNormBaryCoords`: generalized non-normalized and normalized barycentric
  coordinates (Section 3).
- `IsDispVector`: generalized displacement vectors (Section 4).
- `sqDistKernelMatrix`: squared metric distance matrix `D^Y_{ij} = dist (y i) (y j) ^ 2`
  (Sections 6.3–6.4).
- `FourPointStar`: four-point star tree $K_{1,3}$ counterexample to the literal unsquared
  negative-type statement in Section 6.3 (`README.md#formalization-notes`).
- `IsSturmNonnegCurv`: K.-T. Sturm's nonnegative curvature condition (Section 6.4).
-/

public section

namespace Papers.arxiv_2212_11712

open scoped BigOperators

section BarycentricDefs

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- Squared-norm quadratic functional `v ↦ B v v` associated with a real bilinear form `B`, taking
possibly negative values when `B` is indefinite. -/
def sqNorm (B : LinearMap.BilinForm ℝ M) (v : M) : ℝ :=
  B v v

/-- Definitional unfolding of `sqNorm`. -/
theorem sqNorm_def (B : LinearMap.BilinForm ℝ M) (v : M) :
    sqNorm B v = B v v := by
  rfl

/-- Evaluation of `sqNorm` as `B v v`. -/
@[simp, grind =]
theorem sqNorm_apply (B : LinearMap.BilinForm ℝ M) (v : M) :
    sqNorm B v = B v v := by
  rfl

/-- Pairwise squared-distance matrix `D_{ij} = B(x_i - x_j, x_i - x_j)` of an indexed family of
points `x : ι → M` with respect to a bilinear form `B`. -/
def sqDistMatrix {ι : Type*} (B : LinearMap.BilinForm ℝ M) (x : ι → M) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ B (x i - x j) (x i - x j)

/-- Definitional unfolding of `sqDistMatrix`. -/
theorem sqDistMatrix_def {ι : Type*} (B : LinearMap.BilinForm ℝ M) (x : ι → M) :
    sqDistMatrix B x = Matrix.of fun i j ↦ B (x i - x j) (x i - x j) := by
  rfl

/-- Entrywise formula `sqDistMatrix B x i j = B (x i - x j) (x i - x j)`. -/
@[simp, grind =]
theorem sqDistMatrix_apply {ι : Type*} (B : LinearMap.BilinForm ℝ M) (x : ι → M) (i j : ι) :
    sqDistMatrix B x i j = B (x i - x j) (x i - x j) := by
  rfl

variable {ι : Type*} [Fintype ι]

/-- Generalized non-normalized barycentric coordinates of `p : M` with respect to `x : ι → M`:
weights `a : ι → ℝ` with `∑ i, a i ≠ 0` and `(∑ i, a i) • p = ∑ i, a i • x i`. -/
def IsNonnormBaryCoords (x : ι → M) (p : M) (a : ι → ℝ) : Prop :=
  (∑ i, a i ≠ 0) ∧ (∑ i, a i) • p = ∑ i, a i • x i

/-- Definitional unfolding of `IsNonnormBaryCoords`. -/
theorem isNonnormBaryCoords_def (x : ι → M) (p : M) (a : ι → ℝ) :
    IsNonnormBaryCoords x p a = ((∑ i, a i ≠ 0) ∧ (∑ i, a i) • p = ∑ i, a i • x i) := by
  rfl

/-- Logical equivalence unfolding `IsNonnormBaryCoords`. -/
@[simp, grind =]
theorem isNonnormBaryCoords_iff {x : ι → M} {p : M} {a : ι → ℝ} :
    IsNonnormBaryCoords x p a ↔ (∑ i, a i ≠ 0) ∧ (∑ i, a i) • p = ∑ i, a i • x i := by
  rfl

/-- Generalized absolute (normalized) barycentric coordinates of `p : M` with respect to
`x : ι → M`: weights `a : ι → ℝ` with `∑ i, a i = 1` and `p = ∑ i, a i • x i`. -/
def IsNormBaryCoords (x : ι → M) (p : M) (a : ι → ℝ) : Prop :=
  (∑ i, a i = 1) ∧ p = ∑ i, a i • x i

/-- Definitional unfolding of `IsNormBaryCoords`. -/
theorem isNormBaryCoords_def (x : ι → M) (p : M) (a : ι → ℝ) :
    IsNormBaryCoords x p a = ((∑ i, a i = 1) ∧ p = ∑ i, a i • x i) := by
  rfl

/-- Logical equivalence unfolding `IsNormBaryCoords`. -/
@[simp, grind =]
theorem isNormBaryCoords_iff {x : ι → M} {p : M} {a : ι → ℝ} :
    IsNormBaryCoords x p a ↔ (∑ i, a i = 1) ∧ p = ∑ i, a i • x i := by
  rfl

/-- Generalized displacement vector of `v : M` with respect to `x : ι → M`: a tuple `vbar : ι → ℝ`
such that there exist `p : M` and generalized normalized barycentric coordinates `a` of `p` for
which `a + vbar` are generalized normalized barycentric coordinates of `v + p`. -/
def IsDispVector (x : ι → M) (v : M) (vbar : ι → ℝ) : Prop :=
  ∃ (p : M) (a : ι → ℝ), IsNormBaryCoords x p a ∧ IsNormBaryCoords x (v + p) (a + vbar)

/-- Definitional unfolding of `IsDispVector`. -/
theorem isDispVector_def (x : ι → M) (v : M) (vbar : ι → ℝ) :
    IsDispVector x v vbar =
      ∃ (p : M) (a : ι → ℝ), IsNormBaryCoords x p a ∧ IsNormBaryCoords x (v + p) (a + vbar) := by
  rfl

/-- Logical equivalence unfolding `IsDispVector`. -/
@[simp, grind =]
theorem isDispVector_iff {x : ι → M} {v : M} {vbar : ι → ℝ} :
    IsDispVector x v vbar ↔
      ∃ (p : M) (a : ι → ℝ), IsNormBaryCoords x p a ∧ IsNormBaryCoords x (v + p) (a + vbar) := by
  rfl

end BarycentricDefs

section MetricDefs

/-- Squared-distance matrix `(sqDistKernelMatrix y)_{ij} = dist (y i) (y j) ^ 2` of an indexed
family `y : ι → Y` in a pseudo-metric space `Y`. -/
def sqDistKernelMatrix {ι Y : Type*} [PseudoMetricSpace Y] (y : ι → Y) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ dist (y i) (y j) ^ 2

/-- Definitional unfolding of `sqDistKernelMatrix`. -/
theorem sqDistKernelMatrix_def {ι Y : Type*} [PseudoMetricSpace Y] (y : ι → Y) :
    sqDistKernelMatrix y = Matrix.of fun i j ↦ dist (y i) (y j) ^ 2 := by
  rfl

/-- Entrywise formula `sqDistKernelMatrix y i j = dist (y i) (y j) ^ 2`. -/
@[simp, grind =]
theorem sqDistKernelMatrix_apply {ι Y : Type*} [PseudoMetricSpace Y] (y : ι → Y) (i j : ι) :
    sqDistKernelMatrix y i j = dist (y i) (y j) ^ 2 := by
  rfl

/-- The four-point star tree $K_{1,3}$, consisting of a central hub `⟨0⟩` at distance `1` from
three leaves `⟨1⟩`, `⟨2⟩`, `⟨3⟩` at pairwise distance `2`. -/
@[ext]
structure FourPointStar where
  /-- Underlying vertex index in `Fin 4` (`0` is the hub and `1, 2, 3` are the leaves). -/
  val : Fin 4
  deriving DecidableEq

/-- Canonical bijection between `FourPointStar` and `Fin 4`. -/
def FourPointStar.equivFin4 : FourPointStar ≃ Fin 4 where
  toFun := FourPointStar.val
  invFun := FourPointStar.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem FourPointStar.equivFin4_apply (x : FourPointStar) :
    FourPointStar.equivFin4 x = x.val := by
  rfl

@[simp, grind =]
theorem FourPointStar.equivFin4_symm_apply (i : Fin 4) :
    FourPointStar.equivFin4.symm i = ⟨i⟩ := by
  rfl

/-- `FourPointStar` is a finite type of cardinality `4`. -/
instance instFintypeFourPointStar : Fintype FourPointStar :=
  Fintype.ofEquiv (Fin 4) FourPointStar.equivFin4.symm

/-- `FourPointStar` is nonempty, witnessed by the central hub `⟨0⟩`. -/
instance instNonemptyFourPointStar : Nonempty FourPointStar := ⟨⟨0⟩⟩

/-- The cardinality of `FourPointStar` is `4`. -/
@[simp, grind =]
theorem card_fourPointStar : Fintype.card FourPointStar = 4 :=
  Fintype.card_congr FourPointStar.equivFin4

/-- Path metric on the four-point star tree $K_{1,3}$: hub-to-leaf distance is `1` and distinct
leaf-to-leaf distance is `2`. -/
instance instMetricSpaceFourPointStar : MetricSpace FourPointStar where
  dist a b := if a = b then 0 else if a.val = 0 ∨ b.val = 0 then 1 else 2
  dist_self a := by simp
  dist_comm a b := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    fin_cases a <;> fin_cases b <;> simp
  dist_triangle a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [FourPointStar.ext_iff]
  eq_of_dist_eq_zero {a b} h := by
    change (if a = b then (0 : ℝ) else if a.val = 0 ∨ b.val = 0 then 1 else 2) = 0 at h
    split_ifs at h
    · assumption
    · norm_num at h
    · norm_num at h

/-- Definitional formula for the metric on `FourPointStar`. -/
theorem fourPointStar_dist_def (a b : FourPointStar) :
    dist a b = if a = b then 0 else if a.val = 0 ∨ b.val = 0 then 1 else 2 := by
  rfl

/-- Distance from the central hub `⟨0⟩` to any leaf `⟨k.succ⟩` in `FourPointStar` equals `1`. -/
@[simp, grind =]
theorem fourPointStar_dist_zero_succ (k : Fin 3) :
    dist (⟨0⟩ : FourPointStar) ⟨k.succ⟩ = 1 := by
  fin_cases k <;> norm_num [fourPointStar_dist_def, FourPointStar.ext_iff]

/-- Distance from any leaf `⟨k.succ⟩` to the central hub `⟨0⟩` in `FourPointStar` equals `1`. -/
@[simp, grind =]
theorem fourPointStar_dist_succ_zero (k : Fin 3) :
    dist (⟨k.succ⟩ : FourPointStar) ⟨0⟩ = 1 := by
  rw [dist_comm, fourPointStar_dist_zero_succ]

/-- Distance between leaves `⟨k.succ⟩` and `⟨l.succ⟩` in `FourPointStar` is `0` if `k = l` and `2`
otherwise. -/
@[simp, grind =]
theorem fourPointStar_dist_succ_succ (k l : Fin 3) :
    dist (⟨k.succ⟩ : FourPointStar) ⟨l.succ⟩ = if k = l then 0 else 2 := by
  fin_cases k <;> fin_cases l <;> norm_num [fourPointStar_dist_def, FourPointStar.ext_iff]

/-- Distance between distinct leaves `⟨k.succ⟩` and `⟨l.succ⟩` in `FourPointStar` equals `2`. -/
theorem fourPointStar_dist_succ_succ_of_ne {k l : Fin 3} (h : k ≠ l) :
    dist (⟨k.succ⟩ : FourPointStar) ⟨l.succ⟩ = 2 := by
  simp [h]

/-- A pseudo-metric space `Y` has **nonnegative curvature in the sense of K.-T. Sturm** (1999) if
every finite probability distribution `(y, t)` on `Y` satisfies the barycentric variance inequality
`(1 / 2) * ∑ i, ∑ j, t i * t j * dist (y i) (y j) ^ 2 ≤ ∑ i, t i * dist z (y i) ^ 2` for every
basepoint `z : Y`. -/
def IsSturmNonnegCurv (Y : Type*) [PseudoMetricSpace Y] : Prop :=
  ∀ (n : ℕ) (y : Fin n → Y) (t : Fin n → ℝ), (∀ i, 0 ≤ t i) → ∑ i, t i = 1 → ∀ z : Y,
    (1 / 2 : ℝ) * ∑ i, ∑ j, t i * t j * dist (y i) (y j) ^ 2 ≤ ∑ i, t i * dist z (y i) ^ 2

/-- Definitional unfolding of `IsSturmNonnegCurv`. -/
theorem isSturmNonnegCurv_def (Y : Type*) [PseudoMetricSpace Y] :
    IsSturmNonnegCurv Y =
      ∀ (n : ℕ) (y : Fin n → Y) (t : Fin n → ℝ), (∀ i, 0 ≤ t i) → ∑ i, t i = 1 → ∀ z : Y,
        (1 / 2 : ℝ) * ∑ i, ∑ j, t i * t j * dist (y i) (y j) ^ 2 ≤
          ∑ i, t i * dist z (y i) ^ 2 := by
  rfl

/-- Logical equivalence unfolding `IsSturmNonnegCurv`. -/
@[simp, grind =]
theorem isSturmNonnegCurv_iff {Y : Type*} [PseudoMetricSpace Y] :
    IsSturmNonnegCurv Y ↔
      ∀ (n : ℕ) (y : Fin n → Y) (t : Fin n → ℝ), (∀ i, 0 ≤ t i) → ∑ i, t i = 1 → ∀ z : Y,
        (1 / 2 : ℝ) * ∑ i, ∑ j, t i * t j * dist (y i) (y j) ^ 2 ≤
          ∑ i, t i * dist z (y i) ^ 2 := by
  rfl

end MetricDefs

end Papers.arxiv_2212_11712
