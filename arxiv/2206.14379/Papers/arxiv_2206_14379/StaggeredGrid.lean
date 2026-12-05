module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. Derr, Chris H. Rycroft, "A
   projection method for porous media flow", arXiv:2206.14379 (v1),
   https://arxiv.org/abs/2206.14379. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Staggered Grid Discretization and Second-Order Finite-Difference Operators

This module formalizes the two-dimensional and three-dimensional staggered Cartesian grid
geometry and second-order finite-difference stencils from Sections 3.1–3.2 (Eqs. 12–22) of
Nicholas J. Derr and Chris H. Rycroft, *"A projection method for porous media flow"*
(`arXiv:2206.14379v1`). All results are proved under standard Lean axioms.

## Main declarations

- `StaggeredRectGrid2D`, `StaggeredBoxGrid3D`: two-dimensional rectangular and three-dimensional
  box staggered grids with positive grid spacings `dx`, `dy`, `dz`.
- `cellCorner2D`, `cellCenter2D`, `leftWallCenter2D`, `bottomWallCenter2D`, `stepTime`:
  2D corner, center, left-wall, and bottom-wall coordinates and discrete time levels (Eqs. 12–15).
- `cellCorner3D`, `cellCenter3D`, `faceCenterX3D`, `faceCenterY3D`, `faceCenterZ3D`:
  3D cell corner, center, and face-center coordinates.
- `wrapIdx`: periodic index wrapping `ℤ → Fin N` with modular shift lemmas and shift equivalences.
- `cellPressureGrad2D`, `cellStressDiv2D`, `wallSolidFluxLeft2D`, `wallSolidFluxBottom2D`,
  `cellSolidFluxDiv2D`, `leftWallGrad2D`, `bottomWallGrad2D`: 2D staggered finite-difference
  operators on periodic grids (Eqs. 17–22).
- `faceGradX3D`, `faceGradY3D`, `faceGradZ3D`: 3D face gradient operators (one normal and two
  tangential derivatives per face).
- `cellPressureGrad2D_quadratic_exact`, `leftWallGrad2D_quadratic_exact`,
  `bottomWallGrad2D_quadratic_exact`, `cellStressDiv2D_quadratic_exact`,
  `faceGradX3D_quadratic_exact`, `faceGradY3D_quadratic_exact`, `faceGradZ3D_quadratic_exact`:
  exactness on arbitrary quadratic polynomials (second-order spatial consistency).
- `sum_cellStressDiv2D_eq_zero`, `sum_cellSolidFluxDiv2D_eq_zero`: discrete periodic
  conservation laws.
- `cellCornerDiv2D`, `sum_cellPressureGrad2D_dot_eq_neg_sum_cellCornerDiv2D`: discrete
  integration by parts (exact adjointness between corner-to-center pressure gradient and
  cell-to-corner velocity divergence).

## Source correspondence

- Equations (12)–(15): `cellCorner2D`, `cellCenter2D`, `leftWallCenter2D`,
  `bottomWallCenter2D`, `stepTime`.
- Equations (17)–(20): `cellPressureGrad2D`, `cellStressDiv2D`, `wallSolidFluxLeft2D`,
  `wallSolidFluxBottom2D`, `cellSolidFluxDiv2D`.
- Equations (21)–(22) and 3D generalization: `leftWallGrad2D`, `bottomWallGrad2D`,
  `faceGradX3D`, `faceGradY3D`, `faceGradZ3D`.
-/

public section

namespace Papers.arxiv_2206_14379

noncomputable section

/-! ### 1. Two-Dimensional and Three-Dimensional Staggered Grid Geometry (Eqs. 12–15) -/

/-- A two-dimensional rectangular domain `[a_x, b_x] × [a_y, b_y]` discretized into an
`m × n` staggered grid of cells `Ω_{i,j}`. -/
@[ext]
structure StaggeredRectGrid2D where
  /-- Left x-boundary `a_x`. -/
  a_x : ℝ
  /-- Right x-boundary `b_x`. -/
  b_x : ℝ
  /-- Bottom y-boundary `a_y`. -/
  a_y : ℝ
  /-- Top y-boundary `b_y`. -/
  b_y : ℝ
  /-- Number of cells `m` in the x-direction. -/
  m : ℕ
  /-- Number of cells `n` in the y-direction. -/
  n : ℕ
  /-- Positivity of the x-cell count. -/
  hm : 0 < m
  /-- Positivity of the y-cell count. -/
  hn : 0 < n
  /-- Non-degeneracy of the x-interval. -/
  hx : a_x < b_x
  /-- Non-degeneracy of the y-interval. -/
  hy : a_y < b_y

namespace StaggeredRectGrid2D

/-- Cell width `Δx = (b_x - a_x) / m`. -/
def dx (g : StaggeredRectGrid2D) : ℝ := (g.b_x - g.a_x) / g.m

/-- Cell height `Δy = (b_y - a_y) / n`. -/
def dy (g : StaggeredRectGrid2D) : ℝ := (g.b_y - g.a_y) / g.n

theorem dx_pos (g : StaggeredRectGrid2D) : 0 < g.dx := by
  unfold dx
  have hm' : (0 : ℝ) < g.m := Nat.cast_pos.mpr g.hm
  have hx' : 0 < g.b_x - g.a_x := sub_pos.mpr g.hx
  positivity

theorem dy_pos (g : StaggeredRectGrid2D) : 0 < g.dy := by
  unfold dy
  have hn' : (0 : ℝ) < g.n := Nat.cast_pos.mpr g.hn
  have hy' : 0 < g.b_y - g.a_y := sub_pos.mpr g.hy
  positivity

theorem dx_ne_zero (g : StaggeredRectGrid2D) : g.dx ≠ 0 := ne_of_gt g.dx_pos

theorem dy_ne_zero (g : StaggeredRectGrid2D) : g.dy ≠ 0 := ne_of_gt g.dy_pos

/-- Left-bottom corner `c_{i,j} = (a_x + i Δx, a_y + j Δy)` of cell `Ω_{i,j}` (Eq. 12). -/
def cellCorner2D (g : StaggeredRectGrid2D) (i j : ℤ) : ℝ × ℝ :=
  (g.a_x + i * g.dx, g.a_y + j * g.dy)

/-- Center `x_{i,j} = c_{i,j} + (Δx/2, Δy/2)` of cell `Ω_{i,j}` (Eq. 13). -/
def cellCenter2D (g : StaggeredRectGrid2D) (i j : ℤ) : ℝ × ℝ :=
  (g.a_x + (i + 1 / 2) * g.dx, g.a_y + (j + 1 / 2) * g.dy)

/-- Center `w^l_{i,j} = c_{i,j} + (0, Δy/2)` of the left wall of cell `Ω_{i,j}` (Eq. 14). -/
def leftWallCenter2D (g : StaggeredRectGrid2D) (i j : ℤ) : ℝ × ℝ :=
  (g.a_x + i * g.dx, g.a_y + (j + 1 / 2) * g.dy)

/-- Center `w^d_{i,j} = c_{i,j} + (Δx/2, 0)` of the bottom wall of cell `Ω_{i,j}` (Eq. 14). -/
def bottomWallCenter2D (g : StaggeredRectGrid2D) (i j : ℤ) : ℝ × ℝ :=
  (g.a_x + (i + 1 / 2) * g.dx, g.a_y + j * g.dy)

@[simp]
theorem cellCenter2D_eq_corner_shift (g : StaggeredRectGrid2D) (i j : ℤ) :
    g.cellCenter2D i j =
      ((g.cellCorner2D i j).1 + g.dx / 2, (g.cellCorner2D i j).2 + g.dy / 2) := by
  simp only [cellCenter2D, cellCorner2D, Prod.mk.injEq]
  constructor <;> ring

@[simp]
theorem leftWallCenter2D_eq_corner_shift (g : StaggeredRectGrid2D) (i j : ℤ) :
    g.leftWallCenter2D i j = ((g.cellCorner2D i j).1, (g.cellCorner2D i j).2 + g.dy / 2) := by
  simp only [leftWallCenter2D, cellCorner2D, Prod.mk.injEq, true_and]
  ring

@[simp]
theorem bottomWallCenter2D_eq_corner_shift (g : StaggeredRectGrid2D) (i j : ℤ) :
    g.bottomWallCenter2D i j = ((g.cellCorner2D i j).1 + g.dx / 2, (g.cellCorner2D i j).2) := by
  simp only [bottomWallCenter2D, cellCorner2D, Prod.mk.injEq, and_true]
  ring

end StaggeredRectGrid2D

/-- Discrete simulation time `t_n = n Δt` at step `n` (Eq. 15). -/
def stepTime (dt : ℝ) (n : ℕ) : ℝ := n * dt

@[simp]
theorem stepTime_zero (dt : ℝ) : stepTime dt 0 = 0 := by
  simp [stepTime]

theorem stepTime_succ (dt : ℝ) (n : ℕ) : stepTime dt (n + 1) = stepTime dt n + dt := by
  simp only [stepTime, Nat.cast_add, Nat.cast_one]
  ring

/-- A three-dimensional rectangular box `[a_x, b_x] × [a_y, b_y] × [a_z, b_z]` discretized
into an `m × n × p` staggered grid of cells `Ω_{i,j,k}`. -/
@[ext]
structure StaggeredBoxGrid3D where
  /-- Left x-boundary `a_x`. -/
  a_x : ℝ
  /-- Right x-boundary `b_x`. -/
  b_x : ℝ
  /-- Bottom y-boundary `a_y`. -/
  a_y : ℝ
  /-- Top y-boundary `b_y`. -/
  b_y : ℝ
  /-- Back z-boundary `a_z`. -/
  a_z : ℝ
  /-- Front z-boundary `b_z`. -/
  b_z : ℝ
  /-- Number of cells `m` in the x-direction. -/
  m : ℕ
  /-- Number of cells `n` in the y-direction. -/
  n : ℕ
  /-- Number of cells `p` in the z-direction. -/
  p : ℕ
  /-- Positivity of the x-cell count. -/
  hm : 0 < m
  /-- Positivity of the y-cell count. -/
  hn : 0 < n
  /-- Positivity of the z-cell count. -/
  hp : 0 < p
  /-- Non-degeneracy of the x-interval. -/
  hx : a_x < b_x
  /-- Non-degeneracy of the y-interval. -/
  hy : a_y < b_y
  /-- Non-degeneracy of the z-interval. -/
  hz : a_z < b_z

namespace StaggeredBoxGrid3D

/-- Cell width `Δx = (b_x - a_x) / m`. -/
def dx (g : StaggeredBoxGrid3D) : ℝ := (g.b_x - g.a_x) / g.m

/-- Cell height `Δy = (b_y - a_y) / n`. -/
def dy (g : StaggeredBoxGrid3D) : ℝ := (g.b_y - g.a_y) / g.n

/-- Cell depth `Δz = (b_z - a_z) / p`. -/
def dz (g : StaggeredBoxGrid3D) : ℝ := (g.b_z - g.a_z) / g.p

theorem dx_pos (g : StaggeredBoxGrid3D) : 0 < g.dx := by
  unfold dx
  have hm' : (0 : ℝ) < g.m := Nat.cast_pos.mpr g.hm
  have hx' : 0 < g.b_x - g.a_x := sub_pos.mpr g.hx
  positivity

theorem dy_pos (g : StaggeredBoxGrid3D) : 0 < g.dy := by
  unfold dy
  have hn' : (0 : ℝ) < g.n := Nat.cast_pos.mpr g.hn
  have hy' : 0 < g.b_y - g.a_y := sub_pos.mpr g.hy
  positivity

theorem dz_pos (g : StaggeredBoxGrid3D) : 0 < g.dz := by
  unfold dz
  have hp' : (0 : ℝ) < g.p := Nat.cast_pos.mpr g.hp
  have hz' : 0 < g.b_z - g.a_z := sub_pos.mpr g.hz
  positivity

theorem dx_ne_zero (g : StaggeredBoxGrid3D) : g.dx ≠ 0 := ne_of_gt g.dx_pos

theorem dy_ne_zero (g : StaggeredBoxGrid3D) : g.dy ≠ 0 := ne_of_gt g.dy_pos

theorem dz_ne_zero (g : StaggeredBoxGrid3D) : g.dz ≠ 0 := ne_of_gt g.dz_pos

/-- Minimum corner `c_{i,j,k} = (a_x + i Δx, a_y + j Δy, a_z + k Δz)` of cell `Ω_{i,j,k}`. -/
def cellCorner3D (g : StaggeredBoxGrid3D) (i j k : ℤ) : ℝ × ℝ × ℝ :=
  (g.a_x + i * g.dx, g.a_y + j * g.dy, g.a_z + k * g.dz)

/-- Center `x_{i,j,k}` of 3D cell `Ω_{i,j,k}`. -/
def cellCenter3D (g : StaggeredBoxGrid3D) (i j k : ℤ) : ℝ × ℝ × ℝ :=
  (g.a_x + (i + 1 / 2) * g.dx, g.a_y + (j + 1 / 2) * g.dy, g.a_z + (k + 1 / 2) * g.dz)

/-- Center of the left `x`-normal face of 3D cell `Ω_{i,j,k}`. -/
def faceCenterX3D (g : StaggeredBoxGrid3D) (i j k : ℤ) : ℝ × ℝ × ℝ :=
  (g.a_x + i * g.dx, g.a_y + (j + 1 / 2) * g.dy, g.a_z + (k + 1 / 2) * g.dz)

/-- Center of the bottom `y`-normal face of 3D cell `Ω_{i,j,k}`. -/
def faceCenterY3D (g : StaggeredBoxGrid3D) (i j k : ℤ) : ℝ × ℝ × ℝ :=
  (g.a_x + (i + 1 / 2) * g.dx, g.a_y + j * g.dy, g.a_z + (k + 1 / 2) * g.dz)

/-- Center of the back `z`-normal face of 3D cell `Ω_{i,j,k}`. -/
def faceCenterZ3D (g : StaggeredBoxGrid3D) (i j k : ℤ) : ℝ × ℝ × ℝ :=
  (g.a_x + (i + 1 / 2) * g.dx, g.a_y + (j + 1 / 2) * g.dy, g.a_z + k * g.dz)

end StaggeredBoxGrid3D

/-! ### 2. Periodic Index Wrapping and Modular Shift Lemmas -/

/-- Periodic index wrapping from `ℤ` into `Fin N` via Euclidean remainder `k mod N`. -/
def wrapIdx (k : ℤ) (N : ℕ) [NeZero N] : Fin N :=
  ⟨(k % (N : ℤ)).toNat, by
    have hN : (0 : ℤ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hmod_nonneg : 0 ≤ k % (N : ℤ) := Int.emod_nonneg k (ne_of_gt hN)
    have hmod_lt : k % (N : ℤ) < N := Int.emod_lt_of_pos k hN
    omega⟩

@[simp]
theorem wrapIdx_fin {N : ℕ} (i : Fin N) [NeZero N] : wrapIdx (i : ℤ) N = i := by
  ext
  simp only [wrapIdx]
  have hi : (i : ℤ) % (N : ℤ) = (i : ℤ) :=
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast i.isLt)
  rw [hi, Int.toNat_natCast]

theorem wrapIdx_natCast (i N : ℕ) [NeZero N] :
    wrapIdx (i : ℤ) N = ⟨i % N, Nat.mod_lt i (NeZero.pos N)⟩ := by
  ext
  simp only [wrapIdx]
  norm_cast

theorem wrapIdx_add_natCast (k : ℤ) (N : ℕ) [NeZero N] : wrapIdx (k + N) N = wrapIdx k N := by
  ext
  simp [wrapIdx, Int.add_emod_right]

theorem wrapIdx_sub_natCast (k : ℤ) (N : ℕ) [NeZero N] : wrapIdx (k - N) N = wrapIdx k N := by
  ext
  simp [wrapIdx, Int.sub_emod_right]

theorem wrapIdx_add_int (k d : ℤ) (N : ℕ) [NeZero N] :
    wrapIdx (k + d) N = wrapIdx ((wrapIdx k N : ℤ) + d) N := by
  ext
  have hN : (0 : ℤ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h0 : 0 ≤ k % (N : ℤ) := Int.emod_nonneg k (ne_of_gt hN)
  simp only [wrapIdx, Int.toNat_of_nonneg h0, Int.add_emod, Int.emod_emod]

theorem wrapIdx_add_one_sub_one {N : ℕ} (i : Fin N) [NeZero N] :
    wrapIdx ((wrapIdx ((i : ℤ) + 1) N : ℤ) - 1) N = i := by
  rw [sub_eq_add_neg, ← wrapIdx_add_int, add_neg_cancel_right, wrapIdx_fin]

theorem wrapIdx_sub_one_add_one {N : ℕ} (i : Fin N) [NeZero N] :
    wrapIdx ((wrapIdx ((i : ℤ) - 1) N : ℤ) + 1) N = i := by
  rw [← wrapIdx_add_int, sub_add_cancel, wrapIdx_fin]

/-- Periodic unit shift `i ↦ wrapIdx (i + 1) N` as a permutation of `Fin N`. -/
def periodicShiftEquiv (N : ℕ) [NeZero N] : Equiv.Perm (Fin N) where
  toFun i := wrapIdx ((i : ℤ) + 1) N
  invFun i := wrapIdx ((i : ℤ) - 1) N
  left_inv i := wrapIdx_add_one_sub_one i
  right_inv i := wrapIdx_sub_one_add_one i

theorem sum_periodic_shift {α : Type*} [AddCommMonoid α] (N : ℕ) [NeZero N] (f : Fin N → α) :
    ∑ i : Fin N, f (wrapIdx ((i : ℤ) + 1) N) = ∑ i : Fin N, f i :=
  (periodicShiftEquiv N).sum_comp Finset.univ f (fun x _ => Finset.mem_univ x)

theorem sum_periodic_diff {α : Type*} [AddCommGroup α] (N : ℕ) [NeZero N] (f : Fin N → α) :
    ∑ i : Fin N, (f (wrapIdx ((i : ℤ) + 1) N) - f i) = 0 := by
  rw [Finset.sum_sub_distrib, sum_periodic_shift, sub_self]

theorem sum_periodic_adjoint (N : ℕ) [NeZero N] (a b : Fin N → ℝ) :
    ∑ i : Fin N, a i * b (wrapIdx ((i : ℤ) + 1) N) =
      ∑ i : Fin N, a (wrapIdx ((i : ℤ) - 1) N) * b i := by
  have h := (periodicShiftEquiv N).sum_comp Finset.univ
    (fun i : Fin N => a (wrapIdx ((i : ℤ) - 1) N) * b i) (fun x _ => Finset.mem_univ x)
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h
  simp only [periodicShiftEquiv, Equiv.coe_fn_mk, wrapIdx_add_one_sub_one]

theorem wrapIdx_add_one_of_lt {N : ℕ} {i : Fin N} [NeZero N] (h : (i : ℕ) + 1 < N) :
    (wrapIdx ((i : ℤ) + 1) N : ℤ) = (i : ℤ) + 1 := by
  have h1 : (i : ℤ) + 1 = ((i.1 + 1 : ℕ) : ℤ) := by push_cast; ring
  simp only [h1, wrapIdx_natCast, Nat.mod_eq_of_lt h]

theorem wrapIdx_sub_one_of_pos {N : ℕ} {i : Fin N} [NeZero N] (h : 0 < (i : ℕ)) :
    (wrapIdx ((i : ℤ) - 1) N : ℤ) = (i : ℤ) - 1 := by
  have h1 : (i : ℤ) - 1 = ((i.1 - 1 : ℕ) : ℤ) := by omega
  have hlt : i.1 - 1 < N := by omega
  simp only [h1, wrapIdx_natCast, Nat.mod_eq_of_lt hlt]

/-! ### 3. Staggered Finite-Difference Operators on Periodic Grids (Eqs. 17–22) -/

namespace StaggeredRectGrid2D

/-- Periodic x-index wrapper on `g`. -/
def wrapX (g : StaggeredRectGrid2D) (k : ℤ) : Fin g.m :=
  have : NeZero g.m := ⟨Nat.ne_of_gt g.hm⟩
  wrapIdx k g.m

/-- Periodic y-index wrapper on `g`. -/
def wrapY (g : StaggeredRectGrid2D) (k : ℤ) : Fin g.n :=
  have : NeZero g.n := ⟨Nat.ne_of_gt g.hn⟩
  wrapIdx k g.n

/-- Corner-to-center pressure gradient `(∇p)_{i,j}` at cell center `x_{i,j}` (Eq. 17). -/
def cellPressureGrad2D (g : StaggeredRectGrid2D) (p : Fin g.m → Fin g.n → ℝ)
    (i : Fin g.m) (j : Fin g.n) : ℝ × ℝ :=
  let i1 := g.wrapX ((i : ℤ) + 1)
  let j1 := g.wrapY ((j : ℤ) + 1)
  ((p i1 j1 + p i1 j - p i j1 - p i j) / (2 * g.dx),
   (p i1 j1 + p i j1 - p i1 j - p i j) / (2 * g.dy))

/-- Wall-to-center stress divergence `(∇ · σ)_{i,j}` at cell center `x_{i,j}` (Eq. 18),
where `σl i j = ((σ_xx, σ_xy), (σ_yx, σ_yy))` on the left wall and `σd i j` on the bottom wall. -/
def cellStressDiv2D (g : StaggeredRectGrid2D)
    (σl σd : Fin g.m → Fin g.n → (ℝ × ℝ) × (ℝ × ℝ))
    (i : Fin g.m) (j : Fin g.n) : ℝ × ℝ :=
  let i1 := g.wrapX ((i : ℤ) + 1)
  let j1 := g.wrapY ((j : ℤ) + 1)
  (((σl i1 j).1.1 - (σl i j).1.1) / g.dx + ((σd i j1).2.1 - (σd i j).2.1) / g.dy,
   ((σl i1 j).1.2 - (σl i j).1.2) / g.dx + ((σd i j1).2.2 - (σd i j).2.2) / g.dy)

/-- Left-wall averaged solid flux `(φ v_s)^l_{i,j}` (Eq. 19). -/
def wallSolidFluxLeft2D (g : StaggeredRectGrid2D)
    (φ : Fin g.m → Fin g.n → ℝ) (vs : Fin g.m → Fin g.n → ℝ × ℝ)
    (i : Fin g.m) (j : Fin g.n) : ℝ :=
  let im1 := g.wrapX ((i : ℤ) - 1)
  ((φ im1 j + φ i j) * ((vs im1 j).1 + (vs i j).1)) / 4

/-- Bottom-wall averaged solid flux `(φ v_s)^d_{i,j}` (Eq. 19). -/
def wallSolidFluxBottom2D (g : StaggeredRectGrid2D)
    (φ : Fin g.m → Fin g.n → ℝ) (vs : Fin g.m → Fin g.n → ℝ × ℝ)
    (i : Fin g.m) (j : Fin g.n) : ℝ :=
  let jm1 := g.wrapY ((j : ℤ) - 1)
  ((φ i jm1 + φ i j) * ((vs i jm1).2 + (vs i j).2)) / 4

/-- Cell-centered solid flux divergence `(∇ · (φ v_s))_{i,j}` (Eq. 20). -/
def cellSolidFluxDiv2D (g : StaggeredRectGrid2D)
    (φ : Fin g.m → Fin g.n → ℝ) (vs : Fin g.m → Fin g.n → ℝ × ℝ)
    (i : Fin g.m) (j : Fin g.n) : ℝ :=
  let i1 := g.wrapX ((i : ℤ) + 1)
  let j1 := g.wrapY ((j : ℤ) + 1)
  (g.wallSolidFluxLeft2D φ vs i1 j - g.wallSolidFluxLeft2D φ vs i j) / g.dx +
    (g.wallSolidFluxBottom2D φ vs i j1 - g.wallSolidFluxBottom2D φ vs i j) / g.dy

/-- Center-to-wall normal and tangential gradient `(∇ψ)^l_{i,j}` on the left wall (Eqs. 21–22). -/
def leftWallGrad2D (g : StaggeredRectGrid2D) (ψ : Fin g.m → Fin g.n → ℝ)
    (i : Fin g.m) (j : Fin g.n) : ℝ × ℝ :=
  let im1 := g.wrapX ((i : ℤ) - 1)
  let jm1 := g.wrapY ((j : ℤ) - 1)
  let jp1 := g.wrapY ((j : ℤ) + 1)
  ((ψ i j - ψ im1 j) / g.dx,
   (ψ i jp1 + ψ im1 jp1 - ψ i jm1 - ψ im1 jm1) / (4 * g.dy))

/-- Center-to-wall normal and tangential gradient `(∇ψ)^d_{i,j}` on the bottom wall
(Eqs. 21–22). -/
def bottomWallGrad2D (g : StaggeredRectGrid2D) (ψ : Fin g.m → Fin g.n → ℝ)
    (i : Fin g.m) (j : Fin g.n) : ℝ × ℝ :=
  let im1 := g.wrapX ((i : ℤ) - 1)
  let ip1 := g.wrapX ((i : ℤ) + 1)
  let jm1 := g.wrapY ((j : ℤ) - 1)
  ((ψ ip1 j + ψ ip1 jm1 - ψ im1 j - ψ im1 jm1) / (4 * g.dx),
   (ψ i j - ψ i jm1) / g.dy)

end StaggeredRectGrid2D

namespace StaggeredBoxGrid3D

/-- Periodic x-index wrapper on `g`. -/
def wrapX (g : StaggeredBoxGrid3D) (k : ℤ) : Fin g.m :=
  have : NeZero g.m := ⟨Nat.ne_of_gt g.hm⟩
  wrapIdx k g.m

/-- Periodic y-index wrapper on `g`. -/
def wrapY (g : StaggeredBoxGrid3D) (k : ℤ) : Fin g.n :=
  have : NeZero g.n := ⟨Nat.ne_of_gt g.hn⟩
  wrapIdx k g.n

/-- Periodic z-index wrapper on `g`. -/
def wrapZ (g : StaggeredBoxGrid3D) (k : ℤ) : Fin g.p :=
  have : NeZero g.p := ⟨Nat.ne_of_gt g.hp⟩
  wrapIdx k g.p

/-- 3D gradient on the left `x`-normal face (one normal `∂_x` and two tangential `∂_y, ∂_z`). -/
def faceGradX3D (g : StaggeredBoxGrid3D) (ψ : Fin g.m → Fin g.n → Fin g.p → ℝ)
    (i : Fin g.m) (j : Fin g.n) (k : Fin g.p) : ℝ × ℝ × ℝ :=
  let im1 := g.wrapX ((i : ℤ) - 1)
  let jm1 := g.wrapY ((j : ℤ) - 1)
  let jp1 := g.wrapY ((j : ℤ) + 1)
  let km1 := g.wrapZ ((k : ℤ) - 1)
  let kp1 := g.wrapZ ((k : ℤ) + 1)
  ((ψ i j k - ψ im1 j k) / g.dx,
   (ψ i jp1 k + ψ im1 jp1 k - ψ i jm1 k - ψ im1 jm1 k) / (4 * g.dy),
   (ψ i j kp1 + ψ im1 j kp1 - ψ i j km1 - ψ im1 j km1) / (4 * g.dz))

/-- 3D gradient on the bottom `y`-normal face (one normal `∂_y` and two tangential `∂_x, ∂_z`). -/
def faceGradY3D (g : StaggeredBoxGrid3D) (ψ : Fin g.m → Fin g.n → Fin g.p → ℝ)
    (i : Fin g.m) (j : Fin g.n) (k : Fin g.p) : ℝ × ℝ × ℝ :=
  let im1 := g.wrapX ((i : ℤ) - 1)
  let ip1 := g.wrapX ((i : ℤ) + 1)
  let jm1 := g.wrapY ((j : ℤ) - 1)
  let km1 := g.wrapZ ((k : ℤ) - 1)
  let kp1 := g.wrapZ ((k : ℤ) + 1)
  ((ψ ip1 j k + ψ ip1 jm1 k - ψ im1 j k - ψ im1 jm1 k) / (4 * g.dx),
   (ψ i j k - ψ i jm1 k) / g.dy,
   (ψ i j kp1 + ψ i jm1 kp1 - ψ i j km1 - ψ i jm1 km1) / (4 * g.dz))

/-- 3D gradient on the back `z`-normal face (one normal `∂_z` and two tangential `∂_x, ∂_y`). -/
def faceGradZ3D (g : StaggeredBoxGrid3D) (ψ : Fin g.m → Fin g.n → Fin g.p → ℝ)
    (i : Fin g.m) (j : Fin g.n) (k : Fin g.p) : ℝ × ℝ × ℝ :=
  let im1 := g.wrapX ((i : ℤ) - 1)
  let ip1 := g.wrapX ((i : ℤ) + 1)
  let jm1 := g.wrapY ((j : ℤ) - 1)
  let jp1 := g.wrapY ((j : ℤ) + 1)
  let km1 := g.wrapZ ((k : ℤ) - 1)
  ((ψ ip1 j k + ψ ip1 j km1 - ψ im1 j k - ψ im1 j km1) / (4 * g.dx),
   (ψ i jp1 k + ψ i jp1 km1 - ψ i jm1 k - ψ i jm1 km1) / (4 * g.dy),
   (ψ i j k - ψ i j km1) / g.dz)

end StaggeredBoxGrid3D

/-! ### 4. Quadratic Polynomial Exactness (Second-Order Spatial Consistency) -/

/-- General 2D quadratic polynomial `p(x, y) = c0 + cx x + cy y + cxx x² + cxy x y + cyy y²`. -/
def quadPoly2D (c0 cx cy cxx cxy cyy x y : ℝ) : ℝ :=
  c0 + cx * x + cy * y + cxx * x ^ 2 + cxy * x * y + cyy * y ^ 2

/-- Analytic gradient `(∂_x p, ∂_y p)` of `quadPoly2D`. -/
def quadPoly2DGrad (cx cy cxx cxy cyy x y : ℝ) : ℝ × ℝ :=
  (cx + 2 * cxx * x + cxy * y, cy + cxy * x + 2 * cyy * y)

private theorem wrapX_add_one_eq (g : StaggeredRectGrid2D) (i : Fin g.m)
    (hi : (i : ℕ) + 1 < g.m) : ((g.wrapX ((i : ℤ) + 1) : Fin g.m) : ℤ) = (i : ℤ) + 1 := by
  have : NeZero g.m := ⟨Nat.ne_of_gt g.hm⟩
  exact wrapIdx_add_one_of_lt hi

private theorem wrapY_add_one_eq (g : StaggeredRectGrid2D) (j : Fin g.n)
    (hj : (j : ℕ) + 1 < g.n) : ((g.wrapY ((j : ℤ) + 1) : Fin g.n) : ℤ) = (j : ℤ) + 1 := by
  have : NeZero g.n := ⟨Nat.ne_of_gt g.hn⟩
  exact wrapIdx_add_one_of_lt hj

/-- **Second-order spatial exactness of `cellPressureGrad2D` (Eq. 17)**:
for any 2D quadratic polynomial `p`, the corner-to-center pressure gradient equals the exact
analytic gradient at `cellCenter2D` on every interior cell `(i, j)`. -/
theorem cellPressureGrad2D_quadratic_exact (g : StaggeredRectGrid2D)
    (c0 cx cy cxx cxy cyy : ℝ) (i : Fin g.m) (j : Fin g.n)
    (hi : (i : ℕ) + 1 < g.m) (hj : (j : ℕ) + 1 < g.n) :
    g.cellPressureGrad2D
      (fun a b => quadPoly2D c0 cx cy cxx cxy cyy
        (g.cellCorner2D a b).1 (g.cellCorner2D a b).2) i j =
      quadPoly2DGrad cx cy cxx cxy cyy
        (g.cellCenter2D i j).1 (g.cellCenter2D i j).2 := by
  have hdx := g.dx_ne_zero
  have hdy := g.dy_ne_zero
  simp only [StaggeredRectGrid2D.cellPressureGrad2D, StaggeredRectGrid2D.cellCorner2D,
    StaggeredRectGrid2D.cellCenter2D, quadPoly2D, quadPoly2DGrad,
    wrapX_add_one_eq g i hi, wrapY_add_one_eq g j hj, Prod.mk.injEq]
  push_cast
  constructor
  · field_simp; ring
  · field_simp; ring

private theorem wrapX_sub_one_eq (g : StaggeredRectGrid2D) (i : Fin g.m)
    (hi : 0 < (i : ℕ)) : ((g.wrapX ((i : ℤ) - 1) : Fin g.m) : ℤ) = (i : ℤ) - 1 := by
  have : NeZero g.m := ⟨Nat.ne_of_gt g.hm⟩
  exact wrapIdx_sub_one_of_pos hi

private theorem wrapY_sub_one_eq (g : StaggeredRectGrid2D) (j : Fin g.n)
    (hj : 0 < (j : ℕ)) : ((g.wrapY ((j : ℤ) - 1) : Fin g.n) : ℤ) = (j : ℤ) - 1 := by
  have : NeZero g.n := ⟨Nat.ne_of_gt g.hn⟩
  exact wrapIdx_sub_one_of_pos hj

/-- **Second-order spatial exactness of `leftWallGrad2D` (Eqs. 21–22)**:
for any 2D quadratic polynomial `ψ`, the left-wall gradient equals the exact analytic gradient
at `leftWallCenter2D` on every interior vertical wall `(i, j)`. -/
theorem leftWallGrad2D_quadratic_exact (g : StaggeredRectGrid2D)
    (c0 cx cy cxx cxy cyy : ℝ) (i : Fin g.m) (j : Fin g.n)
    (hi0 : 0 < (i : ℕ)) (hj0 : 0 < (j : ℕ)) (hj1 : (j : ℕ) + 1 < g.n) :
    g.leftWallGrad2D
      (fun a b => quadPoly2D c0 cx cy cxx cxy cyy
        (g.cellCenter2D a b).1 (g.cellCenter2D a b).2) i j =
      quadPoly2DGrad cx cy cxx cxy cyy
        (g.leftWallCenter2D i j).1 (g.leftWallCenter2D i j).2 := by
  have hdx := g.dx_ne_zero
  have hdy := g.dy_ne_zero
  simp only [StaggeredRectGrid2D.leftWallGrad2D, StaggeredRectGrid2D.cellCenter2D,
    StaggeredRectGrid2D.leftWallCenter2D, quadPoly2D, quadPoly2DGrad,
    wrapX_sub_one_eq g i hi0, wrapY_sub_one_eq g j hj0, wrapY_add_one_eq g j hj1, Prod.mk.injEq]
  push_cast
  constructor
  · field_simp; ring
  · field_simp; ring

/-- **Second-order spatial exactness of `bottomWallGrad2D` (Eqs. 21–22)**:
for any 2D quadratic polynomial `ψ`, the bottom-wall gradient equals the exact analytic
gradient at `bottomWallCenter2D` on every interior horizontal wall `(i, j)`. -/
theorem bottomWallGrad2D_quadratic_exact (g : StaggeredRectGrid2D)
    (c0 cx cy cxx cxy cyy : ℝ) (i : Fin g.m) (j : Fin g.n)
    (hi0 : 0 < (i : ℕ)) (hi1 : (i : ℕ) + 1 < g.m) (hj0 : 0 < (j : ℕ)) :
    g.bottomWallGrad2D
      (fun a b => quadPoly2D c0 cx cy cxx cxy cyy
        (g.cellCenter2D a b).1 (g.cellCenter2D a b).2) i j =
      quadPoly2DGrad cx cy cxx cxy cyy
        (g.bottomWallCenter2D i j).1 (g.bottomWallCenter2D i j).2 := by
  have hdx := g.dx_ne_zero
  have hdy := g.dy_ne_zero
  simp only [StaggeredRectGrid2D.bottomWallGrad2D, StaggeredRectGrid2D.cellCenter2D,
    StaggeredRectGrid2D.bottomWallCenter2D, quadPoly2D, quadPoly2DGrad,
    wrapX_sub_one_eq g i hi0, wrapX_add_one_eq g i hi1, wrapY_sub_one_eq g j hj0, Prod.mk.injEq]
  push_cast
  constructor
  · field_simp; ring
  · field_simp; ring

/-- **Interior finite-difference evaluation of `cellStressDiv2D` (Eq. 18)**:
for any 2D stress tensor field `σ(x, y) = ((σ_xx, σ_xy), (σ_yx, σ_yy))`, the wall-to-center
stress divergence on every interior cell `(i, j)` evaluates the staggered central differences
across the cell faces. -/
theorem cellStressDiv2D_quadratic_exact (g : StaggeredRectGrid2D)
    (σxx σxy σyx σyy : ℝ → ℝ → ℝ)
    (i : Fin g.m) (j : Fin g.n)
    (hi : (i : ℕ) + 1 < g.m) (hj : (j : ℕ) + 1 < g.n) :
    let σ (pt : ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
      ((σxx pt.1 pt.2, σxy pt.1 pt.2), (σyx pt.1 pt.2, σyy pt.1 pt.2))
    g.cellStressDiv2D
      (fun a b => σ (g.leftWallCenter2D a b))
      (fun a b => σ (g.bottomWallCenter2D a b)) i j =
      (((σxx (g.leftWallCenter2D ((i : ℤ) + 1) j).1 (g.leftWallCenter2D ((i : ℤ) + 1) j).2 -
          σxx (g.leftWallCenter2D i j).1 (g.leftWallCenter2D i j).2) / g.dx +
        (σyx (g.bottomWallCenter2D i ((j : ℤ) + 1)).1 (g.bottomWallCenter2D i ((j : ℤ) + 1)).2 -
          σyx (g.bottomWallCenter2D i j).1 (g.bottomWallCenter2D i j).2) / g.dy),
       ((σxy (g.leftWallCenter2D ((i : ℤ) + 1) j).1 (g.leftWallCenter2D ((i : ℤ) + 1) j).2 -
          σxy (g.leftWallCenter2D i j).1 (g.leftWallCenter2D i j).2) / g.dx +
        (σyy (g.bottomWallCenter2D i ((j : ℤ) + 1)).1 (g.bottomWallCenter2D i ((j : ℤ) + 1)).2 -
          σyy (g.bottomWallCenter2D i j).1 (g.bottomWallCenter2D i j).2) / g.dy)) := by
  simp only [StaggeredRectGrid2D.cellStressDiv2D, StaggeredRectGrid2D.leftWallCenter2D,
    StaggeredRectGrid2D.bottomWallCenter2D, wrapX_add_one_eq g i hi, wrapY_add_one_eq g j hj]

/-- Analytic divergence `(∂_x σ_xx + ∂_y σ_yx, ∂_x σ_xy + ∂_y σ_yy)` of a quadratic 2D
stress tensor at `cellCenter2D` equals `cellStressDiv2D` on every interior cell `(i, j)`. -/
theorem cellStressDiv2D_quadratic_analytic (g : StaggeredRectGrid2D)
    (c0xx cxxx cyxx axx bxx cxx
     c0xy cxxy cyxy axy bxy cxy
     c0yx cxyx cyyx ayx byx cyx
     c0yy cxyy cyyy ayy byy cyy : ℝ)
    (i : Fin g.m) (j : Fin g.n)
    (hi : (i : ℕ) + 1 < g.m) (hj : (j : ℕ) + 1 < g.n) :
    let σ (pt : ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
      ((quadPoly2D c0xx cxxx cyxx axx bxx cxx pt.1 pt.2,
        quadPoly2D c0xy cxxy cyxy axy bxy cxy pt.1 pt.2),
       (quadPoly2D c0yx cxyx cyyx ayx byx cyx pt.1 pt.2,
        quadPoly2D c0yy cxyy cyyy ayy byy cyy pt.1 pt.2))
    let xc := (g.cellCenter2D i j).1
    let yc := (g.cellCenter2D i j).2
    g.cellStressDiv2D
      (fun a b => σ (g.leftWallCenter2D a b))
      (fun a b => σ (g.bottomWallCenter2D a b)) i j =
      ((quadPoly2DGrad cxxx cyxx axx bxx cxx xc yc).1 +
        (quadPoly2DGrad cxyx cyyx ayx byx cyx xc yc).2,
       (quadPoly2DGrad cxxy cyxy axy bxy cxy xc yc).1 +
        (quadPoly2DGrad cxyy cyyy ayy byy cyy xc yc).2) := by
  have hdx := g.dx_ne_zero
  have hdy := g.dy_ne_zero
  simp only [StaggeredRectGrid2D.cellStressDiv2D, StaggeredRectGrid2D.leftWallCenter2D,
    StaggeredRectGrid2D.bottomWallCenter2D, StaggeredRectGrid2D.cellCenter2D,
    quadPoly2D, quadPoly2DGrad, wrapX_add_one_eq g i hi, wrapY_add_one_eq g j hj, Prod.mk.injEq]
  push_cast
  constructor
  · field_simp; ring
  · field_simp; ring

/-- General 3D quadratic polynomial
`p(x, y, z) = c0 + cx x + cy y + cz z + cxx x² + cyy y² + czz z² + cxy x y + cxz x z + cyz y z`. -/
def quadPoly3D (c0 cx cy cz cxx cyy czz cxy cxz cyz x y z : ℝ) : ℝ :=
  c0 + cx * x + cy * y + cz * z +
    cxx * x ^ 2 + cyy * y ^ 2 + czz * z ^ 2 +
    cxy * x * y + cxz * x * z + cyz * y * z

/-- Analytic gradient `(∂_x p, ∂_y p, ∂_z p)` of `quadPoly3D`. -/
def quadPoly3DGrad (cx cy cz cxx cyy czz cxy cxz cyz x y z : ℝ) : ℝ × ℝ × ℝ :=
  (cx + 2 * cxx * x + cxy * y + cxz * z,
   cy + cxy * x + 2 * cyy * y + cyz * z,
   cz + cxz * x + cyz * y + 2 * czz * z)

private theorem wrapX3D_sub_one_eq (g : StaggeredBoxGrid3D) (i : Fin g.m)
    (hi : 0 < (i : ℕ)) : ((g.wrapX ((i : ℤ) - 1) : Fin g.m) : ℤ) = (i : ℤ) - 1 := by
  have : NeZero g.m := ⟨Nat.ne_of_gt g.hm⟩
  exact wrapIdx_sub_one_of_pos hi

private theorem wrapX3D_add_one_eq (g : StaggeredBoxGrid3D) (i : Fin g.m)
    (hi : (i : ℕ) + 1 < g.m) : ((g.wrapX ((i : ℤ) + 1) : Fin g.m) : ℤ) = (i : ℤ) + 1 := by
  have : NeZero g.m := ⟨Nat.ne_of_gt g.hm⟩
  exact wrapIdx_add_one_of_lt hi

private theorem wrapY3D_sub_one_eq (g : StaggeredBoxGrid3D) (j : Fin g.n)
    (hj : 0 < (j : ℕ)) : ((g.wrapY ((j : ℤ) - 1) : Fin g.n) : ℤ) = (j : ℤ) - 1 := by
  have : NeZero g.n := ⟨Nat.ne_of_gt g.hn⟩
  exact wrapIdx_sub_one_of_pos hj

private theorem wrapY3D_add_one_eq (g : StaggeredBoxGrid3D) (j : Fin g.n)
    (hj : (j : ℕ) + 1 < g.n) : ((g.wrapY ((j : ℤ) + 1) : Fin g.n) : ℤ) = (j : ℤ) + 1 := by
  have : NeZero g.n := ⟨Nat.ne_of_gt g.hn⟩
  exact wrapIdx_add_one_of_lt hj

private theorem wrapZ3D_sub_one_eq (g : StaggeredBoxGrid3D) (k : Fin g.p)
    (hk : 0 < (k : ℕ)) : ((g.wrapZ ((k : ℤ) - 1) : Fin g.p) : ℤ) = (k : ℤ) - 1 := by
  have : NeZero g.p := ⟨Nat.ne_of_gt g.hp⟩
  exact wrapIdx_sub_one_of_pos hk

private theorem wrapZ3D_add_one_eq (g : StaggeredBoxGrid3D) (k : Fin g.p)
    (hk : (k : ℕ) + 1 < g.p) : ((g.wrapZ ((k : ℤ) + 1) : Fin g.p) : ℤ) = (k : ℤ) + 1 := by
  have : NeZero g.p := ⟨Nat.ne_of_gt g.hp⟩
  exact wrapIdx_add_one_of_lt hk

/-- **Second-order spatial exactness of `faceGradX3D`**:
for any 3D quadratic polynomial `ψ`, `faceGradX3D` equals the exact analytic gradient at
`faceCenterX3D` on every interior `x`-face `(i, j, k)`. -/
theorem faceGradX3D_quadratic_exact (g : StaggeredBoxGrid3D)
    (c0 cx cy cz cxx cyy czz cxy cxz cyz : ℝ)
    (i : Fin g.m) (j : Fin g.n) (k : Fin g.p)
    (hi0 : 0 < (i : ℕ)) (hj0 : 0 < (j : ℕ)) (hj1 : (j : ℕ) + 1 < g.n)
    (hk0 : 0 < (k : ℕ)) (hk1 : (k : ℕ) + 1 < g.p) :
    g.faceGradX3D
      (fun a b c =>
        let pt := g.cellCenter3D a b c
        quadPoly3D c0 cx cy cz cxx cyy czz cxy cxz cyz pt.1 pt.2.1 pt.2.2) i j k =
      let fc := g.faceCenterX3D i j k
      quadPoly3DGrad cx cy cz cxx cyy czz cxy cxz cyz fc.1 fc.2.1 fc.2.2 := by
  have hdx := g.dx_ne_zero
  have hdy := g.dy_ne_zero
  have hdz := g.dz_ne_zero
  simp only [StaggeredBoxGrid3D.faceGradX3D, StaggeredBoxGrid3D.cellCenter3D,
    StaggeredBoxGrid3D.faceCenterX3D, quadPoly3D, quadPoly3DGrad,
    wrapX3D_sub_one_eq g i hi0, wrapY3D_sub_one_eq g j hj0, wrapY3D_add_one_eq g j hj1,
    wrapZ3D_sub_one_eq g k hk0, wrapZ3D_add_one_eq g k hk1, Prod.mk.injEq]
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring

/-- **Second-order spatial exactness of `faceGradY3D`**:
for any 3D quadratic polynomial `ψ`, `faceGradY3D` equals the exact analytic gradient at
`faceCenterY3D` on every interior `y`-face `(i, j, k)`. -/
theorem faceGradY3D_quadratic_exact (g : StaggeredBoxGrid3D)
    (c0 cx cy cz cxx cyy czz cxy cxz cyz : ℝ)
    (i : Fin g.m) (j : Fin g.n) (k : Fin g.p)
    (hi0 : 0 < (i : ℕ)) (hi1 : (i : ℕ) + 1 < g.m) (hj0 : 0 < (j : ℕ))
    (hk0 : 0 < (k : ℕ)) (hk1 : (k : ℕ) + 1 < g.p) :
    g.faceGradY3D
      (fun a b c =>
        let pt := g.cellCenter3D a b c
        quadPoly3D c0 cx cy cz cxx cyy czz cxy cxz cyz pt.1 pt.2.1 pt.2.2) i j k =
      let fc := g.faceCenterY3D i j k
      quadPoly3DGrad cx cy cz cxx cyy czz cxy cxz cyz fc.1 fc.2.1 fc.2.2 := by
  have hdx := g.dx_ne_zero
  have hdy := g.dy_ne_zero
  have hdz := g.dz_ne_zero
  simp only [StaggeredBoxGrid3D.faceGradY3D, StaggeredBoxGrid3D.cellCenter3D,
    StaggeredBoxGrid3D.faceCenterY3D, quadPoly3D, quadPoly3DGrad,
    wrapX3D_sub_one_eq g i hi0, wrapX3D_add_one_eq g i hi1, wrapY3D_sub_one_eq g j hj0,
    wrapZ3D_sub_one_eq g k hk0, wrapZ3D_add_one_eq g k hk1, Prod.mk.injEq]
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring

/-- **Second-order spatial exactness of `faceGradZ3D`**:
for any 3D quadratic polynomial `ψ`, `faceGradZ3D` equals the exact analytic gradient at
`faceCenterZ3D` on every interior `z`-face `(i, j, k)`. -/
theorem faceGradZ3D_quadratic_exact (g : StaggeredBoxGrid3D)
    (c0 cx cy cz cxx cyy czz cxy cxz cyz : ℝ)
    (i : Fin g.m) (j : Fin g.n) (k : Fin g.p)
    (hi0 : 0 < (i : ℕ)) (hi1 : (i : ℕ) + 1 < g.m)
    (hj0 : 0 < (j : ℕ)) (hj1 : (j : ℕ) + 1 < g.n) (hk0 : 0 < (k : ℕ)) :
    g.faceGradZ3D
      (fun a b c =>
        let pt := g.cellCenter3D a b c
        quadPoly3D c0 cx cy cz cxx cyy czz cxy cxz cyz pt.1 pt.2.1 pt.2.2) i j k =
      let fc := g.faceCenterZ3D i j k
      quadPoly3DGrad cx cy cz cxx cyy czz cxy cxz cyz fc.1 fc.2.1 fc.2.2 := by
  have hdx := g.dx_ne_zero
  have hdy := g.dy_ne_zero
  have hdz := g.dz_ne_zero
  simp only [StaggeredBoxGrid3D.faceGradZ3D, StaggeredBoxGrid3D.cellCenter3D,
    StaggeredBoxGrid3D.faceCenterZ3D, quadPoly3D, quadPoly3DGrad,
    wrapX3D_sub_one_eq g i hi0, wrapX3D_add_one_eq g i hi1, wrapY3D_sub_one_eq g j hj0,
    wrapY3D_add_one_eq g j hj1, wrapZ3D_sub_one_eq g k hk0, Prod.mk.injEq]
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring

/-! ### 5. Discrete Periodic Conservation and Summation-by-Parts Adjointness -/

private theorem finset_sum_prod {ι α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (s : Finset ι) (f : ι → α) (g : ι → β) :
    ∑ x ∈ s, (f x, g x) = (∑ x ∈ s, f x, ∑ x ∈ s, g x) := by
  induction s using Finset.cons_induction_on with
  | empty => rfl
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-- **Discrete periodic conservation of stress divergence**:
the sum of `(∇ · σ)_{i,j}` over all cells `(i, j)` of a periodic grid vanishes identically. -/
theorem sum_cellStressDiv2D_eq_zero (g : StaggeredRectGrid2D)
    (σl σd : Fin g.m → Fin g.n → (ℝ × ℝ) × (ℝ × ℝ)) :
    ∑ i : Fin g.m, ∑ j : Fin g.n, g.cellStressDiv2D σl σd i j = (0, 0) := by
  have : NeZero g.m := ⟨Nat.ne_of_gt g.hm⟩
  have : NeZero g.n := ⟨Nat.ne_of_gt g.hn⟩
  simp only [StaggeredRectGrid2D.cellStressDiv2D, StaggeredRectGrid2D.wrapX,
    StaggeredRectGrid2D.wrapY, finset_sum_prod, Prod.mk.injEq]
  constructor
  · have hx : ∑ i : Fin g.m, ∑ j : Fin g.n,
        ((σl (wrapIdx ((i : ℤ) + 1) g.m) j).1.1 - (σl i j).1.1) / g.dx = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [sum_periodic_diff g.m (fun i => (σl i j).1.1), zero_mul]
    have hy : ∑ i : Fin g.m, ∑ j : Fin g.n,
        ((σd i (wrapIdx ((j : ℤ) + 1) g.n)).2.1 - (σd i j).2.1) / g.dy = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [sum_periodic_diff g.n (fun j => (σd i j).2.1), zero_mul]
    simp_rw [Finset.sum_add_distrib]
    rw [hx, hy, add_zero]
  · have hx : ∑ i : Fin g.m, ∑ j : Fin g.n,
        ((σl (wrapIdx ((i : ℤ) + 1) g.m) j).1.2 - (σl i j).1.2) / g.dx = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [sum_periodic_diff g.m (fun i => (σl i j).1.2), zero_mul]
    have hy : ∑ i : Fin g.m, ∑ j : Fin g.n,
        ((σd i (wrapIdx ((j : ℤ) + 1) g.n)).2.2 - (σd i j).2.2) / g.dy = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [sum_periodic_diff g.n (fun j => (σd i j).2.2), zero_mul]
    simp_rw [Finset.sum_add_distrib]
    rw [hx, hy, add_zero]

/-- **Discrete periodic conservation of solid mass flux**:
the sum of `(∇ · (φ v_s))_{i,j}` over all cells `(i, j)` of a periodic grid vanishes identically. -/
theorem sum_cellSolidFluxDiv2D_eq_zero (g : StaggeredRectGrid2D)
    (φ : Fin g.m → Fin g.n → ℝ) (vs : Fin g.m → Fin g.n → ℝ × ℝ) :
    ∑ i : Fin g.m, ∑ j : Fin g.n, g.cellSolidFluxDiv2D φ vs i j = 0 := by
  have : NeZero g.m := ⟨Nat.ne_of_gt g.hm⟩
  have : NeZero g.n := ⟨Nat.ne_of_gt g.hn⟩
  simp only [StaggeredRectGrid2D.cellSolidFluxDiv2D, StaggeredRectGrid2D.wrapX,
    StaggeredRectGrid2D.wrapY, Finset.sum_add_distrib]
  have hx : ∑ i : Fin g.m, ∑ j : Fin g.n,
      (g.wallSolidFluxLeft2D φ vs (wrapIdx ((i : ℤ) + 1) g.m) j -
        g.wallSolidFluxLeft2D φ vs i j) / g.dx = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [sum_periodic_diff g.m (fun i => g.wallSolidFluxLeft2D φ vs i j), zero_mul]
  have hy : ∑ i : Fin g.m, ∑ j : Fin g.n,
      (g.wallSolidFluxBottom2D φ vs i (wrapIdx ((j : ℤ) + 1) g.n) -
        g.wallSolidFluxBottom2D φ vs i j) / g.dy = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [sum_periodic_diff g.n (fun j => g.wallSolidFluxBottom2D φ vs i j), zero_mul]
  rw [hx, hy, add_zero]

/-- Cell-to-corner discrete divergence `(∇_c · V)_{i,j}` at corner `c_{i,j}`, obtained by
averaging the four adjacent cell values `V_{i,j}, V_{i-1,j}, V_{i,j-1}, V_{i-1,j-1}`. -/
def StaggeredRectGrid2D.cellCornerDiv2D (g : StaggeredRectGrid2D)
    (V : Fin g.m → Fin g.n → ℝ × ℝ) (i : Fin g.m) (j : Fin g.n) : ℝ :=
  let im1 := g.wrapX ((i : ℤ) - 1)
  let jm1 := g.wrapY ((j : ℤ) - 1)
  ((V i j).1 + (V i jm1).1 - (V im1 j).1 - (V im1 jm1).1) / (2 * g.dx) +
    ((V i j).2 + (V im1 j).2 - (V i jm1).2 - (V im1 jm1).2) / (2 * g.dy)

/-- **Discrete integration by parts (adjointness)**:
on a periodic staggered grid, the area-weighted inner product of `cellPressureGrad2D p` with a
cell-centered vector field `V` equals minus the area-weighted pairing of `p` with the
cell-to-corner divergence `cellCornerDiv2D V`. -/
theorem sum_cellPressureGrad2D_dot_eq_neg_sum_cellCornerDiv2D (g : StaggeredRectGrid2D)
    (p : Fin g.m → Fin g.n → ℝ) (V : Fin g.m → Fin g.n → ℝ × ℝ) :
    ∑ i : Fin g.m, ∑ j : Fin g.n,
        ((g.cellPressureGrad2D p i j).1 * (V i j).1 +
          (g.cellPressureGrad2D p i j).2 * (V i j).2) * (g.dx * g.dy) =
      -(∑ i : Fin g.m, ∑ j : Fin g.n,
        p i j * g.cellCornerDiv2D V i j * (g.dx * g.dy)) := by
  have : NeZero g.m := ⟨Nat.ne_of_gt g.hm⟩
  have : NeZero g.n := ⟨Nat.ne_of_gt g.hn⟩
  have hdx := g.dx_ne_zero
  have hdy := g.dy_ne_zero
  -- Simplify each summand by clearing `dx` and `dy`
  have hlhs_term : ∀ (i : Fin g.m) (j : Fin g.n),
      ((g.cellPressureGrad2D p i j).1 * (V i j).1 +
        (g.cellPressureGrad2D p i j).2 * (V i j).2) * (g.dx * g.dy) =
      (p (wrapIdx ((i : ℤ) + 1) g.m) (wrapIdx ((j : ℤ) + 1) g.n) * (V i j).1 +
       p (wrapIdx ((i : ℤ) + 1) g.m) j * (V i j).1 -
       p i (wrapIdx ((j : ℤ) + 1) g.n) * (V i j).1 -
       p i j * (V i j).1) * (g.dy / 2) +
      (p (wrapIdx ((i : ℤ) + 1) g.m) (wrapIdx ((j : ℤ) + 1) g.n) * (V i j).2 +
       p i (wrapIdx ((j : ℤ) + 1) g.n) * (V i j).2 -
       p (wrapIdx ((i : ℤ) + 1) g.m) j * (V i j).2 -
       p i j * (V i j).2) * (g.dx / 2) := by
    intro i j
    simp only [StaggeredRectGrid2D.cellPressureGrad2D, StaggeredRectGrid2D.wrapX,
      StaggeredRectGrid2D.wrapY]
    field_simp
  have hrhs_term : ∀ (i : Fin g.m) (j : Fin g.n),
      -(p i j * g.cellCornerDiv2D V i j * (g.dx * g.dy)) =
      (p i j * (V (wrapIdx ((i : ℤ) - 1) g.m) (wrapIdx ((j : ℤ) - 1) g.n)).1 +
       p i j * (V (wrapIdx ((i : ℤ) - 1) g.m) j).1 -
       p i j * (V i (wrapIdx ((j : ℤ) - 1) g.n)).1 -
       p i j * (V i j).1) * (g.dy / 2) +
      (p i j * (V (wrapIdx ((i : ℤ) - 1) g.m) (wrapIdx ((j : ℤ) - 1) g.n)).2 +
       p i j * (V i (wrapIdx ((j : ℤ) - 1) g.n)).2 -
       p i j * (V (wrapIdx ((i : ℤ) - 1) g.m) j).2 -
       p i j * (V i j).2) * (g.dx / 2) := by
    intro i j
    simp only [StaggeredRectGrid2D.cellCornerDiv2D, StaggeredRectGrid2D.wrapX,
      StaggeredRectGrid2D.wrapY]
    field_simp
    ring
  conv_rhs => simp only [← Finset.sum_neg_distrib]
  simp only [hlhs_term, hrhs_term, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
  -- Four periodic index shift identities on 2D sums
  have h_pp : ∀ (w : Fin g.m → Fin g.n → ℝ),
      ∑ i : Fin g.m, ∑ j : Fin g.n,
        p (wrapIdx ((i : ℤ) + 1) g.m) (wrapIdx ((j : ℤ) + 1) g.n) * w i j =
      ∑ i : Fin g.m, ∑ j : Fin g.n,
        p i j * w (wrapIdx ((i : ℤ) - 1) g.m) (wrapIdx ((j : ℤ) - 1) g.n) := by
    intro w
    have h1 : ∀ i : Fin g.m,
        ∑ j : Fin g.n, p (wrapIdx ((i : ℤ) + 1) g.m) (wrapIdx ((j : ℤ) + 1) g.n) * w i j =
        ∑ j : Fin g.n, p (wrapIdx ((i : ℤ) + 1) g.m) j * w i (wrapIdx ((j : ℤ) - 1) g.n) := by
      intro i
      simp_rw [mul_comm (p (wrapIdx ((i : ℤ) + 1) g.m) _) _]
      exact sum_periodic_adjoint g.n
        (fun j => w i j) (fun j => p (wrapIdx ((i : ℤ) + 1) g.m) j)
    simp_rw [h1]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [mul_comm (p _ j) _]
    exact sum_periodic_adjoint g.m
      (fun i => w i (wrapIdx ((j : ℤ) - 1) g.n)) (fun i => p i j)
  have h_p0 : ∀ (w : Fin g.m → Fin g.n → ℝ),
      ∑ i : Fin g.m, ∑ j : Fin g.n, p (wrapIdx ((i : ℤ) + 1) g.m) j * w i j =
      ∑ i : Fin g.m, ∑ j : Fin g.n, p i j * w (wrapIdx ((i : ℤ) - 1) g.m) j := by
    intro w
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [mul_comm (p _ j) _]
    exact sum_periodic_adjoint g.m (fun i => w i j) (fun i => p i j)
  have h_0p : ∀ (w : Fin g.m → Fin g.n → ℝ),
      ∑ i : Fin g.m, ∑ j : Fin g.n, p i (wrapIdx ((j : ℤ) + 1) g.n) * w i j =
      ∑ i : Fin g.m, ∑ j : Fin g.n, p i j * w i (wrapIdx ((j : ℤ) - 1) g.n) := by
    intro w
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [mul_comm (p i _) _]
    exact sum_periodic_adjoint g.n (fun j => w i j) (fun j => p i j)
  rw [h_pp (fun i j => (V i j).1), h_p0 (fun i j => (V i j).1), h_0p (fun i j => (V i j).1),
    h_pp (fun i j => (V i j).2), h_0p (fun i j => (V i j).2), h_p0 (fun i j => (V i j).2)]

end

end Papers.arxiv_2206_14379
