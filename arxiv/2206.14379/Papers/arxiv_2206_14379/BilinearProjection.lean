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
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilinear Finite-Element Projection System on Periodic Rectangular Grids

This module formalizes the bilinear (`Q1`) finite-element discretization of the elliptic
pressure-increment equation (Eqs. 37–41) from Section 3.4 of Nicholas J. Derr and
Chris H. Rycroft, *"A projection method for porous media flow"* (`arXiv:2206.14379v1`).
All results are proved under standard Lean axioms.

## Main declarations

- `refBilinearDL`, `refBilinearDR`, `refBilinearUL`, `refBilinearUR`, `refBilinear`:
  reference-cell bilinear shape functions on `[0, 1]²` (Eq. 37).
- `refGradDL`, `refGradDR`, `refGradUL`, `refGradUR`, `refGrad`, `cellGradQ1`:
  reference and physical gradients of the `Q1` shape functions.
- `refBilinear_corner`, `refBilinear_partition_of_unity`, `refGrad_partition_of_zero`:
  Kronecker delta property at corners, partition of unity, and zero-sum gradient identity.
- `globalHatBasis2D`, `globalHatBasis2D_eq_piecewise`, `sum_globalHatBasis2D_eq_one`:
  global periodic nodal hat basis functions on an `m × n` grid (Eq. 38) and their
  piecewise characterization and global partition of unity.
- `elemStiffnessQ1`, `elemLoadQ1`: `4 × 4` element stiffness matrix and `4`-component
  element load vector defined via exact integration over `[0, Δx] × [0, Δy]` (Eq. 41).
- `elemStiffnessQ1_diag`, `elemStiffnessQ1_horiz`, `elemStiffnessQ1_vert`,
  `elemStiffnessQ1_opposite`, `elemLoadQ1_apply`: closed-form rational evaluations of all
  element stiffness and load entries.
- `elemStiffnessQ1_isSymm`, `elemStiffnessQ1_quadForm_eq_sum_sq`, `elemStiffnessQ1_posSemidef`:
  symmetry, edge-difference sum-of-squares decomposition, and positive semidefiniteness of the
  element stiffness matrix.
- `globalStiffnessMatrix2D`, `globalLoadVector2D`: global assembled stiffness matrix and load
  vector on periodic `m × n` corner nodes (Eqs. 40–41).
- `globalStiffnessMatrix2D_isSymm`, `globalStiffnessMatrix2D_posSemidef`,
  `globalStiffnessMatrix2D_mulVec_const`, `sum_globalLoadVector2D_eq_zero`,
  `globalLoadVector2D_eq_neg_cellCornerDiv`: symmetry, positive semidefiniteness, constant-vector
  nullspace, compatibility condition, and exact identification of the load vector with the
  cell-to-corner discrete divergence of `VStar`.

## Source correspondence

- Equations (37)–(38): `refBilinearDL`, `refBilinearDR`, `refBilinearUL`, `refBilinearUR`,
  `globalHatBasis2D`.
- Equations (40)–(41): `elemStiffnessQ1`, `elemLoadQ1`, `globalStiffnessMatrix2D`,
  `globalLoadVector2D`.
-/

public section

namespace Papers.arxiv_2206_14379

/-! ### 1. Reference-Cell Bilinear Shape Functions and Gradients (Eq. 37) -/

/-- Down-left bilinear shape function `φ^{dl}(ξ, η) = (1 - ξ)(1 - η)` on `[0, 1]²` (Eq. 37). -/
def refBilinearDL (ξ η : ℝ) : ℝ := (1 - ξ) * (1 - η)

/-- Down-right bilinear shape function `φ^{dr}(ξ, η) = ξ(1 - η)` on `[0, 1]²` (Eq. 37). -/
def refBilinearDR (ξ η : ℝ) : ℝ := ξ * (1 - η)

/-- Up-left bilinear shape function `φ^{ul}(ξ, η) = (1 - ξ)η` on `[0, 1]²` (Eq. 37). -/
def refBilinearUL (ξ η : ℝ) : ℝ := (1 - ξ) * η

/-- Up-right bilinear shape function `φ^{ur}(ξ, η) = ξ η` on `[0, 1]²` (Eq. 37). -/
def refBilinearUR (ξ η : ℝ) : ℝ := ξ * η

/-- Indexed family of reference bilinear shape functions
(`0 = dl`, `1 = dr`, `2 = ul`, `3 = ur`). -/
def refBilinear : Fin 4 → ℝ → ℝ → ℝ
  | 0 => refBilinearDL
  | 1 => refBilinearDR
  | 2 => refBilinearUL
  | 3 => refBilinearUR

/-- Reference coordinates `(ξ_a, η_a)` of the four unit-square corners
`0 ↦ (0, 0)`, `1 ↦ (1, 0)`, `2 ↦ (0, 1)`, `3 ↦ (1, 1)`. -/
def refCornerCoord : Fin 4 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 1)
  | 3 => (1, 1)

/-- Reference gradient `(∂_ξ φ^{dl}, ∂_η φ^{dl}) = (-(1 - η), -(1 - ξ))`. -/
def refGradDL (ξ η : ℝ) : ℝ × ℝ := (-(1 - η), -(1 - ξ))

/-- Reference gradient `(∂_ξ φ^{dr}, ∂_η φ^{dr}) = (1 - η, -ξ)`. -/
def refGradDR (ξ η : ℝ) : ℝ × ℝ := (1 - η, -ξ)

/-- Reference gradient `(∂_ξ φ^{ul}, ∂_η φ^{ul}) = (-η, 1 - ξ)`. -/
def refGradUL (ξ η : ℝ) : ℝ × ℝ := (-η, 1 - ξ)

/-- Reference gradient `(∂_ξ φ^{ur}, ∂_η φ^{ur}) = (η, ξ)`. -/
def refGradUR (ξ η : ℝ) : ℝ × ℝ := (η, ξ)

/-- Indexed family of reference gradients `(∂_ξ φ_a, ∂_η φ_a)` on `[0, 1]²`. -/
def refGrad : Fin 4 → ℝ → ℝ → ℝ × ℝ
  | 0 => refGradDL
  | 1 => refGradDR
  | 2 => refGradUL
  | 3 => refGradUR

/-- Physical gradient `∇φ_a = (∂_ξ φ_a / Δx, ∂_η φ_a / Δy)` on a cell of width `dx` and
height `dy`. -/
noncomputable def cellGradQ1 (dx dy : ℝ) (a : Fin 4) (ξ η : ℝ) : ℝ × ℝ :=
  ((refGrad a ξ η).1 / dx, (refGrad a ξ η).2 / dy)

/-- **Kronecker delta property**: `φ_a(ξ_b, η_b) = δ_{ab}` at the four corners of `[0, 1]²`. -/
theorem refBilinear_corner (a b : Fin 4) :
    refBilinear a (refCornerCoord b).1 (refCornerCoord b).2 = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [refBilinear, refCornerCoord, refBilinearDL, refBilinearDR, refBilinearUL, refBilinearUR]

/-- **Partition of unity**: `φ^{dl} + φ^{dr} + φ^{ul} + φ^{ur} = 1` identically on `ℝ²`. -/
theorem refBilinear_partition_of_unity (ξ η : ℝ) :
    refBilinearDL ξ η + refBilinearDR ξ η + refBilinearUL ξ η + refBilinearUR ξ η = 1 := by
  simp only [refBilinearDL, refBilinearDR, refBilinearUL, refBilinearUR]
  ring

theorem sum_refBilinear (ξ η : ℝ) : ∑ a : Fin 4, refBilinear a ξ η = 1 := by
  simp only [Fin.sum_univ_four, refBilinear]
  exact refBilinear_partition_of_unity ξ η

/-- **Zero-sum gradient identity**: `∇φ^{dl} + ∇φ^{dr} + ∇φ^{ul} + ∇φ^{ur} = (0, 0)`. -/
theorem refGrad_partition_of_zero (ξ η : ℝ) :
    ((refGradDL ξ η).1 + (refGradDR ξ η).1 + (refGradUL ξ η).1 + (refGradUR ξ η).1,
     (refGradDL ξ η).2 + (refGradDR ξ η).2 + (refGradUL ξ η).2 + (refGradUR ξ η).2) = (0, 0) := by
  simp only [refGradDL, refGradDR, refGradUL, refGradUR, Prod.mk.injEq]
  constructor <;> ring

theorem sum_refGrad (ξ η : ℝ) :
    (∑ a : Fin 4, (refGrad a ξ η).1, ∑ a : Fin 4, (refGrad a ξ η).2) = (0, 0) := by
  simp only [Fin.sum_univ_four, refGrad]
  exact refGrad_partition_of_zero ξ η

/-! ### 2. Global Periodic Nodal Hat Basis (Eq. 38) -/

/-- Periodic corner index wrapper into `Fin N`. -/
def wrapNode (k : ℤ) (N : ℕ) [NeZero N] : Fin N :=
  ⟨(k % (N : ℤ)).toNat, by
    have hN : (0 : ℤ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hmod_nonneg : 0 ≤ k % (N : ℤ) := Int.emod_nonneg k (ne_of_gt hN)
    have hmod_lt : k % (N : ℤ) < N := Int.emod_lt_of_pos k hN
    omega⟩

theorem wrapNode_fin {N : ℕ} [NeZero N] (i : Fin N) : wrapNode (i : ℤ) N = i := by
  ext
  simp only [wrapNode]
  have hi : (i : ℤ) % (N : ℤ) = (i : ℤ) :=
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast i.isLt)
  rw [hi, Int.toNat_natCast]

theorem wrapNode_add_int (k d : ℤ) (N : ℕ) [NeZero N] :
    wrapNode (k + d) N = wrapNode ((wrapNode k N : ℤ) + d) N := by
  ext
  have hN : (0 : ℤ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h0 : 0 ≤ k % (N : ℤ) := Int.emod_nonneg k (ne_of_gt hN)
  simp only [wrapNode, Int.toNat_of_nonneg h0, Int.add_emod, Int.emod_emod]

theorem wrapNode_add_one_eq_iff {N : ℕ} [NeZero N] (c i : Fin N) :
    wrapNode ((c : ℤ) + 1) N = i ↔ c = wrapNode ((i : ℤ) - 1) N := by
  constructor
  · rintro rfl
    rw [sub_eq_add_neg, ← wrapNode_add_int]
    have h : (c : ℤ) + 1 + -1 = (c : ℤ) := by ring
    rw [h, wrapNode_fin]
  · rintro rfl
    rw [← wrapNode_add_int, sub_add_cancel, wrapNode_fin]

theorem wrapNode_sub_one_ne_self {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : Fin N) :
    wrapNode ((i : ℤ) - 1) N ≠ i := by
  intro h
  have h2 : (wrapNode ((i : ℤ) - 1) N : ℤ) = (i : ℤ) := congrArg (fun x : Fin N => (x : ℤ)) h
  simp only [wrapNode] at h2
  have hNpos : (0 : ℤ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h0 : 0 ≤ ((i : ℤ) - 1) % (N : ℤ) := Int.emod_nonneg _ (ne_of_gt hNpos)
  rw [Int.toNat_of_nonneg h0] at h2
  have hlt : (i : ℤ) < N := by exact_mod_cast i.isLt
  have hge : (0 : ℤ) ≤ i := Nat.cast_nonneg _
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hN
  by_cases hi0 : (i : ℤ) = 0
  · rw [hi0, zero_sub] at h2
    have hmod : (-1 : ℤ) % (N : ℤ) = (N : ℤ) - 1 := by
      have : (-1 : ℤ) = (N : ℤ) * (-1) + ((N : ℤ) - 1) := by ring
      rw [this, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod] at h2
    omega
  · have hmod : ((i : ℤ) - 1) % (N : ℤ) = (i : ℤ) - 1 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod] at h2
    omega

/-- Global periodic corner node `(i', j')` corresponding to local corner `a : Fin 4` of
cell `(ci, cj)`. -/
def cellCornerNode (m n : ℕ) [NeZero m] [NeZero n] (ci : Fin m) (cj : Fin n) :
    Fin 4 → Fin m × Fin n
  | 0 => (ci, cj)
  | 1 => (wrapNode ((ci : ℤ) + 1) m, cj)
  | 2 => (ci, wrapNode ((cj : ℤ) + 1) n)
  | 3 => (wrapNode ((ci : ℤ) + 1) m, wrapNode ((cj : ℤ) + 1) n)

/-- Half-open cell membership `(x, y) ∈ [a_x + ci Δx, a_x + (ci + 1) Δx) ×
[a_y + cj Δy, a_y + (cj + 1) Δy)`. -/
def inCell2D (a_x a_y dx dy : ℝ) (ci cj : ℕ) (x y : ℝ) : Prop :=
  a_x + ci * dx ≤ x ∧ x < a_x + (ci + 1) * dx ∧
  a_y + cj * dy ≤ y ∧ y < a_y + (cj + 1) * dy

section
attribute [local instance] Classical.propDecidable

/-- Global periodic bilinear hat basis function `φ_{i,j}(x, y)` on an `m × n` grid (Eq. 38). -/
noncomputable def globalHatBasis2D (a_x a_y dx dy : ℝ) (m n : ℕ) [NeZero m] [NeZero n]
    (i : Fin m) (j : Fin n) (x y : ℝ) : ℝ :=
  ∑ ci : Fin m, ∑ cj : Fin n,
    if inCell2D a_x a_y dx dy ci cj x y then
      ∑ a : Fin 4,
        if cellCornerNode m n ci cj a = (i, j) then
          refBilinear a ((x - (a_x + ci * dx)) / dx) ((y - (a_y + cj * dy)) / dy)
        else 0
    else 0

theorem inCell2D_unique {a_x a_y dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {ci₁ ci₂ cj₁ cj₂ : ℕ} {x y : ℝ}
    (h1 : inCell2D a_x a_y dx dy ci₁ cj₁ x y) (h2 : inCell2D a_x a_y dx dy ci₂ cj₂ x y) :
    ci₁ = ci₂ ∧ cj₁ = cj₂ := by
  rcases h1 with ⟨hx1l, hx1u, hy1l, hy1u⟩
  rcases h2 with ⟨hx2l, hx2u, hy2l, hy2u⟩
  have hci : ci₁ = ci₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (ci₁ + 1 : ℝ) ≤ ci₂ := by exact_mod_cast Nat.succ_le_of_lt hlt
      have : a_x + (ci₁ + 1) * dx ≤ a_x + ci₂ * dx := by nlinarith
      linarith
    · have hle : (ci₂ + 1 : ℝ) ≤ ci₁ := by exact_mod_cast Nat.succ_le_of_lt hgt
      have : a_x + (ci₂ + 1) * dx ≤ a_x + ci₁ * dx := by nlinarith
      linarith
  have hcj : cj₁ = cj₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (cj₁ + 1 : ℝ) ≤ cj₂ := by exact_mod_cast Nat.succ_le_of_lt hlt
      have : a_y + (cj₁ + 1) * dy ≤ a_y + cj₂ * dy := by nlinarith
      linarith
    · have hle : (cj₂ + 1 : ℝ) ≤ cj₁ := by exact_mod_cast Nat.succ_le_of_lt hgt
      have : a_y + (cj₂ + 1) * dy ≤ a_y + cj₁ * dy := by nlinarith
      linarith
  exact ⟨hci, hcj⟩

/-- **Piecewise formula for the global hat basis (Eq. 38)**: when `2 ≤ m` and `2 ≤ n`,
`globalHatBasis2D` reduces to the exact four-cell piecewise definition on `Ω_{i,j}`,
`Ω_{i-1,j}`, `Ω_{i,j-1}`, `Ω_{i-1,j-1}`, and `0` elsewhere. -/
theorem globalHatBasis2D_eq_piecewise {a_x a_y dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {m n : ℕ} [NeZero m] [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (i : Fin m) (j : Fin n) (x y : ℝ) :
    let im1 := wrapNode ((i : ℤ) - 1) m
    let jm1 := wrapNode ((j : ℤ) - 1) n
    globalHatBasis2D a_x a_y dx dy m n i j x y =
      if inCell2D a_x a_y dx dy i j x y then
        refBilinearDL ((x - (a_x + i * dx)) / dx) ((y - (a_y + j * dy)) / dy)
      else if inCell2D a_x a_y dx dy im1 j x y then
        refBilinearDR ((x - (a_x + im1 * dx)) / dx) ((y - (a_y + j * dy)) / dy)
      else if inCell2D a_x a_y dx dy i jm1 x y then
        refBilinearUL ((x - (a_x + i * dx)) / dx) ((y - (a_y + jm1 * dy)) / dy)
      else if inCell2D a_x a_y dx dy im1 jm1 x y then
        refBilinearUR ((x - (a_x + im1 * dx)) / dx) ((y - (a_y + jm1 * dy)) / dy)
      else 0 := by
  intro im1 jm1
  have him_ne : im1 ≠ i := wrapNode_sub_one_ne_self hm i
  have hjm_ne : jm1 ≠ j := wrapNode_sub_one_ne_self hn j
  have hinner : ∀ (ci : Fin m) (cj : Fin n) (ξ η : ℝ),
      (∑ a : Fin 4, if cellCornerNode m n ci cj a = (i, j) then refBilinear a ξ η else 0) =
      if ci = i ∧ cj = j then refBilinearDL ξ η
      else if ci = im1 ∧ cj = j then refBilinearDR ξ η
      else if ci = i ∧ cj = jm1 then refBilinearUL ξ η
      else if ci = im1 ∧ cj = jm1 then refBilinearUR ξ η
      else 0 := by
    intro ci cj ξ η
    simp only [Fin.sum_univ_four, cellCornerNode, refBilinear, Prod.mk.injEq,
      wrapNode_add_one_eq_iff]
    by_cases hci : ci = i <;> by_cases hcj : cj = j <;>
      by_cases hcim : ci = im1 <;> by_cases hcjm : cj = jm1 <;>
      simp_all [im1, jm1]
  classical
  simp only [globalHatBasis2D]
  by_cases h00 : inCell2D a_x a_y dx dy i j x y
  · rw [ite_eq_left h00, Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp [h00, hinner]
    · intro cj _ hcj
      rw [ite_eq_right (fun h => hcj (Fin.ext (inCell2D_unique hdx hdy h00 h).2.symm))]
    · intro h; exact absurd (Finset.mem_univ j) h
    · intro ci _ hci
      refine Finset.sum_eq_zero fun cj _ => ?_
      rw [ite_eq_right (fun h => hci (Fin.ext (inCell2D_unique hdx hdy h00 h).1.symm))]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [ite_eq_right h00]
    by_cases h10 : inCell2D a_x a_y dx dy im1 j x y
    · rw [ite_eq_left h10, Finset.sum_eq_single im1, Finset.sum_eq_single j]
      · simp [h10, hinner, him_ne]
      · intro cj _ hcj
        rw [ite_eq_right (fun h => hcj (Fin.ext (inCell2D_unique hdx hdy h10 h).2.symm))]
      · intro h; exact absurd (Finset.mem_univ j) h
      · intro ci _ hci
        refine Finset.sum_eq_zero fun cj _ => ?_
        rw [ite_eq_right (fun h => hci (Fin.ext (inCell2D_unique hdx hdy h10 h).1.symm))]
      · intro h; exact absurd (Finset.mem_univ im1) h
    · rw [ite_eq_right h10]
      by_cases h01 : inCell2D a_x a_y dx dy i jm1 x y
      · rw [ite_eq_left h01, Finset.sum_eq_single i, Finset.sum_eq_single jm1]
        · simp [h01, hinner, hjm_ne]
        · intro cj _ hcj
          rw [ite_eq_right (fun h => hcj (Fin.ext (inCell2D_unique hdx hdy h01 h).2.symm))]
        · intro h; exact absurd (Finset.mem_univ jm1) h
        · intro ci _ hci
          refine Finset.sum_eq_zero fun cj _ => ?_
          rw [ite_eq_right (fun h => hci (Fin.ext (inCell2D_unique hdx hdy h01 h).1.symm))]
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [ite_eq_right h01]
        by_cases h11 : inCell2D a_x a_y dx dy im1 jm1 x y
        · rw [ite_eq_left h11, Finset.sum_eq_single im1, Finset.sum_eq_single jm1]
          · simp [h11, hinner, him_ne, hjm_ne]
          · intro cj _ hcj
            rw [ite_eq_right (fun h => hcj (Fin.ext (inCell2D_unique hdx hdy h11 h).2.symm))]
          · intro h; exact absurd (Finset.mem_univ jm1) h
          · intro ci _ hci
            refine Finset.sum_eq_zero fun cj _ => ?_
            rw [ite_eq_right (fun h => hci (Fin.ext (inCell2D_unique hdx hdy h11 h).1.symm))]
          · intro h; exact absurd (Finset.mem_univ im1) h
        · rw [ite_eq_right h11]
          refine Finset.sum_eq_zero fun ci _ => Finset.sum_eq_zero fun cj _ => ?_
          split_ifs with hcell
          · rw [hinner]
            split_ifs with h1 h2 h3 h4
            · exact absurd (h1.1 ▸ h1.2 ▸ hcell) h00
            · exact absurd (h2.1 ▸ h2.2 ▸ hcell) h10
            · exact absurd (h3.1 ▸ h3.2 ▸ hcell) h01
            · exact absurd (h4.1 ▸ h4.2 ▸ hcell) h11
            · rfl
          · rfl

end

/-- **Global partition of unity**: for any point `(x, y)` in the periodic domain
`[a_x, a_x + m Δx) × [a_y, a_y + n Δy)`, the nodal hat functions sum to `1`. -/
theorem sum_globalHatBasis2D_eq_one {a_x a_y dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {m n : ℕ} [NeZero m] [NeZero n] {x y : ℝ}
    (hx0 : a_x ≤ x) (hx1 : x < a_x + m * dx) (hy0 : a_y ≤ y) (hy1 : y < a_y + n * dy) :
    ∑ i : Fin m, ∑ j : Fin n, globalHatBasis2D a_x a_y dx dy m n i j x y = 1 := by
  classical
  have hci_ex : ∃ ci : Fin m, a_x + ci * dx ≤ x ∧ x < a_x + (ci + 1) * dx := by
    let k := Nat.floor ((x - a_x) / dx)
    have hk_nonneg : 0 ≤ (x - a_x) / dx := div_nonneg (sub_nonneg.mpr hx0) (le_of_lt hdx)
    have hk_lt : k < m := by
      rw [Nat.floor_lt hk_nonneg, div_lt_iff₀ hdx]
      linarith
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · have hk_le : (k : ℝ) ≤ (x - a_x) / dx := Nat.floor_le hk_nonneg
      rw [le_div_iff₀ hdx] at hk_le
      linarith
    · have hlt_k : (x - a_x) / dx < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hdx] at hlt_k
      linarith
  have hcj_ex : ∃ cj : Fin n, a_y + cj * dy ≤ y ∧ y < a_y + (cj + 1) * dy := by
    let k := Nat.floor ((y - a_y) / dy)
    have hk_nonneg : 0 ≤ (y - a_y) / dy := div_nonneg (sub_nonneg.mpr hy0) (le_of_lt hdy)
    have hk_lt : k < n := by
      rw [Nat.floor_lt hk_nonneg, div_lt_iff₀ hdy]
      linarith
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · have hk_le : (k : ℝ) ≤ (y - a_y) / dy := Nat.floor_le hk_nonneg
      rw [le_div_iff₀ hdy] at hk_le
      linarith
    · have hlt_k : (y - a_y) / dy < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hdy] at hlt_k
      linarith
  rcases hci_ex with ⟨ci₀, hxi0, hxi1⟩
  rcases hcj_ex with ⟨cj₀, hyj0, hyj1⟩
  have hcell₀ : inCell2D a_x a_y dx dy ci₀ cj₀ x y := ⟨hxi0, hxi1, hyj0, hyj1⟩
  simp only [globalHatBasis2D]
  have hnode : ∀ (i : Fin m) (j : Fin n),
      (∑ ci : Fin m, ∑ cj : Fin n,
        if inCell2D a_x a_y dx dy ci cj x y then
          ∑ a : Fin 4,
            if cellCornerNode m n ci cj a = (i, j) then
              refBilinear a ((x - (a_x + ci * dx)) / dx) ((y - (a_y + cj * dy)) / dy)
            else 0
        else 0) =
      ∑ a : Fin 4,
        if cellCornerNode m n ci₀ cj₀ a = (i, j) then
          refBilinear a ((x - (a_x + ci₀ * dx)) / dx) ((y - (a_y + cj₀ * dy)) / dy)
        else 0 := by
    intro i j
    rw [Finset.sum_eq_single ci₀, Finset.sum_eq_single cj₀, ite_eq_left hcell₀]
    · intro cj _ hcj
      rw [ite_eq_right (fun h => hcj (Fin.ext (inCell2D_unique hdx hdy hcell₀ h).2.symm))]
    · intro h; exact absurd (Finset.mem_univ cj₀) h
    · intro ci _ hci
      refine Finset.sum_eq_zero fun cj _ => ?_
      rw [ite_eq_right (fun h => hci (Fin.ext (inCell2D_unique hdx hdy hcell₀ h).1.symm))]
    · intro h; exact absurd (Finset.mem_univ ci₀) h
  simp_rw [hnode]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  have hcollapse : ∀ a : Fin 4,
      (∑ j : Fin n, ∑ i : Fin m,
        if cellCornerNode m n ci₀ cj₀ a = (i, j) then
          refBilinear a ((x - (a_x + ci₀ * dx)) / dx) ((y - (a_y + cj₀ * dy)) / dy)
        else 0) =
      refBilinear a ((x - (a_x + ci₀ * dx)) / dx) ((y - (a_y + cj₀ * dy)) / dy) := by
    intro a
    rw [Finset.sum_eq_single (cellCornerNode m n ci₀ cj₀ a).2,
      Finset.sum_eq_single (cellCornerNode m n ci₀ cj₀ a).1]
    · simp
    · intro i _ hi; rw [ite_eq_right (fun h => hi (congrArg Prod.fst h).symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right (fun h => hj (congrArg Prod.snd h).symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact (Finset.sum_congr rfl fun a _ => hcollapse a).trans (sum_refBilinear _ _)

/-! ### 3. Element Stiffness Matrix and Element Load Vector on `[0, Δx] × [0, Δy]` (Eq. 41) -/

/-- `4 × 4` `Q1` element stiffness matrix
`K^{elem}_{ab} = ∫_0^1 ∫_0^1 Δt ν̄ (∇φ_a · ∇φ_b) Δx Δy dξ dη` (Eq. 41). -/
noncomputable def elemStiffnessQ1 (dt dx dy nuBar : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    ∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1,
      dt * nuBar *
        ((cellGradQ1 dx dy a ξ η).1 * (cellGradQ1 dx dy b ξ η).1 +
         (cellGradQ1 dx dy a ξ η).2 * (cellGradQ1 dx dy b ξ η).2) * (dx * dy)

/-- `4`-component `Q1` element load vector `b^{elem}_a = ∫_0^1 ∫_0^1 (V* · ∇φ_a) Δx Δy dξ dη`
(Eq. 41). -/
noncomputable def elemLoadQ1 (dx dy : ℝ) (VStar : ℝ × ℝ) : Fin 4 → ℝ :=
  fun a =>
    ∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1,
      (VStar.1 * (cellGradQ1 dx dy a ξ η).1 +
       VStar.2 * (cellGradQ1 dx dy a ξ η).2) * (dx * dy)

section UnitIntegrals

private lemma integral_one_unit : (∫ _x in (0 : ℝ)..1, (1 : ℝ)) = 1 := by
  simp

private lemma integral_id_unit : (∫ x in (0 : ℝ)..1, x) = 1 / 2 := by
  rw [integral_id]
  norm_num

private lemma integral_one_sub_unit : (∫ x in (0 : ℝ)..1, (1 - x)) = 1 / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable continuous_id' 0 1),
    integral_one_unit, integral_id_unit]
  norm_num

private lemma integral_sq_unit : (∫ x in (0 : ℝ)..1, x ^ 2) = 1 / 3 := by
  rw [integral_pow]
  norm_num

private lemma integral_one_sub_sq_unit : (∫ x in (0 : ℝ)..1, (1 - x) ^ 2) = 1 / 3 := by
  have h : (fun x : ℝ => (1 - x) ^ 2) = fun x => 1 - 2 * x + x ^ 2 := by
    ext x; ring
  rw [h,
    intervalIntegral.integral_add
      (intervalIntegrable_const.sub
        (Continuous.intervalIntegrable (by continuity : Continuous fun x : ℝ => 2 * x) 0 1))
      (Continuous.intervalIntegrable (by continuity : Continuous fun x : ℝ => x ^ 2) 0 1),
    intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by continuity : Continuous fun x : ℝ => 2 * x) 0 1),
    intervalIntegral.integral_const_mul,
    integral_one_unit, integral_id_unit, integral_sq_unit]
  norm_num

private lemma integral_id_mul_one_sub_unit : (∫ x in (0 : ℝ)..1, x * (1 - x)) = 1 / 6 := by
  have h : (fun x : ℝ => x * (1 - x)) = fun x => x - x ^ 2 := by
    ext x; ring
  rw [h,
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable continuous_id' 0 1)
      (Continuous.intervalIntegrable (by continuity : Continuous fun x : ℝ => x ^ 2) 0 1),
    integral_id_unit, integral_sq_unit]
  norm_num

private lemma integral_one_sub_mul_id_unit : (∫ x in (0 : ℝ)..1, (1 - x) * x) = 1 / 6 := by
  have h : (fun x : ℝ => (1 - x) * x) = fun x => x * (1 - x) := by
    ext x; ring
  rw [h, integral_id_mul_one_sub_unit]

private lemma integral_unit_square_sep (c₁ c₂ : ℝ) (f₁ g₁ f₂ g₂ : ℝ → ℝ)
    (hf₁ : Continuous f₁) (hg₁ : Continuous g₁) (hf₂ : Continuous f₂) (hg₂ : Continuous g₂) :
    (∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1, c₁ * (f₁ ξ * g₁ η) + c₂ * (f₂ ξ * g₂ η)) =
      c₁ * ((∫ ξ in (0 : ℝ)..1, f₁ ξ) * (∫ η in (0 : ℝ)..1, g₁ η)) +
      c₂ * ((∫ ξ in (0 : ℝ)..1, f₂ ξ) * (∫ η in (0 : ℝ)..1, g₂ η)) := by
  have h_inner : ∀ ξ : ℝ,
      (∫ η in (0 : ℝ)..1, c₁ * (f₁ ξ * g₁ η) + c₂ * (f₂ ξ * g₂ η)) =
        (c₁ * (∫ η in (0 : ℝ)..1, g₁ η)) * f₁ ξ +
        (c₂ * (∫ η in (0 : ℝ)..1, g₂ η)) * f₂ ξ := by
    intro ξ
    have hrew : (fun η => c₁ * (f₁ ξ * g₁ η) + c₂ * (f₂ ξ * g₂ η)) =
        fun η => (c₁ * f₁ ξ) * g₁ η + (c₂ * f₂ ξ) * g₂ η := by
      ext η; ring
    rw [hrew,
      intervalIntegral.integral_add
        ((hg₁.const_mul _).intervalIntegrable 0 1)
        ((hg₂.const_mul _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  simp_rw [h_inner]
  rw [intervalIntegral.integral_add
      ((hf₁.const_mul _).intervalIntegrable 0 1)
      ((hf₂.const_mul _).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

end UnitIntegrals

/-- **Closed-form diagonal entries of `elemStiffnessQ1`**:
`K^{elem}_{aa} = (Δt ν̄ / 3) (Δy / Δx + Δx / Δy)` for `a ∈ {0, 1, 2, 3}`. -/
theorem elemStiffnessQ1_diag (dt dx dy nuBar : ℝ) (hdx : dx ≠ 0) (hdy : dy ≠ 0) (a : Fin 4) :
    elemStiffnessQ1 dt dx dy nuBar a a = (dt * nuBar / 3) * (dy / dx + dx / dy) := by
  fin_cases a
  · simp only [elemStiffnessQ1, Matrix.of_apply, cellGradQ1, refGrad, refGradDL]
    have h : ∀ ξ η : ℝ,
        dt * nuBar * (-(1 - η) / dx * (-(1 - η) / dx) + -(1 - ξ) / dy * (-(1 - ξ) / dy)) *
          (dx * dy) =
        (dt * nuBar * (dy / dx)) * (1 * (1 - η) ^ 2) +
        (dt * nuBar * (dx / dy)) * ((1 - ξ) ^ 2 * 1) := by
      intro ξ η; field_simp
    simp_rw [h]
    rw [integral_unit_square_sep _ _ _ _ _ _ continuous_const (by continuity) (by continuity)
        continuous_const,
      integral_one_unit, integral_one_sub_sq_unit]
    ring
  · simp only [elemStiffnessQ1, Matrix.of_apply, cellGradQ1, refGrad, refGradDR]
    have h : ∀ ξ η : ℝ,
        dt * nuBar * ((1 - η) / dx * ((1 - η) / dx) + -ξ / dy * (-ξ / dy)) * (dx * dy) =
        (dt * nuBar * (dy / dx)) * (1 * (1 - η) ^ 2) +
        (dt * nuBar * (dx / dy)) * (ξ ^ 2 * 1) := by
      intro ξ η; field_simp
    simp_rw [h]
    rw [integral_unit_square_sep _ _ _ _ _ _ continuous_const (by continuity) (by continuity)
        continuous_const,
      integral_one_unit, integral_one_sub_sq_unit, integral_sq_unit]
    ring
  · simp only [elemStiffnessQ1, Matrix.of_apply, cellGradQ1, refGrad, refGradUL]
    have h : ∀ ξ η : ℝ,
        dt * nuBar * (-η / dx * (-η / dx) + (1 - ξ) / dy * ((1 - ξ) / dy)) * (dx * dy) =
        (dt * nuBar * (dy / dx)) * (1 * η ^ 2) +
        (dt * nuBar * (dx / dy)) * ((1 - ξ) ^ 2 * 1) := by
      intro ξ η; field_simp
    simp_rw [h]
    rw [integral_unit_square_sep _ _ _ _ _ _ continuous_const (by continuity) (by continuity)
        continuous_const,
      integral_one_unit, integral_sq_unit, integral_one_sub_sq_unit]
    ring
  · simp only [elemStiffnessQ1, Matrix.of_apply, cellGradQ1, refGrad, refGradUR]
    have h : ∀ ξ η : ℝ,
        dt * nuBar * (η / dx * (η / dx) + ξ / dy * (ξ / dy)) * (dx * dy) =
        (dt * nuBar * (dy / dx)) * (1 * η ^ 2) +
        (dt * nuBar * (dx / dy)) * (ξ ^ 2 * 1) := by
      intro ξ η; field_simp
    simp_rw [h]
    rw [integral_unit_square_sep _ _ _ _ _ _ continuous_const (by continuity) (by continuity)
        continuous_const,
      integral_one_unit, integral_sq_unit]
    ring

/-- **Closed-form horizontal-edge entries of `elemStiffnessQ1`** (`(0, 1)`, `(1, 0)`, `(2, 3)`,
`(3, 2)`): `K^{elem}_{ab} = (Δt ν̄ / 6) (-2 Δy / Δx + Δx / Δy)`. -/
theorem elemStiffnessQ1_horiz (dt dx dy nuBar : ℝ) (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    {a b : Fin 4} (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) :
    elemStiffnessQ1 dt dx dy nuBar a b = (dt * nuBar / 6) * (-2 * (dy / dx) + dx / dy) := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [elemStiffnessQ1, Matrix.of_apply, cellGradQ1, refGrad, refGradDL, refGradDR]
    have h : ∀ ξ η : ℝ,
        dt * nuBar * (-(1 - η) / dx * ((1 - η) / dx) + -(1 - ξ) / dy * (-ξ / dy)) * (dx * dy) =
        -(dt * nuBar * (dy / dx)) * (1 * (1 - η) ^ 2) +
        (dt * nuBar * (dx / dy)) * (((1 - ξ) * ξ) * 1) := by
      intro ξ η; field_simp
    simp_rw [h]
    rw [integral_unit_square_sep _ _ _ _ _ _ continuous_const (by continuity) (by continuity)
        continuous_const,
      integral_one_unit, integral_one_sub_sq_unit, integral_one_sub_mul_id_unit]
    ring
  · simp only [elemStiffnessQ1, Matrix.of_apply, cellGradQ1, refGrad, refGradDL, refGradDR]
    have h : ∀ ξ η : ℝ,
        dt * nuBar * ((1 - η) / dx * (-(1 - η) / dx) + -ξ / dy * (-(1 - ξ) / dy)) * (dx * dy) =
        -(dt * nuBar * (dy / dx)) * (1 * (1 - η) ^ 2) +
        (dt * nuBar * (dx / dy)) * ((ξ * (1 - ξ)) * 1) := by
      intro ξ η; field_simp
    simp_rw [h]
    rw [integral_unit_square_sep _ _ _ _ _ _ continuous_const (by continuity) (by continuity)
        continuous_const,
      integral_one_unit, integral_one_sub_sq_unit, integral_id_mul_one_sub_unit]
    ring
  · simp only [elemStiffnessQ1, Matrix.of_apply, cellGradQ1, refGrad, refGradUL, refGradUR]
    have h : ∀ ξ η : ℝ,
        dt * nuBar * (-η / dx * (η / dx) + (1 - ξ) / dy * (ξ / dy)) * (dx * dy) =
        -(dt * nuBar * (dy / dx)) * (1 * η ^ 2) +
        (dt * nuBar * (dx / dy)) * (((1 - ξ) * ξ) * 1) := by
      intro ξ η; field_simp
    simp_rw [h]
    rw [integral_unit_square_sep _ _ _ _ _ _ continuous_const (by continuity) (by continuity)
        continuous_const,
      integral_one_unit, integral_sq_unit, integral_one_sub_mul_id_unit]
    ring
  · simp only [elemStiffnessQ1, Matrix.of_apply, cellGradQ1, refGrad, refGradUL, refGradUR]
    have h : ∀ ξ η : ℝ,
        dt * nuBar * (η / dx * (-η / dx) + ξ / dy * ((1 - ξ) / dy)) * (dx * dy) =
        -(dt * nuBar * (dy / dx)) * (1 * η ^ 2) +
        (dt * nuBar * (dx / dy)) * ((ξ * (1 - ξ)) * 1) := by
      intro ξ η; field_simp
    simp_rw [h]
    rw [integral_unit_square_sep _ _ _ _ _ _ continuous_const (by continuity) (by continuity)
        continuous_const,
      integral_one_unit, integral_sq_unit, integral_id_mul_one_sub_unit]
    ring

/-- **Closed-form vertical-edge entries of `elemStiffnessQ1`** (`(0, 2)`, `(2, 0)`, `(1, 3)`,
`(3, 1)`): `K^{elem}_{ab} = (Δt ν̄ / 6) (Δy / Δx - 2 Δx / Δy)`. -/
theorem elemStiffnessQ1_vert (dt dx dy nuBar : ℝ) (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    {a b : Fin 4} (hab : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) :
    elemStiffnessQ1 dt dx dy nuBar a b = (dt * nuBar / 6) * (dy / dx - 2 * (dx / dy)) := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [elemStiffnessQ1, Matrix.of_apply, cellGradQ1, refGrad, refGradDL, refGradUL]
    have h : ∀ ξ η : ℝ,
        dt * nuBar * (-(1 - η) / dx * (-η / dx) + -(1 - ξ) / dy * ((1 - ξ) / dy)) * (dx * dy) =
        (dt * nuBar * (dy / dx)) * (1 * ((1 - η) * η)) +
        -(dt * nuBar * (dx / dy)) * ((1 - ξ) ^ 2 * 1) := by
      intro ξ η; field_simp
    simp_rw [h]
    rw [integral_unit_square_sep _ _ _ _ _ _ continuous_const (by continuity) (by continuity)
        continuous_const,
      integral_one_unit, integral_one_sub_mul_id_unit, integral_one_sub_sq_unit]
    ring
  · simp only [elemStiffnessQ1, Matrix.of_apply, cellGradQ1, refGrad, refGradDL, refGradUL]
    have h : ∀ ξ η : ℝ,
        dt * nuBar * (-η / dx * (-(1 - η) / dx) + (1 - ξ) / dy * (-(1 - ξ) / dy)) * (dx * dy) =
        (dt * nuBar * (dy / dx)) * (1 * (η * (1 - η))) +
        -(dt * nuBar * (dx / dy)) * ((1 - ξ) ^ 2 * 1) := by
      intro ξ η; field_simp
    simp_rw [h]
    rw [integral_unit_square_sep _ _ _ _ _ _ continuous_const (by continuity) (by continuity)
        continuous_const,
      integral_one_unit, integral_id_mul_one_sub_unit, integral_one_sub_sq_unit]
    ring
  · simp only [elemStiffnessQ1, Matrix.of_apply, cellGradQ1, refGrad, refGradDR, refGradUR]
    have h : ∀ ξ η : ℝ,
        dt * nuBar * ((1 - η) / dx * (η / dx) + -ξ / dy * (ξ / dy)) * (dx * dy) =
        (dt * nuBar * (dy / dx)) * (1 * ((1 - η) * η)) +
        -(dt * nuBar * (dx / dy)) * (ξ ^ 2 * 1) := by
      intro ξ η; field_simp
    simp_rw [h]
    rw [integral_unit_square_sep _ _ _ _ _ _ continuous_const (by continuity) (by continuity)
        continuous_const,
      integral_one_unit, integral_one_sub_mul_id_unit, integral_sq_unit]
    ring
  · simp only [elemStiffnessQ1, Matrix.of_apply, cellGradQ1, refGrad, refGradDR, refGradUR]
    have h : ∀ ξ η : ℝ,
        dt * nuBar * (η / dx * ((1 - η) / dx) + ξ / dy * (-ξ / dy)) * (dx * dy) =
        (dt * nuBar * (dy / dx)) * (1 * (η * (1 - η))) +
        -(dt * nuBar * (dx / dy)) * (ξ ^ 2 * 1) := by
      intro ξ η; field_simp
    simp_rw [h]
    rw [integral_unit_square_sep _ _ _ _ _ _ continuous_const (by continuity) (by continuity)
        continuous_const,
      integral_one_unit, integral_id_mul_one_sub_unit, integral_sq_unit]
    ring

/-- **Closed-form opposite-corner entries of `elemStiffnessQ1`** (`(0, 3)`, `(3, 0)`, `(1, 2)`,
`(2, 1)`): `K^{elem}_{ab} = -(Δt ν̄ / 6) (Δy / Δx + Δx / Δy)`. -/
theorem elemStiffnessQ1_opposite (dt dx dy nuBar : ℝ) (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    {a b : Fin 4} (hab : (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) :
    elemStiffnessQ1 dt dx dy nuBar a b = -(dt * nuBar / 6) * (dy / dx + dx / dy) := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [elemStiffnessQ1, Matrix.of_apply, cellGradQ1, refGrad, refGradDL, refGradUR]
    have h : ∀ ξ η : ℝ,
        dt * nuBar * (-(1 - η) / dx * (η / dx) + -(1 - ξ) / dy * (ξ / dy)) * (dx * dy) =
        -(dt * nuBar * (dy / dx)) * (1 * ((1 - η) * η)) +
        -(dt * nuBar * (dx / dy)) * (((1 - ξ) * ξ) * 1) := by
      intro ξ η; field_simp
    simp_rw [h]
    rw [integral_unit_square_sep _ _ _ _ _ _ continuous_const (by continuity) (by continuity)
        continuous_const,
      integral_one_unit, integral_one_sub_mul_id_unit]
    ring
  · simp only [elemStiffnessQ1, Matrix.of_apply, cellGradQ1, refGrad, refGradDL, refGradUR]
    have h : ∀ ξ η : ℝ,
        dt * nuBar * (η / dx * (-(1 - η) / dx) + ξ / dy * (-(1 - ξ) / dy)) * (dx * dy) =
        -(dt * nuBar * (dy / dx)) * (1 * (η * (1 - η))) +
        -(dt * nuBar * (dx / dy)) * ((ξ * (1 - ξ)) * 1) := by
      intro ξ η; field_simp
    simp_rw [h]
    rw [integral_unit_square_sep _ _ _ _ _ _ continuous_const (by continuity) (by continuity)
        continuous_const,
      integral_one_unit, integral_id_mul_one_sub_unit]
    ring
  · simp only [elemStiffnessQ1, Matrix.of_apply, cellGradQ1, refGrad, refGradDR, refGradUL]
    have h : ∀ ξ η : ℝ,
        dt * nuBar * ((1 - η) / dx * (-η / dx) + -ξ / dy * ((1 - ξ) / dy)) * (dx * dy) =
        -(dt * nuBar * (dy / dx)) * (1 * ((1 - η) * η)) +
        -(dt * nuBar * (dx / dy)) * ((ξ * (1 - ξ)) * 1) := by
      intro ξ η; field_simp
    simp_rw [h]
    rw [integral_unit_square_sep _ _ _ _ _ _ continuous_const (by continuity) (by continuity)
        continuous_const,
      integral_one_unit, integral_one_sub_mul_id_unit, integral_id_mul_one_sub_unit]
    ring
  · simp only [elemStiffnessQ1, Matrix.of_apply, cellGradQ1, refGrad, refGradDR, refGradUL]
    have h : ∀ ξ η : ℝ,
        dt * nuBar * (-η / dx * ((1 - η) / dx) + (1 - ξ) / dy * (-ξ / dy)) * (dx * dy) =
        -(dt * nuBar * (dy / dx)) * (1 * (η * (1 - η))) +
        -(dt * nuBar * (dx / dy)) * (((1 - ξ) * ξ) * 1) := by
      intro ξ η; field_simp
    simp_rw [h]
    rw [integral_unit_square_sep _ _ _ _ _ _ continuous_const (by continuity) (by continuity)
        continuous_const,
      integral_one_unit, integral_id_mul_one_sub_unit, integral_one_sub_mul_id_unit]
    ring

/-- **Symmetry of `elemStiffnessQ1`**. -/
theorem elemStiffnessQ1_isSymm (dt dx dy nuBar : ℝ) :
    (elemStiffnessQ1 dt dx dy nuBar).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, elemStiffnessQ1, Matrix.of_apply]
  congr 1 with ξ
  congr 1 with η
  ring

/-- **Sum-of-squares edge-difference identity for `elemStiffnessQ1`**:
the element quadratic form `qᵀ K^{elem} q` decomposes identically into non-negative
squares of horizontal and vertical edge differences. -/
theorem elemStiffnessQ1_quadForm_eq_sum_sq (dt dx dy nuBar : ℝ) (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (q : Fin 4 → ℝ) :
    ∑ a : Fin 4, ∑ b : Fin 4, q a * elemStiffnessQ1 dt dx dy nuBar a b * q b =
      ((dt * nuBar * dy) / (6 * dx)) *
        ((q 1 - q 0) ^ 2 + (q 3 - q 2) ^ 2 + ((q 1 - q 0) + (q 3 - q 2)) ^ 2) +
      ((dt * nuBar * dx) / (6 * dy)) *
        ((q 2 - q 0) ^ 2 + (q 3 - q 1) ^ 2 + ((q 2 - q 0) + (q 3 - q 1)) ^ 2) := by
  simp only [Fin.sum_univ_four]
  have hd0 := elemStiffnessQ1_diag dt dx dy nuBar hdx hdy 0
  have hd1 := elemStiffnessQ1_diag dt dx dy nuBar hdx hdy 1
  have hd2 := elemStiffnessQ1_diag dt dx dy nuBar hdx hdy 2
  have hd3 := elemStiffnessQ1_diag dt dx dy nuBar hdx hdy 3
  have hh01 := elemStiffnessQ1_horiz dt dx dy nuBar hdx hdy (Or.inl ⟨rfl, rfl⟩)
  have hh10 := elemStiffnessQ1_horiz dt dx dy nuBar hdx hdy (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hh23 := elemStiffnessQ1_horiz dt dx dy nuBar hdx hdy (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hh32 := elemStiffnessQ1_horiz dt dx dy nuBar hdx hdy (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hv02 := elemStiffnessQ1_vert dt dx dy nuBar hdx hdy (Or.inl ⟨rfl, rfl⟩)
  have hv20 := elemStiffnessQ1_vert dt dx dy nuBar hdx hdy (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hv13 := elemStiffnessQ1_vert dt dx dy nuBar hdx hdy (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hv31 := elemStiffnessQ1_vert dt dx dy nuBar hdx hdy (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have ho03 := elemStiffnessQ1_opposite dt dx dy nuBar hdx hdy (Or.inl ⟨rfl, rfl⟩)
  have ho30 := elemStiffnessQ1_opposite dt dx dy nuBar hdx hdy (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have ho12 := elemStiffnessQ1_opposite dt dx dy nuBar hdx hdy (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have ho21 := elemStiffnessQ1_opposite dt dx dy nuBar hdx hdy (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  rw [hd0, hd1, hd2, hd3, hh01, hh10, hh23, hh32, hv02, hv20, hv13, hv31, ho03, ho30, ho12, ho21]
  field_simp
  ring

/-- **Positive semidefiniteness of `elemStiffnessQ1`** for `dt ≥ 0`, `nuBar ≥ 0`, `dx > 0`,
`dy > 0`. -/
theorem elemStiffnessQ1_posSemidef {dt dx dy nuBar : ℝ}
    (hdt : 0 ≤ dt) (hnu : 0 ≤ nuBar) (hdx : 0 < dx) (hdy : 0 < dy) (q : Fin 4 → ℝ) :
    0 ≤ ∑ a : Fin 4, ∑ b : Fin 4, q a * elemStiffnessQ1 dt dx dy nuBar a b * q b := by
  rw [elemStiffnessQ1_quadForm_eq_sum_sq dt dx dy nuBar (ne_of_gt hdx) (ne_of_gt hdy) q]
  positivity

/-- **Closed-form entries of `elemLoadQ1`** (`0 = dl`, `1 = dr`, `2 = ul`, `3 = ur`, Eq. 41). -/
theorem elemLoadQ1_apply (dx dy : ℝ) (hdx : dx ≠ 0) (hdy : dy ≠ 0) (VStar : ℝ × ℝ) :
    elemLoadQ1 dx dy VStar 0 = (-dy / 2) * VStar.1 - (dx / 2) * VStar.2 ∧
    elemLoadQ1 dx dy VStar 1 = (dy / 2) * VStar.1 - (dx / 2) * VStar.2 ∧
    elemLoadQ1 dx dy VStar 2 = (-dy / 2) * VStar.1 + (dx / 2) * VStar.2 ∧
    elemLoadQ1 dx dy VStar 3 = (dy / 2) * VStar.1 + (dx / 2) * VStar.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [elemLoadQ1, cellGradQ1, refGrad, refGradDL]
    have h : ∀ ξ η : ℝ, (VStar.1 * (-(1 - η) / dx) + VStar.2 * (-(1 - ξ) / dy)) * (dx * dy) =
        (-dy * VStar.1) * (1 * (1 - η)) + (-dx * VStar.2) * ((1 - ξ) * 1) := by
      intro ξ η; field_simp
    simp_rw [h]
    rw [integral_unit_square_sep _ _ _ _ _ _ continuous_const (by continuity) (by continuity)
        continuous_const,
      integral_one_unit, integral_one_sub_unit]
    ring
  · simp only [elemLoadQ1, cellGradQ1, refGrad, refGradDR]
    have h : ∀ ξ η : ℝ, (VStar.1 * ((1 - η) / dx) + VStar.2 * (-ξ / dy)) * (dx * dy) =
        (dy * VStar.1) * (1 * (1 - η)) + (-dx * VStar.2) * (ξ * 1) := by
      intro ξ η; field_simp
    simp_rw [h]
    rw [integral_unit_square_sep _ _ _ _ _ _ continuous_const (by continuity) (by continuity)
        continuous_const,
      integral_one_unit, integral_one_sub_unit, integral_id_unit]
    ring
  · simp only [elemLoadQ1, cellGradQ1, refGrad, refGradUL]
    have h : ∀ ξ η : ℝ, (VStar.1 * (-η / dx) + VStar.2 * ((1 - ξ) / dy)) * (dx * dy) =
        (-dy * VStar.1) * (1 * η) + (dx * VStar.2) * ((1 - ξ) * 1) := by
      intro ξ η; field_simp
    simp_rw [h]
    rw [integral_unit_square_sep _ _ _ _ _ _ continuous_const (by continuity) (by continuity)
        continuous_const,
      integral_one_unit, integral_id_unit, integral_one_sub_unit]
    ring
  · simp only [elemLoadQ1, cellGradQ1, refGrad, refGradUR]
    have h : ∀ ξ η : ℝ, (VStar.1 * (η / dx) + VStar.2 * (ξ / dy)) * (dx * dy) =
        (dy * VStar.1) * (1 * η) + (dx * VStar.2) * (ξ * 1) := by
      intro ξ η; field_simp
    simp_rw [h]
    rw [integral_unit_square_sep _ _ _ _ _ _ continuous_const (by continuity) (by continuity)
        continuous_const,
      integral_one_unit, integral_id_unit]
    ring

/-! ### 4. Global Assembled Stiffness Operator and Load Vector (Eqs. 40–41) -/

/-- Global assembled `Q1` stiffness matrix `M_{μν}` on periodic `m × n` corner nodes (Eq. 41). -/
noncomputable def globalStiffnessMatrix2D (dt dx dy : ℝ) (m n : ℕ) [NeZero m] [NeZero n]
    (nuBar : Fin m → Fin n → ℝ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  Matrix.of fun μ ν =>
    ∑ ci : Fin m, ∑ cj : Fin n, ∑ a : Fin 4, ∑ b : Fin 4,
      if cellCornerNode m n ci cj a = μ ∧ cellCornerNode m n ci cj b = ν then
        elemStiffnessQ1 dt dx dy (nuBar ci cj) a b
      else 0

/-- Global assembled `Q1` load vector `b_ν` on periodic `m × n` corner nodes (Eq. 41). -/
noncomputable def globalLoadVector2D (dx dy : ℝ) (m n : ℕ) [NeZero m] [NeZero n]
    (VStar : Fin m → Fin n → ℝ × ℝ) : Fin m × Fin n → ℝ :=
  fun ν =>
    ∑ ci : Fin m, ∑ cj : Fin n, ∑ a : Fin 4,
      if cellCornerNode m n ci cj a = ν then
        elemLoadQ1 dx dy (VStar ci cj) a
      else 0

/-- **Symmetry of the global assembled stiffness matrix `M`** (Eq. 41). -/
theorem globalStiffnessMatrix2D_isSymm (dt dx dy : ℝ) (m n : ℕ) [NeZero m] [NeZero n]
    (nuBar : Fin m → Fin n → ℝ) :
    (globalStiffnessMatrix2D dt dx dy m n nuBar).IsSymm := by
  ext μ ν
  simp only [Matrix.transpose_apply, globalStiffnessMatrix2D, Matrix.of_apply]
  refine Finset.sum_congr rfl fun ci _ => Finset.sum_congr rfl fun cj _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  have hsym := congrFun (congrFun (elemStiffnessQ1_isSymm dt dx dy (nuBar ci cj)) b) a
  simp only [Matrix.transpose_apply] at hsym
  by_cases h1 : cellCornerNode m n ci cj a = ν ∧ cellCornerNode m n ci cj b = μ
  · rw [ite_eq_left h1, ite_eq_left ⟨h1.2, h1.1⟩, hsym]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ⟨h.2, h.1⟩)]

private lemma sum_pair_comm_four {α β : Type*} [Fintype α] [AddCommMonoid β]
    (f : α → Fin 4 → Fin 4 → β) :
    (∑ ν : α, ∑ a : Fin 4, ∑ b : Fin 4, f ν a b) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ ν : α, f ν a b := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

/-- Global stiffness quadratic form `Qᵀ M Q` equals the sum of element stiffness quadratic
forms over all cells `(ci, cj)`. -/
theorem globalStiffnessMatrix2D_quadForm_eq_sum_cells (dt dx dy : ℝ) (m n : ℕ) [NeZero m] [NeZero n]
    (nuBar : Fin m → Fin n → ℝ) (Q : Fin m × Fin n → ℝ) :
    ∑ μ : Fin m × Fin n, ∑ ν : Fin m × Fin n,
        Q μ * globalStiffnessMatrix2D dt dx dy m n nuBar μ ν * Q ν =
      ∑ ci : Fin m, ∑ cj : Fin n, ∑ a : Fin 4, ∑ b : Fin 4,
        Q (cellCornerNode m n ci cj a) *
          elemStiffnessQ1 dt dx dy (nuBar ci cj) a b *
          Q (cellCornerNode m n ci cj b) := by
  classical
  simp only [globalStiffnessMatrix2D, Matrix.of_apply]
  have hterm : ∀ (μ ν : Fin m × Fin n),
      Q μ * (∑ ci : Fin m, ∑ cj : Fin n, ∑ a : Fin 4, ∑ b : Fin 4,
        if cellCornerNode m n ci cj a = μ ∧ cellCornerNode m n ci cj b = ν then
          elemStiffnessQ1 dt dx dy (nuBar ci cj) a b
        else 0) * Q ν =
      ∑ ci : Fin m, ∑ cj : Fin n, ∑ a : Fin 4, ∑ b : Fin 4,
        if cellCornerNode m n ci cj a = μ ∧ cellCornerNode m n ci cj b = ν then
          Q μ * elemStiffnessQ1 dt dx dy (nuBar ci cj) a b * Q ν
        else 0 := by
    intro μ ν
    simp only [Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ (α := Fin m))]
  refine Finset.sum_congr rfl fun ci _ => ?_
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ (α := Fin n))]
  refine Finset.sum_congr rfl fun cj _ => ?_
  simp_rw [sum_pair_comm_four]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (cellCornerNode m n ci cj a),
    Finset.sum_eq_single (cellCornerNode m n ci cj b)]
  · simp
  · intro ν _ hν; rw [ite_eq_right (fun h => hν h.2.symm)]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro μ _ hμ
    refine Finset.sum_eq_zero fun ν _ => ?_
    rw [ite_eq_right (fun h => hμ h.1.symm)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Global positive semidefiniteness of `globalStiffnessMatrix2D`**:
when `dt ≥ 0`, `dx > 0`, `dy > 0`, and `nuBar ci cj ≥ 0` on every cell, `Qᵀ M Q ≥ 0`
for every corner field `Q`. -/
theorem globalStiffnessMatrix2D_posSemidef {dt dx dy : ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hdy : 0 < dy)
    {m n : ℕ} [NeZero m] [NeZero n] {nuBar : Fin m → Fin n → ℝ}
    (hnu : ∀ ci cj, 0 ≤ nuBar ci cj) (Q : Fin m × Fin n → ℝ) :
    0 ≤ ∑ μ : Fin m × Fin n, ∑ ν : Fin m × Fin n,
      Q μ * globalStiffnessMatrix2D dt dx dy m n nuBar μ ν * Q ν := by
  rw [globalStiffnessMatrix2D_quadForm_eq_sum_cells]
  refine Finset.sum_nonneg fun ci _ => Finset.sum_nonneg fun cj _ => ?_
  exact elemStiffnessQ1_posSemidef hdt (hnu ci cj) hdx hdy
    (fun a => Q (cellCornerNode m n ci cj a))

/-- **Nullspace property**: any constant corner vector `Q ≡ c` lies in `ker M`, i.e.
`(M *ᵥ Q) μ = 0` at every periodic node `μ`. -/
theorem globalStiffnessMatrix2D_mulVec_const (dt dx dy : ℝ) (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (m n : ℕ) [NeZero m] [NeZero n] (nuBar : Fin m → Fin n → ℝ) (c : ℝ)
    (μ : Fin m × Fin n) :
    (globalStiffnessMatrix2D dt dx dy m n nuBar).mulVec (fun _ => c) μ = 0 := by
  simp only [Matrix.mulVec, dotProduct, globalStiffnessMatrix2D, Matrix.of_apply]
  have hrow : ∀ (ci : Fin m) (cj : Fin n) (a : Fin 4),
      (∑ b : Fin 4, elemStiffnessQ1 dt dx dy (nuBar ci cj) a b) = 0 := by
    intro ci cj a
    rcases a with ⟨_ | _ | _ | _ | a, ha⟩
    · change (∑ b : Fin 4, elemStiffnessQ1 dt dx dy (nuBar ci cj) 0 b) = 0
      simp only [Fin.sum_univ_four]
      have hd := elemStiffnessQ1_diag dt dx dy (nuBar ci cj) hdx hdy 0
      have h1 := elemStiffnessQ1_horiz dt dx dy (nuBar ci cj) hdx hdy (Or.inl ⟨rfl, rfl⟩)
      have h2 := elemStiffnessQ1_vert dt dx dy (nuBar ci cj) hdx hdy (Or.inl ⟨rfl, rfl⟩)
      have h3 := elemStiffnessQ1_opposite dt dx dy (nuBar ci cj) hdx hdy (Or.inl ⟨rfl, rfl⟩)
      rw [hd, h1, h2, h3]; ring
    · change (∑ b : Fin 4, elemStiffnessQ1 dt dx dy (nuBar ci cj) 1 b) = 0
      simp only [Fin.sum_univ_four]
      have hd := elemStiffnessQ1_diag dt dx dy (nuBar ci cj) hdx hdy 1
      have h0 := elemStiffnessQ1_horiz dt dx dy (nuBar ci cj) hdx hdy
        (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have h2 := elemStiffnessQ1_opposite dt dx dy (nuBar ci cj) hdx hdy
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have h3 := elemStiffnessQ1_vert dt dx dy (nuBar ci cj) hdx hdy
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      rw [h0, hd, h2, h3]; ring
    · change (∑ b : Fin 4, elemStiffnessQ1 dt dx dy (nuBar ci cj) 2 b) = 0
      simp only [Fin.sum_univ_four]
      have hd := elemStiffnessQ1_diag dt dx dy (nuBar ci cj) hdx hdy 2
      have h0 := elemStiffnessQ1_vert dt dx dy (nuBar ci cj) hdx hdy
        (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have h1 := elemStiffnessQ1_opposite dt dx dy (nuBar ci cj) hdx hdy
        (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      have h3 := elemStiffnessQ1_horiz dt dx dy (nuBar ci cj) hdx hdy
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      rw [h0, h1, hd, h3]; ring
    · change (∑ b : Fin 4, elemStiffnessQ1 dt dx dy (nuBar ci cj) 3 b) = 0
      simp only [Fin.sum_univ_four]
      have hd := elemStiffnessQ1_diag dt dx dy (nuBar ci cj) hdx hdy 3
      have h0 := elemStiffnessQ1_opposite dt dx dy (nuBar ci cj) hdx hdy
        (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have h1 := elemStiffnessQ1_vert dt dx dy (nuBar ci cj) hdx hdy
        (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      have h2 := elemStiffnessQ1_horiz dt dx dy (nuBar ci cj) hdx hdy
        (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      rw [h0, h1, h2, hd]; ring
    · omega
  have hmul : ∀ ν : Fin m × Fin n,
      (∑ ci : Fin m, ∑ cj : Fin n, ∑ a : Fin 4, ∑ b : Fin 4,
        if cellCornerNode m n ci cj a = μ ∧ cellCornerNode m n ci cj b = ν then
          elemStiffnessQ1 dt dx dy (nuBar ci cj) a b
        else 0) * c =
      ∑ ci : Fin m, ∑ cj : Fin n, ∑ a : Fin 4, ∑ b : Fin 4,
        if cellCornerNode m n ci cj a = μ ∧ cellCornerNode m n ci cj b = ν then
          elemStiffnessQ1 dt dx dy (nuBar ci cj) a b * c
        else 0 := by
    intro ν
    simp only [Finset.sum_mul, ite_mul, zero_mul]
  simp_rw [hmul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun ci _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun cj _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finset.sum_comm]
  have hb : ∀ b : Fin 4,
      (∑ ν : Fin m × Fin n,
        if cellCornerNode m n ci cj a = μ ∧ cellCornerNode m n ci cj b = ν then
          elemStiffnessQ1 dt dx dy (nuBar ci cj) a b * c
        else 0) =
      if cellCornerNode m n ci cj a = μ then
        elemStiffnessQ1 dt dx dy (nuBar ci cj) a b * c
      else 0 := by
    intro b
    rw [Finset.sum_eq_single (cellCornerNode m n ci cj b)]
    · by_cases ha : cellCornerNode m n ci cj a = μ <;> simp [ha]
    · intro ν _ hν; rw [ite_eq_right (fun h => hν h.2.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hb]
  by_cases ha : cellCornerNode m n ci cj a = μ
  · simp only [ha, ↓reduceIte, ← Finset.sum_mul, hrow ci cj a, zero_mul]
  · simp [ha]

/-- **Compatibility condition (discrete solvability)**: the global load vector `b_ν` sums to
zero over all periodic corner nodes `ν`. -/
theorem sum_globalLoadVector2D_eq_zero (dx dy : ℝ) (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (m n : ℕ) [NeZero m] [NeZero n] (VStar : Fin m → Fin n → ℝ × ℝ) :
    ∑ ν : Fin m × Fin n, globalLoadVector2D dx dy m n VStar ν = 0 := by
  simp only [globalLoadVector2D]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun ci _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun cj _ => ?_
  rw [Finset.sum_comm]
  have ha : ∀ a : Fin 4,
      (∑ ν : Fin m × Fin n,
        if cellCornerNode m n ci cj a = ν then elemLoadQ1 dx dy (VStar ci cj) a else 0) =
      elemLoadQ1 dx dy (VStar ci cj) a := by
    intro a
    rw [Finset.sum_eq_single (cellCornerNode m n ci cj a)]
    · simp
    · intro ν _ hν; rw [ite_eq_right (fun h => hν h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [ha, Fin.sum_univ_four]
  rcases elemLoadQ1_apply dx dy hdx hdy (VStar ci cj) with ⟨h0, h1, h2, h3⟩
  rw [h0, h1, h2, h3]
  ring

/-- **Exact identification of `globalLoadVector2D` with the cell-to-corner discrete divergence**:
at every periodic corner node `(i, j)`, `b_{i,j}` equals minus the area-weighted cell-to-corner
divergence of `VStar`. -/
theorem globalLoadVector2D_eq_neg_cellCornerDiv (dx dy : ℝ) (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (m n : ℕ) [NeZero m] [NeZero n] (VStar : Fin m → Fin n → ℝ × ℝ)
    (i : Fin m) (j : Fin n) :
    let im1 := wrapNode ((i : ℤ) - 1) m
    let jm1 := wrapNode ((j : ℤ) - 1) n
    globalLoadVector2D dx dy m n VStar (i, j) =
      -(dx * dy) *
        (((VStar i j).1 + (VStar i jm1).1 - (VStar im1 j).1 - (VStar im1 jm1).1) / (2 * dx) +
         ((VStar i j).2 + (VStar im1 j).2 - (VStar i jm1).2 - (VStar im1 jm1).2) / (2 * dy)) := by
  intro im1 jm1
  simp only [globalLoadVector2D, Fin.sum_univ_four, cellCornerNode, Prod.mk.injEq,
    wrapNode_add_one_eq_iff]
  have hcell : ∀ (ci : Fin m) (cj : Fin n),
      (if ci = i ∧ cj = j then elemLoadQ1 dx dy (VStar ci cj) 0 else 0) +
      (if ci = im1 ∧ cj = j then elemLoadQ1 dx dy (VStar ci cj) 1 else 0) +
      (if ci = i ∧ cj = jm1 then elemLoadQ1 dx dy (VStar ci cj) 2 else 0) +
      (if ci = im1 ∧ cj = jm1 then elemLoadQ1 dx dy (VStar ci cj) 3 else 0) =
      (if ci = i then if cj = j then elemLoadQ1 dx dy (VStar i j) 0 else 0 else 0) +
      (if ci = im1 then if cj = j then elemLoadQ1 dx dy (VStar im1 j) 1 else 0 else 0) +
      (if ci = i then if cj = jm1 then elemLoadQ1 dx dy (VStar i jm1) 2 else 0 else 0) +
      (if ci = im1 then if cj = jm1 then elemLoadQ1 dx dy (VStar im1 jm1) 3 else 0 else 0) := by
    intro ci cj
    have h0' : (if ci = i ∧ cj = j then elemLoadQ1 dx dy (VStar ci cj) 0 else 0) =
        (if ci = i then if cj = j then elemLoadQ1 dx dy (VStar i j) 0 else 0 else 0) := by
      by_cases hci : ci = i
      · by_cases hcj : cj = j
        · rw [ite_eq_left ⟨hci, hcj⟩, ite_eq_left hci, ite_eq_left hcj, hci, hcj]
        · rw [ite_eq_right (fun h => hcj h.2), ite_eq_left hci, ite_eq_right hcj]
      · rw [ite_eq_right (fun h => hci h.1), ite_eq_right hci]
    have h1' : (if ci = im1 ∧ cj = j then elemLoadQ1 dx dy (VStar ci cj) 1 else 0) =
        (if ci = im1 then if cj = j then elemLoadQ1 dx dy (VStar im1 j) 1 else 0 else 0) := by
      by_cases hcim : ci = im1
      · by_cases hcj : cj = j
        · rw [ite_eq_left ⟨hcim, hcj⟩, ite_eq_left hcim, ite_eq_left hcj, hcim, hcj]
        · rw [ite_eq_right (fun h => hcj h.2), ite_eq_left hcim, ite_eq_right hcj]
      · rw [ite_eq_right (fun h => hcim h.1), ite_eq_right hcim]
    have h2' : (if ci = i ∧ cj = jm1 then elemLoadQ1 dx dy (VStar ci cj) 2 else 0) =
        (if ci = i then if cj = jm1 then elemLoadQ1 dx dy (VStar i jm1) 2 else 0 else 0) := by
      by_cases hci : ci = i
      · by_cases hcjm : cj = jm1
        · rw [ite_eq_left ⟨hci, hcjm⟩, ite_eq_left hci, ite_eq_left hcjm, hci, hcjm]
        · rw [ite_eq_right (fun h => hcjm h.2), ite_eq_left hci, ite_eq_right hcjm]
      · rw [ite_eq_right (fun h => hci h.1), ite_eq_right hci]
    have h3' : (if ci = im1 ∧ cj = jm1 then elemLoadQ1 dx dy (VStar ci cj) 3 else 0) =
        (if ci = im1 then if cj = jm1 then elemLoadQ1 dx dy (VStar im1 jm1) 3 else 0 else 0) := by
      by_cases hcim : ci = im1
      · by_cases hcjm : cj = jm1
        · rw [ite_eq_left ⟨hcim, hcjm⟩, ite_eq_left hcim, ite_eq_left hcjm, hcim, hcjm]
        · rw [ite_eq_right (fun h => hcjm h.2), ite_eq_left hcim, ite_eq_right hcjm]
      · rw [ite_eq_right (fun h => hcim h.1), ite_eq_right hcim]
    rw [h0', h1', h2', h3']
  have hsum_single : ∀ (a₀ : Fin m) (b₀ : Fin n) (v : ℝ),
      (∑ ci : Fin m, ∑ cj : Fin n, if ci = a₀ then if cj = b₀ then v else 0 else 0) = v := by
    intro a₀ b₀ v
    rw [Finset.sum_eq_single a₀, Finset.sum_eq_single b₀]
    · simp
    · intro cj _ hcj; rw [ite_eq_right hcj, ite_self]
    · intro h; exact absurd (Finset.mem_univ b₀) h
    · intro ci _ hci
      refine Finset.sum_eq_zero fun cj _ => ?_
      rw [ite_eq_right hci]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  have hrew : (∑ ci : Fin m, ∑ cj : Fin n,
      ((if ci = i ∧ cj = j then elemLoadQ1 dx dy (VStar ci cj) 0 else 0) +
       (if ci = im1 ∧ cj = j then elemLoadQ1 dx dy (VStar ci cj) 1 else 0) +
       (if ci = i ∧ cj = jm1 then elemLoadQ1 dx dy (VStar ci cj) 2 else 0) +
       (if ci = im1 ∧ cj = jm1 then elemLoadQ1 dx dy (VStar ci cj) 3 else 0))) =
      (∑ ci : Fin m, ∑ cj : Fin n,
        ((if ci = i then if cj = j then elemLoadQ1 dx dy (VStar i j) 0 else 0 else 0) +
         (if ci = im1 then if cj = j then elemLoadQ1 dx dy (VStar im1 j) 1 else 0 else 0) +
         (if ci = i then if cj = jm1 then elemLoadQ1 dx dy (VStar i jm1) 2 else 0 else 0) +
         (if ci = im1 then if cj = jm1 then elemLoadQ1 dx dy (VStar im1 jm1) 3 else 0 else 0))) :=
    Finset.sum_congr rfl fun ci _ => Finset.sum_congr rfl fun cj _ => hcell ci cj
  rw [hrew]
  simp only [Finset.sum_add_distrib]
  rw [hsum_single, hsum_single, hsum_single, hsum_single]
  rcases elemLoadQ1_apply dx dy hdx hdy (VStar i j) with ⟨h0, _, _, _⟩
  rcases elemLoadQ1_apply dx dy hdx hdy (VStar im1 j) with ⟨_, h1, _, _⟩
  rcases elemLoadQ1_apply dx dy hdx hdy (VStar i jm1) with ⟨_, _, h2, _⟩
  rcases elemLoadQ1_apply dx dy hdx hdy (VStar im1 jm1) with ⟨_, _, _, h3⟩
  rw [h0, h1, h2, h3]
  field_simp
  ring

end Papers.arxiv_2206_14379
