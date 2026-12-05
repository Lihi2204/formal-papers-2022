module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia, "Local-basis Difference
   Potentials Method for elliptic PDEs in complex geometry", arXiv:2211.06133 (v1),
   https://arxiv.org/abs/2211.06133, DOI: https://doi.org/10.1016/j.jcp.2023.112246. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Grid, Auxiliary-Problem, and Level-Set Structures for Local-Basis DPM

Core data structures and definitional API for Qing Xia, *Local-basis Difference Potentials Method
for elliptic PDEs in complex geometry* (`arXiv:2211.06133v1`).

## Main declarations

- `Papers.arxiv_2211_06133.StencilGrid`, `Papers.arxiv_2211_06133.StencilGrid.mem_stencil_self`,
  `Papers.arxiv_2211_06133.StencilGrid.mem_stencil_comm`: discrete auxiliary grid `M⁰` with a
  reflexive, symmetric finite-difference stencil map.
- `Papers.arxiv_2211_06133.AuxProblem`, `Papers.arxiv_2211_06133.AuxProblem.IsSolution`,
  `Papers.arxiv_2211_06133.AuxProblem.isSolution_iff`: well-posed discrete auxiliary problem on
  `M⁰` with stencil-local difference operator `L_{nh}` and linear auxiliary boundary condition
  on `N⁰ \ M⁰`.
- `Papers.arxiv_2211_06133.LevelSetDomain`, `Papers.arxiv_2211_06133.LevelSetDomain.interior`,
  `Papers.arxiv_2211_06133.LevelSetDomain.boundary`: implicit domain `{x | ψ x < 0}` and
  boundary `{x | ψ x = 0}` defined by a level-set function `ψ`.

## Source correspondence (`arXiv:2211.06133`)

- `tex/schemes.tex` (, lines 28–37): `StencilGrid`.
- `tex/schemes.tex` (, lines 92–101): `AuxProblem`.
- `tex/numerics.tex` (lines 12–15, 154–161, 253–273): `LevelSetDomain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_06133

/-! ### Stencil Grid Structure -/

/-- A discrete auxiliary grid `m0` equipped with a finite-difference stencil map that is reflexive
and symmetric on `m0`. -/
@[ext]
structure StencilGrid (G : Type*) [DecidableEq G] where
  /-- Auxiliary domain grid point set `M⁰`. -/
  m0 : Finset G
  /-- Finite-difference stencil centered at each grid point. -/
  stencil : G → Finset G
  /-- Every point of `m0` lies in its own stencil. -/
  self_mem : ∀ x ∈ m0, x ∈ stencil x
  /-- Stencil incidence is symmetric between points of `m0`. -/
  symm : ∀ x ∈ m0, ∀ y ∈ m0, y ∈ stencil x → x ∈ stencil y

namespace StencilGrid

variable {G : Type*} [DecidableEq G]

/-- Every point in `grid.m0` belongs to its own stencil. -/
theorem mem_stencil_self (grid : StencilGrid G) {x : G} (hx : x ∈ grid.m0) :
    x ∈ grid.stencil x :=
  grid.self_mem x hx

/-- Stencil incidence is symmetric on `grid.m0`. -/
theorem mem_stencil_comm (grid : StencilGrid G) {x y : G}
    (hx : x ∈ grid.m0) (hy : y ∈ grid.m0) :
    y ∈ grid.stencil x ↔ x ∈ grid.stencil y :=
  ⟨grid.symm x hx y hy, grid.symm y hy x hx⟩

end StencilGrid

/-! ### Well-Posed Discrete Auxiliary Problem (`def:aux_prob`) -/

/-- A linear well-posed discrete auxiliary problem on a stencil grid `grid` (`def:aux_prob`,
`schemes.tex:92-101`): a linear stencil-local discrete operator `op` on `M⁰`, a linear auxiliary
boundary functional `homBC` on `N⁰ \ M⁰`, and a linear solver `solve` returning the unique grid
function on `N⁰` solving `op u x = q x` on `M⁰` and `homBC u` on `N⁰ \ M⁰`. -/
structure AuxProblem {G : Type*} [DecidableEq G] (grid : StencilGrid G) where
  /-- Discrete finite-difference operator `L_{nh}` mapping grid functions on `N⁰` to `M⁰`. -/
  op : (G → ℝ) → (G → ℝ)
  /-- Linearity of `op` under addition. -/
  op_add : ∀ u v x, op (u + v) x = op u x + op v x
  /-- Linearity of `op` under scalar multiplication. -/
  op_smul : ∀ (c : ℝ) u x, op (c • u) x = c * op u x
  /-- Stencil locality of `op`: `(L_{nh} u) x` depends only on `u` on `grid.stencil x`. -/
  op_local : ∀ x ∈ grid.m0, ∀ u v : G → ℝ, (∀ y ∈ grid.stencil x, u y = v y) → op u x = op v x
  /-- Homogeneous auxiliary boundary condition predicate on `N⁰ \ M⁰`. -/
  homBC : (G → ℝ) → Prop
  /-- Zero satisfies the homogeneous auxiliary boundary condition. -/
  homBC_zero : homBC 0
  /-- Closure of `homBC` under addition. -/
  homBC_add : ∀ u v, homBC u → homBC v → homBC (u + v)
  /-- Closure of `homBC` under scalar multiplication. -/
  homBC_smul : ∀ (c : ℝ) u, homBC u → homBC (c • u)
  /-- Any grid function supported inside `M⁰` satisfies the homogeneous auxiliary BC. -/
  homBC_of_eq_zero_outside_m0 : ∀ u : G → ℝ, (∀ x, x ∉ grid.m0 → u x = 0) → homBC u
  /-- Auxiliary solver mapping a right-hand side `q : G → ℝ` on `M⁰` to the auxiliary solution. -/
  solve : (G → ℝ) → (G → ℝ)
  /-- `solve q` solves `op (solve q) x = q x` for all `x ∈ M⁰`. -/
  op_solve : ∀ q : G → ℝ, ∀ x ∈ grid.m0, op (solve q) x = q x
  /-- `solve q` satisfies the homogeneous auxiliary boundary condition. -/
  homBC_solve : ∀ q : G → ℝ, homBC (solve q)
  /-- Uniqueness of solutions to the homogeneous auxiliary problem. -/
  unique_of_op_eq_zero : ∀ u : G → ℝ, (∀ x ∈ grid.m0, op u x = 0) → homBC u →
    ∀ x ∈ grid.m0.biUnion grid.stencil, u x = 0

namespace AuxProblem

variable {G : Type*} [DecidableEq G] {grid : StencilGrid G}

/-- Predicate stating that `u` solves the auxiliary problem with right-hand side `q` on `M⁰`
and homogeneous auxiliary boundary conditions on `N⁰ \ M⁰`. -/
@[expose] def IsSolution (aux : AuxProblem grid) (q u : G → ℝ) : Prop :=
  (∀ x ∈ grid.m0, aux.op u x = q x) ∧ aux.homBC u

theorem isSolution_def (aux : AuxProblem grid) (q u : G → ℝ) :
    aux.IsSolution q u = ((∀ x ∈ grid.m0, aux.op u x = q x) ∧ aux.homBC u) :=
  rfl

@[simp, grind =]
theorem isSolution_iff (aux : AuxProblem grid) (q u : G → ℝ) :
    aux.IsSolution q u ↔ (∀ x ∈ grid.m0, aux.op u x = q x) ∧ aux.homBC u :=
  Iff.rfl

/-- `aux.solve q` is a solution to the auxiliary problem for right-hand side `q`. -/
theorem isSolution_solve (aux : AuxProblem grid) (q : G → ℝ) :
    aux.IsSolution q (aux.solve q) :=
  ⟨aux.op_solve q, aux.homBC_solve q⟩

/-- Any two solutions `u, v` to the auxiliary problem with the same right-hand side `q` agree
on `N⁰ = grid.m0.biUnion grid.stencil`. -/
theorem eq_on_nZero_of_isSolution (aux : AuxProblem grid) {q u v : G → ℝ}
    (hu : aux.IsSolution q u) (hv : aux.IsSolution q v) :
    ∀ x ∈ grid.m0.biUnion grid.stencil, u x = v x := by
  have hdiff_op : ∀ x ∈ grid.m0, aux.op (u - v) x = 0 := by
    intro x hx
    have hsub : u - v = u + (-1 : ℝ) • v := by ext y; simp [sub_eq_add_neg]
    rw [hsub, aux.op_add, aux.op_smul, hu.1 x hx, hv.1 x hx]; ring
  have hdiff_bc : aux.homBC (u - v) := by
    have hsub : u - v = u + (-1 : ℝ) • v := by ext y; simp [sub_eq_add_neg]
    rw [hsub]; exact aux.homBC_add u ((-1 : ℝ) • v) hu.2 (aux.homBC_smul (-1) v hv.2)
  intro x hx
  have h0 := aux.unique_of_op_eq_zero (u - v) hdiff_op hdiff_bc x hx
  exact sub_eq_zero.mp h0

/-- Linearity of `aux.solve q` on `N⁰` with respect to `q`. -/
theorem solve_add_on_nZero (aux : AuxProblem grid) (q₁ q₂ : G → ℝ) :
    ∀ x ∈ grid.m0.biUnion grid.stencil,
      aux.solve (q₁ + q₂) x = (aux.solve q₁ + aux.solve q₂) x := by
  refine aux.eq_on_nZero_of_isSolution (aux.isSolution_solve (q₁ + q₂)) ⟨?_, ?_⟩
  · intro x hx
    rw [aux.op_add, aux.op_solve q₁ x hx, aux.op_solve q₂ x hx, Pi.add_apply]
  · exact aux.homBC_add _ _ (aux.homBC_solve q₁) (aux.homBC_solve q₂)

/-- Scalar homogeneity of `aux.solve q` on `N⁰` with respect to `q`. -/
theorem solve_smul_on_nZero (aux : AuxProblem grid) (c : ℝ) (q : G → ℝ) :
    ∀ x ∈ grid.m0.biUnion grid.stencil,
      aux.solve (c • q) x = (c • aux.solve q) x := by
  refine aux.eq_on_nZero_of_isSolution (aux.isSolution_solve (c • q)) ⟨?_, ?_⟩
  · intro x hx
    rw [aux.op_smul, aux.op_solve q x hx, Pi.smul_apply, smul_eq_mul]
  · exact aux.homBC_smul c _ (aux.homBC_solve q)

/-- `aux.solve` vanishes on `N⁰` when `q` vanishes on `M⁰`. -/
theorem solve_eq_zero_on_nZero_of_eq_zero (aux : AuxProblem grid) {q : G → ℝ}
    (hq : ∀ x ∈ grid.m0, q x = 0) :
    ∀ x ∈ grid.m0.biUnion grid.stencil, aux.solve q x = (0 : G → ℝ) x := by
  refine aux.eq_on_nZero_of_isSolution (aux.isSolution_solve q) ⟨?_, aux.homBC_zero⟩
  intro x hx
  have h0 : (0 : G → ℝ) = (0 : ℝ) • (0 : G → ℝ) := by simp
  rw [h0, aux.op_smul, zero_mul, hq x hx]

end AuxProblem

/-! ### Implicit Level-Set Domain Representation (`numerics.tex`) -/

/-- An implicit domain `Ω = {x | ψ x < 0}` with boundary `Γ = {x | ψ x = 0}` defined by a
level-set function `ψ : X → ℝ` (`numerics.tex`). -/
structure LevelSetDomain (X : Type*) where
  /-- Level-set function `ψ` (`ψ < 0` inside `Ω`, `ψ = 0` on `Γ`, `ψ > 0` outside). -/
  psi : X → ℝ

namespace LevelSetDomain

variable {X : Type*}

/-- Interior domain `Ω = {x | ψ x < 0}`. -/
def interior (D : LevelSetDomain X) : Set X := {x | D.psi x < 0}

theorem interior_def (D : LevelSetDomain X) : D.interior = {x | D.psi x < 0} :=
  Set.ext fun _ ↦ Iff.rfl

@[simp, grind =]
theorem mem_interior (D : LevelSetDomain X) {x : X} : x ∈ D.interior ↔ D.psi x < 0 := Iff.rfl

/-- Domain boundary `Γ = {x | ψ x = 0}`. -/
def boundary (D : LevelSetDomain X) : Set X := {x | D.psi x = 0}

theorem boundary_def (D : LevelSetDomain X) : D.boundary = {x | D.psi x = 0} :=
  Set.ext fun _ ↦ Iff.rfl

@[simp, grind =]
theorem mem_boundary (D : LevelSetDomain X) {x : X} : x ∈ D.boundary ↔ D.psi x = 0 := Iff.rfl

/-- `D.interior` and `D.boundary` are disjoint. -/
theorem disjoint_interior_boundary (D : LevelSetDomain X) : Disjoint D.interior D.boundary := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rw [mem_interior] at hx1
  rw [mem_boundary] at hx2
  linarith

end LevelSetDomain

end Papers.arxiv_2211_06133
