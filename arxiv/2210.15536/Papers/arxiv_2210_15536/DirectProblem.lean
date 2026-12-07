module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei A. Avdonin, Kira V. Khmelnytskaya,
   Vladislav V. Kravchenko, "Recovery of a potential on a quantum star graph from Weyl's
   matrix", arXiv:2210.15536, https://arxiv.org/abs/2210.15536, DOI:
   https://doi.org/10.3934/ipi.2023034. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2210_15536.StarGraphWeyl

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Solution of the Direct Problem on a Quantum Star Graph

Formalization of Section 5 of Avdonin, Khmelnytskaya, and Kravchenko,
*Recovery of a potential on a quantum star graph from Weyl's matrix* (`arXiv:2210.15536v1`),
carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given a compact quantum star graph $\Omega$ with $M$ edges $e_1, \dots, e_M$ and real-valued edge
potentials $q_i \in L^2(0, L_i)$, the $i$-th row $\overrightarrow{\mathbf{M}}_i(\rho^2)$ of the
Weyl matrix satisfies a linear algebraic system
$\mathbf{A}(\rho) \overrightarrow{\mathbf{M}}_i(\rho^2) = \mathbf{b}_i(\rho)$ whose coefficient
matrix $\mathbf{A}(\rho)$ depends only on the edge Dirichlet fundamental solutions $S_j(\rho, L_j)$
and $S'_j(\rho, L_j)$ and is shared across all rows $i = 1, \dots, M$. For non-real spectral
parameters $\lambda = \rho^2 \notin \mathbb{R}$, $\mathbf{A}(\rho)$ is nonsingular and uniquely
constructs the symmetric Weyl matrix $\mathbf{M}(\rho^2)$.

## Main declarations

* `Papers.arxiv_2210_15536.directSystemMatrix`: the $M \times M$ linear algebraic matrix
  $\mathbf{A}(\rho)$ encoding consecutive central-vertex continuity rows and the final
  Kirchhoff–Neumann row.
* `Papers.arxiv_2210_15536.directRhs`: the right-hand side vector $\mathbf{b}_i(\rho)$ for the
  $i$-th row of the Weyl matrix, together with explicit component formulas for the first row,
  interior rows, and last row.
* `Papers.arxiv_2210_15536.isWeylMatrixAt_iff_directSystem`: equivalence between the vertex
  system `IsWeylMatrixAt G ρ W` and the family of linear algebraic systems
  $\mathbf{A}(\rho) \overrightarrow{\mathbf{M}}_i(\rho^2) = \mathbf{b}_i(\rho)$.
* `Papers.arxiv_2210_15536.edgeSin_end_ne_zero_of_sq_im_ne_zero`,
  `Papers.arxiv_2210_15536.mulVec_directSystemMatrix_eq_zero_iff`,
  `Papers.arxiv_2210_15536.isUnit_directSystemMatrix`,
  `Papers.arxiv_2210_15536.isUnit_det_directSystemMatrix`: non-vanishing of $S_i(\rho, L_i)$
  and invertibility of $\mathbf{A}(\rho)$ for $\rho^2 \notin \mathbb{R}$.
* `Papers.arxiv_2210_15536.weylMatrix`,
  `Papers.arxiv_2210_15536.isWeylMatrixAt_weylMatrix`,
  `Papers.arxiv_2210_15536.eq_weylMatrix_of_isWeylMatrixAt`,
  `Papers.arxiv_2210_15536.isSymm_weylMatrix`,
  `Papers.arxiv_2210_15536.dirichletToNeumann_weylMatrix_canonical`: constructive existence,
  uniqueness, symmetry, and Dirichlet-to-Neumann property of the Weyl matrix $\mathbf{M}(\rho^2)$
  for $\rho^2 \notin \mathbb{R}$.

## Source correspondence

* `Weyl3.tex` (`\section{Solution of the direct problem}`): `directSystemMatrix`, `directRhs`,
  `mulVec_directSystemMatrix_of_lt`, `mulVec_directSystemMatrix_last`,
  `isWeylMatrixAt_iff_directSystem`, `edgeSin_end_ne_zero_of_sq_im_ne_zero`,
  `mulVec_directSystemMatrix_eq_zero_iff`, `isUnit_directSystemMatrix`,
  `isUnit_det_directSystemMatrix`, `weylMatrix`, `directSystemMatrix_mulVec_weylMatrix_row`,
  `isWeylMatrixAt_weylMatrix`, `eq_weylMatrix_of_isWeylMatrixAt`, `isSymm_weylMatrix`,
  `dirichletToNeumann_weylMatrix_canonical`, `dirichletToNeumann_of_isGraphSolution_canonical`.
* `Weyl3.tex` (Eq. (5.1), first-row linear system):
  `directRhs_first_row_zero`, `directRhs_first_row_mid`, `directRhs_first_row_last`,
  `directRhs_first_row_eq`, `directSystem_first_row`.
* `Weyl3.tex` (Eq. (5.2), interior-row linear systems):
  `directRhs_interior_row_pred`, `directRhs_interior_row_sub_one`,
  `directRhs_interior_row_self`, `directRhs_interior_row_other`,
  `directRhs_interior_row_last`, `directRhs_interior_row_eq`, `directSystem_interior_row`.
* `Weyl3.tex` (Eq. (5.3), last-row linear system):
  `directRhs_last_row_penult`, `directRhs_last_row_lt`, `directRhs_last_row_last`,
  `directRhs_last_row_eq`, `directSystem_last_row`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology Matrix

namespace Papers.arxiv_2210_15536

/-! ### Direct-problem system matrix $\mathbf{A}(\rho)$ -/

/-- The $M \times M$ linear algebraic system matrix $\mathbf{A}(\rho)$ for the direct problem on a
compact star graph $G$: each row $r$ with $r + 1 < M$ has $S_r(\rho, L_r)$ on the diagonal,
$-S_{r+1}(\rho, L_{r+1})$ on the superdiagonal, and $0$ elsewhere; the last row $r = M - 1$ has
$S'_j(\rho, L_j)$ in every column $j$. -/
def directSystemMatrix {M : ℕ} (G : StarGraphData M) (ρ : ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun r j ↦
    if r.val + 1 < M then
      if j = r then edgeSin G r ρ (G.L r)
      else if j.val = r.val + 1 then -edgeSin G j ρ (G.L j)
      else 0
    else
      edgeSinDeriv G j ρ (G.L j)

/-- Explicit matrix representation of `directSystemMatrix`. -/
theorem directSystemMatrix_def {M : ℕ} (G : StarGraphData M) (ρ : ℂ) :
    directSystemMatrix G ρ = Matrix.of fun r j ↦
      if r.val + 1 < M then
        if j = r then edgeSin G r ρ (G.L r)
        else if j.val = r.val + 1 then -edgeSin G j ρ (G.L j)
        else 0
      else
        edgeSinDeriv G j ρ (G.L j) := by rfl

/-- Entry $(r, j)$ of the direct-problem system matrix $\mathbf{A}(\rho)$. -/
@[simp] theorem directSystemMatrix_apply {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (r j : Fin M) :
    directSystemMatrix G ρ r j =
      if r.val + 1 < M then
        if j = r then edgeSin G r ρ (G.L r)
        else if j.val = r.val + 1 then -edgeSin G j ρ (G.L j)
        else 0
      else
        edgeSinDeriv G j ρ (G.L j) := by rfl

/-- Entry of $\mathbf{A}(\rho)$ in a continuity row $r$ ($r + 1 < M$). -/
theorem directSystemMatrix_apply_of_lt {M : ℕ} (G : StarGraphData M) (ρ : ℂ) {r : Fin M}
    (hr : r.val + 1 < M) (j : Fin M) :
    directSystemMatrix G ρ r j =
      if j = r then edgeSin G r ρ (G.L r)
      else if j.val = r.val + 1 then -edgeSin G j ρ (G.L j)
      else 0 := by
  rw [directSystemMatrix_apply G ρ]; simp [hr]

/-- Diagonal entry $S_r(\rho, L_r)$ of $\mathbf{A}(\rho)$ in row $r$ ($r + 1 < M$). -/
theorem directSystemMatrix_apply_diag {M : ℕ} (G : StarGraphData M) (ρ : ℂ) {r : Fin M}
    (hr : r.val + 1 < M) :
    directSystemMatrix G ρ r r = edgeSin G r ρ (G.L r) := by
  rw [directSystemMatrix_apply G ρ]; simp [hr]

/-- Superdiagonal entry $-S_{r+1}(\rho, L_{r+1})$ of $\mathbf{A}(\rho)$ in row $r$ ($r + 1 < M$). -/
theorem directSystemMatrix_apply_superdiag {M : ℕ} (G : StarGraphData M) (ρ : ℂ) {r : Fin M}
    (hr : r.val + 1 < M) :
    directSystemMatrix G ρ r ⟨r.val + 1, hr⟩ =
      -edgeSin G ⟨r.val + 1, hr⟩ ρ (G.L ⟨r.val + 1, hr⟩) := by
  have hne : (⟨r.val + 1, hr⟩ : Fin M) ≠ r := by
    intro h
    exact Nat.succ_ne_self r.val (congrArg Fin.val h)
  simp [hr, hne]

/-- Vanishing of off-bidiagonal entries of $\mathbf{A}(\rho)$ in row $r$ ($r + 1 < M$). -/
theorem directSystemMatrix_apply_eq_zero {M : ℕ} (G : StarGraphData M) (ρ : ℂ) {r j : Fin M}
    (hr : r.val + 1 < M) (hjr : j ≠ r) (hsucc : j.val ≠ r.val + 1) :
    directSystemMatrix G ρ r j = 0 := by
  rw [directSystemMatrix_apply G ρ]; simp [hr, hjr, hsucc]

/-- Entry $S'_j(\rho, L_j)$ of $\mathbf{A}(\rho)$ in the final Kirchhoff–Neumann row
($r + 1 = M$). -/
theorem directSystemMatrix_apply_last {M : ℕ} (G : StarGraphData M) (ρ : ℂ) {r : Fin M}
    (hr : r.val + 1 = M) (j : Fin M) :
    directSystemMatrix G ρ r j = edgeSinDeriv G j ρ (G.L j) := by
  have hnot : ¬ (r.val + 1 < M) := by omega
  rw [directSystemMatrix_apply G ρ]; simp [hnot]

/-- Action of a continuity row $r$ ($r + 1 < M$) of $\mathbf{A}(\rho)$ on a vector $c$:
$(\mathbf{A}(\rho) c)_r = S_r(\rho, L_r) c_r - S_{r+1}(\rho, L_{r+1}) c_{r+1}$. -/
theorem mulVec_directSystemMatrix_of_lt {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (c : Fin M → ℂ)
    {r : Fin M} (hr : r.val + 1 < M) :
    ((directSystemMatrix G ρ).mulVec c) r =
      edgeSin G r ρ (G.L r) * c r -
        edgeSin G ⟨r.val + 1, hr⟩ ρ (G.L ⟨r.val + 1, hr⟩) * c ⟨r.val + 1, hr⟩ := by
  let r' : Fin M := ⟨r.val + 1, hr⟩
  have hr'_ne : r' ≠ r := fun h ↦ Nat.succ_ne_self r.val (congrArg Fin.val h)
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have hmem' : r' ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hr'_ne, Finset.mem_univ r'⟩
  rw [← Finset.add_sum_erase _ _ hmem']
  have hrest : ∑ j ∈ (Finset.univ.erase r).erase r', directSystemMatrix G ρ r j * c j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjr' : j ≠ r' := (Finset.mem_erase.mp hj).1
    have hjr : j ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hval : j.val ≠ r.val + 1 := fun hv ↦ hjr' (Fin.ext hv)
    rw [directSystemMatrix_apply_eq_zero G ρ hr hjr hval, zero_mul]
  rw [hrest, add_zero, directSystemMatrix_apply_diag G ρ hr,
    directSystemMatrix_apply_superdiag G ρ hr]
  ring

/-- Action of the final Kirchhoff–Neumann row ($r + 1 = M$) of $\mathbf{A}(\rho)$ on a vector $c$:
$(\mathbf{A}(\rho) c)_r = \sum_{j=1}^M S'_j(\rho, L_j) c_j$. -/
theorem mulVec_directSystemMatrix_last {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (c : Fin M → ℂ)
    {r : Fin M} (hr : r.val + 1 = M) :
    ((directSystemMatrix G ρ).mulVec c) r =
      ∑ j : Fin M, edgeSinDeriv G j ρ (G.L j) * c j := by
  simp only [Matrix.mulVec, dotProduct, directSystemMatrix_apply_last G ρ hr]

/-! ### Right-hand side vectors $\mathbf{b}_i(\rho)$ and row display formulas -/

/-- Right-hand side vector $\mathbf{b}_i(\rho) \in \mathbb{C}^M$ of the linear algebraic system
$\mathbf{A}(\rho) \overrightarrow{\mathbf{M}}_i(\rho^2) = \mathbf{b}_i(\rho)$ determining the
$i$-th row of the Weyl matrix. -/
def directRhs {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (i : Fin M) : Fin M → ℂ :=
  fun r ↦
    if r.val + 1 < M then
      (if r.val + 1 = i.val then edgePhi G i ρ (G.L i) else 0) -
        (if r = i then edgePhi G i ρ (G.L i) else 0)
    else
      -edgePhiDeriv G i ρ (G.L i)

/-- Explicit vector formula for `directRhs`. -/
theorem directRhs_def {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (i : Fin M) :
    directRhs G ρ i = fun r ↦
      if r.val + 1 < M then
        (if r.val + 1 = i.val then edgePhi G i ρ (G.L i) else 0) -
          (if r = i then edgePhi G i ρ (G.L i) else 0)
      else
        -edgePhiDeriv G i ρ (G.L i) := by rfl

/-- Entry $r$ of the right-hand side vector $\mathbf{b}_i(\rho)$. -/
@[simp] theorem directRhs_apply {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (i r : Fin M) :
    directRhs G ρ i r =
      if r.val + 1 < M then
        (if r.val + 1 = i.val then edgePhi G i ρ (G.L i) else 0) -
          (if r = i then edgePhi G i ρ (G.L i) else 0)
      else
        -edgePhiDeriv G i ρ (G.L i) := by rfl

/-- Continuity-row entry ($r + 1 < M$) of $\mathbf{b}_i(\rho)$. -/
theorem directRhs_apply_of_lt {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (i : Fin M) {r : Fin M}
    (hr : r.val + 1 < M) :
    directRhs G ρ i r =
      (if r.val + 1 = i.val then edgePhi G i ρ (G.L i) else 0) -
        (if r = i then edgePhi G i ρ (G.L i) else 0) := by
  rw [directRhs_apply G ρ]; simp [hr]

/-- Final Kirchhoff–Neumann entry ($r + 1 = M$) of $\mathbf{b}_i(\rho)$, equal to
$-\varphi'_i(\rho, L_i)$. -/
theorem directRhs_apply_last {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (i : Fin M) {r : Fin M}
    (hr : r.val + 1 = M) :
    directRhs G ρ i r = -edgePhiDeriv G i ρ (G.L i) := by
  have hnot : ¬ (r.val + 1 < M) := by omega
  rw [directRhs_apply G ρ]; simp [hnot]

/-- First entry $-\varphi_1(\rho, L_1)$ of the first-row right-hand side $\mathbf{b}_1(\rho)$ when
$M \ge 2$. -/
theorem directRhs_first_row_zero {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (hM : 2 ≤ M) :
    let i₀ : Fin M := ⟨0, by omega⟩
    directRhs G ρ i₀ i₀ = -edgePhi G i₀ ρ (G.L i₀) := by
  intro i₀
  have hlt : i₀.val + 1 < M := by dsimp [i₀]; omega
  simp [i₀, hlt]

/-- Vanishing of intermediate continuity entries ($0 < r < M - 1$) of the first-row right-hand side
$\mathbf{b}_1(\rho)$. -/
theorem directRhs_first_row_mid {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (hM : 2 ≤ M) {r : Fin M}
    (hr0 : 0 < r.val) (hrM : r.val + 1 < M) :
    directRhs G ρ ⟨0, by omega⟩ r = 0 := by
  have hne : r ≠ ⟨0, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  simp [hrM, hne]

/-- Final entry $-\varphi'_1(\rho, L_1)$ of the first-row right-hand side $\mathbf{b}_1(\rho)$ when
$M \ge 2$. -/
theorem directRhs_first_row_last {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (hM : 2 ≤ M) :
    let i₀ : Fin M := ⟨0, by omega⟩
    let r_last : Fin M := ⟨M - 1, by omega⟩
    directRhs G ρ i₀ r_last = -edgePhiDeriv G i₀ ρ (G.L i₀) := by
  intro i₀ r_last
  exact directRhs_apply_last G ρ i₀ (by dsimp [r_last]; omega)

/-- Complete piecewise characterization of the first-row right-hand side vector
$\mathbf{b}_1(\rho) = (-\varphi_1(\rho, L_1), 0, \dots, 0, -\varphi'_1(\rho, L_1))^T$ for
$M \ge 2$. -/
theorem directRhs_first_row_eq {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (hM : 2 ≤ M) (r : Fin M) :
    let i₀ : Fin M := ⟨0, by omega⟩
    directRhs G ρ i₀ r =
      if r.val = 0 then -edgePhi G i₀ ρ (G.L i₀)
      else if r.val + 1 < M then 0
      else -edgePhiDeriv G i₀ ρ (G.L i₀) := by
  intro i₀
  by_cases hr0 : r.val = 0
  · have hreq : r = i₀ := Fin.ext hr0
    subst hreq
    simpa [i₀] using directRhs_first_row_zero G ρ hM
  · by_cases hrM : r.val + 1 < M
    · simp only [hr0, hrM, ↓reduceIte]
      exact directRhs_first_row_mid G ρ hM (Nat.pos_of_ne_zero hr0) hrM
    · have hlast : r.val + 1 = M := by have := r.isLt; omega
      simp only [hr0, hrM, ↓reduceIte]
      exact directRhs_apply_last G ρ i₀ hlast

/-- Entry $\varphi_i(\rho, L_i)$ at position $r = i - 1$ ($r + 1 = i$) of the right-hand side
$\mathbf{b}_i(\rho)$. -/
theorem directRhs_interior_row_pred {M : ℕ} (G : StarGraphData M) (ρ : ℂ) {i r : Fin M}
    (hri : r.val + 1 = i.val) :
    directRhs G ρ i r = edgePhi G i ρ (G.L i) := by
  have hne : r ≠ i := fun h ↦ by have := congrArg Fin.val h; omega
  simp only [directRhs_apply, hri, i.isLt, hne, ↓reduceIte, sub_zero]

/-- Explicit $(i - 1)$-th entry $\varphi_i(\rho, L_i)$ of the right-hand side $\mathbf{b}_i(\rho)$
for $0 < i$. -/
theorem directRhs_interior_row_sub_one {M : ℕ} (G : StarGraphData M) (ρ : ℂ) {i : Fin M}
    (hi0 : 0 < i.val) :
    directRhs G ρ i ⟨i.val - 1, by omega⟩ = edgePhi G i ρ (G.L i) :=
  directRhs_interior_row_pred G ρ (by dsimp; omega)

/-- Entry $-\varphi_i(\rho, L_i)$ at position $r = i$ of the interior-row right-hand side
$\mathbf{b}_i(\rho)$ ($i + 1 < M$). -/
theorem directRhs_interior_row_self {M : ℕ} (G : StarGraphData M) (ρ : ℂ) {i : Fin M}
    (hiM : i.val + 1 < M) :
    directRhs G ρ i i = -edgePhi G i ρ (G.L i) := by
  have hsucc : i.val + 1 ≠ i.val := by omega
  simp only [directRhs_apply G ρ, hiM, hsucc, ↓reduceIte, zero_sub]

/-- Vanishing of continuity entries of an interior-row right-hand side $\mathbf{b}_i(\rho)$ away
from positions $i - 1$ and $i$. -/
theorem directRhs_interior_row_other {M : ℕ} (G : StarGraphData M) (ρ : ℂ) {i r : Fin M}
    (hrM : r.val + 1 < M) (hri : r.val + 1 ≠ i.val) (hne : r ≠ i) :
    directRhs G ρ i r = 0 := by
  rw [directRhs_apply G ρ]; simp [hrM, hri, hne]

/-- Final entry $-\varphi'_i(\rho, L_i)$ of an interior-row right-hand side $\mathbf{b}_i(\rho)$. -/
theorem directRhs_interior_row_last {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (i : Fin M) :
    have : 0 < M := Nat.zero_lt_of_lt i.isLt
    directRhs G ρ i ⟨M - 1, by omega⟩ = -edgePhiDeriv G i ρ (G.L i) := by
  have : 0 < M := Nat.zero_lt_of_lt i.isLt
  exact directRhs_apply_last G ρ i (by dsimp; omega)

/-- Complete piecewise characterization of the right-hand side vector
$\mathbf{b}_i(\rho) = (0, \dots, 0, \varphi_i(\rho, L_i), -\varphi_i(\rho, L_i), 0, \dots,
-\varphi'_i(\rho, L_i))^T$ for $i + 1 < M$. -/
theorem directRhs_interior_row_eq {M : ℕ} (G : StarGraphData M) (ρ : ℂ) {i : Fin M}
    (hiM : i.val + 1 < M) (r : Fin M) :
    directRhs G ρ i r =
      if r.val + 1 = i.val then edgePhi G i ρ (G.L i)
      else if r = i then -edgePhi G i ρ (G.L i)
      else if r.val + 1 < M then 0
      else -edgePhiDeriv G i ρ (G.L i) := by
  by_cases hri : r.val + 1 = i.val
  · simp only [hri, ↓reduceIte]
    exact directRhs_interior_row_pred G ρ hri
  · by_cases hne : r = i
    · subst hne
      simp only [hri, ↓reduceIte]
      exact directRhs_interior_row_self G ρ hiM
    · by_cases hrM : r.val + 1 < M
      · simp only [hri, hne, hrM, ↓reduceIte]
        exact directRhs_interior_row_other G ρ hrM hri hne
      · have hlast : r.val + 1 = M := by have := r.isLt; omega
        simp only [hri, hne, hrM, ↓reduceIte]
        exact directRhs_apply_last G ρ i hlast

/-- Penultimate entry $\varphi_M(\rho, L_M)$ at position $r = M - 2$ of the last-row right-hand
side $\mathbf{b}_M(\rho)$ when $M \ge 2$. -/
theorem directRhs_last_row_penult {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (hM : 2 ≤ M) :
    let i_last : Fin M := ⟨M - 1, by omega⟩
    let r_penult : Fin M := ⟨M - 2, by omega⟩
    directRhs G ρ i_last r_penult = edgePhi G i_last ρ (G.L i_last) := by
  intro i_last r_penult
  exact directRhs_interior_row_pred G ρ (by dsimp [r_penult, i_last]; omega)

/-- Vanishing of leading continuity entries ($r + 2 < M$) of the last-row right-hand side
$\mathbf{b}_M(\rho)$ when $M \ge 2$. -/
theorem directRhs_last_row_lt {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (hM : 2 ≤ M) {r : Fin M}
    (hr : r.val + 2 < M) :
    directRhs G ρ ⟨M - 1, by omega⟩ r = 0 := by
  let i_last : Fin M := ⟨M - 1, by omega⟩
  have hrM : r.val + 1 < M := by omega
  have hri : r.val + 1 ≠ i_last.val := by dsimp [i_last]; omega
  have hne : r ≠ i_last := fun h ↦ by
    have := congrArg Fin.val h; dsimp [i_last] at this; omega
  exact directRhs_interior_row_other G ρ hrM hri hne

/-- Final entry $-\varphi'_M(\rho, L_M)$ of the last-row right-hand side $\mathbf{b}_M(\rho)$ when
$M \ge 2$. -/
theorem directRhs_last_row_last {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (hM : 2 ≤ M) :
    let i_last : Fin M := ⟨M - 1, by omega⟩
    directRhs G ρ i_last i_last = -edgePhiDeriv G i_last ρ (G.L i_last) := by
  intro i_last
  exact directRhs_apply_last G ρ i_last (by dsimp [i_last]; omega)

/-- Complete piecewise characterization of the last-row right-hand side vector
$\mathbf{b}_M(\rho) = (0, \dots, 0, \varphi_M(\rho, L_M), -\varphi'_M(\rho, L_M))^T$ for
$M \ge 2$. -/
theorem directRhs_last_row_eq {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (hM : 2 ≤ M) (r : Fin M) :
    let i_last : Fin M := ⟨M - 1, by omega⟩
    directRhs G ρ i_last r =
      if r.val + 2 < M then 0
      else if r.val + 1 = M - 1 then edgePhi G i_last ρ (G.L i_last)
      else -edgePhiDeriv G i_last ρ (G.L i_last) := by
  intro i_last
  by_cases hr2 : r.val + 2 < M
  · simp only [hr2, ↓reduceIte]
    exact directRhs_last_row_lt G ρ hM hr2
  · by_cases hr1 : r.val + 1 = M - 1
    · have hreq : r = ⟨M - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [hr2, hr1, ↓reduceIte]
      rw [hreq]
      exact directRhs_last_row_penult G ρ hM
    · have hlast : r.val + 1 = M := by have := r.isLt; omega
      simp only [hr2, hr1, ↓reduceIte]
      exact directRhs_apply_last G ρ i_last hlast

/-! ### Equivalence between `IsWeylMatrixAt` and the direct linear systems -/

private lemma forall_eq_of_consec_eq {M : ℕ} {v : Fin M → ℂ} :
    (∀ (r : Fin M) (hr : r.val + 1 < M), v r = v ⟨r.val + 1, hr⟩) ↔
      ∀ j k : Fin M, v j = v k := by
  refine ⟨fun hconsec j k ↦ ?_, fun hall r hr ↦ hall r ⟨r.val + 1, hr⟩⟩
  have hpos : 0 < M := Nat.zero_lt_of_lt j.isLt
  have hzero : ∀ (n : ℕ) (hn : n < M), v ⟨0, hpos⟩ = v ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn1
      have hn : n < M := Nat.lt_of_succ_lt hn1
      exact (ih hn).trans (hconsec ⟨n, hn⟩ hn1)
  exact (hzero j.val j.isLt).symm.trans (hzero k.val k.isLt)

/-- A matrix $W$ satisfies the Weyl-matrix vertex conditions `IsWeylMatrixAt G ρ W` if and only if
each row $W_i$ solves the linear algebraic system
$\mathbf{A}(\rho) W_i = \mathbf{b}_i(\rho)$. -/
theorem isWeylMatrixAt_iff_directSystem {M : ℕ} (G : StarGraphData M) (ρ : ℂ)
    (W : Matrix (Fin M) (Fin M) ℂ) :
    IsWeylMatrixAt G ρ W ↔
      ∀ i : Fin M, (directSystemMatrix G ρ).mulVec (W i) = directRhs G ρ i := by
  rw [isWeylMatrixAt_iff]
  let v : Fin M → Fin M → ℂ := fun i j ↦
    (if j = i then edgePhi G i ρ (G.L i) else 0) + W i j * edgeSin G j ρ (G.L j)
  have hcont_iff : (∀ i j : Fin M, j ≠ i →
        edgePhi G i ρ (G.L i) + W i i * edgeSin G i ρ (G.L i) =
          W i j * edgeSin G j ρ (G.L j)) ↔
      ∀ i : Fin M, ∀ (r : Fin M) (hr : r.val + 1 < M), v i r = v i ⟨r.val + 1, hr⟩ := by
    refine ⟨fun h i ↦ forall_eq_of_consec_eq.mpr fun j k ↦ ?_,
      fun h i j hji ↦ ?_⟩
    · have hvj : v i j = v i i := by
        by_cases hji : j = i
        · subst hji; rfl
        · dsimp [v]; simp only [hji, ↓reduceIte, zero_add]; exact (h i j hji).symm
      have hvk : v i k = v i i := by
        by_cases hki : k = i
        · subst hki; rfl
        · dsimp [v]; simp only [hki, ↓reduceIte, zero_add]; exact (h i k hki).symm
      exact hvj.trans hvk.symm
    · have hall := forall_eq_of_consec_eq.mp (h i) i j
      dsimp [v] at hall
      simpa only [↓reduceIte, hji, zero_add] using hall
  rw [hcont_iff]
  refine ⟨fun ⟨hcont, hkn⟩ i ↦ funext fun r ↦ ?_, fun hsys ↦ ⟨fun i r hr ↦ ?_, fun i ↦ ?_⟩⟩
  · by_cases hr : r.val + 1 < M
    · rw [mulVec_directSystemMatrix_of_lt G ρ (W i) hr, directRhs_apply_of_lt G ρ i hr]
      have hvr := hcont i r hr
      dsimp [v] at hvr
      simp only [Fin.ext_iff] at hvr ⊢
      linear_combination hvr
    · have hlast : r.val + 1 = M := by have := r.isLt; omega
      rw [mulVec_directSystemMatrix_last G ρ (W i) hlast, directRhs_apply_last G ρ i hlast]
      have hcomm : (∑ j : Fin M, edgeSinDeriv G j ρ (G.L j) * W i j) =
          ∑ j : Fin M, W i j * edgeSinDeriv G j ρ (G.L j) :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hcomm]
      linear_combination hkn i
  · have hrow := congrFun (hsys i) r
    rw [mulVec_directSystemMatrix_of_lt G ρ (W i) hr, directRhs_apply_of_lt G ρ i hr] at hrow
    dsimp [v]
    simp only [Fin.ext_iff] at hrow ⊢
    linear_combination hrow
  · have hpos : 0 < M := Nat.zero_lt_of_lt i.isLt
    let r_last : Fin M := ⟨M - 1, by omega⟩
    have hlast : r_last.val + 1 = M := by dsimp [r_last]; omega
    have hrow := congrFun (hsys i) r_last
    rw [mulVec_directSystemMatrix_last G ρ (W i) hlast, directRhs_apply_last G ρ i hlast] at hrow
    have hcomm : (∑ j : Fin M, W i j * edgeSinDeriv G j ρ (G.L j)) =
        ∑ j : Fin M, edgeSinDeriv G j ρ (G.L j) * W i j :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hcomm]
    linear_combination hrow

/-- First-row linear algebraic system $\mathbf{A}(\rho) \overrightarrow{\mathbf{M}}_1(\rho^2) =
(-\varphi_1(\rho, L_1), 0, \dots, 0, -\varphi'_1(\rho, L_1))^T$ for $M \ge 2$. -/
theorem directSystem_first_row {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    {W : Matrix (Fin M) (Fin M) ℂ} (hW : IsWeylMatrixAt G ρ W) (hM : 2 ≤ M) (r : Fin M) :
    let i₀ : Fin M := ⟨0, by omega⟩
    ((directSystemMatrix G ρ).mulVec (W i₀)) r =
      if r.val = 0 then -edgePhi G i₀ ρ (G.L i₀)
      else if r.val + 1 < M then 0
      else -edgePhiDeriv G i₀ ρ (G.L i₀) := by
  intro i₀
  rw [congrFun ((isWeylMatrixAt_iff_directSystem G ρ W).mp hW i₀) r]
  exact directRhs_first_row_eq G ρ hM r

/-- Interior-row linear algebraic system $\mathbf{A}(\rho) \overrightarrow{\mathbf{M}}_i(\rho^2) =
(0, \dots, 0, \varphi_i(\rho, L_i), -\varphi_i(\rho, L_i), 0, \dots, -\varphi'_i(\rho, L_i))^T$
for $i + 1 < M$, with $\varphi_i(\rho, L_i)$ at the $(i - 1)$-th entry when $0 < i$. -/
theorem directSystem_interior_row {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    {W : Matrix (Fin M) (Fin M) ℂ} (hW : IsWeylMatrixAt G ρ W) {i : Fin M}
    (hiM : i.val + 1 < M) (r : Fin M) :
    ((directSystemMatrix G ρ).mulVec (W i)) r =
      if r.val + 1 = i.val then edgePhi G i ρ (G.L i)
      else if r = i then -edgePhi G i ρ (G.L i)
      else if r.val + 1 < M then 0
      else -edgePhiDeriv G i ρ (G.L i) := by
  rw [congrFun ((isWeylMatrixAt_iff_directSystem G ρ W).mp hW i) r]
  exact directRhs_interior_row_eq G ρ hiM r

/-- Last-row linear algebraic system $\mathbf{A}(\rho) \overrightarrow{\mathbf{M}}_M(\rho^2) =
(0, \dots, 0, \varphi_M(\rho, L_M), -\varphi'_M(\rho, L_M))^T$ for $M \ge 2$. -/
theorem directSystem_last_row {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    {W : Matrix (Fin M) (Fin M) ℂ} (hW : IsWeylMatrixAt G ρ W) (hM : 2 ≤ M) (r : Fin M) :
    let i_last : Fin M := ⟨M - 1, by omega⟩
    ((directSystemMatrix G ρ).mulVec (W i_last)) r =
      if r.val + 2 < M then 0
      else if r.val + 1 = M - 1 then edgePhi G i_last ρ (G.L i_last)
      else -edgePhiDeriv G i_last ρ (G.L i_last) := by
  intro i_last
  rw [congrFun ((isWeylMatrixAt_iff_directSystem G ρ W).mp hW i_last) r]
  exact directRhs_last_row_eq G ρ hM r

/-! ### Non-singularity of $\mathbf{A}(\rho)$ and constructive Weyl matrix $\mathbf{M}(\rho^2)$ -/

/-- For non-real spectral parameter $\lambda = \rho^2 \notin \mathbb{R}$, the edge Dirichlet
fundamental solution $S_i(\rho, x)$ does not vanish at the endpoint $x = L_i$. -/
theorem edgeSin_end_ne_zero_of_sq_im_ne_zero {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    (hρ : (ρ ^ 2).im ≠ 0) (i : Fin M) :
    edgeSin G i ρ (G.L i) ≠ 0 := by
  intro hS
  let G₂ : StarGraphData 2 := ⟨fun _ ↦ G.L i, fun _ ↦ G.hL i, fun _ ↦ G.q i, fun _ ↦ G.hq i⟩
  let u : Fin 2 → ℝ → ℂ := fun k x ↦ if k = 0 then edgeSin G i ρ x else -edgeSin G i ρ x
  let u' : Fin 2 → ℝ → ℂ := fun k x ↦
    if k = 0 then edgeSinDeriv G i ρ x else -edgeSinDeriv G i ρ x
  have hsin := isEdgeCaratheodorySol_sinSol (G.hL i) (G.hq i) ρ
  have hedge : ∀ k : Fin 2, IsEdgeCaratheodorySol (G₂.q k) (G₂.L k) (ρ ^ 2) (u k) (u' k) := by
    intro k
    by_cases hk : k = 0
    · have hu_eq : u k = SturmLiouville.sinSol (G.q i) ρ := by ext x; simp [u, hk]
      have hu'_eq : u' k = SturmLiouville.sinDeriv (G.q i) ρ := by ext x; simp [u', hk]
      rw [hu_eq, hu'_eq]
      exact hsin
    · have hu_eq : u k = (-1 : ℂ) • SturmLiouville.sinSol (G.q i) ρ := by ext x; simp [u, hk]
      have hu'_eq : u' k = (-1 : ℂ) • SturmLiouville.sinDeriv (G.q i) ρ := by ext x; simp [u', hk]
      rw [hu_eq, hu'_eq]
      exact hsin.smul (-1)
  have hsol : IsGraphSolution G₂ (ρ ^ 2) u u' := by
    rw [isGraphSolution_iff, isGraphContinuous_iff]
    refine ⟨hedge, ⟨fun k ↦ (hedge k).continuousOn (G₂.hL k), fun j k ↦ ?_⟩, ?_⟩
    · have hv : ∀ m : Fin 2, u m (G₂.L m) = 0 := fun m ↦ by
        by_cases hm : m = 0 <;> simp only [u, G₂, hm, ↓reduceIte, hS, neg_zero]
      rw [hv j, hv k]
    · rw [satisfiesKirchhoffNeumann_iff_sum_eq_zero, Fin.sum_univ_two]
      simp [u', G₂]
  have hbdry : ∀ k : Fin 2, u k 0 = 0 := fun k ↦ by
    by_cases hk : k = 0 <;> simp [u, hk]
  have hderiv0 := eq_zero_deriv_of_isGraphSolution_of_im_ne_zero hρ hsol hbdry 0 0
    ⟨le_rfl, (G.hL i).le⟩
  simp [u'] at hderiv0

/-- For $\lambda = \rho^2 \notin \mathbb{R}$, the homogeneous linear system $\mathbf{A}(\rho) c = 0$
has only the trivial solution $c = 0$. -/
theorem mulVec_directSystemMatrix_eq_zero_iff {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    (hρ : (ρ ^ 2).im ≠ 0) (c : Fin M → ℂ) :
    (directSystemMatrix G ρ).mulVec c = 0 ↔ c = 0 := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ by rw [hc, Matrix.mulVec_zero]⟩
  let u : Fin M → ℝ → ℂ := fun j x ↦ c j • SturmLiouville.sinSol (G.q j) ρ x
  let u' : Fin M → ℝ → ℂ := fun j x ↦ c j • SturmLiouville.sinDeriv (G.q j) ρ x
  have hedge : ∀ j : Fin M, IsEdgeCaratheodorySol (G.q j) (G.L j) (ρ ^ 2) (u j) (u' j) :=
    fun j ↦ (isEdgeCaratheodorySol_sinSol (G.hL j) (G.hq j) ρ).smul (c j)
  have hsol : IsGraphSolution G (ρ ^ 2) u u' := by
    rw [isGraphSolution_iff, isGraphContinuous_iff]
    refine ⟨hedge, ⟨fun j ↦ (hedge j).continuousOn (G.hL j), ?_⟩, ?_⟩
    · refine forall_eq_of_consec_eq.mp fun r hr ↦ ?_
      have hrow := congrFun hc r
      rw [mulVec_directSystemMatrix_of_lt G ρ c hr, Pi.zero_apply] at hrow
      dsimp [u]
      simp only [← edgeSin_def]
      linear_combination hrow
    · rw [satisfiesKirchhoffNeumann_iff_sum_eq_zero]
      by_cases hM : M = 0
      · subst hM; simp
      · let r_last : Fin M := ⟨M - 1, by omega⟩
        have hlast : r_last.val + 1 = M := by dsimp [r_last]; omega
        have hrow := congrFun hc r_last
        rw [mulVec_directSystemMatrix_last G ρ c hlast, Pi.zero_apply] at hrow
        have hcongr : (∑ j : Fin M, u' j (G.L j)) =
            ∑ j : Fin M, edgeSinDeriv G j ρ (G.L j) * c j :=
          Finset.sum_congr rfl fun j _ ↦ by
            dsimp [u']; simp only [← edgeSinDeriv_def]; ring
        rw [hcongr, hrow]
  have hbdry : ∀ j : Fin M, u j 0 = 0 := fun j ↦ by simp [u]
  have hu0 := eq_zero_of_isGraphSolution_of_im_ne_zero hρ hsol hbdry
  ext j
  simp only [Pi.zero_apply]
  have hend := hu0 j (G.L j) ⟨(G.hL j).le, le_rfl⟩
  dsimp [u] at hend
  have hs_ne : SturmLiouville.sinSol (G.q j) ρ (G.L j) ≠ 0 := by
    simpa using edgeSin_end_ne_zero_of_sq_im_ne_zero hρ j
  exact (mul_eq_zero.mp hend).resolve_right hs_ne

/-- Injectivity of `c ↦ (directSystemMatrix G ρ).mulVec c` for $\rho^2 \notin \mathbb{R}$. -/
theorem mulVec_directSystemMatrix_injective {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    (hρ : (ρ ^ 2).im ≠ 0) :
    Function.Injective (directSystemMatrix G ρ).mulVec := by
  intro c₁ c₂ h
  have hsub : (directSystemMatrix G ρ).mulVec (c₁ - c₂) = 0 := by
    rw [Matrix.mulVec_sub, h, sub_self]
  exact sub_eq_zero.mp ((mulVec_directSystemMatrix_eq_zero_iff hρ (c₁ - c₂)).mp hsub)

/-- Invertibility of the direct-problem matrix $\mathbf{A}(\rho)$ in $M_M(\mathbb{C})$ for
$\rho^2 \notin \mathbb{R}$. -/
theorem isUnit_directSystemMatrix {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    (hρ : (ρ ^ 2).im ≠ 0) :
    IsUnit (directSystemMatrix G ρ) :=
  Matrix.mulVec_injective_iff_isUnit.mp (mulVec_directSystemMatrix_injective hρ)

/-- Non-vanishing unit determinant of the direct-problem matrix $\mathbf{A}(\rho)$ for
$\rho^2 \notin \mathbb{R}$. -/
theorem isUnit_det_directSystemMatrix {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    (hρ : (ρ ^ 2).im ≠ 0) :
    IsUnit (directSystemMatrix G ρ).det :=
  (Matrix.isUnit_iff_isUnit_det (directSystemMatrix G ρ)).mp (isUnit_directSystemMatrix hρ)

/-- Nonzero determinant $\det \mathbf{A}(\rho) \ne 0$ for $\rho^2 \notin \mathbb{R}$. -/
theorem det_directSystemMatrix_ne_zero {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    (hρ : (ρ ^ 2).im ≠ 0) :
    (directSystemMatrix G ρ).det ≠ 0 :=
  (isUnit_det_directSystemMatrix hρ).ne_zero

/-- The Weyl matrix $\mathbf{M}(\rho^2)$ of the quantum star graph $G$ at spectral parameter
$\rho$, constructed row by row via $\overrightarrow{\mathbf{M}}_i(\rho^2) =
\mathbf{A}(\rho)^{-1} \mathbf{b}_i(\rho)$. -/
def weylMatrix {M : ℕ} (G : StarGraphData M) (ρ : ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j ↦ ((directSystemMatrix G ρ)⁻¹.mulVec (directRhs G ρ i)) j

/-- Explicit matrix formula for `weylMatrix`. -/
theorem weylMatrix_def {M : ℕ} (G : StarGraphData M) (ρ : ℂ) :
    weylMatrix G ρ =
      Matrix.of fun i j ↦ ((directSystemMatrix G ρ)⁻¹.mulVec (directRhs G ρ i)) j := by rfl

/-- Entry $(i, j)$ of the Weyl matrix $\mathbf{M}(\rho^2)$. -/
@[simp] theorem weylMatrix_apply {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (i j : Fin M) :
    weylMatrix G ρ i j = ((directSystemMatrix G ρ)⁻¹.mulVec (directRhs G ρ i)) j := by rfl

/-- Row $i$ of `weylMatrix G ρ` equals $\mathbf{A}(\rho)^{-1} \mathbf{b}_i(\rho)$. -/
theorem weylMatrix_row {M : ℕ} (G : StarGraphData M) (ρ : ℂ) (i : Fin M) :
    weylMatrix G ρ i = (directSystemMatrix G ρ)⁻¹.mulVec (directRhs G ρ i) := by
  ext j; exact weylMatrix_apply G ρ i j

/-- For $\rho^2 \notin \mathbb{R}$, each row of `weylMatrix G ρ` solves the direct-problem linear
system $\mathbf{A}(\rho) \overrightarrow{\mathbf{M}}_i(\rho^2) = \mathbf{b}_i(\rho)$. -/
theorem directSystemMatrix_mulVec_weylMatrix_row {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    (hρ : (ρ ^ 2).im ≠ 0) (i : Fin M) :
    (directSystemMatrix G ρ).mulVec (weylMatrix G ρ i) = directRhs G ρ i := by
  rw [weylMatrix_row, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_directSystemMatrix hρ), Matrix.one_mulVec]

/-- Constructive existence of the Weyl matrix: for $\rho^2 \notin \mathbb{R}$, `weylMatrix G ρ`
satisfies the vertex continuity and Kirchhoff–Neumann system `IsWeylMatrixAt G ρ`. -/
theorem isWeylMatrixAt_weylMatrix {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    (hρ : (ρ ^ 2).im ≠ 0) :
    IsWeylMatrixAt G ρ (weylMatrix G ρ) :=
  (isWeylMatrixAt_iff_directSystem G ρ (weylMatrix G ρ)).mpr
    (directSystemMatrix_mulVec_weylMatrix_row hρ)

/-- Uniqueness of the Weyl matrix with respect to the canonical construction: for
$\rho^2 \notin \mathbb{R}$, any matrix $W$ satisfying `IsWeylMatrixAt G ρ W` equals
`weylMatrix G ρ`. -/
theorem eq_weylMatrix_of_isWeylMatrixAt {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    (hρ : (ρ ^ 2).im ≠ 0) {W : Matrix (Fin M) (Fin M) ℂ} (hW : IsWeylMatrixAt G ρ W) :
    W = weylMatrix G ρ :=
  unique_isWeylMatrixAt hρ hW (isWeylMatrixAt_weylMatrix hρ)

/-- Exact characterization `IsWeylMatrixAt G ρ W ↔ W = weylMatrix G ρ` for
$\rho^2 \notin \mathbb{R}$. -/
theorem isWeylMatrixAt_iff_eq_weylMatrix {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    (hρ : (ρ ^ 2).im ≠ 0) (W : Matrix (Fin M) (Fin M) ℂ) :
    IsWeylMatrixAt G ρ W ↔ W = weylMatrix G ρ :=
  ⟨eq_weylMatrix_of_isWeylMatrixAt hρ, fun h ↦ h ▸ isWeylMatrixAt_weylMatrix hρ⟩

/-- Symmetry $\mathbf{M}(\rho^2)^T = \mathbf{M}(\rho^2)$ of the canonical Weyl matrix for
$\rho^2 \notin \mathbb{R}$. -/
theorem isSymm_weylMatrix {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    (hρ : (ρ ^ 2).im ≠ 0) :
    (weylMatrix G ρ).IsSymm :=
  isSymm_of_isWeylMatrixAt (isWeylMatrixAt_weylMatrix hρ)

/-- Entrywise symmetry $\mathbf{M}_{i j}(\rho^2) = \mathbf{M}_{j i}(\rho^2)$ of the Weyl matrix
for $\rho^2 \notin \mathbb{R}$. -/
theorem weylMatrix_apply_comm {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    (hρ : (ρ ^ 2).im ≠ 0) (i j : Fin M) :
    weylMatrix G ρ i j = weylMatrix G ρ j i :=
  (isSymm_weylMatrix hρ).apply j i

/-- Canonical Dirichlet-to-Neumann representation on the quantum star graph for
$\rho^2 \notin \mathbb{R}$: for any boundary Dirichlet data $f \in \mathbb{C}^M$, the Weyl-basis
superposition $u_f = \sum_{i=1}^M f_i w_i$ solves $-u'' + q u = \rho^2 u$ on $G$ with
$u_f(\gamma_j) = f_j$ and $\partial u_f(\gamma_j) = (\mathbf{M}(\rho^2) f)_j$. -/
theorem dirichletToNeumann_weylMatrix_canonical {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    (hρ : (ρ ^ 2).im ≠ 0) (f : Fin M → ℂ) :
    let u := ∑ i : Fin M, f i • weylSolution G ρ (weylMatrix G ρ) i
    let u' := ∑ i : Fin M, f i • weylSolutionDeriv G ρ (weylMatrix G ρ) i
    IsGraphSolution G (ρ ^ 2) u u' ∧
      (∀ j : Fin M, u j 0 = f j) ∧
      (∀ j : Fin M, u' j 0 = ((weylMatrix G ρ).mulVec f) j) :=
  dirichletToNeumann_weylMatrix_mulVec (isWeylMatrixAt_weylMatrix hρ) f

/-- Canonical Dirichlet-to-Neumann map for arbitrary Carathéodory graph solutions at
$\rho^2 \notin \mathbb{R}$: every graph solution $(u, u')$ with boundary values $u_j(0) = f_j$
satisfies $u'_j(0) = (\mathbf{M}(\rho^2) f)_j$. -/
theorem dirichletToNeumann_of_isGraphSolution_canonical {M : ℕ} {G : StarGraphData M} {ρ : ℂ}
    (hρ : (ρ ^ 2).im ≠ 0) {u u' : Fin M → ℝ → ℂ} (hsol : IsGraphSolution G (ρ ^ 2) u u')
    {f : Fin M → ℂ} (hf : ∀ j : Fin M, u j 0 = f j) :
    ∀ j : Fin M, u' j 0 = ((weylMatrix G ρ).mulVec f) j :=
  dirichletToNeumann_of_isGraphSolution hρ (isWeylMatrixAt_weylMatrix hρ) hsol hf

end Papers.arxiv_2210_15536
