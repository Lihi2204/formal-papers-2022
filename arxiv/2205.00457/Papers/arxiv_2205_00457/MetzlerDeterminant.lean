module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Ide, Takashi Komatsu, Norio Konno,
   Iwao Sato, "Metzler/Zeta Correspondence", arXiv:2205.00457, https://arxiv.org/abs/2205.00457,
   DOI: https://doi.org/10.1016/j.disc.2023.113418. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Determinant Formula for the SIS Metzler Matrix of a Digraph

This module formalizes the digraph matrix algebra, the Masuda–Preciado–Ogura SIS Metzler
matrix, the Weinstein–Aronszajn identity, the non-backtracking matrix decomposition, and the
sharp characteristic determinant reduction of Sections 4 and 5 of Ide, Komatsu, Konno, and Sato,
*Metzler/Zeta Correspondence* (`arXiv:2205.00457`).

## Main declarations

- `headIncidenceMatrix`, `tailIncidenceMatrix`, `incidenceMatrix`, `nonBacktrackingMatrix`,
  `arcReversalMatrix`: terminus-arc incidence matrix $K = C_+$, origin-arc incidence matrix
  $L = C_-$, incidence matrix $C = K - L$, non-backtracking matrix $H$, and arc-reversal
  involution matrix $J$ of a finite digraph $D$.
- `infectionMatrix`, `recoveryMatrix`, `arcInfectionDiag`, `arcOriginRecovDiag`,
  `arcTargetRecovDiag`, `sisMetzlerMatrix`, `isMetzler_sisMetzlerMatrix`: inhomogeneous SIS
  infection and recovery rate matrices $B, \mathbf{D}, B', D'_1, D'_2$, the block matrix
  $\mathcal{A}$, and proof that $\mathcal{A}$ is Metzler over $\mathbb{R}$ for nonnegative rates.
- `weinsteinAronszajn_det_one_sub`: the Weinstein–Aronszajn identity
  $\det(I_r - A B) = \det(I_s - B A)$ over any commutative ring.
- `nonBacktrackingMatrix_eq`, `transpose_nonBacktrackingMatrix_eq`: the non-backtracking matrix
  identities $H = K^T L - J$ and $H^T = L^T K - J$.
- `arcGamma`, `arcEpsilon`, `arcPairPoly`, `asymArcs`, `symArcs`, `symArcPairs`, `pairPoly`,
  `asymAdjMatrix`, `symAdjMatrix`, `symReturnDiag`, `sisClearedPolyMatrix`,
  `det_one_sub_smul_sisMetzlerMatrix_poly`, `det_one_sub_smul_sisMetzlerMatrix`: sharp repaired
  cleared-denominator polynomial and field characteristic determinant formulas for
  $\det(I_{N+M} - u \mathcal{A})$.
- Companion `MetzlerDeterminantErrata` module (`erratum2_pole_directedCycle3`,
  `erratum2_extra_neg_u_symmetricK2`, `erratum2_swapped_transpose_threeVertexDigraph`):
  compiling counterexamples on connected loopless digraphs with positive rates demonstrating the
  three discrepancies in the unguarded determinant formula.

## Source correspondence

- `main.tex`:
  - Section 4 (lines 331–401): `incidenceMatrix` ($C$), `nonBacktrackingMatrix` ($H$),
    `sisMetzlerMatrix` ($\mathcal{A}$), `isMetzler_sisMetzlerMatrix`, and
    `weinsteinAronszajn_det_one_sub` (Theorem 4).
  - Section 5 (lines 404–883): `headIncidenceMatrix` ($K$), `tailIncidenceMatrix` ($L$),
    `arcReversalMatrix` ($J$), `nonBacktrackingMatrix_eq` (Proposition 1), and
    `det_one_sub_smul_sisMetzlerMatrix_poly` / `det_one_sub_smul_sisMetzlerMatrix` (sharp
    repaired Theorem 5).

## Formalization Notes

- **Erratum 2 (Three discrepancies in the general digraph determinant formula)**:
  1. *Unguarded division by zero*: the rational matrices $A_{\mathrm{nsym}}$, $A_{\mathrm{sym}}$,
     and $\tilde{D}$ divide by $1 + \gamma_e u$ and $G_k$, which vanish at $u = -1/3$ on the
     directed $3$-cycle $C_3$ with $\beta = 1, \delta = 1$, whereas
     $\det(I_6 - (-1/3)\mathcal{A}) = 1/729$ (`erratum2_pole_directedCycle3`).
  2. *Extra $-u$ factor in $\tilde{D}$*: omitting the minus sign on the off-diagonal blocks of
     $(I_M + u(JB' + E))^{-1}$ and multiplying $\tilde{D}_{uu}$ by an extra $-u$ factor yields
     $-u^3$ instead of $+u^2$ in $u^2 \tilde{D}$, giving $39$ instead of $63$ on the symmetric
     digraph of $K_2$ at $\beta = 1, \delta = 1, u = 1$ (`erratum2_extra_neg_u_symmetricK2`).
  3. *Swapped transposes on $A_{\mathrm{nsym}}$ and $A_{\mathrm{sym}}$*: the two displays of the
     determinant identity place the transpose first on $A_{\mathrm{nsym}}$ and then on
     $A_{\mathrm{sym}}$, whereas $(A_{\mathrm{sym}})_{uv}$ already indexes $\beta_{(v, u)}$ and
     requires no transpose; both displays evaluate to $2280$ instead of $2361$ on a $3$-vertex
     connected digraph combining an asymmetric cycle with a heterogeneous symmetric pair
     (`erratum2_swapped_transpose_threeVertexDigraph`).
-/

@[expose] public section

namespace Papers.arxiv_2205_00457

open Finset Matrix
open scoped BigOperators

/-- Finite type structure on `D.arcSet` induced by a finite vertex type `V` and decidable
adjacency `D.Adj`. -/
scoped instance instFintypeArcSet {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    Fintype D.arcSet :=
  Subtype.fintype fun p : V × V ↦ D.Adj p.1 p.2

/-! ### 1. Digraph Incidence, Non-Backtracking, and Arc-Reversal Matrices -/

section DigraphMatrices
variable {V : Type*} [DecidableEq V]

/-- Terminus-arc (head) incidence matrix $K = C_+ \in R^{V \times A(D)}$ of a digraph $D$, with
$K_{u,e} = 1$ if $t(e) = u$ and $0$ otherwise. -/
def headIncidenceMatrix (D : Digraph V) (R : Type*) [Zero R] [One R] : Matrix V D.arcSet R :=
  fun u e ↦ if e.1.2 = u then 1 else 0
/-- Definitional unfolding of `headIncidenceMatrix`. -/
lemma headIncidenceMatrix_def (D : Digraph V) (R : Type*) [Zero R] [One R] :
    headIncidenceMatrix D R = fun u e ↦ if e.1.2 = u then 1 else 0 := rfl
/-- Entry evaluation for `headIncidenceMatrix`. -/
@[simp] theorem headIncidenceMatrix_apply (D : Digraph V) (R : Type*) [Zero R] [One R]
    (u : V) (e : D.arcSet) :
    headIncidenceMatrix D R u e = if e.1.2 = u then 1 else 0 := rfl

/-- Origin-arc (tail) incidence matrix $L = C_- \in R^{V \times A(D)}$ of a digraph $D$, with
$L_{u,e} = 1$ if $o(e) = u$ and $0$ otherwise. -/
def tailIncidenceMatrix (D : Digraph V) (R : Type*) [Zero R] [One R] : Matrix V D.arcSet R :=
  fun u e ↦ if e.1.1 = u then 1 else 0
/-- Definitional unfolding of `tailIncidenceMatrix`. -/
lemma tailIncidenceMatrix_def (D : Digraph V) (R : Type*) [Zero R] [One R] :
    tailIncidenceMatrix D R = fun u e ↦ if e.1.1 = u then 1 else 0 := rfl
/-- Entry evaluation for `tailIncidenceMatrix`. -/
@[simp] theorem tailIncidenceMatrix_apply (D : Digraph V) (R : Type*) [Zero R] [One R]
    (u : V) (e : D.arcSet) :
    tailIncidenceMatrix D R u e = if e.1.1 = u then 1 else 0 := rfl

/-- Vertex-arc incidence matrix $C = K - L \in R^{V \times A(D)}$ of a digraph $D$. For any
non-loop arc $e$, $C_{u,e} = 1$ when $t(e) = u$, $-1$ when $o(e) = u$, and $0$ otherwise. -/
def incidenceMatrix (D : Digraph V) (R : Type*) [Ring R] : Matrix V D.arcSet R :=
  headIncidenceMatrix D R - tailIncidenceMatrix D R
/-- Definitional unfolding of `incidenceMatrix`. -/
lemma incidenceMatrix_def (D : Digraph V) (R : Type*) [Ring R] :
    incidenceMatrix D R = headIncidenceMatrix D R - tailIncidenceMatrix D R := rfl
/-- Entry evaluation for `incidenceMatrix`. -/
@[simp] theorem incidenceMatrix_apply (D : Digraph V) (R : Type*) [Ring R]
    (u : V) (e : D.arcSet) :
    incidenceMatrix D R u e = (if e.1.2 = u then 1 else 0) - (if e.1.1 = u then 1 else 0) := rfl

/-- Over $\mathbb{R}$, for a loopless digraph $D$, the head incidence matrix equals the entrywise
positive part $K_{u,e} = \max(C_{u,e}, 0)$ of the incidence matrix. -/
theorem headIncidenceMatrix_eq_max_incidenceMatrix {D : Digraph V} (hloop : D.IsLoopless)
    (u : V) (e : D.arcSet) :
    headIncidenceMatrix D ℝ u e = max (incidenceMatrix D ℝ u e) 0 := by
  simp only [headIncidenceMatrix_apply, incidenceMatrix_apply]
  split_ifs with h2 h1
  · exact (hloop.ne_of_adj e.2 (h1.trans h2.symm)).elim
  all_goals norm_num

/-- Over $\mathbb{R}$, for a loopless digraph $D$, the tail incidence matrix equals the entrywise
negative part $L_{u,e} = \max(-C_{u,e}, 0)$ of the incidence matrix. -/
theorem tailIncidenceMatrix_eq_max_neg_incidenceMatrix {D : Digraph V} (hloop : D.IsLoopless)
    (u : V) (e : D.arcSet) :
    tailIncidenceMatrix D ℝ u e = max (-incidenceMatrix D ℝ u e) 0 := by
  simp only [tailIncidenceMatrix_apply, incidenceMatrix_apply]
  split_ifs with h1 h2
  · exact (hloop.ne_of_adj e.2 (h1.trans h2.symm)).elim
  all_goals norm_num

/-- Non-backtracking (edge) matrix $H \in R^{A(D) \times A(D)}$ of a digraph $D$, with
$H_{e,f} = 1$ if $t(e) = o(f)$ and $f \neq e^{-1}$, and $0$ otherwise. -/
def nonBacktrackingMatrix (D : Digraph V) (R : Type*) [Zero R] [One R] :
    Matrix D.arcSet D.arcSet R :=
  fun e f ↦ if e.1.2 = f.1.1 ∧ f.1 ≠ (e.1.2, e.1.1) then 1 else 0
/-- Definitional unfolding of `nonBacktrackingMatrix`. -/
lemma nonBacktrackingMatrix_def (D : Digraph V) (R : Type*) [Zero R] [One R] :
    nonBacktrackingMatrix D R = fun e f ↦ if e.1.2 = f.1.1 ∧ f.1 ≠ (e.1.2, e.1.1) then 1 else 0 :=
  rfl
/-- Entry evaluation for `nonBacktrackingMatrix`. -/
@[simp] theorem nonBacktrackingMatrix_apply (D : Digraph V) (R : Type*) [Zero R] [One R]
    (e f : D.arcSet) :
    nonBacktrackingMatrix D R e f = if e.1.2 = f.1.1 ∧ f.1 ≠ (e.1.2, e.1.1) then 1 else 0 := rfl

/-- Arc-reversal matrix $J \in R^{A(D) \times A(D)}$ of a digraph $D$, with $J_{e,f} = 1$ if
$f = e^{-1}$ (i.e. $f = (t(e), o(e))$) and $0$ otherwise. -/
def arcReversalMatrix (D : Digraph V) (R : Type*) [Zero R] [One R] :
    Matrix D.arcSet D.arcSet R :=
  fun e f ↦ if f.1 = (e.1.2, e.1.1) then 1 else 0
/-- Definitional unfolding of `arcReversalMatrix`. -/
lemma arcReversalMatrix_def (D : Digraph V) (R : Type*) [Zero R] [One R] :
    arcReversalMatrix D R = fun e f ↦ if f.1 = (e.1.2, e.1.1) then 1 else 0 := rfl
/-- Entry evaluation for `arcReversalMatrix`. -/
@[simp] theorem arcReversalMatrix_apply (D : Digraph V) (R : Type*) [Zero R] [One R]
    (e f : D.arcSet) :
    arcReversalMatrix D R e f = if f.1 = (e.1.2, e.1.1) then 1 else 0 := rfl

/-- The arc-reversal matrix $J$ is symmetric: $J^T = J$. -/
@[simp] theorem transpose_arcReversalMatrix (D : Digraph V) (R : Type*) [Zero R] [One R] :
    (arcReversalMatrix D R)ᵀ = arcReversalMatrix D R := by
  ext e f
  simp only [transpose_apply, arcReversalMatrix_apply]
  have hiff : e.1 = (f.1.2, f.1.1) ↔ f.1 = (e.1.2, e.1.1) := by
    constructor <;> intro h <;> ext <;> simp [h]
  simp [hiff]
end DigraphMatrices

/-! ### 2. SIS Rate Matrices and the Masuda–Preciado–Ogura Metzler Matrix -/

section SISMatrices
variable {V : Type*}

/-- Vertex-indexed infection rate matrix $B \in R^{V \times V}$ with $B_{u,v} = \beta_{(u,v)}$ for
$(u,v) \in A(D)$ and $0$ otherwise. -/
def infectionMatrix (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [Zero R] (β : D.arcSet → R) :
    Matrix V V R :=
  fun u v ↦ if h : D.Adj u v then β ⟨(u, v), h⟩ else 0
/-- Definitional unfolding of `infectionMatrix`. -/
lemma infectionMatrix_def (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [Zero R]
    (β : D.arcSet → R) :
    infectionMatrix D β = fun u v ↦ if h : D.Adj u v then β ⟨(u, v), h⟩ else 0 := rfl
/-- Entry evaluation for `infectionMatrix`. -/
@[simp] theorem infectionMatrix_apply (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [Zero R]
    (β : D.arcSet → R) (u v : V) :
    infectionMatrix D β u v = if h : D.Adj u v then β ⟨(u, v), h⟩ else 0 := rfl

/-- Diagonal recovery rate matrix $\mathbf{D} = \mathrm{diag}(\delta_v)_{v \in V}$. -/
def recoveryMatrix [DecidableEq V] {R : Type*} [Zero R] (δ : V → R) : Matrix V V R :=
  Matrix.diagonal δ
/-- Definitional unfolding of `recoveryMatrix`. -/
lemma recoveryMatrix_def [DecidableEq V] {R : Type*} [Zero R] (δ : V → R) :
    recoveryMatrix δ = Matrix.diagonal δ := rfl

/-- Diagonal arc infection rate matrix $B' = \mathrm{diag}(\beta_e)_{e \in A(D)}$. -/
def arcInfectionDiag (D : Digraph V) [DecidableEq V] {R : Type*} [Zero R] (β : D.arcSet → R) :
    Matrix D.arcSet D.arcSet R :=
  Matrix.diagonal β
/-- Definitional unfolding of `arcInfectionDiag`. -/
lemma arcInfectionDiag_def (D : Digraph V) [DecidableEq V] {R : Type*} [Zero R]
    (β : D.arcSet → R) :
    arcInfectionDiag D β = Matrix.diagonal β := rfl

/-- Diagonal arc-origin recovery rate matrix
$D'_1 = \mathrm{diag}(\delta_{o(e)})_{e \in A(D)}$. -/
def arcOriginRecovDiag (D : Digraph V) [DecidableEq V] {R : Type*} [Zero R] (δ : V → R) :
    Matrix D.arcSet D.arcSet R :=
  Matrix.diagonal fun e : D.arcSet ↦ δ e.1.1
/-- Definitional unfolding of `arcOriginRecovDiag`. -/
lemma arcOriginRecovDiag_def (D : Digraph V) [DecidableEq V] {R : Type*} [Zero R] (δ : V → R) :
    arcOriginRecovDiag D δ = Matrix.diagonal fun e : D.arcSet ↦ δ e.1.1 := rfl

/-- Diagonal arc-target recovery rate matrix
$D'_2 = \mathrm{diag}(\delta_{t(e)})_{e \in A(D)}$. -/
def arcTargetRecovDiag (D : Digraph V) [DecidableEq V] {R : Type*} [Zero R] (δ : V → R) :
    Matrix D.arcSet D.arcSet R :=
  Matrix.diagonal fun e : D.arcSet ↦ δ e.1.2
/-- Definitional unfolding of `arcTargetRecovDiag`. -/
lemma arcTargetRecovDiag_def (D : Digraph V) [DecidableEq V] {R : Type*} [Zero R] (δ : V → R) :
    arcTargetRecovDiag D δ = Matrix.diagonal fun e : D.arcSet ↦ δ e.1.2 := rfl

/-- The $(N + M) \times (N + M)$ Masuda–Preciado–Ogura SIS Metzler matrix
$\mathcal{A} = \begin{bmatrix} -\mathbf{D} & K B' \\
  D'_2 L^T & H^T B' - B' - D'_1 - D'_2 \end{bmatrix}$
on `V ⊕ D.arcSet`. -/
def sisMetzlerMatrix (D : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    {R : Type*} [Ring R] (δ : V → R) (β : D.arcSet → R) :
    Matrix (V ⊕ D.arcSet) (V ⊕ D.arcSet) R :=
  Matrix.fromBlocks
    (-recoveryMatrix δ)
    (headIncidenceMatrix D R * arcInfectionDiag D β)
    (arcTargetRecovDiag D δ * (tailIncidenceMatrix D R)ᵀ)
    ((nonBacktrackingMatrix D R)ᵀ * arcInfectionDiag D β - arcInfectionDiag D β -
      arcOriginRecovDiag D δ - arcTargetRecovDiag D δ)

/-- Definitional unfolding of `sisMetzlerMatrix`. -/
lemma sisMetzlerMatrix_def (D : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    {R : Type*} [Ring R] (δ : V → R) (β : D.arcSet → R) :
    sisMetzlerMatrix D δ β =
      Matrix.fromBlocks
        (-recoveryMatrix δ)
        (headIncidenceMatrix D R * arcInfectionDiag D β)
        (arcTargetRecovDiag D δ * (tailIncidenceMatrix D R)ᵀ)
        ((nonBacktrackingMatrix D R)ᵀ * arcInfectionDiag D β - arcInfectionDiag D β -
          arcOriginRecovDiag D δ - arcTargetRecovDiag D δ) := rfl

@[simp] theorem headIncidenceMatrix_mul_arcInfectionDiag [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [Semiring R]
    (β : D.arcSet → R) (u : V) (e : D.arcSet) :
    (headIncidenceMatrix D R * arcInfectionDiag D β) u e =
      if e.1.2 = u then β e else 0 := by
  simp only [arcInfectionDiag_def, mul_diagonal, headIncidenceMatrix_apply]
  split_ifs <;> simp

@[simp] theorem arcTargetRecovDiag_mul_transpose_tailIncidenceMatrix [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [Semiring R]
    (δ : V → R) (e : D.arcSet) (u : V) :
    (arcTargetRecovDiag D δ * (tailIncidenceMatrix D R)ᵀ) e u =
      if e.1.1 = u then δ e.1.2 else 0 := by
  simp only [arcTargetRecovDiag_def, diagonal_mul, transpose_apply, tailIncidenceMatrix_apply]
  split_ifs <;> simp

@[simp] theorem transpose_nonBacktrackingMatrix_mul_arcInfectionDiag [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [Semiring R]
    (β : D.arcSet → R) (e f : D.arcSet) :
    ((nonBacktrackingMatrix D R)ᵀ * arcInfectionDiag D β) e f =
      if f.1.2 = e.1.1 ∧ e.1 ≠ (f.1.2, f.1.1) then β f else 0 := by
  simp only [arcInfectionDiag_def, mul_diagonal, transpose_apply, nonBacktrackingMatrix_apply]
  split_ifs <;> simp

/-- Over $\mathbb{R}$, the SIS matrix $\mathcal{A}$ is Metzler (all off-diagonal entries are
nonnegative) whenever all recovery rates $\delta_v$ and infection rates $\beta_e$ are
nonnegative. -/
theorem isMetzler_sisMetzlerMatrix [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {δ : V → ℝ} {β : D.arcSet → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (hβ : ∀ e, 0 ≤ β e) :
    (sisMetzlerMatrix D δ β).IsMetzler := by
  intro i j hij
  rcases i with u | e <;> rcases j with v | f
  · have huv : u ≠ v := fun h ↦ hij (congrArg Sum.inl h)
    simp [sisMetzlerMatrix, recoveryMatrix, huv]
  · simp only [sisMetzlerMatrix, fromBlocks_apply₁₂,
      headIncidenceMatrix_mul_arcInfectionDiag]
    split_ifs
    · exact hβ f
    · exact le_rfl
  · simp only [sisMetzlerMatrix, fromBlocks_apply₂₁,
      arcTargetRecovDiag_mul_transpose_tailIncidenceMatrix]
    split_ifs
    · exact hδ e.1.2
    · exact le_rfl
  · have hef : e ≠ f := fun h ↦ hij (congrArg Sum.inr h)
    simp only [sisMetzlerMatrix, fromBlocks_apply₂₂, Matrix.sub_apply]
    rw [transpose_nonBacktrackingMatrix_mul_arcInfectionDiag]
    simp only [arcInfectionDiag, arcOriginRecovDiag, arcTargetRecovDiag,
      diagonal_apply_ne _ hef, sub_zero]
    split_ifs
    · exact hβ f
    · exact le_rfl
end SISMatrices

/-! ### 3. Theorem 4 (Weinstein–Aronszajn) and Proposition 1 -/

section Theorem4AndProposition1
/-- **Theorem 4 (Weinstein–Aronszajn identity)**: for any $r \times s$ matrix $A$ and
$s \times r$ matrix $B$ over a commutative ring $R$, $\det(I_r - A B) = \det(I_s - B A)$. -/
theorem weinsteinAronszajn_det_one_sub {m n R : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing R]
    (A : Matrix m n R) (B : Matrix n m R) :
    (1 - A * B).det = (1 - B * A).det :=
  Matrix.det_one_sub_mul_comm A B

/-- Entry formula for $K^T L \in R^{A(D) \times A(D)}$: $(K^T L)_{e,f} = 1$ if $t(e) = o(f)$ and
$0$ otherwise. -/
theorem transpose_headIncidenceMatrix_mul_tailIncidenceMatrix
    {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (R : Type*) [Semiring R]
    (e f : D.arcSet) :
    ((headIncidenceMatrix D R)ᵀ * tailIncidenceMatrix D R) e f =
      if e.1.2 = f.1.1 then 1 else 0 := by
  simp only [Matrix.mul_apply, transpose_apply, headIncidenceMatrix_apply,
    tailIncidenceMatrix_apply]
  have hterm : ∀ u : V,
      (if e.1.2 = u then (1 : R) else 0) * (if f.1.1 = u then 1 else 0) =
        if u = e.1.2 then (if e.1.2 = f.1.1 then 1 else 0) else 0 := by
    intro u
    by_cases h1 : e.1.2 = u <;> by_cases h2 : f.1.1 = u
    · simp [h1, h2]
    · simp [h1, h2, Ne.symm h2]
    · simp [h1, h2, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1]
  simp [hterm]

/-- **Proposition 1**: for any finite digraph $D$, the non-backtracking matrix $H$ satisfies
$H = K^T L - J$. -/
theorem nonBacktrackingMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (R : Type*) [Ring R] :
    nonBacktrackingMatrix D R =
      (headIncidenceMatrix D R)ᵀ * tailIncidenceMatrix D R - arcReversalMatrix D R := by
  ext e f
  simp only [nonBacktrackingMatrix_apply, Matrix.sub_apply,
    transpose_headIncidenceMatrix_mul_tailIncidenceMatrix, arcReversalMatrix_apply]
  by_cases h1 : e.1.2 = f.1.1
  · by_cases h2 : f.1 = (e.1.2, e.1.1)
    · rw [ite_eq_right (fun h ↦ h.2 h2), ite_eq_left h1, ite_eq_left h2, sub_self]
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_right h2, sub_zero]
  · have h2 : f.1 ≠ (e.1.2, e.1.1) := fun h ↦ h1 (congrArg Prod.fst h).symm
    rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right h1, ite_eq_right h2, sub_zero]

/-- Transpose form of **Proposition 1**: $H^T = L^T K - J$. -/
theorem transpose_nonBacktrackingMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (R : Type*) [Ring R] :
    (nonBacktrackingMatrix D R)ᵀ =
      (tailIncidenceMatrix D R)ᵀ * headIncidenceMatrix D R - arcReversalMatrix D R := by
  rw [nonBacktrackingMatrix_eq, transpose_sub, transpose_arcReversalMatrix]
  congr 1; ext e f; simp [Matrix.mul_apply, eq_comm]
end Theorem4AndProposition1

/-! ### 4. Sharp Repaired Theorem 5 (Characteristic Determinant Reduction) -/

section Theorem5
variable {V : Type*}

/-- Arc parameter $\gamma_e = \beta_e + \delta_{o(e)} + \delta_{t(e)}$. -/
def arcGamma (D : Digraph V) {R : Type*} [Add R] (δ : V → R) (β : D.arcSet → R)
    (e : D.arcSet) : R :=
  β e + δ e.1.1 + δ e.1.2
/-- Definitional unfolding of `arcGamma`. -/
lemma arcGamma_def (D : Digraph V) {R : Type*} [Add R] (δ : V → R) (β : D.arcSet → R)
    (e : D.arcSet) :
    arcGamma D δ β e = β e + δ e.1.1 + δ e.1.2 := rfl

/-- Arc parameter $\epsilon_e = \delta_{o(e)} + \delta_{t(e)}$. -/
def arcEpsilon (D : Digraph V) {R : Type*} [Add R] (δ : V → R) (e : D.arcSet) : R :=
  δ e.1.1 + δ e.1.2
/-- Definitional unfolding of `arcEpsilon`. -/
lemma arcEpsilon_def (D : Digraph V) {R : Type*} [Add R] (δ : V → R) (e : D.arcSet) :
    arcEpsilon D δ e = δ e.1.1 + δ e.1.2 := rfl

/-- Symmetric pair polynomial $G_e(u) = 1 + (\gamma_e + \gamma_{e^{-1}})u +$
$u^2(\gamma_e \gamma_{e^{-1}} - \beta_e \beta_{e^{-1}})$ associated to an arc $e \in A(D)$ whose
reverse $e^{-1} \in A(D)$. -/
def arcPairPoly (D : Digraph V) {R : Type*} [Ring R] (δ : V → R) (β : D.arcSet → R)
    (e : D.arcSet) (hrev : D.Adj e.1.2 e.1.1) (u : R) : R :=
  1 + (arcGamma D δ β e + arcGamma D δ β ⟨(e.1.2, e.1.1), hrev⟩) * u +
    u ^ 2 * (arcGamma D δ β e * arcGamma D δ β ⟨(e.1.2, e.1.1), hrev⟩ -
      β e * β ⟨(e.1.2, e.1.1), hrev⟩)
/-- Definitional unfolding of `arcPairPoly`. -/
lemma arcPairPoly_def (D : Digraph V) {R : Type*} [Ring R] (δ : V → R) (β : D.arcSet → R)
    (e : D.arcSet) (hrev : D.Adj e.1.2 e.1.1) (u : R) :
    arcPairPoly D δ β e hrev u =
      1 + (arcGamma D δ β e + arcGamma D δ β ⟨(e.1.2, e.1.1), hrev⟩) * u +
        u ^ 2 * (arcGamma D δ β e * arcGamma D δ β ⟨(e.1.2, e.1.1), hrev⟩ -
          β e * β ⟨(e.1.2, e.1.1), hrev⟩) := rfl

/-- Symmetry of `arcPairPoly` under arc reversal $e \leftrightarrow e^{-1}$. -/
theorem arcPairPoly_rev {D : Digraph V} {R : Type*} [CommRing R] (δ : V → R) (β : D.arcSet → R)
    (e : D.arcSet) (hrev : D.Adj e.1.2 e.1.1) (u : R) :
    arcPairPoly D δ β ⟨(e.1.2, e.1.1), hrev⟩ e.2 u = arcPairPoly D δ β e hrev u := by
  unfold arcPairPoly
  ring

/-- Factorization identity
$(1 + \gamma_e u)(1 + \gamma_{e^{-1}} u) - u^2 \beta_e \beta_{e^{-1}} = G_e(u)$. -/
theorem one_add_arcGamma_mul_sub_eq_arcPairPoly {D : Digraph V} {R : Type*} [CommRing R]
    (δ : V → R) (β : D.arcSet → R) (e : D.arcSet) (hrev : D.Adj e.1.2 e.1.1) (u : R) :
    (1 + arcGamma D δ β e * u) * (1 + arcGamma D δ β ⟨(e.1.2, e.1.1), hrev⟩ * u) -
      u ^ 2 * (β e * β ⟨(e.1.2, e.1.1), hrev⟩) = arcPairPoly D δ β e hrev u := by
  simp only [arcPairPoly_def]
  ring

/-- Finset of asymmetric arcs $\{e \in A(D) \mid e^{-1} \notin A(D)\}$ of cardinality $M_0$. -/
def asymArcs [Fintype V] (D : Digraph V) [DecidableRel D.Adj] : Finset D.arcSet :=
  Finset.univ.filter fun e ↦ ¬ D.Adj e.1.2 e.1.1
lemma asymArcs_def [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    asymArcs D = Finset.univ.filter fun e ↦ ¬ D.Adj e.1.2 e.1.1 := rfl

/-- Finset of symmetric arcs $\{e \in A(D) \mid e^{-1} \in A(D)\}$ of cardinality $2 M_1$. -/
def symArcs [Fintype V] (D : Digraph V) [DecidableRel D.Adj] : Finset D.arcSet :=
  Finset.univ.filter fun e ↦ D.Adj e.1.2 e.1.1
lemma symArcs_def [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    symArcs D = Finset.univ.filter fun e ↦ D.Adj e.1.2 e.1.1 := rfl

/-- Finset of unordered symmetric arc pairs $\{\{f_k, f_k^{-1}\}\}$ of cardinality $M_1$,
represented as unordered pairs `s(u, v) : Sym2 V` with `D.Adj u v ∧ D.Adj v u`. -/
def symArcPairs [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] :
    Finset (Sym2 V) :=
  (symArcs D).image fun e ↦ s(e.1.1, e.1.2)
lemma symArcPairs_def [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] :
    symArcPairs D = (symArcs D).image fun e ↦ s(e.1.1, e.1.2) := rfl

/-- Symmetric pair polynomial $G_p(u)$ evaluated on an unordered pair
$p \in \mathrm{Sym}^2(V)$. -/
def pairPoly (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [CommRing R]
    (δ : V → R) (β : D.arcSet → R) (u : R) : Sym2 V → R :=
  Sym2.lift ⟨fun x y ↦
    if h : D.Adj x y ∧ D.Adj y x then arcPairPoly D δ β ⟨(x, y), h.1⟩ h.2 u else 1,
    by
      intro x y
      dsimp only
      by_cases h : D.Adj x y ∧ D.Adj y x
      · have h' : D.Adj y x ∧ D.Adj x y := ⟨h.2, h.1⟩
        rw [dite_eq_left h, dite_eq_left h']
        exact (arcPairPoly_rev δ β ⟨(x, y), h.1⟩ h.2 u).symm
      · have h' : ¬ (D.Adj y x ∧ D.Adj x y) := fun h2 ↦ h ⟨h2.2, h2.1⟩
        rw [dite_eq_right h, dite_eq_right h']⟩

/-- Evaluation of `pairPoly` on an unordered pair `s(x, y)` of mutual arcs. -/
@[simp] theorem pairPoly_mk (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [CommRing R]
    (δ : V → R) (β : D.arcSet → R) (u : R) {x y : V} (hxy : D.Adj x y) (hyx : D.Adj y x) :
    pairPoly D δ β u s(x, y) = arcPairPoly D δ β ⟨(x, y), hxy⟩ hyx u := by
  simp only [pairPoly, Sym2.lift_mk]
  exact dite_eq_left ⟨hxy, hyx⟩

/-- Asymmetric reduced adjacency matrix $A_{\mathrm{nsym}} \in R^{V \times V}$, with
$(A_{\mathrm{nsym}})_{u,v} = \beta_{(v,u)}(1 + \epsilon_{(v,u)} u)/(1 + \gamma_{(v,u)} u)$ when
$(v,u) \in A(D)$ and $(u,v) \notin A(D)$, and $0$ otherwise. -/
def asymAdjMatrix (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [Field R]
    (δ : V → R) (β : D.arcSet → R) (u : R) : Matrix V V R :=
  fun w v ↦ if h : D.Adj v w ∧ ¬ D.Adj w v then
    let e : D.arcSet := ⟨(v, w), h.1⟩
    β e * (1 + arcEpsilon D δ e * u) / (1 + arcGamma D δ β e * u)
  else 0
@[simp] theorem asymAdjMatrix_apply (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [Field R]
    (δ : V → R) (β : D.arcSet → R) (u : R) (w v : V) :
    asymAdjMatrix D δ β u w v = if h : D.Adj v w ∧ ¬ D.Adj w v then
      let e : D.arcSet := ⟨(v, w), h.1⟩
      β e * (1 + arcEpsilon D δ e * u) / (1 + arcGamma D δ β e * u)
    else 0 := rfl

/-- Symmetric reduced adjacency matrix $A_{\mathrm{sym}} \in R^{V \times V}$, with
$(A_{\mathrm{sym}})_{u,v} =
  \beta_{(v,u)}(1 + \gamma_{(u,v)} u)(1 + \epsilon_{(v,u)} u)/G_{(u,v)}(u)$
when $(u,v), (v,u) \in A(D)$, and $0$ otherwise. -/
def symAdjMatrix (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [Field R]
    (δ : V → R) (β : D.arcSet → R) (u : R) : Matrix V V R :=
  fun w v ↦ if h : D.Adj w v ∧ D.Adj v w then
    let e : D.arcSet := ⟨(w, v), h.1⟩
    let erev : D.arcSet := ⟨(v, w), h.2⟩
    β erev * (1 + arcGamma D δ β e * u) * (1 + arcEpsilon D δ erev * u) /
      arcPairPoly D δ β e h.2 u
  else 0
@[simp] theorem symAdjMatrix_apply (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [Field R]
    (δ : V → R) (β : D.arcSet → R) (u : R) (w v : V) :
    symAdjMatrix D δ β u w v = if h : D.Adj w v ∧ D.Adj v w then
      let e : D.arcSet := ⟨(w, v), h.1⟩
      let erev : D.arcSet := ⟨(v, w), h.2⟩
      β erev * (1 + arcGamma D δ β e * u) * (1 + arcEpsilon D δ erev * u) /
        arcPairPoly D δ β e h.2 u
    else 0 := rfl

/-- Diagonal symmetric-return correction matrix $\tilde{D} \in R^{V \times V}$ with
$\tilde{D}_{u,u} =
  \sum_{o(e)=u,\, e^{-1}\in A(D)} \beta_e \beta_{e^{-1}}(1 + \epsilon_e u)/G_e(u)$. -/
def symReturnDiag [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    {R : Type*} [Field R] (δ : V → R) (β : D.arcSet → R) (u : R) : Matrix V V R :=
  Matrix.diagonal fun w : V ↦ ∑ v : V,
    if h : D.Adj w v ∧ D.Adj v w then
      let e : D.arcSet := ⟨(w, v), h.1⟩
      let erev : D.arcSet := ⟨(v, w), h.2⟩
      β e * β erev * (1 + arcEpsilon D δ e * u) / arcPairPoly D δ β e h.2 u
    else 0
lemma symReturnDiag_def [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    {R : Type*} [Field R] (δ : V → R) (β : D.arcSet → R) (u : R) :
    symReturnDiag D δ β u = Matrix.diagonal fun w : V ↦ ∑ v : V,
      if h : D.Adj w v ∧ D.Adj v w then
        let e : D.arcSet := ⟨(w, v), h.1⟩
        let erev : D.arcSet := ⟨(v, w), h.2⟩
        β e * β erev * (1 + arcEpsilon D δ e * u) / arcPairPoly D δ β e h.2 u
      else 0 := rfl

/-- Finset of incoming asymmetric neighbors `{x | D.Adj x w ∧ ¬ D.Adj w x}` of `w`. -/
def inAsymNeighbors [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (w : V) : Finset V :=
  Finset.univ.filter fun x ↦ D.Adj x w ∧ ¬ D.Adj w x
lemma inAsymNeighbors_def [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (w : V) :
    inAsymNeighbors D w = Finset.univ.filter fun x ↦ D.Adj x w ∧ ¬ D.Adj w x := rfl

/-- Finset of symmetric neighbors `{x | D.Adj w x ∧ D.Adj x w}` of `w`. -/
def symNeighbors [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (w : V) : Finset V :=
  Finset.univ.filter fun x ↦ D.Adj w x ∧ D.Adj x w
lemma symNeighbors_def [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (w : V) :
    symNeighbors D w = Finset.univ.filter fun x ↦ D.Adj w x ∧ D.Adj x w := rfl

/-- Row-$w$ asymmetric denominator product
$\prod_{x \in \mathrm{inAsym}(w)} (1 + \gamma_{(x,w)} u)$. -/
def rowAsymDenom [Fintype V] (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [CommRing R]
    (δ : V → R) (β : D.arcSet → R) (u : R) (w : V) : R :=
  ∏ x ∈ inAsymNeighbors D w,
    if h : D.Adj x w then 1 + arcGamma D δ β ⟨(x, w), h⟩ * u else 1
lemma rowAsymDenom_def [Fintype V] (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [CommRing R]
    (δ : V → R) (β : D.arcSet → R) (u : R) (w : V) :
    rowAsymDenom D δ β u w = ∏ x ∈ inAsymNeighbors D w,
      if h : D.Adj x w then 1 + arcGamma D δ β ⟨(x, w), h⟩ * u else 1 := rfl

/-- Row-$w$ symmetric denominator product $\prod_{x \in \mathrm{symNeigh}(w)} G_{\{w,x\}}(u)$. -/
def rowSymDenom [Fintype V] (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [CommRing R]
    (δ : V → R) (β : D.arcSet → R) (u : R) (w : V) : R :=
  ∏ x ∈ symNeighbors D w, pairPoly D δ β u s(w, x)
lemma rowSymDenom_def [Fintype V] (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [CommRing R]
    (δ : V → R) (β : D.arcSet → R) (u : R) (w : V) :
    rowSymDenom D δ β u w = ∏ x ∈ symNeighbors D w, pairPoly D δ β u s(w, x) := rfl

/-- Total row-$w$ denominator polynomial clearing all rational denominators in row $w$ of
$I_N + u\mathbf{D} - u A_{\mathrm{nsym}} - u A_{\mathrm{sym}} + u^2 \tilde{D}$. -/
def rowDenomPoly [Fintype V] (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [CommRing R]
    (δ : V → R) (β : D.arcSet → R) (u : R) (w : V) : R :=
  rowAsymDenom D δ β u w * rowSymDenom D δ β u w
lemma rowDenomPoly_def [Fintype V] (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [CommRing R]
    (δ : V → R) (β : D.arcSet → R) (u : R) (w : V) :
    rowDenomPoly D δ β u w = rowAsymDenom D δ β u w * rowSymDenom D δ β u w := rfl

/-- Cleared-denominator polynomial matrix over any commutative ring $R$ obtained by multiplying
row $w$ of $I_N + u\mathbf{D} - u A_{\mathrm{nsym}} - u A_{\mathrm{sym}} + u^2 \tilde{D}$ by
`rowDenomPoly D δ β u w` and canceling each denominator algebraically. -/
def sisClearedPolyMatrix [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    {R : Type*} [CommRing R] (δ : V → R) (β : D.arcSet → R) (u : R) : Matrix V V R :=
  fun w v ↦
    if w = v then
      rowDenomPoly D δ β u w * (1 + u * δ w) +
        u ^ 2 * rowAsymDenom D δ β u w *
          ∑ x ∈ symNeighbors D w,
            (∏ y ∈ (symNeighbors D w).erase x, pairPoly D δ β u s(w, y)) *
              if h : D.Adj w x ∧ D.Adj x w then
                (let e : D.arcSet := ⟨(w, x), h.1⟩;
                let erev : D.arcSet := ⟨(x, w), h.2⟩;
                β e * β erev * (1 + arcEpsilon D δ e * u))
              else 0
    else if h : D.Adj v w ∧ ¬ D.Adj w v then
      (let e : D.arcSet := ⟨(v, w), h.1⟩;
      -u * (∏ x ∈ (inAsymNeighbors D w).erase v,
              if hx : D.Adj x w then 1 + arcGamma D δ β ⟨(x, w), hx⟩ * u else 1) *
        rowSymDenom D δ β u w * (β e * (1 + arcEpsilon D δ e * u)))
    else if h : D.Adj w v ∧ D.Adj v w then
      (let e : D.arcSet := ⟨(w, v), h.1⟩;
      let erev : D.arcSet := ⟨(v, w), h.2⟩;
      -u * rowAsymDenom D δ β u w *
        (∏ x ∈ (symNeighbors D w).erase v, pairPoly D δ β u s(w, x)) *
        (β erev * (1 + arcGamma D δ β e * u) * (1 + arcEpsilon D δ erev * u)))
    else 0
lemma sisClearedPolyMatrix_def [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    {R : Type*} [CommRing R] (δ : V → R) (β : D.arcSet → R) (u : R) :
    sisClearedPolyMatrix D δ β u = fun w v ↦
      if w = v then
        rowDenomPoly D δ β u w * (1 + u * δ w) +
          u ^ 2 * rowAsymDenom D δ β u w *
            ∑ x ∈ symNeighbors D w,
              (∏ y ∈ (symNeighbors D w).erase x, pairPoly D δ β u s(w, y)) *
                if h : D.Adj w x ∧ D.Adj x w then
                  (let e : D.arcSet := ⟨(w, x), h.1⟩;
                  let erev : D.arcSet := ⟨(x, w), h.2⟩;
                  β e * β erev * (1 + arcEpsilon D δ e * u))
                else 0
      else if h : D.Adj v w ∧ ¬ D.Adj w v then
        (let e : D.arcSet := ⟨(v, w), h.1⟩;
        -u * (∏ x ∈ (inAsymNeighbors D w).erase v,
                if hx : D.Adj x w then 1 + arcGamma D δ β ⟨(x, w), hx⟩ * u else 1) *
          rowSymDenom D δ β u w * (β e * (1 + arcEpsilon D δ e * u)))
      else if h : D.Adj w v ∧ D.Adj v w then
        (let e : D.arcSet := ⟨(w, v), h.1⟩;
        let erev : D.arcSet := ⟨(v, w), h.2⟩;
        -u * rowAsymDenom D δ β u w *
          (∏ x ∈ (symNeighbors D w).erase v, pairPoly D δ β u s(w, x)) *
          (β erev * (1 + arcGamma D δ β e * u) * (1 + arcEpsilon D δ erev * u)))
      else 0 := rfl

/-! #### Internal Algebraic Reduction Lemmas -/

private lemma prod_rowAsymDenom_eq [Fintype V]
    (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [CommRing R]
    (δ : V → R) (β : D.arcSet → R) (u : R) :
    (∏ w : V, rowAsymDenom D δ β u w) =
      ∏ e ∈ asymArcs D, (1 + arcGamma D δ β e * u) := by
  unfold rowAsymDenom asymArcs inAsymNeighbors
  have h1 : (∏ w : V, ∏ x ∈ Finset.univ.filter (fun x ↦ D.Adj x w ∧ ¬ D.Adj w x),
      if h : D.Adj x w then 1 + arcGamma D δ β ⟨(x, w), h⟩ * u else 1) =
      ∏ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ D.Adj p.1 p.2 ∧ ¬ D.Adj p.2 p.1),
        if h : D.Adj p.1 p.2 then 1 + arcGamma D δ β ⟨p, h⟩ * u else 1 := by
    rw [(Finset.prod_sigma Finset.univ
      (fun w ↦ Finset.univ.filter (fun x ↦ D.Adj x w ∧ ¬ D.Adj w x))
      (fun (s : Σ _ : V, V) ↦
        if h : D.Adj s.2 s.1 then 1 + arcGamma D δ β ⟨(s.2, s.1), h⟩ * u else 1)).symm]
    refine Finset.prod_bij (fun (s : Σ _ : V, V) _ ↦ (s.2, s.1))
      (fun s hs ↦ by simpa only [mem_sigma, mem_univ, mem_filter, true_and] using hs)
      (fun s₁ _ s₂ _ h ↦ by
        rcases s₁ with ⟨w₁, x₁⟩; rcases s₂ with ⟨w₂, x₂⟩
        simp only [Prod.mk.injEq] at h; rw [h.1, h.2])
      (fun p hp ↦ by
        simp only [mem_filter, mem_univ, true_and] at hp
        exact ⟨⟨p.2, p.1⟩, by simp [hp], rfl⟩)
      (fun _ _ ↦ rfl)
  rw [h1]
  refine Finset.prod_bij
    (fun (p : V × V) hp ↦ (⟨p, (Finset.mem_filter.mp hp).2.1⟩ : D.arcSet))
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun e he ↦ by
      have hadj : D.Adj e.1.1 e.1.2 := e.2
      exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj,
        (Finset.mem_filter.mp he).2⟩, rfl⟩)
    (fun p hp ↦ by simp only [dite_eq_left, (Finset.mem_filter.mp hp).2.1])

private lemma prod_rowSymDenom_eq [Fintype V] [DecidableEq V]
    {D : Digraph V} (hloop : D.IsLoopless) [DecidableRel D.Adj] {R : Type*} [CommRing R]
    (δ : V → R) (β : D.arcSet → R) (u : R) :
    (∏ w : V, rowSymDenom D δ β u w) =
      (∏ p ∈ symArcPairs D, pairPoly D δ β u p) ^ 2 := by
  have h1 : (∏ w : V, rowSymDenom D δ β u w) =
      ∏ e ∈ symArcs D, pairPoly D δ β u s(e.1.1, e.1.2) := by
    unfold rowSymDenom symNeighbors symArcs
    rw [(Finset.prod_sigma Finset.univ
      (fun w ↦ Finset.univ.filter (fun x ↦ D.Adj w x ∧ D.Adj x w))
      (fun (s : Σ _ : V, V) ↦ pairPoly D δ β u s(s.1, s.2))).symm]
    refine Finset.prod_bij (fun (s : Σ _ : V, V) hs ↦
        (⟨(s.1, s.2), (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2.1⟩ : D.arcSet))
      (fun s hs ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2.2⟩)
      (fun s₁ _ s₂ _ h ↦ by
        have h' : (s₁.1, s₁.2) = (s₂.1, s₂.2) := congrArg Subtype.val h
        rcases s₁ with ⟨w₁, x₁⟩; rcases s₂ with ⟨w₂, x₂⟩
        simp only [Prod.mk.injEq] at h'; rw [h'.1, h'.2])
      (fun e he ↦ by
        have hadj : D.Adj e.1.1 e.1.2 := e.2
        have hrev : D.Adj e.1.2 e.1.1 := (Finset.mem_filter.mp he).2
        exact ⟨⟨e.1.1, e.1.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hrev⟩⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [h1, sq]
  have hfiber : (∏ e ∈ symArcs D, pairPoly D δ β u s(e.1.1, e.1.2)) =
      ∏ p ∈ symArcPairs D, ∏ e ∈ (symArcs D).filter (fun e ↦ s(e.1.1, e.1.2) = p),
        pairPoly D δ β u p := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun e : D.arcSet ↦ s(e.1.1, e.1.2))
      (t := symArcPairs D) (fun e he ↦ Finset.mem_image_of_mem _ he)]
    refine Finset.prod_congr rfl fun p _ ↦ Finset.prod_congr rfl fun e he ↦ ?_
    rw [(Finset.mem_filter.mp he).2]
  rw [hfiber, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp hp
  have hrev₀ : D.Adj e₀.1.2 e₀.1.1 := (Finset.mem_filter.mp he₀).2
  have hne : e₀.1.1 ≠ e₀.1.2 := hloop.ne_of_adj e₀.2
  let e₁ : D.arcSet := ⟨(e₀.1.2, e₀.1.1), hrev₀⟩
  have he₀₁ : e₀ ≠ e₁ := fun h ↦ hne (congrArg (fun a : D.arcSet ↦ a.1.1) h)
  have hfilt :
      (symArcs D).filter (fun e ↦ s(e.1.1, e.1.2) = s(e₀.1.1, e₀.1.2)) = {e₀, e₁} := by
    ext e
    simp only [mem_filter, symArcs, mem_univ, true_and, mem_insert, mem_singleton, Sym2.eq_iff,
      Subtype.ext_iff, Prod.ext_iff, e₁]
    exact ⟨fun ⟨_, h⟩ ↦ h.imp id id, fun h ↦ h.elim
      (fun ⟨h1, h2⟩ ↦ ⟨by rw [h1, h2]; exact hrev₀, Or.inl ⟨h1, h2⟩⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨by rw [h1, h2]; exact e₀.2, Or.inr ⟨h1, h2⟩⟩)⟩
  rw [hfilt, Finset.prod_pair he₀₁]

private lemma sisClearedPolyMatrix_eq_diagonal_mul [Fintype V] [DecidableEq V]
    {D : Digraph V} (hloop : D.IsLoopless) [DecidableRel D.Adj] {R : Type*} [Field R]
    (δ : V → R) (β : D.arcSet → R) (u : R)
    (hγ : ∀ e : D.arcSet, 1 + arcGamma D δ β e * u ≠ 0)
    (hG : ∀ (e : D.arcSet) (hrev : D.Adj e.1.2 e.1.1), arcPairPoly D δ β e hrev u ≠ 0) :
    sisClearedPolyMatrix D δ β u =
      Matrix.diagonal (rowDenomPoly D δ β u) *
        (1 + u • recoveryMatrix δ - u • asymAdjMatrix D δ β u -
          u • symAdjMatrix D δ β u + u ^ 2 • symReturnDiag D δ β u) := by
  ext w v
  simp only [sisClearedPolyMatrix, diagonal_mul, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.smul_apply, recoveryMatrix, diagonal_apply, asymAdjMatrix,
    symAdjMatrix, symReturnDiag, smul_eq_mul]
  by_cases hwv : w = v
  · subst hwv
    have hnot1 : ¬ (D.Adj w w ∧ ¬ D.Adj w w) := fun h ↦ hloop w h.1
    have hnot2 : ¬ (D.Adj w w ∧ D.Adj w w) := fun h ↦ hloop w h.1
    simp only [↓reduceIte, hnot1, hnot2, dite_false, mul_zero, sub_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (symNeighbors D w)) (fun x _ hx ↦ by
          simp only [symNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [hx, dite_false]),
        mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : D.Adj w x ∧ D.Adj x w
      · have hxmem : x ∈ symNeighbors D w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        have hprod : rowSymDenom D δ β u w =
            pairPoly D δ β u s(w, x) *
              ∏ y ∈ (symNeighbors D w).erase x, pairPoly D δ β u s(w, y) :=
          (Finset.mul_prod_erase (symNeighbors D w)
            (fun y ↦ pairPoly D δ β u s(w, y)) hxmem).symm
        have hneG : arcPairPoly D δ β ⟨(w, x), hx.1⟩ hx.2 u ≠ 0 := hG ⟨(w, x), hx.1⟩ hx.2
        rw [dite_eq_left hx, dite_eq_left hx]
        simp only [rowDenomPoly, hprod, pairPoly_mk D δ β u hx.1 hx.2]
        field_simp [hneG]
      · rw [dite_eq_right hx, dite_eq_right hx]; ring
  · simp only [hwv, ↓reduceIte, mul_zero, zero_add]
    by_cases h1 : D.Adj v w ∧ ¬ D.Adj w v
    · have h2 : ¬ (D.Adj w v ∧ D.Adj v w) := fun h ↦ h1.2 h.1
      have hvmem : v ∈ inAsymNeighbors D w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      have hprod : rowAsymDenom D δ β u w =
          (1 + arcGamma D δ β ⟨(v, w), h1.1⟩ * u) *
            ∏ x ∈ (inAsymNeighbors D w).erase v,
              if hx : D.Adj x w then 1 + arcGamma D δ β ⟨(x, w), hx⟩ * u else 1 := by
        have hmul := Finset.mul_prod_erase (inAsymNeighbors D w)
          (fun x ↦ if hx : D.Adj x w then 1 + arcGamma D δ β ⟨(x, w), hx⟩ * u else 1) hvmem
        simpa [rowAsymDenom, h1.1] using hmul.symm
      have hneγ : 1 + u * arcGamma D δ β ⟨(v, w), h1.1⟩ ≠ 0 := by
        rw [mul_comm u]
        exact hγ ⟨(v, w), h1.1⟩
      rw [dite_eq_left h1, dite_eq_left h1, dite_eq_right h2]
      simp only [add_zero, sub_zero, mul_zero, rowDenomPoly, hprod]
      field_simp [hneγ]; ring
    · rw [dite_eq_right h1, dite_eq_right h1]
      by_cases h2 : D.Adj w v ∧ D.Adj v w
      · have hvmem : v ∈ symNeighbors D w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        have hprod : rowSymDenom D δ β u w =
            pairPoly D δ β u s(w, v) *
              ∏ x ∈ (symNeighbors D w).erase v, pairPoly D δ β u s(w, x) :=
          (Finset.mul_prod_erase (symNeighbors D w)
            (fun x ↦ pairPoly D δ β u s(w, x)) hvmem).symm
        have hneG : arcPairPoly D δ β ⟨(w, v), h2.1⟩ h2.2 u ≠ 0 := hG ⟨(w, v), h2.1⟩ h2.2
        rw [dite_eq_left h2, dite_eq_left h2]
        simp only [add_zero, sub_zero, mul_zero,
          rowDenomPoly, hprod, pairPoly_mk D δ β u h2.1 h2.2]
        field_simp [hneG]; ring
      · rw [dite_eq_right h2, dite_eq_right h2]; ring

/-! #### Explicit Inverse and Determinant of `I_M + u • (J * B' + E)` -/

private noncomputable def resolventArcMatrix [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [Field R]
    (δ : V → R) (β : D.arcSet → R) (u : R) :
    Matrix D.arcSet D.arcSet R :=
  fun e f ↦
    if hrev : D.Adj e.1.2 e.1.1 then
      if f = e then
        (1 + arcGamma D δ β ⟨(e.1.2, e.1.1), hrev⟩ * u) / arcPairPoly D δ β e hrev u
      else if f.1 = (e.1.2, e.1.1) then
        -u * β ⟨(e.1.2, e.1.1), hrev⟩ / arcPairPoly D δ β e hrev u
      else 0
    else
      if f = e then (1 + arcGamma D δ β e * u)⁻¹ else 0

private def shiftArcMatrix [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [CommRing R]
    (δ : V → R) (β : D.arcSet → R) (u : R) :
    Matrix D.arcSet D.arcSet R :=
  1 + u • (arcReversalMatrix D R * arcInfectionDiag D β + arcInfectionDiag D β +
    arcOriginRecovDiag D δ + arcTargetRecovDiag D δ)

private lemma shiftArcMatrix_apply [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [CommRing R]
    (δ : V → R) (β : D.arcSet → R) (u : R) (e g : D.arcSet) :
    shiftArcMatrix D δ β u e g =
      (if e = g then 1 + arcGamma D δ β e * u else 0) +
        if g.1 = (e.1.2, e.1.1) then u * β g else 0 := by
  simp only [shiftArcMatrix, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    arcInfectionDiag_def, mul_diagonal, arcReversalMatrix_apply, diagonal_apply,
    arcOriginRecovDiag_def, arcTargetRecovDiag_def, arcGamma_def]
  split_ifs <;> ring

private lemma shiftArcMatrix_mul_resolventArcMatrix [Fintype V] [DecidableEq V]
    {D : Digraph V} (hloop : D.IsLoopless) [DecidableRel D.Adj] {R : Type*} [Field R]
    (δ : V → R) (β : D.arcSet → R) (u : R)
    (hγ : ∀ e : D.arcSet, 1 + arcGamma D δ β e * u ≠ 0)
    (hG : ∀ (e : D.arcSet) (hrev : D.Adj e.1.2 e.1.1), arcPairPoly D δ β e hrev u ≠ 0) :
    shiftArcMatrix D δ β u * resolventArcMatrix D δ β u = 1 := by
  ext e f
  rw [Matrix.mul_apply]
  by_cases hrev : D.Adj e.1.2 e.1.1
  · let erev : D.arcSet := ⟨(e.1.2, e.1.1), hrev⟩
    have herev_ne : erev ≠ e :=
      fun h ↦ hloop.ne_of_adj e.2 (congrArg (fun a : D.arcSet ↦ a.1.1) h).symm
    rw [Finset.sum_eq_add e erev herev_ne.symm
      (fun g _ hge ↦ by
        have hnotrev : g.1 ≠ (e.1.2, e.1.1) := fun h ↦ hge.2 (Subtype.ext h)
        simp [shiftArcMatrix_apply, Ne.symm hge.1, hnotrev])
      (fun h ↦ (h (Finset.mem_univ _)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    have hrev2 : D.Adj erev.1.2 erev.1.1 := e.2
    have hG_rev : arcPairPoly D δ β erev hrev2 u = arcPairPoly D δ β e hrev u :=
      arcPairPoly_rev δ β e hrev u
    have he_not_rev : e.1 ≠ (e.1.2, e.1.1) :=
      fun h ↦ hloop.ne_of_adj e.2 (congrArg Prod.fst h)
    rw [show shiftArcMatrix D δ β u e e = 1 + arcGamma D δ β e * u by
        simp [shiftArcMatrix_apply, he_not_rev],
      show shiftArcMatrix D δ β u e erev = u * β erev by
        simp [shiftArcMatrix_apply, herev_ne.symm, erev]]
    by_cases hfe : f = e
    · subst hfe
      have hres1 : resolventArcMatrix D δ β u f f =
          (1 + arcGamma D δ β erev * u) / arcPairPoly D δ β f hrev u := by
        dsimp only [resolventArcMatrix]
        rw [dite_eq_left hrev, ite_eq_left rfl]
      have hres2 : resolventArcMatrix D δ β u erev f =
          -u * β f / arcPairPoly D δ β f hrev u := by
        dsimp only [resolventArcMatrix, erev]
        rw [dite_eq_left hrev2, ite_eq_right herev_ne.symm, ite_eq_left rfl, hG_rev]
      rw [hres1, hres2, Matrix.one_apply_eq]
      change (1 + arcGamma D δ β f * u) *
          ((1 + arcGamma D δ β erev * u) / arcPairPoly D δ β f hrev u) +
          u * β erev * (-u * β f / arcPairPoly D δ β f hrev u) = 1
      have hpoly := one_add_arcGamma_mul_sub_eq_arcPairPoly δ β f hrev u
      calc
        (1 + arcGamma D δ β f * u) *
            ((1 + arcGamma D δ β erev * u) / arcPairPoly D δ β f hrev u) +
            u * β erev * (-u * β f / arcPairPoly D δ β f hrev u)
            = ((1 + arcGamma D δ β f * u) * (1 + arcGamma D δ β erev * u) -
                u ^ 2 * (β f * β erev)) / arcPairPoly D δ β f hrev u := by ring
        _ = arcPairPoly D δ β f hrev u / arcPairPoly D δ β f hrev u := by rw [hpoly]
        _ = 1 := div_self (hG f hrev)
    · by_cases hferev : f = erev
      · rw [hferev]
        have hres1 : resolventArcMatrix D δ β u e erev =
            -u * β erev / arcPairPoly D δ β e hrev u := by
          dsimp only [resolventArcMatrix]
          rw [dite_eq_left hrev, ite_eq_right herev_ne, ite_eq_left rfl]
        have hres2 : resolventArcMatrix D δ β u erev erev =
            (1 + arcGamma D δ β e * u) / arcPairPoly D δ β e hrev u := by
          dsimp only [resolventArcMatrix, erev]
          rw [dite_eq_left hrev2, ite_eq_left rfl, hG_rev]
        rw [hres1, hres2, Matrix.one_apply_ne herev_ne.symm]
        change (1 + arcGamma D δ β e * u) *
            (-u * β erev / arcPairPoly D δ β e hrev u) +
            u * β erev * ((1 + arcGamma D δ β e * u) / arcPairPoly D δ β e hrev u) = 0
        ring
      · have hf1 : f.1 ≠ (e.1.2, e.1.1) := fun h ↦ hferev (Subtype.ext h)
        have hf2 : f.1 ≠ (erev.1.2, erev.1.1) :=
          fun h ↦ hfe (Subtype.ext (by ext <;> simp [erev, h]))
        have hres1 : resolventArcMatrix D δ β u e f = 0 := by
          dsimp only [resolventArcMatrix]
          rw [dite_eq_left hrev, ite_eq_right hfe, ite_eq_right hf1]
        have hres2 : resolventArcMatrix D δ β u erev f = 0 := by
          dsimp only [resolventArcMatrix, erev]
          rw [dite_eq_left hrev2, ite_eq_right hferev, ite_eq_right hf2]
        rw [hres1, hres2, Matrix.one_apply_ne (Ne.symm hfe)]
        change (1 + arcGamma D δ β e * u) * 0 + u * β erev * 0 = 0
        ring
  · have hg_not_rev : ∀ g : D.arcSet, g.1 ≠ (e.1.2, e.1.1) := fun g h ↦ hrev (by
      have hg : D.Adj g.1.1 g.1.2 := g.2; rw [h] at hg; exact hg)
    rw [Finset.sum_eq_single e (fun g _ hge ↦ by
        simp [shiftArcMatrix_apply, Ne.symm hge, hg_not_rev g])
      (fun h ↦ (h (Finset.mem_univ _)).elim),
      show shiftArcMatrix D δ β u e e = 1 + arcGamma D δ β e * u by
        simp [shiftArcMatrix_apply, hg_not_rev e]]
    by_cases hfe : f = e
    · subst hfe
      simp [resolventArcMatrix, hrev, mul_inv_cancel₀ (hγ f)]
    · have hres : resolventArcMatrix D δ β u e f = 0 := by
        dsimp only [resolventArcMatrix]
        rw [dite_eq_right hrev, ite_eq_right hfe]
      rw [hres, Matrix.one_apply_ne (Ne.symm hfe)]
      change (1 + arcGamma D δ β e * u) * 0 = 0
      ring

private lemma det_shiftArcMatrix [Fintype V] [DecidableEq V]
    {D : Digraph V} (hloop : D.IsLoopless) [DecidableRel D.Adj] {R : Type*} [Field R]
    (δ : V → R) (β : D.arcSet → R) (u : R)
    (hγ : ∀ e : D.arcSet, 1 + arcGamma D δ β e * u ≠ 0) :
    (shiftArcMatrix D δ β u).det =
      (∏ e ∈ asymArcs D, (1 + arcGamma D δ β e * u)) *
        (∏ p ∈ symArcPairs D, pairPoly D δ β u p) := by
  let n := Fintype.card V
  let eV : V ≃ Fin n := Fintype.equivFin V
  let A0 := {e : D.arcSet // ¬ D.Adj e.1.2 e.1.1}
  let P1 := {p : Sym2 V // p ∈ symArcPairs D}
  have horient : ∀ p : P1, ∃ a b : V, p.1 = s(a, b) ∧ eV a < eV b ∧ D.Adj a b ∧ D.Adj b a := by
    rintro ⟨p, hp⟩
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    have hrev : D.Adj e.1.2 e.1.1 := (Finset.mem_filter.mp he).2
    have hne : e.1.1 ≠ e.1.2 := hloop.ne_of_adj e.2
    rcases lt_trichotomy (eV e.1.1) (eV e.1.2) with hlt | heq | hgt
    · exact ⟨e.1.1, e.1.2, rfl, hlt, e.2, hrev⟩
    · exact (hne (eV.injective heq)).elim
    · exact ⟨e.1.2, e.1.1, Sym2.eq_swap, hgt, hrev, e.2⟩
  choose oa ob hp_eq hlt hadj_ab hadj_ba using horient
  let f1 (p : P1) : D.arcSet := ⟨(oa p, ob p), hadj_ab p⟩
  let f2 (p : P1) : D.arcSet := ⟨(ob p, oa p), hadj_ba p⟩
  have hf_inj : ∀ p q : P1, p ≠ q → s(oa p, ob p) ≠ s(oa q, ob q) := by
    intro p q hpq h
    apply hpq
    ext1
    rw [hp_eq p, hp_eq q, h]
  let σ : A0 ⊕ (P1 ⊕ P1) ≃ D.arcSet :=
    { toFun := Sum.elim Subtype.val (Sum.elim f1 f2)
      invFun := fun e ↦
        if hrev : D.Adj e.1.2 e.1.1 then
          let p : P1 := ⟨s(e.1.1, e.1.2), Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrev⟩)⟩
          if eV e.1.1 < eV e.1.2 then Sum.inr (Sum.inl p) else Sum.inr (Sum.inr p)
        else
          Sum.inl ⟨e, hrev⟩
      left_inv := by
        rintro (⟨e, hnot⟩ | (p | p))
        · simp [hnot]
        · have hrev : D.Adj (f1 p).1.2 (f1 p).1.1 := hadj_ba p
          have hp_sub : (⟨s((f1 p).1.1, (f1 p).1.2), Finset.mem_image_of_mem _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrev⟩)⟩ : P1) = p := by
            ext1; exact (hp_eq p).symm
          simp only [Sum.elim_inr, Sum.elim_inl, dite_eq_left, hrev, f1, hlt p, ↓reduceIte]
          congr 2
        · have hrev : D.Adj (f2 p).1.2 (f2 p).1.1 := hadj_ab p
          have hnotlt : ¬ (eV (ob p) < eV (oa p)) := lt_asymm (hlt p)
          have hp_sub : (⟨s((f2 p).1.1, (f2 p).1.2), Finset.mem_image_of_mem _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrev⟩)⟩ : P1) = p := by
            ext1; exact Sym2.eq_swap.trans (hp_eq p).symm
          simp only [Sum.elim_inr, dite_eq_left, hrev, f2, hnotlt, ↓reduceIte]
          congr 2
      right_inv := by
        intro e
        by_cases hrev : D.Adj e.1.2 e.1.1
        · let p : P1 := ⟨s(e.1.1, e.1.2), Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrev⟩)⟩
          have hpair : s(oa p, ob p) = s(e.1.1, e.1.2) := (hp_eq p).symm
          rcases Sym2.eq_iff.mp hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hlt_e : eV e.1.1 < eV e.1.2 := ha ▸ hb ▸ hlt p
            simp only [dite_eq_left, hrev, hlt_e, ↓reduceIte, Sum.elim_inr, Sum.elim_inl, f1]
            ext : 1; exact Prod.ext ha hb
          · have hnotlt : ¬ (eV e.1.1 < eV e.1.2) := by
              rw [← ha, ← hb]; exact lt_asymm (hlt p)
            simp only [dite_eq_left, hrev, hnotlt, ↓reduceIte, Sum.elim_inr, f2]
            ext : 1; exact Prod.ext hb ha
        · simp [hrev] }
  rw [← Matrix.det_submatrix_equiv_self σ]
  let F0 : Matrix A0 A0 R := Matrix.diagonal fun a : A0 ↦ 1 + arcGamma D δ β a.1 * u
  let F1 : Matrix P1 P1 R := Matrix.diagonal fun p : P1 ↦ 1 + arcGamma D δ β (f1 p) * u
  let F2 : Matrix P1 P1 R := Matrix.diagonal fun p : P1 ↦ 1 + arcGamma D δ β (f2 p) * u
  let B1 : Matrix P1 P1 R := Matrix.diagonal fun p : P1 ↦ u * β (f1 p)
  let B2 : Matrix P1 P1 R := Matrix.diagonal fun p : P1 ↦ u * β (f2 p)
  have hf1_eq_f1 : ∀ {p q : P1}, f1 p = f1 q ↔ p = q := fun {p q} ↦ ⟨fun h ↦ by
    have heq := Prod.ext_iff.mp (congrArg Subtype.val h); dsimp [f1] at heq
    exact by_contra fun hpq ↦ hf_inj p q hpq (by rw [heq.1, heq.2]),
    congrArg f1⟩
  have hf2_eq_f2 : ∀ {p q : P1}, f2 p = f2 q ↔ p = q := fun {p q} ↦ ⟨fun h ↦ by
    have heq := Prod.ext_iff.mp (congrArg Subtype.val h); dsimp [f2] at heq
    exact by_contra fun hpq ↦ hf_inj p q hpq (by rw [heq.1, heq.2]),
    congrArg f2⟩
  have hf1_ne_f2 : ∀ p q : P1, f1 p ≠ f2 q := by
    intro p q h
    by_cases hpq : p = q
    · subst hpq; exact hloop.ne_of_adj (hadj_ab p) (congrArg (fun a : D.arcSet ↦ a.1.1) h)
    · have heq : (oa p, ob p) = (ob q, oa q) := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at heq
      exact hf_inj p q hpq (by rw [heq.1, heq.2]; exact Sym2.eq_swap)
  have hf1_rev_f1 : ∀ p q : P1, (f1 q).1 ≠ ((f1 p).1.2, (f1 p).1.1) :=
    fun p q h ↦ hf1_ne_f2 q p (Subtype.ext h)
  have hf2_rev_f2 : ∀ p q : P1, (f2 q).1 ≠ ((f2 p).1.2, (f2 p).1.1) :=
    fun p q h ↦ hf1_ne_f2 p q (Subtype.ext h).symm
  have hf2_rev_f1 : ∀ {p q : P1}, (f2 q).1 = ((f1 p).1.2, (f1 p).1.1) ↔ p = q := fun {p q} ↦
    (Subtype.ext_iff.symm.trans hf2_eq_f2).trans eq_comm
  have hf1_rev_f2 : ∀ {p q : P1}, (f1 q).1 = ((f2 p).1.2, (f2 p).1.1) ↔ p = q := fun {p q} ↦
    (Subtype.ext_iff.symm.trans hf1_eq_f1).trans eq_comm
  have hsubmat : (shiftArcMatrix D δ β u).submatrix σ σ =
      Matrix.fromBlocks F0 0 0 (Matrix.fromBlocks F1 B2 B1 F2) := by
    ext i j
    rcases i with a | (p | p) <;> rcases j with b | (q | q)
    · by_cases hab : a = b
      · subst hab
        have hnotrev : a.1.1 ≠ (a.1.1.2, a.1.1.1) :=
          fun h ↦ hloop.ne_of_adj a.1.2 (congrArg Prod.fst h)
        simp [submatrix_apply, σ, shiftArcMatrix_apply, fromBlocks_apply₁₁, F0, hnotrev]
      · have hval : a.1 ≠ b.1 := Subtype.coe_ne_coe.mpr hab
        have hnotrev : b.1.1 ≠ (a.1.1.2, a.1.1.1) := fun h ↦ a.2 (by
          have h' := Prod.ext_iff.mp h
          have hb2 : D.Adj b.1.1.1 b.1.1.2 := b.1.2
          rw [h'.1, h'.2] at hb2
          exact hb2)
        simp [submatrix_apply, σ, shiftArcMatrix_apply, fromBlocks_apply₁₁, F0,
          hab, hval, hnotrev]
    · simp [submatrix_apply, σ, shiftArcMatrix_apply,
        show a.1 ≠ f1 q from fun h ↦ a.2 (by
          have h' := Prod.ext_iff.mp (congrArg Subtype.val h); dsimp [f1] at h'
          rw [h'.2, h'.1]; exact hadj_ba q),
        show (f1 q).1 ≠ (a.1.1.2, a.1.1.1) from fun h ↦ a.2 (by
          have h' := Prod.ext_iff.mp h; dsimp [f1] at h'
          rw [← h'.1, ← h'.2]; exact hadj_ab q)]
    · simp [submatrix_apply, σ, shiftArcMatrix_apply,
        show a.1 ≠ f2 q from fun h ↦ a.2 (by
          have h' := Prod.ext_iff.mp (congrArg Subtype.val h); dsimp [f2] at h'
          rw [h'.2, h'.1]; exact hadj_ab q),
        show (f2 q).1 ≠ (a.1.1.2, a.1.1.1) from fun h ↦ a.2 (by
          have h' := Prod.ext_iff.mp h; dsimp [f2] at h'
          rw [← h'.1, ← h'.2]; exact hadj_ba q)]
    · simp [submatrix_apply, σ, shiftArcMatrix_apply,
        show f1 p ≠ b.1 from fun h ↦ b.2 (by
          have h' := Prod.ext_iff.mp (congrArg Subtype.val h); dsimp [f1] at h'
          rw [← h'.2, ← h'.1]; exact hadj_ba p),
        show b.1.1 ≠ ((f1 p).1.2, (f1 p).1.1) from fun h ↦ b.2 (by
          have h' := Prod.ext_iff.mp h; dsimp [f1] at h'
          rw [h'.1, h'.2]; exact hadj_ab p)]
    · simp [submatrix_apply, σ, shiftArcMatrix_apply, F1, diagonal_apply, hf1_eq_f1, hf1_rev_f1]
    · simp [submatrix_apply, σ, shiftArcMatrix_apply, B2, hf1_ne_f2, hf2_rev_f1]
      by_cases hpq : p = q <;> simp [hpq]
    · simp [submatrix_apply, σ, shiftArcMatrix_apply,
        show f2 p ≠ b.1 from fun h ↦ b.2 (by
          have h' := Prod.ext_iff.mp (congrArg Subtype.val h); dsimp [f2] at h'
          rw [← h'.2, ← h'.1]; exact hadj_ab p),
        show b.1.1 ≠ ((f2 p).1.2, (f2 p).1.1) from fun h ↦ b.2 (by
          have h' := Prod.ext_iff.mp h; dsimp [f2] at h'
          rw [h'.1, h'.2]; exact hadj_ba p)]
    · simp [submatrix_apply, σ, shiftArcMatrix_apply, B1,
        fun p q ↦ (hf1_ne_f2 q p).symm, hf1_rev_f2]
      by_cases hpq : p = q <;> simp [hpq]
    · simp [submatrix_apply, σ, shiftArcMatrix_apply, F2, diagonal_apply, hf2_eq_f2, hf2_rev_f2]
  rw [hsubmat, Matrix.det_fromBlocks_zero₁₂]
  have hF0 : F0.det = ∏ e ∈ asymArcs D, (1 + arcGamma D δ β e * u) := by
    rw [Matrix.det_diagonal]
    exact (Finset.prod_subtype (asymArcs D)
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      (fun e ↦ 1 + arcGamma D δ β e * u)).symm
  let F1_inv : Matrix P1 P1 R :=
    Matrix.diagonal fun p : P1 ↦ (1 + arcGamma D δ β (f1 p) * u)⁻¹
  have hF1_inv : F1 * F1_inv = 1 := by
    ext p q; simp only [F1, F1_inv, diagonal_mul_diagonal]
    by_cases hpq : p = q
    · subst hpq; simp [mul_inv_cancel₀ (hγ (f1 p))]
    · simp [hpq]
  have : Invertible F1 := invertibleOfRightInverse F1 F1_inv hF1_inv
  have hinvF1 : ⅟F1 = F1_inv := invOf_eq_right_inv hF1_inv
  rw [Matrix.det_fromBlocks₁₁, hinvF1]
  have hschur : F2 - B1 * F1_inv * B2 =
      Matrix.diagonal fun p : P1 ↦ pairPoly D δ β u p.1 / (1 + arcGamma D δ β (f1 p) * u) := by
    ext p q
    simp only [F2, B1, F1_inv, B2, Matrix.sub_apply, diagonal_mul_diagonal, diagonal_apply]
    by_cases hpq : p = q
    · subst hpq; simp only [↓reduceIte]
      have hneγ : 1 + arcGamma D δ β (f1 p) * u ≠ 0 := hγ (f1 p)
      have hG_eq : pairPoly D δ β u p.1 = arcPairPoly D δ β (f1 p) (hadj_ba p) u := by
        rw [hp_eq p]; exact pairPoly_mk D δ β u (hadj_ab p) (hadj_ba p)
      rw [hG_eq, ← one_add_arcGamma_mul_sub_eq_arcPairPoly δ β (f1 p) (hadj_ba p) u]
      have hf2_eq : f2 p = ⟨((f1 p).1.2, (f1 p).1.1), hadj_ba p⟩ := rfl
      rw [hf2_eq]
      have hneγ' : 1 + u * arcGamma D δ β (f1 p) ≠ 0 := by rwa [mul_comm]
      field_simp [hneγ, hneγ']
    · simp [hpq]
  rw [hF0, hschur, Matrix.det_diagonal, Matrix.det_diagonal]
  congr 1; rw [← Finset.prod_mul_distrib]
  have hterm : (∏ p : P1, (1 + arcGamma D δ β (f1 p) * u) *
      (pairPoly D δ β u p.1 / (1 + arcGamma D δ β (f1 p) * u))) =
      ∏ p : P1, pairPoly D δ β u p.1 :=
    Finset.prod_congr rfl fun p _ ↦ mul_div_cancel₀ _ (hγ (f1 p))
  rw [hterm]
  exact (Finset.prod_subtype (symArcPairs D) (fun _ ↦ Iff.rfl) (pairPoly D δ β u)).symm

/-! #### Sharp Repaired Theorem 5 (Field and Polynomial Forms) -/

/-- **Sharp Repaired Theorem 5 (Field form)**: for any finite loopless digraph $D$, any field
$R$, rates $\delta : V \to R$ and $\beta : A(D) \to R$, and any $u \in R$ away from the poles
$1 + \gamma_e u = 0$ and $G_e(u) = 0$,
$$\det(I_{N+M} - u\mathcal{A}) = \prod_{e \in A_{\mathrm{nsym}}(D)} (1 + \gamma_e u)
  \prod_{p \in A_{\mathrm{sym}}(D)/\{\pm 1\}} G_p(u)
  \det(I_N + u\mathbf{D} - u A_{\mathrm{nsym}} - u A_{\mathrm{sym}} + u^2 \tilde{D}).$$ -/
theorem det_one_sub_smul_sisMetzlerMatrix [Fintype V] [DecidableEq V]
    {D : Digraph V} (hloop : D.IsLoopless) [DecidableRel D.Adj]
    {R : Type*} [Field R] (δ : V → R) (β : D.arcSet → R) (u : R)
    (hγ : ∀ e : D.arcSet, 1 + arcGamma D δ β e * u ≠ 0)
    (hG : ∀ (e : D.arcSet) (hrev : D.Adj e.1.2 e.1.1), arcPairPoly D δ β e hrev u ≠ 0) :
    (1 - u • sisMetzlerMatrix D δ β).det =
      (∏ e ∈ asymArcs D, (1 + arcGamma D δ β e * u)) *
        (∏ p ∈ symArcPairs D, pairPoly D δ β u p) *
        (1 + u • recoveryMatrix δ - u • asymAdjMatrix D δ β u -
          u • symAdjMatrix D δ β u + u ^ 2 • symReturnDiag D δ β u).det := by
  let L1 := tailIncidenceMatrix D R
  let K1 := headIncidenceMatrix D R
  let B' := arcInfectionDiag D β
  let Dmat := recoveryMatrix δ
  let D2' := arcTargetRecovDiag D δ
  let W := shiftArcMatrix D δ β u
  have hfac : 1 - u • sisMetzlerMatrix D δ β =
      Matrix.fromBlocks 1 0 L1ᵀ 1 *
        Matrix.fromBlocks (1 + u • Dmat) (-u • (K1 * B'))
          (-L1ᵀ * (1 + u • Dmat) - u • (D2' * L1ᵀ)) W := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, L1, K1, B', Dmat, D2', W,
      shiftArcMatrix]
    ext i j
    rcases i with v | e <;> rcases j with w | f
    · simp [sisMetzlerMatrix, Matrix.one_apply]
    · simp [sisMetzlerMatrix]
    · simp [sisMetzlerMatrix, recoveryMatrix]; ring
    · simp [sisMetzlerMatrix, transpose_nonBacktrackingMatrix_eq, sub_mul, Matrix.mul_assoc,
        Matrix.one_apply]; ring
  have hdet1 : (1 - u • sisMetzlerMatrix D δ β).det =
      (Matrix.fromBlocks (1 + u • Dmat) (-u • (K1 * B'))
        (-L1ᵀ * (1 + u • Dmat) - u • (D2' * L1ᵀ)) W).det := by
    rw [hfac, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one,
      mul_one, one_mul]
  have hW_inv : W * resolventArcMatrix D δ β u = 1 :=
    shiftArcMatrix_mul_resolventArcMatrix hloop δ β u hγ hG
  have : Invertible W := invertibleOfRightInverse W (resolventArcMatrix D δ β u) hW_inv
  have hinvW : ⅟W = resolventArcMatrix D δ β u := invOf_eq_right_inv hW_inv
  rw [hdet1, Matrix.det_fromBlocks₂₂, hinvW, det_shiftArcMatrix hloop δ β u hγ]
  congr 2
  ext w v
  have hM_entry :
      ((K1 * B') * resolventArcMatrix D δ β u *
        (L1ᵀ * ((1 : Matrix V V R) + u • Dmat) + u • (D2' * L1ᵀ))) w v =
        asymAdjMatrix D δ β u w v + symAdjMatrix D δ β u w v - u * symReturnDiag D δ β u w v := by
    let M := L1ᵀ * ((1 : Matrix V V R) + u • Dmat) + u • (D2' * L1ᵀ)
    have hassoc : (K1 * B') * resolventArcMatrix D δ β u * M =
        (K1 * B') * (resolventArcMatrix D δ β u * M) := Matrix.mul_assoc _ _ _
    rw [hassoc]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hL_entry : ∀ b : D.arcSet,
        M b v = if b.1.1 = v then 1 + arcEpsilon D δ b * u else 0 := by
      intro b
      have hD2L : (D2' * L1ᵀ) b v = if b.1.1 = v then δ b.1.2 else 0 := by
        simp only [D2', L1, arcTargetRecovDiag, Matrix.mul_apply, diagonal_apply,
          transpose_apply, tailIncidenceMatrix_apply]
        rw [Finset.sum_eq_single b] <;> simp +contextual [eq_comm]
      have hLD : (L1ᵀ * (u • Dmat)) b v = if b.1.1 = v then u * δ v else 0 := by
        simp [L1, Dmat, recoveryMatrix, Matrix.mul_apply, diagonal_apply]
      simp only [M, Matrix.add_apply, Matrix.mul_add, Matrix.mul_one, Matrix.smul_apply,
        smul_eq_mul, hD2L, hLD, L1, transpose_apply, tailIncidenceMatrix_apply, arcEpsilon_def]
      split_ifs with hb
      · subst hb; ring
      · ring
    have hKB_entry : ∀ a : D.arcSet, (K1 * B') w a = if a.1.2 = w then β a else 0 :=
      headIncidenceMatrix_mul_arcInfectionDiag D β w
    have hrow_sum : ∀ a : D.arcSet,
        (∑ b : D.arcSet, resolventArcMatrix D δ β u a b * M b v) =
          if hrev : D.Adj a.1.2 a.1.1 then
            (if a.1.1 = v then
              (1 + arcGamma D δ β ⟨(a.1.2, a.1.1), hrev⟩ * u) / arcPairPoly D δ β a hrev u *
                (1 + arcEpsilon D δ a * u) else 0) +
            (if a.1.2 = v then
              (-u * β ⟨(a.1.2, a.1.1), hrev⟩ / arcPairPoly D δ β a hrev u) *
                (1 + arcEpsilon D δ ⟨(a.1.2, a.1.1), hrev⟩ * u) else 0)
          else
            if a.1.1 = v then
              (1 + arcGamma D δ β a * u)⁻¹ * (1 + arcEpsilon D δ a * u)
            else 0 := by
      intro a
      by_cases hrev : D.Adj a.1.2 a.1.1
      · let arev : D.arcSet := ⟨(a.1.2, a.1.1), hrev⟩
        have harev_ne : arev ≠ a :=
          fun h ↦ hloop.ne_of_adj a.2 (congrArg (fun x : D.arcSet ↦ x.1.1) h).symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          Finset.sum_eq_single arev
            (fun b hb hbarev ↦ by
              have hba : b ≠ a := (Finset.mem_erase.mp hb).1
              have hb1 : b.1 ≠ (a.1.2, a.1.1) := fun h ↦ hbarev (Subtype.ext h)
              simp [resolventArcMatrix, hrev, hba, hb1])
            (fun h ↦ (h (Finset.mem_erase.mpr ⟨harev_ne, Finset.mem_univ _⟩)).elim)]
        simp only [resolventArcMatrix, hrev, ↓reduceDIte, ↓reduceIte, harev_ne, hL_entry, arev]
        split_ifs <;> ring
      · rw [Finset.sum_eq_single a (fun b _ hba ↦ by
            simp [resolventArcMatrix, hrev, hba])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp only [resolventArcMatrix, hrev, ↓reduceDIte, ↓reduceIte, hL_entry]
        split_ifs <;> ring
    have hKB_entry' : ∀ a : D.arcSet,
        (∑ j : D.arcSet, K1 w j * B' j a) = if a.1.2 = w then β a else 0 :=
      fun a ↦ by simpa [Matrix.mul_apply] using hKB_entry a
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hrow_sum, hKB_entry']
    by_cases hwv : w = v
    · subst hwv
      rw [show asymAdjMatrix D δ β u w w = 0 by simp [asymAdjMatrix, hloop w],
        show symAdjMatrix D δ β u w w = 0 by simp [symAdjMatrix, hloop w], zero_add, zero_sub]
      simp only [symReturnDiag, diagonal_apply_eq, Finset.mul_sum]
      let s := Finset.univ.filter fun a : D.arcSet ↦ a.1.2 = w ∧ D.Adj w a.1.1
      let t := Finset.univ.filter fun x : V ↦ D.Adj w x ∧ D.Adj x w
      let f : D.arcSet → R := fun a ↦
        (if a.1.2 = w then β a else 0) *
          if hrev : D.Adj a.1.2 a.1.1 then
            (if a.1.1 = w then
              (1 + arcGamma D δ β ⟨(a.1.2, a.1.1), hrev⟩ * u) / arcPairPoly D δ β a hrev u *
                (1 + arcEpsilon D δ a * u) else 0) +
            (if a.1.2 = w then
              (-u * β ⟨(a.1.2, a.1.1), hrev⟩ / arcPairPoly D δ β a hrev u) *
                (1 + arcEpsilon D δ ⟨(a.1.2, a.1.1), hrev⟩ * u) else 0)
          else
            if a.1.1 = w then
              (1 + arcGamma D δ β a * u)⁻¹ * (1 + arcEpsilon D δ a * u)
            else 0
      let g : V → R := fun x ↦
        if h : D.Adj w x ∧ D.Adj x w then
          β ⟨(w, x), h.1⟩ * β ⟨(x, w), h.2⟩ * (1 + arcEpsilon D δ ⟨(w, x), h.1⟩ * u) /
            arcPairPoly D δ β ⟨(w, x), h.1⟩ h.2 u
        else 0
      change ∑ a : D.arcSet, f a = -∑ x : V, u * g x
      rw [← Finset.sum_subset (M := R) (Finset.subset_univ s) (fun a _ ha ↦ by
            simp only [s, mem_filter, mem_univ, true_and, not_and] at ha
            by_cases ha2 : a.1.2 = w
            · have hnot' : ¬ D.Adj w a.1.1 := ha ha2
              have hne_w : a.1.1 ≠ w := fun h1 ↦ hloop w (by
                have ha_adj : D.Adj a.1.1 a.1.2 := a.2; rw [h1, ha2] at ha_adj; exact ha_adj)
              simp [f, ha2, hnot', hne_w]
            · simp [f, ha2]),
          ← Finset.sum_subset (M := R) (f := fun x ↦ u * g x) (Finset.subset_univ t)
            (fun x _ hx ↦ by
              simp only [t, mem_filter, mem_univ, true_and] at hx; simp [g, hx]),
          ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (s := s) (t := t) (f := f) (g := fun x ↦ -(u * g x))
        (fun a _ ↦ a.1.1)
        (fun a ha ↦ by
          obtain ⟨ha2, hrev⟩ := (Finset.mem_filter.mp ha).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrev, ha2 ▸ a.2⟩)
        (fun a₁ ha₁ a₂ ha₂ h ↦ by
          have h1 := (Finset.mem_filter.mp ha₁).2.1
          have h2 := (Finset.mem_filter.mp ha₂).2.1
          ext <;> simp [h, h1, h2])
        (fun x hx ↦ by
          obtain ⟨hwx, hxw⟩ := (Finset.mem_filter.mp hx).2
          exact ⟨⟨(x, w), hxw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hwx⟩, rfl⟩)
        (fun a ha ↦ by
          obtain ⟨ha2, hrev⟩ := (Finset.mem_filter.mp ha).2
          have hx : D.Adj w a.1.1 ∧ D.Adj a.1.1 w := ⟨hrev, ha2 ▸ a.2⟩
          have ha_eq : a = ⟨(a.1.1, w), hx.2⟩ := Subtype.ext (Prod.ext rfl ha2)
          have hrev_a : D.Adj a.1.2 a.1.1 := by rw [ha2]; exact hrev
          have harev_eq : (⟨(a.1.2, a.1.1), hrev_a⟩ : D.arcSet) = ⟨(w, a.1.1), hx.1⟩ :=
            Subtype.ext (Prod.ext ha2 rfl)
          dsimp only [f, g]
          rw [dite_eq_left (c := D.Adj w a.1.1 ∧ D.Adj a.1.1 w) hx,
            dite_eq_left (c := D.Adj a.1.2 a.1.1) hrev_a, harev_eq,
            show arcPairPoly D δ β ⟨(w, a.1.1), hx.1⟩ hx.2 u =
              arcPairPoly D δ β a hrev_a u by
                rw [← arcPairPoly_rev δ β a hrev_a u]; congr 1; exact harev_eq.symm,
            ← ha_eq]
          simp only [ha2, ↓reduceIte, hloop.ne_of_adj hx.2]
          ring)
    · rw [show symReturnDiag D δ β u w v = 0 by
            simp only [symReturnDiag, diagonal_apply_ne _ hwv], mul_zero, sub_zero]
      by_cases hvw : D.Adj v w
      · let a₀ : D.arcSet := ⟨(v, w), hvw⟩
        rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by
            by_cases ha2 : a.1.2 = w
            · simp [ha2, show a.1.1 ≠ v from fun h1 ↦ ha (Subtype.ext (Prod.ext h1 ha2)), hwv]
            · simp [ha2]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
        by_cases hwv_adj : D.Adj w v
        · rw [show asymAdjMatrix D δ β u w v = 0 by simp [asymAdjMatrix, hwv_adj], zero_add]
          dsimp only [symAdjMatrix, a₀]
          rw [dite_eq_left (c := D.Adj w v ∧ D.Adj v w) ⟨hwv_adj, hvw⟩,
            dite_eq_left (c := D.Adj w v) hwv_adj,
            ← arcPairPoly_rev δ β ⟨(v, w), hvw⟩ hwv_adj u]
          simp only [hwv, ↓reduceIte, add_zero]
          ring
        · rw [show symAdjMatrix D δ β u w v = 0 by simp [symAdjMatrix, hwv_adj], add_zero]
          dsimp only [asymAdjMatrix, a₀]
          rw [dite_eq_left (c := D.Adj v w ∧ ¬ D.Adj w v) ⟨hvw, hwv_adj⟩,
            dite_eq_right (c := D.Adj w v) hwv_adj]
          simp only [↓reduceIte]
          ring
      · rw [show asymAdjMatrix D δ β u w v = 0 by simp [asymAdjMatrix, hvw],
          show symAdjMatrix D δ β u w v = 0 by simp [symAdjMatrix, hvw], add_zero]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        by_cases ha2 : a.1.2 = w
        · simp [ha2, show a.1.1 ≠ v from fun h1 ↦ hvw (h1 ▸ ha2 ▸ a.2), hwv]
        · simp [ha2]
  have hsub_block :
      ((1 : Matrix V V R) + u • Dmat - (-u • (K1 * B')) * resolventArcMatrix D δ β u *
        (-L1ᵀ * ((1 : Matrix V V R) + u • Dmat) - u • (D2' * L1ᵀ))) w v =
      ((1 : Matrix V V R) + u • Dmat) w v -
        u * ((K1 * B') * resolventArcMatrix D δ β u *
          (L1ᵀ * ((1 : Matrix V V R) + u • Dmat) + u • (D2' * L1ᵀ))) w v := by
    have hneg : -L1ᵀ * ((1 : Matrix V V R) + u • Dmat) - u • (D2' * L1ᵀ) =
        -(L1ᵀ * ((1 : Matrix V V R) + u • Dmat) + u • (D2' * L1ᵀ)) := by
      simp only [sub_eq_add_neg, Matrix.neg_mul, neg_add]
    rw [hneg, neg_smul, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.smul_mul, Matrix.smul_mul]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hsub_block, hM_entry]
  simp only [Dmat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma map_pairPoly {D : Digraph V} [DecidableRel D.Adj]
    {A B : Type*} [CommRing A] [CommRing B]
    (ψ : A →+* B) (δ : V → A) (β : D.arcSet → A) (u : A) (p : Sym2 V) :
    ψ (pairPoly D δ β u p) = pairPoly D (fun v ↦ ψ (δ v)) (fun e ↦ ψ (β e)) (ψ u) p := by
  induction p using Sym2.ind with
  | _ x y =>
    by_cases h : D.Adj x y ∧ D.Adj y x
    · simp [pairPoly_mk D _ _ _ h.1 h.2, arcPairPoly, arcGamma]
    · simp [pairPoly, h]

private lemma map_sisMetzlerMatrix [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {A B : Type*} [CommRing A] [CommRing B]
    (ψ : A →+* B) (δ : V → A) (β : D.arcSet → A) (u : A) :
    ψ.mapMatrix (1 - u • sisMetzlerMatrix D δ β) =
      1 - ψ u • sisMetzlerMatrix D (fun v ↦ ψ (δ v)) (fun e ↦ ψ (β e)) := by
  ext i j
  rcases i with v | e <;> rcases j with w | f
  · by_cases hvw : v = w <;> simp [sisMetzlerMatrix, recoveryMatrix, hvw]
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
      reduceCtorEq, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, sisMetzlerMatrix,
      fromBlocks_apply₁₂, headIncidenceMatrix_mul_arcInfectionDiag, zero_sub, map_neg, map_mul,
      apply_ite ψ, map_zero]
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
      reduceCtorEq, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, sisMetzlerMatrix,
      fromBlocks_apply₂₁, arcTargetRecovDiag_mul_transpose_tailIncidenceMatrix, zero_sub,
      map_neg, map_mul, apply_ite ψ, map_zero]
  · by_cases hef : e = f <;>
      simp [sisMetzlerMatrix, arcInfectionDiag, arcOriginRecovDiag, arcTargetRecovDiag,
        hef, apply_ite ψ]

private lemma map_sisClearedPolyMatrix [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {A B : Type*} [CommRing A] [CommRing B]
    (ψ : A →+* B) (δ : V → A) (β : D.arcSet → A) (u : A) :
    ψ.mapMatrix (sisClearedPolyMatrix D δ β u) =
      sisClearedPolyMatrix D (fun v ↦ ψ (δ v)) (fun e ↦ ψ (β e)) (ψ u) := by
  ext w v
  have hAsym : ψ (rowAsymDenom D δ β u w) =
      rowAsymDenom D (fun x ↦ ψ (δ x)) (fun e ↦ ψ (β e)) (ψ u) w := by
    simp only [rowAsymDenom, map_prod]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp [arcGamma]
  have hSym : ψ (rowSymDenom D δ β u w) =
      rowSymDenom D (fun x ↦ ψ (δ x)) (fun e ↦ ψ (β e)) (ψ u) w := by
    simp only [rowSymDenom, map_prod, map_pairPoly]
  have hDenom : ψ (rowDenomPoly D δ β u w) =
      rowDenomPoly D (fun x ↦ ψ (δ x)) (fun e ↦ ψ (β e)) (ψ u) w := by
    simp only [rowDenomPoly, map_mul, hAsym, hSym]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  by_cases hwv : w = v
  · subst hwv
    simp only [sisClearedPolyMatrix, ↓reduceIte, map_add, map_mul, map_one, map_sum, Finset.mul_sum]
    rw [hDenom]
    refine congr_arg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun x _ ↦ ?_)
    by_cases hx : D.Adj w x ∧ D.Adj x w
    · rw [dite_eq_left hx, dite_eq_left hx]
      simp only [map_mul, map_pow, map_prod, map_add, map_one, hAsym, arcEpsilon]
      congr 1
      congr 1
      refine Finset.prod_congr rfl fun y _ ↦ ?_
      exact map_pairPoly ψ δ β u _
    · rw [dite_eq_right hx, dite_eq_right hx]
      simp
  · by_cases h1 : D.Adj v w ∧ ¬ D.Adj w v
    · simp only [sisClearedPolyMatrix, hwv, ↓reduceIte, h1, and_true, not_false_eq_true,
        ↓reduceDIte, map_mul, map_neg, map_prod, map_add, map_one, arcEpsilon]
      rw [hSym]
      congr 1
      congr 1
      congr 1
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      by_cases hx : D.Adj x w <;> simp [hx, arcGamma]
    · by_cases h2 : D.Adj w v ∧ D.Adj v w
      · simp only [sisClearedPolyMatrix, hwv, ↓reduceIte, h2, and_true,
          not_true_eq_false, and_false, ↓reduceDIte,
          map_mul, map_neg, map_prod, map_add, map_one, arcGamma, arcEpsilon]
        rw [hAsym]
        congr 1
        congr 1
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        exact map_pairPoly ψ δ β u _
      · simp only [sisClearedPolyMatrix, hwv, ↓reduceIte, h1, h2, ↓reduceDIte, map_zero]

/-- **Sharp Repaired Theorem 5 (Cleared-denominator polynomial identity)**: over **any**
commutative ring $R$ and for **every** $u \in R$ (without non-vanishing or field assumptions),
$$\left(\prod_{p \in A_{\mathrm{sym}}(D)/\{\pm 1\}} G_p(u)\right) \det(I_{N+M} - u\mathcal{A})
  = \det\big(M_{\mathrm{poly}}(u)\big).$$ -/
theorem det_one_sub_smul_sisMetzlerMatrix_poly [Fintype V] [DecidableEq V]
    {D : Digraph V} (hloop : D.IsLoopless) [DecidableRel D.Adj]
    {R : Type*} [CommRing R] (δ : V → R) (β : D.arcSet → R) (u : R) :
    (∏ p ∈ symArcPairs D, pairPoly D δ β u p) *
      (1 - u • sisMetzlerMatrix D δ β).det =
      (sisClearedPolyMatrix D δ β u).det := by
  let ι := V ⊕ D.arcSet ⊕ Unit
  let S := MvPolynomial ι ℤ
  let K := FractionRing S
  let φ : S →+* K := algebraMap S K
  let δS (v : V) : S := MvPolynomial.X (Sum.inl v)
  let βS (e : D.arcSet) : S := MvPolynomial.X (Sum.inr (Sum.inl e))
  let uS : S := MvPolynomial.X (Sum.inr (Sum.inr ()))
  have hinj : Function.Injective φ := IsFractionRing.injective S K
  have hγK : ∀ e : D.arcSet, 1 + arcGamma D (fun v ↦ φ (δS v)) (fun e ↦ φ (βS e)) e * φ uS ≠ 0 := by
    intro e h0
    have hS0 : 1 + arcGamma D δS βS e * uS = 0 := hinj (by simpa [arcGamma] using h0)
    have hev := congrArg (MvPolynomial.eval (fun _ : ι ↦ (0 : ℤ))) hS0
    simp [δS, βS, uS, arcGamma] at hev
  have hGK : ∀ (e : D.arcSet) (hrev : D.Adj e.1.2 e.1.1),
      arcPairPoly D (fun v ↦ φ (δS v)) (fun e ↦ φ (βS e)) e hrev (φ uS) ≠ 0 := by
    intro e hrev h0
    have hS0 : arcPairPoly D δS βS e hrev uS = 0 := hinj (by
      simpa [arcPairPoly, arcGamma] using h0)
    have hev := congrArg (MvPolynomial.eval (fun _ : ι ↦ (0 : ℤ))) hS0
    simp [δS, βS, uS, arcPairPoly, arcGamma] at hev
  have hfield := det_one_sub_smul_sisMetzlerMatrix hloop _ _ (φ uS) hγK hGK
  have hcleared := sisClearedPolyMatrix_eq_diagonal_mul hloop _ _ (φ uS) hγK hGK
  have hdet_cleared : (sisClearedPolyMatrix D (fun v ↦ φ (δS v)) (fun e ↦ φ (βS e)) (φ uS)).det =
      (∏ p ∈ symArcPairs D, pairPoly D (fun v ↦ φ (δS v)) (fun e ↦ φ (βS e)) (φ uS) p) *
        (1 - φ uS • sisMetzlerMatrix D (fun v ↦ φ (δS v)) (fun e ↦ φ (βS e))).det := by
    rw [hcleared, Matrix.det_mul, Matrix.det_diagonal, hfield]
    simp only [rowDenomPoly, Finset.prod_mul_distrib, prod_rowAsymDenom_eq,
      prod_rowSymDenom_eq hloop]; ring
  have hmap_lhs : φ ((∏ p ∈ symArcPairs D, pairPoly D δS βS uS p) *
      (1 - uS • sisMetzlerMatrix D δS βS).det) =
      (∏ p ∈ symArcPairs D, pairPoly D (fun v ↦ φ (δS v)) (fun e ↦ φ (βS e)) (φ uS) p) *
        (1 - φ uS • sisMetzlerMatrix D (fun v ↦ φ (δS v)) (fun e ↦ φ (βS e))).det := by
    rw [map_mul, map_prod, RingHom.map_det, map_sisMetzlerMatrix]; simp only [map_pairPoly]
  have hmap_rhs : φ (sisClearedPolyMatrix D δS βS uS).det =
      (sisClearedPolyMatrix D (fun v ↦ φ (δS v)) (fun e ↦ φ (βS e)) (φ uS)).det := by
    rw [RingHom.map_det, map_sisClearedPolyMatrix]
  have hS_eq : (∏ p ∈ symArcPairs D, pairPoly D δS βS uS p) *
      (1 - uS • sisMetzlerMatrix D δS βS).det = (sisClearedPolyMatrix D δS βS uS).det :=
    hinj (hmap_lhs.trans (hdet_cleared.symm.trans hmap_rhs.symm))
  let ev : S →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    (Sum.elim δ (Sum.elim β (fun _ ↦ u)))
  have hev_δ : ∀ v, ev (δS v) = δ v := fun v ↦ MvPolynomial.eval₂_X _ _ _
  have hev_β : ∀ e, ev (βS e) = β e := fun e ↦ MvPolynomial.eval₂_X _ _ _
  have hev_u : ev uS = u := MvPolynomial.eval₂_X _ _ _
  have hev_lhs : ev ((∏ p ∈ symArcPairs D, pairPoly D δS βS uS p) *
      (1 - uS • sisMetzlerMatrix D δS βS).det) =
      (∏ p ∈ symArcPairs D, pairPoly D δ β u p) * (1 - u • sisMetzlerMatrix D δ β).det := by
    rw [map_mul, map_prod, RingHom.map_det, map_sisMetzlerMatrix]
    simp only [map_pairPoly, hev_δ, hev_β, hev_u]
  have hev_rhs : ev (sisClearedPolyMatrix D δS βS uS).det =
      (sisClearedPolyMatrix D δ β u).det := by
    rw [RingHom.map_det, map_sisClearedPolyMatrix]; simp only [hev_δ, hev_β, hev_u]
  exact hev_lhs.symm.trans ((congrArg ev hS_eq).trans hev_rhs)
end Theorem5

end Papers.arxiv_2205_00457
