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
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2205_00457.MetzlerDeterminant

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectrum of the SIS Metzler Matrix on Symmetric and Regular Graphs

This module formalizes Section 6 (`main.tex:886–1097`) of Ide, Komatsu, Konno, and Sato,
*Metzler/Zeta Correspondence* (`arXiv:2205.00457`), specializing the characteristic determinant
reduction of Theorem 5 to homogeneous digraphs, symmetric digraphs of simple graphs, and regular
simple graphs, together with compiling counterexamples for Errata 3–6.

## Main declarations

- `homPairPoly`, `asymAdjOne`, `symAdjOne`, `outDegDiag`, `symOutDegDiag`, `homClearedMatrix`,
  `corollary1_det_hom_poly`, `corollary1_det_hom`, `corollary1_det_hom_of_isSymmetric`:
  homogeneous digraph specialization and sharp repaired Corollary 1 (`main.tex:888–975`).
- `degDiagMatrix`, `symGraphReducedMatrix`, `corollary2_det_symGraph_poly`,
  `corollary2_det_symGraph_zpow`, `corollary2_det_symGraph`: symmetric digraph specialization
  $D = G.\mathrm{toDigraph}$ and sharp repaired Corollary 2 (`main.tex:978–1004`).
- `regVertexPoly`, `regAdjPoly`, `regReducedMatrix`, `corollary3_det_regular_poly`,
  `corollary3_det_regular_zpow`, `corollary3_det_regular`: $d$-regular simple graph specialization
  and sharp repaired Corollary 3 (`main.tex:1007–1041`).
- `homPairCharPoly`, `regVertexCharPoly`, `regAdjCharPoly`, `regReducedCharMatrix`,
  `corollary4_charpoly_regular_poly`, `corollary4_charpoly_regular_of_two_le`,
  `corollary4_charpoly_regular_zpow`: homogenized characteristic polynomial reduction and sharp
  repaired Corollary 4 (`main.tex:1044–1059`).
- `homPairCharPoly_eq_mul`, `cubicBranchPoly`, `det_regReducedCharMatrix_complex_eq_prod`,
  `corollary5_det_regular_complex_of_two_le`, `corollary5_nonVertex_eigenvalues_of_card_lt`,
  `corollary5_cubicBranch_is_eigenvalue`, `corollary5_mem_spectrum_iff`: exact complex
  characteristic polynomial factorization and spectrum of $\mathcal{A}$ for $d$-regular graphs
  (repaired Corollary 5, `main.tex:1062–1097`).
- `erratum3_homPairPoly_K2`, `erratum4_corollary1_K3`, `erratum5_corollary3_and_4_K3_K4`,
  `erratum6_corollary5_complex_discriminant_and_K4_K2`: compiling counterexamples on $K_2$, $K_3$,
  and $K_4$ demonstrating Errata 3–6.

## Formalization Notes

- **Erratum 3 (`main.tex:897, 945, 950, 968, 998, 1000, 1011, 1013, 1017, 1034, 1052, 1083`)**:
  expanding $(1 + (\beta + 2\delta)u)^2 - \beta^2 u^2$ yields
  $1 + 2(\beta + 2\delta)u + 4\delta(\delta + \beta)u^2$, whereas the paper wrote
  $4\delta(\delta + 1)u^2$ (matching only when $\beta = 1$).
- **Erratum 4 (`main.tex:906, 930, 948, 955, 973` — Corollary 1)**:
  1. Line 948 omits the $u^2$ factor in $+\beta^2(1 + \gamma u)(1 + \epsilon u)u^2 D_0$, and lines
     955 and 973 further replace it by $-\beta(1 + (\beta + 2\delta)u)D_0$.
  2. On digraphs with asymmetric arcs, $\tilde{D}_{uu}$ sums only over symmetric outgoing neighbors
     (`symOutDegDiag`) rather than all outgoing neighbors (`outDegDiag`), and the rational prefactor
     $(1 + \gamma u)^{M_0 - N} G(u)^{M_1 - N}$ requires $1 + \gamma u \neq 0$ and $G(u) \neq 0$.
- **Erratum 5 (`main.tex:1019–1020, 1036–1037, 1054–1055, 1072–1074` — Corollaries 3 & 4)**:
  propagating Erratum 3 replaces $\beta$ by $1$ in the cubic coefficients, writing
  $2\delta(\beta + 4\delta + 2) + d\beta^2$ and $2\delta(2\delta(\delta + 1) + d\beta^2)$ instead
  of $2\delta(\beta + 4\delta + 2\beta) + d\beta^2$ and
  $2\delta(2\delta(\delta + \beta) + d\beta^2)$.
- **Erratum 6 (`main.tex:1076, 1092–1095` — Corollary 5)**:
  1. Solving the printed quadratic
     $\lambda^2 + 2(\beta + 2\delta)\lambda + 4\delta(\delta + 1) = 0$
     gives $-(\beta + 2\delta) \pm \sqrt{\beta^2 + 4\delta(\beta - 1)}$, which is non-real when
     $\beta = 1/2, \delta = 1$ and misses the actual eigenvalues on $K_4$ ($\beta = 2, \delta = 1$),
     whereas
     $\lambda^2 + 2(\beta + 2\delta)\lambda + 4\delta(\delta + \beta) =
       (\lambda + 2\delta)(\lambda + 2(\beta + \delta))$
     has the purely real roots $-2\delta$ and $-2(\beta + \delta)$.
  2. The $2(M - N)$ non-vertex eigenvalues require $d \ge 2$ (so $2M = dN \ge 2N$, i.e., $M \ge N$);
     for $d = 1$ (e.g. $K_2$), $M - N = -1$ and $-2(\beta + \delta)$ is not an eigenvalue of
     $\mathcal{A}$.
-/

@[expose] public section

namespace Papers.arxiv_2205_00457

open Finset Matrix
open scoped BigOperators

/-! ### 1. Homogeneous Digraph Specialization and Repaired Corollary 1 -/

section HomogeneousDigraph

variable {V : Type*}

/-- Homogeneous symmetric pair polynomial
$G(u) = 1 + 2(\beta + 2\delta)u + 4\delta(\delta + \beta)u^2$. -/
def homPairPoly {R : Type*} [Ring R] (δ β u : R) : R :=
  1 + 2 * (β + 2 * δ) * u + 4 * δ * (δ + β) * u ^ 2

/-- Definitional unfolding of `homPairPoly`. -/
lemma homPairPoly_def {R : Type*} [Ring R] (δ β u : R) :
    homPairPoly δ β u = 1 + 2 * (β + 2 * δ) * u + 4 * δ * (δ + β) * u ^ 2 := rfl

/-- Factorization $(1 + (\beta + 2\delta)u)^2 - \beta^2 u^2 = G(u)$. -/
theorem one_add_mul_sq_sub_eq_homPairPoly {R : Type*} [CommRing R] (δ β u : R) :
    (1 + (β + 2 * δ) * u) ^ 2 - β ^ 2 * u ^ 2 = homPairPoly δ β u := by
  dsimp [homPairPoly]
  ring

/-- Constant-rate specialization of `arcGamma`. -/
@[simp] theorem arcGamma_const (D : Digraph V) {R : Type*} [Semiring R]
    (δ β : R) (e : D.arcSet) :
    arcGamma D (fun _ ↦ δ) (fun _ ↦ β) e = β + 2 * δ := by
  simp only [arcGamma_def, two_mul, add_assoc]

/-- Constant-rate specialization of `arcEpsilon`. -/
@[simp] theorem arcEpsilon_const (D : Digraph V) {R : Type*} [Semiring R]
    (δ : R) (e : D.arcSet) :
    arcEpsilon D (fun _ ↦ δ) e = 2 * δ := by
  simp only [arcEpsilon_def, two_mul]

/-- Constant-rate specialization of `arcPairPoly`. -/
@[simp] theorem arcPairPoly_const (D : Digraph V) {R : Type*} [CommRing R]
    (δ β : R) (e : D.arcSet) (hrev : D.Adj e.1.2 e.1.1) (u : R) :
    arcPairPoly D (fun _ ↦ δ) (fun _ ↦ β) e hrev u = homPairPoly δ β u := by
  simp only [arcPairPoly_def, arcGamma_const, homPairPoly_def]
  ring

/-- Constant-rate specialization of `pairPoly` on every unordered symmetric arc pair. -/
theorem pairPoly_const_of_mem_symArcPairs [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [CommRing R]
    (δ β u : R) {p : Sym2 V} (hp : p ∈ symArcPairs D) :
    pairPoly D (fun _ ↦ δ) (fun _ ↦ β) u p = homPairPoly δ β u := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
  have hrev : D.Adj e.1.2 e.1.1 := (Finset.mem_filter.mp he).2
  rw [pairPoly_mk D _ _ u e.2 hrev, arcPairPoly_const]

/-- Asymmetric 0-1 adjacency matrix $A_0 \in R^{V \times V}$, with $(A_0)_{u,v} = 1$ if
$(u,v) \in A(D)$ and $(v,u) \notin A(D)$, and $0$ otherwise. -/
def asymAdjOne (D : Digraph V) [DecidableRel D.Adj] (R : Type*) [Zero R] [One R] :
    Matrix V V R :=
  fun u v ↦ if D.Adj u v ∧ ¬ D.Adj v u then 1 else 0

/-- Definitional unfolding of `asymAdjOne`. -/
lemma asymAdjOne_def (D : Digraph V) [DecidableRel D.Adj] (R : Type*) [Zero R] [One R] :
    asymAdjOne D R = fun u v ↦ if D.Adj u v ∧ ¬ D.Adj v u then 1 else 0 := rfl

/-- Entry evaluation for `asymAdjOne`. -/
@[simp] theorem asymAdjOne_apply (D : Digraph V) [DecidableRel D.Adj] (R : Type*) [Zero R] [One R]
    (u v : V) :
    asymAdjOne D R u v = if D.Adj u v ∧ ¬ D.Adj v u then 1 else 0 := rfl

/-- Symmetric 0-1 adjacency matrix $A_1 \in R^{V \times V}$, with $(A_1)_{u,v} = 1$ if
$(u,v), (v,u) \in A(D)$, and $0$ otherwise. -/
def symAdjOne (D : Digraph V) [DecidableRel D.Adj] (R : Type*) [Zero R] [One R] :
    Matrix V V R :=
  fun u v ↦ if D.Adj u v ∧ D.Adj v u then 1 else 0

/-- Definitional unfolding of `symAdjOne`. -/
lemma symAdjOne_def (D : Digraph V) [DecidableRel D.Adj] (R : Type*) [Zero R] [One R] :
    symAdjOne D R = fun u v ↦ if D.Adj u v ∧ D.Adj v u then 1 else 0 := rfl

/-- Entry evaluation for `symAdjOne`. -/
@[simp] theorem symAdjOne_apply (D : Digraph V) [DecidableRel D.Adj] (R : Type*) [Zero R] [One R]
    (u v : V) :
    symAdjOne D R u v = if D.Adj u v ∧ D.Adj v u then 1 else 0 := rfl

/-- The symmetric 0-1 adjacency matrix $A_1$ is symmetric: $A_1^T = A_1$. -/
@[simp] theorem transpose_symAdjOne (D : Digraph V) [DecidableRel D.Adj] (R : Type*)
    [Zero R] [One R] :
    (symAdjOne D R)ᵀ = symAdjOne D R := by
  ext u v
  simp only [transpose_apply, symAdjOne_apply, and_comm]

/-- Out-degree diagonal matrix $D_0 = \mathrm{diag}(\deg^+(u))_{u \in V}$. -/
noncomputable def outDegDiag [Fintype V] [DecidableEq V] (D : Digraph V) (R : Type*) [Semiring R] :
    Matrix V V R :=
  Matrix.diagonal fun u ↦ (D.outDegree u : R)

/-- Definitional unfolding of `outDegDiag`. -/
lemma outDegDiag_def [Fintype V] [DecidableEq V] (D : Digraph V) (R : Type*) [Semiring R] :
    outDegDiag D R = Matrix.diagonal fun u ↦ (D.outDegree u : R) := rfl

/-- Diagonal entry evaluation for `outDegDiag`. -/
@[simp] theorem outDegDiag_apply_eq [Fintype V] [DecidableEq V] (D : Digraph V)
    (R : Type*) [Semiring R] (u : V) :
    outDegDiag D R u u = (D.outDegree u : R) :=
  Matrix.diagonal_apply_eq _ u

/-- Off-diagonal entry evaluation for `outDegDiag`. -/
@[simp] theorem outDegDiag_apply_ne [Fintype V] [DecidableEq V] (D : Digraph V)
    (R : Type*) [Semiring R] {u v : V} (h : u ≠ v) :
    outDegDiag D R u v = 0 :=
  Matrix.diagonal_apply_ne _ h

/-- Symmetric out-degree diagonal matrix
$D_{0,\mathrm{sym}} = \mathrm{diag}(|\{v \in V \mid (u,v), (v,u) \in A(D)\}|)_{u \in V}$,
which coincides with `outDegDiag D R` whenever $D$ is symmetric. -/
def symOutDegDiag [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (R : Type*) [Semiring R] : Matrix V V R :=
  Matrix.diagonal fun u ↦ (#(symNeighbors D u) : R)

/-- Definitional unfolding of `symOutDegDiag`. -/
lemma symOutDegDiag_def [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (R : Type*) [Semiring R] :
    symOutDegDiag D R = Matrix.diagonal fun u ↦ (#(symNeighbors D u) : R) := rfl

/-- When $D$ is symmetric, every outgoing arc is symmetric, so `symOutDegDiag` equals `outDegDiag`.
-/
theorem symOutDegDiag_eq_outDegDiag [Fintype V] [DecidableEq V]
    {D : Digraph V} (hsymm : D.IsSymmetric) [DecidableRel D.Adj] (R : Type*) [Semiring R] :
    symOutDegDiag D R = outDegDiag D R := by
  ext u v
  simp only [symOutDegDiag, outDegDiag, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, D.outDegree_eq_card_filter, symNeighbors_def]
    congr 2; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsymm h⟩⟩
  · simp [huv]

/-- Constant-rate specialization of `asymAdjMatrix`:
$A_{\mathrm{nsym}} = \frac{\beta(1 + 2\delta u)}{1 + (\beta + 2\delta)u} A_0^T$. -/
theorem asymAdjMatrix_const (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [Field R]
    (δ β u : R) :
    asymAdjMatrix D (fun _ ↦ δ) (fun _ ↦ β) u =
      (β * (1 + 2 * δ * u) / (1 + (β + 2 * δ) * u)) • (asymAdjOne D R)ᵀ := by
  ext w v
  simp only [asymAdjMatrix_apply, Matrix.smul_apply, transpose_apply, asymAdjOne_apply,
    smul_eq_mul, arcEpsilon_const, arcGamma_const]
  split_ifs <;> ring

/-- Constant-rate specialization of `symAdjMatrix`:
$A_{\mathrm{sym}} = \frac{\beta(1 + (\beta + 2\delta)u)(1 + 2\delta u)}{G(u)} A_1$. -/
theorem symAdjMatrix_const (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [Field R]
    (δ β u : R) :
    symAdjMatrix D (fun _ ↦ δ) (fun _ ↦ β) u =
      (β * (1 + (β + 2 * δ) * u) * (1 + 2 * δ * u) / homPairPoly δ β u) • symAdjOne D R := by
  ext w v
  simp only [symAdjMatrix_apply, Matrix.smul_apply, symAdjOne_apply, smul_eq_mul,
    arcGamma_const, arcEpsilon_const, arcPairPoly_const]
  split_ifs <;> ring

/-- Constant-rate specialization of `symReturnDiag`:
$\tilde{D} = \frac{\beta^2(1 + 2\delta u)}{G(u)} D_{0,\mathrm{sym}}$. -/
theorem symReturnDiag_const [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    {R : Type*} [Field R] (δ β u : R) :
    symReturnDiag D (fun _ ↦ δ) (fun _ ↦ β) u =
      (β ^ 2 * (1 + 2 * δ * u) / homPairPoly δ β u) • symOutDegDiag D R := by
  ext w v
  rw [symReturnDiag_def]
  simp only [symOutDegDiag, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hwv : w = v
  · subst hwv
    simp only [↓reduceIte, symNeighbors_def, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : D.Adj w x ∧ D.Adj x w
    · rw [dite_eq_left hx, ite_eq_left hx]
      simp only [arcEpsilon_const, arcPairPoly_const]
      ring
    · rw [dite_eq_right hx, ite_eq_right hx]
      ring
  · simp [hwv]

/-- Constant-rate specialization of `symReturnDiag` when $D$ is symmetric:
$\tilde{D} = \frac{\beta^2(1 + 2\delta u)}{G(u)} D_0$. -/
theorem symReturnDiag_const_of_isSymmetric [Fintype V] [DecidableEq V]
    {D : Digraph V} (hsymm : D.IsSymmetric) [DecidableRel D.Adj]
    {R : Type*} [Field R] (δ β u : R) :
    symReturnDiag D (fun _ ↦ δ) (fun _ ↦ β) u =
      (β ^ 2 * (1 + 2 * δ * u) / homPairPoly δ β u) • outDegDiag D R := by
  rw [symReturnDiag_const, symOutDegDiag_eq_outDegDiag hsymm]

/-- Cleared-denominator reduced $N \times N$ matrix of repaired Corollary 1:
$$(1 + \delta u)(1 + (\beta + 2\delta)u) G(u) I_N
  - (1 + 2\delta u)\beta u \big(G(u) A_0^T + (1 + (\beta + 2\delta)u)^2 A_1\big)
  + \beta^2(1 + 2\delta u)(1 + (\beta + 2\delta)u) u^2 D_{0,\mathrm{sym}}.$$ -/
def homClearedMatrix [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [CommRing R] (δ β u : R) :
    Matrix V V R :=
  ((1 + δ * u) * (1 + (β + 2 * δ) * u) * homPairPoly δ β u) • (1 : Matrix V V R) -
    ((1 + 2 * δ * u) * β * u) •
      (homPairPoly δ β u • (asymAdjOne D R)ᵀ + (1 + (β + 2 * δ) * u) ^ 2 • symAdjOne D R) +
    (β ^ 2 * (1 + 2 * δ * u) * (1 + (β + 2 * δ) * u) * u ^ 2) • symOutDegDiag D R

private lemma homClearedMatrix_eq_smul [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [Field R] (δ β u : R)
    (hγ : 1 + (β + 2 * δ) * u ≠ 0) (hG : homPairPoly δ β u ≠ 0) :
    homClearedMatrix D δ β u =
      ((1 + (β + 2 * δ) * u) * homPairPoly δ β u) •
        ((1 : Matrix V V R) + u • recoveryMatrix (fun _ : V ↦ δ) -
          u • asymAdjMatrix D (fun _ ↦ δ) (fun _ ↦ β) u -
          u • symAdjMatrix D (fun _ ↦ δ) (fun _ ↦ β) u +
          u ^ 2 • symReturnDiag D (fun _ ↦ δ) (fun _ ↦ β) u) := by
  rw [asymAdjMatrix_const, symAdjMatrix_const, symReturnDiag_const]
  ext w v
  simp only [homClearedMatrix, recoveryMatrix_def, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    smul_eq_mul]
  set γ := 1 + (β + 2 * δ) * u
  set G := homPairPoly δ β u
  have h1 : γ * G * (u * (β * (1 + 2 * δ * u) / γ * asymAdjOne D R v w)) =
      u * β * (1 + 2 * δ * u) * G * asymAdjOne D R v w := by
    calc
      γ * G * (u * (β * (1 + 2 * δ * u) / γ * asymAdjOne D R v w))
        = (γ * (β * (1 + 2 * δ * u) / γ)) * (u * G * asymAdjOne D R v w) := by ring
      _ = (β * (1 + 2 * δ * u)) * (u * G * asymAdjOne D R v w) := by rw [mul_div_cancel₀ _ hγ]
      _ = u * β * (1 + 2 * δ * u) * G * asymAdjOne D R v w := by ring
  have h2 : γ * G * (u * (β * γ * (1 + 2 * δ * u) / G * symAdjOne D R w v)) =
      u * β * γ ^ 2 * (1 + 2 * δ * u) * symAdjOne D R w v := by
    calc
      γ * G * (u * (β * γ * (1 + 2 * δ * u) / G * symAdjOne D R w v))
        = (G * (β * γ * (1 + 2 * δ * u) / G)) * (u * γ * symAdjOne D R w v) := by ring
      _ = (β * γ * (1 + 2 * δ * u)) * (u * γ * symAdjOne D R w v) := by rw [mul_div_cancel₀ _ hG]
      _ = u * β * γ ^ 2 * (1 + 2 * δ * u) * symAdjOne D R w v := by ring
  have h3 : γ * G * (u ^ 2 * (β ^ 2 * (1 + 2 * δ * u) / G * symOutDegDiag D R w v)) =
      u ^ 2 * β ^ 2 * (1 + 2 * δ * u) * γ * symOutDegDiag D R w v := by
    calc
      γ * G * (u ^ 2 * (β ^ 2 * (1 + 2 * δ * u) / G * symOutDegDiag D R w v))
        = (G * (β ^ 2 * (1 + 2 * δ * u) / G)) * (u ^ 2 * γ * symOutDegDiag D R w v) := by ring
      _ = (β ^ 2 * (1 + 2 * δ * u)) * (u ^ 2 * γ * symOutDegDiag D R w v) := by
          rw [mul_div_cancel₀ _ hG]
      _ = u ^ 2 * β ^ 2 * (1 + 2 * δ * u) * γ * symOutDegDiag D R w v := by ring
  conv_rhs => rw [mul_add, mul_sub, mul_sub, mul_add, h1, h2, h3]
  split_ifs <;> ring

private lemma map_homClearedMatrix [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {A B : Type*} [CommRing A] [CommRing B]
    (ψ : A →+* B) (δ β u : A) :
    ψ.mapMatrix (homClearedMatrix D δ β u) = homClearedMatrix D (ψ δ) (ψ β) (ψ u) := by
  ext w v
  have hG : ψ (homPairPoly δ β u) = homPairPoly (ψ δ) (ψ β) (ψ u) := by
    simp only [homPairPoly, map_add, map_mul, map_pow, map_one, map_ofNat]
  have hA0 : ψ ((asymAdjOne D A)ᵀ w v) = (asymAdjOne D B)ᵀ w v := by
    simp only [transpose_apply, asymAdjOne_apply]; split_ifs <;> simp
  have hA1 : ψ (symAdjOne D A w v) = symAdjOne D B w v := by
    simp only [symAdjOne_apply]; split_ifs <;> simp
  have hD0 : ψ (symOutDegDiag D A w v) = symOutDegDiag D B w v := by
    simp only [symOutDegDiag, Matrix.diagonal_apply]; split_ifs <;> simp
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, homClearedMatrix, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_add, map_sub,
    map_mul, map_pow, map_one, map_ofNat, apply_ite ψ, map_zero, hG, hA0, hA1, hD0]

private lemma map_sisMetzlerMatrix_const [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {A B : Type*} [CommRing A] [CommRing B]
    (ψ : A →+* B) (δ β u : A) :
    ψ.mapMatrix (1 - u • sisMetzlerMatrix D (fun _ ↦ δ) (fun _ ↦ β)) =
      1 - ψ u • sisMetzlerMatrix D (fun _ ↦ ψ δ) (fun _ ↦ ψ β) := by
  ext i j
  rcases i with v | e <;> rcases j with w | f
  · by_cases hvw : v = w <;>
      simp [sisMetzlerMatrix_def, recoveryMatrix_def, hvw]
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
      reduceCtorEq, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, sisMetzlerMatrix_def,
      fromBlocks_apply₁₂, headIncidenceMatrix_mul_arcInfectionDiag, zero_sub, map_neg, map_mul,
      apply_ite ψ, map_zero]
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
      reduceCtorEq, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, sisMetzlerMatrix_def,
      fromBlocks_apply₂₁, arcTargetRecovDiag_mul_transpose_tailIncidenceMatrix, zero_sub,
      map_neg, map_mul, apply_ite ψ, map_zero]
  · by_cases hef : e = f <;>
      simp [sisMetzlerMatrix_def, arcInfectionDiag_def, arcOriginRecovDiag_def,
        arcTargetRecovDiag_def, hef, apply_ite ψ]

private lemma map_lam_sub_sisMetzlerMatrix_const [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {A B : Type*} [CommRing A] [CommRing B]
    (ψ : A →+* B) (δ β lam : A) :
    ψ.mapMatrix (lam • (1 : Matrix (V ⊕ D.arcSet) (V ⊕ D.arcSet) A) -
        sisMetzlerMatrix D (fun _ ↦ δ) (fun _ ↦ β)) =
      ψ lam • (1 : Matrix (V ⊕ D.arcSet) (V ⊕ D.arcSet) B) -
        sisMetzlerMatrix D (fun _ ↦ ψ δ) (fun _ ↦ ψ β) := by
  ext i j
  rcases i with v | e <;> rcases j with w | f
  · by_cases hvw : v = w <;>
      simp [sisMetzlerMatrix_def, recoveryMatrix_def, hvw]
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, reduceCtorEq, ↓reduceIte, smul_zero, sisMetzlerMatrix_def,
      fromBlocks_apply₁₂, headIncidenceMatrix_mul_arcInfectionDiag, zero_sub, map_neg,
      apply_ite ψ, map_zero]
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, reduceCtorEq, ↓reduceIte, smul_zero, sisMetzlerMatrix_def,
      fromBlocks_apply₂₁, arcTargetRecovDiag_mul_transpose_tailIncidenceMatrix, zero_sub,
      map_neg, apply_ite ψ, map_zero]
  · by_cases hef : e = f <;>
      simp [sisMetzlerMatrix_def, arcInfectionDiag_def, arcOriginRecovDiag_def,
        arcTargetRecovDiag_def, hef, apply_ite ψ]

private abbrev Poly3 := MvPolynomial (Fin 3) ℤ
private abbrev Frac3 := FractionRing Poly3
private noncomputable def frac3Map : Poly3 →+* Frac3 := algebraMap Poly3 Frac3
private noncomputable def poly3Var (i : Fin 3) : Poly3 := MvPolynomial.X i

private lemma frac3Map_injective : Function.Injective frac3Map :=
  IsFractionRing.injective Poly3 Frac3

/-- Universal three-variable polynomial identity transfer from `Frac3` to any commutative ring `R`.
-/
private lemma eval_mvPoly3_eq_of_fractionRing {R : Type*} [CommRing R] (δ β u : R)
    (lhs rhs : Poly3) (hK : frac3Map lhs = frac3Map rhs) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) ![δ, β, u] lhs =
      MvPolynomial.eval₂Hom (Int.castRingHom R) ![δ, β, u] rhs :=
  congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ![δ, β, u]) (frac3Map_injective hK)

/-- **Sharp Repaired Corollary 1 (Cleared-denominator polynomial form)**: over **any**
commutative ring $R$ and for **all** $\delta, \beta, u \in R$ (without non-vanishing or
$M_0, M_1 \ge N$ conditions),
$$(1 + (\beta + 2\delta)u)^N G(u)^N \det(I_{N+M} - u\mathcal{A})
  = (1 + (\beta + 2\delta)u)^{M_0} G(u)^{M_1} \det(M_{\mathrm{hom}}(u)).$$ -/
theorem corollary1_det_hom_poly [Fintype V] [DecidableEq V]
    {D : Digraph V} (hloop : D.IsLoopless) [DecidableRel D.Adj]
    {R : Type*} [CommRing R] (δ β u : R) :
    (1 + (β + 2 * δ) * u) ^ Fintype.card V * (homPairPoly δ β u) ^ Fintype.card V *
        (1 - u • sisMetzlerMatrix D (fun _ ↦ δ) (fun _ ↦ β)).det =
      (1 + (β + 2 * δ) * u) ^ #(asymArcs D) * (homPairPoly δ β u) ^ #(symArcPairs D) *
        (homClearedMatrix D δ β u).det := by
  let φ := frac3Map
  let δS := poly3Var 0
  let βS := poly3Var 1
  let uS := poly3Var 2
  have hγK : 1 + (φ βS + 2 * φ δS) * φ uS ≠ 0 := by
    intro h0
    have hS0 : 1 + (βS + 2 * δS) * uS = 0 :=
      frac3Map_injective (by simpa [map_add, map_mul, map_one, map_ofNat, φ] using h0)
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 3 ↦ (0 : ℤ))) hS0
    simp [δS, βS, uS, poly3Var] at hev
  have hGK : homPairPoly (φ δS) (φ βS) (φ uS) ≠ 0 := by
    intro h0
    have hS0 : homPairPoly δS βS uS = 0 :=
      frac3Map_injective (by
        simpa [homPairPoly, map_add, map_mul, map_pow, map_one, map_ofNat, φ] using h0)
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 3 ↦ (0 : ℤ))) hS0
    simp [homPairPoly, δS, βS, uS, poly3Var] at hev
  have hγe : ∀ e : D.arcSet, 1 + arcGamma D (fun _ ↦ φ δS) (fun _ ↦ φ βS) e * φ uS ≠ 0 :=
    fun e ↦ by simpa using hγK
  have hGe : ∀ (e : D.arcSet) (hrev : D.Adj e.1.2 e.1.1),
      arcPairPoly D (fun _ ↦ φ δS) (fun _ ↦ φ βS) e hrev (φ uS) ≠ 0 :=
    fun e hrev ↦ by simpa using hGK
  have hfield := det_one_sub_smul_sisMetzlerMatrix hloop
    (fun _ : V ↦ φ δS) (fun _ : D.arcSet ↦ φ βS) (φ uS) hγe hGe
  have hprodγ : (∏ e ∈ asymArcs D, (1 + arcGamma D (fun _ ↦ φ δS) (fun _ ↦ φ βS) e * φ uS)) =
      (1 + (φ βS + 2 * φ δS) * φ uS) ^ #(asymArcs D) := by
    simp only [arcGamma_const, Finset.prod_const]
  have hprodG : (∏ p ∈ symArcPairs D, pairPoly D (fun _ ↦ φ δS) (fun _ ↦ φ βS) (φ uS) p) =
      (homPairPoly (φ δS) (φ βS) (φ uS)) ^ #(symArcPairs D) := by
    rw [Finset.prod_congr rfl fun p hp ↦ pairPoly_const_of_mem_symArcPairs D _ _ _ hp,
      Finset.prod_const]
  have hG_map : φ (homPairPoly δS βS uS) = homPairPoly (φ δS) (φ βS) (φ uS) := by
    simp only [homPairPoly, map_add, map_mul, map_pow, map_one, map_ofNat, φ]
  have hK : φ ((1 + (βS + 2 * δS) * uS) ^ Fintype.card V *
      (homPairPoly δS βS uS) ^ Fintype.card V *
        (1 - uS • sisMetzlerMatrix D (fun _ ↦ δS) (fun _ ↦ βS)).det) =
      φ ((1 + (βS + 2 * δS) * uS) ^ #(asymArcs D) *
        (homPairPoly δS βS uS) ^ #(symArcPairs D) *
        (homClearedMatrix D δS βS uS).det) := by
    simp only [map_mul, map_pow, map_add, map_one, map_ofNat, hG_map, RingHom.map_det,
      map_sisMetzlerMatrix_const, map_homClearedMatrix]
    rw [hfield, hprodγ, hprodG, homClearedMatrix_eq_smul D _ _ _ hγK hGK, Matrix.det_smul, mul_pow]
    ring
  have hres := eval_mvPoly3_eq_of_fractionRing δ β u _ _ hK
  simp only [map_mul, map_pow, map_add, map_one, map_ofNat, RingHom.map_det,
    map_sisMetzlerMatrix_const, map_homClearedMatrix, poly3Var, δS, βS, uS] at hres
  simpa [homPairPoly] using hres

/-- **Sharp Repaired Corollary 1 (Field integer-power form)**: for any finite loopless digraph $D$
with $N$ vertices, $M_0$ asymmetric arcs, and $M_1$ unordered symmetric arc pairs, any field $R$,
constant rates $\delta, \beta \in R$, and $u \in R$ with $1 + (\beta + 2\delta)u \neq 0$ and
$G(u) \neq 0$ (allowing arbitrary $M_0, M_1, N$, including $M_0 = 0$ on symmetric digraphs),
$$\det(I_{N+M} - u\mathcal{A}) = (1 + (\beta + 2\delta)u)^{M_0 - N} G(u)^{M_1 - N}
  \det(M_{\mathrm{hom}}(u)).$$ -/
theorem corollary1_det_hom [Fintype V] [DecidableEq V]
    {D : Digraph V} (hloop : D.IsLoopless) [DecidableRel D.Adj]
    {R : Type*} [Field R] (δ β u : R)
    (hγ : 1 + (β + 2 * δ) * u ≠ 0) (hG : homPairPoly δ β u ≠ 0) :
    (1 - u • sisMetzlerMatrix D (fun _ ↦ δ) (fun _ ↦ β)).det =
      (1 + (β + 2 * δ) * u) ^ ((#(asymArcs D) : ℤ) - (Fintype.card V : ℤ)) *
        (homPairPoly δ β u) ^ ((#(symArcPairs D) : ℤ) - (Fintype.card V : ℤ)) *
        (homClearedMatrix D δ β u).det := by
  have hpoly := corollary1_det_hom_poly hloop δ β u
  have hpow : ((1 + (β + 2 * δ) * u) ^ Fintype.card V *
      (homPairPoly δ β u) ^ Fintype.card V) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hγ) (pow_ne_zero _ hG)
  apply mul_left_cancel₀ hpow
  rw [hpoly]
  have h1 : (1 + (β + 2 * δ) * u) ^ Fintype.card V *
      (1 + (β + 2 * δ) * u) ^ ((#(asymArcs D) : ℤ) - (Fintype.card V : ℤ)) =
      (1 + (β + 2 * δ) * u) ^ #(asymArcs D) := by
    rw [← zpow_natCast (1 + (β + 2 * δ) * u) (Fintype.card V), ← zpow_add₀ hγ,
      add_sub_cancel, zpow_natCast]
  have h2 : (homPairPoly δ β u) ^ Fintype.card V *
      (homPairPoly δ β u) ^ ((#(symArcPairs D) : ℤ) - (Fintype.card V : ℤ)) =
      (homPairPoly δ β u) ^ #(symArcPairs D) := by
    rw [← zpow_natCast (homPairPoly δ β u) (Fintype.card V), ← zpow_add₀ hG,
      add_sub_cancel, zpow_natCast]
  linear_combination
    (homPairPoly δ β u) ^ #(symArcPairs D) * (homClearedMatrix D δ β u).det * h1.symm +
    (1 + (β + 2 * δ) * u) ^ Fintype.card V *
      (1 + (β + 2 * δ) * u) ^ ((#(asymArcs D) : ℤ) - (Fintype.card V : ℤ)) *
      (homClearedMatrix D δ β u).det * h2.symm

/-- **Sharp Repaired Corollary 1 for symmetric digraphs**: when $D$ is symmetric ($M_0 = 0$),
`symOutDegDiag` coincides with `outDegDiag`. -/
theorem corollary1_det_hom_of_isSymmetric [Fintype V] [DecidableEq V]
    {D : Digraph V} (hloop : D.IsLoopless) (hsymm : D.IsSymmetric) [DecidableRel D.Adj]
    {R : Type*} [Field R] (δ β u : R)
    (hγ : 1 + (β + 2 * δ) * u ≠ 0) (hG : homPairPoly δ β u ≠ 0) :
    (1 - u • sisMetzlerMatrix D (fun _ ↦ δ) (fun _ ↦ β)).det =
      (1 + (β + 2 * δ) * u) ^ ((#(asymArcs D) : ℤ) - (Fintype.card V : ℤ)) *
        (homPairPoly δ β u) ^ ((#(symArcPairs D) : ℤ) - (Fintype.card V : ℤ)) *
        (((1 + δ * u) * (1 + (β + 2 * δ) * u) * homPairPoly δ β u) • (1 : Matrix V V R) -
          ((1 + 2 * δ * u) * β * u) •
            (homPairPoly δ β u • (asymAdjOne D R)ᵀ +
              ((1 + (β + 2 * δ) * u) ^ 2) • symAdjOne D R) +
          (β ^ 2 * (1 + 2 * δ * u) * (1 + (β + 2 * δ) * u) * u ^ 2) • outDegDiag D R).det := by
  rw [corollary1_det_hom hloop δ β u hγ hG, homClearedMatrix,
    symOutDegDiag_eq_outDegDiag hsymm]

end HomogeneousDigraph

/-! ### 2. Symmetric Digraph of a Simple Graph and Repaired Corollary 2 -/

section SymmetricGraph

variable {V : Type*}

/-- Decidable adjacency on `G.toDigraph` inherited from `G.Adj`. -/
local instance instDecidableRelToDigraphAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel G.toDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u v))

/-- Diagonal degree matrix $\mathbf{D}_G = \mathrm{diag}(\deg_G(v))_{v \in V}$ of a simple graph
$G$. -/
abbrev degDiagMatrix [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (R : Type*) [AddMonoidWithOne R] :
    Matrix V V R :=
  G.degMatrix R

private lemma asymArcs_eq_filter [Fintype V]
    (D : Digraph V) [DecidableRel D.Adj] :
    asymArcs D = Finset.univ.filter (fun e : D.arcSet ↦ ¬ D.Adj e.1.2 e.1.1) := rfl

private lemma symArcs_eq_filter [Fintype V]
    (D : Digraph V) [DecidableRel D.Adj] :
    symArcs D = Finset.univ.filter (fun e : D.arcSet ↦ D.Adj e.1.2 e.1.1) := rfl

private lemma symArcPairs_eq_image [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] :
    symArcPairs D = (symArcs D).image (fun e ↦ s(e.1.1, e.1.2)) := rfl

/-- The bidirected digraph `G.toDigraph` of a simple graph has no asymmetric arcs ($M_0 = 0$). -/
@[simp] theorem asymArcs_toDigraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    asymArcs G.toDigraph = ∅ := by
  ext e
  rw [asymArcs_eq_filter]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.toDigraph_adj,
    Finset.notMem_empty, iff_false, not_not]
  exact e.2.symm

/-- The unordered symmetric arc pairs of `G.toDigraph` coincide with `G.edgeFinset`. -/
theorem symArcPairs_toDigraph_eq_edgeFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    symArcPairs G.toDigraph = G.edgeFinset := by
  ext p
  induction p using Sym2.ind with
  | _ u v =>
    rw [symArcPairs_eq_image, symArcs_eq_filter]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.toDigraph_adj, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    refine ⟨?_, fun huv ↦ ⟨⟨(u, v), huv⟩, huv.symm, rfl⟩⟩
    rintro ⟨⟨⟨x, y⟩, hxy⟩, _, hp⟩
    rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy
    · exact hxy.symm

/-- The number of unordered symmetric arc pairs of `G.toDigraph` equals $M = |E(G)|$. -/
@[simp] theorem card_symArcPairs_toDigraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(symArcPairs G.toDigraph) = #G.edgeFinset := by
  rw [symArcPairs_toDigraph_eq_edgeFinset]

/-- Out-degree in `G.toDigraph` equals vertex degree in `G`. -/
@[scoped simp] theorem outDegree_toDigraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    G.toDigraph.outDegree v = G.degree v := by
  rw [Digraph.outDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]

/-- Total number of arcs of `G.toDigraph` equals $2M = 2|E(G)|$. -/
theorem card_arcSet_toDigraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card G.toDigraph.arcSet = 2 * #G.edgeFinset := by
  have hcard : Fintype.card G.toDigraph.arcSet = G.toDigraph.arcCount := by
    rw [Digraph.arcCount_eq_card_filter]
    exact Fintype.card_subtype (fun e : V × V ↦ G.toDigraph.Adj e.1 e.2)
  rw [hcard, ← Digraph.sum_outDegree_eq_arcCount]
  simp_rw [outDegree_toDigraph]
  exact G.sum_degrees_eq_twice_card_edges

/-- Asymmetric adjacency matrix $A_0$ vanishes for `G.toDigraph`. -/
@[simp] theorem asymAdjOne_toDigraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [Zero R] [One R] :
    asymAdjOne G.toDigraph R = 0 := by
  ext u v
  simp only [asymAdjOne_apply, SimpleGraph.toDigraph_adj, Matrix.zero_apply, ite_eq_right_iff,
    and_imp]
  exact fun huv hvu ↦ (hvu huv.symm).elim

/-- Symmetric adjacency matrix $A_1$ of `G.toDigraph` equals the graph adjacency matrix
$\mathbf{A}(G)$. -/
@[simp] theorem symAdjOne_toDigraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [Zero R] [One R] :
    symAdjOne G.toDigraph R = G.adjMatrix R := by
  ext u v
  simp only [symAdjOne_apply, SimpleGraph.toDigraph_adj, SimpleGraph.adjMatrix_apply]
  exact if_congr ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm⟩⟩ rfl rfl

/-- Out-degree diagonal matrix $D_0$ of `G.toDigraph` equals $\mathbf{D}_G$. -/
@[simp] theorem outDegDiag_toDigraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [Semiring R] :
    outDegDiag G.toDigraph R = degDiagMatrix G R := by
  ext u v
  by_cases huv : u = v <;>
    simp [degDiagMatrix, SimpleGraph.degMatrix, huv]

/-- Symmetric out-degree diagonal matrix $D_{0,\mathrm{sym}}$ of `G.toDigraph` equals
$\mathbf{D}_G$. -/
@[simp] theorem symOutDegDiag_toDigraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [Semiring R] :
    symOutDegDiag G.toDigraph R = degDiagMatrix G R := by
  rw [symOutDegDiag_eq_outDegDiag G.isSymmetric_toDigraph, outDegDiag_toDigraph]

/-- Reduced $N \times N$ matrix of repaired Corollary 2:
$$(1 + \delta u) G(u) I_N - (1 + 2\delta u)\beta u (1 + (\beta + 2\delta)u)\mathbf{A}(G)
  + \beta^2 (1 + 2\delta u) u^2 \mathbf{D}_G.$$ -/
def symGraphReducedMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*} [Ring R] (δ β u : R) :
    Matrix V V R :=
  ((1 + δ * u) * homPairPoly δ β u) • (1 : Matrix V V R) -
    ((1 + 2 * δ * u) * β * u * (1 + (β + 2 * δ) * u)) • G.adjMatrix R +
    (β ^ 2 * (1 + 2 * δ * u) * u ^ 2) • degDiagMatrix G R

private lemma homClearedMatrix_toDigraph_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*} [CommRing R] (δ β u : R) :
    homClearedMatrix G.toDigraph δ β u =
      (1 + (β + 2 * δ) * u) • symGraphReducedMatrix G δ β u := by
  ext w v
  dsimp only [homClearedMatrix, symGraphReducedMatrix]
  simp only [asymAdjOne_toDigraph, symAdjOne_toDigraph, symOutDegDiag_toDigraph,
    Matrix.transpose_zero, smul_zero, zero_add, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

private lemma map_symGraphReducedMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Type*} [CommRing A] [CommRing B]
    (ψ : A →+* B) (δ β u : A) :
    ψ.mapMatrix (symGraphReducedMatrix G δ β u) =
      symGraphReducedMatrix G (ψ δ) (ψ β) (ψ u) := by
  ext w v
  dsimp only [symGraphReducedMatrix]
  have hG : ψ (homPairPoly δ β u) = homPairPoly (ψ δ) (ψ β) (ψ u) := by
    simp only [homPairPoly, map_add, map_mul, map_pow, map_one, map_ofNat]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply, degDiagMatrix,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, smul_eq_mul, map_add, map_sub, map_mul,
    map_pow, map_one, map_natCast, map_ofNat, apply_ite ψ, map_zero, hG]

/-- **Sharp Repaired Corollary 2 (Cleared-denominator polynomial form)**: for any finite simple
graph $G$ with $N = |V(G)|$ vertices and $M = |E(G)|$ edges, any commutative ring $R$, and any
$\delta, \beta, u \in R$,
$$G(u)^N \det(I_{N+2M} - u\mathcal{A})
  = G(u)^M \det\big((1 + \delta u) G(u) I_N
      - (1 + 2\delta u)\beta u (1 + (\beta + 2\delta)u)\mathbf{A}(G)
      + \beta^2(1 + 2\delta u) u^2 \mathbf{D}_G\big).$$ -/
theorem corollary2_det_symGraph_poly [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*} [CommRing R] (δ β u : R) :
    (homPairPoly δ β u) ^ Fintype.card V *
        (1 - u • sisMetzlerMatrix G.toDigraph (fun _ ↦ δ) (fun _ ↦ β)).det =
      (homPairPoly δ β u) ^ #G.edgeFinset * (symGraphReducedMatrix G δ β u).det := by
  let φ := frac3Map
  let δS := poly3Var 0
  let βS := poly3Var 1
  let uS := poly3Var 2
  have hγK : 1 + (φ βS + 2 * φ δS) * φ uS ≠ 0 := by
    intro h0
    have hS0 : 1 + (βS + 2 * δS) * uS = 0 :=
      frac3Map_injective (by simpa [map_add, map_mul, map_one, map_ofNat, φ] using h0)
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 3 ↦ (0 : ℤ))) hS0
    simp [δS, βS, uS, poly3Var] at hev
  have hcor1 := corollary1_det_hom_poly G.isLoopless_toDigraph (φ δS) (φ βS) (φ uS)
  simp only [asymArcs_toDigraph, Finset.card_empty, pow_zero, one_mul,
    card_symArcPairs_toDigraph, homClearedMatrix_toDigraph_eq, Matrix.det_smul] at hcor1
  have hpow_ne : (1 + (φ βS + 2 * φ δS) * φ uS) ^ Fintype.card V ≠ 0 := pow_ne_zero _ hγK
  have hG_map : φ (homPairPoly δS βS uS) = homPairPoly (φ δS) (φ βS) (φ uS) := by
    simp only [homPairPoly, map_add, map_mul, map_pow, map_one, map_ofNat, φ]
  have hK : φ ((homPairPoly δS βS uS) ^ Fintype.card V *
      (1 - uS • sisMetzlerMatrix G.toDigraph (fun _ ↦ δS) (fun _ ↦ βS)).det) =
      φ ((homPairPoly δS βS uS) ^ #G.edgeFinset * (symGraphReducedMatrix G δS βS uS).det) := by
    simp only [map_mul, map_pow, hG_map, RingHom.map_det, map_sisMetzlerMatrix_const,
      map_symGraphReducedMatrix]
    apply mul_left_cancel₀ hpow_ne
    calc
      (1 + (φ βS + 2 * φ δS) * φ uS) ^ Fintype.card V *
          ((homPairPoly (φ δS) (φ βS) (φ uS)) ^ Fintype.card V *
            (1 - φ uS • sisMetzlerMatrix G.toDigraph (fun _ ↦ φ δS) (fun _ ↦ φ βS)).det)
        = (1 + (φ βS + 2 * φ δS) * φ uS) ^ Fintype.card V *
            (homPairPoly (φ δS) (φ βS) (φ uS)) ^ Fintype.card V *
            (1 - φ uS • sisMetzlerMatrix G.toDigraph (fun _ ↦ φ δS) (fun _ ↦ φ βS)).det := by
          ring
      _ = (homPairPoly (φ δS) (φ βS) (φ uS)) ^ #G.edgeFinset *
            ((1 + (φ βS + 2 * φ δS) * φ uS) ^ Fintype.card V *
              (symGraphReducedMatrix G (φ δS) (φ βS) (φ uS)).det) := hcor1
      _ = (1 + (φ βS + 2 * φ δS) * φ uS) ^ Fintype.card V *
            ((homPairPoly (φ δS) (φ βS) (φ uS)) ^ #G.edgeFinset *
              (symGraphReducedMatrix G (φ δS) (φ βS) (φ uS)).det) := by ring
  have hres := eval_mvPoly3_eq_of_fractionRing δ β u _ _ hK
  simp only [map_mul, map_pow, RingHom.map_det, map_sisMetzlerMatrix_const,
    map_symGraphReducedMatrix, poly3Var, δS, βS, uS] at hres
  simpa [homPairPoly] using hres

/-- **Sharp Repaired Corollary 2 (Field integer-power form)**: over any field $R$ and for **all**
vertex/edge counts $N, M$ (including trees with $M = N - 1$) whenever $G(u) \neq 0$,
$$\det(I_{N+2M} - u\mathcal{A}) = G(u)^{M - N} \det(M_{\mathrm{sym}}(u)).$$ -/
theorem corollary2_det_symGraph_zpow [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*} [Field R] (δ β u : R)
    (hG : homPairPoly δ β u ≠ 0) :
    (1 - u • sisMetzlerMatrix G.toDigraph (fun _ ↦ δ) (fun _ ↦ β)).det =
      (homPairPoly δ β u) ^ ((#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) *
        (symGraphReducedMatrix G δ β u).det := by
  have hpoly := corollary2_det_symGraph_poly G δ β u
  have hpow : (homPairPoly δ β u) ^ Fintype.card V ≠ 0 := pow_ne_zero _ hG
  apply mul_left_cancel₀ hpow
  rw [hpoly, ← mul_assoc]
  conv_rhs => rw [← zpow_natCast (homPairPoly δ β u), ← zpow_add₀ hG]
  congr 1
  rw [add_sub_cancel, zpow_natCast]

/-- **Sharp Repaired Corollary 2 (Field natural-power form)**: over any field $R$ when
$N \le M$ and $G(u) \neq 0$,
$$\det(I_{N+2M} - u\mathcal{A}) = G(u)^{M - N} \det(M_{\mathrm{sym}}(u)).$$ -/
theorem corollary2_det_symGraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*} [Field R] (δ β u : R)
    (hNM : Fintype.card V ≤ #G.edgeFinset) (hG : homPairPoly δ β u ≠ 0) :
    (1 - u • sisMetzlerMatrix G.toDigraph (fun _ ↦ δ) (fun _ ↦ β)).det =
      (homPairPoly δ β u) ^ (#G.edgeFinset - Fintype.card V) *
        (symGraphReducedMatrix G δ β u).det := by
  rw [corollary2_det_symGraph_zpow G δ β u hG, ← Int.ofNat_sub hNM, zpow_natCast]

/-! ### 3. Regular Simple Graphs and Repaired Corollaries 3, 4, and 5 -/

/-- For a $d$-regular simple graph $G$, $\mathbf{D}_G = d I_N$. -/
theorem degDiagMatrix_eq_of_isRegularOfDegree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (R : Type*) [Ring R] :
    degDiagMatrix G R = (d : R) • (1 : Matrix V V R) := by
  ext u v
  simp [degDiagMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply, hreg.degree_eq u,
    Matrix.one_apply]

/-- Handshaking inequality for $d$-regular graphs with $d \ge 2$: $N = |V(G)| \le |E(G)| = M$. -/
theorem card_vertices_le_card_edgeFinset_of_isRegularOfDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) :
    Fintype.card V ≤ #G.edgeFinset := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp_rw [hreg.degree_eq] at hsum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have h2 : 2 * Fintype.card V ≤ Fintype.card V * d := by nlinarith
  omega

/-- Vertex scalar polynomial $P_3(u)$ of repaired Corollary 3:
$$1 + (2\beta + 5\delta)u + (2\delta(\beta + 4\delta + 2\beta) + d\beta^2)u^2
  + 2\delta(2\delta(\delta + \beta) + d\beta^2)u^3.$$ -/
def regVertexPoly {R : Type*} [Ring R] (d : ℕ) (δ β u : R) : R :=
  1 + (2 * β + 5 * δ) * u + (2 * δ * (β + 4 * δ + 2 * β) + (d : R) * β ^ 2) * u ^ 2 +
    2 * δ * (2 * δ * (δ + β) + (d : R) * β ^ 2) * u ^ 3

/-- Adjacency scalar polynomial $Q_3(u) = \beta u(1 + 2\delta u)(1 + (\beta + 2\delta)u)$ of
repaired Corollary 3. -/
def regAdjPoly {R : Type*} [Ring R] (δ β u : R) : R :=
  β * u * (1 + 2 * δ * u) * (1 + (β + 2 * δ) * u)

/-- Reduced $N \times N$ matrix $P_3(u) I_N - Q_3(u) \mathbf{A}(G)$ of repaired Corollary 3. -/
def regReducedMatrix [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*} [Ring R] (d : ℕ) (δ β u : R) :
    Matrix V V R :=
  regVertexPoly d δ β u • (1 : Matrix V V R) - regAdjPoly δ β u • G.adjMatrix R

/-- On a $d$-regular simple graph $G$, `symGraphReducedMatrix` simplifies to `regReducedMatrix`. -/
theorem symGraphReducedMatrix_eq_regReducedMatrix [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {R : Type*} [CommRing R] (δ β u : R) :
    symGraphReducedMatrix G δ β u = regReducedMatrix G d δ β u := by
  ext w v
  simp only [symGraphReducedMatrix, degDiagMatrix_eq_of_isRegularOfDegree hreg, regReducedMatrix,
    regVertexPoly, regAdjPoly, homPairPoly, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  ring

/-- **Sharp Repaired Corollary 3 (Cleared-denominator polynomial form)**: for any finite
$d$-regular simple graph $G$, any commutative ring $R$, and any $\delta, \beta, u \in R$,
$$G(u)^N \det(I_{N+2M} - u\mathcal{A}) = G(u)^M \det(P_3(u) I_N - Q_3(u)\mathbf{A}(G)).$$ -/
theorem corollary3_det_regular_poly [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {R : Type*} [CommRing R] (δ β u : R) :
    (homPairPoly δ β u) ^ Fintype.card V *
        (1 - u • sisMetzlerMatrix G.toDigraph (fun _ ↦ δ) (fun _ ↦ β)).det =
      (homPairPoly δ β u) ^ #G.edgeFinset * (regReducedMatrix G d δ β u).det := by
  rw [corollary2_det_symGraph_poly, symGraphReducedMatrix_eq_regReducedMatrix hreg]

/-- **Sharp Repaired Corollary 3 (Field integer-power form)**: over any field $R$ and for **all**
$d \ge 0$ (including $1$-regular graphs / trees) whenever $G(u) \neq 0$,
$$\det(I_{N+2M} - u\mathcal{A}) = G(u)^{M - N} \det(P_3(u) I_N - Q_3(u)\mathbf{A}(G)).$$ -/
theorem corollary3_det_regular_zpow [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {R : Type*} [Field R] (δ β u : R) (hG : homPairPoly δ β u ≠ 0) :
    (1 - u • sisMetzlerMatrix G.toDigraph (fun _ ↦ δ) (fun _ ↦ β)).det =
      (homPairPoly δ β u) ^ ((#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) *
        (regReducedMatrix G d δ β u).det := by
  rw [corollary2_det_symGraph_zpow G δ β u hG, symGraphReducedMatrix_eq_regReducedMatrix hreg]

/-- **Sharp Repaired Corollary 3 (Field natural-power form for $d \ge 2$)**: over any field $R$
when $2 \le d$ and $G(u) \neq 0$,
$$\det(I_{N+2M} - u\mathcal{A}) = G(u)^{M - N} \det(P_3(u) I_N - Q_3(u)\mathbf{A}(G)).$$ -/
theorem corollary3_det_regular [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 2 ≤ d) {R : Type*} [Field R] (δ β u : R) (hG : homPairPoly δ β u ≠ 0) :
    (1 - u • sisMetzlerMatrix G.toDigraph (fun _ ↦ δ) (fun _ ↦ β)).det =
      (homPairPoly δ β u) ^ (#G.edgeFinset - Fintype.card V) *
        (regReducedMatrix G d δ β u).det := by
  rw [corollary2_det_symGraph G δ β u
    (card_vertices_le_card_edgeFinset_of_isRegularOfDegree hreg hd) hG,
    symGraphReducedMatrix_eq_regReducedMatrix hreg]

/-- Homogenized pair quadratic $\lambda^2 + 2(\beta + 2\delta)\lambda + 4\delta(\delta + \beta)$. -/
def homPairCharPoly {R : Type*} [Ring R] (δ β lam : R) : R :=
  lam ^ 2 + 2 * (β + 2 * δ) * lam + 4 * δ * (δ + β)

/-- Homogenized vertex cubic polynomial of repaired Corollary 4:
$$\lambda^3 + (2\beta + 5\delta)\lambda^2 + (2\delta(\beta + 4\delta + 2\beta) + d\beta^2)\lambda
  + 2\delta(2\delta(\delta + \beta) + d\beta^2).$$ -/
def regVertexCharPoly {R : Type*} [Ring R] (d : ℕ) (δ β lam : R) : R :=
  lam ^ 3 + (2 * β + 5 * δ) * lam ^ 2 +
    (2 * δ * (β + 4 * δ + 2 * β) + (d : R) * β ^ 2) * lam +
    2 * δ * (2 * δ * (δ + β) + (d : R) * β ^ 2)

/-- Homogenized adjacency quadratic $\beta(\lambda + 2\delta)(\lambda + \beta + 2\delta)$ of
repaired Corollary 4. -/
def regAdjCharPoly {R : Type*} [Ring R] (δ β lam : R) : R :=
  β * (lam + 2 * δ) * (lam + (β + 2 * δ))

/-- Homogenized reduced $N \times N$ matrix of repaired Corollary 4. -/
def regReducedCharMatrix [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*} [Ring R] (d : ℕ) (δ β lam : R) :
    Matrix V V R :=
  regVertexCharPoly d δ β lam • (1 : Matrix V V R) - regAdjCharPoly δ β lam • G.adjMatrix R

private lemma homPairCharPoly_eq_mul_homPairPoly_inv {R : Type*} [Field R] (δ β lam : R)
    (hlam : lam ≠ 0) :
    homPairCharPoly δ β lam = lam ^ 2 * homPairPoly δ β lam⁻¹ := by
  dsimp [homPairCharPoly, homPairPoly]
  field_simp [hlam]

private lemma regReducedCharMatrix_eq_smul_inv [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*} [Field R] (d : ℕ) (δ β lam : R)
    (hlam : lam ≠ 0) :
    regReducedCharMatrix G d δ β lam = lam ^ 3 • regReducedMatrix G d δ β lam⁻¹ := by
  ext w v
  simp only [regReducedCharMatrix, regReducedMatrix, regVertexCharPoly, regAdjCharPoly,
    regVertexPoly, regAdjPoly, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  field_simp [hlam]

private lemma map_regReducedCharMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Type*} [CommRing A] [CommRing B]
    (ψ : A →+* B) (d : ℕ) (δ β lam : A) :
    ψ.mapMatrix (regReducedCharMatrix G d δ β lam) =
      regReducedCharMatrix G d (ψ δ) (ψ β) (ψ lam) := by
  ext w v
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, regReducedCharMatrix,
    regVertexCharPoly, regAdjCharPoly, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    SimpleGraph.adjMatrix_apply, smul_eq_mul, map_sub, map_add, map_mul, map_pow, map_natCast,
    map_ofNat, apply_ite ψ, map_one, map_zero]

/-- **Sharp Repaired Corollary 4 (Cleared-denominator polynomial form)**: over **any**
commutative ring $R$ and for **all** $\delta, \beta, \lambda \in R$ (including $\lambda = 0$ and
trees),
$$(\lambda^2 + 2(\beta + 2\delta)\lambda + 4\delta(\delta + \beta))^N
    \det(\lambda I_{N+2M} - \mathcal{A})
  = (\lambda^2 + 2(\beta + 2\delta)\lambda + 4\delta(\delta + \beta))^M
    \det(M_{\mathrm{char}}(\lambda)).$$ -/
theorem corollary4_charpoly_regular_poly [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {R : Type*} [CommRing R] (δ β lam : R) :
    (homPairCharPoly δ β lam) ^ Fintype.card V *
        (lam • (1 : Matrix (V ⊕ G.toDigraph.arcSet) (V ⊕ G.toDigraph.arcSet) R) -
          sisMetzlerMatrix G.toDigraph (fun _ ↦ δ) (fun _ ↦ β)).det =
      (homPairCharPoly δ β lam) ^ #G.edgeFinset * (regReducedCharMatrix G d δ β lam).det := by
  let φ := frac3Map
  let δS := poly3Var 0
  let βS := poly3Var 1
  let lamS := poly3Var 2
  have hlamK : φ lamS ≠ 0 := by
    intro h0
    have hS0 : lamS = 0 := frac3Map_injective (by simpa [φ] using h0)
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 3 ↦ (1 : ℤ))) hS0
    simp [lamS, poly3Var] at hev
  have hcor3 := corollary3_det_regular_poly hreg (φ δS) (φ βS) (φ lamS)⁻¹
  have hmat_hom :
      (φ lamS • (1 : Matrix (V ⊕ G.toDigraph.arcSet) (V ⊕ G.toDigraph.arcSet) Frac3) -
        sisMetzlerMatrix G.toDigraph (fun _ ↦ φ δS) (fun _ ↦ φ βS)) =
      φ lamS • (1 - (φ lamS)⁻¹ •
        sisMetzlerMatrix G.toDigraph (fun _ ↦ φ δS) (fun _ ↦ φ βS)) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hlamK, one_smul]
  have hdet_hom :
      (φ lamS • (1 : Matrix (V ⊕ G.toDigraph.arcSet) (V ⊕ G.toDigraph.arcSet) Frac3) -
        sisMetzlerMatrix G.toDigraph (fun _ ↦ φ δS) (fun _ ↦ φ βS)).det =
      (φ lamS) ^ (Fintype.card V + 2 * #G.edgeFinset) *
        (1 - (φ lamS)⁻¹ •
          sisMetzlerMatrix G.toDigraph (fun _ ↦ φ δS) (fun _ ↦ φ βS)).det := by
    rw [hmat_hom, Matrix.det_smul, Fintype.card_sum, card_arcSet_toDigraph]
  have hG_map : φ (homPairCharPoly δS βS lamS) = homPairCharPoly (φ δS) (φ βS) (φ lamS) := by
    simp only [homPairCharPoly, map_add, map_mul, map_pow, map_ofNat, φ]
  have hK : φ ((homPairCharPoly δS βS lamS) ^ Fintype.card V *
      (lamS • (1 : Matrix (V ⊕ G.toDigraph.arcSet) (V ⊕ G.toDigraph.arcSet) Poly3) -
        sisMetzlerMatrix G.toDigraph (fun _ ↦ δS) (fun _ ↦ βS)).det) =
      φ ((homPairCharPoly δS βS lamS) ^ #G.edgeFinset *
        (regReducedCharMatrix G d δS βS lamS).det) := by
    simp only [map_mul, map_pow, hG_map, RingHom.map_det, map_lam_sub_sisMetzlerMatrix_const,
      map_regReducedCharMatrix]
    rw [hdet_hom, homPairCharPoly_eq_mul_homPairPoly_inv _ _ _ hlamK,
      regReducedCharMatrix_eq_smul_inv G d _ _ _ hlamK, Matrix.det_smul, mul_pow, mul_pow]
    have hpowL : ((φ lamS) ^ 2) ^ Fintype.card V *
        (homPairPoly (φ δS) (φ βS) (φ lamS)⁻¹) ^ Fintype.card V *
        ((φ lamS) ^ (Fintype.card V + 2 * #G.edgeFinset) *
          (1 - (φ lamS)⁻¹ •
            sisMetzlerMatrix G.toDigraph (fun _ ↦ φ δS) (fun _ ↦ φ βS)).det) =
        (φ lamS) ^ (3 * Fintype.card V + 2 * #G.edgeFinset) *
          ((homPairPoly (φ δS) (φ βS) (φ lamS)⁻¹) ^ Fintype.card V *
            (1 - (φ lamS)⁻¹ •
              sisMetzlerMatrix G.toDigraph (fun _ ↦ φ δS) (fun _ ↦ φ βS)).det) := by
      have hp : ((φ lamS) ^ 2) ^ Fintype.card V *
          (φ lamS) ^ (Fintype.card V + 2 * #G.edgeFinset) =
          (φ lamS) ^ (3 * Fintype.card V + 2 * #G.edgeFinset) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      linear_combination (homPairPoly (φ δS) (φ βS) (φ lamS)⁻¹) ^ Fintype.card V *
        (1 - (φ lamS)⁻¹ • sisMetzlerMatrix G.toDigraph (fun _ ↦ φ δS) (fun _ ↦ φ βS)).det * hp
    have hpowR : ((φ lamS) ^ 2) ^ #G.edgeFinset *
        (homPairPoly (φ δS) (φ βS) (φ lamS)⁻¹) ^ #G.edgeFinset *
        (((φ lamS) ^ 3) ^ Fintype.card V *
          (regReducedMatrix G d (φ δS) (φ βS) (φ lamS)⁻¹).det) =
        (φ lamS) ^ (3 * Fintype.card V + 2 * #G.edgeFinset) *
          ((homPairPoly (φ δS) (φ βS) (φ lamS)⁻¹) ^ #G.edgeFinset *
            (regReducedMatrix G d (φ δS) (φ βS) (φ lamS)⁻¹).det) := by
      have hp : ((φ lamS) ^ 2) ^ #G.edgeFinset * ((φ lamS) ^ 3) ^ Fintype.card V =
          (φ lamS) ^ (3 * Fintype.card V + 2 * #G.edgeFinset) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
      linear_combination (homPairPoly (φ δS) (φ βS) (φ lamS)⁻¹) ^ #G.edgeFinset *
        (regReducedMatrix G d (φ δS) (φ βS) (φ lamS)⁻¹).det * hp
    rw [hpowL, hpowR, hcor3]
  have hres := eval_mvPoly3_eq_of_fractionRing δ β lam _ _ hK
  simp only [map_mul, map_pow, RingHom.map_det, map_lam_sub_sisMetzlerMatrix_const,
    map_regReducedCharMatrix, poly3Var, δS, βS, lamS] at hres
  simpa [homPairCharPoly] using hres

/-- **Sharp Repaired Corollary 4 (Division-free form for $d \ge 2$)**: when $2 \le d$ (so
$N \le M$), over **any** commutative ring $R$ and for **all** $\lambda \in R$ (including roots
$\lambda = -2\delta$ and $\lambda = -2(\beta + \delta)$ of the pair quadratic),
$$\det(\lambda I_{N+2M} - \mathcal{A})
  = (\lambda^2 + 2(\beta + 2\delta)\lambda + 4\delta(\delta + \beta))^{M - N}
    \det(M_{\mathrm{char}}(\lambda)).$$ -/
theorem corollary4_charpoly_regular_of_two_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 2 ≤ d) {R : Type*} [CommRing R] (δ β lam : R) :
    (lam • (1 : Matrix (V ⊕ G.toDigraph.arcSet) (V ⊕ G.toDigraph.arcSet) R) -
        sisMetzlerMatrix G.toDigraph (fun _ ↦ δ) (fun _ ↦ β)).det =
      (homPairCharPoly δ β lam) ^ (#G.edgeFinset - Fintype.card V) *
        (regReducedCharMatrix G d δ β lam).det := by
  have hNM : Fintype.card V ≤ #G.edgeFinset :=
    card_vertices_le_card_edgeFinset_of_isRegularOfDegree hreg hd
  let φ := frac3Map
  let δS := poly3Var 0
  let βS := poly3Var 1
  let lamS := poly3Var 2
  have hG_map : φ (homPairCharPoly δS βS lamS) = homPairCharPoly (φ δS) (φ βS) (φ lamS) := by
    simp only [homPairCharPoly, map_add, map_mul, map_pow, map_ofNat, φ]
  have hGK : homPairCharPoly (φ δS) (φ βS) (φ lamS) ≠ 0 := by
    intro h0
    rw [← hG_map] at h0
    have hS0 : homPairCharPoly δS βS lamS = 0 := frac3Map_injective (by simpa [φ] using h0)
    have hev := congrArg (MvPolynomial.eval ![0, 0, (1 : ℤ)]) hS0
    simp [homPairCharPoly, δS, βS, lamS, poly3Var] at hev
  have hcor4 := corollary4_charpoly_regular_poly hreg (φ δS) (φ βS) (φ lamS)
  have hpow_ne : (homPairCharPoly (φ δS) (φ βS) (φ lamS)) ^ Fintype.card V ≠ 0 :=
    pow_ne_zero _ hGK
  have hK : φ (lamS • (1 : Matrix (V ⊕ G.toDigraph.arcSet) (V ⊕ G.toDigraph.arcSet) Poly3) -
      sisMetzlerMatrix G.toDigraph (fun _ ↦ δS) (fun _ ↦ βS)).det =
      φ ((homPairCharPoly δS βS lamS) ^ (#G.edgeFinset - Fintype.card V) *
        (regReducedCharMatrix G d δS βS lamS).det) := by
    simp only [map_mul, map_pow, hG_map, RingHom.map_det, map_lam_sub_sisMetzlerMatrix_const,
      map_regReducedCharMatrix]
    apply mul_left_cancel₀ hpow_ne
    rw [hcor4, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hNM]
  have hres := eval_mvPoly3_eq_of_fractionRing δ β lam _ _ hK
  simp only [map_mul, map_pow, RingHom.map_det, map_lam_sub_sisMetzlerMatrix_const,
    map_regReducedCharMatrix, poly3Var, δS, βS, lamS] at hres
  simpa [homPairCharPoly] using hres

/-- **Sharp Repaired Corollary 4 (Field integer-power form)**: over any field $R$ and for **all**
$d \ge 0$ whenever $\lambda^2 + 2(\beta + 2\delta)\lambda + 4\delta(\delta + \beta) \neq 0$,
$$\det(\lambda I_{N+2M} - \mathcal{A})
  = (\lambda^2 + 2(\beta + 2\delta)\lambda + 4\delta(\delta + \beta))^{M - N}
    \det(M_{\mathrm{char}}(\lambda)).$$ -/
theorem corollary4_charpoly_regular_zpow [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {R : Type*} [Field R] (δ β lam : R) (hG : homPairCharPoly δ β lam ≠ 0) :
    (lam • (1 : Matrix (V ⊕ G.toDigraph.arcSet) (V ⊕ G.toDigraph.arcSet) R) -
        sisMetzlerMatrix G.toDigraph (fun _ ↦ δ) (fun _ ↦ β)).det =
      (homPairCharPoly δ β lam) ^ ((#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) *
        (regReducedCharMatrix G d δ β lam).det := by
  have hpoly := corollary4_charpoly_regular_poly hreg δ β lam
  have hpow : (homPairCharPoly δ β lam) ^ Fintype.card V ≠ 0 := pow_ne_zero _ hG
  apply mul_left_cancel₀ hpow
  rw [hpoly, ← mul_assoc]
  conv_rhs => rw [← zpow_natCast (homPairCharPoly δ β lam), ← zpow_add₀ hG]
  congr 1
  rw [add_sub_cancel, zpow_natCast]

/-- Exact linear factorization of the homogenized pair quadratic:
$$\lambda^2 + 2(\beta + 2\delta)\lambda + 4\delta(\delta + \beta)
  = (\lambda + 2\delta)(\lambda + 2(\beta + \delta)).$$ -/
theorem homPairCharPoly_eq_mul {R : Type*} [CommRing R] (δ β lam : R) :
    homPairCharPoly δ β lam = (lam + 2 * δ) * (lam + 2 * (β + δ)) := by
  dsimp [homPairCharPoly]
  ring

/-- Cubic branch polynomial associated to an adjacency eigenvalue $\mu$ in Corollary 5:
$$\lambda^3 + (2\beta - \beta\mu + 5\delta)\lambda^2
  + (2\delta(\beta + 4\delta + 2\beta) + d\beta^2 - \beta(\beta + 4\delta)\mu)\lambda
  + 2\delta(2\delta(\delta + \beta) + d\beta^2 - \beta(\beta + 2\delta)\mu).$$ -/
def cubicBranchPoly {R : Type*} [Ring R] (d : ℕ) (δ β μ lam : R) : R :=
  lam ^ 3 + (2 * β - β * μ + 5 * δ) * lam ^ 2 +
    (2 * δ * (β + 4 * δ + 2 * β) + (d : R) * β ^ 2 - β * (β + 4 * δ) * μ) * lam +
    2 * δ * (2 * δ * (δ + β) + (d : R) * β ^ 2 - β * (β + 2 * δ) * μ)

/-- Algebraic identity $P_{\mathrm{char}}(\lambda) - Q_{\mathrm{char}}(\lambda)\mu
= \mathrm{cubicBranchPoly}(d, \delta, \beta, \mu, \lambda)$. -/
theorem regVertexCharPoly_sub_regAdjCharPoly_mul_eq_cubicBranchPoly
    {R : Type*} [CommRing R] (d : ℕ) (δ β μ lam : R) :
    regVertexCharPoly d δ β lam - regAdjCharPoly δ β lam * μ =
      cubicBranchPoly d δ β μ lam := by
  dsimp [regVertexCharPoly, regAdjCharPoly, cubicBranchPoly]
  ring

/-- Over $\mathbb{C}$, unitary diagonalization of the Hermitian adjacency matrix $\mathbf{A}(G)$
factors $\det(M_{\mathrm{char}}(\lambda))$ into the product of the $N$ cubic branch polynomials
over the eigenvalues of $\mathbf{A}(G)$. -/
theorem det_regReducedCharMatrix_complex_eq_prod [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (δ β lam : ℂ) :
    (regReducedCharMatrix G d δ β lam).det =
      ∏ i : V, cubicBranchPoly d δ β
        (Complex.ofReal ((G.isHermitian_adjMatrix ℂ).eigenvalues i)) lam := by
  let hA := G.isHermitian_adjMatrix ℂ
  let U : Matrix V V ℂ := hA.eigenvectorUnitary
  let Ustar : Matrix V V ℂ := star (hA.eigenvectorUnitary : Matrix V V ℂ)
  have hU_mul : U * Ustar = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : G.adjMatrix ℂ =
      U * Matrix.diagonal (fun i : V ↦ Complex.ofReal (hA.eigenvalues i)) * Ustar := by
    simpa [U, Ustar, Unitary.conjStarAlgAut_apply, RCLike.ofReal_eq_complex_ofReal,
      Function.comp_def] using hA.spectral_theorem
  have hconj : regReducedCharMatrix G d δ β lam =
      U * Matrix.diagonal (fun i : V ↦
        cubicBranchPoly d δ β (Complex.ofReal (hA.eigenvalues i)) lam) * Ustar := by
    conv_lhs => rw [regReducedCharMatrix, hspec]
    have h1 : (1 : Matrix V V ℂ) = U * 1 * Ustar := by rw [Matrix.mul_one, hU_mul]
    calc
      regVertexCharPoly d δ β lam • (1 : Matrix V V ℂ) -
          regAdjCharPoly δ β lam •
            (U * Matrix.diagonal (fun i : V ↦ Complex.ofReal (hA.eigenvalues i)) * Ustar)
        = regVertexCharPoly d δ β lam • (U * 1 * Ustar) -
            regAdjCharPoly δ β lam •
              (U * Matrix.diagonal (fun i : V ↦ Complex.ofReal (hA.eigenvalues i)) * Ustar) := by
          rw [← h1]
      _ = U * (regVertexCharPoly d δ β lam • (1 : Matrix V V ℂ) -
            regAdjCharPoly δ β lam •
              Matrix.diagonal (fun i : V ↦ Complex.ofReal (hA.eigenvalues i))) * Ustar := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i : V ↦
            cubicBranchPoly d δ β (Complex.ofReal (hA.eigenvalues i)) lam) * Ustar := by
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
              Matrix.diagonal_apply, ↓reduceIte, smul_eq_mul, mul_one]
            exact regVertexCharPoly_sub_regAdjCharPoly_mul_eq_cubicBranchPoly d δ β _ lam
          · simp [Matrix.sub_apply, Matrix.smul_apply, hij]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU_mul,
    Matrix.det_one, one_mul, Matrix.det_diagonal]

/-- **Sharp Repaired Corollary 5 (Complete complex characteristic polynomial factorization)**:
for any finite $d$-regular simple graph $G$ with $d \ge 2$ and any
$\delta, \beta, \lambda \in \mathbb{C}$,
$$\det(\lambda I_{N+2M} - \mathcal{A})
  = \big((\lambda + 2\delta)(\lambda + 2(\beta + \delta))\big)^{M - N}
    \prod_{i \in V} \big(\lambda^3 + (2\beta - \beta\mu_i + 5\delta)\lambda^2
      + (2\delta(\beta + 4\delta + 2\beta) + d\beta^2 - \beta(\beta + 4\delta)\mu_i)\lambda
      + 2\delta(2\delta(\delta + \beta) + d\beta^2 - \beta(\beta + 2\delta)\mu_i)\big),$$
where $(\mu_i)_{i \in V}$ are the real eigenvalues of $\mathbf{A}(G)$ counted with multiplicity. -/
theorem corollary5_det_regular_complex_of_two_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 2 ≤ d) (δ β lam : ℂ) :
    (lam • (1 : Matrix (V ⊕ G.toDigraph.arcSet) (V ⊕ G.toDigraph.arcSet) ℂ) -
        sisMetzlerMatrix G.toDigraph (fun _ ↦ δ) (fun _ ↦ β)).det =
      ((lam + 2 * δ) * (lam + 2 * (β + δ))) ^ (#G.edgeFinset - Fintype.card V) *
        ∏ i : V, cubicBranchPoly d δ β
          (Complex.ofReal ((G.isHermitian_adjMatrix ℂ).eigenvalues i)) lam := by
  rw [corollary4_charpoly_regular_of_two_le hreg hd, homPairCharPoly_eq_mul,
    det_regReducedCharMatrix_complex_eq_prod]

/-- **Sharp Repaired Corollary 5 (Non-vertex eigenvalues for $N < M$)**: for any finite
$d$-regular simple graph $G$ with $d \ge 2$ and $N < M$, both $-2\delta$ and $-2(\beta + \delta)$
are complex eigenvalues of $\mathcal{A}$ (each with multiplicity at least $M - N \ge 1$). -/
theorem corollary5_nonVertex_eigenvalues_of_card_lt [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 2 ≤ d) (hNM : Fintype.card V < #G.edgeFinset) (δ β : ℂ) :
    -2 * δ ∈ spectrum ℂ (sisMetzlerMatrix G.toDigraph (fun _ ↦ δ) (fun _ ↦ β)) ∧
      -2 * (β + δ) ∈ spectrum ℂ (sisMetzlerMatrix G.toDigraph (fun _ ↦ δ) (fun _ ↦ β)) := by
  have hpos : 0 < #G.edgeFinset - Fintype.card V := Nat.sub_pos_of_lt hNM
  have hmem : ∀ lam : ℂ,
      (lam • (1 : Matrix (V ⊕ G.toDigraph.arcSet) (V ⊕ G.toDigraph.arcSet) ℂ) -
        sisMetzlerMatrix G.toDigraph (fun _ ↦ δ) (fun _ ↦ β)).det = 0 →
      lam ∈ spectrum ℂ (sisMetzlerMatrix G.toDigraph (fun _ ↦ δ) (fun _ ↦ β)) := by
    intro lam hdet
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    simpa [Algebra.algebraMap_eq_smul_one] using hdet
  refine ⟨hmem (-2 * δ) ?_, hmem (-2 * (β + δ)) ?_⟩
  · rw [corollary5_det_regular_complex_of_two_le G hreg hd]
    have h0 : (-2 * δ + 2 * δ) * (-2 * δ + 2 * (β + δ)) = 0 := by ring
    rw [h0, zero_pow (Nat.ne_of_gt hpos), zero_mul]
  · rw [corollary5_det_regular_complex_of_two_le G hreg hd]
    have h0 : (-2 * (β + δ) + 2 * δ) * (-2 * (β + δ) + 2 * (β + δ)) = 0 := by ring
    rw [h0, zero_pow (Nat.ne_of_gt hpos), zero_mul]

/-- **Sharp Repaired Corollary 5 ($3N$ vertex-branch eigenvalues)**: for any finite $d$-regular
simple graph $G$ with $d \ge 2$ and any vertex-eigenvalue index $i \in V$, every complex root
$\lambda$ of $\mathrm{cubicBranchPoly}(d, \delta, \beta, \mu_i, \lambda) = 0$ is an eigenvalue of
$\mathcal{A}$. -/
theorem corollary5_cubicBranch_is_eigenvalue [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 2 ≤ d) (δ β : ℂ) (i : V) {lam : ℂ}
    (hroot : cubicBranchPoly d δ β
      (Complex.ofReal ((G.isHermitian_adjMatrix ℂ).eigenvalues i)) lam = 0) :
    lam ∈ spectrum ℂ (sisMetzlerMatrix G.toDigraph (fun _ ↦ δ) (fun _ ↦ β)) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hdet :
      (lam • (1 : Matrix (V ⊕ G.toDigraph.arcSet)
          (V ⊕ G.toDigraph.arcSet) ℂ) -
        sisMetzlerMatrix G.toDigraph (fun _ ↦ δ) (fun _ ↦ β)).det = 0 := by
    rw [corollary5_det_regular_complex_of_two_le G hreg hd,
      Finset.prod_eq_zero (Finset.mem_univ i) hroot, mul_zero]
  simpa [Algebra.algebraMap_eq_smul_one] using hdet

/-- **Sharp Repaired Corollary 5 (Exact complex spectrum characterization, `main.tex:1068–1077`)**:
for any finite $d$-regular simple graph $G$ with $d \ge 2$ and $\delta, \beta, \lambda \in
\mathbb{C}$, $\lambda \in \mathrm{Spec}(\mathcal{A})$ if and only if either $N < M$ and
$\lambda \in \{-2\delta, -2(\beta + \delta)\}$, or there exists $\mu \in
\mathrm{Spec}(\mathbf{A}(G))$ with $\mathrm{cubicBranchPoly}(d, \delta, \beta, \mu, \lambda) = 0$.
-/
theorem corollary5_mem_spectrum_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 2 ≤ d) (δ β lam : ℂ) :
    lam ∈ spectrum ℂ (sisMetzlerMatrix G.toDigraph (fun _ ↦ δ) (fun _ ↦ β)) ↔
      (Fintype.card V < #G.edgeFinset ∧ (lam = -2 * δ ∨ lam = -2 * (β + δ))) ∨
        ∃ μ ∈ spectrum ℂ (G.adjMatrix ℂ), cubicBranchPoly d δ β μ lam = 0 := by
  let hA := G.isHermitian_adjMatrix ℂ
  have hadj_spec : ∀ μ : ℂ, μ ∈ spectrum ℂ (G.adjMatrix ℂ) ↔
      ∃ i : V, μ = Complex.ofReal (hA.eigenvalues i) := fun μ ↦ by
    let U : Matrix V V ℂ := hA.eigenvectorUnitary
    let Ustar : Matrix V V ℂ := star (hA.eigenvectorUnitary : Matrix V V ℂ)
    have hU : U * Ustar = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    have hspec : G.adjMatrix ℂ =
        U * Matrix.diagonal (fun i : V ↦ Complex.ofReal (hA.eigenvalues i)) * Ustar := by
      simpa [U, Ustar, Unitary.conjStarAlgAut_apply, RCLike.ofReal_eq_complex_ofReal,
        Function.comp_def] using hA.spectral_theorem
    have hconj : μ • (1 : Matrix V V ℂ) - G.adjMatrix ℂ =
        U * Matrix.diagonal (fun i : V ↦ μ - Complex.ofReal (hA.eigenvalues i)) * Ustar := by
      calc μ • (1 : Matrix V V ℂ) - G.adjMatrix ℂ
          = U * (μ • (1 : Matrix V V ℂ)) * Ustar -
              U * Matrix.diagonal (fun i : V ↦ Complex.ofReal (hA.eigenvalues i)) * Ustar := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU, ← hspec]
        _ = U * Matrix.diagonal (fun i : V ↦ μ - Complex.ofReal (hA.eigenvalues i)) * Ustar := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Algebra.algebraMap_eq_smul_one, hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
      ← Matrix.det_mul, hU, Matrix.det_one, one_mul, Matrix.det_diagonal, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one, corollary5_det_regular_complex_of_two_le G hreg hd,
    mul_eq_zero, pow_eq_zero_iff', mul_eq_zero, Finset.prod_eq_zero_iff]
  have hexp : #G.edgeFinset - Fintype.card V ≠ 0 ↔ Fintype.card V < #G.edgeFinset := by omega
  have hlin : (lam + 2 * δ = 0 ∨ lam + 2 * (β + δ) = 0) ↔
      (lam = -2 * δ ∨ lam = -2 * (β + δ)) := by
    simp only [add_eq_zero_iff_eq_neg, neg_mul]
  refine or_congr ⟨fun ⟨h1, h2⟩ ↦ ⟨hexp.mp h2, hlin.mp h1⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hlin.mpr h2, hexp.mpr h1⟩⟩ ?_
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨_, (hadj_spec _).mpr ⟨i, rfl⟩, hi⟩
  · rintro ⟨μ, hμ, hroot⟩
    obtain ⟨i, rfl⟩ := (hadj_spec μ).mp hμ
    exact ⟨i, Finset.mem_univ i, hroot⟩

/-! ### 4. Compiling Counterexamples for Errata 3–6 -/

/-- Paper's printed pair polynomial $1 + 2(\beta + 2\delta)u + 4\delta(\delta + 1)u^2$
(`main.tex:897`). -/
def paperHomPairPoly {R : Type*} [Ring R] (δ β u : R) : R :=
  1 + 2 * (β + 2 * δ) * u + 4 * δ * (δ + 1) * u ^ 2

/-- Paper's unguarded Corollary 1 formula (`main.tex:968–974`) with $4\delta(\delta + 1)$,
$- \beta(1 + (\beta + 2\delta)u) D_0$, and negative powers
$(1 + \gamma u)^{M_0 - N} G^{M_1 - N}$. -/
noncomputable def paperCorollary1Det {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [Field R] (δ β u : R) : R :=
  (1 + (β + 2 * δ) * u) ^ ((#(asymArcs D) : ℤ) - (Fintype.card V : ℤ)) *
    (paperHomPairPoly δ β u) ^ ((#(symArcPairs D) : ℤ) - (Fintype.card V : ℤ)) *
    (((1 + δ * u) * (1 + (β + 2 * δ) * u) * paperHomPairPoly δ β u) • (1 : Matrix V V R) -
      ((1 + 2 * δ * u) * β * u) •
        (paperHomPairPoly δ β u • (asymAdjOne D R)ᵀ +
          ((1 + (β + 2 * δ) * u) ^ 2) • symAdjOne D R) -
      (β * (1 + (β + 2 * δ) * u)) • outDegDiag D R).det

/-- Paper's Corollary 3 determinant formula (`main.tex:1034–1040`) with $\beta$ replaced by $1$
inside $4\delta(\delta + 1)$ and the cubic coefficients. -/
def paperCorollary3Det {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*} [Field R] (d : ℕ) (δ β u : R) : R :=
  (paperHomPairPoly δ β u) ^ ((#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) *
    ((1 + (2 * β + 5 * δ) * u + (2 * δ * (β + 4 * δ + 2) + (d : R) * β ^ 2) * u ^ 2 +
        2 * δ * (2 * δ * (δ + 1) + (d : R) * β ^ 2) * u ^ 3) • (1 : Matrix V V R) -
      (β * (1 + 2 * δ * u) * (1 + (β + 2 * δ) * u)) • G.adjMatrix R).det

/-- Paper's Corollary 4 characteristic polynomial formula (`main.tex:1052–1058`). -/
def paperCorollary4Det {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*} [Field R] (d : ℕ) (δ β lam : R) : R :=
  (lam ^ 2 + 2 * (β + 2 * δ) * lam + 4 * δ * (δ + 1)) ^
      ((#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) *
    ((lam ^ 3 + (2 * β + 5 * δ) * lam ^ 2 +
        (2 * δ * (β + 4 * δ + 2) + (d : R) * β ^ 2) * lam +
        2 * δ * (2 * δ * (δ + 1) + (d : R) * β ^ 2)) • (1 : Matrix V V R) -
      (β * (lam + 2 * δ) * (lam + (β + 2 * δ))) • G.adjMatrix R).det

/-- **Erratum 3 counterexample on $K_2$ (`main.tex:897, 998`)**: for the symmetric digraph of
$K_2$ with $\beta = 2, \delta = 1, u = 1$, $G(1) = 21$ whereas the paper's $4\delta(\delta + 1)$
gives $17$, and $\det(I_4 - \mathcal{A}) = 96$ whereas the paper's Corollary 2 gives
$1216 / 17 \neq 96$. -/
theorem erratum3_homPairPoly_K2 :
    homPairPoly (1 : ℝ) 2 1 = 21 ∧
      paperHomPairPoly (1 : ℝ) 2 1 = 17 ∧
      (1 - (1 : ℝ) • sisMetzlerMatrix (⊤ : SimpleGraph (Fin 2)).toDigraph
        (fun _ ↦ (1 : ℝ)) (fun _ ↦ (2 : ℝ))).det = 96 ∧
      (paperHomPairPoly (1 : ℝ) 2 1) ^
          ((#(⊤ : SimpleGraph (Fin 2)).edgeFinset : ℤ) - (Fintype.card (Fin 2) : ℤ)) *
        (((1 + (1 : ℝ) * 1) * paperHomPairPoly (1 : ℝ) 2 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
          ((1 + 2 * (1 : ℝ) * 1) * 2 * 1 * (1 + (2 + 2 * 1) * 1)) •
            (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ +
          ((2 : ℝ) ^ 2 * (1 + 2 * 1 * 1) * 1 ^ 2) •
            degDiagMatrix (⊤ : SimpleGraph (Fin 2)) ℝ).det = 1216 / 17 := by
  have hreg2 : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := by
    simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin 2))
  have hedge : #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 := by decide
  have hG : homPairPoly (1 : ℝ) 2 1 ≠ 0 := by dsimp [homPairPoly]; norm_num
  refine ⟨by dsimp [homPairPoly]; norm_num, by dsimp [paperHomPairPoly]; norm_num, ?_, ?_⟩
  · erw [corollary2_det_symGraph_zpow (⊤ : SimpleGraph (Fin 2)) 1 2 1 hG, hedge,
      Fintype.card_fin, symGraphReducedMatrix, degDiagMatrix_eq_of_isRegularOfDegree hreg2,
      Matrix.det_fin_two]
    simp [homPairPoly]; norm_num
  · rw [hedge, Fintype.card_fin, degDiagMatrix_eq_of_isRegularOfDegree hreg2, Matrix.det_fin_two]
    simp [paperHomPairPoly]; norm_num

/-- **Erratum 4 counterexample on $K_3$ (`main.tex:948, 955, 968–974`)**: on the connected
loopless symmetric digraph of $K_3$ ($N = 3, M_0 = 0, M_1 = 3$) with $\beta = 2, \delta = 1, u = 1$,
$\det(I_9 - \mathcal{A}) = 55296$, whereas the paper's Corollary 1 formula (omitting $u^2$ and
replacing $+\beta^2(1 + 2\delta u)(1 + \gamma u)u^2 D_0$ by $-\beta(1 + \gamma u) D_0$) gives
$-108000 \neq 55296$; moreover $M_0 - N = -3 < 0$ is a negative exponent on $1 + 4u$, which vanishes
at $u = -1/4$ while $\det(I_9 - (-1/4)\mathcal{A}) = 1 / 4096 \neq 0$. -/
theorem erratum4_corollary1_K3 :
    (1 - (1 : ℝ) • sisMetzlerMatrix (⊤ : SimpleGraph (Fin 3)).toDigraph
        (fun _ ↦ (1 : ℝ)) (fun _ ↦ (2 : ℝ))).det = 55296 ∧
      paperCorollary1Det (⊤ : SimpleGraph (Fin 3)).toDigraph (1 : ℝ) 2 1 = -108000 ∧
      ((#(asymArcs (⊤ : SimpleGraph (Fin 3)).toDigraph) : ℤ) -
        (Fintype.card (Fin 3) : ℤ) = -3) ∧
      (1 - (-1 / 4 : ℝ) • sisMetzlerMatrix (⊤ : SimpleGraph (Fin 3)).toDigraph
        (fun _ ↦ (1 : ℝ)) (fun _ ↦ (2 : ℝ))).det = 1 / 4096 := by
  have hreg : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := by
    simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin 3))
  have hedge : #(⊤ : SimpleGraph (Fin 3)).edgeFinset = 3 := by decide
  have hG1 : homPairPoly (1 : ℝ) 2 1 ≠ 0 := by dsimp [homPairPoly]; norm_num
  have hGm : homPairPoly (1 : ℝ) 2 (-1 / 4) ≠ 0 := by dsimp [homPairPoly]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · erw [corollary3_det_regular hreg (by decide) 1 2 1 hG1, hedge, Fintype.card_fin,
      Matrix.det_fin_three]
    simp [homPairPoly, regReducedMatrix, regVertexPoly, regAdjPoly]; norm_num
  · erw [paperCorollary1Det, asymArcs_toDigraph, card_symArcPairs_toDigraph,
      asymAdjOne_toDigraph, symAdjOne_toDigraph, outDegDiag_toDigraph,
      degDiagMatrix_eq_of_isRegularOfDegree hreg]
    simp only [Finset.card_empty, Fintype.card_fin, hedge, Matrix.transpose_zero, smul_zero,
      zero_add, Matrix.det_fin_three]
    simp [paperHomPairPoly]; norm_num
  · erw [asymArcs_toDigraph]; simp
  · erw [corollary3_det_regular hreg (by decide) 1 2 (-1 / 4) hGm, hedge, Fintype.card_fin,
      Matrix.det_fin_three]
    simp [homPairPoly, regReducedMatrix, regVertexPoly, regAdjPoly]; norm_num

private lemma det_diag_sub_adj_fin4 (a b : ℝ) :
    (a • (1 : Matrix (Fin 4) (Fin 4) ℝ) - b • (⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ).det =
      (a - 3 * b) * (a + b) ^ 3 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.succAbove_zero, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj, smul_eq_mul,
    Matrix.det_fin_three]
  norm_num [Fin.succAbove]; ring

/-- **Erratum 5 counterexample on $K_3$ and $K_4$ (`main.tex:1034–1040, 1052–1058`)**:
with $\beta = 2, \delta = 1, u = 1$ (and $\lambda = 1$):
- On $K_3$ ($d = 2, N = 3, M = 3$), true $\det(I_9 - \mathcal{A}) = 55296$, whereas the paper's
  Corollaries 3 and 4 evaluate to $-15488 \neq 55296$.
- On $K_4$ ($d = 3, N = 4, M = 6$), true $\det(I_{16} - \mathcal{A}) = -6666395904$, whereas the
  paper's Corollary 3 evaluates to $-5780000000 \neq -6666395904$. -/
theorem erratum5_corollary3_and_4_K3_K4 :
    (1 - (1 : ℝ) • sisMetzlerMatrix (⊤ : SimpleGraph (Fin 3)).toDigraph
        (fun _ ↦ (1 : ℝ)) (fun _ ↦ (2 : ℝ))).det = 55296 ∧
      paperCorollary3Det (⊤ : SimpleGraph (Fin 3)) 2 (1 : ℝ) 2 1 = -15488 ∧
      paperCorollary4Det (⊤ : SimpleGraph (Fin 3)) 2 (1 : ℝ) 2 1 = -15488 ∧
      (1 - (1 : ℝ) • sisMetzlerMatrix (⊤ : SimpleGraph (Fin 4)).toDigraph
        (fun _ ↦ (1 : ℝ)) (fun _ ↦ (2 : ℝ))).det = -6666395904 ∧
      paperCorollary3Det (⊤ : SimpleGraph (Fin 4)) 3 (1 : ℝ) 2 1 = -5780000000 := by
  have hreg3 : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := by
    simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin 3))
  have hreg4 : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := by
    simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin 4))
  have hedge3 : #(⊤ : SimpleGraph (Fin 3)).edgeFinset = 3 := by decide
  have hedge4 : #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by decide
  have hG1 : homPairPoly (1 : ℝ) 2 1 ≠ 0 := by dsimp [homPairPoly]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · erw [corollary3_det_regular hreg3 (by decide) 1 2 1 hG1, hedge3, Fintype.card_fin,
      Matrix.det_fin_three]
    simp [homPairPoly, regReducedMatrix, regVertexPoly, regAdjPoly]; norm_num
  · simp only [paperCorollary3Det, hedge3, Fintype.card_fin, Matrix.det_fin_three]
    simp [paperHomPairPoly]; norm_num
  · simp only [paperCorollary4Det, hedge3, Fintype.card_fin, Matrix.det_fin_three]
    simp; norm_num
  · erw [corollary3_det_regular hreg4 (by decide) 1 2 1 hG1, hedge4, Fintype.card_fin,
      regReducedMatrix, det_diag_sub_adj_fin4]
    dsimp [homPairPoly, regVertexPoly, regAdjPoly]; norm_num
  · simp only [paperCorollary3Det, hedge4, Fintype.card_fin, det_diag_sub_adj_fin4]
    dsimp [paperHomPairPoly]; norm_num

/-- **Erratum 6 counterexample (`main.tex:1076, 1092–1095`)**:
1. At $\beta = 1/2, \delta = 1$, the paper's discriminant $\beta^2 + 4\delta(\beta - 1) = -7/4 < 0$
   predicts non-real complex eigenvalues, whereas the true non-vertex eigenvalues
   $-2\delta = -2$ and $-2(\beta + \delta) = -3$ are real.
2. On $K_4$ ($d = 3, N = 4, M = 6$) with $\beta = 2, \delta = 1$, the true non-vertex eigenvalues
   $-2$ and $-6$ are roots of $\det(\lambda I_{16} - \mathcal{A})$, whereas the paper's claimed
   roots $-4 \pm 2\sqrt{2}$ are not eigenvalues of $\mathcal{A}$.
3. On $K_2$ ($d = 1, N = 2, M = 1$) with $\beta = 2, \delta = 1$, $M - N = -1 < 0$ and
   $-2(\beta + \delta) = -6$ is not an eigenvalue of $\mathcal{A}$
   ($\det(-6 I_4 - \mathcal{A}) = 96 \neq 0$). -/
theorem erratum6_corollary5_complex_discriminant_and_K4_K2 :
    ((1 / 2 : ℝ) ^ 2 + 4 * (1 : ℝ) * (1 / 2 - 1) < 0) ∧
      (((-2 : ℝ) •
          (1 : Matrix (Fin 4 ⊕ (⊤ : SimpleGraph (Fin 4)).toDigraph.arcSet)
            (Fin 4 ⊕ (⊤ : SimpleGraph (Fin 4)).toDigraph.arcSet) ℝ) -
        sisMetzlerMatrix (⊤ : SimpleGraph (Fin 4)).toDigraph
          (fun _ ↦ (1 : ℝ)) (fun _ ↦ (2 : ℝ))).det = 0) ∧
      (((-6 : ℝ) •
          (1 : Matrix (Fin 4 ⊕ (⊤ : SimpleGraph (Fin 4)).toDigraph.arcSet)
            (Fin 4 ⊕ (⊤ : SimpleGraph (Fin 4)).toDigraph.arcSet) ℝ) -
        sisMetzlerMatrix (⊤ : SimpleGraph (Fin 4)).toDigraph
          (fun _ ↦ (1 : ℝ)) (fun _ ↦ (2 : ℝ))).det = 0) ∧
      (((-4 + 2 * Real.sqrt 2 : ℝ) •
          (1 : Matrix (Fin 4 ⊕ (⊤ : SimpleGraph (Fin 4)).toDigraph.arcSet)
            (Fin 4 ⊕ (⊤ : SimpleGraph (Fin 4)).toDigraph.arcSet) ℝ) -
        sisMetzlerMatrix (⊤ : SimpleGraph (Fin 4)).toDigraph
          (fun _ ↦ (1 : ℝ)) (fun _ ↦ (2 : ℝ))).det ≠ 0) ∧
      (((-4 - 2 * Real.sqrt 2 : ℝ) •
          (1 : Matrix (Fin 4 ⊕ (⊤ : SimpleGraph (Fin 4)).toDigraph.arcSet)
            (Fin 4 ⊕ (⊤ : SimpleGraph (Fin 4)).toDigraph.arcSet) ℝ) -
        sisMetzlerMatrix (⊤ : SimpleGraph (Fin 4)).toDigraph
          (fun _ ↦ (1 : ℝ)) (fun _ ↦ (2 : ℝ))).det ≠ 0) ∧
      (((-6 : ℝ) •
          (1 : Matrix (Fin 2 ⊕ (⊤ : SimpleGraph (Fin 2)).toDigraph.arcSet)
            (Fin 2 ⊕ (⊤ : SimpleGraph (Fin 2)).toDigraph.arcSet) ℝ) -
        sisMetzlerMatrix (⊤ : SimpleGraph (Fin 2)).toDigraph
          (fun _ ↦ (1 : ℝ)) (fun _ ↦ (2 : ℝ))).det = 96) := by
  have hreg4 : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := by
    simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin 4))
  have hedge4 : #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by decide
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · erw [corollary4_charpoly_regular_of_two_le hreg4 (by decide) (1 : ℝ) 2 (-2),
      hedge4, Fintype.card_fin]
    have h0 : homPairCharPoly (1 : ℝ) 2 (-2) = 0 := by dsimp [homPairCharPoly]; norm_num
    rw [h0, zero_pow (by decide), zero_mul]
  · erw [corollary4_charpoly_regular_of_two_le hreg4 (by decide) (1 : ℝ) 2 (-6),
      hedge4, Fintype.card_fin]
    have h0 : homPairCharPoly (1 : ℝ) 2 (-6) = 0 := by dsimp [homPairCharPoly]; norm_num
    rw [h0, zero_pow (by decide), zero_mul]
  · erw [corollary4_charpoly_regular_of_two_le hreg4 (by decide) (1 : ℝ) 2 (-4 + 2 * Real.sqrt 2),
      hedge4, Fintype.card_fin, regReducedCharMatrix, det_diag_sub_adj_fin4]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : homPairCharPoly (1 : ℝ) 2 (-4 + 2 * Real.sqrt 2) = 4 := by
      dsimp [homPairCharPoly]; linear_combination 4 * hsq
    have h2 : regVertexCharPoly 3 (1 : ℝ) 2 (-4 + 2 * Real.sqrt 2) -
        3 * regAdjCharPoly (1 : ℝ) 2 (-4 + 2 * Real.sqrt 2) = -84 + 56 * Real.sqrt 2 := by
      simp [regVertexCharPoly, regAdjCharPoly]; linear_combination (8 * Real.sqrt 2 - 36) * hsq
    have h3 : regVertexCharPoly 3 (1 : ℝ) 2 (-4 + 2 * Real.sqrt 2) +
        regAdjCharPoly (1 : ℝ) 2 (-4 + 2 * Real.sqrt 2) = -20 + 24 * Real.sqrt 2 := by
      simp [regVertexCharPoly, regAdjCharPoly]; linear_combination (8 * Real.sqrt 2 - 4) * hsq
    rw [h1, h2, h3]
    norm_num
    have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hgt : (4 / 3 : ℝ) < Real.sqrt 2 := by nlinarith
    have hlt : Real.sqrt 2 < 3 / 2 := by nlinarith
    refine ⟨?_, ?_⟩ <;> linarith
  · erw [corollary4_charpoly_regular_of_two_le hreg4 (by decide) (1 : ℝ) 2 (-4 - 2 * Real.sqrt 2),
      hedge4, Fintype.card_fin, regReducedCharMatrix, det_diag_sub_adj_fin4]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : homPairCharPoly (1 : ℝ) 2 (-4 - 2 * Real.sqrt 2) = 4 := by
      dsimp [homPairCharPoly]; linear_combination 4 * hsq
    have h2 : regVertexCharPoly 3 (1 : ℝ) 2 (-4 - 2 * Real.sqrt 2) -
        3 * regAdjCharPoly (1 : ℝ) 2 (-4 - 2 * Real.sqrt 2) = -84 - 56 * Real.sqrt 2 := by
      simp [regVertexCharPoly, regAdjCharPoly]; linear_combination (-8 * Real.sqrt 2 - 36) * hsq
    have h3 : regVertexCharPoly 3 (1 : ℝ) 2 (-4 - 2 * Real.sqrt 2) +
        regAdjCharPoly (1 : ℝ) 2 (-4 - 2 * Real.sqrt 2) = -20 - 24 * Real.sqrt 2 := by
      simp [regVertexCharPoly, regAdjCharPoly]; linear_combination (-8 * Real.sqrt 2 - 4) * hsq
    rw [h1, h2, h3]
    norm_num
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    refine ⟨?_, ?_⟩ <;> linarith
  · let D2 := (⊤ : SimpleGraph (Fin 2)).toDigraph
    let A22 : Matrix D2.arcSet D2.arcSet ℝ := (-6 : ℝ) • 1 -
      ((nonBacktrackingMatrix D2 ℝ)ᵀ * arcInfectionDiag D2 (fun _ ↦ (2 : ℝ)) -
        arcInfectionDiag D2 (fun _ ↦ (2 : ℝ)) -
        arcOriginRecovDiag D2 (fun _ ↦ (1 : ℝ)) - arcTargetRecovDiag D2 (fun _ ↦ (1 : ℝ)))
    have hA22 : A22 = (-2 : ℝ) • 1 := by
      ext ⟨⟨i, j⟩, hij⟩ ⟨⟨k, l⟩, hkl⟩
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp [D2] at hij hkl <;> simp [A22, Matrix.transpose, arcInfectionDiag_def,
          arcOriginRecovDiag_def, arcTargetRecovDiag_def, Subtype.ext_iff] <;> norm_num
    have hA22_inv : A22 * ((-1 / 2 : ℝ) • 1) = 1 := by
      rw [hA22, smul_mul_smul_comm, mul_one]; norm_num
    have : Invertible A22 := invertibleOfRightInverse A22 ((-1 / 2 : ℝ) • 1) hA22_inv
    have hinv : ⅟A22 = (-1 / 2 : ℝ) • 1 := invOf_eq_right_inv hA22_inv
    have hblk : ((-6 : ℝ) • (1 : Matrix (Fin 2 ⊕ D2.arcSet) (Fin 2 ⊕ D2.arcSet) ℝ) -
        sisMetzlerMatrix D2 (fun _ ↦ (1 : ℝ)) (fun _ ↦ (2 : ℝ))) = Matrix.fromBlocks
          ((-6 : ℝ) • 1 - (-recoveryMatrix (fun _ : Fin 2 ↦ (1 : ℝ))))
          (-(headIncidenceMatrix D2 ℝ * arcInfectionDiag D2 (fun _ ↦ (2 : ℝ))))
          (-(arcTargetRecovDiag D2 (fun _ ↦ (1 : ℝ)) * (tailIncidenceMatrix D2 ℝ)ᵀ)) A22 := by
      ext i j; rcases i with v | e <;> rcases j with w | f <;>
        simp [sisMetzlerMatrix_def, A22, Matrix.one_apply]
    have h01 : (0, 1) ∈ (⊤ : SimpleGraph (Fin 2)).toDigraph.arcSet := by
      simp [SimpleGraph.toDigraph_adj]
    have h10 : (1, 0) ∈ (⊤ : SimpleGraph (Fin 2)).toDigraph.arcSet := by
      simp [SimpleGraph.toDigraph_adj]
    have huniv : (Finset.univ : Finset (⊤ : SimpleGraph (Fin 2)).toDigraph.arcSet) =
        {⟨(0, 1), h01⟩, ⟨(1, 0), h10⟩} := by
      ext ⟨⟨i, j⟩, hij⟩
      fin_cases i <;> fin_cases j <;> simp [SimpleGraph.toDigraph_adj] at hij ⊢
    have hsum_arc : ∀ g : (⊤ : SimpleGraph (Fin 2)).toDigraph.arcSet → ℝ,
        (∑ e, g e) = g ⟨(0, 1), h01⟩ + g ⟨(1, 0), h10⟩ := fun g ↦ by
      rw [huniv, Finset.sum_pair (by simp)]
    dsimp only [D2] at hblk hinv hA22 ⊢
    erw [hblk, Matrix.det_fromBlocks₂₂, hinv, hA22, Matrix.det_smul, Matrix.det_one,
      card_arcSet_toDigraph, show #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 by decide,
      Matrix.det_fin_two]
    simp [recoveryMatrix_def, Matrix.mul_apply, hsum_arc,
      arcInfectionDiag_def, arcTargetRecovDiag_def]; norm_num

end SymmetricGraph

end Papers.arxiv_2205_00457
