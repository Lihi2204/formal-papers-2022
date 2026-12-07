/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Albright, Kimberly P. Hadaway, Ari
   Holcombe Pomerance, Joel Jeffries, Kate J. Lorenzen, Abigail K. Nix, "On the Edge Derivative
   of the Normalized Laplacian with Applications to Kemeny's Constant", arXiv:2211.01495v2,
   https://arxiv.org/abs/2211.01495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.EdgeDerivative
public import Papers.arxiv_2211_01495.Lancaster

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Parameterized Normalized Laplacian and Analytical Edge Derivatives

Formalization of the parameterized normalized Laplacian `ℒ(t)`, its entrywise smoothness and
derivative matrix `G.normLapDeriv E_C` at `t = 0`, the smooth simple-eigenvalue branch bridge from
Lancaster's implicit-function theorem to the edge derivative functional `G.normLapEdgeDeriv`, the
eigenspace-averaged orthonormal-basis formula, and linearity in vertex pairs from Section 2 of
*On the Edge Derivative of the Normalized Laplacian with Applications to Kemeny's Constant*
(`arXiv:2211.01495v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_01495.paramAdjMatrix`, `Papers.arxiv_2211_01495.paramDeg`,
  `Papers.arxiv_2211_01495.paramInvSqrtDegMatrix`,
  `Papers.arxiv_2211_01495.paramNormLapMatrix`: parameterized adjacency matrix `A(t)`, vertex
  degrees `d_u(t)`, inverse square-root degree matrix `D(t)^{-1/2}`, and normalized Laplacian
  `ℒ(t)` along a finite set `E_C` of vertex pairs.
- `Papers.arxiv_2211_01495.paramNormLapMatrix_zero`,
  `Papers.arxiv_2211_01495.isSymm_paramNormLapMatrix`,
  `Papers.arxiv_2211_01495.isHermitian_paramNormLapMatrix`,
  `Papers.arxiv_2211_01495.contDiffAt_paramNormLapMatrix_entry`,
  `Papers.arxiv_2211_01495.hasDerivAt_paramNormLapMatrix`,
  `Papers.arxiv_2211_01495.hasDerivAt_paramNormLapMatrix_of_subset_edgeFinset`: evaluation at
  `t = 0`, symmetry, entrywise `C^∞` regularity, and entrywise derivative `G.normLapDeriv E_C` at
  `t = 0`.
- `Papers.arxiv_2211_01495.sum_normLapEdgeDerivTerm_eq`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_eq_simple_paper`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_eq_simple_of_subset_edgeFinset`,
  `Papers.arxiv_2211_01495.hasDerivAt_simple_eigenvalue_paramNormLapMatrix`,
  `Papers.arxiv_2211_01495.exists_hasDerivAt_simple_eigenvalue_paramNormLapMatrix`,
  `Papers.arxiv_2211_01495.exists_hasDerivAt_simple_eigenvalue_of_subset_edgeFinset`: simple
  eigenvalue edge-derivative formulas and existence of a smooth unit-norm eigenpair curve `(λ(t),
  v(t))` around `t = 0` whose analytical derivative at `0` equals `G.normLapEdgeDeriv E_C μ`.
- `Papers.arxiv_2211_01495.normLapEdgeDeriv_eq_orthonormalBasis_paper`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_eq_orthonormalBasis_of_subset_edgeFinset`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_eq_sum_singleton_paper`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_eq_sum_singleton_of_subset_edgeFinset`:
  orthonormal-basis formula for eigenvalues of arbitrary multiplicity and additivity over edges
  and non-edges in `E_C`.

## Source correspondence

- `main.tex`:
  - Section 2 (lines 246–258): parameterized normalized Laplacian `ℒ(t)` and its differentiability
    at `t = 0` (`paramAdjMatrix`, `paramDeg`, `paramInvSqrtDegMatrix`, `paramNormLapMatrix`,
    `contDiffAt_paramNormLapMatrix_entry`, `hasDerivAt_paramNormLapMatrix`,
    `hasDerivAt_paramNormLapMatrix_of_subset_edgeFinset`).
  - Lemma `\ref{the-other-formula}` (`\eqref{the-other-formula}`, lines 303–309):
    `sum_normLapEdgeDerivTerm_eq`, `normLapEdgeDeriv_eq_simple_paper`,
    `normLapEdgeDeriv_eq_simple_of_subset_edgeFinset`,
    `hasDerivAt_simple_eigenvalue_paramNormLapMatrix`,
    `exists_hasDerivAt_simple_eigenvalue_paramNormLapMatrix`,
    `exists_hasDerivAt_simple_eigenvalue_of_subset_edgeFinset`.
  - Lemma `\ref{deriv definition}` (`\eqref{L(G)}`, lines 313–321, and extension to non-edges on
    lines 328–329): `normLapEdgeDeriv_eq_orthonormalBasis_paper`,
    `normLapEdgeDeriv_eq_orthonormalBasis_of_subset_edgeFinset`.
  - Observation (lines 324–326): `normLapEdgeDeriv_eq_sum_singleton_paper`,
    `normLapEdgeDeriv_eq_sum_singleton_of_subset_edgeFinset`.
-/

public section

noncomputable section

open Filter Finset Matrix Topology
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2211_01495

/-! ### 1. Parameterized Adjacency, Degree, and Normalized Laplacian Matrices -/

section ParamAdj

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Parameterized adjacency matrix `A(t) = A(G) + t • A_C` adding weight `t` along every
non-diagonal vertex pair in `E_C`. -/
def paramAdjMatrix (E_C : Finset (Sym2 V)) (t : ℝ) : Matrix V V ℝ :=
  G.adjMatrix ℝ + t • SimpleGraph.pairAdjMatrix E_C

/-- Definitional unfolding of `paramAdjMatrix`. -/
theorem paramAdjMatrix_def (E_C : Finset (Sym2 V)) (t : ℝ) :
    paramAdjMatrix G E_C t = G.adjMatrix ℝ + t • SimpleGraph.pairAdjMatrix E_C := by
  rfl

@[simp]
theorem paramAdjMatrix_apply (E_C : Finset (Sym2 V)) (t : ℝ) (u v : V) :
    paramAdjMatrix G E_C t u v = G.adjMatrix ℝ u v + t * SimpleGraph.pairAdjMatrix E_C u v := by
  simp [paramAdjMatrix]

@[simp]
theorem paramAdjMatrix_zero (E_C : Finset (Sym2 V)) :
    paramAdjMatrix G E_C 0 = G.adjMatrix ℝ := by
  simp [paramAdjMatrix]

/-- The parameterized adjacency matrix `paramAdjMatrix G E_C t` is symmetric for every `t : ℝ`. -/
theorem isSymm_paramAdjMatrix (E_C : Finset (Sym2 V)) (t : ℝ) :
    (paramAdjMatrix G E_C t).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, paramAdjMatrix_apply, SimpleGraph.adjMatrix_apply,
    G.adj_comm, SimpleGraph.pairAdjMatrix_apply, Sym2.eq_swap]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, Ne.symm huv]

end ParamAdj

section ParameterizedLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Parameterized vertex degree `d_u(t) = deg_G(u) + t * pairDeg E_C u`. -/
def paramDeg (E_C : Finset (Sym2 V)) (t : ℝ) (u : V) : ℝ :=
  (G.degree u : ℝ) + t * (SimpleGraph.pairDeg E_C u : ℝ)

/-- Definitional unfolding of `paramDeg`. -/
theorem paramDeg_def (E_C : Finset (Sym2 V)) (t : ℝ) :
    paramDeg G E_C t = fun u ↦ (G.degree u : ℝ) + t * (SimpleGraph.pairDeg E_C u : ℝ) := by
  rfl

@[simp]
theorem paramDeg_apply (E_C : Finset (Sym2 V)) (t : ℝ) (u : V) :
    paramDeg G E_C t u = (G.degree u : ℝ) + t * (SimpleGraph.pairDeg E_C u : ℝ) := by
  rfl

/-- Parameterized inverse square-root degree matrix `D(t)^{-1/2}`, adopting `0⁻¹ = 0` at vertices
of zero parameterized degree. -/
def paramInvSqrtDegMatrix (E_C : Finset (Sym2 V)) (t : ℝ) : Matrix V V ℝ :=
  Matrix.diagonal fun u ↦ (Real.sqrt (paramDeg G E_C t u))⁻¹

/-- Definitional unfolding of `paramInvSqrtDegMatrix`. -/
theorem paramInvSqrtDegMatrix_def (E_C : Finset (Sym2 V)) (t : ℝ) :
    paramInvSqrtDegMatrix G E_C t =
      Matrix.diagonal fun u ↦ (Real.sqrt (paramDeg G E_C t u))⁻¹ := by
  rfl

@[simp]
theorem paramInvSqrtDegMatrix_apply_self (E_C : Finset (Sym2 V)) (t : ℝ) (u : V) :
    paramInvSqrtDegMatrix G E_C t u u =
      (Real.sqrt ((G.degree u : ℝ) + t * (SimpleGraph.pairDeg E_C u : ℝ)))⁻¹ := by
  simp [paramInvSqrtDegMatrix]

@[simp]
theorem paramInvSqrtDegMatrix_apply_of_ne (E_C : Finset (Sym2 V)) (t : ℝ) {u v : V} (h : u ≠ v) :
    paramInvSqrtDegMatrix G E_C t u v = 0 := by
  simp [paramInvSqrtDegMatrix, h]

@[simp]
theorem paramInvSqrtDegMatrix_zero (E_C : Finset (Sym2 V)) :
    paramInvSqrtDegMatrix G E_C 0 = G.invSqrtDegMatrix := by
  ext u v
  rw [paramInvSqrtDegMatrix_def, G.invSqrtDegMatrix_def]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv]

/-- Parameterized normalized Laplacian matrix `ℒ(t)` obtained by adding weight `t` to every
non-diagonal vertex pair in `E_C`, using the Moore–Penrose diagonal convention `0` at vertices of
zero parameterized degree. -/
def paramNormLapMatrix (E_C : Finset (Sym2 V)) (t : ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun u ↦ if paramDeg G E_C t u = 0 then 0 else 1) -
    paramInvSqrtDegMatrix G E_C t * paramAdjMatrix G E_C t * paramInvSqrtDegMatrix G E_C t

/-- Definitional unfolding of `paramNormLapMatrix`. -/
theorem paramNormLapMatrix_def (E_C : Finset (Sym2 V)) (t : ℝ) :
    paramNormLapMatrix G E_C t =
      Matrix.diagonal (fun u ↦ if paramDeg G E_C t u = 0 then 0 else 1) -
        paramInvSqrtDegMatrix G E_C t * paramAdjMatrix G E_C t *
          paramInvSqrtDegMatrix G E_C t := by
  rfl

/-- Entrywise formula for `paramNormLapMatrix G E_C t u v`. -/
theorem paramNormLapMatrix_apply (E_C : Finset (Sym2 V)) (t : ℝ) (u v : V) :
    paramNormLapMatrix G E_C t u v =
      (if u = v then (if paramDeg G E_C t u = 0 then 0 else 1) else 0) -
        (Real.sqrt (paramDeg G E_C t u))⁻¹ * paramAdjMatrix G E_C t u v *
          (Real.sqrt (paramDeg G E_C t v))⁻¹ := by
  simp [paramNormLapMatrix, paramInvSqrtDegMatrix, Matrix.diagonal_apply]

@[simp]
theorem paramNormLapMatrix_apply_self (E_C : Finset (Sym2 V)) (t : ℝ) (u : V) :
    paramNormLapMatrix G E_C t u u =
      if (G.degree u : ℝ) + t * (SimpleGraph.pairDeg E_C u : ℝ) = 0 then 0 else 1 := by
  simp [paramNormLapMatrix_apply]

@[simp]
theorem paramNormLapMatrix_apply_of_ne (E_C : Finset (Sym2 V)) (t : ℝ) {u v : V} (h : u ≠ v) :
    paramNormLapMatrix G E_C t u v =
      -((Real.sqrt ((G.degree u : ℝ) + t * (SimpleGraph.pairDeg E_C u : ℝ)))⁻¹ *
        (G.adjMatrix ℝ u v + t * SimpleGraph.pairAdjMatrix E_C u v) *
        (Real.sqrt ((G.degree v : ℝ) + t * (SimpleGraph.pairDeg E_C v : ℝ)))⁻¹) := by
  simp [paramNormLapMatrix_apply, h]

/-- At `t = 0`, the parameterized normalized Laplacian coincides with `G.normLapMatrix`. -/
@[simp]
theorem paramNormLapMatrix_zero (E_C : Finset (Sym2 V)) :
    paramNormLapMatrix G E_C 0 = G.normLapMatrix := by
  ext u v
  rw [paramNormLapMatrix_apply]
  simp only [paramDeg_apply, zero_mul, add_zero, paramAdjMatrix_apply, Nat.cast_eq_zero]
  by_cases huv : u = v
  · subst huv
    simp [SimpleGraph.normLapMatrix_apply_self]
  · simp only [huv, ↓reduceIte, zero_sub]
    by_cases hadj : G.Adj u v
    · rw [SimpleGraph.normLapMatrix_apply_of_adj_eq_inv_mul G hadj]
      simp [SimpleGraph.adjMatrix_apply, hadj, mul_comm]
    · rw [SimpleGraph.normLapMatrix_apply_of_ne_not_adj G huv hadj]
      simp [SimpleGraph.adjMatrix_apply, hadj]

/-- The parameterized normalized Laplacian `paramNormLapMatrix G E_C t` is symmetric. -/
theorem isSymm_paramNormLapMatrix (E_C : Finset (Sym2 V)) (t : ℝ) :
    (paramNormLapMatrix G E_C t).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, paramNormLapMatrix_apply]
  have hadj : paramAdjMatrix G E_C t v u = paramAdjMatrix G E_C t u v :=
    congrFun (congrFun (isSymm_paramAdjMatrix G E_C t).eq u) v
  by_cases huv : u = v
  · subst huv; rfl
  · simp only [huv, Ne.symm huv, ↓reduceIte, hadj]; ring

/-- The parameterized normalized Laplacian `paramNormLapMatrix G E_C t` is Hermitian over `ℝ`. -/
theorem isHermitian_paramNormLapMatrix (E_C : Finset (Sym2 V)) (t : ℝ) :
    (paramNormLapMatrix G E_C t).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_paramNormLapMatrix G E_C t

/-! ### 2. Smoothness and Entrywise Derivative of `ℒ(t)` at `t = 0` -/

omit [DecidableEq V] in
private lemma not_isDiag_of_subset_edgeFinset {E_C : Finset (Sym2 V)}
    (hEC : E_C ⊆ G.edgeFinset) : ∀ e ∈ E_C, ¬ e.IsDiag :=
  fun _ he ↦ G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp (hEC he))

omit [DecidableEq V] in
private lemma degree_pos_of_subset_edgeFinset {E_C : Finset (Sym2 V)}
    (hEC : E_C ⊆ G.edgeFinset) : ∀ u v : V, u ≠ v → s(u, v) ∈ E_C → 0 < G.degree u := by
  intro u v _ hm
  have hadj : G.Adj u v := G.mem_edgeFinset.mp (hEC hm)
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩

private lemma pairDeg_eq_zero_of_degree_eq_zero {E_C : Finset (Sym2 V)}
    (hdeg : ∀ u v : V, u ≠ v → s(u, v) ∈ E_C → 0 < G.degree u) {w : V} (hw : G.degree w = 0) :
    SimpleGraph.pairDeg E_C w = 0 := by
  by_contra hne
  rw [SimpleGraph.pairDeg_def] at hne
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  rw [Finset.mem_filter] at hz
  have hpos := hdeg w z hz.2.1 hz.2.2
  omega

private lemma paramNormLapMatrix_diag_of_degree_eq_zero {E_C : Finset (Sym2 V)}
    (hdeg : ∀ u v : V, u ≠ v → s(u, v) ∈ E_C → 0 < G.degree u) {u : V} (hdu : G.degree u = 0) :
    (fun t ↦ paramNormLapMatrix G E_C t u u) = fun _ ↦ 0 := by
  have hc := pairDeg_eq_zero_of_degree_eq_zero G hdeg hdu
  funext t
  simp [hdu, hc]

private lemma paramNormLapMatrix_diag_eventually_of_degree_pos (E_C : Finset (Sym2 V))
    {u : V} (hdu : 0 < G.degree u) :
    (fun t ↦ paramNormLapMatrix G E_C t u u) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 1 := by
  have hcont : Continuous fun t ↦ paramDeg G E_C t u := by
    rw [show (fun t ↦ paramDeg G E_C t u) =
      fun t ↦ (G.degree u : ℝ) + t * (SimpleGraph.pairDeg E_C u : ℝ) from rfl]
    fun_prop
  have hopen : IsOpen {t : ℝ | 0 < paramDeg G E_C t u} := isOpen_lt continuous_const hcont
  have hmem : (0 : ℝ) ∈ {t : ℝ | 0 < paramDeg G E_C t u} := by simp [hdu]
  filter_upwards [hopen.mem_nhds hmem] with t ht
  rw [paramDeg_apply] at ht
  simp [ht.ne']

omit [DecidableEq V] in
private lemma not_adj_and_notMem_of_degree_eq_zero {E_C : Finset (Sym2 V)}
    (hdeg : ∀ u v : V, u ≠ v → s(u, v) ∈ E_C → 0 < G.degree u) {u v : V} (huv : u ≠ v)
    (hdu : G.degree u = 0) : ¬ G.Adj u v ∧ s(u, v) ∉ E_C := by
  refine ⟨fun h ↦ ?_, fun hm ↦ ?_⟩
  · have hpos := Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩
    rw [G.card_neighborFinset_eq_degree] at hpos; omega
  · have := hdeg u v huv hm; omega

private lemma paramNormLapMatrix_offDiag_of_degree_eq_zero {E_C : Finset (Sym2 V)}
    (hdeg : ∀ u v : V, u ≠ v → s(u, v) ∈ E_C → 0 < G.degree u) {u v : V} (huv : u ≠ v)
    (hdu : G.degree u = 0) :
    (fun t ↦ paramNormLapMatrix G E_C t u v) = fun _ ↦ 0 := by
  obtain ⟨hAu, hCu⟩ := not_adj_and_notMem_of_degree_eq_zero G hdeg huv hdu
  funext t
  simp [huv, SimpleGraph.adjMatrix_apply, hAu, hCu]

/-- Every entry `t ↦ paramNormLapMatrix G E_C t u v` is `C^∞` at `t = 0` whenever every vertex
incident to a non-diagonal pair in `E_C` has positive degree in `G`. -/
theorem contDiffAt_paramNormLapMatrix_entry (E_C : Finset (Sym2 V))
    (hdeg : ∀ u v : V, u ≠ v → s(u, v) ∈ E_C → 0 < G.degree u) (u v : V) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun t ↦ paramNormLapMatrix G E_C t u v) 0 := by
  have hinv_sqrt : ∀ w : V, 0 < G.degree w →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun t ↦ (Real.sqrt (paramDeg G E_C t w))⁻¹) 0 := by
    intro w hw
    have hw_pos : (0 : ℝ) < G.degree w := Nat.cast_pos.mpr hw
    have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fun t ↦ paramDeg G E_C t w) 0 :=
      contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
    have h0 : paramDeg G E_C 0 w ≠ 0 := by simp [hw_pos.ne']
    have hsqrt0 : Real.sqrt (paramDeg G E_C 0 w) ≠ 0 := by simp [hw_pos.ne']
    exact (hd.sqrt h0).inv hsqrt0
  by_cases huv : u = v
  · subst huv
    by_cases hdu : G.degree u = 0
    · rw [paramNormLapMatrix_diag_of_degree_eq_zero G hdeg hdu]
      exact contDiffAt_const
    · exact contDiffAt_const.congr_of_eventuallyEq
        (paramNormLapMatrix_diag_eventually_of_degree_pos G E_C (Nat.pos_of_ne_zero hdu))
  · by_cases hdu : G.degree u = 0
    · rw [paramNormLapMatrix_offDiag_of_degree_eq_zero G hdeg huv hdu]
      exact contDiffAt_const
    · by_cases hdv : G.degree v = 0
      · have hsymm : (fun t ↦ paramNormLapMatrix G E_C t u v) =
            fun t ↦ paramNormLapMatrix G E_C t v u := by
          funext t
          exact congrFun (congrFun (isSymm_paramNormLapMatrix G E_C t).eq v) u
        rw [hsymm, paramNormLapMatrix_offDiag_of_degree_eq_zero G hdeg (Ne.symm huv) hdv]
        exact contDiffAt_const
      · have h1 := hinv_sqrt u (Nat.pos_of_ne_zero hdu)
        have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun t ↦ paramAdjMatrix G E_C t u v) 0 :=
          contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
        have h3 := hinv_sqrt v (Nat.pos_of_ne_zero hdv)
        have heq : (fun t ↦ paramNormLapMatrix G E_C t u v) =ᶠ[𝓝 (0 : ℝ)]
            fun t ↦ -((Real.sqrt (paramDeg G E_C t u))⁻¹ * paramAdjMatrix G E_C t u v *
              (Real.sqrt (paramDeg G E_C t v))⁻¹) :=
          Eventually.of_forall fun t ↦ by simp [huv]
        exact ((h1.mul h2).mul h3).neg.congr_of_eventuallyEq heq

/-- Entrywise `C^∞` regularity at `t = 0` of `paramNormLapMatrix G E_C` when
`E_C ⊆ G.edgeFinset`. -/
theorem contDiffAt_paramNormLapMatrix_entry_of_subset_edgeFinset {E_C : Finset (Sym2 V)}
    (hEC : E_C ⊆ G.edgeFinset) (u v : V) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun t ↦ paramNormLapMatrix G E_C t u v) 0 :=
  contDiffAt_paramNormLapMatrix_entry G E_C (degree_pos_of_subset_edgeFinset G hEC) u v

private def singleEntryCLM (u v : V) : ℝ →L[ℝ] Matrix V V ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ Matrix.single u v c
      map_add' := fun a b ↦ by
        ext i j; simp only [Matrix.single, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> ring
      map_smul' := fun r a ↦ by
        ext i j
        simp only [Matrix.single, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        split_ifs <;> ring }

private lemma contDiffAt_paramNormLapMatrix (E_C : Finset (Sym2 V))
    (hdeg : ∀ u v : V, u ≠ v → s(u, v) ∈ E_C → 0 < G.degree u) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun t ↦ paramNormLapMatrix G E_C t) 0 := by
  have heq : (fun t ↦ paramNormLapMatrix G E_C t) =
      fun t ↦ ∑ u : V, ∑ v : V, singleEntryCLM u v (paramNormLapMatrix G E_C t u v) := by
    funext t
    exact Matrix.matrix_eq_sum_single (paramNormLapMatrix G E_C t)
  rw [heq]
  exact ContDiffAt.sum fun u _ ↦ ContDiffAt.sum fun v _ ↦
    (singleEntryCLM u v).contDiff.contDiffAt.comp 0
      (contDiffAt_paramNormLapMatrix_entry G E_C hdeg u v)

/-- Entrywise differentiability of `t ↦ paramNormLapMatrix G E_C t u v` at `t = 0` with derivative
`G.normLapDeriv E_C u v`, whenever every vertex incident to a non-diagonal pair in `E_C` has
positive degree in `G`. -/
theorem hasDerivAt_paramNormLapMatrix (E_C : Finset (Sym2 V))
    (hdeg : ∀ u v : V, u ≠ v → s(u, v) ∈ E_C → 0 < G.degree u) (u v : V) :
    HasDerivAt (fun t ↦ paramNormLapMatrix G E_C t u v) (G.normLapDeriv E_C u v) 0 := by
  rw [SimpleGraph.normLapDeriv_apply]
  have hev_inv_sqrt : ∀ w : V, 0 < G.degree w →
      HasDerivAt (fun t ↦ (Real.sqrt (paramDeg G E_C t w))⁻¹)
        (-(1 / 2 : ℝ) * (SimpleGraph.pairDeg E_C w : ℝ) / (G.degree w : ℝ) *
          (Real.sqrt (G.degree w))⁻¹) 0 := by
    intro w hw
    have hw_pos : (0 : ℝ) < G.degree w := Nat.cast_pos.mpr hw
    have hd : HasDerivAt (fun t ↦ paramDeg G E_C t w) (SimpleGraph.pairDeg E_C w : ℝ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        (SimpleGraph.pairDeg E_C w : ℝ)).const_add (G.degree w : ℝ)
    have h0 : paramDeg G E_C 0 w ≠ 0 := by simp [hw_pos.ne']
    have hsqrt0 : Real.sqrt (paramDeg G E_C 0 w) ≠ 0 := by simp [hw_pos.ne']
    convert (hd.sqrt h0).inv hsqrt0 using 1
    simp only [paramDeg_apply, zero_mul, add_zero]
    have hsq : Real.sqrt (G.degree w) ^ 2 = G.degree w := Real.sq_sqrt hw_pos.le
    have hsne : Real.sqrt (G.degree w) ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
    rw [hsq]
    field_simp [hsne, hw_pos.ne']
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    by_cases hdu : G.degree u = 0
    · rw [paramNormLapMatrix_diag_of_degree_eq_zero G hdeg hdu]
      exact hasDerivAt_const 0 0
    · exact (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
        (paramNormLapMatrix_diag_eventually_of_degree_pos G E_C (Nat.pos_of_ne_zero hdu))
  · simp only [huv, ↓reduceIte]
    by_cases hdu : G.degree u = 0
    · obtain ⟨hAu, hCu⟩ := not_adj_and_notMem_of_degree_eq_zero G hdeg huv hdu
      rw [paramNormLapMatrix_offDiag_of_degree_eq_zero G hdeg huv hdu]
      simp [hdu, pairDeg_eq_zero_of_degree_eq_zero G hdeg hdu, hAu, hCu, hasDerivAt_const]
    · by_cases hdv : G.degree v = 0
      · obtain ⟨hAv, hCv⟩ := not_adj_and_notMem_of_degree_eq_zero G hdeg (Ne.symm huv) hdv
        have hAu : ¬ G.Adj u v := fun h ↦ hAv h.symm
        have hCu : s(u, v) ∉ E_C := fun hm ↦ hCv (by simpa [Sym2.eq_swap] using hm)
        have hsymm : (fun t ↦ paramNormLapMatrix G E_C t u v) =
            fun t ↦ paramNormLapMatrix G E_C t v u := by
          funext t; exact congrFun (congrFun (isSymm_paramNormLapMatrix G E_C t).eq v) u
        rw [hsymm, paramNormLapMatrix_offDiag_of_degree_eq_zero G hdeg (Ne.symm huv) hdv]
        simp [hdv, pairDeg_eq_zero_of_degree_eq_zero G hdeg hdv, hAu, hCu, hasDerivAt_const]
      · have hdu_pos : 0 < G.degree u := Nat.pos_of_ne_zero hdu
        have hdv_pos : 0 < G.degree v := Nat.pos_of_ne_zero hdv
        have h1 := hev_inv_sqrt u hdu_pos
        have h2 : HasDerivAt (fun t ↦ paramAdjMatrix G E_C t u v)
            (SimpleGraph.pairAdjMatrix E_C u v) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
            (SimpleGraph.pairAdjMatrix E_C u v)).const_add (G.adjMatrix ℝ u v)
        have h3 := hev_inv_sqrt v hdv_pos
        have heq : (fun t ↦ paramNormLapMatrix G E_C t u v) =ᶠ[𝓝 (0 : ℝ)]
            (-(((fun t ↦ (Real.sqrt (paramDeg G E_C t u))⁻¹) *
              (fun t ↦ paramAdjMatrix G E_C t u v)) *
              (fun t ↦ (Real.sqrt (paramDeg G E_C t v))⁻¹))) :=
          Eventually.of_forall fun t ↦ by
            simp only [paramNormLapMatrix_apply, huv, ↓reduceIte, zero_sub, Pi.neg_apply,
              Pi.mul_apply]
        convert ((h1.mul h2).mul h3).neg.congr_of_eventuallyEq heq using 1
        simp only [paramDeg_apply, zero_mul, add_zero, paramAdjMatrix_apply,
          SimpleGraph.adjMatrix_apply, Pi.mul_apply]
        have hsu : Real.sqrt (G.degree u) ≠ 0 :=
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hdu_pos)).ne'
        have hsv : Real.sqrt (G.degree v) ≠ 0 :=
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hdv_pos)).ne'
        have hdu_r : (G.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdu
        have hdv_r : (G.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdv
        by_cases hadj : G.Adj u v
        · simp only [hadj, ↓reduceIte]; field_simp [hsu, hsv, hdu_r, hdv_r]; ring
        · simp only [hadj, ↓reduceIte]; field_simp [hsu, hsv, hdu_r, hdv_r]; ring

/-- Entrywise derivative of `t ↦ paramNormLapMatrix G E_C t u v` at `t = 0` for any subset of
edges `E_C ⊆ G.edgeFinset`, requiring no auxiliary degree hypothesis. -/
theorem hasDerivAt_paramNormLapMatrix_of_subset_edgeFinset {E_C : Finset (Sym2 V)}
    (hEC : E_C ⊆ G.edgeFinset) (u v : V) :
    HasDerivAt (fun t ↦ paramNormLapMatrix G E_C t u v) (G.normLapDeriv E_C u v) 0 :=
  hasDerivAt_paramNormLapMatrix G E_C (degree_pos_of_subset_edgeFinset G hEC) u v

end ParameterizedLaplacian

/-! ### 3. Edge Derivative Formulas and Smooth Simple-Eigenpair Branch Bridge -/

section EdgeDerivativeBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Algebraic decomposition of `∑ e ∈ E_C, G.normLapEdgeDerivTerm v μ e` into `(1 - μ)` times the
degree-normalized squared-entry sum minus twice the cross-term sum over `E_C`. -/
theorem sum_normLapEdgeDerivTerm_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (E_C : Finset (Sym2 V)) (v : V → ℝ) (μ : ℝ) :
    ∑ e ∈ E_C, G.normLapEdgeDerivTerm v μ e =
      (1 - μ) * ∑ e ∈ E_C,
          Sym2.lift ⟨fun x y ↦ v x ^ 2 / (G.degree x : ℝ) + v y ^ 2 / (G.degree y : ℝ),
            fun x y ↦ add_comm _ _⟩ e -
        2 * ∑ e ∈ E_C,
          Sym2.lift ⟨fun x y ↦ v x * v y / Real.sqrt ((G.degree x : ℝ) * (G.degree y : ℝ)),
            fun x y ↦ by dsimp only; rw [mul_comm (v x) (v y), mul_comm (G.degree x : ℝ)]⟩ e := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ x y =>
  simp [mul_div_assoc]

private lemma inner_normLapDeriv_eq_normLapEdgeDeriv (G : SimpleGraph V) [DecidableRel G.Adj]
    (E_C : Finset (Sym2 V)) {μ : ℝ} {v₀ : EuclideanSpace ℝ V}
    (hv₀ : G.normLapMatrix.toEuclideanLin v₀ = μ • v₀) (hnorm : ‖v₀‖ = 1)
    (hsimple : Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ) = 1) :
    ⟪v₀, (G.normLapDeriv E_C).toEuclideanLin v₀⟫_ℝ = G.normLapEdgeDeriv E_C μ := by
  let E_μ := Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ
  let w₀ : E_μ := ⟨v₀, Module.End.mem_eigenspace_iff.mpr hv₀⟩
  have hw₀_norm : ‖w₀‖ = 1 := hnorm
  have hspan : Submodule.span ℝ {w₀} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hw₀_ne : w₀ ≠ 0 := fun h ↦ by simp [h] at hw₀_norm
    rw [finrank_span_singleton hw₀_ne, hsimple]
  let f : Fin 1 → E_μ := fun _ ↦ w₀
  have hf_orth : Orthonormal ℝ f := orthonormal_iff_ite.mpr fun i j ↦ by
    fin_cases i; fin_cases j
    simp [f, hw₀_norm]
  have hf_span : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    rw [show Set.range f = {w₀} by ext x; simp [f]]
    exact le_of_eq hspan.symm
  let b : OrthonormalBasis (Fin 1) ℝ E_μ := OrthonormalBasis.mk hf_orth hf_span
  let T : E_μ →ₗ[ℝ] E_μ :=
    (LinearMap.adjoint E_μ.subtype).comp ((G.normLapDeriv E_C).toEuclideanLin.comp E_μ.subtype)
  rw [G.normLapEdgeDeriv_def]
  change _ = (Module.finrank ℝ E_μ : ℝ)⁻¹ * LinearMap.trace ℝ E_μ T
  rw [hsimple, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  simp only [Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
    b.repr_apply_apply]
  change _ = ⟪b 0, T (b 0)⟫_ℝ
  dsimp only [T]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  simp [b, OrthonormalBasis.coe_mk, f, w₀]

/-- For a simple eigenvalue `μ` of `G.normLapMatrix` with unit eigenvector `v`, the edge
derivative `G.normLapEdgeDeriv E_C μ` along any finite set `E_C` of non-diagonal vertex pairs
equals `∑ e ∈ E_C, G.normLapEdgeDerivTerm v μ e`. -/
theorem normLapEdgeDeriv_eq_simple_paper (G : SimpleGraph V) [DecidableRel G.Adj]
    (E_C : Finset (Sym2 V)) (hEC : ∀ e ∈ E_C, ¬ e.IsDiag) {μ : ℝ} {v : EuclideanSpace ℝ V}
    (hv : G.normLapMatrix.toEuclideanLin v = μ • v) (hnorm : ‖v‖ = 1)
    (hsimple : Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ) = 1) :
    G.normLapEdgeDeriv E_C μ = ∑ e ∈ E_C, G.normLapEdgeDerivTerm v μ e :=
  G.normLapEdgeDeriv_eq_simple E_C hEC hv hnorm hsimple

/-- Simple-eigenvalue formula for `G.normLapEdgeDeriv E_C μ` specialized to an edge subset
`E_C ⊆ G.edgeFinset`. -/
theorem normLapEdgeDeriv_eq_simple_of_subset_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    {E_C : Finset (Sym2 V)} (hEC : E_C ⊆ G.edgeFinset) {μ : ℝ} {v : EuclideanSpace ℝ V}
    (hv : G.normLapMatrix.toEuclideanLin v = μ • v) (hnorm : ‖v‖ = 1)
    (hsimple : Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ) = 1) :
    G.normLapEdgeDeriv E_C μ = ∑ e ∈ E_C, G.normLapEdgeDerivTerm v μ e :=
  G.normLapEdgeDeriv_eq_simple E_C (not_isDiag_of_subset_edgeFinset G hEC) hv hnorm hsimple

/-- When `lam 0` is a simple eigenvalue of `G.normLapMatrix` and every vertex incident to a
non-diagonal pair in `E_C` has positive degree, the derivative `lam'` at `t = 0` of any
differentiable unit-norm eigenpair curve `(lam, v)` of `paramNormLapMatrix G E_C t` equals
`G.normLapEdgeDeriv E_C (lam 0)`. -/
theorem hasDerivAt_simple_eigenvalue_paramNormLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (E_C : Finset (Sym2 V)) (hdeg : ∀ u v : V, u ≠ v → s(u, v) ∈ E_C → 0 < G.degree u)
    {lam : ℝ → ℝ} {v : ℝ → EuclideanSpace ℝ V} {lam' : ℝ} {v' : EuclideanSpace ℝ V}
    (heig : ∀ᶠ t in 𝓝 (0 : ℝ), (paramNormLapMatrix G E_C t).toEuclideanLin (v t) = lam t • v t)
    (hlam : HasDerivAt lam lam' 0) (hv : HasDerivAt v v' 0) (hnorm : ‖v 0‖ = 1)
    (hsimple :
      Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin (lam 0)) = 1) :
    lam' = G.normLapEdgeDeriv E_C (lam 0) := by
  have hsymm : (paramNormLapMatrix G E_C 0).IsSymm := isSymm_paramNormLapMatrix G E_C 0
  have hL := hasDerivAt_simple_eigenvalue hsymm heig (hasDerivAt_paramNormLapMatrix G E_C hdeg)
    hlam hv hnorm
  have heig0 : G.normLapMatrix.toEuclideanLin (v 0) = lam 0 • v 0 := by
    simpa [paramNormLapMatrix_zero] using heig.self_of_nhds
  rw [hL, inner_normLapDeriv_eq_normLapEdgeDeriv G E_C heig0 hnorm hsimple]

/-- **Smooth simple-eigenpair curve and analytical edge derivative**: for any simple eigenvalue
`μ` of `G.normLapMatrix` with unit eigenvector `v₀` and any finite set `E_C` of non-diagonal
vertex pairs whose incident vertices have positive degree in `G`, there exist functions
`lam : ℝ → ℝ` and `v : ℝ → EuclideanSpace ℝ V` infinitely differentiable at `0` satisfying
`lam 0 = μ`, `v 0 = v₀`, `(paramNormLapMatrix G E_C t).toEuclideanLin (v t) = lam t • v t` and
`‖v t‖ = 1` for all `t` near `0`, and analytical derivative
`HasDerivAt lam (∑ e ∈ E_C, G.normLapEdgeDerivTerm v₀ μ e) 0` (matching
`G.normLapEdgeDeriv E_C μ`). -/
theorem exists_hasDerivAt_simple_eigenvalue_paramNormLapMatrix (G : SimpleGraph V)
    [DecidableRel G.Adj] (E_C : Finset (Sym2 V)) (hEC : ∀ e ∈ E_C, ¬ e.IsDiag)
    (hdeg : ∀ u v : V, u ≠ v → s(u, v) ∈ E_C → 0 < G.degree u)
    {μ : ℝ} {v₀ : EuclideanSpace ℝ V}
    (heig₀ : G.normLapMatrix.toEuclideanLin v₀ = μ • v₀) (hnorm₀ : ‖v₀‖ = 1)
    (hsimple : Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ) = 1) :
    ∃ (lam : ℝ → ℝ) (v : ℝ → EuclideanSpace ℝ V),
      ContDiffAt ℝ (⊤ : ℕ∞) lam 0 ∧ ContDiffAt ℝ (⊤ : ℕ∞) v 0 ∧
      lam 0 = μ ∧ v 0 = v₀ ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        (paramNormLapMatrix G E_C t).toEuclideanLin (v t) = lam t • v t ∧ ‖v t‖ = 1) ∧
      HasDerivAt lam (∑ e ∈ E_C, G.normLapEdgeDerivTerm v₀ μ e) 0 ∧
      HasDerivAt lam (G.normLapEdgeDeriv E_C μ) 0 := by
  obtain ⟨U, L_lam, L_v, hU, hM₀U, hL_lam₀, hL_v₀, hL_lam_diff, hL_v_diff, hL_eig⟩ :=
    exists_contDiffOn_infty_eigenpair_of_simple G.isSymm_normLapMatrix heig₀ hnorm₀ hsimple
  let M : ℝ → Matrix V V ℝ := fun t ↦ paramNormLapMatrix G E_C t
  have hM0 : M 0 = G.normLapMatrix := paramNormLapMatrix_zero G E_C
  have hM_smooth : ContDiffAt ℝ (⊤ : ℕ∞) M 0 := contDiffAt_paramNormLapMatrix G E_C hdeg
  have hMU : U ∈ 𝓝 (M 0) := hU.mem_nhds (hM0.symm ▸ hM₀U)
  let lam : ℝ → ℝ := fun t ↦ L_lam (M t)
  let v : ℝ → EuclideanSpace ℝ V := fun t ↦ L_v (M t)
  have hlam_smooth : ContDiffAt ℝ (⊤ : ℕ∞) lam 0 :=
    (hL_lam_diff.contDiffAt hMU).comp 0 hM_smooth
  have hv_smooth : ContDiffAt ℝ (⊤ : ℕ∞) v 0 :=
    (hL_v_diff.contDiffAt hMU).comp 0 hM_smooth
  have hlam0 : lam 0 = μ := by simp [lam, hM0, hL_lam₀]
  have hv0 : v 0 = v₀ := by simp [v, hM0, hL_v₀]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (M t).toEuclideanLin (v t) = lam t • v t ∧ ‖v t‖ = 1 :=
    (hM_smooth.continuousAt.eventually hMU).mono fun t ht ↦ hL_eig (M t) ht
  have hlam_deriv : HasDerivAt lam (deriv lam 0) 0 :=
    (hlam_smooth.differentiableAt (by simp)).hasDerivAt
  have hv_deriv : HasDerivAt v (deriv v 0) 0 :=
    (hv_smooth.differentiableAt (by simp)).hasDerivAt
  have hderiv_eq : deriv lam 0 = G.normLapEdgeDeriv E_C μ := by
    have h := hasDerivAt_simple_eigenvalue_paramNormLapMatrix G E_C hdeg
      (hev.mono fun t ht ↦ ht.1) hlam_deriv hv_deriv (hv0.symm ▸ hnorm₀) (hlam0.symm ▸ hsimple)
    rwa [hlam0] at h
  have hsum_eq : G.normLapEdgeDeriv E_C μ = ∑ e ∈ E_C, G.normLapEdgeDerivTerm v₀ μ e :=
    G.normLapEdgeDeriv_eq_simple E_C hEC heig₀ hnorm₀ hsimple
  refine ⟨lam, v, hlam_smooth, hv_smooth, hlam0, hv0, hev, ?_, ?_⟩
  · rwa [hderiv_eq, hsum_eq] at hlam_deriv
  · rwa [hderiv_eq] at hlam_deriv

/-- **Smooth simple-eigenpair curve and analytical edge derivative along graph edges**: for any
edge subset `E_C ⊆ G.edgeFinset` and any simple eigenvalue `μ` of `G.normLapMatrix` with unit
eigenvector `v₀`, there exist smooth functions `lam : ℝ → ℝ` and `v : ℝ → EuclideanSpace ℝ V` at
`0` with `lam 0 = μ`, `v 0 = v₀`, eventual unit-norm eigenpair property for
`paramNormLapMatrix G E_C t`, and analytical derivative `∑ e ∈ E_C, G.normLapEdgeDerivTerm v₀ μ e`
(equaling `G.normLapEdgeDeriv E_C μ`) at `t = 0`. -/
theorem exists_hasDerivAt_simple_eigenvalue_of_subset_edgeFinset (G : SimpleGraph V)
    [DecidableRel G.Adj] {E_C : Finset (Sym2 V)} (hEC : E_C ⊆ G.edgeFinset)
    {μ : ℝ} {v₀ : EuclideanSpace ℝ V}
    (heig₀ : G.normLapMatrix.toEuclideanLin v₀ = μ • v₀) (hnorm₀ : ‖v₀‖ = 1)
    (hsimple : Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ) = 1) :
    ∃ (lam : ℝ → ℝ) (v : ℝ → EuclideanSpace ℝ V),
      ContDiffAt ℝ (⊤ : ℕ∞) lam 0 ∧ ContDiffAt ℝ (⊤ : ℕ∞) v 0 ∧
      lam 0 = μ ∧ v 0 = v₀ ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        (paramNormLapMatrix G E_C t).toEuclideanLin (v t) = lam t • v t ∧ ‖v t‖ = 1) ∧
      HasDerivAt lam (∑ e ∈ E_C, G.normLapEdgeDerivTerm v₀ μ e) 0 ∧
      HasDerivAt lam (G.normLapEdgeDeriv E_C μ) 0 :=
  exists_hasDerivAt_simple_eigenvalue_paramNormLapMatrix G E_C
    (not_isDiag_of_subset_edgeFinset G hEC) (degree_pos_of_subset_edgeFinset G hEC)
    heig₀ hnorm₀ hsimple

/-- **Orthonormal-basis formula for the normalized Laplacian edge derivative**: for any eigenvalue
`μ` of `G.normLapMatrix`, any orthonormal basis `b` of its `μ`-eigenspace, and any finite set
`E_C` of non-diagonal vertex pairs, `G.normLapEdgeDeriv E_C μ` equals the average over `b` of
`∑ e ∈ E_C, G.normLapEdgeDerivTerm (b i) μ e`. -/
theorem normLapEdgeDeriv_eq_orthonormalBasis_paper (G : SimpleGraph V) [DecidableRel G.Adj]
    (E_C : Finset (Sym2 V)) (hEC : ∀ e ∈ E_C, ¬ e.IsDiag) (μ : ℝ) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ)) :
    G.normLapEdgeDeriv E_C μ = (Fintype.card ι : ℝ)⁻¹ *
      ∑ i : ι, ∑ e ∈ E_C, G.normLapEdgeDerivTerm (b i : EuclideanSpace ℝ V) μ e :=
  G.normLapEdgeDeriv_eq_orthonormalBasis E_C hEC μ b

/-- Orthonormal-basis formula for `G.normLapEdgeDeriv E_C μ` along an edge subset
`E_C ⊆ G.edgeFinset`, expanded in split-sum form over the basis vectors. -/
theorem normLapEdgeDeriv_eq_orthonormalBasis_of_subset_edgeFinset (G : SimpleGraph V)
    [DecidableRel G.Adj] {E_C : Finset (Sym2 V)} (hEC : E_C ⊆ G.edgeFinset) (μ : ℝ)
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ)) :
    G.normLapEdgeDeriv E_C μ = (Fintype.card ι : ℝ)⁻¹ *
      ∑ i : ι, ((1 - μ) * ∑ e ∈ E_C,
          Sym2.lift ⟨fun x y ↦ (b i : EuclideanSpace ℝ V) x ^ 2 / (G.degree x : ℝ) +
              (b i : EuclideanSpace ℝ V) y ^ 2 / (G.degree y : ℝ),
            fun x y ↦ add_comm _ _⟩ e -
        2 * ∑ e ∈ E_C,
          Sym2.lift ⟨fun x y ↦ (b i : EuclideanSpace ℝ V) x * (b i : EuclideanSpace ℝ V) y /
              Real.sqrt ((G.degree x : ℝ) * (G.degree y : ℝ)),
            fun x y ↦ by dsimp only; rw [mul_comm _ ((b i : EuclideanSpace ℝ V) x),
              mul_comm (G.degree x : ℝ)]⟩ e) := by
  rw [G.normLapEdgeDeriv_eq_orthonormalBasis E_C (not_isDiag_of_subset_edgeFinset G hEC) μ b]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact sum_normLapEdgeDerivTerm_eq G E_C (b i : EuclideanSpace ℝ V) μ

/-- **Linearity of the edge derivative in vertex pairs**: for any finite set `E_C` of non-diagonal
vertex pairs, `G.normLapEdgeDeriv E_C μ = ∑ e ∈ E_C, G.normLapEdgeDeriv {e} μ`. -/
theorem normLapEdgeDeriv_eq_sum_singleton_paper (G : SimpleGraph V) [DecidableRel G.Adj]
    (E_C : Finset (Sym2 V)) (hEC : ∀ e ∈ E_C, ¬ e.IsDiag) (μ : ℝ) :
    G.normLapEdgeDeriv E_C μ = ∑ e ∈ E_C, G.normLapEdgeDeriv {e} μ :=
  G.normLapEdgeDeriv_eq_sum_singleton E_C hEC μ

/-- Linearity of `G.normLapEdgeDeriv` over edges for any subset `E_C ⊆ G.edgeFinset`. -/
theorem normLapEdgeDeriv_eq_sum_singleton_of_subset_edgeFinset (G : SimpleGraph V)
    [DecidableRel G.Adj] {E_C : Finset (Sym2 V)} (hEC : E_C ⊆ G.edgeFinset) (μ : ℝ) :
    G.normLapEdgeDeriv E_C μ = ∑ e ∈ E_C, G.normLapEdgeDeriv {e} μ :=
  G.normLapEdgeDeriv_eq_sum_singleton E_C (not_isDiag_of_subset_edgeFinset G hEC) μ

end EdgeDerivativeBridge

end Papers.arxiv_2211_01495
