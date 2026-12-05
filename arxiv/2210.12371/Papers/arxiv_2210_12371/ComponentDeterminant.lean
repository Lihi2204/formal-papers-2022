module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Burnham, "Structure of singular and
   nonsingular tournament matrices", arXiv:2210.12371 (v1), https://arxiv.org/abs/2210.12371.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12371.Defs
public import PaperLib.LinearAlgebra.Matrix.BlockTriangularRank

/-!
# Strongly Connected Component Determinant Factorization for Tournaments

This module formalizes the strongly connected component (SCC) determinant factorization and
nonsingular component lower bound from Section 3 of Matt Burnham, *Structure of singular and
nonsingular tournament matrices* (`arXiv:2210.12371v1`).

## Main declarations

- `adjMatrix_induce_eq_submatrix`: the adjacency matrix of an induced subdigraph is the
  corresponding principal submatrix.
- `det_adjMatrix_eq_prod_scc`, `det_tournamentMatrix_eq_prod_scc`,
  `det_tournamentMatrix_eq_prod_submatrix`: `det(M) = ∏ det(M(Vᵢ))` (`prop:Determinant`).
- `det_adjMatrix_eq_zero_iff_exists_scc`, `det_eq_zero_iff_exists_scc_of_isTournamentMatrix`:
  singularity iff some SCC is singular (`cor:SingIffStrCnnCmpts`).
- `card_finset_scc_ne_two_of_isTournament`, `card_scc_ne_two_of_isTournament`,
  `det_adjMatrix_scc_eq_zero_of_card_eq_one`, `three_le_card_scc_of_det_adjMatrix_ne_zero`,
  `three_le_card_finset_scc_of_det_adjMatrix_ne_zero`,
  `three_le_card_scc_of_det_adjMatrix_int_ne_zero`,
  `three_le_card_scc_of_isTournamentMatrix_det_ne_zero`: every SCC of a nonsingular tournament
  matrix has `≥ 3` vertices (`cor:nonsingularscc3verts`).

## Source correspondence

- `main.tex`: Section 3 (`lines 317-332`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_12371

open Matrix Finset

/-! ### 1. Strongly Connected Component Determinant Factorization -/

/-- The adjacency matrix of `D.induce S` is the principal submatrix of `D.adjMatrix R`. -/
theorem adjMatrix_induce_eq_submatrix {V : Type*} (D : Digraph V) (S : Set V) (R : Type*)
    [Zero R] [One R] :
    (D.induce S).adjMatrix R = (D.adjMatrix R).submatrix Subtype.val Subtype.val := by
  classical
  ext u v; simp [Digraph.adjMatrix_apply, Matrix.submatrix_apply, Digraph.induce_adj]

/-- **Component determinant factorization (`prop:Determinant`, `main.tex:319-321`)**:
the determinant of any finite digraph's adjacency matrix factors over SCCs. -/
theorem det_adjMatrix_eq_prod_scc {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [Fintype D.SCC] [∀ K : D.SCC, Fintype K.carrier] (R : Type*) [CommRing R] :
    (D.adjMatrix R).det = ∏ K : D.SCC, ((D.induce K.carrier).adjMatrix R).det := by
  classical
  obtain ⟨e, -, -, hle⟩ := Digraph.exists_scc_equiv_fin_anti_fintype (D := D)
  let rGroup : V → Fin (Fintype.card D.SCC) := fun v ↦ e (D.toSCC v)
  have hL : (D.adjMatrix R).IsLowerBlockTriangularBy rGroup rGroup :=
    Matrix.isLowerBlockTriangularBy_iff.mpr fun i j hlt ↦ Digraph.adjMatrix_apply_of_not_adj
      fun hij ↦ not_le_of_gt hlt (hle (Digraph.toSCC_le_of_adj hij))
  rw [hL.det_eq_prod]
  refine Fintype.prod_equiv e.symm (fun j ↦ ((D.adjMatrix R).diagFiberBlock rGroup rGroup j).det)
    (fun K ↦ ((D.induce K.carrier).adjMatrix R).det) fun j ↦ ?_
  set K := e.symm j; rw [← e.apply_symm_apply j]
  let equivK : {i : V // rGroup i = e K} ≃ K.carrier :=
    ⟨fun i ↦ ⟨i.1, Digraph.SCC.mem_carrier.mpr (e.injective i.2)⟩,
      fun i ↦ ⟨i.1, congrArg e (Digraph.SCC.mem_carrier.mp i.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Matrix.det_reindex_self equivK]
  exact congrArg Matrix.det (by ext a b; simp [Digraph.induce_adj]; rfl)

/-- **Component determinant factorization (`prop:Determinant`, tournament matrix form)**. -/
theorem det_tournamentMatrix_eq_prod_scc {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {M : Matrix V V R} (hM : IsTournamentMatrix M) [Fintype (matrixToDigraph M).SCC]
    [∀ K : (matrixToDigraph M).SCC, Fintype K.carrier] : M.det = ∏ K : (matrixToDigraph M).SCC,
      (((matrixToDigraph M).induce K.carrier).adjMatrix R).det := by
  simpa [hM.adjMatrix_toDigraph] using det_adjMatrix_eq_prod_scc (matrixToDigraph M) R

/-- **Component determinant factorization (`prop:Determinant`, submatrix form)**. -/
theorem det_tournamentMatrix_eq_prod_submatrix {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] {M : Matrix V V R} (hM : IsTournamentMatrix M)
    [Fintype (matrixToDigraph M).SCC] [∀ K : (matrixToDigraph M).SCC, Fintype K.carrier] :
    M.det = ∏ K : (matrixToDigraph M).SCC,
      (M.submatrix (Subtype.val : K.carrier → V) Subtype.val).det := by
  rw [det_tournamentMatrix_eq_prod_scc hM]
  exact Finset.prod_congr rfl fun K _ ↦ by
    rw [adjMatrix_induce_eq_submatrix, hM.adjMatrix_toDigraph]

/-- **Singularity via SCCs (`cor:SingIffStrCnnCmpts`, digraph form, `main.tex:323-325`)**. -/
theorem det_adjMatrix_eq_zero_iff_exists_scc {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [∀ K : D.SCC, Fintype K.carrier] (R : Type*) [CommRing R] [IsDomain R] :
    (D.adjMatrix R).det = 0 ↔ ∃ K : D.SCC, ((D.induce K.carrier).adjMatrix R).det = 0 := by
  classical
  have _ := Fintype.ofSurjective D.toSCC D.toSCC_surjective
  simp [det_adjMatrix_eq_prod_scc D R, Finset.prod_eq_zero_iff]

/-- **Singularity via SCCs (`cor:SingIffStrCnnCmpts`, tournament matrix form)**. -/
theorem det_eq_zero_iff_exists_scc_of_isTournamentMatrix {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [IsDomain R] {M : Matrix V V R} (hM : IsTournamentMatrix M)
    [∀ K : (matrixToDigraph M).SCC, Fintype K.carrier] : M.det = 0 ↔
      ∃ K : (matrixToDigraph M).SCC,
        (M.submatrix (Subtype.val : K.carrier → V) Subtype.val).det = 0 := by
  classical
  have _ := Fintype.ofSurjective (matrixToDigraph M).toSCC (matrixToDigraph M).toSCC_surjective
  simp [det_tournamentMatrix_eq_prod_submatrix hM, Finset.prod_eq_zero_iff]

private lemma card_scc_carrier_eq_card_finset {V : Type*} [Fintype V] {D : Digraph V}
    (K : D.SCC) [Fintype K.carrier] : Fintype.card K.carrier = K.finset.card :=
  (Fintype.card_congr
    ⟨fun x ↦ ⟨x.1, Digraph.SCC.mem_finset.mpr (Digraph.SCC.mem_carrier.mp x.2)⟩,
      fun x ↦ ⟨x.1, Digraph.SCC.mem_carrier.mpr (Digraph.SCC.mem_finset.mp x.2)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (Fintype.card_coe K.finset)

/-- No strongly connected component of a finite tournament has cardinality `2`. -/
theorem card_finset_scc_ne_two_of_isTournament {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (K : D.SCC) : K.finset.card ≠ 2 := fun hcard ↦ by
  have hcomp := Digraph.isCompleteOn_of_card_finset_le_two (D := D) (C := K) (by omega)
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < K.finset.card)
  rw [Digraph.SCC.mem_finset, ← Digraph.SCC.mem_carrier] at hu hv
  exact hD.isOriented.not_adj_symm (hcomp hu hv huv) (hcomp hv hu huv.symm)

/-- No strongly connected component of a finite tournament has `Fintype.card K.carrier = 2`. -/
theorem card_scc_ne_two_of_isTournament {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) (K : D.SCC) [Fintype K.carrier] : Fintype.card K.carrier ≠ 2 := by
  have _ := Fintype.ofFinite V
  rw [card_scc_carrier_eq_card_finset K]; exact card_finset_scc_ne_two_of_isTournament hD K

/-- A `1`-vertex strongly connected component of a loopless digraph has zero determinant. -/
theorem det_adjMatrix_scc_eq_zero_of_card_eq_one {V : Type*} {D : Digraph V}
    (hloop : D.IsLoopless) (K : D.SCC) [Fintype K.carrier] [DecidableEq K.carrier]
    (hcard : Fintype.card K.carrier = 1) (R : Type*) [CommRing R] :
    ((D.induce K.carrier).adjMatrix R).det = 0 := by
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card K.carrier)
  have _ : Subsingleton K.carrier := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  exact Matrix.det_eq_zero_of_row_eq_zero u fun v ↦
    Subsingleton.elim u v ▸ Digraph.adjMatrix_apply_of_not_adj (hloop.induce K.carrier u)

/-- **Nonsingular SCC lower bound (`cor:nonsingularscc3verts`, `main.tex:327-332`)**: over an
integral domain `R`, if `D` is a tournament with nonsingular adjacency matrix, then every strongly
connected component of `D` has at least `3` vertices. -/
theorem three_le_card_scc_of_det_adjMatrix_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsTournament) [∀ K : D.SCC, Fintype K.carrier]
    (R : Type*) [CommRing R] [IsDomain R] (hdet : (D.adjMatrix R).det ≠ 0) :
    ∀ K : D.SCC, 3 ≤ Fintype.card K.carrier := fun K ↦ by
  have hpos : 0 < Fintype.card K.carrier :=
    Fintype.card_pos_iff.mpr ⟨⟨K.carrier_nonempty.choose, K.carrier_nonempty.choose_spec⟩⟩
  have hne2 := card_scc_ne_two_of_isTournament hD K
  have hne1 : Fintype.card K.carrier ≠ 1 := fun h1 ↦ hdet ((det_adjMatrix_eq_zero_iff_exists_scc
    D R).mpr ⟨K, det_adjMatrix_scc_eq_zero_of_card_eq_one hD.isLoopless K h1 R⟩)
  omega

/-- `K.finset.card` version of `three_le_card_scc_of_det_adjMatrix_ne_zero`. -/
theorem three_le_card_finset_scc_of_det_adjMatrix_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsTournament) (R : Type*) [CommRing R] [IsDomain R]
    (hdet : (D.adjMatrix R).det ≠ 0) : ∀ K : D.SCC, 3 ≤ K.finset.card := fun K ↦ by
  classical
  have _ : ∀ K : D.SCC, Fintype K.carrier := fun K ↦ Fintype.ofFinite K.carrier
  rw [← card_scc_carrier_eq_card_finset K]
  exact three_le_card_scc_of_det_adjMatrix_ne_zero hD R hdet K

/-- Specialized `ℤ` form of `cor:nonsingularscc3verts`. -/
theorem three_le_card_scc_of_det_adjMatrix_int_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsTournament) [∀ K : D.SCC, Fintype K.carrier]
    (hdet : (D.adjMatrix ℤ).det ≠ 0) : ∀ K : D.SCC, 3 ≤ Fintype.card K.carrier :=
  three_le_card_scc_of_det_adjMatrix_ne_zero hD ℤ hdet

/-- Tournament-matrix form of `cor:nonsingularscc3verts` over any domain `R` (`2 ≠ 0`). -/
theorem three_le_card_scc_of_isTournamentMatrix_det_ne_zero {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [IsDomain R] (h2 : (2 : R) ≠ 0) {M : Matrix V V R}
    (hM : IsTournamentMatrix M) (hdet : M.det ≠ 0)
    [∀ K : (matrixToDigraph M).SCC, Fintype K.carrier] :
    ∀ K : (matrixToDigraph M).SCC, 3 ≤ Fintype.card K.carrier :=
  three_le_card_scc_of_det_adjMatrix_ne_zero (hM.isTournament_toDigraph h2) R
    (by rwa [hM.adjMatrix_toDigraph])

end Papers.arxiv_2210_12371
