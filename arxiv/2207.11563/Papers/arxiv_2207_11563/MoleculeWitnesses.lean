/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sona Pavlikova, Daniel Sevcovic, "On the
   Moore-Penrose pseudo-inversion of block symmetric matrices and its application in the graph
   theory", arXiv:2207.11563 (v2), https://arxiv.org/abs/2207.11563. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11563.PendantPaths

/-!
# Concrete Graph and Molecular Witnesses (`P_2^{2,1}`, Fulvene `F_0`, `C_{3+1}`)

This module formalizes the concrete graph and molecular benchmarks from Section 3 of
`arXiv:2207.11563v2` (`paper-bw.tex`), illustrating pendant-vertex
and pendant-path pseudo-invertibility and integral invertibility. All declarations are exported in
`namespace Papers.«arxiv-2207.11563».Graph`.

## Main declarations

* Path pendant-vertex witness `P_2^{2,1}` (`Fig.~\ref{fig-P22-pseudoinv}`):
  `isPos_and_isNeg_pseudoInvertible_pathGraph_two_attachPendants_two`.
* Fulvene hydrocarbon `F_0` and `F_0^{2,1}` (`Fig.~\ref{fig-F022-pseudoinv}`,
  `Fig.~\ref{fig-m6-intinv}`):
  `fulveneAdjBool`, `fulveneGraph`, `fulveneGraph_def`, `fulveneGraph_adj`,
  `instDecidableRelFulveneGraphAdj`, `isNegIntegrallyInvertible_fulveneGraph`,
  `not_isBipartite_fulveneGraph`, `not_isPosPseudoInvertible_fulveneGraph`,
  `fulveneGraph_mem_spectrum`, `fulveneGraph_attachPendants_two_neg_and_not_pos`.
* Triangle-with-pendant (paw) graph `C_{3+1}` and `C_{3+1}^{1,2}` (`Fig.~\ref{fig-C12-pseudoinv}`):
  `triangleWithPendantAdjBool`, `triangleWithPendant`, `triangleWithPendant_def`,
  `triangleWithPendant_adj`, `instDecidableRelTriangleWithPendantAdj`,
  `det_adjMatrix_triangleWithPendant`, `isPosIntegrallyInvertible_triangleWithPendant`,
  `not_isNegPseudoInvertible_triangleWithPendant`,
  `triangleWithPendant_attachPendantPaths_two_pos_and_not_neg`.

## Source correspondence

Corresponds to `arXiv:2207.11563v2` (`paper-bw.tex`), with all
declarations in `Papers.«arxiv-2207.11563».Graph`:
* `Fig.~\ref{fig-P22-pseudoinv}` (`ll. 922–935`): `P_2^{2,1}` simultaneous positive and negative
  pseudo-invertibility.
* `Fig.~\ref{fig-F022-pseudoinv}` (`ll. 922–924, 939–949`) and `Fig.~\ref{fig-m6-intinv}` (middle,
  `ll. 1105–1128`): fulvene `F_0` negative integral invertibility, non-bipartiteness, failure of
  positive pseudo-invertibility, exact eigenvalues `(√5 - 1) / 2`, `1`, `-(√5 + 1) / 2`, and
  `F_0^{2,1}` negative (non-positive) pseudo-invertibility.
* `Fig.~\ref{fig-C12-pseudoinv}` (`ll. 967–977, 991`): paw graph `C_{3+1}` unit integer
  determinant (`det = 1`), positive integral invertibility, failure of negative
  pseudo-invertibility, and `C_{3+1}^{1,2}` positive integral (non-negative) pseudo-invertibility.
-/

public section

namespace Papers.arxiv_2207_11563.Graph

open SimpleGraph
open scoped Matrix Papers.arxiv_2207_11563 Papers.arxiv_2207_11563.Graph

/-! ### 1. Path Pendant-Vertex Witness `P_2^{2,1}` -/

section PathPendantWitness

/-- `P_2^{2,1} = (pathGraph 2).attachPendants (fun _ ↦ 2)` is both positively and negatively
pseudo-invertible. -/
theorem isPos_and_isNeg_pseudoInvertible_pathGraph_two_attachPendants_two :
    IsPosPseudoInvertible ((pathGraph 2).attachPendants (fun _ ↦ 2)) ∧
      IsNegPseudoInvertible ((pathGraph 2).attachPendants (fun _ ↦ 2)) := by
  have hbip : (pathGraph 2).IsBipartite :=
    ⟨Coloring.mk (fun i : Fin 2 ↦ i) fun {u v} huv heq ↦
      (pathGraph 2).loopless.irrefl v (heq ▸ huv)⟩
  exact ⟨isPosPseudoInvertible_attachPendants_const_of_isBipartite hbip (by decide),
    isNegPseudoInvertible_attachPendants_const (pathGraph 2) (by decide)⟩

end PathPendantWitness

/-! ### 2. Fulvene Hydrocarbon `F_0` and `F_0^{2,1}` -/

section FulveneWitness

/-- Adjacency predicate for the fulvene graph `F_0` on `Fin 6`. -/
@[expose] def fulveneAdjBool (u v : Fin 6) : Bool :=
  match u with
  | 0 => v == 1 || v == 3
  | 1 => v == 0 || v == 4
  | 2 => v == 3 || v == 4 || v == 5
  | 3 => v == 0 || v == 2
  | 4 => v == 1 || v == 2
  | 5 => v == 2

/-- The fulvene hydrocarbon molecular graph `F_0` on `Fin 6` (`0-1, 1-4, 4-2, 2-3, 3-0, 2-5`). -/
@[expose] def fulveneGraph : SimpleGraph (Fin 6) where
  Adj u v := fulveneAdjBool u v = true
  symm := ⟨by intro u v; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨by intro u; fin_cases u <;> decide⟩

/-- Definitional expansion of `fulveneGraph.Adj`. -/
theorem fulveneGraph_def : fulveneGraph.Adj = fun u v ↦ fulveneAdjBool u v = true := rfl

/-- Adjacency characterization for `fulveneGraph`. -/
@[simp, grind =]
theorem fulveneGraph_adj (u v : Fin 6) :
    fulveneGraph.Adj u v ↔ fulveneAdjBool u v = true := Iff.rfl

/-- Scoped decidability instance for `fulveneGraph.Adj`. -/
scoped instance instDecidableRelFulveneGraphAdj : DecidableRel fulveneGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (fulveneAdjBool u v = true))

private def fulveneInv : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j : Fin 6 ↦
    match i with
    | 0 => match j with | 3 => 1 | 5 => -1 | _ => 0
    | 1 => match j with | 4 => 1 | 5 => -1 | _ => 0
    | 2 => match j with | 5 => 1 | _ => 0
    | 3 => match j with | 0 => 1 | 4 => -1 | 5 => 1 | _ => 0
    | 4 => match j with | 1 => 1 | 3 => -1 | 5 => 1 | _ => 0
    | 5 => match j with | 0 | 1 => -1 | 2 | 3 | 4 => 1 | 5 => -2

private lemma fulvene_mul_inv : fulveneGraph.adjMatrix ℤ * fulveneInv = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_six]
  simp only [adjMatrix_apply, fulveneGraph_adj, fulveneInv, Matrix.of_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- The fulvene graph `fulveneGraph` is negatively integrally invertible. -/
theorem isNegIntegrallyInvertible_fulveneGraph : IsNegIntegrallyInvertible fulveneGraph := by
  have hBsym : fulveneInvᵀ = fulveneInv := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hBA : fulveneInv * fulveneGraph.adjMatrix ℤ = 1 := by
    simpa [Matrix.transpose_mul, transpose_adjMatrix, hBsym] using
      congrArg Matrix.transpose fulvene_mul_inv
  have hInt : IsIntegrallyInvertible fulveneGraph :=
    (isIntegrallyInvertible_def fulveneGraph).mpr
      ⟨⟨fulveneGraph.adjMatrix ℤ, fulveneInv, fulvene_mul_inv, hBA⟩, rfl⟩
  let s : Fin 6 → ℤ := fun | 0 | 1 | 5 => -1 | _ => 1
  refine (isNegIntegrallyInvertible_iff_det_and_exists_sign fulveneGraph).mpr
    ⟨(isIntegrallyInvertible_iff_det_eq_one_or_neg_one fulveneGraph).mp hInt,
      s, fun i ↦ by fin_cases i <;> decide, fun i j ↦ ?_⟩
  rw [Matrix.inv_eq_right_inv fulvene_mul_inv, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> decide

/-- `fulveneGraph` is not bipartite (containing the `5`-cycle `0-1-4-2-3-0`). -/
theorem not_isBipartite_fulveneGraph : ¬ fulveneGraph.IsBipartite := by
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h14 : c 1 ≠ c 4 := c.valid (by decide)
  have h42 : c 4 ≠ c 2 := c.valid (by decide)
  have h23 : c 2 ≠ c 3 := c.valid (by decide)
  have h30 : c 3 ≠ c 0 := c.valid (by decide)
  omega

/-- `fulveneGraph` is not positively pseudo-invertible. -/
theorem not_isPosPseudoInvertible_fulveneGraph : ¬ IsPosPseudoInvertible fulveneGraph :=
  fun hpos ↦ not_isBipartite_fulveneGraph <|
    isBipartite_of_isPosPseudoInvertible_of_isNegPseudoInvertible hpos
      (isNegIntegrallyInvertible_iff.mp isNegIntegrallyInvertible_fulveneGraph).2

private lemma mem_spectrum_real_and_multiset_of_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {lam : ℝ} {v : V → ℝ}
    (hv : v ≠ 0) (heig : G.adjMatrix ℝ *ᵥ v = lam • v) :
    lam ∈ spectrum ℝ (G.adjMatrix ℝ) ∧ lam ∈ G.spectrumMultiset := by
  refine ⟨?_, (G.mem_spectrumMultiset_iff_exists_eigenvector lam).mpr
      ⟨v, hv, (G.mem_eigenspace_iff lam v).mpr heig⟩⟩
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
  exact fun hunit ↦ hv (Matrix.eq_zero_of_mulVec_eq_zero hunit.ne_zero
    (by rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]))

/-- Exact spectral membership for `fulveneGraph`: `(√5 - 1) / 2`, `1`, and `-(√5 + 1) / 2`. -/
theorem fulveneGraph_mem_spectrum :
    ((√5 - 1) / 2 ∈ spectrum ℝ (fulveneGraph.adjMatrix ℝ) ∧
        (√5 - 1) / 2 ∈ fulveneGraph.spectrumMultiset) ∧
      ((1 : ℝ) ∈ spectrum ℝ (fulveneGraph.adjMatrix ℝ) ∧
        (1 : ℝ) ∈ fulveneGraph.spectrumMultiset) ∧
      (-(√5 + 1) / 2 ∈ spectrum ℝ (fulveneGraph.adjMatrix ℝ) ∧
        -(√5 + 1) / 2 ∈ fulveneGraph.spectrumMultiset) := by
  have hquad : ∀ lam : ℝ, lam ^ 2 + lam - 1 = 0 →
      lam ∈ spectrum ℝ (fulveneGraph.adjMatrix ℝ) ∧ lam ∈ fulveneGraph.spectrumMultiset := by
    intro lam hlam
    let v : Fin 6 → ℝ := fun | 0 => lam | 1 => -lam | 3 => 1 | 4 => -1 | _ => 0
    have hv : v ≠ 0 := fun h ↦ by
      have h3 := congrFun h 3
      dsimp [v] at h3
      norm_num at h3
    refine mem_spectrum_real_and_multiset_of_eigenvector hv ?_
    ext i
    fin_cases i <;>
      simp [v, Matrix.mulVec, dotProduct, adjMatrix_apply, Fin.sum_univ_six, fulveneAdjBool] <;>
      linarith [show lam * lam = lam ^ 2 from (sq lam).symm, hlam]
  have h1 : (1 : ℝ) ∈ spectrum ℝ (fulveneGraph.adjMatrix ℝ) ∧
      (1 : ℝ) ∈ fulveneGraph.spectrumMultiset :=
    mem_spectrum_real_and_multiset_of_eigenvector
      (v := fun | 0 | 1 => 1 | 2 | 5 => -1 | _ => 0)
      (fun h ↦ by have h0 := congrFun h 0; norm_num at h0)
      (by
        ext i
        fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, adjMatrix_apply, Fin.sum_univ_six, fulveneAdjBool])
  have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  exact ⟨hquad ((√5 - 1) / 2) (by nlinarith), h1, hquad (-(√5 + 1) / 2) (by nlinarith)⟩

/-- `fulveneGraph.attachPendants (fun _ ↦ 2)` is negatively pseudo-invertible and not positively
pseudo-invertible. -/
theorem fulveneGraph_attachPendants_two_neg_and_not_pos :
    IsNegPseudoInvertible (fulveneGraph.attachPendants (fun _ ↦ 2)) ∧
      ¬ IsPosPseudoInvertible (fulveneGraph.attachPendants (fun _ ↦ 2)) :=
  ⟨isNegPseudoInvertible_attachPendants_const fulveneGraph (k := 2) (by decide), fun hpos ↦ by
    obtain ⟨c⟩ := isBipartite_of_isPosPseudoInvertible_of_isNegPseudoInvertible hpos
      (isNegPseudoInvertible_attachPendants_const fulveneGraph (k := 2) (by decide))
    exact not_isBipartite_fulveneGraph
      ⟨Coloring.mk (fun v ↦ c (Sum.inl v)) fun huv ↦ c.valid huv⟩⟩

end FulveneWitness

/-! ### 3. Triangle-with-Pendant Graph `C_{3+1}` and `C_{3+1}^{1,2}` -/

section TriangleWithPendantWitness

/-- Adjacency predicate for the triangle-with-pendant (paw) graph `C_{3+1}` on `Fin 4`. -/
@[expose] def triangleWithPendantAdjBool (u v : Fin 4) : Bool :=
  match u, v with
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 0 | 0, 2 | 0, 3 | 3, 0 => true
  | _, _ => false

/-- The triangle-with-pendant (paw) graph `C_{3+1}` on `Fin 4` (`0-1, 1-2, 2-0, 0-3`). -/
@[expose] def triangleWithPendant : SimpleGraph (Fin 4) where
  Adj u v := triangleWithPendantAdjBool u v = true
  symm := ⟨by intro u v; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨by intro u; fin_cases u <;> decide⟩

/-- Definitional expansion of `triangleWithPendant.Adj`. -/
theorem triangleWithPendant_def :
    triangleWithPendant.Adj = fun u v ↦ triangleWithPendantAdjBool u v = true := rfl

/-- Adjacency characterization for `triangleWithPendant`. -/
@[simp, grind =]
theorem triangleWithPendant_adj (u v : Fin 4) :
    triangleWithPendant.Adj u v ↔ triangleWithPendantAdjBool u v = true := Iff.rfl

/-- Scoped decidability instance for `triangleWithPendant.Adj`. -/
scoped instance instDecidableRelTriangleWithPendantAdj : DecidableRel triangleWithPendant.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (triangleWithPendantAdjBool u v = true))

private def triangleWithPendantInv : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j : Fin 4 ↦
    match i, j with
    | 0, 3 | 3, 0 | 1, 2 | 2, 1 => 1
    | 1, 3 | 3, 1 | 2, 3 | 3, 2 => -1
    | 3, 3 => 2
    | _, _ => 0

/-- The integer adjacency determinant of `triangleWithPendant` equals `1`. -/
theorem det_adjMatrix_triangleWithPendant : (triangleWithPendant.adjMatrix ℤ).det = 1 := by
  rw [Matrix.det_succ_row_zero (triangleWithPendant.adjMatrix ℤ), Fin.sum_univ_four]
  simp [Matrix.det_fin_three, adjMatrix_apply, Fin.succAbove, triangleWithPendantAdjBool]

/-- `triangleWithPendant` is positively integrally invertible. -/
theorem isPosIntegrallyInvertible_triangleWithPendant :
    IsPosIntegrallyInvertible triangleWithPendant := by
  have hAB : triangleWithPendant.adjMatrix ℤ * triangleWithPendantInv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [triangleWithPendantInv, adjMatrix_apply, Matrix.mul_apply, Fin.sum_univ_four,
        triangleWithPendantAdjBool]
  let s : Fin 4 → ℤ := fun | 0 | 3 => 1 | _ => -1
  refine (isPosIntegrallyInvertible_iff_det_and_exists_sign triangleWithPendant).mpr
    ⟨Or.inl det_adjMatrix_triangleWithPendant, s, fun i ↦ by fin_cases i <;> simp [s],
      fun i j ↦ ?_⟩
  rw [Matrix.inv_eq_right_inv hAB]
  fin_cases i <;> fin_cases j <;>
    simp [s, triangleWithPendantInv, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- `triangleWithPendant` is not negatively pseudo-invertible. -/
theorem not_isNegPseudoInvertible_triangleWithPendant :
    ¬ IsNegPseudoInvertible triangleWithPendant := fun hneg ↦ by
  have hnb : ¬ triangleWithPendant.IsBipartite := by
    rintro ⟨c⟩
    have h01 : c 0 ≠ c 1 := c.valid (by decide)
    have h02 : c 0 ≠ c 2 := c.valid (by decide)
    have h12 : c 1 ≠ c 2 := c.valid (by decide)
    omega
  exact hnb (isBipartite_of_isPosPseudoInvertible_of_isNegPseudoInvertible
    (isPosIntegrallyInvertible_iff.mp isPosIntegrallyInvertible_triangleWithPendant).2 hneg)

/-- `attachPendantPaths triangleWithPendant 2` is positively integrally invertible and not
negatively pseudo-invertible. -/
theorem triangleWithPendant_attachPendantPaths_two_pos_and_not_neg :
    IsPosIntegrallyInvertible (attachPendantPaths triangleWithPendant 2) ∧
      ¬ IsNegPseudoInvertible (attachPendantPaths triangleWithPendant 2) := by
  have hu := (isPosIntegrallyInvertible_iff.mp
    isPosIntegrallyInvertible_triangleWithPendant).1.isUnit_adjMatrix_real
  exact ⟨(isPosIntegrallyInvertible_attachPendantPaths_even_iff triangleWithPendant 1).mpr
    isPosIntegrallyInvertible_triangleWithPendant, fun hneg ↦
    not_isNegPseudoInvertible_triangleWithPendant
      ((isNegPseudoInvertible_attachPendantPaths_even_iff triangleWithPendant hu 1).mp hneg)⟩

end TriangleWithPendantWitness

end Papers.arxiv_2207_11563.Graph
