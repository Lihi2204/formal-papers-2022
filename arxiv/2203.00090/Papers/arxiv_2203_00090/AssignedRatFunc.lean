module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Damnjanović,
   "Assigned rational functions of a rooted tree", arXiv:2203.00090 (v2),
   https://arxiv.org/abs/2203.00090 (Appl. Math. Comput. Sci. 7 (2023) 1-16).
   Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Assigned Rational Functions of a Rooted Tree

Formalizes Section 2.1 and Section 1
Corollaries 1–2 of `main.tex`
(`arXiv:2203.00090v2`):

1. **Bottom-up assigned rational functions**: `assignedRatFunc` ($\mathcal{F}(v, x) \in R(x)$)
   recursively defined on any finite rooted tree `(G, hG, o)` with vertex-weight sequence
   `β : V → R` over an integral domain `R`, together with the specialization `adjAssignedRatFunc`
   ($\beta = 0$) and `lapAssignedRatFunc` ($\beta(v) = d(v)$).
2. **Monic polynomial quotient representation**: every `assignedRatFunc hG o β v` is a quotient of
   monic polynomials `p, q : R[X]` with `p.natDegree = q.natDegree + 1`, hence nonzero and a unit in
   `RatFunc R`.
3. **Level-block matrix recurrence and characteristic polynomial theorem**: the diagonal level
   matrices `levelDiagRatFunc` ($R_j$) satisfy the Schur-complement recurrence
   $R_j = xI - C_j - D_{j+1}^T R_{j+1}^{-1} D_{j+1}$, yielding
   $\det(xI - B_1(G, \beta)) = \det(xI - B_2(G, \beta)) = \prod_{v \in V(G)} \mathcal{F}(v, x)$
   for $B_1(G, \beta) = A(G) + \mathrm{diag}(\beta)$ and
   $B_2(G, \beta) = -A(G) + \mathrm{diag}(\beta)$, and specializing to the adjacency and Laplacian
   characteristic polynomials.

## Main declarations

- **Assigned rational functions**: `maxVertexLength`, `maxVertexLength_def`, `assignedRatFunc`,
  `assignedRatFunc_eq`, `assignedRatFunc_of_childrenFinset_eq_empty`, `adjAssignedRatFunc`,
  `adjAssignedRatFunc_def`, `adjAssignedRatFunc_eq`,
  `adjAssignedRatFunc_of_childrenFinset_eq_empty`, `lapAssignedRatFunc`, `lapAssignedRatFunc_def`,
  `lapAssignedRatFunc_eq`, `lapAssignedRatFunc_of_childrenFinset_eq_empty`.
- **Monic fraction representation**: `exists_monic_quotient_assignedRatFunc`,
  `assignedRatFunc_ne_zero`, `isUnit_assignedRatFunc`.
- **Matrices & level Schur complement**: `generalizedTreeMatrix₁`, `generalizedTreeMatrix₁_def`,
  `generalizedTreeMatrix₂`, `generalizedTreeMatrix₂_def`,
  `generalizedTreeMatrix₂_degree_eq_lapMatrix`, `LevelVertex`, `levelDiagRatFunc`,
  `levelDiagRatFunc_def`, `levelWeightDiag`, `levelWeightDiag_def`, `levelChildMatrix`,
  `levelChildMatrix_apply`, `isUnit_levelDiagRatFunc`, `levelDiagRatFunc_eq`.
- **Main theorem & corollaries**: `charpoly_generalizedTreeMatrix₁_eq_prod`,
  `charpoly_generalizedTreeMatrix₂_eq_prod`,
  `charpoly_generalizedTreeMatrix₁_eq_charpoly_generalizedTreeMatrix₂`,
  `charpoly_adjMatrix_eq_prod_adjAssignedRatFunc`,
  `charpoly_lapMatrix_eq_prod_lapAssignedRatFunc`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.00090v2`):
- Section 1, Corollary  (lines 91–100): `adjAssignedRatFunc`,
  `adjAssignedRatFunc_eq`, `charpoly_adjMatrix_eq_prod_adjAssignedRatFunc`.
- Section 1, Corollary  (lines 101–110): `lapAssignedRatFunc`,
  `lapAssignedRatFunc_eq`, `charpoly_lapMatrix_eq_prod_lapAssignedRatFunc`.
- Section 2.1, Eqs. `\eqref{b_1_formula}`–`\eqref{b_2_formula}` (lines 127–130):
  `generalizedTreeMatrix₁`, `generalizedTreeMatrix₂`.
- Section 2.1, Theorem  (lines 132–141, proof lines 285–345):
  `charpoly_generalizedTreeMatrix₁_eq_prod`, `charpoly_generalizedTreeMatrix₂_eq_prod`,
  `charpoly_generalizedTreeMatrix₁_eq_charpoly_generalizedTreeMatrix₂`.
- Section 2.1, Lemma  (lines 218–251):
  `exists_monic_quotient_assignedRatFunc`, `assignedRatFunc_ne_zero`, `isUnit_assignedRatFunc`.
- Section 2.1, Lemma  (lines 255–279): `LevelVertex`, `levelDiagRatFunc`,
  `levelWeightDiag`, `levelChildMatrix`, `isUnit_levelDiagRatFunc`, `levelDiagRatFunc_eq`.
- Section 2.1, Remark (lines 346–348): covered directly by stating `assignedRatFunc` and
  `charpoly_generalizedTreeMatrix₁_eq_prod` / `charpoly_generalizedTreeMatrix₂_eq_prod` over any
  integral domain `R` (including both `ℤ` and `ℝ`).

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2203_00090

open SimpleGraph

/-! ### 1. Bottom-Up Assigned Rational Functions -/

section AssignedRatFuncDef

variable {V : Type*} [Fintype V]

/-- Maximum root distance (height) of a finite simple graph `G` from a root `o`. -/
noncomputable def maxVertexLength (G : SimpleGraph V) (o : V) : ℕ :=
  Finset.univ.sup fun v : V ↦ G.vertexLength o v

/-- Definitional expansion of `maxVertexLength`. -/
theorem maxVertexLength_def (G : SimpleGraph V) (o : V) :
    maxVertexLength G o = Finset.univ.sup fun v : V ↦ G.vertexLength o v := by
  rfl

/-- Every vertex has root distance at most `maxVertexLength G o`. -/
theorem vertexLength_le_maxVertexLength (G : SimpleGraph V) (o v : V) :
    G.vertexLength o v ≤ maxVertexLength G o :=
  Finset.le_sup (Finset.mem_univ v)

/-- Auxiliary depth-bounded recursion defining the assigned rational function at height offset `k`.
-/
noncomputable def assignedRatFuncAux {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    (o : V) {R : Type*} [CommRing R] [IsDomain R] (β : V → R) : ℕ → V → RatFunc R
  | 0, v => RatFunc.X - RatFunc.C (β v)
  | k + 1, v =>
    RatFunc.X - RatFunc.C (β v) -
      ∑ w ∈ hG.childrenFinset o v, (assignedRatFuncAux hG o β k w)⁻¹

private lemma childrenFinset_eq_empty_of_maxVertexLength_le {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {o v : V}
    (hv : maxVertexLength G o ≤ G.vertexLength o v) :
    hG.childrenFinset o v = ∅ := by
  ext w
  simp only [IsTree.mem_childrenFinset_iff, Finset.notMem_empty, iff_false]
  intro hw
  have hlen := hw.vertexLength_eq
  have hle := vertexLength_le_maxVertexLength G o w
  omega

private lemma assignedRatFuncAux_eq_of_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (o : V) {R : Type*} [CommRing R] [IsDomain R] (β : V → R) :
    ∀ (k : ℕ) (v : V), maxVertexLength G o - G.vertexLength o v ≤ k →
      assignedRatFuncAux hG o β k v =
        assignedRatFuncAux hG o β (maxVertexLength G o - G.vertexLength o v) v
  | 0, v, hk => by
    have h0 : maxVertexLength G o - G.vertexLength o v = 0 := Nat.eq_zero_of_le_zero hk
    rw [h0]
  | k + 1, v, hk => by
    by_cases heq : maxVertexLength G o - G.vertexLength o v = k + 1
    · rw [heq]
    · have hle : maxVertexLength G o - G.vertexLength o v ≤ k := by omega
      have hrec :
          assignedRatFuncAux hG o β (k + 1) v =
            RatFunc.X - RatFunc.C (β v) -
              ∑ w ∈ hG.childrenFinset o v, (assignedRatFuncAux hG o β k w)⁻¹ := rfl
      rw [hrec]
      have hsum :
          (∑ w ∈ hG.childrenFinset o v, (assignedRatFuncAux hG o β k w)⁻¹) =
            ∑ w ∈ hG.childrenFinset o v,
              (assignedRatFuncAux hG o β (maxVertexLength G o - G.vertexLength o w) w)⁻¹ := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [IsTree.mem_childrenFinset_iff] at hw
        have hlen := hw.vertexLength_eq
        have hle_w := vertexLength_le_maxVertexLength G o w
        have hwk : maxVertexLength G o - G.vertexLength o w ≤ k := by omega
        rw [assignedRatFuncAux_eq_of_le hG o β k w hwk]
      rw [hsum]
      rcases Nat.eq_zero_or_pos (maxVertexLength G o - G.vertexLength o v) with hv0 | hvpos
      · rw [hv0, assignedRatFuncAux,
          childrenFinset_eq_empty_of_maxVertexLength_le hG (by omega), Finset.sum_empty, sub_zero]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hvpos.ne'
        rw [hm, assignedRatFuncAux]
        congr 1
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [IsTree.mem_childrenFinset_iff] at hw
        have hlen := hw.vertexLength_eq
        have hle_w := vertexLength_le_maxVertexLength G o w
        have hwm : maxVertexLength G o - G.vertexLength o w = m := by omega
        rw [hwm]

/-- The rational function $\mathcal{F}(v, x) \in R(x)$ recursively assigned to vertex `v` of a
finite rooted tree `(G, hG, o)` with vertex-weight function `β : V → R`. -/
noncomputable def assignedRatFunc {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    (o : V) {R : Type*} [CommRing R] [IsDomain R] (β : V → R) (v : V) : RatFunc R :=
  assignedRatFuncAux hG o β (maxVertexLength G o - G.vertexLength o v) v

/-- Recursive defining identity for `assignedRatFunc`, expanding `assignedRatFunc hG o β v` as
`X - C (β v) - ∑ w ∈ hG.childrenFinset o v, (assignedRatFunc hG o β w)⁻¹`. -/
theorem assignedRatFunc_eq {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (o : V)
    {R : Type*} [CommRing R] [IsDomain R] (β : V → R) (v : V) :
    assignedRatFunc hG o β v =
      RatFunc.X - RatFunc.C (β v) -
        ∑ w ∈ hG.childrenFinset o v, (assignedRatFunc hG o β w)⁻¹ := by
  unfold assignedRatFunc
  rcases Nat.eq_zero_or_pos (maxVertexLength G o - G.vertexLength o v) with hv0 | hvpos
  · rw [hv0, assignedRatFuncAux,
      childrenFinset_eq_empty_of_maxVertexLength_le hG (by omega), Finset.sum_empty, sub_zero]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hvpos.ne'
    rw [hm, assignedRatFuncAux]
    congr 1
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [IsTree.mem_childrenFinset_iff] at hw
    have hlen := hw.vertexLength_eq
    have hle_w := vertexLength_le_maxVertexLength G o w
    have hwm : maxVertexLength G o - G.vertexLength o w = m := by omega
    rw [hwm]

/-- At any childless vertex (in particular, any leaf), `assignedRatFunc hG o β v = X - C (β v)`. -/
theorem assignedRatFunc_of_childrenFinset_eq_empty {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (o : V) {R : Type*} [CommRing R] [IsDomain R] (β : V → R) {v : V}
    (hv : hG.childrenFinset o v = ∅) :
    assignedRatFunc hG o β v = RatFunc.X - RatFunc.C (β v) := by
  rw [assignedRatFunc_eq, hv, Finset.sum_empty, sub_zero]

/-- Adjacency assigned rational function $\mathcal{G}(v, x)$ corresponding to $\beta = 0$. -/
noncomputable def adjAssignedRatFunc {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    (o : V) (R : Type*) [CommRing R] [IsDomain R] (v : V) : RatFunc R :=
  assignedRatFunc hG o (fun _ : V ↦ (0 : R)) v

/-- Definitional expansion of `adjAssignedRatFunc`. -/
theorem adjAssignedRatFunc_def {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (o : V)
    (R : Type*) [CommRing R] [IsDomain R] (v : V) :
    adjAssignedRatFunc hG o R v = assignedRatFunc hG o (fun _ : V ↦ (0 : R)) v := by
  rfl

/-- Recursive identity for `adjAssignedRatFunc`. -/
theorem adjAssignedRatFunc_eq {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (o : V)
    (R : Type*) [CommRing R] [IsDomain R] (v : V) :
    adjAssignedRatFunc hG o R v =
      RatFunc.X - ∑ w ∈ hG.childrenFinset o v, (adjAssignedRatFunc hG o R w)⁻¹ := by
  rw [adjAssignedRatFunc_def, assignedRatFunc_eq]
  simp only [adjAssignedRatFunc_def, map_zero, sub_zero]

/-- At any childless vertex, `adjAssignedRatFunc hG o R v = RatFunc.X`. -/
theorem adjAssignedRatFunc_of_childrenFinset_eq_empty {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (o : V) (R : Type*) [CommRing R] [IsDomain R] {v : V}
    (hv : hG.childrenFinset o v = ∅) :
    adjAssignedRatFunc hG o R v = RatFunc.X := by
  rw [adjAssignedRatFunc_def, assignedRatFunc_of_childrenFinset_eq_empty hG o _ hv,
    map_zero, sub_zero]

/-- Laplacian assigned rational function $\mathcal{H}(v, x)$ corresponding to $\beta(v) = d(v)$.
-/
noncomputable def lapAssignedRatFunc {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    (o : V) (R : Type*) [CommRing R] [IsDomain R] (v : V) : RatFunc R :=
  assignedRatFunc hG o (fun u : V ↦ (G.degree u : R)) v

/-- Definitional expansion of `lapAssignedRatFunc`. -/
theorem lapAssignedRatFunc_def {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (o : V)
    (R : Type*) [CommRing R] [IsDomain R] (v : V) :
    lapAssignedRatFunc hG o R v = assignedRatFunc hG o (fun u : V ↦ (G.degree u : R)) v := by
  rfl

/-- Recursive identity for `lapAssignedRatFunc`. -/
theorem lapAssignedRatFunc_eq {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (o : V)
    (R : Type*) [CommRing R] [IsDomain R] (v : V) :
    lapAssignedRatFunc hG o R v =
      RatFunc.X - RatFunc.C (G.degree v : R) -
        ∑ w ∈ hG.childrenFinset o v, (lapAssignedRatFunc hG o R w)⁻¹ :=
  assignedRatFunc_eq hG o (fun u : V ↦ (G.degree u : R)) v

/-- At any childless vertex, `lapAssignedRatFunc hG o R v = X - C (G.degree v)`. -/
theorem lapAssignedRatFunc_of_childrenFinset_eq_empty {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (o : V) (R : Type*) [CommRing R] [IsDomain R] {v : V}
    (hv : hG.childrenFinset o v = ∅) :
    lapAssignedRatFunc hG o R v = RatFunc.X - RatFunc.C (G.degree v : R) :=
  assignedRatFunc_of_childrenFinset_eq_empty hG o _ hv

end AssignedRatFuncDef

/-! ### 2. Monic Polynomial Quotient Representation -/

section MonicQuotient

variable {V : Type*} [Fintype V]

private lemma exists_monic_quotient_aux {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    (o : V) {R : Type*} [CommRing R] [IsDomain R] (β : V → R) :
    ∀ (k : ℕ) (v : V),
      ∃ p q : R[X],
        p.Monic ∧ q.Monic ∧ p.natDegree = q.natDegree + 1 ∧
          assignedRatFuncAux hG o β k v =
            algebraMap R[X] (RatFunc R) p / algebraMap R[X] (RatFunc R) q
  | 0, v => by
    refine ⟨Polynomial.X - Polynomial.C (β v), 1, Polynomial.monic_X_sub_C (β v),
      Polynomial.monic_one, by simp, ?_⟩
    simp [assignedRatFuncAux, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  | k + 1, v => by
    classical
    choose p q hp hq hdeg heq using fun w : hG.childrenFinset o v ↦
      exists_monic_quotient_aux hG o β k w.1
    let s : Finset V := hG.childrenFinset o v
    let p' : V → R[X] := fun w ↦ if hw : w ∈ s then p ⟨w, hw⟩ else 1
    let q' : V → R[X] := fun w ↦ if hw : w ∈ s then q ⟨w, hw⟩ else 1
    have hp'_monic : ∀ w ∈ s, (p' w).Monic := fun w hw ↦ by
      simp only [p', dite_eq_left hw]; exact hp ⟨w, hw⟩
    have hq'_monic : ∀ w ∈ s, (q' w).Monic := fun w hw ↦ by
      simp only [q', dite_eq_left hw]; exact hq ⟨w, hw⟩
    have hdeg' : ∀ w ∈ s, (p' w).natDegree = (q' w).natDegree + 1 := fun w hw ↦ by
      simp only [p', q', dite_eq_left hw]; exact hdeg ⟨w, hw⟩
    let Q : R[X] := ∏ w ∈ s, p' w
    let P : R[X] :=
      (Polynomial.X - Polynomial.C (β v)) * Q -
        ∑ w ∈ s, q' w * ∏ t ∈ s.erase w, p' t
    have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic s p' hp'_monic
    have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
    have hQ_alg_ne : algebraMap R[X] (RatFunc R) Q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R[X] (RatFunc R))).mpr hQ_ne
    have hQ_deg : Q.natDegree = ∑ w ∈ s, (p' w).natDegree :=
      Polynomial.natDegree_prod_of_monic s p' hp'_monic
    have hlead_monic : ((Polynomial.X - Polynomial.C (β v)) * Q).Monic :=
      (Polynomial.monic_X_sub_C (β v)).mul hQ_monic
    have hlead_deg :
        ((Polynomial.X - Polynomial.C (β v)) * Q).natDegree = Q.natDegree + 1 := by
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (β v)) hQ_ne,
        Polynomial.natDegree_X_sub_C, add_comm]
    have htail_deg :
        (∑ w ∈ s, q' w * ∏ t ∈ s.erase w, p' t).natDegree <
          ((Polynomial.X - Polynomial.C (β v)) * Q).natDegree := by
      rw [hlead_deg]
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le s _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨Nat.zero_lt_succ _, fun w hw ↦ ?_⟩
      have hprod_monic : (∏ t ∈ s.erase w, p' t).Monic :=
        Polynomial.monic_prod_of_monic _ p' fun t ht ↦ hp'_monic t (Finset.mem_of_mem_erase ht)
      have hprod_deg : (∏ t ∈ s.erase w, p' t).natDegree = ∑ t ∈ s.erase w, (p' t).natDegree :=
        Polynomial.natDegree_prod_of_monic _ p' fun t ht ↦ hp'_monic t (Finset.mem_of_mem_erase ht)
      have hmul_le :
          (q' w * ∏ t ∈ s.erase w, p' t).natDegree ≤
            (q' w).natDegree + (∏ t ∈ s.erase w, p' t).natDegree :=
        Polynomial.natDegree_mul_le
      have hsplit : (p' w).natDegree + ∑ t ∈ s.erase w, (p' t).natDegree = Q.natDegree := by
        rw [hQ_deg, Finset.add_sum_erase s (fun t ↦ (p' t).natDegree) hw]
      have hdw := hdeg' w hw
      dsimp only [Function.comp_apply]
      omega
    have hP_monic : P.Monic :=
      hlead_monic.sub_of_left (Polynomial.degree_lt_degree htail_deg)
    have hP_deg : P.natDegree = Q.natDegree + 1 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt htail_deg, hlead_deg]
    refine ⟨P, Q, hP_monic, hQ_monic, hP_deg, ?_⟩
    rw [assignedRatFuncAux, eq_div_iff hQ_alg_ne]
    simp only [P, map_sub, map_mul, map_sum, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rw [sub_mul]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hpw_monic : (p' w).Monic := hp'_monic w hw
    have hpw_ne : algebraMap R[X] (RatFunc R) (p' w) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R[X] (RatFunc R))).mpr hpw_monic.ne_zero
    have heqw :
        assignedRatFuncAux hG o β k w =
          algebraMap R[X] (RatFunc R) (p' w) / algebraMap R[X] (RatFunc R) (q' w) := by
      simp only [p', q', dite_eq_left hw]; exact heq ⟨w, hw⟩
    have hQ_split : Q = p' w * ∏ t ∈ s.erase w, p' t :=
      (Finset.mul_prod_erase s p' hw).symm
    rw [heqw, inv_div, div_mul_eq_mul_div, div_eq_iff hpw_ne, hQ_split, map_mul]
    ring

/-- Every assigned rational function `assignedRatFunc hG o β v` is a quotient of two monic
polynomials `p, q : R[X]` with `p.natDegree = q.natDegree + 1`. -/
theorem exists_monic_quotient_assignedRatFunc {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (o : V) {R : Type*} [CommRing R] [IsDomain R] (β : V → R) (v : V) :
    ∃ p q : R[X],
      p.Monic ∧ q.Monic ∧ p.natDegree = q.natDegree + 1 ∧
        assignedRatFunc hG o β v =
          algebraMap R[X] (RatFunc R) p / algebraMap R[X] (RatFunc R) q :=
  exists_monic_quotient_aux hG o β (maxVertexLength G o - G.vertexLength o v) v

/-- Every assigned rational function `assignedRatFunc hG o β v` is nonzero in `RatFunc R`. -/
theorem assignedRatFunc_ne_zero {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (o : V)
    {R : Type*} [CommRing R] [IsDomain R] (β : V → R) (v : V) :
    assignedRatFunc hG o β v ≠ 0 := by
  obtain ⟨p, q, hp, hq, _, heq⟩ := exists_monic_quotient_assignedRatFunc hG o β v
  have hinj := IsFractionRing.injective R[X] (RatFunc R)
  have hp0 : algebraMap R[X] (RatFunc R) p ≠ 0 := (map_ne_zero_iff _ hinj).mpr hp.ne_zero
  have hq0 : algebraMap R[X] (RatFunc R) q ≠ 0 := (map_ne_zero_iff _ hinj).mpr hq.ne_zero
  rw [heq]
  exact div_ne_zero hp0 hq0

/-- Every assigned rational function `assignedRatFunc hG o β v` is invertible in `RatFunc R`. -/
theorem isUnit_assignedRatFunc {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (o : V)
    {R : Type*} [CommRing R] [IsDomain R] (β : V → R) (v : V) :
    IsUnit (assignedRatFunc hG o β v) :=
  (assignedRatFunc_ne_zero hG o β v).isUnit

end MonicQuotient

/-! ### 3. Level Block Matrices and Schur-Complement Recurrence -/

section LevelBlocks

/-- The generalized adjacency matrix $B_1(G, \beta) = A(G) + \mathrm{diag}(\beta)$. -/
def generalizedTreeMatrix₁ {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (β : V → R) : Matrix V V R :=
  G.adjMatrix R + Matrix.diagonal β

/-- Definitional expansion of `generalizedTreeMatrix₁`. -/
theorem generalizedTreeMatrix₁_def {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {R : Type*} [CommRing R] (β : V → R) :
    generalizedTreeMatrix₁ G β = G.adjMatrix R + Matrix.diagonal β := by
  rfl

/-- The generalized negative-adjacency matrix $B_2(G, \beta) = -A(G) + \mathrm{diag}(\beta)$. -/
def generalizedTreeMatrix₂ {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {R : Type*} [CommRing R] (β : V → R) : Matrix V V R :=
  -G.adjMatrix R + Matrix.diagonal β

/-- Definitional expansion of `generalizedTreeMatrix₂`. -/
theorem generalizedTreeMatrix₂_def {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {R : Type*} [CommRing R] (β : V → R) :
    generalizedTreeMatrix₂ G β = -G.adjMatrix R + Matrix.diagonal β := by
  rfl

/-- Setting $\beta(v) = d(v)$ turns $B_2(G, \beta)$ into the graph Laplacian `G.lapMatrix R`. -/
theorem generalizedTreeMatrix₂_degree_eq_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] :
    generalizedTreeMatrix₂ G (fun v : V ↦ (G.degree v : R)) = G.lapMatrix R := by
  ext u v
  simp only [generalizedTreeMatrix₂, lapMatrix, degMatrix, Matrix.add_apply, Matrix.neg_apply,
    Matrix.sub_apply, Matrix.diagonal_apply]
  by_cases huv : u = v <;> simp [huv, sub_eq_neg_add]

/-- The subtype of vertices at depth `j` from root `o`. -/
abbrev LevelVertex {V : Type*} (G : SimpleGraph V) (o : V) (j : ℕ) :=
  {v : V // G.vertexLength o v = j}

/-- The diagonal matrix $R_j$ over `RatFunc R` whose diagonal entries at depth `j` are the
assigned rational functions `assignedRatFunc hG o β v`. -/
noncomputable def levelDiagRatFunc {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    (o : V) {R : Type*} [CommRing R] [IsDomain R] (β : V → R) (j : ℕ) :
    Matrix (LevelVertex G o j) (LevelVertex G o j) (RatFunc R) :=
  Matrix.diagonal fun v : LevelVertex G o j ↦ assignedRatFunc hG o β v.1

/-- Definitional expansion of `levelDiagRatFunc`. -/
theorem levelDiagRatFunc_def {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    (o : V) {R : Type*} [CommRing R] [IsDomain R] (β : V → R) (j : ℕ) :
    levelDiagRatFunc hG o β j =
      Matrix.diagonal fun v : LevelVertex G o j ↦ assignedRatFunc hG o β v.1 := by
  rfl

/-- The diagonal matrix $C_j$ over `RatFunc R` encoding the weights `β v` at depth `j`. -/
noncomputable def levelWeightDiag {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (o : V) {R : Type*} [CommRing R]
    [IsDomain R] (β : V → R) (j : ℕ) :
    Matrix (LevelVertex G o j) (LevelVertex G o j) (RatFunc R) :=
  Matrix.diagonal fun v : LevelVertex G o j ↦ RatFunc.C (β v.1)

/-- Definitional expansion of `levelWeightDiag`. -/
theorem levelWeightDiag_def {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (o : V) {R : Type*} [CommRing R]
    [IsDomain R] (β : V → R) (j : ℕ) :
    levelWeightDiag G o β j =
      Matrix.diagonal fun v : LevelVertex G o j ↦ RatFunc.C (β v.1) := by
  rfl

/-- The binary parent-child incidence matrix $D_{j+1}$ between level `j + 1` and level `j`. -/
noncomputable def levelChildMatrix {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (o : V) (j : ℕ) (S : Type*) [Zero S] [One S] :
    Matrix (LevelVertex G o (j + 1)) (LevelVertex G o j) S :=
  Matrix.of fun u w ↦ @ite S (hG.IsChild o w.1 u.1) (Classical.propDecidable _) 1 0

/-- Entrywise evaluation of `levelChildMatrix`. -/
@[simp]
theorem levelChildMatrix_apply {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (o : V) (j : ℕ) (S : Type*) [Zero S] [One S]
    [DecidableRel (hG.IsChild o)]
    (u : LevelVertex G o (j + 1)) (w : LevelVertex G o j) :
    levelChildMatrix hG o j S u w = if hG.IsChild o w.1 u.1 then 1 else 0 := by
  simp only [levelChildMatrix, Matrix.of_apply]
  congr

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every level diagonal matrix `levelDiagRatFunc hG o β j` is invertible over `RatFunc R`. -/
theorem isUnit_levelDiagRatFunc {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    (o : V) {R : Type*} [CommRing R] [IsDomain R] (β : V → R) (j : ℕ) :
    IsUnit (levelDiagRatFunc hG o β j) := by
  rw [levelDiagRatFunc, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  exact fun v ↦ isUnit_assignedRatFunc hG o β v.1

private lemma levelChildMatrix_transpose_mul_diag_mul {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (o : V) {R : Type*} [CommRing R] [IsDomain R] (f : V → RatFunc R) (j : ℕ) :
    (levelChildMatrix hG o j (RatFunc R))ᵀ *
        Matrix.diagonal (fun u : LevelVertex G o (j + 1) ↦ f u.1) *
        levelChildMatrix hG o j (RatFunc R) =
      Matrix.diagonal fun w : LevelVertex G o j ↦
        ∑ u ∈ hG.childrenFinset o w.1, f u := by
  classical
  ext w₁ w₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, levelChildMatrix, Matrix.of_apply,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hw : w₁ = w₂
  · subst hw
    simp only [↓reduceIte, ← Finset.sum_filter]
    refine Finset.sum_bij (fun (x : LevelVertex G o (j + 1)) _ ↦ x.1)
      (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ Subtype.ext h) (fun u hu ↦ ?_) (fun x hx ↦ ?_)
    · rw [Finset.mem_filter] at hx
      exact (hG.mem_childrenFinset_iff).mpr hx.2
    · rw [IsTree.mem_childrenFinset_iff] at hu
      have hlen : G.vertexLength o u = j + 1 := hu.vertexLength_eq.trans (by rw [w₁.2])
      exact ⟨⟨u, hlen⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
    · rw [Finset.mem_filter] at hx
      simp [hx.2]
  · simp only [hw, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases h1 : hG.IsChild o w₁.1 x.1
    · have h2 : ¬hG.IsChild o w₂.1 x.1 := fun h2 ↦ hw (Subtype.ext (h1.unique_parent h2))
      simp [h2]
    · simp [h1]

/-- Schur-complement matrix recurrence for `levelDiagRatFunc`:
`R_j = X • 1 - C_j - D_{j+1}ᵀ * R_{j+1}⁻¹ * D_{j+1}`. -/
theorem levelDiagRatFunc_eq {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (o : V)
    {R : Type*} [CommRing R] [IsDomain R] (β : V → R) (j : ℕ) :
    levelDiagRatFunc hG o β j =
      (RatFunc.X : RatFunc R) • (1 : Matrix (LevelVertex G o j) (LevelVertex G o j) (RatFunc R)) -
        levelWeightDiag G o β j -
        (levelChildMatrix hG o j (RatFunc R))ᵀ *
          (levelDiagRatFunc hG o β (j + 1))⁻¹ *
          levelChildMatrix hG o j (RatFunc R) := by
  have hinv :
      (levelDiagRatFunc hG o β (j + 1))⁻¹ =
        Matrix.diagonal fun u : LevelVertex G o (j + 1) ↦ (assignedRatFunc hG o β u.1)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    refine Matrix.ext fun u v ↦ ?_
    by_cases huv : u = v <;>
      simp [levelDiagRatFunc, huv, Matrix.one_apply,
        inv_mul_cancel₀ (assignedRatFunc_ne_zero hG o β _)]
  rw [hinv, levelChildMatrix_transpose_mul_diag_mul hG o (R := R)
    (fun u ↦ (assignedRatFunc hG o β u)⁻¹) j]
  ext w₁ w₂
  by_cases hw : w₁ = w₂
  · subst hw
    simp only [levelDiagRatFunc, levelWeightDiag, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one, Matrix.diagonal_apply]
    exact assignedRatFunc_eq hG o β w₁.1
  · simp [levelDiagRatFunc, levelWeightDiag, hw]

end LevelBlocks

/-! ### 4. Characteristic Polynomials of $B_1(G, \beta)$, $B_2(G, \beta)$, $A(G)$, and $L(G)$ -/

section MainTheoremAndCorollaries

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def truncCharMat {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    (o : V) {R : Type*} [CommRing R] [IsDomain R] (β : V → R) (s : RatFunc R) (m : ℕ) :
    Matrix {v : V // G.vertexLength o v < m} {v : V // G.vertexLength o v < m} (RatFunc R) :=
  Matrix.of fun u w ↦
    if u = w then
      RatFunc.X - RatFunc.C (β u.1) -
        if G.vertexLength o u.1 + 1 = m then
          ∑ c ∈ hG.childrenFinset o u.1, (assignedRatFunc hG o β c)⁻¹
        else 0
    else if G.Adj u.1 w.1 then -s else 0

private noncomputable def topStepChildMat {G : SimpleGraph V} (hG : G.IsTree)
    (o : V) (m : ℕ) (S : Type*) [Zero S] [One S] :
    Matrix (LevelVertex G o m) {v : V // G.vertexLength o v < m} S :=
  Matrix.of fun u w ↦ @ite S (hG.IsChild o w.1 u.1) (Classical.propDecidable _) 1 0

private lemma topStepChildMat_transpose_mul_diag_mul {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (o : V) {R : Type*} [CommRing R] [IsDomain R] (f : V → RatFunc R) (m : ℕ) :
    (topStepChildMat hG o m (RatFunc R))ᵀ *
        Matrix.diagonal (fun u : LevelVertex G o m ↦ f u.1) *
        topStepChildMat hG o m (RatFunc R) =
      Matrix.diagonal fun w : {v : V // G.vertexLength o v < m} ↦
        if G.vertexLength o w.1 + 1 = m then ∑ u ∈ hG.childrenFinset o w.1, f u else 0 := by
  classical
  ext w₁ w₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, topStepChildMat, Matrix.of_apply,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hw : w₁ = w₂
  · subst hw
    simp only [↓reduceIte, ← Finset.sum_filter]
    by_cases hwm : G.vertexLength o w₁.1 + 1 = m
    · rw [ite_eq_left hwm]
      refine Finset.sum_bij (fun (x : LevelVertex G o m) _ ↦ x.1)
        (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ Subtype.ext h) (fun u hu ↦ ?_) (fun x hx ↦ ?_)
      · rw [Finset.mem_filter] at hx
        exact (hG.mem_childrenFinset_iff).mpr hx.2
      · rw [IsTree.mem_childrenFinset_iff] at hu
        have hlen : G.vertexLength o u = m := by
          have h1 := hu.vertexLength_eq; omega
        exact ⟨⟨u, hlen⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
      · rw [Finset.mem_filter] at hx
        simp [hx.2]
    · rw [ite_eq_right hwm]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_filter] at hx
      have h1 := hx.2.vertexLength_eq
      have h2 := x.2
      omega
  · simp only [hw, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases h1 : hG.IsChild o w₁.1 x.1
    · have h2 : ¬hG.IsChild o w₂.1 x.1 := fun h2 ↦ hw (Subtype.ext (h1.unique_parent h2))
      simp [h2]
    · simp [h1]

private lemma det_truncCharMat_eq_prod {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    (o : V) {R : Type*} [CommRing R] [IsDomain R] (β : V → R) (s : RatFunc R) (hs : s ^ 2 = 1) :
    ∀ m : ℕ,
      (truncCharMat hG o β s m).det =
        ∏ v : {v : V // G.vertexLength o v < m}, assignedRatFunc hG o β v.1
  | 0 => by
    have hempty : IsEmpty {v : V // G.vertexLength o v < 0} := ⟨fun v ↦ Nat.not_lt_zero _ v.2⟩
    rw [Matrix.det_isEmpty, Finset.univ_eq_empty, Finset.prod_empty]
  | m + 1 => by
    classical
    let e : {v : V // G.vertexLength o v < m + 1} ≃
        LevelVertex G o m ⊕ {v : V // G.vertexLength o v < m} :=
      { toFun := fun v ↦
          if h : G.vertexLength o v.1 = m then Sum.inl ⟨v.1, h⟩
          else Sum.inr ⟨v.1, by have := v.2; omega⟩
        invFun := fun x ↦ match x with
          | Sum.inl u => ⟨u.1, by omega⟩
          | Sum.inr w => ⟨w.1, by have := w.2; omega⟩
        left_inv := fun v ↦ by
          by_cases h : G.vertexLength o v.1 = m <;> simp [h]
        right_inv := fun x ↦ by
          rcases x with u | w
          · simp [u.2]
          · have hne : G.vertexLength o w.1 ≠ m := by have := w.2; omega
            simp [hne] }
    let Rₘ := levelDiagRatFunc hG o β m
    let D := topStepChildMat hG o m (RatFunc R)
    let B₂₂ : Matrix {v : V // G.vertexLength o v < m} {v : V // G.vertexLength o v < m}
        (RatFunc R) :=
      Matrix.of fun w₁ w₂ ↦
        if w₁ = w₂ then RatFunc.X - RatFunc.C (β w₁.1)
        else if G.Adj w₁.1 w₂.1 then -s else 0
    have hreidx :
        (truncCharMat hG o β s (m + 1)).reindex e e =
          Matrix.fromBlocks Rₘ (-s • D) (-s • Dᵀ) B₂₂ := by
      refine Matrix.ext fun x y ↦ ?_
      rcases x with u₁ | w₁ <;> rcases y with u₂ | w₂
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk,
          truncCharMat, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Rₘ, levelDiagRatFunc,
          Matrix.diagonal_apply]
        by_cases hu : u₁ = u₂
        · subst hu
          simp [u₁.2, assignedRatFunc_eq hG o β u₁.1]
        · have hne : u₁.1 ≠ u₂.1 := fun h ↦ hu (Subtype.ext h)
          have hnadj : ¬G.Adj u₁.1 u₂.1 := by
            intro hadj
            rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with hc | hc
            · have := hc.vertexLength_eq; rw [u₁.2, u₂.2] at this; omega
            · have := hc.vertexLength_eq; rw [u₁.2, u₂.2] at this; omega
          simp [hu, hne, hnadj]
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk,
          truncCharMat, Matrix.of_apply, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply,
          smul_eq_mul, D, topStepChildMat]
        have hne : u₁.1 ≠ w₂.1 := by
          intro h; have h2 := w₂.2; rw [← h, u₁.2] at h2; omega
        have hadj_iff : G.Adj u₁.1 w₂.1 ↔ hG.IsChild o w₂.1 u₁.1 := by
          rw [hG.adj_iff_isChild_or_isChild (o := o)]
          refine ⟨fun h ↦ h.elim (fun hc ↦ ?_) id, Or.inr⟩
          have h1 := hc.vertexLength_eq; have h2 := w₂.2; rw [u₁.2] at h1; omega
        by_cases hadj : G.Adj u₁.1 w₂.1
        · simp [hne, hadj, hadj_iff.mp hadj]
        · have hnch : ¬hG.IsChild o w₂.1 u₁.1 := mt hadj_iff.mpr hadj
          simp [hne, hadj, hnch]
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk,
          truncCharMat, Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply,
          Matrix.transpose_apply, smul_eq_mul, D, topStepChildMat]
        have hne : w₁.1 ≠ u₂.1 := by
          intro h; have h1 := w₁.2; rw [h, u₂.2] at h1; omega
        have hadj_iff : G.Adj w₁.1 u₂.1 ↔ hG.IsChild o w₁.1 u₂.1 := by
          rw [hG.adj_iff_isChild_or_isChild (o := o)]
          refine ⟨fun h ↦ h.elim id (fun hc ↦ ?_), Or.inl⟩
          have h1 := hc.vertexLength_eq; have h2 := w₁.2; rw [u₂.2] at h1; omega
        by_cases hadj : G.Adj w₁.1 u₂.1
        · simp [hne, hadj, hadj_iff.mp hadj]
        · have hnch : ¬hG.IsChild o w₁.1 u₂.1 := mt hadj_iff.mpr hadj
          simp [hne, hadj, hnch]
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk,
          truncCharMat, B₂₂, Matrix.of_apply, Matrix.fromBlocks_apply₂₂]
        by_cases hw : w₁ = w₂
        · subst hw
          have hne_succ : G.vertexLength o w₁.1 + 1 ≠ m + 1 := by have := w₁.2; omega
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne_succ, sub_zero]
        · have hne : w₁.1 ≠ w₂.1 := fun h ↦ hw (Subtype.ext h)
          simp [hw, hne]
    have hunit : IsUnit Rₘ := isUnit_levelDiagRatFunc hG o β m
    cases hunit.nonempty_invertible
    have hinv_eq : ⅟Rₘ = Rₘ⁻¹ := Matrix.invOf_eq_nonsing_inv Rₘ
    have hschur :
        B₂₂ - (-s • Dᵀ) * ⅟Rₘ * (-s • D) = B₂₂ - Dᵀ * Rₘ⁻¹ * D := by
      congr 1
      rw [hinv_eq, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, neg_mul_neg, ← sq, hs, one_smul]
    have hdiag_inv :
        Rₘ⁻¹ =
          Matrix.diagonal fun u : LevelVertex G o m ↦ (assignedRatFunc hG o β u.1)⁻¹ := by
      refine Matrix.inv_eq_left_inv ?_
      refine Matrix.ext fun u v ↦ ?_
      by_cases huv : u = v <;>
        simp [Rₘ, levelDiagRatFunc, huv, Matrix.one_apply,
          inv_mul_cancel₀ (assignedRatFunc_ne_zero hG o β _)]
    have hquad :
        Dᵀ * Rₘ⁻¹ * D =
          Matrix.diagonal fun w : {v : V // G.vertexLength o v < m} ↦
            if G.vertexLength o w.1 + 1 = m then
              ∑ c ∈ hG.childrenFinset o w.1, (assignedRatFunc hG o β c)⁻¹
            else 0 := by
      rw [hdiag_inv]
      exact topStepChildMat_transpose_mul_diag_mul hG o (fun u ↦ (assignedRatFunc hG o β u)⁻¹) m
    have hstep_mat :
        B₂₂ - (-s • Dᵀ) * ⅟Rₘ * (-s • D) = truncCharMat hG o β s m := by
      rw [hschur, hquad]
      refine Matrix.ext fun w₁ w₂ ↦ ?_
      by_cases hw : w₁ = w₂
      · subst hw
        simp only [B₂₂, truncCharMat, Matrix.sub_apply, Matrix.of_apply, ↓reduceIte,
          Matrix.diagonal_apply]
      · simp [B₂₂, truncCharMat, Matrix.sub_apply, Matrix.of_apply, hw]
    have hdet_step :
        (truncCharMat hG o β s (m + 1)).det =
          Rₘ.det * (truncCharMat hG o β s m).det := by
      rw [← Matrix.det_reindex_self e, hreidx, Matrix.det_fromBlocks₁₁, hstep_mat]
    have hdet_Rm : Rₘ.det = ∏ u : LevelVertex G o m, assignedRatFunc hG o β u.1 := by
      simp [Rₘ, levelDiagRatFunc, Matrix.det_diagonal]
    have hprod_split :
        (∏ v : {v : V // G.vertexLength o v < m + 1}, assignedRatFunc hG o β v.1) =
          (∏ u : LevelVertex G o m, assignedRatFunc hG o β u.1) *
            ∏ w : {v : V // G.vertexLength o v < m}, assignedRatFunc hG o β w.1 := by
      rw [← Equiv.prod_comp e.symm (fun v : {v : V // G.vertexLength o v < m + 1} ↦
        assignedRatFunc hG o β v.1), Fintype.prod_sum_type]
      rfl
    rw [hdet_step, hdet_Rm, det_truncCharMat_eq_prod hG o β s hs m, hprod_split]

private lemma charpoly_generalizedTreeMatrix_eq_prod {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (o : V) {R : Type*} [CommRing R] [IsDomain R] (β : V → R) (s : R)
    (hs : s ^ 2 = 1) :
    algebraMap R[X] (RatFunc R) (s • G.adjMatrix R + Matrix.diagonal β).charpoly =
      ∏ v : V, assignedRatFunc hG o β v := by
  let M : Matrix V V R := s • G.adjMatrix R + Matrix.diagonal β
  let m : ℕ := maxVertexLength G o + 1
  let e : V ≃ {v : V // G.vertexLength o v < m} :=
    { toFun := fun v ↦ ⟨v, Nat.lt_succ_of_le (vertexLength_le_maxVertexLength G o v)⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hchar :
      algebraMap R[X] (RatFunc R) M.charpoly =
        ((RatFunc.X : RatFunc R) • (1 : Matrix V V (RatFunc R)) -
          M.map (algebraMap R (RatFunc R))).det := by
    rw [Matrix.charpoly, RingHom.map_det]
    congr 1
    refine Matrix.ext fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv
      simp [Matrix.charmatrix_apply_eq, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    · simp [huv, RatFunc.algebraMap_C]
  have hreindex :
      ((RatFunc.X : RatFunc R) • (1 : Matrix V V (RatFunc R)) -
        M.map (algebraMap R (RatFunc R))).reindex e e =
        truncCharMat hG o β (RatFunc.C s) m := by
    ext u w
    by_cases huw : u = w
    · subst huw
      by_cases hwm : G.vertexLength o u.1 + 1 = m
      · have hemp : hG.childrenFinset o u.1 = ∅ :=
          childrenFinset_eq_empty_of_maxVertexLength_le hG (by dsimp only [m] at hwm; omega)
        simp [e, M, truncCharMat, hwm, hemp, sub_eq_add_neg]
      · simp [e, M, truncCharMat, hwm, sub_eq_add_neg]
    · have hne : u.1 ≠ w.1 := fun h ↦ huw (Subtype.ext h)
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hne, ↓reduceIte, smul_zero,
        Matrix.map_apply, M, Matrix.add_apply, Matrix.diagonal_apply, zero_sub,
        truncCharMat, Matrix.of_apply, huw, adjMatrix_apply]
      split_ifs <;> simp
  have hsalg : (RatFunc.C s) ^ 2 = 1 := by
    rw [← map_pow, hs, map_one]
  dsimp only [M] at hchar hreindex
  rw [hchar, ← Matrix.det_reindex_self e, hreindex,
    det_truncCharMat_eq_prod hG o β (RatFunc.C s) hsalg m, ← Equiv.prod_comp e]
  rfl

/-- **Main theorem**: for any finite rooted tree `(G, hG, o)` and vertex-weight function `β : V → R`
over an integral domain `R`, the characteristic polynomial of
$B_1(G, \beta) = A(G) + \mathrm{diag}(\beta)$ equals the product of the assigned rational
functions $\prod_{v \in V} \mathcal{F}(v, x)$ in `RatFunc R`. -/
theorem charpoly_generalizedTreeMatrix₁_eq_prod {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (o : V) {R : Type*} [CommRing R] [IsDomain R] (β : V → R) :
    algebraMap R[X] (RatFunc R) (generalizedTreeMatrix₁ G β).charpoly =
      ∏ v : V, assignedRatFunc hG o β v := by
  have h1 : generalizedTreeMatrix₁ G β = (1 : R) • G.adjMatrix R + Matrix.diagonal β := by
    simp [generalizedTreeMatrix₁]
  rw [h1]
  exact charpoly_generalizedTreeMatrix_eq_prod hG o β 1 (one_pow 2)

/-- **Main theorem (negative-adjacency counterpart)**: for any finite rooted tree `(G, hG, o)` and
vertex-weight function `β : V → R` over an integral domain `R`, the characteristic polynomial of
$B_2(G, \beta) = -A(G) + \mathrm{diag}(\beta)$ equals $\prod_{v \in V} \mathcal{F}(v, x)$ in
`RatFunc R`. -/
theorem charpoly_generalizedTreeMatrix₂_eq_prod {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (o : V) {R : Type*} [CommRing R] [IsDomain R] (β : V → R) :
    algebraMap R[X] (RatFunc R) (generalizedTreeMatrix₂ G β).charpoly =
      ∏ v : V, assignedRatFunc hG o β v := by
  have h2 : generalizedTreeMatrix₂ G β = (-1 : R) • G.adjMatrix R + Matrix.diagonal β := by
    simp [generalizedTreeMatrix₂]
  rw [h2]
  exact charpoly_generalizedTreeMatrix_eq_prod hG o β (-1) (neg_one_sq)

/-- **Characteristic polynomial equality $\det(xI - B_1(G, \beta)) = \det(xI - B_2(G, \beta))$**:
for any finite tree `G` and vertex-weight function `β : V → R` over an integral domain `R`,
`generalizedTreeMatrix₁ G β` and `generalizedTreeMatrix₂ G β` have equal characteristic polynomials
in `R[X]`. -/
theorem charpoly_generalizedTreeMatrix₁_eq_charpoly_generalizedTreeMatrix₂
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    {R : Type*} [CommRing R] [IsDomain R] (β : V → R) :
    (generalizedTreeMatrix₁ G β).charpoly = (generalizedTreeMatrix₂ G β).charpoly := by
  obtain ⟨o⟩ := hG.connected.nonempty
  refine IsFractionRing.injective R[X] (RatFunc R) ?_
  exact (charpoly_generalizedTreeMatrix₁_eq_prod hG o β).trans
    (charpoly_generalizedTreeMatrix₂_eq_prod hG o β).symm

/-- **Adjacency characteristic polynomial corollary**: for any finite rooted tree `(G, hG, o)` over
an integral domain `R`, `(G.adjMatrix R).charpoly` equals `∏ v : V, adjAssignedRatFunc hG o R v`
in `RatFunc R`. -/
theorem charpoly_adjMatrix_eq_prod_adjAssignedRatFunc {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (o : V) (R : Type*) [CommRing R] [IsDomain R] :
    algebraMap R[X] (RatFunc R) (G.adjMatrix R).charpoly =
      ∏ v : V, adjAssignedRatFunc hG o R v := by
  have hadj : G.adjMatrix R = generalizedTreeMatrix₁ G (fun _ : V ↦ (0 : R)) := by
    ext u v
    simp [generalizedTreeMatrix₁]
  rw [hadj]
  exact charpoly_generalizedTreeMatrix₁_eq_prod hG o (fun _ : V ↦ (0 : R))

/-- **Laplacian characteristic polynomial corollary**: for any finite rooted tree `(G, hG, o)` over
an integral domain `R`, `(G.lapMatrix R).charpoly` equals `∏ v : V, lapAssignedRatFunc hG o R v`
in `RatFunc R`. -/
theorem charpoly_lapMatrix_eq_prod_lapAssignedRatFunc {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (o : V) (R : Type*) [CommRing R] [IsDomain R] :
    algebraMap R[X] (RatFunc R) (G.lapMatrix R).charpoly =
      ∏ v : V, lapAssignedRatFunc hG o R v := by
  rw [← generalizedTreeMatrix₂_degree_eq_lapMatrix G R]
  exact charpoly_generalizedTreeMatrix₂_eq_prod hG o (R := R) (fun u : V ↦ (G.degree u : R))

end MainTheoremAndCorollaries

end Papers.arxiv_2203_00090
