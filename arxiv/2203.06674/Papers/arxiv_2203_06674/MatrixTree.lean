module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yanhui Wang and Dazhi Meng, "Quasi-semilattices on networks", arXiv:2203.06674 (v1),
https://arxiv.org/abs/2203.06674. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import Papers.arxiv_2203_06674.Order

/-!
# Spanning-Tree Equivalence and Kirchhoff's Matrix-Tree Formula on Tensor Chains

Formalization of Section 4 (Laplace matrix and Matrix-Tree formula, lines 458–466)
of Yanhui Wang and Dazhi Meng, *Quasi-semilattices on networks* (`arXiv:2203.06674v1`).

Within each non-empty $\delta$-class (tensor chains sharing a non-empty tensor set `P`), local
minimum elements correspond bijectively to spanning trees of `Γ.chainGraph.induce P`
(`localMinEquivSpanningTree`). For finite `P`, Kirchhoff's Matrix-Tree Theorem identifies the
number of local minimum elements in the $\delta$-class of `P` with any principal cofactor
`(\det A_0)` of the Laplacian matrix `laplaceMatrix Γ P` of `Γ.chainGraph.induce P`.

## Main declarations

* `Papers.arxiv_2203_06674.localMinEquivSpanningTree`: bijection between local minimum
  elements in a non-empty $\delta$-class and `(Γ.chainGraph.induce P).SpanningTree`.
* `Papers.arxiv_2203_06674.laplaceMatrix`,
  `Papers.arxiv_2203_06674.card_localMin_eq_det_laplaceMatrix`,
  `Papers.arxiv_2203_06674.card_localMin_eq_det_submatrix_laplaceMatrix`,
  `Papers.arxiv_2203_06674.card_localMin_eq_det_succAbove_laplaceMatrix`: Laplacian matrix of
  a $\delta$-class and Kirchhoff's Matrix-Tree counting formula.
* `Papers.arxiv_2203_06674.starChain_isLocalMin`,
  `Papers.arxiv_2203_06674.starChain_isLocalMax`,
  `Papers.arxiv_2203_06674.eq_starChain_of_tensorSet_eq`,
  `Papers.arxiv_2203_06674.det_laplaceMatrix_starChain`,
  `Papers.arxiv_2203_06674.card_localMin_starChain`,
  `Papers.arxiv_2203_06674.triangleNetwork`, `Papers.arxiv_2203_06674.triangleTopChain`,
  `Papers.arxiv_2203_06674.not_isLocalMin_triangleTopChain`,
  `Papers.arxiv_2203_06674.det_laplaceMatrix_triangleNetwork`,
  `Papers.arxiv_2203_06674.card_localMin_triangleNetwork`: verified concrete computations on
  the four-tensor star chain (`1` spanning tree) and the triangle network $K_3$ (`3` spanning
  trees).

## Source correspondence

* `main.tex` (`arXiv:2203.06674v1`), Section 4:
  * Laplace matrix and Matrix-Tree formula (lines 458–466): `localMinEquivSpanningTree`,
    `laplaceMatrix`, `laplaceMatrix_apply_same`, `laplaceMatrix_apply_of_ne`,
    `card_localMin_eq_det_laplaceMatrix`, `card_localMin_eq_det_submatrix_laplaceMatrix`,
    `card_localMin_eq_det_succAbove_laplaceMatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_06674

universe u v

/-! ### Section 4E: Spanning-Tree Equivalence and Kirchhoff's Matrix-Tree Formula -/

section MatrixTree

variable {V : Type u} {T : Type v}

/-- Explicit bijection between the local minimum elements in the $\delta$-class of a non-empty
tensor set `P` and the spanning trees of `Γ.chainGraph.induce P`. -/
@[expose] def localMinEquivSpanningTree (Γ : GeneralNetwork V T) {P : Set T} (hP : P.Nonempty) :
    {l' : NetworkChain Γ // l'.tensorSet = P ∧ IsLocalMin Γ l'} ≃
      (Γ.chainGraph.induce P).SpanningTree where
  toFun x :=
    match hx : x.1 with
    | .empty => False.elim (by
        obtain ⟨t, ht⟩ := hP
        have h : x.1.tensorSet = P := x.2.1
        rw [hx, NetworkChain.tensorSet_empty] at h
        rw [← h] at ht
        exact ht)
    | .ofSubgraph H' h' =>
      { toSimpleGraph :=
          { Adj u v := H'.Adj u.1 v.1
            symm.symm _ _ h := h.symm
            loopless.irrefl _ h := H'.loopless.irrefl _ h }
        le := fun _ _ huv ↦ H'.adj_sub huv
        isTree := by
          have hv : H'.verts = P := by simpa [hx] using x.2.1
          have htree : H'.coe.IsTree := (isLocalMin_iff_isTree h').mp (hx ▸ x.2.2)
          let iso :
              ({ Adj u v := H'.Adj u.1 v.1
                 symm.symm _ _ h := h.symm
                 loopless.irrefl _ h := H'.loopless.irrefl _ h } : SimpleGraph P) ≃g H'.coe :=
            { toFun := fun u ↦ ⟨u.1, hv ▸ u.2⟩
              invFun := fun u ↦ ⟨u.1, hv.symm ▸ u.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_rel_iff' := Iff.rfl }
          exact iso.symm.isTree_iff.mp htree }
  invFun T' :=
    let H' : Γ.chainGraph.Subgraph :=
      { verts := P
        Adj u v := ∃ hu : u ∈ P, ∃ hv : v ∈ P, T'.toSimpleGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩
        adj_sub := fun ⟨_, _, h⟩ ↦ T'.le h
        edge_vert := fun ⟨hu, _, _⟩ ↦ hu
        symm.symm _ _ := fun ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩ }
    let iso : H'.coe ≃g T'.toSimpleGraph :=
      { toFun := fun u ↦ u
        invFun := fun u ↦ u
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := ⟨fun h ↦ ⟨_, _, h⟩, fun ⟨_, _, h⟩ ↦ h⟩ }
    have hconn : H'.Connected := ⟨iso.symm.connected_iff.mp T'.isTree.connected⟩
    ⟨.ofSubgraph H' hconn, rfl,
      (isLocalMin_iff_isTree hconn).mpr (iso.symm.isTree_iff.mp T'.isTree)⟩
  left_inv x := by
    rcases x with ⟨l', hl'P, hl'min⟩
    cases l' with
    | empty =>
      obtain ⟨t, ht⟩ := hP
      rw [NetworkChain.tensorSet_empty] at hl'P
      exact False.elim (hl'P ▸ ht : t ∈ (∅ : Set T))
    | ofSubgraph H' h' =>
      refine Subtype.ext (NetworkChain.ext hl'P.symm ?_)
      ext e
      induction e using Sym2.ind with | h a b =>
      simp only [NetworkChain.twoChainSet_ofSubgraph, SimpleGraph.Subgraph.mem_edgeSet]
      exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hl'P ▸ H'.edge_vert h, hl'P ▸ H'.edge_vert h.symm, h⟩⟩
  right_inv T' := by
    refine SimpleGraph.SpanningTree.ext ?_
    ext u v
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨u.2, v.2, h⟩⟩

@[simp]
theorem localMinEquivSpanningTree_apply_adj (Γ : GeneralNetwork V T) {P : Set T} (hP : P.Nonempty)
    (x : {l' : NetworkChain Γ // l'.tensorSet = P ∧ IsLocalMin Γ l'}) (u v : P) :
    (localMinEquivSpanningTree Γ hP x).toSimpleGraph.Adj u v ↔
      s(u.1, v.1) ∈ x.1.twoChainSet := by
  rcases x with ⟨l', hl'P, hl'min⟩
  cases l' with
  | empty =>
    obtain ⟨t, ht⟩ := hP
    rw [NetworkChain.tensorSet_empty] at hl'P
    exact False.elim (hl'P ▸ ht : t ∈ (∅ : Set T))
  | ofSubgraph H' h' =>
    rfl

@[simp]
theorem localMinEquivSpanningTree_symm_apply_tensorSet (Γ : GeneralNetwork V T) {P : Set T}
    (hP : P.Nonempty) (T' : (Γ.chainGraph.induce P).SpanningTree) :
    ((localMinEquivSpanningTree Γ hP).symm T').1.tensorSet = P :=
  rfl

@[simp]
theorem localMinEquivSpanningTree_symm_apply_mem_twoChainSet (Γ : GeneralNetwork V T) {P : Set T}
    (hP : P.Nonempty) (T' : (Γ.chainGraph.induce P).SpanningTree) (a b : T) :
    s(a, b) ∈ ((localMinEquivSpanningTree Γ hP).symm T').1.twoChainSet ↔
      ∃ ha : a ∈ P, ∃ hb : b ∈ P, T'.toSimpleGraph.Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
  Iff.rfl

/-- The combinatorial Laplace matrix of the induced $2$-chain graph on a finite tensor set `P`:
diagonal entries equal vertex degrees in `Γ.chainGraph.induce P` and off-diagonal entries equal
`-1` on non-empty $2$-chains and `0` otherwise. -/
@[expose] noncomputable def laplaceMatrix (Γ : GeneralNetwork V T) (P : Set T) [Fintype P]
    [DecidableEq P] : Matrix P P ℤ :=
  SimpleGraph.weightedLapMatrix (Γ.chainGraph.induce P) (fun _ _ ↦ 1)

/-- Definitional expansion of `laplaceMatrix`. -/
theorem laplaceMatrix_def (Γ : GeneralNetwork V T) (P : Set T) [Fintype P] [DecidableEq P] :
    laplaceMatrix Γ P = SimpleGraph.weightedLapMatrix (Γ.chainGraph.induce P) (fun _ _ ↦ 1) :=
  rfl

/-- Diagonal entry of `laplaceMatrix Γ P` equals the degree of `i` in `Γ.chainGraph.induce P`. -/
@[simp]
theorem laplaceMatrix_apply_same (Γ : GeneralNetwork V T) (P : Set T) [Fintype P] [DecidableEq P]
    [DecidableRel (Γ.chainGraph.induce P).Adj] (i : P) :
    laplaceMatrix Γ P i i = ((Γ.chainGraph.induce P).degree i : ℤ) := by
  rw [laplaceMatrix_def, SimpleGraph.weightedLapMatrix_apply_same,
    ← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_subtype]
  have hsum : (∑ k : P, if (Γ.chainGraph.induce P).Adj k i then (1 : ℤ) else 0) =
      ∑ k ∈ Finset.univ.filter (fun k ↦ (Γ.chainGraph.induce P).Adj i k), (1 : ℤ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h1 : (Γ.chainGraph.induce P).Adj k i
    · have h2 : (Γ.chainGraph.induce P).Adj i k := h1.symm
      simp only [h1, h2, ↓reduceIte]
    · have h2 : ¬ (Γ.chainGraph.induce P).Adj i k := fun h ↦ h1 h.symm
      simp only [h1, h2, ↓reduceIte]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- Diagonal entry of `laplaceMatrix Γ P` expressed via `Set.ncard` without decidable adjacency. -/
theorem laplaceMatrix_apply_same_ncard (Γ : GeneralNetwork V T) (P : Set T) [Fintype P]
    [DecidableEq P] (i : P) :
    laplaceMatrix Γ P i i = (((Γ.chainGraph.induce P).neighborSet i).ncard : ℤ) := by
  classical
  rw [laplaceMatrix_apply_same, ← SimpleGraph.card_neighborSet_eq_degree,
    ← Set.toFinset_card, ← Set.ncard_coe_finset, Set.coe_toFinset]

/-- Off-diagonal entry of `laplaceMatrix Γ P` is `-1` when `i` and `j` form a $2$-chain and `0`
otherwise. -/
theorem laplaceMatrix_apply_of_ne (Γ : GeneralNetwork V T) (P : Set T) [Fintype P] [DecidableEq P]
    [DecidableRel (Γ.chainGraph.induce P).Adj] {i j : P} (hij : i ≠ j) :
    laplaceMatrix Γ P i j = if (Γ.chainGraph.induce P).Adj i j then -1 else 0 :=
  SimpleGraph.weightedLapMatrix_apply_of_ne _ _ hij

/-- Off-diagonal entry of `laplaceMatrix Γ P` in terms of `chainAdd`: `-1` if `i ≠ j` and
`Γ.chainAdd (some i.1) (some j.1) ≠ .empty`, and `0` otherwise. -/
theorem laplaceMatrix_apply_of_ne_chainAdd (Γ : GeneralNetwork V T) (P : Set T) [Fintype P]
    [DecidableEq P] {i j : P} (hij : i ≠ j) :
    laplaceMatrix Γ P i j =
      @ite ℤ (Γ.chainAdd (some i.1) (some j.1) ≠ .empty) (Classical.propDecidable _) (-1) 0 := by
  have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
  by_cases hadj : Γ.chainGraph.Adj i.1 j.1
  · have hadd : Γ.chainAdd (some i.1) (some j.1) ≠ .empty := by
      rw [Γ.chainAdd_of_adj hadj]
      exact NetworkChain.ofTwoChain_ne_empty hadj
    have h1 : (Γ.chainGraph.induce P).Adj i j := hadj
    rw [laplaceMatrix_def, SimpleGraph.weightedLapMatrix_apply_of_adj _ _ h1]
    simp [hadd]
  · have hadd : Γ.chainAdd (some i.1) (some j.1) = .empty :=
      Γ.chainAdd_of_not_adj hne hadj
    have h1 : ¬ (Γ.chainGraph.induce P).Adj i j := hadj
    rw [laplaceMatrix_def, SimpleGraph.weightedLapMatrix_apply_of_not_adj _ _ hij h1]
    simp [hadd]

/-- Off-diagonal entry of `laplaceMatrix Γ P` at an adjacent pair equals `-1`. -/
theorem laplaceMatrix_apply_of_adj (Γ : GeneralNetwork V T) (P : Set T) [Fintype P] [DecidableEq P]
    {i j : P} (h : (Γ.chainGraph.induce P).Adj i j) : laplaceMatrix Γ P i j = -1 :=
  SimpleGraph.weightedLapMatrix_apply_of_adj _ _ h

/-- Off-diagonal entry of `laplaceMatrix Γ P` at a distinct non-adjacent pair equals `0`. -/
theorem laplaceMatrix_apply_of_not_adj (Γ : GeneralNetwork V T) (P : Set T) [Fintype P]
    [DecidableEq P] {i j : P} (hij : i ≠ j) (h : ¬ (Γ.chainGraph.induce P).Adj i j) :
    laplaceMatrix Γ P i j = 0 :=
  SimpleGraph.weightedLapMatrix_apply_of_not_adj _ _ hij h

/-- Diagonal entry of `(laplaceMatrix Γ P).submatrix e e` under a numbering `e : Fin k ≃ P`. -/
theorem laplaceMatrix_submatrix_apply_same (Γ : GeneralNetwork V T) (P : Set T) [Fintype P]
    [DecidableEq P] [DecidableRel (Γ.chainGraph.induce P).Adj] {k : ℕ} (e : Fin k ≃ P)
    (i : Fin k) :
    ((laplaceMatrix Γ P).submatrix e e) i i = ((Γ.chainGraph.induce P).degree (e i) : ℤ) := by
  rw [Matrix.submatrix_apply, laplaceMatrix_apply_same]

/-- Off-diagonal entry of `(laplaceMatrix Γ P).submatrix e e` under `e : Fin k ≃ P`. -/
theorem laplaceMatrix_submatrix_apply_of_ne (Γ : GeneralNetwork V T) (P : Set T) [Fintype P]
    [DecidableEq P] [DecidableRel (Γ.chainGraph.induce P).Adj] {k : ℕ} (e : Fin k ≃ P)
    {i j : Fin k} (hij : i ≠ j) :
    ((laplaceMatrix Γ P).submatrix e e) i j =
      if (Γ.chainGraph.induce P).Adj (e i) (e j) then -1 else 0 := by
  rw [Matrix.submatrix_apply, laplaceMatrix_apply_of_ne Γ P (e.injective.ne hij)]

private theorem adjugate_laplaceMatrix_eq_card_localMin (Γ : GeneralNetwork V T) {P : Set T}
    (hP : P.Nonempty) [Fintype P] [DecidableEq P] (x y : P) :
    (laplaceMatrix Γ P).adjugate x y =
      (Nat.card {l' : NetworkChain Γ // l'.tensorSet = P ∧ IsLocalMin Γ l'} : ℤ) := by
  rw [laplaceMatrix_def,
    SimpleGraph.adjugate_weightedLapMatrix_eq_sum_spanningTree (Γ.chainGraph.induce P)
      (fun _ _ ↦ rfl) x y]
  have hprod : ∀ F : (Γ.chainGraph.induce P).SpanningTree,
      (∏ e ∈ F.toSimpleGraph.edgeFinsetClassical, SimpleGraph.sym2Weight (fun _ _ ↦ (1 : ℤ)) e) =
        1 := by
    intro F
    exact Finset.prod_eq_one fun e _ ↦ SimpleGraph.sym2Weight_def _ e
  simp_rw [hprod, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  congr 1
  rw [Nat.card_congr (localMinEquivSpanningTree Γ hP), Nat.card_eq_fintype_card]

/-- **Kirchhoff's Matrix-Tree Formula**: for a finite non-empty tensor set `P` with a linear order,
the number of local minimum elements in the $\delta$-class of `P` equals the principal minor of
`laplaceMatrix Γ P` obtained by deleting row and column `i`. -/
theorem card_localMin_eq_det_laplaceMatrix (Γ : GeneralNetwork V T) {P : Set T} (hP : P.Nonempty)
    [Fintype P] [LinearOrder P] (i : P) :
    (Nat.card {l' : NetworkChain Γ // l'.tensorSet = P ∧ IsLocalMin Γ l'} : ℤ) =
      ((laplaceMatrix Γ P).submatrix
        (SimpleGraph.eraseOrderEmb i) (SimpleGraph.eraseOrderEmb i)).det := by
  rw [SimpleGraph.det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
    adjugate_laplaceMatrix_eq_card_localMin Γ hP i i]

/-- **Kirchhoff's Matrix-Tree Formula (`Fin k ≃ P` indexed form)**: under any enumeration
`e : Fin k ≃ P` (`P = {t₁, ..., t_k}`), the number of local minimum elements in the $\delta$-class
of `P` equals the determinant of the `(k - 1) × (k - 1)` minor obtained by removing row `i` and
column `i` from `(laplaceMatrix Γ P).submatrix e e`. -/
theorem card_localMin_eq_det_submatrix_laplaceMatrix (Γ : GeneralNetwork V T) {P : Set T}
    (hP : P.Nonempty) [Fintype P] [DecidableEq P] {k : ℕ} (e : Fin k ≃ P) (i : Fin k) :
    (Nat.card {l' : NetworkChain Γ // l'.tensorSet = P ∧ IsLocalMin Γ l'} : ℤ) =
      (((laplaceMatrix Γ P).submatrix e e).submatrix
        (SimpleGraph.eraseOrderEmb i) (SimpleGraph.eraseOrderEmb i)).det := by
  rw [SimpleGraph.det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
    Matrix.adjugate_submatrix_equiv_self e (laplaceMatrix Γ P), Matrix.submatrix_apply,
    adjugate_laplaceMatrix_eq_card_localMin Γ hP (e i) (e i)]

/-- **Kirchhoff's Matrix-Tree Formula (`Fin.succAbove` form)**: for `e : Fin (k + 1) ≃ P` and
`i : Fin (k + 1)`, the number of local minimum elements in the $\delta$-class of `P` equals the
determinant of `((laplaceMatrix Γ P).submatrix e e).submatrix i.succAbove i.succAbove`. -/
theorem card_localMin_eq_det_succAbove_laplaceMatrix (Γ : GeneralNetwork V T) {P : Set T}
    (hP : P.Nonempty) [Fintype P] [DecidableEq P] {k : ℕ} (e : Fin (k + 1) ≃ P)
    (i : Fin (k + 1)) :
    (Nat.card {l' : NetworkChain Γ // l'.tensorSet = P ∧ IsLocalMin Γ l'} : ℤ) =
      (((laplaceMatrix Γ P).submatrix e e).submatrix i.succAbove i.succAbove).det := by
  let A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := (laplaceMatrix Γ P).submatrix e e
  have hlap : A.adjugate i i =
      (-1 : ℤ) ^ (i.val + i.val) * (A.submatrix i.succAbove i.succAbove).det := by
    rw [Matrix.adjugate_apply, Matrix.det_succ_row _ i, Finset.sum_eq_single i]
    · rw [Matrix.updateRow_self, Pi.single_eq_same, mul_one]
      congr 2
      ext r c
      exact congrFun (Matrix.updateRow_ne (Fin.succAbove_ne i r)) (i.succAbove c)
    · intro j _ hj
      rw [Matrix.updateRow_self, Pi.single_eq_of_ne hj, mul_zero, zero_mul]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  have hsign : (-1 : ℤ) ^ (i.val + i.val) = 1 := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  have hdet : (A.submatrix i.succAbove i.succAbove).det = A.adjugate i i := by
    rw [hlap, hsign, one_mul]
  rw [show (((laplaceMatrix Γ P).submatrix e e).submatrix i.succAbove i.succAbove).det =
      (A.submatrix i.succAbove i.succAbove).det from rfl, hdet,
    Matrix.adjugate_submatrix_equiv_self e (laplaceMatrix Γ P), Matrix.submatrix_apply,
    adjugate_laplaceMatrix_eq_card_localMin Γ hP (e i) (e i)]

end MatrixTree

/-! ### Section 4F: Concrete Verified Examples -/

section ConcreteExamples

private theorem starChain_tensorSet : starChain.tensorSet = Set.univ :=
  starSubgraph_verts

private theorem starChain_twoChainSet : starChain.twoChainSet = starTwoChainSet :=
  starNetwork.twoChainSet_reduceSet starTwoChainSet starTwoChainSet_subset_edgeSet
    starSubgraph_connected

private theorem starSubgraph_edgeSet : starSubgraph.edgeSet = starTwoChainSet :=
  starChain_twoChainSet

private theorem starNetwork_chainGraph_adj_iff (a b : Fin 4) :
    starNetwork.chainGraph.Adj a b ↔ s(a, b) = s(0, 1) ∨ s(a, b) = s(1, 2) ∨ s(a, b) = s(1, 3) := by
  rw [← SimpleGraph.mem_edgeSet, starNetwork_chainGraph_edgeSet]
  rfl

private instance instDecidableRelStarNetworkChainGraphAdj :
    DecidableRel starNetwork.chainGraph.Adj :=
  fun a b ↦ decidable_of_iff _ (starNetwork_chainGraph_adj_iff a b).symm

private theorem card_starTwoChainSet : starTwoChainSet.ncard = 3 := by
  change ({s((0 : Fin 4), 1), s(1, 2), s(1, 3)} : Set (Sym2 (Fin 4))).ncard = 3
  rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
    Set.ncard_singleton]

/-- In the four-tensor star chain, `starChain` is itself a local minimum element (a spanning tree)
of its $\delta$-class. -/
theorem starChain_isLocalMin : IsLocalMin starNetwork starChain := by
  change IsLocalMin starNetwork (NetworkChain.ofSubgraph starSubgraph starSubgraph_connected)
  rw [isLocalMin_iff_isTree starSubgraph_connected]
  have hfin : Finite starSubgraph.verts := Fintype.finite instFintypeStarSubgraphVerts
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨starSubgraph_connected.coe, ?_⟩
  have himg : Sym2.map (Subtype.val : starSubgraph.verts → Fin 4) '' starSubgraph.coe.edgeSet =
      starSubgraph.edgeSet := SimpleGraph.Subgraph.image_coe_edgeSet_coe starSubgraph
  have hinj : Function.Injective (Sym2.map (Subtype.val : starSubgraph.verts → Fin 4)) :=
    Sym2.map.injective Subtype.val_injective
  have hedges : Nat.card starSubgraph.coe.edgeSet = 3 := by
    have hncard : starSubgraph.coe.edgeSet.ncard = 3 := by
      rw [← Set.ncard_image_of_injective starSubgraph.coe.edgeSet hinj, himg,
        starSubgraph_edgeSet, card_starTwoChainSet]
    rwa [Set.ncard_def] at hncard
  have hverts : Nat.card starSubgraph.verts = 4 := by
    rw [starSubgraph_verts, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  rw [hedges, hverts]

/-- `starChain` is also the unique local maximum element of its $\delta$-class. -/
theorem starChain_isLocalMax : IsLocalMax starNetwork starChain := by
  change IsLocalMax starNetwork (NetworkChain.ofSubgraph starSubgraph starSubgraph_connected)
  rw [isLocalMax_ofSubgraph_iff starSubgraph_connected]
  ext u v
  · simp [starSubgraph_verts]
  · simp only [SimpleGraph.Subgraph.induce_adj, starSubgraph_verts, Set.mem_univ,
      SimpleGraph.Subgraph.top_adj, true_and]
    rw [← SimpleGraph.Subgraph.mem_edgeSet, starSubgraph_edgeSet,
      ← starNetwork_chainGraph_edgeSet, SimpleGraph.mem_edgeSet]

/-- `starChain` is the unique tensor chain in its $\delta$-class. -/
theorem eq_starChain_of_tensorSet_eq {l' : NetworkChain starNetwork}
    (h : l'.tensorSet = starChain.tensorSet) : l' = starChain :=
  starChain_isLocalMin l' h (starChain_isLocalMax l' h)

/-- Any `i : Fin 4` minor of the Laplacian matrix of `starNetwork` on `Set.univ` has determinant
`1`. -/
theorem det_laplaceMatrix_starChain (i : Fin 4) :
    (((laplaceMatrix starNetwork Set.univ).submatrix
      (Equiv.Set.univ (Fin 4)).symm (Equiv.Set.univ (Fin 4)).symm).submatrix
      i.succAbove i.succAbove).det = 1 := by
  let e : Fin 4 ≃ (Set.univ : Set (Fin 4)) := (Equiv.Set.univ (Fin 4)).symm
  have hdeg : ∀ k : Fin 4,
      (starNetwork.chainGraph.induce Set.univ).degree (e k) = if k = 1 then 3 else 1 := fun k ↦ by
    rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_subtype]
    have heq : (Finset.univ.filter fun w : (Set.univ : Set (Fin 4)) ↦
        (starNetwork.chainGraph.induce Set.univ).Adj (e k) w) =
        (Finset.univ.filter fun j : Fin 4 ↦ starNetwork.chainGraph.Adj k j).image e := by
      ext ⟨w, hw⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        SimpleGraph.induce_adj, e, Equiv.Set.univ_symm_apply]
      refine ⟨fun h ↦ ⟨w, h, rfl⟩, fun ⟨a, ha, hae⟩ ↦ ?_⟩
      have haw : a = w := congrArg Subtype.val hae
      exact haw ▸ ha
    have hcard : (Finset.univ.filter fun w : (Set.univ : Set (Fin 4)) ↦
        w ∈ (starNetwork.chainGraph.induce Set.univ).neighborSet (e k)).card =
        if k = 1 then 3 else 1 := by
      change (Finset.univ.filter fun w : (Set.univ : Set (Fin 4)) ↦
        (starNetwork.chainGraph.induce Set.univ).Adj (e k) w).card = _
      rw [heq, Finset.card_image_of_injective _ e.injective]
      fin_cases k <;> decide
    exact hcard
  have hL : ∀ u v : (Set.univ : Set (Fin 4)),
      laplaceMatrix starNetwork Set.univ u v =
        if u.1 = v.1 then (if u.1 = 1 then 3 else 1)
        else if starNetwork.chainGraph.Adj u.1 v.1 then -1 else 0 := fun u v ↦ by
    by_cases huv : u = v
    · subst huv
      rw [laplaceMatrix_apply_same]
      have hu : u = e u.1 := by ext; rfl
      rw [hu, hdeg u.1]
      simp [e]
    · have hvne : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
      by_cases h : starNetwork.chainGraph.Adj u.1 v.1
      · have h1 : (starNetwork.chainGraph.induce Set.univ).Adj u v := h
        rw [laplaceMatrix_apply_of_adj starNetwork Set.univ h1]
        simp only [hvne, ↓reduceIte]
        exact (ite_eq_left_iff.mpr fun hn ↦ absurd h hn).symm
      · have h1 : ¬ (starNetwork.chainGraph.induce Set.univ).Adj u v := h
        rw [laplaceMatrix_apply_of_not_adj starNetwork Set.univ huv h1]
        simp only [hvne, ↓reduceIte]
        exact (ite_eq_right_iff.mpr fun hn ↦ absurd hn h).symm
  fin_cases i <;>
    · rw [Matrix.det_fin_three]
      simp only [Matrix.submatrix_apply, Equiv.Set.univ_symm_apply, Fin.succAbove, hL]
      decide

/-- The $\delta$-class of `starChain` contains a unique local minimum element (`Nat.card = 1`),
confirming Kirchhoff's Matrix-Tree formula with $\det A_0 = 1$. -/
theorem card_localMin_starChain :
    Nat.card {l' : NetworkChain starNetwork //
      l'.tensorSet = starChain.tensorSet ∧ IsLocalMin starNetwork l'} = 1 := by
  rw [starChain_tensorSet]
  have hdet := card_localMin_eq_det_succAbove_laplaceMatrix starNetwork
    ⟨0, Set.mem_univ 0⟩ (Equiv.Set.univ (Fin 4)).symm (1 : Fin 4)
  rw [det_laplaceMatrix_starChain (1 : Fin 4)] at hdet
  exact Int.ofNat.inj hdet

/-- Three-tensor triangle network $K_3$ on vertex type `Fin 3` and tensor type `Fin 3`, with
`cov 0 = {0, 1}`, `cov 1 = {1, 2}`, `cov 2 = {2, 0}` and empty contravariant sets. -/
def triangleNetwork : GeneralNetwork (Fin 3) (Fin 3) where
  cov t := {t, t + 1}
  contra _ := ∅
  cov_nonempty t := ⟨t, by simp⟩

/-- Every pair of distinct tensors in `triangleNetwork` shares a vertex, so its $2$-chain graph is
the complete graph `⊤` on `Fin 3`. -/
theorem triangleNetwork_chainGraph_eq_top : triangleNetwork.chainGraph = ⊤ := by
  ext a b
  rw [GeneralNetwork.chainGraph_adj_iff_exists_mem, SimpleGraph.top_adj]
  constructor
  · exact And.left
  · intro hne
    refine ⟨hne, ?_⟩
    fin_cases a <;> fin_cases b
    · exact absurd rfl hne
    · exact ⟨1, by simp [triangleNetwork], by simp [triangleNetwork]⟩
    · exact ⟨0, by simp [triangleNetwork], by simp [triangleNetwork]⟩
    · exact ⟨1, by simp [triangleNetwork], by simp [triangleNetwork]⟩
    · exact absurd rfl hne
    · exact ⟨2, by simp [triangleNetwork], by simp [triangleNetwork]⟩
    · exact ⟨0, by simp [triangleNetwork], by simp [triangleNetwork]⟩
    · exact ⟨2, by simp [triangleNetwork], by simp [triangleNetwork]⟩
    · exact absurd rfl hne

private instance instDecidableRelTriangleNetworkChainGraphAdj :
    DecidableRel triangleNetwork.chainGraph.Adj :=
  fun a b ↦ decidable_of_iff (a ≠ b)
    (by rw [triangleNetwork_chainGraph_eq_top, SimpleGraph.top_adj])

/-- The subgraph of `triangleNetwork.chainGraph` induced on all tensors is connected. -/
theorem triangleInduceUniv_connected :
    ((⊤ : triangleNetwork.chainGraph.Subgraph).induce (Set.univ : Set (Fin 3))).Connected := by
  rw [← SimpleGraph.connected_induce_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨0, Set.mem_univ 0⟩, fun ⟨v, _⟩ ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · rfl
  · refine SimpleGraph.Adj.reachable ?_
    rw [SimpleGraph.induce_adj, triangleNetwork_chainGraph_eq_top, SimpleGraph.top_adj]
    exact hv.symm

/-- The local maximum chain on all three tensors of `triangleNetwork` (the $3$-cycle $K_3$). -/
def triangleTopChain : NetworkChain triangleNetwork :=
  triangleNetwork.inducedChainOf triangleInduceUniv_connected

/-- `triangleTopChain` is a local maximum element of the top $\delta$-class. -/
theorem isLocalMax_triangleTopChain : IsLocalMax triangleNetwork triangleTopChain :=
  isLocalMax_inducedChainOf triangleInduceUniv_connected

/-- `triangleTopChain` is NOT a local minimum element, since $K_3$ contains a $3$-cycle. -/
theorem not_isLocalMin_triangleTopChain : ¬ IsLocalMin triangleNetwork triangleTopChain := by
  change ¬ IsLocalMin triangleNetwork
    (NetworkChain.ofSubgraph ((⊤ : triangleNetwork.chainGraph.Subgraph).induce Set.univ)
      triangleInduceUniv_connected)
  rw [isLocalMin_iff_isTree]
  intro htree
  let v0 : ((⊤ : triangleNetwork.chainGraph.Subgraph).induce Set.univ).verts := ⟨0, Set.mem_univ _⟩
  let v1 : ((⊤ : triangleNetwork.chainGraph.Subgraph).induce Set.univ).verts := ⟨1, Set.mem_univ _⟩
  let v2 : ((⊤ : triangleNetwork.chainGraph.Subgraph).induce Set.univ).verts := ⟨2, Set.mem_univ _⟩
  have h01 : v0 ≠ v1 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have h12 : v1 ≠ v2 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have h02 : v0 ≠ v2 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hadj01 : ((⊤ : triangleNetwork.chainGraph.Subgraph).induce Set.univ).coe.Adj v0 v1 := by
    simp [v0, v1, triangleNetwork_chainGraph_eq_top]
  have hadj12 : ((⊤ : triangleNetwork.chainGraph.Subgraph).induce Set.univ).coe.Adj v1 v2 := by
    simp [v1, v2, triangleNetwork_chainGraph_eq_top]
  have hadj20 : ((⊤ : triangleNetwork.chainGraph.Subgraph).induce Set.univ).coe.Adj v2 v0 := by
    simp [v2, v0, triangleNetwork_chainGraph_eq_top]
  let c : ((⊤ : triangleNetwork.chainGraph.Subgraph).induce Set.univ).coe.Walk v0 v0 :=
    .cons hadj01 (.cons hadj12 (.cons hadj20 .nil))
  have hcyc : c.IsCycle := by
    simp [c, SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def,
      h01, h12, h02, h01.symm, h02.symm]
  exact htree.isAcyclic c hcyc

/-- Any `i : Fin 3` principal minor of the Laplacian matrix of `triangleNetwork` on `Set.univ` has
determinant `3`. -/
theorem det_laplaceMatrix_triangleNetwork (i : Fin 3) :
    (((laplaceMatrix triangleNetwork Set.univ).submatrix
      (Equiv.Set.univ (Fin 3)).symm (Equiv.Set.univ (Fin 3)).symm).submatrix
      i.succAbove i.succAbove).det = 3 := by
  let e : Fin 3 ≃ (Set.univ : Set (Fin 3)) := (Equiv.Set.univ (Fin 3)).symm
  have hdeg : ∀ x : Fin 3,
      (triangleNetwork.chainGraph.induce Set.univ).degree (e x) = 2 := by
    intro x
    rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_subtype]
    have heq : (Finset.univ.filter fun w : (Set.univ : Set (Fin 3)) ↦
        (triangleNetwork.chainGraph.induce Set.univ).Adj (e x) w) =
        (Finset.univ.filter fun j : Fin 3 ↦ x ≠ j).image e := by
      ext ⟨w, hw⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        SimpleGraph.induce_adj, triangleNetwork_chainGraph_eq_top, SimpleGraph.top_adj, e,
        Equiv.Set.univ_symm_apply]
      refine ⟨fun h ↦ ⟨w, h, rfl⟩, fun ⟨a, ha, hae⟩ ↦ ?_⟩
      have haw : a = w := congrArg Subtype.val hae
      exact haw ▸ ha
    have hcard : (Finset.univ.filter fun w : (Set.univ : Set (Fin 3)) ↦
        w ∈ (triangleNetwork.chainGraph.induce Set.univ).neighborSet (e x)).card = 2 := by
      change (Finset.univ.filter fun w : (Set.univ : Set (Fin 3)) ↦
        (triangleNetwork.chainGraph.induce Set.univ).Adj (e x) w).card = 2
      rw [heq, Finset.card_image_of_injective _ e.injective]
      fin_cases x <;> decide
    exact hcard
  have hL : ∀ u v : (Set.univ : Set (Fin 3)),
      laplaceMatrix triangleNetwork Set.univ u v = if u.1 = v.1 then (2 : ℤ) else -1 := fun u v ↦ by
    by_cases huv : u = v
    · subst huv
      rw [laplaceMatrix_apply_same]
      have hu : u = e u.1 := by ext; rfl
      rw [hu, hdeg u.1]; simp
    · have hvne : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
      have hadj : (triangleNetwork.chainGraph.induce Set.univ).Adj u v := by
        rw [SimpleGraph.induce_adj, triangleNetwork_chainGraph_eq_top, SimpleGraph.top_adj]
        exact hvne
      rw [laplaceMatrix_apply_of_adj triangleNetwork Set.univ hadj]; simp [hvne]
  fin_cases i <;>
    · rw [Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, Equiv.Set.univ_symm_apply, Fin.succAbove, hL]
      decide

/-- The top $\delta$-class of `triangleNetwork` ($K_3$) contains exactly `3` local minimum elements,
confirming Kirchhoff's Matrix-Tree formula with $\det A_0 = 3$. -/
theorem card_localMin_triangleNetwork :
    Nat.card {l' : NetworkChain triangleNetwork //
      l'.tensorSet = triangleTopChain.tensorSet ∧ IsLocalMin triangleNetwork l'} = 3 := by
  have hverts : triangleTopChain.tensorSet = (Set.univ : Set (Fin 3)) :=
    triangleNetwork.tensorSet_inducedChainOf triangleInduceUniv_connected
  rw [hverts]
  have hdet := card_localMin_eq_det_succAbove_laplaceMatrix triangleNetwork
    ⟨0, Set.mem_univ 0⟩ (Equiv.Set.univ (Fin 3)).symm (0 : Fin 3)
  rw [det_laplaceMatrix_triangleNetwork (0 : Fin 3)] at hdet
  exact Int.ofNat.inj hdet

end ConcreteExamples

end Papers.arxiv_2203_06674
