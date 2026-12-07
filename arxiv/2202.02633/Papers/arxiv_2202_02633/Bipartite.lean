module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Scott Dahlgren, Zachary Gershkoff,
   Leslie Hogben, Sara Motlaghian, Derek Young, "Inverse eigenvalue and related problems for
   hollow matrices described by graphs", arXiv:2202.02633 (v2),
   https://arxiv.org/abs/2202.02633, DOI: https://doi.org/10.13001/ela.2022.6941. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2202_02633.BasicResults

import PaperLib.Analysis.Matrix.Interlacing
import PaperLib.LinearAlgebra.Matrix.SymmetricEigenPoly

/-!
# Hollow Symmetric Matrices Described by Bipartite Graphs

This module formalizes Section 3 (first part: Remark 3.1 through Corollary 3.10) of
`arXiv:2202.02633v2` (`main.tex`, lines 442--553) on canonical
`SimpleGraph` and `Matrix` carriers under standard Lean axioms.

## Main results

- **Remark 3.1**: `even_rank_of_isBipartite`, `det_submatrix_eq_zero_of_isBipartite_of_odd`.
- **Theorem 3.2**: `coeff_charpoly_eq_zero_of_isBipartite_of_odd`,
  `charpoly_comp_neg_X_of_isBipartite`, `neg_charpoly_eq_charpoly_of_isBipartite`,
  `symmSpectrum_map_neg_of_isBipartite`, `eigenvalueMultiplicity_neg_of_isBipartite`,
  `orderedMultiplicityList_reverse_of_isBipartite`,
  `distinctEigenvalues_reverse_map_neg_of_isBipartite`, `eigenvaluesInc_rev_of_isBipartite`.
- **Corollaries 3.3–3.4 & Proposition 3.5**:
  `three_le_minHollowDistinctEigenvalues_of_isBipartite_of_odd`,
  `mem_hollowOrderedMultiplicityLists_k_one_k`,
  `exists_mem_hollowOrderedMultiplicityLists_head_maxPosSemidefNullity_palindromic`,
  `not_mem_hollowOrderedMultiplicityLists_two_mid_of_induce_isBipartite`.
- **Remark 3.6 & Corollary 3.7**: `isBipartiteSpectrallyArbitrary_of_oml_eq_two_or_three` (and
  length-2/3 forms), `minHollowDistinctEigenvalues_boxProd_hypercubeGraph_le_of_isBipartite`,
  `minHollowDistinctEigenvalues_boxProd_hypercubeGraph_le_of_isBipartite_of_zero_notMem`,
  `minHollowDistinctEigenvalues_boxProd_hypercubeGraph_eq_two_of_isBipartite`.
- **Remark 3.8, Proposition 3.9, & Corollary 3.10**:
  `minHollowDistinctEigenvalues_eq_two_and_even_card_of_isPotentiallyHollowOrthogonal`,
  `isPotentiallyHollowOrthogonal_iff_minHollowDistinctEigenvalues_eq_two_of_isBipartite`,
  `not_isPotentiallyHollowOrthogonal_top_of_odd`,
  `mem_hollowOrderedMultiplicityLists_pair_iff_isPotentiallyHollowOrthogonal`,
  `not_isPotentiallyHollowOrthogonal_of_existsUnique_common_neighbor`,
  `not_mem_hollowOrderedMultiplicityLists_pair_of_existsUnique_common_neighbor`,
  `not_mem_hollowOrderedMultiplicityLists_pair_of_connected_of_exists_degree_eq_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.02633v2`), Section 3
(`lines 442--553`).
-/

public section

namespace Papers.arxiv_2202_02633

open Finset Matrix Polynomial SimpleGraph

/-! ### Private Structural Helpers -/

private lemma hollow_isSymm {V : Type*} {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) : A.IsSymm := (mem_hollowSymmPattern_iff.mp hA).1.1

private lemma hollow_offDiag {V : Type*} {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) {i j : V} (hij : i ≠ j) : A i j ≠ 0 ↔ G.Adj i j :=
  (mem_hollowSymmPattern_iff.mp hA).1.2 i j hij

private lemma hollow_isHollow {V : Type*} {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) : IsHollow A := (mem_hollowSymmPattern_iff.mp hA).2

private lemma eq_zero_of_rank_eq_zero {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : M.rank = 0) : M = 0 := by
  classical
  ext i j
  have h : M.mulVecLin (Pi.single j (1 : ℝ)) ∈ (⊥ : Submodule ℝ (V → ℝ)) :=
    (Submodule.finrank_eq_zero.mp hM) ▸ LinearMap.mem_range_self _ _
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using
    congrFun ((Submodule.mem_bot ℝ).mp h) i

private lemma exists_pair_of_length_eq_two {α : Type*} (l : List α) (hl : l.length = 2) :
    ∃ x y, l = [x, y] := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> first | (simp at hl; done) | exact ⟨x, y, rfl⟩

private lemma exists_triple_of_length_eq_three {α : Type*} (l : List α) (hl : l.length = 3) :
    ∃ x y z, l = [x, y, z] := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;>
    first | (simp at hl; done) | exact ⟨x, y, z, rfl⟩

private lemma exists_append_singleton_of_ne_nil {α : Type*} {l : List α} (hl : l ≠ []) :
    ∃ (m : List α) (r : α), l = m ++ [r] := by
  rcases hr : l.reverse with _ | ⟨r, m⟩
  · exact absurd (List.reverse_eq_nil_iff.mp hr) hl
  · exact ⟨m.reverse, r, by simpa using congrArg List.reverse hr⟩

private lemma isBipartite_induce {V : Type*} {G : SimpleGraph V} (hG : G.IsBipartite)
    (s : Set V) : (G.induce s).IsBipartite :=
  let ⟨c⟩ := hG; ⟨Coloring.mk (fun v ↦ c v.1) fun hadj ↦ c.valid hadj⟩

private lemma isBipartite_equiv {V W : Type*} {G : SimpleGraph V} (hG : G.IsBipartite)
    (e : V ≃ W) : (e.simpleGraph G).IsBipartite := by
  obtain ⟨c⟩ := hG
  let iso : G ≃g e.simpleGraph G := { toEquiv := e, map_rel_iff' := by simp }
  exact ⟨Coloring.mk (fun w ↦ c (e.symm w)) fun hadj ↦ c.valid (iso.symm.map_rel_iff.mpr hadj)⟩

private lemma rank_fromBlocks_zero_diag {U W : Type*} [Fintype U] [Fintype W]
    (B : Matrix U W ℝ) :
    (Matrix.fromBlocks (0 : Matrix U U ℝ) B Bᵀ (0 : Matrix W W ℝ)).rank = 2 * B.rank := by
  let M : Matrix (U ⊕ W) (U ⊕ W) ℝ := Matrix.fromBlocks 0 B Bᵀ 0
  have hmulVec (v : U ⊕ W → ℝ) :
      M *ᵥ v = Sum.elim (B *ᵥ (v ∘ Sum.inr)) (Bᵀ *ᵥ (v ∘ Sum.inl)) := by
    simp [M, Matrix.fromBlocks_mulVec]
  let e : LinearMap.range M.mulVecLin ≃ₗ[ℝ]
      (LinearMap.range B.mulVecLin) × (LinearMap.range Bᵀ.mulVecLin) :=
    { toFun := fun ⟨z, hz⟩ ↦
        (⟨z ∘ Sum.inl, by obtain ⟨v, hv⟩ := hz; exact ⟨v ∘ Sum.inr,
            by simpa [hmulVec] using congrArg (· ∘ Sum.inl) hv⟩⟩,
         ⟨z ∘ Sum.inr, by obtain ⟨v, hv⟩ := hz; exact ⟨v ∘ Sum.inl,
            by simpa [hmulVec, Matrix.mulVec_transpose] using congrArg (· ∘ Sum.inr) hv⟩⟩)
      invFun := fun ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ ↦ ⟨Sum.elim u w, by
        obtain ⟨y, hy⟩ := hu; obtain ⟨x, hx⟩ := hw
        refine ⟨Sum.elim x y, ?_⟩
        change M *ᵥ Sum.elim x y = Sum.elim u w
        rw [hmulVec, show B *ᵥ (Sum.elim x y ∘ Sum.inr) = u by simpa using hy,
          show Bᵀ *ᵥ (Sum.elim x y ∘ Sum.inl) = w by
            rw [Matrix.mulVec_transpose]; simpa using hx]⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun i ↦ by rcases i with i | i <;> rfl)
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_add' := fun _ _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_smul' := fun _ _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  have hfin : M.rank = B.rank + Bᵀ.rank := by
    change Module.finrank ℝ (LinearMap.range M.mulVecLin) =
      Module.finrank ℝ (LinearMap.range B.mulVecLin) +
        Module.finrank ℝ (LinearMap.range Bᵀ.mulVecLin)
    rw [e.finrank_eq, Module.finrank_prod]
  rw [hfin, Matrix.rank_transpose, two_mul]

private lemma distinctEigenvalues_congr_symmSpectrum {V : Type*} [Fintype V]
    {A B : Matrix V V ℝ} (h : symmSpectrum A = symmSpectrum B) :
    distinctEigenvalues A = distinctEigenvalues B := by simp only [distinctEigenvalues_def, h]

private lemma orderedMultiplicityList_congr_symmSpectrum {V : Type*} [Fintype V]
    {A B : Matrix V V ℝ} (h : symmSpectrum A = symmSpectrum B) :
    orderedMultiplicityList A = orderedMultiplicityList B := by
  rw [orderedMultiplicityList_def, orderedMultiplicityList_def,
    distinctEigenvalues_congr_symmSpectrum h]
  congr 1; ext μ; simp only [eigenvalueMultiplicity_def, h]

/-! ### Section 1: Remark 3.1 (Even Rank and Vanishing Odd-Order Principal Minors) -/

section Remark31

/-- **Remark 3.1 (part 1)**: Every hollow symmetric matrix described by a bipartite graph has even
rank (`A.rank = 2 * B.rank` for a biadjacency block `B`). -/
theorem even_rank_of_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) {A : Matrix V V ℝ} (hA : A ∈ hollowSymmPattern G ℝ) :
    Even A.rank := by
  classical
  obtain ⟨c⟩ := hG
  let e := Equiv.sumCompl (fun v : V ↦ c v = 0)
  let B : Matrix {v : V // c v = 0} {v : V // c v ≠ 0} ℝ := Matrix.of fun i j ↦ A i.1 j.1
  have hsub : A.submatrix e e = Matrix.fromBlocks 0 B Bᵀ 0 := by
    ext (i | i) (j | j)
    · by_cases hij : i = j
      · subst hij; simp [e, isHollow_iff.mp (hollow_isHollow hA) i.1]
      · have hnadj : ¬ G.Adj i.1 j.1 := fun h ↦ c.valid h (i.2.trans j.2.symm)
        simpa [e] using
          not_ne_iff.mp ((hollow_offDiag hA (Subtype.coe_ne_coe.mpr hij)).not.mpr hnadj)
    · simp [e, B]
    · simp only [Fin.isValue, submatrix_apply, ne_eq, fromBlocks_apply₂₁, transpose_apply]
      exact (hollow_isSymm hA).apply _ _
    · by_cases hij : i = j
      · subst hij; simp [e, isHollow_iff.mp (hollow_isHollow hA) i.1]
      · have hci : c i.1 = 1 := by omega
        have hcj : c j.1 = 1 := by omega
        have hnadj : ¬ G.Adj i.1 j.1 := fun h ↦ c.valid h (hci.trans hcj.symm)
        simpa [e] using
          not_ne_iff.mp ((hollow_offDiag hA (Subtype.coe_ne_coe.mpr hij)).not.mpr hnadj)
  have hrank : A.rank = 2 * B.rank := by
    rw [← Matrix.rank_submatrix A e e, hsub, rank_fromBlocks_zero_diag B]
  exact ⟨B.rank, by omega⟩

/-- **Remark 3.1 (part 2)**: For any hollow symmetric matrix `A` described by a bipartite graph
`G`, every odd-order principal minor of `A` is zero. -/
theorem det_submatrix_eq_zero_of_isBipartite_of_odd {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsBipartite) {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) (S : Finset V) (hS : Odd S.card) :
    (A.submatrix (Subtype.val : S → V) Subtype.val).det = 0 := by
  by_contra hdet
  have hrank := Matrix.rank_of_det_ne_zero hdet
  rw [Fintype.card_coe] at hrank
  have heven : Even (A.submatrix (Subtype.val : S → V) Subtype.val).rank :=
    even_rank_of_isBipartite (isBipartite_induce hG (S : Set V))
      (submatrix_mem_hollowSymmPattern hA (S : Set V))
  erw [hrank] at heven
  exact (Nat.not_even_iff_odd.mpr hS) heven

end Remark31

/-! ### Section 2: Theorem 3.2 (Spectral Symmetry About the Origin) -/

section Theorem32

private lemma charpoly_neg_eq {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    (-A).charpoly = (-1 : ℝ[X]) ^ Fintype.card V * A.charpoly.comp (-Polynomial.X) := by
  rw [Matrix.charpoly, Matrix.charpoly]
  have hmat : (-A).charmatrix = -(A.charmatrix.map (Polynomial.compRingHom (-Polynomial.X))) := by
    refine Matrix.ext fun a b ↦ ?_
    by_cases hab : a = b
    · subst hab; simp [Matrix.charmatrix_apply_eq]; ring
    · simp [Matrix.charmatrix_apply_ne, hab]
  rw [hmat, Matrix.det_neg, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl

private lemma coeff_comp_neg_X (p : ℝ[X]) (j : ℕ) :
    (p.comp (-Polynomial.X)).coeff j = (-1 : ℝ) ^ j * p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hq]; ring
  | monomial n a =>
    simp only [Polynomial.monomial_comp]
    rw [show (-Polynomial.X : ℝ[X]) ^ n = Polynomial.C ((-1 : ℝ) ^ n) * Polynomial.X ^ n by
        rw [neg_pow, map_pow, map_neg, map_one],
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    simp only [Finsupp.single_apply]
    split_ifs with h <;> [subst h; skip] <;> ring

/-- **Theorem 3.2 (characteristic polynomial odd-codimension coefficients)**: for a hollow
symmetric matrix `A` described by a bipartite graph `G`, `A.charpoly.coeff (|V| - k) = 0` for
every odd `k ≤ |V|`. -/
theorem coeff_charpoly_eq_zero_of_isBipartite_of_odd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsBipartite) {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) {k : ℕ} (hk : k ≤ Fintype.card V) (hodd : Odd k) :
    A.charpoly.coeff (Fintype.card V - k) = 0 := by
  let e := Fintype.equivFin V; let G' := e.simpleGraph G; let A' := A.reindex e e
  let iso : G ≃g G' := ⟨e, fun {_ _} ↦ by simp [G']⟩
  have hA' : A' ∈ hollowSymmPattern G' ℝ := (reindex_mem_hollowSymmPattern_iff ℝ iso).mpr hA
  have hHerm : A'.IsHermitian := isHermitian_of_isSymm (hollow_isSymm hA')
  rw [← Matrix.charpoly_reindex e A,
    Matrix.coeff_charpoly_eq_neg_one_pow_mul_eigenEsymm A' hHerm hk,
    Matrix.eigenEsymm_eq_sum_principal_minors A' hHerm hk,
    Finset.sum_eq_zero fun s hs ↦ det_submatrix_eq_zero_of_isBipartite_of_odd
      (isBipartite_equiv hG e) hA' s ((Finset.mem_powersetCard.mp hs).2 ▸ hodd), mul_zero]

/-- **Theorem 3.2 (characteristic polynomial parity)**: for `A ∈ hollowSymmPattern G ℝ` with `G`
bipartite, `A.charpoly.comp (-X) = (-1)^|V| * A.charpoly`. -/
theorem charpoly_comp_neg_X_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsBipartite) {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) :
    A.charpoly.comp (-Polynomial.X) = (-1 : ℝ[X]) ^ Fintype.card V * A.charpoly := by
  ext j
  have hpow : ((-1 : ℝ[X]) ^ Fintype.card V * A.charpoly).coeff j =
      (-1 : ℝ) ^ Fintype.card V * A.charpoly.coeff j := by
    rw [show (-1 : ℝ[X]) ^ Fintype.card V = Polynomial.C ((-1 : ℝ) ^ Fintype.card V) by simp,
      Polynomial.coeff_C_mul]
  rw [coeff_comp_neg_X, hpow]
  rcases le_or_gt j (Fintype.card V) with hj | hj
  · rcases Nat.even_or_odd (Fintype.card V - j) with ⟨m, hm⟩ | hodd
    · rw [show Fintype.card V = j + (m + m) by omega, pow_add, ← two_mul, pow_mul, neg_one_sq,
        one_pow, mul_one]
    · have hz := coeff_charpoly_eq_zero_of_isBipartite_of_odd hG hA (Nat.sub_le _ _) hodd
      rw [Nat.sub_sub_self hj] at hz; simp [hz]
  · have hzero : A.charpoly.coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (by simpa [Matrix.charpoly_natDegree_eq_dim] using hj)
    simp [hzero]

/-- **Theorem 3.2 (characteristic polynomial negation invariance)**: `(-A).charpoly = A.charpoly`
for `A ∈ hollowSymmPattern G ℝ` with `G` bipartite. -/
theorem neg_charpoly_eq_charpoly_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsBipartite) {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) :
    (-A).charpoly = A.charpoly := by
  rw [charpoly_neg_eq, charpoly_comp_neg_X_of_isBipartite hG hA, ← mul_assoc, ← mul_pow]; simp

/-- **Theorem 3.2 (`\label{t:bip-spec-sym}`)**: For any bipartite graph `G` and
`A ∈ hollowSymmPattern G ℝ`, the spectrum of `A` is symmetric about the origin:
`(symmSpectrum A).map Neg.neg = symmSpectrum A`. -/
theorem symmSpectrum_map_neg_of_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) {A : Matrix V V ℝ} (hA : A ∈ hollowSymmPattern G ℝ) :
    (symmSpectrum A).map Neg.neg = symmSpectrum A := by
  classical
  rw [← symmSpectrum_neg (hollow_isSymm hA), symmSpectrum_eq_charpoly_roots,
    symmSpectrum_eq_charpoly_roots, neg_charpoly_eq_charpoly_of_isBipartite hG hA]

/-- **Theorem 3.2 (eigenvalue multiplicity symmetry)**: for any bipartite graph `G` and
`A ∈ hollowSymmPattern G ℝ`, `eigenvalueMultiplicity A (-μ) = eigenvalueMultiplicity A μ`. -/
theorem eigenvalueMultiplicity_neg_of_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) {A : Matrix V V ℝ} (hA : A ∈ hollowSymmPattern G ℝ) (μ : ℝ) :
    eigenvalueMultiplicity A (-μ) = eigenvalueMultiplicity A μ := by
  rw [← eigenvalueMultiplicity_neg (hollow_isSymm hA), eigenvalueMultiplicity_def,
    eigenvalueMultiplicity_def, symmSpectrum_neg (hollow_isSymm hA),
    symmSpectrum_map_neg_of_isBipartite hG hA]

/-- **Theorem 3.2 (ordered multiplicity list symmetry)**: for any bipartite graph `G` and
`A ∈ hollowSymmPattern G ℝ`, `(orderedMultiplicityList A).reverse = orderedMultiplicityList A`. -/
theorem orderedMultiplicityList_reverse_of_isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsBipartite) {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) :
    (orderedMultiplicityList A).reverse = orderedMultiplicityList A := by
  rw [← orderedMultiplicityList_neg (hollow_isSymm hA)]
  exact orderedMultiplicityList_congr_symmSpectrum
    (by rw [symmSpectrum_neg (hollow_isSymm hA), symmSpectrum_map_neg_of_isBipartite hG hA])

/-- For a bipartite graph `G` and `A ∈ hollowSymmPattern G ℝ`, the sorted distinct eigenvalues are
symmetric about zero: `(distinctEigenvalues A).reverse.map Neg.neg = distinctEigenvalues A`. -/
theorem distinctEigenvalues_reverse_map_neg_of_isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsBipartite) {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) :
    (distinctEigenvalues A).reverse.map Neg.neg = distinctEigenvalues A := by
  rw [← distinctEigenvalues_neg (hollow_isSymm hA)]
  exact distinctEigenvalues_congr_symmSpectrum
    (by rw [symmSpectrum_neg (hollow_isSymm hA), symmSpectrum_map_neg_of_isBipartite hG hA])

/-- For a bipartite graph `G` and `A ∈ hollowSymmPattern G ℝ`, the ascending eigenvalue
enumeration satisfies `hA.eigenvaluesInc (Fin.rev i) = -hA.eigenvaluesInc i`. -/
theorem eigenvaluesInc_rev_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsBipartite) {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) (i : Fin (Fintype.card V)) :
    (isHermitian_of_isSymm (mem_hollowSymmPattern_iff.mp hA).1.1).eigenvaluesInc (Fin.rev i) =
      -(isHermitian_of_isSymm (mem_hollowSymmPattern_iff.mp hA).1.1).eigenvaluesInc i := by
  have hH : A.IsHermitian := isHermitian_of_isSymm (hollow_isSymm hA)
  have heq₀ : Matrix.IsHermitian.eigenvalues₀ hH.neg = Matrix.IsHermitian.eigenvalues₀ hH := by
    rw [← List.ofFn_inj, ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀ hH.neg,
      ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀ hH,
      neg_charpoly_eq_charpoly_of_isBipartite hG hA]
  have hneg := Matrix.IsHermitian.eigenvaluesInc_neg hH i.rev
  rw [Fin.rev_rev] at hneg
  have hinc : hH.neg.eigenvaluesInc i.rev = hH.eigenvaluesInc i.rev := by
    change hH.neg.eigenvalues₀ i.rev.rev = hH.eigenvalues₀ i.rev.rev; rw [Fin.rev_rev, heq₀]
  change hH.eigenvaluesInc (Fin.rev i) = -hH.eigenvaluesInc i; linarith

end Theorem32

/-! ### Section 3: Corollaries 3.3–3.4, Proposition 3.5, Remark 3.6, and Corollary 3.7 -/

section Consequences33to37

/-- **Corollary 3.3 (`\label{bip-q3}`)**: If `G` is a bipartite graph of odd order with `G ≠ ⊥`,
then `3 ≤ minHollowDistinctEigenvalues G`. -/
theorem three_le_minHollowDistinctEigenvalues_of_isBipartite_of_odd {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsBipartite) (hne : G ≠ ⊥) (hodd : Odd (Fintype.card V)) :
    3 ≤ minHollowDistinctEigenvalues G := by
  obtain ⟨A, hA, hrank⟩ := exists_mem_hollowSymmPattern_rank_eq_maxHollowRank G
  have heven := even_rank_of_isBipartite hG hA
  have hne_card : A.rank ≠ Fintype.card V := fun heq ↦
    (Nat.not_even_iff_odd.mpr hodd) (heq ▸ heven)
  have hlt : maxHollowRank G < Fintype.card V :=
    lt_of_le_of_ne (hrank ▸ A.rank_le_card_width) (hrank ▸ hne_card)
  exact three_le_minHollowDistinctEigenvalues_of_maxHollowRank_lt hne hlt

private lemma list_eq_singleton_one_of_pos_of_sum_eq_one :
    ∀ {l : List ℕ}, (∀ x ∈ l, 0 < x) → l.sum = 1 → l = [1]
  | [], _, h => by simp at h
  | [a], _, h => by simp only [List.sum_cons, List.sum_nil, add_zero] at h; simp [h]
  | a :: b :: _, hpos, hsum => by
    have := hpos a (by simp); have := hpos b (by simp)
    simp only [List.sum_cons] at hsum; omega

/-- **Corollary 3.4 (`\label{bip-k1k}`)**: Suppose `G` is a bipartite graph of odd order
`2 * k + 1` with no isolated vertices and `maxPosSemidefNullity G = k`. Then
`[k, 1, k] ∈ hollowOrderedMultiplicityLists G`. -/
theorem mem_hollowOrderedMultiplicityLists_k_one_k {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hcard : Fintype.card V = 2 * k + 1)
    (hG : G.IsBipartite) (hnoiso : ∀ v : V, ¬ G.IsIsolated v)
    (hM : maxPosSemidefNullity G = k) :
    [k, 1, k] ∈ hollowOrderedMultiplicityLists G := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨B, hB, _, hhead⟩ :=
    exists_mem_hollowSymmPattern_head_orderedMultiplicityList_eq_maxPosSemidefNullity hnoiso
  rw [hM] at hhead
  rcases hl : orderedMultiplicityList B with _ | ⟨x, rest⟩
  · simp [hl] at hhead
  · have hx : x = k := by simpa [hl] using hhead
    subst hx
    have hsum : (x :: rest).sum = 2 * x + 1 := by
      rw [← hl, sum_orderedMultiplicityList (hollow_isSymm hB), hcard]
    have hrest_ne : rest ≠ [] := fun h0 ↦ by
      subst h0; simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; omega
    obtain ⟨mid, r, hrest⟩ := exists_append_singleton_of_ne_nil hrest_ne
    have hrev := orderedMultiplicityList_reverse_of_isBipartite hG hB
    rw [hl, hrest] at hrev
    have hr : r = x := by simpa using congrArg List.head? hrev
    subst hr
    have hmid_sum : mid.sum = 1 := by
      rw [hrest] at hsum
      simp only [List.sum_cons, List.sum_append, List.sum_nil, add_zero] at hsum
      omega
    have hmid_eq : mid = [1] := list_eq_singleton_one_of_pos_of_sum_eq_one (fun z hz ↦
      pos_of_mem_orderedMultiplicityList (A := B) (by rw [hl, hrest]; simp [hz])) hmid_sum
    exact mem_hollowOrderedMultiplicityLists_iff.mpr ⟨B, hB, by rw [hl, hrest, hmid_eq]; simp⟩

/-- **Remark after Corollary 3.4 (`main.tex:494`)**: Every nonempty bipartite graph `G` without
isolated vertices realizes a palindromic hollow ordered multiplicity list whose leading (and
trailing) entry is `maxPosSemidefNullity G`. -/
theorem exists_mem_hollowOrderedMultiplicityLists_head_maxPosSemidefNullity_palindromic
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} (hG : G.IsBipartite)
    (hnoiso : ∀ v : V, ¬ G.IsIsolated v) :
    ∃ mid : List ℕ,
      maxPosSemidefNullity G :: (mid ++ [maxPosSemidefNullity G]) ∈
        hollowOrderedMultiplicityLists G ∧ mid.reverse = mid := by
  obtain ⟨B, hB, _, hhead⟩ :=
    exists_mem_hollowSymmPattern_head_orderedMultiplicityList_eq_maxPosSemidefNullity hnoiso
  have hne : G ≠ ⊥ := fun hbot ↦ let ⟨v⟩ := ‹Nonempty V›
    hnoiso v fun w hadj ↦ by rw [hbot] at hadj; exact hadj
  have hq : 2 ≤ (orderedMultiplicityList B).length := by
    rw [length_orderedMultiplicityList]
    have := minHollowDistinctEigenvalues_pos G
    have := mt minHollowDistinctEigenvalues_eq_one_iff.mp hne
    have := minHollowDistinctEigenvalues_le hB; omega
  rcases hl : orderedMultiplicityList B with _ | ⟨x, rest⟩
  · simp [hl] at hhead
  · have hx : x = maxPosSemidefNullity G := by simpa [hl] using hhead
    have hrest_ne : rest ≠ [] := fun h0 ↦ by subst h0; simp [hl] at hq
    obtain ⟨mid, r, hrest⟩ := exists_append_singleton_of_ne_nil hrest_ne
    have hrev := orderedMultiplicityList_reverse_of_isBipartite hG hB
    rw [hl, hrest] at hrev
    have hrev' : r :: (mid.reverse ++ [x]) = x :: (mid ++ [r]) := by simpa using hrev
    have hr : r = x := (List.cons.inj hrev').1
    have htail : mid.reverse ++ [x] = mid ++ [r] := (List.cons.inj hrev').2
    rw [hr] at htail
    rw [hrest, hr, hx] at hl
    exact ⟨mid, mem_hollowOrderedMultiplicityLists_iff.mpr ⟨B, hB, hl⟩,
      List.append_cancel_right htail⟩

private lemma pairwise_le_flatMap_replicate_zip :
    ∀ (m : List ℕ) (d : List ℝ), d.Pairwise (· ≤ ·) →
      (List.flatMap (fun p : ℕ × ℝ ↦ List.replicate p.1 p.2) (List.zip m d)).Pairwise (· ≤ ·)
  | [], _, _ => by simp
  | _, [], _ => by simp
  | _ :: ms, _ :: xs, hd => by
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hd
    rw [List.zip_cons_cons, List.flatMap_cons, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
      pairwise_le_flatMap_replicate_zip ms xs hxs, fun a ha b hb ↦ ?_⟩
    rw [List.eq_of_mem_replicate ha]
    obtain ⟨p, hp, hbp⟩ := List.mem_flatMap.mp hb
    rw [List.eq_of_mem_replicate hbp]
    exact hx p.2 (List.of_mem_zip hp).2

private lemma flatMap_replicate_zip_eq_ofFn_eigenvaluesInc {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) :
    List.ofFn (isHermitian_of_isSymm hA).eigenvaluesInc =
      List.flatMap (fun p : ℕ × ℝ ↦ List.replicate p.1 p.2)
        (List.zip (orderedMultiplicityList A) (distinctEigenvalues A)) := by
  let L := List.flatMap (fun p : ℕ × ℝ ↦ List.replicate p.1 p.2)
    (List.zip (orderedMultiplicityList A) (distinctEigenvalues A))
  have hperm : (List.ofFn (isHermitian_of_isSymm hA).eigenvaluesInc).Perm L := by
    rw [← Multiset.coe_eq_coe, ← symmSpectrum_eq_flatMap_orderedMultiplicityList A,
      symmSpectrum_eq_map_eigenvaluesInc hA, Fin.univ_val_map]
  exact hperm.eq_of_pairwise'
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ (isHermitian_of_isSymm hA).eigenvaluesInc_mono hij.le)
    (pairwise_le_flatMap_replicate_zip _ _ ((pairwise_lt_distinctEigenvalues A).imp fun h ↦ h.le))

private lemma length_flatMap_replicate_zip_aux :
    ∀ (m : List ℕ) (μ : List ℝ), μ.length = m.length →
      (List.flatMap (fun p : ℕ × ℝ ↦ List.replicate p.1 p.2) (List.zip m μ)).length = m.sum
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | _ :: ms, _ :: xs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [length_flatMap_replicate_zip_aux ms xs h]

/-- **Proposition 3.5 (`\label{p:no121}`)**: Suppose `G` has even order `n`, `mr_0(G) ≥ n - 1`,
and `G - v` is bipartite for some vertex `v`. Then no balanced-sum multiplicity list with `2` in
the middle (`m₁ ++ [2] ++ m₂` with `m₁.sum = m₂.sum = (n - 2) / 2`) belongs to
`hollowOrderedMultiplicityLists G`. -/
theorem not_mem_hollowOrderedMultiplicityLists_two_mid_of_induce_isBipartite
    {V : Type*} [Fintype V] {G : SimpleGraph V} (heven : Even (Fintype.card V))
    (hmr : Fintype.card V - 1 ≤ minHollowRank G)
    (hv : ∃ v : V, (G.induce {u : V | u ≠ v}).IsBipartite)
    {m₁ m₂ : List ℕ} (hm₁ : m₁.sum = (Fintype.card V - 2) / 2)
    (hm₂ : m₂.sum = (Fintype.card V - 2) / 2) :
    m₁ ++ [2] ++ m₂ ∉ hollowOrderedMultiplicityLists G := by
  classical
  intro hmem
  obtain ⟨A, hA, homl⟩ := mem_hollowOrderedMultiplicityLists_iff.mp hmem
  obtain ⟨r, hr⟩ := heven
  let k := (Fintype.card V - 2) / 2
  have hsum : Fintype.card V = 2 * k + 2 := by
    have hcard := sum_orderedMultiplicityList (hollow_isSymm hA)
    rw [homl] at hcard
    simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero] at hcard
    calc Fintype.card V = m₁.sum + 2 + m₂.sum := hcard.symm
      _ = k + 2 + k := by rw [hm₁, hm₂]
      _ = 2 * k + 2 := by ring
  obtain ⟨v, hGv⟩ := hv; let S : Set V := {u : V | u ≠ v}
  have hrk : r = k + 1 := by omega
  have hcardS : Fintype.card S = 2 * k + 1 := by
    have hS : Fintype.card S = Fintype.card V - 1 := by
      simp [S, Fintype.card_subtype, Finset.filter_ne']
    rw [hS, hr, hrk]; omega
  let B : Matrix S S ℝ := A.submatrix Subtype.val Subtype.val
  have hB : B ∈ hollowSymmPattern (G.induce S) ℝ := submatrix_mem_hollowSymmPattern hA S
  let hA_h := isHermitian_of_isSymm (hollow_isSymm hA)
  let hB_h := isHermitian_of_isSymm (hollow_isSymm hB)
  let iB : Fin (Fintype.card S) := ⟨k, by omega⟩
  have hrev_iB : Fin.rev iB = iB := Fin.ext (by simp [iB, hcardS]; omega)
  have hB_sym := eigenvaluesInc_rev_of_isBipartite hGv hB iB
  rw [hrev_iB] at hB_sym
  have hB_zero : hB_h.eigenvaluesInc iB = 0 := by
    have hB_eq0 : hB_h = isHermitian_of_isSymm (mem_hollowSymmPattern_iff.mp hB).1.1 := rfl
    rw [hB_eq0]; linarith
  let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hinter := Interlaces.submatrix hA_h emb
  have hB_eq := congrFun (IsHermitian.eigenvaluesInc_congr rfl hB_h (hA_h.submatrix emb)) iB
  have hlo : hA_h.eigenvaluesInc ⟨k, by omega⟩ ≤ 0 :=
    (hB_eq ▸ hB_zero) ▸ hinter.le_eigenvaluesInc iB
  have hhi : 0 ≤ hA_h.eigenvaluesInc ⟨k + 1, by omega⟩ := by
    have h2 := hinter.eigenvaluesInc_le iB; rw [← hB_eq, hB_zero] at h2
    rwa [show (⟨iB.1 + (Fintype.card V - Fintype.card S), by omega⟩ : Fin (Fintype.card V)) =
      ⟨k + 1, by omega⟩ from Fin.ext (by simp [iB, hcardS, hsum])] at h2
  have hlen : (distinctEigenvalues A).length = m₁.length + (1 + m₂.length) := by
    rw [length_distinctEigenvalues, ← length_orderedMultiplicityList, homl]; simp; omega
  let d₁ := (distinctEigenvalues A).take m₁.length
  let drest := (distinctEigenvalues A).drop m₁.length
  have hdrest_ne : drest ≠ [] := fun h0 ↦ by
    have hl : drest.length = 1 + m₂.length := by simp [drest, hlen]
    rw [h0] at hl; simp at hl; omega
  rcases hdrest : drest with _ | ⟨μ, d₂⟩
  · exact hdrest_ne hdrest
  · have htake : d₁.length = m₁.length := by simp [d₁, hlen]
    have hdist_eq : distinctEigenvalues A = d₁ ++ μ :: d₂ :=
      hdrest ▸ (List.take_append_drop m₁.length (distinctEigenvalues A)).symm
    have hzip : List.zip (orderedMultiplicityList A) (distinctEigenvalues A) =
        List.zip m₁ d₁ ++ (2, μ) :: List.zip m₂ d₂ := by
      rw [homl, hdist_eq, List.append_assoc]
      change List.zip (m₁ ++ 2 :: m₂) (d₁ ++ μ :: d₂) = _
      rw [List.zip_append (by rw [htake])]; simp
    have hL_eq : List.ofFn hA_h.eigenvaluesInc =
        List.flatMap (fun p : ℕ × ℝ ↦ List.replicate p.1 p.2) (List.zip m₁ d₁) ++ ([μ, μ] ++
          List.flatMap (fun p : ℕ × ℝ ↦ List.replicate p.1 p.2) (List.zip m₂ d₂)) := by
      rw [flatMap_replicate_zip_eq_ofFn_eigenvaluesInc (hollow_isSymm hA), hzip,
        List.flatMap_append, List.flatMap_cons]; rfl
    have hL1_len : (List.flatMap (fun p : ℕ × ℝ ↦ List.replicate p.1 p.2)
        (List.zip m₁ d₁)).length = k := (length_flatMap_replicate_zip_aux m₁ d₁ htake).trans hm₁
    have hk_eq : hA_h.eigenvaluesInc ⟨k, by omega⟩ = μ := by
      have hget := congrArg (fun l : List ℝ ↦ l[k]?) hL_eq
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn,
        List.getElem?_append_right (by omega), hL1_len, Nat.sub_self] at hget
      exact Option.some.inj hget
    have hk1_eq : hA_h.eigenvaluesInc ⟨k + 1, by omega⟩ = μ := by
      have hget := congrArg (fun l : List ℝ ↦ l[k + 1]?) hL_eq
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn,
        List.getElem?_append_right (by omega), hL1_len, show k + 1 - k = 1 by omega] at hget
      exact Option.some.inj hget
    have hμ0 : μ = 0 := by linarith
    have hk0 : hA_h.eigenvaluesInc ⟨k, by omega⟩ = 0 := hk_eq.trans hμ0
    have hk10 : hA_h.eigenvaluesInc ⟨k + 1, by omega⟩ = 0 := hk1_eq.trans hμ0
    have htwo_le : 2 ≤ (symmSpectrum A).count 0 := by
      rw [symmSpectrum_eq_map_eigenvaluesInc (hollow_isSymm hA), Multiset.count_map]
      have hsub : { (⟨k, by omega⟩ : Fin (Fintype.card V)), ⟨k + 1, by omega⟩ } ⊆
          (Finset.univ.val.filter fun x ↦ hA_h.eigenvaluesInc x = 0).toFinset := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · simp [hk0]
        · rw [Finset.mem_singleton.mp hx]; simp [hk10]
      have hk_ne : k ≠ k + 1 := by omega
      have hpair : ({ (⟨k, by omega⟩ : Fin (Fintype.card V)), ⟨k + 1, by omega⟩ } :
          Finset (Fin (Fintype.card V))).card = 2 :=
        Finset.card_pair fun heq ↦ hk_ne (congrArg Fin.val heq)
      have hle_filt : 2 ≤ (Finset.univ.val.filter fun x ↦ hA_h.eigenvaluesInc x = 0).card :=
        (hpair ▸ Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
      simpa [Multiset.countP_eq_card_filter, eq_comm] using hle_filt
    rw [← eigenvalueMultiplicity_def, eigenvalueMultiplicity_zero (hollow_isSymm hA)] at htwo_le
    have hle1 : Fintype.card V - 1 ≤ A.rank := hmr.trans (minHollowRank_le hA)
    omega

private lemma isBipartiteSpectrallyArbitrary_of_half_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsBipartite) {m : List ℕ}
    (hm : m ∈ hollowOrderedMultiplicityLists G) (hrev : m.reverse = m) (hlen : m.length / 2 = 1)
    (hneg0 : ∀ A ∈ hollowSymmPattern G ℝ, orderedMultiplicityList A = m →
      ∃ ν₁ : ℝ, ν₁ < 0 ∧ (distinctEigenvalues A)[0]? = some ν₁) :
    IsBipartiteSpectrallyArbitrary G m := by
  rw [isBipartiteSpectrallyArbitrary_iff_of_symmSpectrum_neg
    (fun _ hM ↦ (symmSpectrum_map_neg_of_isBipartite hG hM).symm)]
  refine ⟨hm, hrev, fun μ _ hneg ↦ ?_⟩
  obtain ⟨A, hA, homl⟩ := mem_hollowOrderedMultiplicityLists_iff.mp hm
  obtain ⟨ν₁, hν₁_neg, hhead⟩ := hneg0 A hA homl
  let i0 : Fin (m.length / 2) := ⟨0, by omega⟩
  let c : ℝ := μ i0 / ν₁
  have hc : 0 < c := div_pos_of_neg_of_neg (hneg i0) hν₁_neg
  refine ⟨c • A, smul_mem_hollowSymmPattern G ℝ hc.ne' hA,
    (orderedMultiplicityList_smul_of_pos (hollow_isSymm hA) hc).trans homl, fun i ↦ ?_⟩
  have hi : i = i0 := Fin.ext (by simp [i0]; omega)
  subst hi
  rw [distinctEigenvalues_smul_of_pos (hollow_isSymm hA) hc, List.getElem?_map, hhead]
  simp [i0, c, div_mul_cancel₀ _ hν₁_neg.ne]

/-- **Remark 3.6 (length-2 case)**: For a bipartite graph `G`, every length-2 hollow ordered
multiplicity list `[m₁, m₁]` is bipartite spectrally arbitrary. -/
theorem isBipartiteSpectrallyArbitrary_of_pair_mem_of_isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsBipartite) {m₁ : ℕ}
    (hm : [m₁, m₁] ∈ hollowOrderedMultiplicityLists G) :
    IsBipartiteSpectrallyArbitrary G [m₁, m₁] := by
  refine isBipartiteSpectrallyArbitrary_of_half_eq_one hG hm rfl (by simp) fun A hA homl ↦ ?_
  obtain ⟨ν₁, ν₂, hdist⟩ := exists_pair_of_length_eq_two (distinctEigenvalues A)
    (by rw [length_distinctEigenvalues, ← length_orderedMultiplicityList, homl]; rfl)
  have hlt : ν₁ < ν₂ := (List.pairwise_cons.mp (hdist ▸ pairwise_lt_distinctEigenvalues A)).1
    ν₂ (by simp)
  have hsym := distinctEigenvalues_reverse_map_neg_of_isBipartite hG hA
  rw [hdist] at hsym
  have hν_neg : ν₁ = -ν₂ := by simpa using (congrArg List.head? hsym).symm
  exact ⟨ν₁, by linarith, by rw [hdist]; rfl⟩

/-- **Remark 3.6 (length-3 case)**: For a bipartite graph `G`, every length-3 hollow ordered
multiplicity list `[m₁, m₂, m₁]` is bipartite spectrally arbitrary. -/
theorem isBipartiteSpectrallyArbitrary_of_triple_mem_of_isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsBipartite) {m₁ m₂ : ℕ}
    (hm : [m₁, m₂, m₁] ∈ hollowOrderedMultiplicityLists G) :
    IsBipartiteSpectrallyArbitrary G [m₁, m₂, m₁] := by
  refine isBipartiteSpectrallyArbitrary_of_half_eq_one hG hm rfl (by simp) fun A hA homl ↦ ?_
  obtain ⟨ν₁, ν₂, ν₃, hdist⟩ := exists_triple_of_length_eq_three (distinctEigenvalues A)
    (by rw [length_distinctEigenvalues, ← length_orderedMultiplicityList, homl]; rfl)
  have h12 : ν₁ < ν₂ := (List.pairwise_cons.mp (hdist ▸ pairwise_lt_distinctEigenvalues A)).1
    ν₂ (by simp)
  have hsym := distinctEigenvalues_reverse_map_neg_of_isBipartite hG hA
  rw [hdist] at hsym
  have hmid : ν₂ = 0 := by
    have hget := congrArg (fun l : List ℝ ↦ l[1]?) hsym
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget
    linarith
  exact ⟨ν₁, by linarith, by rw [hdist]; rfl⟩

/-- **Remark 3.6**: If `G` is bipartite and `A ∈ hollowSymmPattern G ℝ` has
`orderedMultiplicityList A = [m₁, m₁]` or `orderedMultiplicityList A = [m₁, m₂, m₁]`, then
`orderedMultiplicityList A` is bipartite spectrally arbitrary for `G`. -/
theorem isBipartiteSpectrallyArbitrary_of_oml_eq_two_or_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsBipartite) {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) {m₁ m₂ : ℕ}
    (hm : orderedMultiplicityList A = [m₁, m₁] ∨ orderedMultiplicityList A = [m₁, m₂, m₁]) :
    IsBipartiteSpectrallyArbitrary G (orderedMultiplicityList A) := by
  rcases hm with h | h <;> rw [h]
  · exact isBipartiteSpectrallyArbitrary_of_pair_mem_of_isBipartite hG
      (mem_hollowOrderedMultiplicityLists_iff.mpr ⟨A, hA, h⟩)
  · exact isBipartiteSpectrallyArbitrary_of_triple_mem_of_isBipartite hG
      (mem_hollowOrderedMultiplicityLists_iff.mpr ⟨A, hA, h⟩)

/-- **Corollary 3.7 (part 1)**: For any bipartite graph `G` and `k : ℕ`,
`minHollowDistinctEigenvalues (G □ SimpleGraph.hypercubeGraph k) ≤`
`minHollowDistinctEigenvalues G + 1`. -/
theorem minHollowDistinctEigenvalues_boxProd_hypercubeGraph_le_of_isBipartite {V : Type*}
    [Fintype V] {G : SimpleGraph V} (hG : G.IsBipartite) (k : ℕ) :
    minHollowDistinctEigenvalues (G □ SimpleGraph.hypercubeGraph k) ≤
      minHollowDistinctEigenvalues G + 1 := by
  obtain ⟨A, hA, hq⟩ := exists_mem_hollowSymmPattern_distinctEigenvalueCount_eq G
  exact minHollowDistinctEigenvalues_boxProd_hypercubeGraph_le hA hq
    (symmSpectrum_map_neg_of_isBipartite hG hA).symm k

/-- **Corollary 3.7 (part 2)**: If `G` is bipartite and admits an optimal hollow matrix
`B ∈ hollowSymmPattern G ℝ` with `distinctEigenvalueCount B = minHollowDistinctEigenvalues G` and
`0 ∉ symmSpectrum B`, then `minHollowDistinctEigenvalues (G □ SimpleGraph.hypercubeGraph k) ≤`
`minHollowDistinctEigenvalues G`. -/
theorem minHollowDistinctEigenvalues_boxProd_hypercubeGraph_le_of_isBipartite_of_zero_notMem
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsBipartite)
    (hB : ∃ B ∈ hollowSymmPattern G ℝ,
      distinctEigenvalueCount B = minHollowDistinctEigenvalues G ∧ (0 : ℝ) ∉ symmSpectrum B)
    (k : ℕ) :
    minHollowDistinctEigenvalues (G □ SimpleGraph.hypercubeGraph k) ≤
      minHollowDistinctEigenvalues G := by
  obtain ⟨B, hB_mem, hq, h0⟩ := hB
  exact minHollowDistinctEigenvalues_boxProd_hypercubeGraph_le_of_zero_notMem hB_mem hq
    (symmSpectrum_map_neg_of_isBipartite hG hB_mem).symm h0 k

/-- **Corollary 3.7 (part 3)**: If `G` is bipartite with `minHollowDistinctEigenvalues G = 2`,
then `minHollowDistinctEigenvalues (G □ SimpleGraph.hypercubeGraph k) = 2` for every `k : ℕ`. -/
theorem minHollowDistinctEigenvalues_boxProd_hypercubeGraph_eq_two_of_isBipartite {V : Type*}
    [Fintype V] {G : SimpleGraph V} (hG : G.IsBipartite)
    (hq : minHollowDistinctEigenvalues G = 2) (k : ℕ) :
    minHollowDistinctEigenvalues (G □ SimpleGraph.hypercubeGraph k) = 2 := by
  have hne_V : Nonempty V := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    obtain ⟨A, hA⟩ := nonempty_hollowSymmPattern G ℝ
    have hle := (minHollowDistinctEigenvalues_le hA).trans
      (distinctEigenvalueCount_le_card (hollow_isSymm hA))
    rw [Fintype.card_eq_zero, hq] at hle; omega
  have hG_ne : G ≠ ⊥ := fun hbot ↦ by
    have := minHollowDistinctEigenvalues_eq_one_iff.mpr hbot; omega
  obtain ⟨u, v, hadj⟩ : ∃ u v : V, G.Adj u v := by
    by_contra hnone; push Not at hnone; exact hG_ne (eq_bot_iff_forall_not_adj.mpr hnone)
  let x₀ : Fin k → Bool := fun _ ↦ false
  have hprod_ne : G □ SimpleGraph.hypercubeGraph k ≠ ⊥ := fun hbot ↦ by
    have hp : (G □ SimpleGraph.hypercubeGraph k).Adj (u, x₀) (v, x₀) :=
      boxProd_adj.mpr (Or.inl ⟨hadj, rfl⟩)
    rw [hbot] at hp; exact hp
  have : Nonempty (V × (Fin k → Bool)) := ⟨(Classical.arbitrary V, x₀)⟩
  have hlo : 2 ≤ minHollowDistinctEigenvalues (G □ SimpleGraph.hypercubeGraph k) := by
    have := minHollowDistinctEigenvalues_pos (G □ SimpleGraph.hypercubeGraph k)
    have := mt minHollowDistinctEigenvalues_eq_one_iff.mp hprod_ne; omega
  obtain ⟨B, hB, hBq⟩ := exists_mem_hollowSymmPattern_distinctEigenvalueCount_eq G
  have h0_notMem : (0 : ℝ) ∉ symmSpectrum B := by
    intro h0
    have hBne : B ≠ 0 := fun hB0 ↦
      G.ne_of_adj hadj (by simpa [hB0] using (hollow_offDiag hB (G.ne_of_adj hadj)).mpr hadj)
    have hν_ex : ∃ ν ∈ symmSpectrum B, ν ≠ 0 := by
      by_contra hnone; push Not at hnone
      exact hBne (eq_zero_of_rank_eq_zero (by
        rw [rank_eq_countP_symmSpectrum_ne_zero (hollow_isSymm hB), Multiset.countP_eq_zero]
        exact fun x hx ↦ not_not.mpr (hnone x hx)))
    obtain ⟨ν, hν, hν_ne⟩ := hν_ex
    have hneg_ν : -ν ∈ symmSpectrum B :=
      (symmSpectrum_map_neg_of_isBipartite hG hB) ▸ Multiset.mem_map.mpr ⟨ν, hν, rfl⟩
    have hsub : {0, ν, -ν} ⊆ (symmSpectrum B).toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [Multiset.mem_toFinset, h0, hν, hneg_ν]
    have h3 : ({0, ν, -ν} : Finset ℝ).card = 3 := Finset.card_eq_three.mpr
      ⟨0, ν, -ν, hν_ne.symm, (neg_ne_zero.mpr hν_ne).symm, fun h ↦ hν_ne (by linarith), rfl⟩
    have hle := (Finset.card_le_card hsub).trans_eq (distinctEigenvalueCount_def B).symm
    rw [h3, hBq, hq] at hle; omega
  have hup := minHollowDistinctEigenvalues_boxProd_hypercubeGraph_le_of_isBipartite_of_zero_notMem
    hG ⟨B, hB, hBq, h0_notMem⟩ k
  omega

end Consequences33to37

/-! ### Section 4: Remark 3.8, Proposition 3.9, and Corollary 3.10 -/

section HollowOrthogonal

private lemma mem_symmSpectrum_neg_one_or_one_of_orthogonal {V : Type*} [Fintype V]
    [DecidableEq V] {U : Matrix V V ℝ} (hU_sym : U.IsSymm) (hU : Uᵀ * U = 1) {μ : ℝ}
    (hμ : μ ∈ symmSpectrum U) : μ = -1 ∨ μ = 1 := by
  obtain ⟨v, hv_ne, hUv⟩ := (mem_symmSpectrum_iff hU_sym).mp hμ
  have hUU : U * U = 1 := by rwa [hU_sym.eq] at hU
  have hv2 : (μ * μ) • v = v := by
    calc (μ * μ) • v = μ • (μ • v) := mul_smul μ μ v
      _ = μ • (U *ᵥ v) := by rw [hUv]
      _ = U *ᵥ (μ • v) := (Matrix.mulVec_smul U μ v).symm
      _ = U *ᵥ (U *ᵥ v) := by rw [hUv]
      _ = (U * U) *ᵥ v := Matrix.mulVec_mulVec v U U
      _ = v := by rw [hUU, Matrix.one_mulVec]
  obtain ⟨i, hvi⟩ := Function.ne_iff.mp hv_ne
  have hi := congrFun hv2 i; simp only [Pi.smul_apply, smul_eq_mul] at hi
  exact (sq_eq_one_iff.mp (sub_eq_zero.mp
    ((mul_eq_zero.mp (by linarith)).resolve_right hvi))).symm

private lemma orthogonal_of_isSymm_of_symmSpectrum_subset_pm_one {V : Type*} [Fintype V]
    [DecidableEq V] {U : Matrix V V ℝ} (hU_sym : U.IsSymm)
    (hspec : ∀ μ ∈ symmSpectrum U, μ = -1 ∨ μ = 1) : Uᵀ * U = 1 := by
  have hU2_sym : (U ^ 2).IsSymm := by rw [Matrix.IsSymm, sq, Matrix.transpose_mul, hU_sym.eq]
  have hsub_rank : (U ^ 2 - (1 : ℝ) • (1 : Matrix V V ℝ)).rank = 0 := by
    rw [rank_eq_countP_symmSpectrum_ne_zero (hU2_sym.sub (isSymm_one.smul 1)),
      symmSpectrum_sub_smul_one hU2_sym 1, symmSpectrum_sq hU_sym, Multiset.countP_eq_zero]
    rintro x hx; obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.mp hy
    rcases hspec ν hν with rfl | rfl <;> norm_num
  rw [hU_sym.eq, ← sq]
  simpa [one_smul] using sub_eq_zero.mp (eq_zero_of_rank_eq_zero hsub_rank)

private lemma isPotentiallyHollowOrthogonal_of_two_symm {V : Type*} [Fintype V]
    {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ hollowSymmPattern G ℝ)
    {μ₁ μ₂ : ℝ} (hlt : μ₁ < μ₂) (hneg : μ₁ = -μ₂) (hdist : distinctEigenvalues A = [μ₁, μ₂]) :
    IsPotentiallyHollowOrthogonal G := by
  classical
  have hμ₂_pos : 0 < μ₂ := by linarith
  let U : Matrix V V ℝ := μ₂⁻¹ • A
  have hU_mem : U ∈ hollowSymmPattern G ℝ :=
    smul_mem_hollowSymmPattern G ℝ (inv_ne_zero hμ₂_pos.ne') hA
  have hU_spec : ∀ ν ∈ symmSpectrum U, ν = -1 ∨ ν = 1 := fun ν hν ↦ by
    rw [symmSpectrum_smul (hollow_isSymm hA)] at hν
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hν
    rw [← mem_distinctEigenvalues_iff, hdist] at hx
    rcases by simpa using hx with rfl | rfl
    · left; rw [hneg]; field_simp [hμ₂_pos.ne']
    · right; field_simp [hμ₂_pos.ne']
  exact isPotentiallyHollowOrthogonal_iff_mul_eq_one.mpr
    ⟨U, hU_mem, orthogonal_of_isSymm_of_symmSpectrum_subset_pm_one (hollow_isSymm hU_mem) hU_spec⟩

private lemma symmSpectrum_orthogonal_count {V : Type*} [Fintype V] [DecidableEq V]
    {U : Matrix V V ℝ} (hU_sym : U.IsSymm) (hU_hol : IsHollow U) (hU : Uᵀ * U = 1) :
    let a := (symmSpectrum U).count (-1)
    let b := (symmSpectrum U).count 1
    a + b = Fintype.card V ∧ a = b ∧
      symmSpectrum U = Multiset.replicate a (-1) + Multiset.replicate a 1 := by
  intro a b
  have hspec : symmSpectrum U = Multiset.replicate a (-1) + Multiset.replicate b 1 := by
    ext x; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases hmem : x ∈ symmSpectrum U
    · rcases mem_symmSpectrum_neg_one_or_one_of_orthogonal hU_sym hU hmem with rfl | rfl <;>
        norm_num [a, b]
    · rcases eq_or_ne (-1 : ℝ) x with rfl | h1
      · norm_num [Multiset.count_eq_zero.mpr hmem, a]
      · rcases eq_or_ne (1 : ℝ) x with rfl | h2
        · norm_num [Multiset.count_eq_zero.mpr hmem, b]
        · simp [Multiset.count_eq_zero.mpr hmem, h1, h2]
  have hcard : a + b = Fintype.card V := by
    have hc := card_symmSpectrum hU_sym
    rwa [hspec, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate] at hc
  have hsum : -(a : ℝ) + b = 0 := by
    have hs := sum_symmSpectrum_eq_zero_of_isHollow hU_sym hU_hol
    rw [hspec, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
      nsmul_eq_mul, nsmul_eq_mul] at hs
    linarith
  have hab : a = b := Nat.cast_injective (R := ℝ) (by linarith)
  exact ⟨hcard, hab, hab ▸ hspec⟩

/-- **Remark 3.8 (`\label{r:bipart-q0-2}`, part 1)**: Every nonempty potentially hollow orthogonal
graph satisfies `minHollowDistinctEigenvalues G = 2`, `Even (Fintype.card V)`, and `G ≠ ⊥`. -/
theorem minHollowDistinctEigenvalues_eq_two_and_even_card_of_isPotentiallyHollowOrthogonal
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hG : IsPotentiallyHollowOrthogonal G) :
    minHollowDistinctEigenvalues G = 2 ∧ Even (Fintype.card V) ∧ G ≠ ⊥ := by
  classical
  obtain ⟨U, hU_mem, hU_orth⟩ := isPotentiallyHollowOrthogonal_iff_mul_eq_one.mp hG
  have hG_ne : G ≠ ⊥ := fun hbot ↦ by
    rw [hbot, mem_hollowSymmPattern_bot_iff] at hU_mem
    rw [hU_mem, Matrix.transpose_zero, Matrix.zero_mul] at hU_orth
    simpa using congrFun (congrFun hU_orth (Classical.arbitrary V)) (Classical.arbitrary V)
  obtain ⟨hcard, _, hspec⟩ :=
    symmSpectrum_orthogonal_count (hollow_isSymm hU_mem) (hollow_isHollow hU_mem) hU_orth
  have ha_pos : 0 < (symmSpectrum U).count (-1) := by have := Fintype.card_pos (α := V); omega
  have hU_q2 : distinctEigenvalueCount U = 2 := by
    rw [distinctEigenvalueCount_def, hspec, Multiset.toFinset_add, Multiset.toFinset_replicate,
      Multiset.toFinset_replicate, ite_eq_right_iff.mpr fun h ↦ absurd h ha_pos.ne',
      ite_eq_right_iff.mpr fun h ↦ absurd h ha_pos.ne']
    simpa using Finset.card_pair (by norm_num : (-1 : ℝ) ≠ 1)
  have hq2 : minHollowDistinctEigenvalues G = 2 := by
    have := minHollowDistinctEigenvalues_pos G
    have := mt minHollowDistinctEigenvalues_eq_one_iff.mp hG_ne
    have := (minHollowDistinctEigenvalues_le hU_mem).trans_eq hU_q2; omega
  exact ⟨hq2, ⟨(symmSpectrum U).count (-1), by omega⟩, hG_ne⟩

/-- **Remark 3.8 (`\label{r:bipart-q0-2}`, part 2)**: For a nonempty bipartite graph `G`,
`IsPotentiallyHollowOrthogonal G ↔ minHollowDistinctEigenvalues G = 2`. -/
theorem isPotentiallyHollowOrthogonal_iff_minHollowDistinctEigenvalues_eq_two_of_isBipartite
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} (hG : G.IsBipartite) :
    IsPotentiallyHollowOrthogonal G ↔ minHollowDistinctEigenvalues G = 2 := by
  classical
  refine ⟨fun h ↦
      (minHollowDistinctEigenvalues_eq_two_and_even_card_of_isPotentiallyHollowOrthogonal h).1,
    fun hq ↦ ?_⟩
  obtain ⟨A, hA, hAq⟩ := exists_mem_hollowSymmPattern_distinctEigenvalueCount_eq G
  obtain ⟨μ₁, μ₂, hdist⟩ := exists_pair_of_length_eq_two (distinctEigenvalues A)
    (by rw [length_distinctEigenvalues, hAq, hq])
  have hlt : μ₁ < μ₂ := (List.pairwise_cons.mp (hdist ▸ pairwise_lt_distinctEigenvalues A)).1
    μ₂ (by simp)
  have hsym := distinctEigenvalues_reverse_map_neg_of_isBipartite hG hA
  rw [hdist] at hsym
  exact isPotentiallyHollowOrthogonal_of_two_symm hA hlt
    (by simpa using (congrArg List.head? hsym).symm) hdist

/-- **Remark 3.8 (non-bipartite witness `main.tex:535`)**: Odd complete graphs are not
potentially hollow orthogonal (even though `q_0(K_n) = 2` for `n ≥ 3`). -/
theorem not_isPotentiallyHollowOrthogonal_top_of_odd {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    ¬ IsPotentiallyHollowOrthogonal (⊤ : SimpleGraph (Fin n)) := fun h ↦ by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hev :=
    (minHollowDistinctEigenvalues_eq_two_and_even_card_of_isPotentiallyHollowOrthogonal h).2.1
  rw [Fintype.card_fin] at hev
  exact (Nat.not_even_iff_odd.mpr hodd) hev

/-- **Proposition 3.9 (`\label{oml-rr}`)**: For any graph `G` of even order `2 * r` with `1 ≤ r`,
`[r, r] ∈ hollowOrderedMultiplicityLists G ↔ IsPotentiallyHollowOrthogonal G`. -/
theorem mem_hollowOrderedMultiplicityLists_pair_iff_isPotentiallyHollowOrthogonal
    {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r)
    (hcard : Fintype.card V = 2 * r) :
    [r, r] ∈ hollowOrderedMultiplicityLists G ↔ IsPotentiallyHollowOrthogonal G := by
  classical
  constructor
  · intro hmem
    obtain ⟨A, hA, homl⟩ := mem_hollowOrderedMultiplicityLists_iff.mp hmem
    obtain ⟨μ₁, μ₂, hdist⟩ := exists_pair_of_length_eq_two (distinctEigenvalues A)
      (by rw [length_distinctEigenvalues, ← length_orderedMultiplicityList, homl]; rfl)
    have hlt : μ₁ < μ₂ := (List.pairwise_cons.mp (hdist ▸ pairwise_lt_distinctEigenvalues A)).1
      μ₂ (by simp)
    have htr := sum_orderedMultiplicityList_mul_distinctEigenvalues_eq_zero
      (hollow_isSymm hA) (hollow_isHollow hA)
    rw [homl, hdist] at htr; simp only [List.zipWith_cons_cons, List.zipWith_nil_right,
      List.sum_cons, List.sum_nil, add_zero] at htr
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hμ_neg : μ₁ = -μ₂ := by
      have := (mul_eq_zero.mp (by linarith : (r : ℝ) * (μ₁ + μ₂) = 0)).resolve_left hr_pos.ne'
      linarith
    exact isPotentiallyHollowOrthogonal_of_two_symm hA hlt hμ_neg hdist
  · intro hG
    obtain ⟨U, hU_mem, hU_orth⟩ := isPotentiallyHollowOrthogonal_iff_mul_eq_one.mp hG
    obtain ⟨hc, _, hspec⟩ :=
      symmSpectrum_orthogonal_count (hollow_isSymm hU_mem) (hollow_isHollow hU_mem) hU_orth
    rw [show (symmSpectrum U).count (-1) = r by omega] at hspec
    have homl : orderedMultiplicityList U = [r, r] := by
      simpa using (orderedMultiplicityList_eq_of_symmSpectrum_eq (μ := ![-1, 1]) (m := ![r, r])
        (fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num)
        (fun i ↦ by fin_cases i <;> exact hr) (by rw [hspec, Fin.sum_univ_two]; rfl)).2
    exact mem_hollowOrderedMultiplicityLists_iff.mpr ⟨U, hU_mem, homl⟩

/-- **Corollary 3.10 (orthogonal obstruction)**: If `G` has two distinct vertices `v` and `w`
with a unique common neighbor, then `G` is not potentially hollow orthogonal. -/
theorem not_isPotentiallyHollowOrthogonal_of_existsUnique_common_neighbor {V : Type*} [Fintype V]
    {G : SimpleGraph V} (huniq : ∃ v w : V, v ≠ w ∧ ∃! u : V, G.Adj v u ∧ G.Adj w u) :
    ¬ IsPotentiallyHollowOrthogonal G := by
  classical
  intro hG
  obtain ⟨v, w, hvw, u, ⟨hvu, hwu⟩, hu_uniq⟩ := huniq
  obtain ⟨U, hU_mem, hU_orth⟩ := isPotentiallyHollowOrthogonal_iff_mul_eq_one.mp hG
  rw [(hollow_isSymm hU_mem).eq] at hU_orth
  have hterm (x : V) (hxu : x ≠ u) : U v x * U x w = 0 := by
    by_cases hxv : x = v
    · rw [hxv, isHollow_iff.mp (hollow_isHollow hU_mem) v, zero_mul]
    · by_cases hxw : x = w
      · rw [hxw, isHollow_iff.mp (hollow_isHollow hU_mem) w, mul_zero]
      · rcases not_and_or.mp fun hadj ↦ hxu (hu_uniq x hadj) with hnv | hnw
        · rw [not_ne_iff.mp ((hollow_offDiag hU_mem (Ne.symm hxv)).not.mpr hnv), zero_mul]
        · rw [not_ne_iff.mp ((hollow_offDiag hU_mem hxw).not.mpr fun h ↦ hnw h.symm), mul_zero]
  have hmul : (U * U) v w = U v u * U u w := by
    rw [Matrix.mul_apply, Finset.sum_eq_single u (fun x _ hx ↦ hterm x hx) (by simp)]
  have h1 : (U * U) v w = 0 := by rw [hU_orth, Matrix.one_apply_ne hvw]
  rw [hmul] at h1
  exact mul_ne_zero ((hollow_offDiag hU_mem (G.ne_of_adj hvu)).mpr hvu)
    ((hollow_offDiag hU_mem (G.ne_of_adj hwu).symm).mpr hwu.symm) h1

/-- **Corollary 3.10 (`\label{leaf-no-oml-rr}`, part 1)**: If two distinct vertices `v` and `w` of
`G` have a unique common neighbor and `Fintype.card V = 2 * r`, then
`[r, r] ∉ hollowOrderedMultiplicityLists G`. -/
theorem not_mem_hollowOrderedMultiplicityLists_pair_of_existsUnique_common_neighbor
    {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ} (hcard : Fintype.card V = 2 * r)
    (huniq : ∃ v w : V, v ≠ w ∧ ∃! u : V, G.Adj v u ∧ G.Adj w u) :
    [r, r] ∉ hollowOrderedMultiplicityLists G := by
  obtain ⟨v, w, hvw, _⟩ := id huniq
  have h2 : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨v, w, hvw⟩
  intro hmem
  exact not_isPotentiallyHollowOrthogonal_of_existsUnique_common_neighbor huniq
    ((mem_hollowOrderedMultiplicityLists_pair_iff_isPotentiallyHollowOrthogonal
      (by omega) hcard).mp hmem)

private lemma exists_ne_adj_of_walk_of_unique_neighbor {V : Type*} {G : SimpleGraph V}
    {v u : V} (huniq : ∀ y : V, G.Adj v y → y = u) :
    ∀ {z : V}, z ≠ v → z ≠ u → G.Walk z v → ∃ w : V, w ≠ v ∧ G.Adj w u
  | _, hzv, _, .nil => absurd rfl hzv
  | z, hzv, hzu, .cons hadj p => by
    rename_i y
    by_cases hyv : y = v
    · subst hyv; exact absurd (huniq z hadj.symm) hzu
    · by_cases hyu : y = u
      · subst hyu; exact ⟨z, hzv, hadj⟩
      · exact exists_ne_adj_of_walk_of_unique_neighbor huniq hyv hyu p

/-- **Corollary 3.10 (`\label{leaf-no-oml-rr}`, part 2)**: If `G` is a connected graph of even
order `2 * r ≥ 3` that has a leaf (`∃ v, G.degree v = 1`), then
`[r, r] ∉ hollowOrderedMultiplicityLists G`. -/
theorem not_mem_hollowOrderedMultiplicityLists_pair_of_connected_of_exists_degree_eq_one
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    (hcard : Fintype.card V = 2 * r) (h3 : 3 ≤ Fintype.card V) (hconn : G.Connected)
    (hleaf : ∃ v : V, G.degree v = 1) :
    [r, r] ∉ hollowOrderedMultiplicityLists G := by
  classical
  obtain ⟨v, hdeg⟩ := hleaf
  rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg
  obtain ⟨u, hu_eq⟩ := hdeg
  have hadj_of_eq : ∀ y : V, G.Adj v y → y = u := fun y hy ↦
    Finset.mem_singleton.mp (hu_eq ▸ (G.mem_neighborFinset v y).mpr hy)
  have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp (hu_eq ▸ Finset.mem_singleton_self u)
  have hcard_sdiff : 0 < (Finset.univ \ {v, u}).card := by
    have : ({v, u} : Finset V).card ≤ 2 := Finset.card_le_two
    have hs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) {v, u}
    simp only [Finset.univ_inter, Finset.card_univ] at hs; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_sdiff
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at hz
  obtain ⟨p⟩ := hconn z v
  obtain ⟨w, hwv, hwu⟩ := exists_ne_adj_of_walk_of_unique_neighbor hadj_of_eq hz.1 hz.2 p
  exact not_mem_hollowOrderedMultiplicityLists_pair_of_existsUnique_common_neighbor hcard
    ⟨v, w, hwv.symm, u, ⟨hvu, hwu⟩, fun u' ⟨hvu', _⟩ ↦ hadj_of_eq u' hvu'⟩

end HollowOrthogonal

end Papers.arxiv_2202_02633
