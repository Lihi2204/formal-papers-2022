module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haritha T, Chithra A. V., "On the distance
   spectrum and distance-based topological indices of central vertex-edge join of three graphs",
   arXiv:2210.01497v1, https://arxiv.org/abs/2210.01497v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Edge-Indexed Incidence Matrix and Line Graph Spectrum (`arXiv:2210.01497v1`)

This module formalizes the vertex-edge incidence matrix `Papers.arxiv_2210_01497.edgeIncMatrix`
and Lemma 2.1 from Haritha T and Chithra A. V., *On the distance spectrum and distance-based
topological indices of central vertex-edge join of three graphs* (`arXiv:2210.01497v1`), giving
the adjacency characteristic polynomial and real spectrum of the line graph `G.lineGraph` of a
finite `k`-regular simple graph `G`, together with the `-2`-eigenvector kernel characterization.

## Main declarations

- **Line-graph decidability and incidence matrix**:
  `Papers.arxiv_2210_01497.instDecidableRelLineGraphAdj`,
  `Papers.arxiv_2210_01497.edgeIncMatrix`, `Papers.arxiv_2210_01497.edgeIncMatrix_def`,
  `Papers.arxiv_2210_01497.edgeIncMatrix_apply`,
  `Papers.arxiv_2210_01497.sum_edgeIncMatrix_row`,
  `Papers.arxiv_2210_01497.sum_edgeIncMatrix_col`,
  `Papers.arxiv_2210_01497.edgeIncMatrix_mulVec_const`,
  `Papers.arxiv_2210_01497.edgeIncMatrix_transpose_mulVec_const`,
  `Papers.arxiv_2210_01497.edgeIncMatrix_mul_transpose`,
  `Papers.arxiv_2210_01497.edgeIncMatrix_mul_transpose_of_isRegularOfDegree`,
  `Papers.arxiv_2210_01497.edgeIncMatrix_transpose_mul`.
- **Kernel characterization of `-2`-eigenvectors**:
  `Papers.arxiv_2210_01497.lineGraph_adjMatrix_mulVec_neg_two_iff`.
- **Regular-graph spectral bounds**:
  `Papers.arxiv_2210_01497.adjSpectralRadius_eq_of_isRegularOfDegree`,
  `Papers.arxiv_2210_01497.adjEigenvalues_zero_eq_of_isRegularOfDegree`,
  `Papers.arxiv_2210_01497.abs_adjEigenvalues_le_of_isRegularOfDegree`,
  `Papers.arxiv_2210_01497.neg_le_adjEigenvalues_of_isRegularOfDegree`,
  `Papers.arxiv_2210_01497.adjEigenvalues_le_of_isRegularOfDegree`,
  `Papers.arxiv_2210_01497.sum_adjEigenvalues_tail_eq_neg_of_isRegularOfDegree`.
- **Line-graph characteristic polynomial and spectrum (Lemma 2.1)**:
  `Papers.arxiv_2210_01497.charpoly_lineGraph_mul_X_add_two_pow`,
  `Papers.arxiv_2210_01497.card_verts_le_card_edgeSet_of_isRegularOfDegree`,
  `Papers.arxiv_2210_01497.charpoly_lineGraph_of_isRegularOfDegree`,
  `Papers.arxiv_2210_01497.roots_charpoly_lineGraph_of_isRegularOfDegree`.
- **Boundary check (`k = 1`, `K₂`)**:
  `Papers.arxiv_2210_01497.card_edgeSet_top_fin_two_lt_card_verts`,
  `Papers.arxiv_2210_01497.charpoly_lineGraph_top_fin_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.01497v1`, 2022-10-04):
- Section 1 (lines 102–104): `Papers.arxiv_2210_01497.edgeIncMatrix`,
  `Papers.arxiv_2210_01497.edgeIncMatrix_def`, `Papers.arxiv_2210_01497.edgeIncMatrix_apply`,
  `Papers.arxiv_2210_01497.edgeIncMatrix_mul_transpose`,
  `Papers.arxiv_2210_01497.edgeIncMatrix_transpose_mul`.
- Section 2, Lemma 2.1 (lines 195–204):
  `Papers.arxiv_2210_01497.lineGraph_adjMatrix_mulVec_neg_two_iff`,
  `Papers.arxiv_2210_01497.charpoly_lineGraph_mul_X_add_two_pow`,
  `Papers.arxiv_2210_01497.card_verts_le_card_edgeSet_of_isRegularOfDegree`,
  `Papers.arxiv_2210_01497.charpoly_lineGraph_of_isRegularOfDegree`,
  `Papers.arxiv_2210_01497.roots_charpoly_lineGraph_of_isRegularOfDegree`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2210_01497

open SimpleGraph

/-- Decidability of adjacency in `G.lineGraph` when vertex equality is decidable. -/
instance instDecidableRelLineGraphAdj {V : Type*} {G : SimpleGraph V} [DecidableEq V] :
    DecidableRel G.lineGraph.Adj := fun e₁ e₂ ↦
  decidable_of_iff (e₁ ≠ e₂ ∧ ∃ v ∈ (e₁ : Sym2 V).toFinset, v ∈ (e₂ : Sym2 V)) <| by
    simp [lineGraph_adj_iff_exists]

private lemma sym2_eq_mk_of_mem_of_ne {V : Type*} {e : Sym2 V} {v w : V}
    (hv : v ∈ e) (hw : w ∈ e) (hne : v ≠ w) : e = s(v, w) := by
  induction e with
  | h a b =>
    simp only [Sym2.mem_iff] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · exact (hne rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hne rfl).elim

/-! ### 1. Edge-Indexed Incidence Matrix -/

section EdgeIncMatrix

variable {V : Type*} (G : SimpleGraph V) (R : Type*)

/-- The vertex-edge incidence matrix of a simple graph `G` over `R`, indexed by `V × G.edgeSet`
and obtained by restricting the columns of `G.incMatrix R` to `G.edgeSet`. -/
def edgeIncMatrix [Zero R] [One R] [DecidableEq V] [DecidableRel G.Adj] :
    Matrix V G.edgeSet R :=
  (G.incMatrix R).submatrix id Subtype.val

/-- Definitional expansion of `edgeIncMatrix`. -/
theorem edgeIncMatrix_def [Zero R] [One R] [DecidableEq V] [DecidableRel G.Adj] :
    edgeIncMatrix G R = (G.incMatrix R).submatrix id Subtype.val :=
  rfl

/-- Entrywise formula for `edgeIncMatrix G R`: the `(v, e)`-entry is `1` if `v ∈ e` and `0`
otherwise. -/
@[simp, grind =]
theorem edgeIncMatrix_apply [Zero R] [One R] [DecidableEq V] [DecidableRel G.Adj]
    (v : V) (e : G.edgeSet) :
    edgeIncMatrix G R v e = if v ∈ (e : Sym2 V) then 1 else 0 := by
  simp [edgeIncMatrix_def, incMatrix_apply', G.edge_mem_incidenceSet_iff]

section FiniteInc

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The row sum of `edgeIncMatrix G R` at a vertex `v` equals `(G.degree v : R)`. -/
theorem sum_edgeIncMatrix_row [NonAssocSemiring R] (v : V) :
    ∑ e : G.edgeSet, edgeIncMatrix G R v e = (G.degree v : R) := by
  simp only [edgeIncMatrix_apply, Finset.sum_boole]
  have heq : (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)).card = G.degree v := by
    rw [← Fintype.card_subtype, ← G.card_incidenceSet_eq_degree]
    refine Fintype.card_congr
      { toFun := fun e ↦ ⟨e.1.1, G.edge_mem_incidenceSet_iff.mpr e.2⟩
        invFun := fun e ↦ ⟨⟨e.1, G.incidenceSet_subset v e.2⟩,
          G.edge_mem_incidenceSet_iff.mp e.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq]

/-- Every column of `edgeIncMatrix G R` sums to `2`. -/
theorem sum_edgeIncMatrix_col [NonAssocSemiring R] (e : G.edgeSet) :
    ∑ v : V, edgeIncMatrix G R v e = (2 : R) := by
  simp only [edgeIncMatrix_apply, Finset.sum_boole]
  have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ (e : Sym2 V)) = (e : Sym2 V).toFinset := by
    ext v
    simp [Sym2.mem_toFinset]
  rw [hfilt, Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.2), Nat.cast_two]

/-- Multiplying `edgeIncMatrix G R` on the right by a constant vector `c` scales each vertex
degree by `c`. -/
theorem edgeIncMatrix_mulVec_const [NonAssocSemiring R] (c : R) :
    edgeIncMatrix G R *ᵥ Function.const G.edgeSet c = fun v ↦ (G.degree v : R) * c := by
  ext v
  simp only [Matrix.mulVec, dotProduct, Function.const_apply, ← Finset.sum_mul,
    sum_edgeIncMatrix_row]

/-- Multiplying `(edgeIncMatrix G R)ᵀ` on the right by a constant vector `c` gives the constant
vector `2 * c`. -/
theorem edgeIncMatrix_transpose_mulVec_const [NonAssocSemiring R] (c : R) :
    (edgeIncMatrix G R)ᵀ *ᵥ Function.const V c = Function.const G.edgeSet ((2 : R) * c) := by
  ext e
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Function.const_apply,
    ← Finset.sum_mul, sum_edgeIncMatrix_col]

/-- For any finite simple graph `G`, `Q * Qᵀ = diag(deg) + A(G)`. -/
theorem edgeIncMatrix_mul_transpose [NonAssocSemiring R] :
    edgeIncMatrix G R * (edgeIncMatrix G R)ᵀ =
      Matrix.diagonal (fun v ↦ (G.degree v : R)) + G.adjMatrix R := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, edgeIncMatrix_apply, mul_ite, mul_one,
    mul_zero, Matrix.add_apply, Matrix.diagonal_apply, adjMatrix_apply]
  by_cases huv : u = v
  · subst huv
    have hdiag : (∑ e : G.edgeSet, if u ∈ (e : Sym2 V) then (1 : R) else 0) = (G.degree u : R) := by
      simpa [edgeIncMatrix_apply] using sum_edgeIncMatrix_row G R u
    have hite_diag :
        (∑ e : G.edgeSet,
          if u ∈ (e : Sym2 V) then (if u ∈ (e : Sym2 V) then (1 : R) else 0) else 0) =
        ∑ e : G.edgeSet, if u ∈ (e : Sym2 V) then (1 : R) else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hu : u ∈ (e : Sym2 V) <;> simp [hu]
    simpa [hite_diag, G.loopless.irrefl u] using hdiag
  · have hite :
        (∑ e : G.edgeSet,
          if v ∈ (e : Sym2 V) then (if u ∈ (e : Sym2 V) then (1 : R) else 0) else 0) =
        ∑ e : G.edgeSet, if u ∈ (e : Sym2 V) ∧ v ∈ (e : Sym2 V) then (1 : R) else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hu : u ∈ (e : Sym2 V) <;> by_cases hv : v ∈ (e : Sym2 V) <;> simp [hu, hv]
    rw [hite, ite_eq_right_iff.mpr (fun h ↦ (huv h).elim), zero_add]
    by_cases hadj : G.Adj u v
    · let e₀ : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩
      have huniq : ∀ e : G.edgeSet, u ∈ (e : Sym2 V) ∧ v ∈ (e : Sym2 V) ↔ e = e₀ := by
        intro e
        constructor
        · rintro ⟨hu, hv⟩
          exact Subtype.ext (sym2_eq_mk_of_mem_of_ne hu hv huv)
        · rintro rfl
          simp [e₀]
      simp_rw [huniq]
      simp [hadj]
    · have hzero : ∀ e : G.edgeSet, ¬ (u ∈ (e : Sym2 V) ∧ v ∈ (e : Sym2 V)) := by
        rintro e ⟨hu, hv⟩
        have heq : (e : Sym2 V) = s(u, v) := sym2_eq_mk_of_mem_of_ne hu hv huv
        exact hadj (G.mem_edgeSet.mp (heq ▸ e.2))
      simp [hadj, hzero]

/-- For a `k`-regular finite simple graph `G`, `Q * Qᵀ = k • 1 + A(G)`. -/
theorem edgeIncMatrix_mul_transpose_of_isRegularOfDegree [NonAssocSemiring R] {k : ℕ}
    (hk : G.IsRegularOfDegree k) :
    edgeIncMatrix G R * (edgeIncMatrix G R)ᵀ = (k : R) • 1 + G.adjMatrix R := by
  rw [edgeIncMatrix_mul_transpose]
  congr 1
  ext u v
  by_cases huv : u = v <;> simp [hk.degree_eq, huv]

/-- For any finite simple graph `G`, `Qᵀ * Q = 2 • 1 + A(L(G))`. -/
theorem edgeIncMatrix_transpose_mul [NonAssocSemiring R] [DecidableRel G.lineGraph.Adj] :
    (edgeIncMatrix G R)ᵀ * edgeIncMatrix G R = (2 : R) • 1 + G.lineGraph.adjMatrix R := by
  ext e₁ e₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, edgeIncMatrix_apply, mul_ite, mul_one,
    mul_zero, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, adjMatrix_apply]
  by_cases heq : e₁ = e₂
  · subst heq
    have hcol : (∑ v : V, if v ∈ (e₁ : Sym2 V) then (1 : R) else 0) = (2 : R) := by
      simpa [edgeIncMatrix_apply] using sum_edgeIncMatrix_col G R e₁
    have hite_diag :
        (∑ v : V,
          if v ∈ (e₁ : Sym2 V) then (if v ∈ (e₁ : Sym2 V) then (1 : R) else 0) else 0) =
        ∑ v : V, if v ∈ (e₁ : Sym2 V) then (1 : R) else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v ∈ (e₁ : Sym2 V) <;> simp [hv]
    simpa [hite_diag, G.lineGraph.loopless.irrefl e₁] using hcol
  · have hite :
        (∑ v : V,
          if v ∈ (e₂ : Sym2 V) then (if v ∈ (e₁ : Sym2 V) then (1 : R) else 0) else 0) =
        ∑ v : V, if v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) then (1 : R) else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases h1 : v ∈ (e₁ : Sym2 V) <;> by_cases h2 : v ∈ (e₂ : Sym2 V) <;> simp [h1, h2]
    rw [hite]
    simp only [heq, ↓reduceIte, zero_add]
    by_cases hadj : G.lineGraph.Adj e₁ e₂
    · obtain ⟨_, v₀, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.mp hadj
      have huniq : ∀ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) ↔ v = v₀ := by
        intro v
        constructor
        · rintro ⟨h1, h2⟩
          by_contra hne
          have hs1 : (e₁ : Sym2 V) = s(v, v₀) := sym2_eq_mk_of_mem_of_ne h1 hv₁ hne
          have hs2 : (e₂ : Sym2 V) = s(v, v₀) := sym2_eq_mk_of_mem_of_ne h2 hv₂ hne
          exact heq (Subtype.ext (hs1.trans hs2.symm))
        · rintro rfl
          exact ⟨hv₁, hv₂⟩
      simp_rw [huniq]
      simp [hadj]
    · have hzero : ∀ v : V, ¬ (v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) := by
        rintro v ⟨h1, h2⟩
        exact hadj (lineGraph_adj_iff_exists.mpr ⟨heq, v, h1, h2⟩)
      simp [hadj, hzero]

end FiniteInc

end EdgeIncMatrix

/-! ### 2. Kernel Characterization of `-2`-Eigenvectors of `L(G)` -/

section KernelCharacterization

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A real vector `v : G.edgeSet → ℝ` is a `-2`-eigenvector of `G.lineGraph.adjMatrix ℝ` if and
only if it lies in the kernel of `edgeIncMatrix G ℝ`. -/
theorem lineGraph_adjMatrix_mulVec_neg_two_iff [DecidableRel G.lineGraph.Adj]
    (v : G.edgeSet → ℝ) :
    G.lineGraph.adjMatrix ℝ *ᵥ v = (-2 : ℝ) • v ↔ edgeIncMatrix G ℝ *ᵥ v = 0 := by
  have hQ : ((edgeIncMatrix G ℝ)ᵀ * edgeIncMatrix G ℝ) *ᵥ v =
      (2 : ℝ) • v + G.lineGraph.adjMatrix ℝ *ᵥ v := by
    rw [edgeIncMatrix_transpose_mul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  constructor
  · intro hv
    have hzero : ((edgeIncMatrix G ℝ)ᵀ * edgeIncMatrix G ℝ) *ᵥ v = 0 := by
      rw [hQ, hv]
      ext e
      simp [two_mul]
    have hdot : (edgeIncMatrix G ℝ *ᵥ v) ⬝ᵥ (edgeIncMatrix G ℝ *ᵥ v) = 0 := by
      calc (edgeIncMatrix G ℝ *ᵥ v) ⬝ᵥ (edgeIncMatrix G ℝ *ᵥ v)
          = (v ᵥ* (edgeIncMatrix G ℝ)ᵀ) ⬝ᵥ (edgeIncMatrix G ℝ *ᵥ v) := by
              rw [Matrix.vecMul_transpose]
        _ = v ⬝ᵥ ((edgeIncMatrix G ℝ)ᵀ *ᵥ (edgeIncMatrix G ℝ *ᵥ v)) := by
              rw [← Matrix.dotProduct_mulVec]
        _ = v ⬝ᵥ (((edgeIncMatrix G ℝ)ᵀ * edgeIncMatrix G ℝ) *ᵥ v) := by
              rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hzero, dotProduct_zero]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ mul_self_nonneg _).mp hdot |>
      fun h ↦ funext fun u ↦ mul_self_eq_zero.mp (h u (Finset.mem_univ u))
  · intro hv
    have hzero : (2 : ℝ) • v + G.lineGraph.adjMatrix ℝ *ᵥ v = 0 := by
      rw [← hQ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    ext e
    have he := congrFun hzero e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he ⊢
    linarith

end KernelCharacterization

/-! ### 3. Regular Graph Spectral Radius and Eigenvalue Bounds -/

section RegularRadius

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The adjacency spectral radius of a nonempty finite `k`-regular simple graph equals `k`. -/
theorem adjSpectralRadius_eq_of_isRegularOfDegree [Nonempty V] {k : ℕ}
    (hk : G.IsRegularOfDegree k) :
    G.adjSpectralRadius = (k : ℝ) := by
  have hnn : ∀ i j, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [adjMatrix_apply]
    split_ifs <;> norm_num
  have hv : ∀ i : V, 0 < Function.const V (1 : ℝ) i := fun _ ↦ zero_lt_one
  have heig : G.adjMatrix ℝ *ᵥ Function.const V (1 : ℝ) =
      (k : ℝ) • Function.const V (1 : ℝ) := by
    ext v
    simpa [Pi.smul_apply, smul_eq_mul, Function.const_apply] using
      G.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) hk (a := 1) (v := v)
  rw [adjSpectralRadius_def]
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn hv heig

end RegularRadius

section RegularSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The leading adjacency eigenvalue `G.adjEigenvalues ⟨0, Fintype.card_pos⟩` of a nonempty finite
`k`-regular simple graph equals `k`. -/
theorem adjEigenvalues_zero_eq_of_isRegularOfDegree [Nonempty V] {k : ℕ}
    (hk : G.IsRegularOfDegree k) :
    G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = (k : ℝ) := by
  rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero]
  exact adjSpectralRadius_eq_of_isRegularOfDegree G hk

/-- Every real adjacency eigenvalue of a finite `k`-regular simple graph has absolute value at most
`k`. -/
theorem abs_adjEigenvalues_le_of_isRegularOfDegree {k : ℕ} (hk : G.IsRegularOfDegree k)
    (i : Fin (Fintype.card V)) :
    |G.adjEigenvalues i| ≤ (k : ℝ) := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have : Nonempty V := ⟨e i⟩
  have hle := (G.isSymm_adjMatrix (α := ℝ)).abs_eigenvalue_le_realSpectralRadius (e i)
  have heig :
      (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues (e i) =
        G.adjEigenvalues i := by
    simp [Matrix.IsHermitian.eigenvalues, adjEigenvalues_def, e]
  rw [heig, ← adjSpectralRadius_def, adjSpectralRadius_eq_of_isRegularOfDegree G hk] at hle
  exact hle

/-- Every real adjacency eigenvalue of a finite `k`-regular simple graph is at least `-k`. -/
theorem neg_le_adjEigenvalues_of_isRegularOfDegree {k : ℕ} (hk : G.IsRegularOfDegree k)
    (i : Fin (Fintype.card V)) :
    -(k : ℝ) ≤ G.adjEigenvalues i :=
  (abs_le.mp (abs_adjEigenvalues_le_of_isRegularOfDegree G hk i)).1

/-- Every real adjacency eigenvalue of a finite `k`-regular simple graph is at most `k`. -/
theorem adjEigenvalues_le_of_isRegularOfDegree {k : ℕ} (hk : G.IsRegularOfDegree k)
    (i : Fin (Fintype.card V)) :
    G.adjEigenvalues i ≤ (k : ℝ) :=
  (abs_le.mp (abs_adjEigenvalues_le_of_isRegularOfDegree G hk i)).2

/-- For a nonempty finite `k`-regular simple graph, the sum of all adjacency eigenvalues other than
the leading eigenvalue equals `-k`. -/
theorem sum_adjEigenvalues_tail_eq_neg_of_isRegularOfDegree [Nonempty V] {k : ℕ}
    (hk : G.IsRegularOfDegree k) :
    ∑ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩, G.adjEigenvalues i = -(k : ℝ) := by
  have hsum := G.sum_adjEigenvalues_eq_zero
  rw [← Finset.add_sum_erase Finset.univ G.adjEigenvalues
    (Finset.mem_univ ⟨0, Fintype.card_pos⟩), adjEigenvalues_zero_eq_of_isRegularOfDegree G hk]
    at hsum
  linarith

end RegularSpectrum

/-! ### 4. Line-Graph Characteristic Polynomial and Lemma 2.1 -/

section Handshaking

/-- Handshaking edge-count bound: every finite `k`-regular graph with `2 ≤ k` satisfies
`Fintype.card V ≤ Fintype.card G.edgeSet`. -/
theorem card_verts_le_card_edgeSet_of_isRegularOfDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : G.IsRegularOfDegree k) (hk2 : 2 ≤ k) :
    Fintype.card V ≤ Fintype.card G.edgeSet := by
  classical
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, G.degree v = Fintype.card V * k := by
    simp [hk.degree_eq]
  rw [hsum, G.edgeFinset_card] at hhand
  have hle : 2 * Fintype.card V ≤ Fintype.card V * k := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left (Fintype.card V) hk2
  omega

end Handshaking

section LineGraphSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma charpoly_add_smul_one {n : Type*} [Fintype n] [DecidableEq n] {R : Type*}
    [CommRing R] (M : Matrix n n R) (c : R) :
    (M + c • (1 : Matrix n n R)).charpoly = M.charpoly.comp (Polynomial.X - Polynomial.C c) := by
  have hmat : M + c • (1 : Matrix n n R) = M - Matrix.scalar n (-c) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, sub_eq_add_neg]
  rw [hmat, Matrix.charpoly_sub_scalar, map_neg, sub_eq_add_neg]

/-- Universal polynomial identity relating `(G.lineGraph.adjMatrix ℝ).charpoly` and the
shifted adjacency eigenvalues of any finite `k`-regular simple graph `G` (for all `k : ℕ`). -/
theorem charpoly_lineGraph_mul_X_add_two_pow [DecidableRel G.lineGraph.Adj] {k : ℕ}
    (hk : G.IsRegularOfDegree k) :
    (Polynomial.X + Polynomial.C 2) ^ Fintype.card V * (G.lineGraph.adjMatrix ℝ).charpoly =
      (Polynomial.X + Polynomial.C 2) ^ Fintype.card G.edgeSet *
        ∏ i : Fin (Fintype.card V),
          (Polynomial.X - Polynomial.C (G.adjEigenvalues i + (k : ℝ) - 2)) := by
  have hcomm := Matrix.charpoly_mul_comm' (edgeIncMatrix G ℝ)ᵀ (edgeIncMatrix G ℝ)
  rw [edgeIncMatrix_transpose_mul G ℝ, edgeIncMatrix_mul_transpose_of_isRegularOfDegree G ℝ hk,
    add_comm ((2 : ℝ) • 1), charpoly_add_smul_one, add_comm ((k : ℝ) • 1),
    charpoly_add_smul_one, G.charpoly_adjMatrix_real_eq_prod] at hcomm
  have hcomp := congrArg (fun p : ℝ[X] ↦ p.comp (Polynomial.X + Polynomial.C (2 : ℝ))) hcomm
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.C_comp] at hcomp
  have hcomp_line :
      ((G.lineGraph.adjMatrix ℝ).charpoly.comp (Polynomial.X - Polynomial.C (2 : ℝ))).comp
          (Polynomial.X + Polynomial.C (2 : ℝ)) =
        (G.lineGraph.adjMatrix ℝ).charpoly := by
    rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      add_sub_cancel_right, Polynomial.comp_X]
  rw [hcomp_line] at hcomp
  refine hcomp.trans ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [map_sub, map_add]
  ring

/-- Exact factorization of `(G.lineGraph.adjMatrix ℝ).charpoly` for a nonempty finite
`k`-regular simple graph with `2 ≤ k`. -/
theorem charpoly_lineGraph_of_isRegularOfDegree [Nonempty V] [DecidableRel G.lineGraph.Adj]
    {k : ℕ} (hk : G.IsRegularOfDegree k) (hk2 : 2 ≤ k) :
    (G.lineGraph.adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (2 * (k : ℝ) - 2)) *
        (∏ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
          (Polynomial.X - Polynomial.C (G.adjEigenvalues i + (k : ℝ) - 2))) *
        (Polynomial.X + Polynomial.C 2) ^ (Fintype.card G.edgeSet - Fintype.card V) := by
  have hid := charpoly_lineGraph_mul_X_add_two_pow G hk
  have hle := card_verts_le_card_edgeSet_of_isRegularOfDegree G hk hk2
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hprod :
      (∏ i : Fin (Fintype.card V),
          (Polynomial.X - Polynomial.C (G.adjEigenvalues i + (k : ℝ) - 2))) =
        (Polynomial.X - Polynomial.C (2 * (k : ℝ) - 2)) *
          ∏ i ∈ Finset.univ.erase i₀,
            (Polynomial.X - Polynomial.C (G.adjEigenvalues i + (k : ℝ) - 2)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      adjEigenvalues_zero_eq_of_isRegularOfDegree G hk]
    ring_nf
  have hpow :
      (Polynomial.X + Polynomial.C (2 : ℝ)) ^ Fintype.card G.edgeSet =
        (Polynomial.X + Polynomial.C (2 : ℝ)) ^ Fintype.card V *
          (Polynomial.X + Polynomial.C (2 : ℝ)) ^ (Fintype.card G.edgeSet - Fintype.card V) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [hprod, hpow] at hid
  have hreg : (Polynomial.X + Polynomial.C (2 : ℝ)) ^ Fintype.card V ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_add_C_ne_zero 2)
  refine mul_left_cancel₀ hreg (hid.trans ?_)
  ring

/-- Exact multiset of real eigenvalues of `G.lineGraph` for a nonempty finite `k`-regular simple
graph with `2 ≤ k`. -/
theorem roots_charpoly_lineGraph_of_isRegularOfDegree [Nonempty V] [DecidableRel G.lineGraph.Adj]
    {k : ℕ} (hk : G.IsRegularOfDegree k) (hk2 : 2 ≤ k) :
    ((G.lineGraph.adjMatrix ℝ).charpoly).roots =
      {2 * (k : ℝ) - 2} +
        Multiset.map (fun i ↦ G.adjEigenvalues i + (k : ℝ) - 2)
          (Finset.univ.erase ⟨0, Fintype.card_pos⟩).val +
        Multiset.replicate (Fintype.card G.edgeSet - Fintype.card V) (-2) := by
  rw [charpoly_lineGraph_of_isRegularOfDegree G hk hk2]
  have h1 : Polynomial.X - Polynomial.C (2 * (k : ℝ) - 2) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h2 :
      (∏ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
        (Polynomial.X - Polynomial.C (G.adjEigenvalues i + (k : ℝ) - 2))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have h3 : (Polynomial.X + Polynomial.C (2 : ℝ)) ^ (Fintype.card G.edgeSet - Fintype.card V) ≠
      0 :=
    pow_ne_zero _ (Polynomial.X_add_C_ne_zero 2)
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_sub_C,
    Polynomial.roots_prod _ _ h2, Polynomial.roots_pow, Polynomial.roots_X_add_C,
    Multiset.nsmul_singleton]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]

end LineGraphSpectrum

/-! ### 5. Boundary Case `k = 1` (`K₂`) -/

section Boundary

/-- For `K₂ = (⊤ : SimpleGraph (Fin 2))` (`k = 1`), `|E(K₂)| = 1 < 2 = |V(K₂)|`. -/
theorem card_edgeSet_top_fin_two_lt_card_verts :
    Fintype.card (⊤ : SimpleGraph (Fin 2)).edgeSet < Fintype.card (Fin 2) := by
  rw [card_edgeSet, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  decide

/-- For `K₂ = (⊤ : SimpleGraph (Fin 2))` (`k = 1`), the line graph is `K₁` and has adjacency
characteristic polynomial `X`. -/
theorem charpoly_lineGraph_top_fin_two [DecidableRel (⊤ : SimpleGraph (Fin 2)).lineGraph.Adj] :
    ((⊤ : SimpleGraph (Fin 2)).lineGraph.adjMatrix ℝ).charpoly = Polynomial.X := by
  have hcard : Fintype.card (⊤ : SimpleGraph (Fin 2)).edgeSet = 1 := by
    rw [card_edgeSet, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  have hsub : Subsingleton (⊤ : SimpleGraph (Fin 2)).edgeSet :=
    Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have hadj0 : (⊤ : SimpleGraph (Fin 2)).lineGraph.adjMatrix ℝ = 0 := by
    ext e₁ e₂
    rw [Subsingleton.elim e₁ e₂]
    simp
  rw [hadj0, Matrix.charpoly_zero, hcard, pow_one]

end Boundary

end Papers.arxiv_2210_01497
