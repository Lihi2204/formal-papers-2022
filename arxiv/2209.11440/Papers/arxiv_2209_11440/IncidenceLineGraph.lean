module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakshith B. R., B. J. Manjunatha, "Distance
   spectra of some double join of graphs and some new families of distance equienergetic
   graphs", arXiv:2209.11440, https://arxiv.org/abs/2209.11440. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11440.PartitionedMatrix
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Edge-Vertex Incidence Matrices, Line Graph Spectra, and Shared SVD Bases

This module formalizes Lemma 3.1 and Remark 3.2 of Rakshith B. R. and B. J. Manjunatha
(`arXiv:2209.11440`, `Distance_spectra_of_some_double_join.tex:230-240`):

1. **Row and column sums of `M(G)` (`L240`)**: `edgeVertexIncMatrix_mulVec_ones`
   (`M(G) 𝟏_n = 2 𝟏_m`) and `transpose_edgeVertexIncMatrix_mulVec_ones` (`M(G)ᵀ 𝟏_m = deg`).
2. **Lemma 3.1(a) (`L231-233`)**: `edgeVertexIncMatrix_mul_transpose` (`M(G) M(G)ᵀ = A(L(G)) + 2 I`)
   and `transpose_edgeVertexIncMatrix_mul` (`M(G)ᵀ M(G) = A(G) + r I`).
3. **Lemma 3.1(b) (`L234-235`) — Sharp Repaired Theorem + Shared-Carrier Disproof**:
   - `spectrumMultiset_lineGraph_of_isRegularOfDegree` and
     `adjEigenvalues_lineGraph_of_isRegularOfDegree`: for an `r`-regular graph `G` with `2 ≤ r`
     (hence `m ≥ n`), `Spec(L(G))` consists of `λ_i(G) + r - 2` (`i = 1, …, n`) together with
     **`-2`** of multiplicity `m - n`.
   - `not_lemma3_1b_literal_zero_padding`: shared-carrier counterexample on `G = K₄`
     (`⊤ : SimpleGraph (Fin 4)`), disproving the literal `0, …, 0` padding printed on `L235`.
4. **Remark 3.2 (, `L238-240`)**: `exists_incidence_lineGraph_svd` and
   `exists_sharedSVD_of_regularGraph`, constructing the joint SVD `M = U M' Vᵀ` with
   `Y_1 = (1/√n) 𝟏_n` and `X_1 = (1/√m) 𝟏_m` simultaneously diagonalizing
   `a J_m + b I_m + c A(L(G))` and `a' J_n + b' I_n + c' A(G)`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2209_11440

private lemma orth_mul_tr' {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℝ}
    (hU : U ∈ Matrix.orthogonalGroup ι ℝ) : U * Uᵀ = 1 := by
  rwa [← Matrix.mem_orthogonalGroup_iff]

private lemma orth_tr_mul' {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℝ}
    (hU : U ∈ Matrix.orthogonalGroup ι ℝ) : Uᵀ * U = 1 := by
  rwa [← Matrix.mem_orthogonalGroup_iff']

private lemma isHermitian_of_isSymm' {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    M.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hM

/-- Computable `DecidableRel` instance for `SimpleGraph.lineGraph` on finite decidable vertex
types. -/
scoped instance instDecidableRelLineGraphAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : DecidableRel G.lineGraph.Adj := fun e₁ e₂ ↦
  decidable_of_iff (e₁ ≠ e₂ ∧ ∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V))
    SimpleGraph.lineGraph_adj_iff_exists.symm

/-! ### 1. Row sums, column sums, and Lemma 3.1(a) for `edgeVertexIncMatrix` -/

section IncidenceIdentities

/-- Every edge `e ∈ E(G)` of a simple graph `G` is incident to exactly two vertices:
`M(G) 𝟏_n = 2 𝟏_m` (`Distance_spectra_of_some_double_join.tex:240`). -/
theorem edgeVertexIncMatrix_mulVec_ones {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    edgeVertexIncMatrix G ℝ *ᵥ onesVec V = (2 : ℝ) • onesVec G.edgeSet := by
  ext ⟨e, he⟩
  simp only [Matrix.mulVec, dotProduct, edgeVertexIncMatrix_apply, onesVec_apply, mul_one,
    Pi.smul_apply, smul_eq_mul]
  induction e using Sym2.ind with
  | _ u w =>
    have huw : u ≠ w := G.ne_of_adj (G.mem_edgeSet.mp he)
    have hsum :
        (∑ v : V, if v ∈ s(u, w) then (1 : ℝ) else 0) =
          ∑ v ∈ ({u, w} : Finset V), (1 : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff, Finset.mem_insert,
        Finset.mem_singleton]
    rw [hsum, Finset.sum_const, Finset.card_pair huw]
    norm_num

/-- Column sums of `M(G)` equal vertex degrees: `(M(G))ᵀ 𝟏_m = deg`. -/
theorem transpose_edgeVertexIncMatrix_mulVec_ones {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (edgeVertexIncMatrix G ℝ)ᵀ *ᵥ onesVec G.edgeSet = fun v ↦ (G.degree v : ℝ) := by
  ext v
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, onesVec_apply, mul_one,
    edgeVertexIncMatrix_eq_incMatrix]
  have htot : ∑ e : Sym2 V, G.incMatrix ℝ v e = (G.degree v : ℝ) := G.sum_incMatrix_apply
  rw [← htot, ← Fintype.sum_subtype_add_sum_subtype (fun e : Sym2 V ↦ e ∈ G.edgeSet)
    (fun e ↦ G.incMatrix ℝ v e)]
  have hzero : ∑ e : { e : Sym2 V // e ∉ G.edgeSet }, G.incMatrix ℝ v e.1 = 0 := by
    refine Finset.sum_eq_zero fun ⟨e, he_not⟩ _ ↦ ?_
    rw [G.incMatrix_apply_eq_zero_iff]
    intro hinc
    exact he_not (G.incidenceSet_subset v hinc)
  rw [hzero, add_zero]

/-- For an `r`-regular graph `G`, `(M(G))ᵀ 𝟏_m = r 𝟏_n`. -/
theorem transpose_edgeVertexIncMatrix_mulVec_ones_of_regular {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) :
    (edgeVertexIncMatrix G ℝ)ᵀ *ᵥ onesVec G.edgeSet = (r : ℝ) • onesVec V := by
  rw [transpose_edgeVertexIncMatrix_mulVec_ones]
  ext v
  simp only [Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one, hG.degree_eq v]

/-- Handshaking identity `2 |E(G)| = |V(G)| r` for an `r`-regular graph `G`. -/
theorem two_mul_card_edgeSet_eq_card_mul_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) :
    2 * Fintype.card G.edgeSet = Fintype.card V * r := by
  classical
  have h1 :
      onesVec G.edgeSet ⬝ᵥ (edgeVertexIncMatrix G ℝ *ᵥ onesVec V) =
        ((edgeVertexIncMatrix G ℝ)ᵀ *ᵥ onesVec G.edgeSet) ⬝ᵥ onesVec V := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [edgeVertexIncMatrix_mulVec_ones,
    transpose_edgeVertexIncMatrix_mulVec_ones_of_regular hG] at h1
  simp only [dotProduct, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at h1
  have h2 : (2 * Fintype.card G.edgeSet : ℝ) = (Fintype.card V * r : ℝ) := by linarith
  exact_mod_cast h2

/-- Any `r`-regular simple graph with `2 ≤ r` satisfies `|V(G)| ≤ |E(G)|` (`m ≥ n`). -/
theorem card_le_card_edgeSet_of_two_le_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r) :
    Fintype.card V ≤ Fintype.card G.edgeSet := by
  have h2m := two_mul_card_edgeSet_eq_card_mul_degree hG
  have hle : Fintype.card V * 2 ≤ Fintype.card V * r := Nat.mul_le_mul_left _ hr
  omega

/-- Any nonempty `r`-regular simple graph has `r + 1 ≤ |V(G)|`. -/
theorem degree_succ_le_card_of_regular {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V]
    {r : ℕ} (hG : G.IsRegularOfDegree r) :
    r + 1 ≤ Fintype.card V := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hlt : G.degree v₀ < Fintype.card V := G.degree_lt_card_verts v₀
  rw [hG.degree_eq v₀] at hlt
  omega

private lemma eq_of_two_mem_sym2 {V : Type*} {u w x y : V} (hxy : x ≠ y) (hx : x ∈ s(u, w))
    (hy : y ∈ s(u, w)) : s(x, y) = s(u, w) := by
  rw [Sym2.mem_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact False.elim (hxy rfl)
  · rfl
  · exact Sym2.eq_swap
  · exact False.elim (hxy rfl)

/-- **Lemma 3.1(a), first identity** (`Distance_spectra_of_some_double_join.tex:233`):
For every finite simple graph `G`, `M(G) M(G)ᵀ = A(L(G)) + 2 I_m`. -/
theorem edgeVertexIncMatrix_mul_transpose {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    edgeVertexIncMatrix G ℝ * (edgeVertexIncMatrix G ℝ)ᵀ =
      G.lineGraph.adjMatrix ℝ + (2 : ℝ) • 1 := by
  ext e₁ e₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, edgeVertexIncMatrix_apply,
    Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases he : e₁ = e₂
  · subst he
    simp only [G.lineGraph.loopless.irrefl e₁, ↓reduceIte, mul_one, zero_add]
    have hsq :
        (∑ x : V, (if x ∈ (e₁ : Sym2 V) then (1 : ℝ) else 0) *
            if x ∈ (e₁ : Sym2 V) then 1 else 0) =
          ∑ x : V, if x ∈ (e₁ : Sym2 V) then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ (e₁ : Sym2 V) <;> simp [hx]
    rw [hsq]
    have hrow := congrFun (edgeVertexIncMatrix_mulVec_ones G) e₁
    simpa only [Matrix.mulVec, dotProduct, edgeVertexIncMatrix_apply, onesVec_apply, mul_one,
      Pi.smul_apply, smul_eq_mul] using hrow
  · simp only [he, ↓reduceIte, mul_zero, add_zero]
    have hprod :
        (∑ x : V, (if x ∈ (e₁ : Sym2 V) then (1 : ℝ) else 0) *
            if x ∈ (e₂ : Sym2 V) then 1 else 0) =
          ∑ x ∈ Finset.univ.filter (fun x : V ↦ x ∈ (e₁ : Sym2 V) ∧ x ∈ (e₂ : Sym2 V)),
            (1 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h1 : x ∈ (e₁ : Sym2 V) <;> by_cases h2 : x ∈ (e₂ : Sym2 V) <;> simp [h1, h2]
    rw [hprod]
    by_cases hadj : G.lineGraph.Adj e₁ e₂
    · simp only [hadj, ↓reduceIte]
      obtain ⟨_, v₀, hv₀1, hv₀2⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
      have huniq :
          Finset.univ.filter (fun x : V ↦ x ∈ (e₁ : Sym2 V) ∧ x ∈ (e₂ : Sym2 V)) = {v₀} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨hv₀1, hv₀2⟩⟩
        by_contra hne
        rcases e₁ with ⟨s₁, hs₁⟩
        rcases e₂ with ⟨s₂, hs₂⟩
        induction s₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction s₂ using Sym2.ind with
          | _ a₂ b₂ =>
            have eq1 := eq_of_two_mem_sym2 hne hx1 hv₀1
            have eq2 := eq_of_two_mem_sym2 hne hx2 hv₀2
            exact he (Subtype.ext (eq1.symm.trans eq2))
      rw [huniq, Finset.sum_singleton]
    · simp only [hadj, ↓reduceIte]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact False.elim (hadj (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨he, x, hx.1, hx.2⟩))

/-- **Lemma 3.1(a), second identity** (`Distance_spectra_of_some_double_join.tex:233`):
For every `r`-regular graph `G`, `M(G)ᵀ M(G) = A(G) + r I_n`. -/
theorem transpose_edgeVertexIncMatrix_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) :
    (edgeVertexIncMatrix G ℝ)ᵀ * edgeVertexIncMatrix G ℝ =
      G.adjMatrix ℝ + (r : ℝ) • 1 := by
  ext u w
  simp only [Matrix.mul_apply, Matrix.transpose_apply, edgeVertexIncMatrix_apply,
    Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases huw : u = w
  · subst huw
    simp only [G.loopless.irrefl u, ↓reduceIte, mul_one, zero_add]
    have hsq :
        (∑ e : G.edgeSet, (if u ∈ (e : Sym2 V) then (1 : ℝ) else 0) *
            if u ∈ (e : Sym2 V) then 1 else 0) =
          ∑ e : G.edgeSet, if u ∈ (e : Sym2 V) then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hu : u ∈ (e : Sym2 V) <;> simp [hu]
    rw [hsq]
    have hcol := congrFun (transpose_edgeVertexIncMatrix_mulVec_ones_of_regular hG) u
    simpa only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, edgeVertexIncMatrix_apply,
      onesVec_apply, mul_one, Pi.smul_apply, smul_eq_mul] using hcol
  · simp only [huw, ↓reduceIte, mul_zero, add_zero]
    have hprod :
        (∑ e : G.edgeSet, (if u ∈ (e : Sym2 V) then (1 : ℝ) else 0) *
            if w ∈ (e : Sym2 V) then 1 else 0) =
          ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ u ∈ (e : Sym2 V) ∧ w ∈ (e : Sym2 V)),
            (1 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases h1 : u ∈ (e : Sym2 V) <;> by_cases h2 : w ∈ (e : Sym2 V) <;> simp [h1, h2]
    rw [hprod]
    by_cases hadj : G.Adj u w
    · simp only [hadj, ↓reduceIte]
      let e₀ : G.edgeSet := ⟨s(u, w), G.mem_edgeSet.mpr hadj⟩
      have huniq :
          Finset.univ.filter
            (fun e : G.edgeSet ↦ u ∈ (e : Sym2 V) ∧ w ∈ (e : Sym2 V)) = {e₀} := by
        ext ⟨s, hs⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Subtype.mk.injEq, e₀]
        refine ⟨fun ⟨hu_s, hw_s⟩ ↦ ?_, fun h_eq ↦ ?_⟩
        · induction s using Sym2.ind with
          | _ a b => exact (eq_of_two_mem_sym2 huw hu_s hw_s).symm
        · subst h_eq
          simp [Sym2.mem_iff]
      rw [huniq, Finset.sum_singleton]
    · simp only [hadj, ↓reduceIte]
      refine Finset.sum_eq_zero fun ⟨s, hs⟩ hmem ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hs_eq : s = s(u, w) := by
        induction s using Sym2.ind with
        | _ a b => exact (eq_of_two_mem_sym2 huw hmem.1 hmem.2).symm
      rw [hs_eq, G.mem_edgeSet] at hs
      exact False.elim (hadj hs)

end IncidenceIdentities

/-! ### 2. Eigenvalue bounds and sorted Perron eigenbasis for `r`-regular graphs -/

section RegularEigenbasis

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every real adjacency eigenvalue of an `r`-regular graph lies in `[-r, r]`. -/
theorem abs_adjEigenvalues_le_degree {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (i : Fin (Fintype.card V)) :
    |G.adjEigenvalues i| ≤ (r : ℝ) := by
  have hcard_pos : 0 < Fintype.card V := Nat.zero_lt_of_lt i.2
  have _ : Nonempty V := Fintype.card_pos_iff.mp hcard_pos
  have hmem : G.adjEigenvalues i ∈ G.spectrumMultiset := by
    rw [G.spectrumMultiset_eq_map_adjEigenvalues]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_def.mp (Finset.mem_univ i), rfl⟩
  rw [SimpleGraph.mem_spectrumMultiset_iff_exists_eigenvector] at hmem
  obtain ⟨x, hx_ne, hx_eig⟩ := hmem
  rw [SimpleGraph.mem_eigenspace_iff] at hx_eig
  obtain ⟨v₀, _, hv₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun v ↦ |x v|) Finset.univ_nonempty
  have hxv₀_pos : 0 < |x v₀| := by
    by_contra hle
    push Not at hle
    apply hx_ne
    ext v
    exact abs_nonpos_iff.mp ((hv₀_max v (Finset.mem_univ v)).trans hle)
  have heq : |G.adjEigenvalues i| * |x v₀| = |(G.adjMatrix ℝ *ᵥ x) v₀| := by
    rw [hx_eig, Pi.smul_apply, smul_eq_mul, abs_mul]
  have hbound : |(G.adjMatrix ℝ *ᵥ x) v₀| ≤ (r : ℝ) * |x v₀| := by
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
    calc
      |∑ w : V, (if G.Adj v₀ w then (1 : ℝ) else 0) * x w|
          ≤ ∑ w : V, |(if G.Adj v₀ w then (1 : ℝ) else 0) * x w| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w : V, (if G.Adj v₀ w then (1 : ℝ) else 0) * |x v₀| := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            rw [abs_mul]
            by_cases hadj : G.Adj v₀ w
            · simp only [hadj, ↓reduceIte, abs_one, one_mul]
              exact hv₀_max w (Finset.mem_univ w)
            · simp [hadj]
      _ = (∑ w : V, if G.Adj v₀ w then (1 : ℝ) else 0) * |x v₀| := (Finset.sum_mul _ _ _).symm
      _ = (r : ℝ) * |x v₀| := by
            have hdeg : (∑ w : V, if G.Adj v₀ w then (1 : ℝ) else 0) = (G.degree v₀ : ℝ) := by
              rw [← Finset.sum_filter]
              simp only [SimpleGraph.degree, Finset.sum_const, nsmul_eq_mul, mul_one]
              congr 2
              ext w
              simp [SimpleGraph.mem_neighborFinset]
            rw [hdeg, hG.degree_eq v₀]
  exact le_of_mul_le_mul_right (heq.trans_le hbound) hxv₀_pos

/-- Lower bound `-r ≤ G.adjEigenvalues i` for an `r`-regular graph `G`. -/
theorem neg_degree_le_adjEigenvalues {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (i : Fin (Fintype.card V)) :
    -(r : ℝ) ≤ G.adjEigenvalues i :=
  (abs_le.mp (abs_adjEigenvalues_le_degree hG i)).1

/-- Upper bound `G.adjEigenvalues i ≤ r` for an `r`-regular graph `G`. -/
theorem adjEigenvalues_le_degree {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (i : Fin (Fintype.card V)) :
    G.adjEigenvalues i ≤ (r : ℝ) :=
  (abs_le.mp (abs_adjEigenvalues_le_degree hG i)).2

/-- Nonnegativity `0 ≤ G.adjEigenvalues i + r` for an `r`-regular graph `G`. -/
theorem adjEigenvalues_add_degree_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (i : Fin (Fintype.card V)) :
    0 ≤ G.adjEigenvalues i + (r : ℝ) := by
  linarith [neg_degree_le_adjEigenvalues hG i]

/-- For any nonempty `r`-regular graph `G`, the largest real adjacency eigenvalue `λ_1(G)` equals
`r`. -/
theorem adjEigenvalues_zero_eq_degree {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V]
    {r : ℕ} (hG : G.IsRegularOfDegree r) :
    G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = (r : ℝ) := by
  have hle : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ ≤ (r : ℝ) :=
    adjEigenvalues_le_degree hG ⟨0, Fintype.card_pos⟩
  have hmem : (r : ℝ) ∈ G.spectrumMultiset := by
    rw [SimpleGraph.mem_spectrumMultiset_iff_exists_eigenvector]
    refine ⟨onesVec V, ?_, ?_⟩
    · obtain ⟨v₀⟩ := ‹Nonempty V›
      intro h0
      have := congrFun h0 v₀
      simp at this
    · rw [SimpleGraph.mem_eigenspace_iff]
      ext v
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, onesVec_apply, mul_one,
        Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun w ↦ G.Adj v w) = G.neighborFinset v := by
        ext w
        simp [SimpleGraph.mem_neighborFinset]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, G.card_neighborFinset_eq_degree,
        hG.degree_eq v]
  rw [G.spectrumMultiset_eq_map_adjEigenvalues, Multiset.mem_map] at hmem
  obtain ⟨j, _, hj⟩ := hmem
  have hge : (r : ℝ) ≤ G.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
    rw [← hj]
    exact G.adjEigenvalues_antitone (Fin.zero_le j)
  linarith

private lemma eq_of_antitone_of_map_univ_eq :
    ∀ {k : ℕ} {f g : Fin k → ℝ},
      Antitone f → Antitone g →
      Finset.univ.val.map f = Finset.univ.val.map g → f = g
  | 0, f, g, _, _, _ => funext fun i ↦ Fin.elim0 i
  | k + 1, f, g, hf, hg, hmap => by
    have hf0_mem : f 0 ∈ Finset.univ.val.map g := by
      rw [← hmap]
      exact Multiset.mem_map.mpr ⟨(0 : Fin (k + 1)), Finset.mem_def.mp (Finset.mem_univ _), rfl⟩
    have hg0_mem : g 0 ∈ Finset.univ.val.map f := by
      rw [hmap]
      exact Multiset.mem_map.mpr ⟨(0 : Fin (k + 1)), Finset.mem_def.mp (Finset.mem_univ _), rfl⟩
    obtain ⟨j₁, _, hj₁⟩ := Multiset.mem_map.mp hf0_mem
    obtain ⟨j₂, _, hj₂⟩ := Multiset.mem_map.mp hg0_mem
    have h0_eq : f 0 = g 0 := le_antisymm
      (hj₁.symm.trans_le (hg (Fin.zero_le j₁)))
      (hj₂.symm.trans_le (hf (Fin.zero_le j₂)))
    have hval_succ : ∀ h : Fin (k + 1) → ℝ,
        Finset.univ.val.map h = h 0 ::ₘ Finset.univ.val.map (fun i : Fin k ↦ h i.succ) := by
      intro h
      have hprod :
          ∏ i : Fin (k + 1), (Polynomial.X - Polynomial.C (h i)) =
            (Polynomial.X - Polynomial.C (h 0)) *
              ∏ i : Fin k, (Polynomial.X - Polynomial.C (h i.succ)) :=
        Fin.prod_univ_succ _
      have hm_all : (∏ i : Fin (k + 1), (Polynomial.X - Polynomial.C (h i))).Monic :=
        Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hm_tail : (∏ i : Fin k, (Polynomial.X - Polynomial.C (h i.succ))).Monic :=
        Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hr1 : (∏ i : Fin (k + 1), (Polynomial.X - Polynomial.C (h i))).roots =
          Finset.univ.val.map h := by
        rw [Polynomial.roots_prod _ _ hm_all.ne_zero]
        simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      have hr2 : (∏ i : Fin k, (Polynomial.X - Polynomial.C (h i.succ))).roots =
          Finset.univ.val.map (fun i : Fin k ↦ h i.succ) := by
        rw [Polynomial.roots_prod _ _ hm_tail.ne_zero]
        simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      rw [← hr1, hprod, Polynomial.roots_mul ((Polynomial.monic_X_sub_C _).mul hm_tail).ne_zero,
        Polynomial.roots_X_sub_C, hr2, Multiset.singleton_add]
    have htail_map :
        Finset.univ.val.map (fun i : Fin k ↦ f i.succ) =
          Finset.univ.val.map (fun i : Fin k ↦ g i.succ) := by
      rw [hval_succ f, hval_succ g, h0_eq] at hmap
      exact (Multiset.cons_inj_right (g 0)).mp hmap
    have hf_tail : Antitone (fun i : Fin k ↦ f i.succ) :=
      fun _ _ hij ↦ hf (Fin.succ_le_succ_iff.mpr hij)
    have hg_tail : Antitone (fun i : Fin k ↦ g i.succ) :=
      fun _ _ hij ↦ hg (Fin.succ_le_succ_iff.mpr hij)
    have htail_eq := eq_of_antitone_of_map_univ_eq hf_tail hg_tail htail_map
    funext i
    cases i using Fin.cases with
    | zero => exact h0_eq
    | succ j => exact congrFun htail_eq j

/-- Every nonempty `r`-regular graph `G` (`eV : Fin n ≃ V`, `0 < n`) admits an orthogonal matrix
`V_orth ∈ O(n)` with first column `(1 / √n) 𝟏_n` diagonalizing `(G.adjMatrix ℝ)` in non-increasing
eigenvalue order `G.adjEigenvalues`. -/
theorem exists_sorted_orthogonal_eigenbasis_regular {n : ℕ} (hn : 0 < n)
    {G : SimpleGraph V} [DecidableRel G.Adj] (eV : Fin n ≃ V) (hc : Fintype.card V = n)
    {r : ℕ} (hG : G.IsRegularOfDegree r) :
    ∃ V_orth : Matrix (Fin n) (Fin n) ℝ,
      V_orth ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      (fun x ↦ V_orth x ⟨0, hn⟩) = ((1 : ℝ) / Real.sqrt n) • onesVec (Fin n) ∧
      (G.adjMatrix ℝ).reindex eV.symm eV.symm =
        V_orth * Matrix.diagonal (fun j : Fin n ↦ G.adjEigenvalues (finCongr hc.symm j)) *
          V_orthᵀ := by
  let A_mat : Matrix (Fin n) (Fin n) ℝ := (G.adjMatrix ℝ).reindex eV.symm eV.symm
  have hA_symm : A_mat.IsSymm := by
    ext i j
    simp [A_mat, SimpleGraph.adjMatrix_apply, G.adj_comm]
  have hA_row : IsConstRowSumSymm A_mat r := by
    refine ⟨hA_symm, ?_⟩
    ext i
    simp only [A_mat, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Equiv.symm_symm,
      Matrix.submatrix_apply, onesVec_apply, mul_one, Pi.smul_apply, smul_eq_mul]
    rw [Equiv.sum_comp eV (fun w ↦ G.adjMatrix ℝ (eV i) w)]
    simp only [SimpleGraph.adjMatrix_apply]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun w ↦ G.Adj (eV i) w) = G.neighborFinset (eV i) := by
      ext w
      simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, G.card_neighborFinset_eq_degree,
      hG.degree_eq (eV i)]
  obtain ⟨V₀, bEig₀, hV₀_orth, hV₀_col0, hbEig₀_0, hA_eq₀⟩ :=
    exists_orthogonal_diag_of_isConstRowSumSymm hn hA_row
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let tailFn : Fin n' → OrderDual ℝ := fun i ↦ OrderDual.toDual (bEig₀ i.succ)
  let σ_tail : Equiv.Perm (Fin n') := Tuple.sort tailFn
  let π : Equiv.Perm (Fin n'.succ) :=
    { toFun := Fin.cases 0 (fun i ↦ (σ_tail i).succ)
      invFun := Fin.cases 0 (fun i ↦ (σ_tail.symm i).succ)
      left_inv := fun x ↦ by cases x using Fin.cases <;> simp
      right_inv := fun x ↦ by cases x using Fin.cases <;> simp }
  let V_orth : Matrix (Fin n'.succ) (Fin n'.succ) ℝ := Matrix.of fun x j ↦ V₀ x (π j)
  let bEig : Fin n'.succ → ℝ := fun j ↦ bEig₀ (π j)
  have hV_orth : V_orth ∈ Matrix.orthogonalGroup (Fin n'.succ) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    have h1 := congrFun (congrFun (orth_tr_mul' hV₀_orth) (π i)) (π j)
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, V_orth, Matrix.of_apply,
      Matrix.one_apply, π.injective.eq_iff] using h1
  have hV_col0 :
      (fun x ↦ V_orth x ⟨0, hn⟩) =
        ((1 : ℝ) / Real.sqrt (n'.succ : ℕ)) • onesVec (Fin n'.succ) := by
    have h0_eq : (⟨0, hn⟩ : Fin n'.succ) = 0 := rfl
    have hπ0 : π ⟨0, hn⟩ = ⟨0, hn⟩ := by rw [h0_eq]; rfl
    simpa only [V_orth, Matrix.of_apply, hπ0] using hV₀_col0
  have hA_eq : A_mat = V_orth * Matrix.diagonal bEig * V_orthᵀ := by
    rw [hA_eq₀]
    ext x y
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, V_orth,
      Matrix.of_apply, bEig, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (Equiv.sum_comp π (fun j ↦ V₀ x j * bEig₀ j * V₀ y j)).symm
  have hA_cp : A_mat.charpoly = ∏ j : Fin n'.succ, (Polynomial.X - Polynomial.C (bEig j)) := by
    have hconj : V_orthᵀ * A_mat * V_orth = Matrix.diagonal bEig := by
      calc
        V_orthᵀ * A_mat * V_orth
            = (V_orthᵀ * V_orth) * Matrix.diagonal bEig * (V_orthᵀ * V_orth) := by
              rw [hA_eq]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal bEig := by
              rw [orth_tr_mul' hV_orth, Matrix.one_mul, Matrix.mul_one]
    have hcp1 : (V_orthᵀ * A_mat * V_orth).charpoly = A_mat.charpoly := by
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc V_orth V_orthᵀ A_mat,
        orth_mul_tr' hV_orth, Matrix.one_mul]
    rw [← hcp1, hconj, Matrix.charpoly_diagonal]
  have hmap_eq :
      Finset.univ.val.map bEig =
        Finset.univ.val.map (fun j : Fin n'.succ ↦ G.adjEigenvalues (finCongr hc.symm j)) := by
    have hm1 : (∏ j : Fin n'.succ, (Polynomial.X - Polynomial.C (bEig j))).Monic :=
      Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hroots1 : A_mat.charpoly.roots = Finset.univ.val.map bEig := by
      rw [hA_cp, Polynomial.roots_prod _ _ hm1.ne_zero]
      simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    have hroots2 : A_mat.charpoly.roots = G.spectrumMultiset := by
      simp only [A_mat, Matrix.charpoly_reindex]
      rw [G.roots_charpoly_adjMatrix_real, G.spectrumMultiset_eq_map_adjEigenvalues]
    rw [← hroots1, hroots2, G.spectrumMultiset_eq_map_adjEigenvalues]
    ext z
    simp only [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
    apply Finset.card_bij (fun j _ ↦ finCongr hc j)
    · intro j hj; simpa using hj
    · intro _ _ _ _ h; exact (finCongr hc).injective h
    · intro k hk; refine ⟨finCongr hc.symm k, by simpa using hk, by simp⟩
  have hbEig_le_r : ∀ j : Fin n'.succ, bEig j ≤ (r : ℝ) := by
    intro j
    have hmem : bEig j ∈ Finset.univ.val.map
        (fun k : Fin n'.succ ↦ G.adjEigenvalues (finCongr hc.symm k)) := by
      rw [← hmap_eq]
      exact Multiset.mem_map.mpr ⟨j, Finset.mem_def.mp (Finset.mem_univ j), rfl⟩
    obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp hmem
    rw [← hk]
    exact adjEigenvalues_le_degree hG (finCongr hc.symm k)
  have hbEig_anti : Antitone bEig := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      have hb0 : bEig 0 = (r : ℝ) := by simpa [bEig, π] using hbEig₀_0
      rw [hb0]; exact hbEig_le_r j
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (Nat.not_le_of_gt (Fin.succ_pos i'))
      | succ j' =>
        have hmono : Monotone (tailFn ∘ σ_tail) := Tuple.monotone_sort tailFn
        exact hmono (Fin.succ_le_succ_iff.mp hij)
  have hadj_anti : Antitone (fun j : Fin n'.succ ↦ G.adjEigenvalues (finCongr hc.symm j)) :=
    fun _ _ hij ↦ G.adjEigenvalues_antitone (by simpa using hij)
  have hb_eq : bEig = fun j : Fin n'.succ ↦ G.adjEigenvalues (finCongr hc.symm j) :=
    eq_of_antitone_of_map_univ_eq hbEig_anti hadj_anti hmap_eq
  dsimp only [A_mat] at hA_eq
  exact ⟨V_orth, hV_orth, hV_col0, by rw [← hb_eq, hA_eq]⟩

end RegularEigenbasis

/-! ### 3. Orthonormal subspace completion and Joint SVD (Remark 3.2 & Lemma 3.1(b)) -/

section JointSVDAndLineGraph

/-- Extends a partial orthonormal family `{xRaw j | j ∈ S}` (`S ⊆ Fin n`, `n ≤ m`) to an orthogonal
matrix `U ∈ O(m)` whose remaining columns are orthogonal to every `xRaw j` (`j ∈ S`). -/
private lemma extend_partial_orthonormal_to_orthogonalGroup {m n : ℕ} (hmn : n ≤ m)
    (S : Finset (Fin n)) (xRaw : Fin n → (Fin m → ℝ))
    (hx_orth : ∀ j₁ ∈ S, ∀ j₂ ∈ S, xRaw j₁ ⬝ᵥ xRaw j₂ = if j₁ = j₂ then 1 else 0) :
    ∃ U : Matrix (Fin m) (Fin m) ℝ,
      U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      (∀ j ∈ S, (fun x ↦ U x ⟨j.1, lt_of_lt_of_le j.2 hmn⟩) = xRaw j) ∧
      (∀ i : Fin m, (∀ hlt : i.1 < n, (⟨i.1, hlt⟩ : Fin n) ∉ S) →
        ∀ j ∈ S, xRaw j ⬝ᵥ (fun x ↦ U x i) = 0) := by
  let P_S : Matrix (Fin m) (Fin m) ℝ := ∑ j ∈ S, Matrix.vecMulVec (xRaw j) (xRaw j)
  have hPS_symm : P_S.IsSymm := by
    ext x y
    simp only [P_S, Matrix.transpose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]
  let hH : P_S.IsHermitian := isHermitian_of_isSymm' hPS_symm
  let Q : Matrix (Fin m) (Fin m) ℝ := (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  let μ : Fin m → ℝ := hH.eigenvalues
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ := hH.eigenvectorUnitary.property
  have hPS_spec : P_S = Q * Matrix.diagonal μ * Qᵀ := by
    have hs := hH.spectral_theorem
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hPS_mul_Q : P_S * Q = Q * Matrix.diagonal μ := by
    rw [hPS_spec, Matrix.mul_assoc, orth_tr_mul' hQ_orth, Matrix.mul_one]
  let zCol : Fin m → (Fin m → ℝ) := fun k x ↦ Q x k
  have hz_eig : ∀ k : Fin m, P_S *ᵥ zCol k = μ k • zCol k := by
    intro k
    ext x
    have h1 := congrFun (congrFun hPS_mul_Q x) k
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, zCol, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
      mul_comm (μ k)] using h1
  have hz_dot : ∀ k₁ k₂ : Fin m, zCol k₁ ⬝ᵥ zCol k₂ = if k₁ = k₂ then 1 else 0 := by
    intro k₁ k₂
    have h1 := congrFun (congrFun (orth_tr_mul' hQ_orth) k₁) k₂
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct, zCol]
      using h1
  have hPS_mulVec : ∀ w : Fin m → ℝ, P_S *ᵥ w = ∑ j ∈ S, (xRaw j ⬝ᵥ w) • xRaw j := by
    intro w
    ext x
    simp only [P_S, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  have hPS_xRaw : ∀ j ∈ S, P_S *ᵥ xRaw j = xRaw j := by
    intro j hj
    rw [hPS_mulVec, Finset.sum_eq_single j]
    · rw [hx_orth j hj j hj]
      simp
    · intro j' hj' hne
      rw [hx_orth j' hj' j hj]
      simp [hne]
    · intro hnot
      exact False.elim (hnot hj)
  have hPS_idem : P_S * P_S = P_S := by
    ext x y
    have hcol : (P_S *ᵥ fun r ↦ P_S r y) x = P_S x y := by
      have hy : (fun r ↦ P_S r y) = ∑ j ∈ S, xRaw j y • xRaw j := by
        ext r
        simp [P_S, Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.sum_apply, mul_comm]
      rw [hy, Matrix.mulVec_sum]
      have h2 : ∑ j ∈ S, P_S *ᵥ (xRaw j y • xRaw j) = ∑ j ∈ S, xRaw j y • xRaw j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Matrix.mulVec_smul, hPS_xRaw j hj]
      rw [h2, ← hy]
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hcol
  have hμ_01 : ∀ k : Fin m, μ k = 0 ∨ μ k = 1 := by
    intro k
    have h1 : (P_S * P_S) *ᵥ zCol k = μ k ^ 2 • zCol k := by
      rw [← Matrix.mulVec_mulVec, hz_eig k, Matrix.mulVec_smul, hz_eig k, smul_smul, sq]
    rw [hPS_idem, hz_eig k] at h1
    have h2 : (μ k ^ 2 - μ k) * (zCol k ⬝ᵥ zCol k) = 0 := by
      have hd := congrArg (fun v ↦ v ⬝ᵥ zCol k) h1
      simp only [smul_dotProduct, smul_eq_mul] at hd
      linarith
    rw [hz_dot k k] at h2
    simp only [↓reduceIte, mul_one, sub_eq_zero] at h2
    have h3 : μ k * (μ k - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1')
  -- Trace equality gives cardinality of `{k | μ k = 0}`
  have htr1 : P_S.trace = (S.card : ℝ) := by
    simp only [Matrix.trace, Matrix.diag, P_S, Matrix.sum_apply, Matrix.vecMulVec_apply]
    rw [Finset.sum_comm]
    have hsum : ∑ j ∈ S, ∑ x : Fin m, xRaw j x * xRaw j x = ∑ _j ∈ S, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simpa only [dotProduct, ↓reduceIte] using hx_orth j hj j hj
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
  have htr2 : P_S.trace = ∑ k : Fin m, μ k := by
    rw [hPS_spec, Matrix.trace_mul_comm, ← Matrix.mul_assoc Qᵀ Q, orth_tr_mul' hQ_orth,
      Matrix.one_mul, Matrix.trace_diagonal]
  let K₁ : Finset (Fin m) := Finset.univ.filter fun k ↦ μ k = 1
  let K₀ : Finset (Fin m) := Finset.univ.filter fun k ↦ μ k = 0
  have hsum_μ : ∑ k : Fin m, μ k = (K₁.card : ℝ) := by
    have hpart : (Finset.univ : Finset (Fin m)) = K₁ ∪ K₀ := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, K₁, K₀, true_iff]
      exact (hμ_01 k).symm
    have hdisj : Disjoint K₁ K₀ := by
      rw [Finset.disjoint_filter]
      intro _ h1 h0
      linarith
    rw [hpart, Finset.sum_union hdisj]
    have hs1 : ∑ k ∈ K₁, μ k = (K₁.card : ℝ) := by
      have : ∑ k ∈ K₁, μ k = ∑ _k ∈ K₁, (1 : ℝ) :=
        Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.mp hk).2
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hs0 : ∑ k ∈ K₀, μ k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ (Finset.mem_filter.mp hk).2
    rw [hs1, hs0, add_zero]
  have hK₁_card : K₁.card = S.card := by
    have : (K₁.card : ℝ) = (S.card : ℝ) := by linarith
    exact_mod_cast this
  have hK_compl : K₀ = Finset.univ \ K₁ := by
    ext k
    simp only [K₀, K₁, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    rcases hμ_01 k with h0 | h1
    · simp [h0]
    · simp [h1]
  have hS_le_m : S.card ≤ m :=
    (Finset.card_le_univ S).trans (by rw [Fintype.card_fin]; exact hmn)
  have hK₀_card : K₀.card = m - S.card := by
    rw [hK_compl, Finset.card_sdiff_of_subset (Finset.subset_univ K₁), Finset.card_univ,
      Fintype.card_fin, hK₁_card]
  let emb : Fin n ↪ Fin m := ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hmn⟩, fun j₁ j₂ h ↦ by
    ext; exact Fin.mk.inj h⟩
  let I_act : Finset (Fin m) := S.map emb
  let I_rest : Finset (Fin m) := Finset.univ \ I_act
  have hI_rest_card : I_rest.card = K₀.card := by
    rw [hK₀_card, Finset.card_sdiff_of_subset (Finset.subset_univ I_act), Finset.card_univ,
      Fintype.card_fin, Finset.card_map]
  let φ : { i : Fin m // i ∈ I_rest } ≃ { k : Fin m // k ∈ K₀ } :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hI_rest_card])
  have hmem_act_iff : ∀ i : Fin m, i ∈ I_act ↔ ∃ hlt : i.1 < n, (⟨i.1, hlt⟩ : Fin n) ∈ S := by
    intro i
    simp only [I_act, Finset.mem_map, emb]
    refine ⟨fun ⟨j, hjS, hjeq⟩ ↦ ?_, fun ⟨hlt, hjS⟩ ↦ ⟨⟨i.1, hlt⟩, hjS, Fin.ext rfl⟩⟩
    have hi_eq : j.1 = i.1 := congrArg Fin.val hjeq
    have hlt : i.1 < n := by omega
    have hj_eq : (⟨i.1, hlt⟩ : Fin n) = j := Fin.ext hi_eq.symm
    refine ⟨hlt, ?_⟩
    rw [hj_eq]
    exact hjS
  let uCol : Fin m → (Fin m → ℝ) := fun i ↦
    if hi : i ∈ I_act then
      xRaw ⟨i.1, ((hmem_act_iff i).mp hi).1⟩
    else
      zCol (φ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
  have hz_orth_xRaw : ∀ k ∈ K₀, ∀ j ∈ S, xRaw j ⬝ᵥ zCol k = 0 := by
    intro k hk₀ j hjS
    have hμ0 : μ k = 0 := (Finset.mem_filter.mp hk₀).2
    have hPz0 : P_S *ᵥ zCol k = 0 := by rw [hz_eig k, hμ0, zero_smul]
    have hsum0 : ∑ j' ∈ S, (xRaw j' ⬝ᵥ zCol k) ^ 2 = 0 := by
      have hd := congrArg (fun v ↦ zCol k ⬝ᵥ v) hPz0
      rw [hPS_mulVec, dotProduct_zero, dotProduct_sum] at hd
      simpa only [dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm (zCol k), sq]
        using hd
    have hsq0 : (xRaw j ⬝ᵥ zCol k) ^ 2 = 0 :=
      le_antisymm
        ((Finset.single_le_sum (fun j' _ ↦ sq_nonneg (xRaw j' ⬝ᵥ zCol k)) hjS).trans hsum0.le)
        (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  let U : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun x i ↦ uCol i x
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i₁ i₂
    change uCol i₁ ⬝ᵥ uCol i₂ = if i₁ = i₂ then 1 else 0
    by_cases h1 : i₁ ∈ I_act <;> by_cases h2 : i₂ ∈ I_act
    · simp only [uCol, h1, h2, ↓reduceDIte]
      have hj1 := ((hmem_act_iff i₁).mp h1).2
      have hj2 := ((hmem_act_iff i₂).mp h2).2
      rw [hx_orth _ hj1 _ hj2]
      simp [Fin.ext_iff]
    · simp only [uCol, h1, h2, ↓reduceDIte]
      have hj1 := ((hmem_act_iff i₁).mp h1).2
      have hk2 := (φ ⟨i₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₂, h2⟩⟩).2
      have hne : i₁ ≠ i₂ := fun h ↦ h2 (h ▸ h1)
      rw [hz_orth_xRaw _ hk2 _ hj1]
      simp [hne]
    · simp only [uCol, h1, h2, ↓reduceDIte]
      have hk1 := (φ ⟨i₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₁, h1⟩⟩).2
      have hj2 := ((hmem_act_iff i₂).mp h2).2
      have hne : i₁ ≠ i₂ := fun h ↦ h1 (h ▸ h2)
      rw [dotProduct_comm, hz_orth_xRaw _ hk1 _ hj2]
      simp [hne]
    · simp only [uCol, h1, h2, ↓reduceDIte, hz_dot, Subtype.val_inj, φ.injective.eq_iff,
        Subtype.mk.injEq]
  refine ⟨U, hU_orth, ?_, ?_⟩
  · intro j hjS
    have hi_act : (⟨j.1, lt_of_lt_of_le j.2 hmn⟩ : Fin m) ∈ I_act :=
      (hmem_act_iff _).mpr ⟨j.2, hjS⟩
    ext x
    simp only [U, Matrix.of_apply, uCol, hi_act, ↓reduceDIte]
  · intro i hi_not j hjS
    have hi_nact : i ∉ I_act := by
      intro hmem
      obtain ⟨hlt, hj'⟩ := (hmem_act_iff i).mp hmem
      exact hi_not hlt hj'
    simp only [U, Matrix.of_apply, uCol, hi_nact, ↓reduceDIte]
    exact hz_orth_xRaw _ (φ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi_nact⟩⟩).2 j hjS

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Core joint SVD theorem (Remark 3.2, )**
(`Distance_spectra_of_some_double_join.tex:238-240`):
For any nonempty `r`-regular graph `G` with `2 ≤ r` (`n = |V(G)|`, `m = |E(G)|`, so `0 < n ≤ m`),
there exist orthogonal matrices `U ∈ O(m)` and `V_orth ∈ O(n)` with first columns `(1/√m) 𝟏_m` and
`(1/√n) 𝟏_n` simultaneously diagonalizing `A(G)`, `M(G)`, and `A(L(G))`. -/
theorem exists_incidence_lineGraph_svd {m n : ℕ} (hn : 0 < n)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (eE : Fin m ≃ G.edgeSet) (eV : Fin n ≃ V)
    (hcE : Fintype.card G.edgeSet = m) (hcV : Fintype.card V = n)
    {r : ℕ} (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r) :
    let hmn : n ≤ m := hcV ▸ hcE ▸ card_le_card_edgeSet_of_two_le_degree hG hr
    let hm : 0 < m := lt_of_lt_of_le hn hmn
    let lamG : Fin n → ℝ := fun j ↦ G.adjEigenvalues (finCongr hcV.symm j)
    let lamL : Fin m → ℝ := fun i ↦ if h : i.1 < n then lamG ⟨i.1, h⟩ + (r : ℝ) - 2 else -2
    ∃ (U : Matrix (Fin m) (Fin m) ℝ) (V_orth : Matrix (Fin n) (Fin n) ℝ),
      U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      V_orth ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      (fun x ↦ U x ⟨0, hm⟩) = ((1 : ℝ) / Real.sqrt m) • onesVec (Fin m) ∧
      (fun y ↦ V_orth y ⟨0, hn⟩) = ((1 : ℝ) / Real.sqrt n) • onesVec (Fin n) ∧
      (G.adjMatrix ℝ).reindex eV.symm eV.symm = V_orth * Matrix.diagonal lamG * V_orthᵀ ∧
      (edgeVertexIncMatrix G ℝ).reindex eE.symm eV.symm =
        U * rectDiag m n (fun j ↦ Real.sqrt (lamG j + (r : ℝ))) * V_orthᵀ ∧
      (G.lineGraph.adjMatrix ℝ).reindex eE.symm eE.symm = U * Matrix.diagonal lamL * Uᵀ := by
  intro hmn hm lamG lamL
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (hcV ▸ hn)
  obtain ⟨V_orth, hV_orth, hV_col0, hA_eq⟩ :=
    exists_sorted_orthogonal_eigenbasis_regular hn eV hcV hG
  let M₀ : Matrix (Fin m) (Fin n) ℝ := (edgeVertexIncMatrix G ℝ).reindex eE.symm eV.symm
  let L_mat : Matrix (Fin m) (Fin m) ℝ := (G.lineGraph.adjMatrix ℝ).reindex eE.symm eE.symm
  let A_mat : Matrix (Fin n) (Fin n) ℝ := (G.adjMatrix ℝ).reindex eV.symm eV.symm
  have hMtM : M₀ᵀ * M₀ = A_mat + (r : ℝ) • 1 := by
    ext j₁ j₂
    have h1 := congrFun (congrFun (transpose_edgeVertexIncMatrix_mul hG) (eV j₁)) (eV j₂)
    simp only [M₀, A_mat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
      Equiv.symm_symm, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, eV.injective.eq_iff] at h1 ⊢
    rw [← h1]
    exact Equiv.sum_comp eE (fun e ↦ edgeVertexIncMatrix G ℝ e (eV j₁) *
      edgeVertexIncMatrix G ℝ e (eV j₂))
  have hMMt : M₀ * M₀ᵀ = L_mat + (2 : ℝ) • 1 := by
    ext i₁ i₂
    have h1 := congrFun (congrFun (edgeVertexIncMatrix_mul_transpose G) (eE i₁)) (eE i₂)
    simp only [M₀, L_mat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
      Equiv.symm_symm, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, eE.injective.eq_iff] at h1 ⊢
    rw [← h1]
    exact Equiv.sum_comp eV (fun v ↦ edgeVertexIncMatrix G ℝ (eE i₁) v *
      edgeVertexIncMatrix G ℝ (eE i₂) v)
  have hM₀_ones : M₀ *ᵥ onesVec (Fin n) = (2 : ℝ) • onesVec (Fin m) := by
    ext i
    have h1 := congrFun (edgeVertexIncMatrix_mulVec_ones G) (eE i)
    simp only [M₀, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Equiv.symm_symm,
      Matrix.submatrix_apply, onesVec_apply, mul_one, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [← h1]
    exact Equiv.sum_comp eV (fun v ↦ edgeVertexIncMatrix G ℝ (eE i) v)
  let yCol : Fin n → (Fin n → ℝ) := fun j y ↦ V_orth y j
  have hy_dot : ∀ j₁ j₂ : Fin n, yCol j₁ ⬝ᵥ yCol j₂ = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    have h1 := congrFun (congrFun (orth_tr_mul' hV_orth) j₁) j₂
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct, yCol]
      using h1
  have hMtM_y : ∀ j : Fin n, (M₀ᵀ * M₀) *ᵥ yCol j = (lamG j + (r : ℝ)) • yCol j := by
    intro j
    have hAV : A_mat * V_orth = V_orth * Matrix.diagonal lamG := by
      change (G.adjMatrix ℝ).reindex eV.symm eV.symm * V_orth = V_orth * Matrix.diagonal lamG
      rw [hA_eq, Matrix.mul_assoc, orth_tr_mul' hV_orth, Matrix.mul_one]
    have hAy : A_mat *ᵥ yCol j = lamG j • yCol j := by
      ext x
      have hx := congrFun (congrFun hAV x) j
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, yCol, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply,
        smul_eq_mul, mul_comm (lamG j)] using hx
    rw [hMtM, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAy, add_smul]
  have hlamG_nn : ∀ j : Fin n, 0 ≤ lamG j + (r : ℝ) :=
    fun j ↦ adjEigenvalues_add_degree_nonneg hG (finCongr hcV.symm j)
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ 0 < lamG j + (r : ℝ)
  have hlamG0 : lamG ⟨0, hn⟩ = (r : ℝ) := by
    have hidx : finCongr hcV.symm ⟨0, hn⟩ = ⟨0, Fintype.card_pos⟩ := Fin.ext rfl
    simp only [lamG, hidx, adjEigenvalues_zero_eq_degree hG]
  have hzN_mem_S : (⟨0, hn⟩ : Fin n) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hlamG0]
    have : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
    linarith
  let xRaw : Fin n → (Fin m → ℝ) := fun j ↦
    if j ∈ S then ((1 : ℝ) / Real.sqrt (lamG j + (r : ℝ))) • (M₀ *ᵥ yCol j) else 0
  have hxRaw_dot : ∀ j₁ ∈ S, ∀ j₂ ∈ S,
      xRaw j₁ ⬝ᵥ xRaw j₂ = if j₁ = j₂ then 1 else 0 := by
    intro j₁ hj₁ j₂ hj₂
    have hp₁ : 0 < lamG j₁ + (r : ℝ) := (Finset.mem_filter.mp hj₁).2
    simp only [xRaw, hj₁, hj₂, ↓reduceIte, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hinner : (M₀ *ᵥ yCol j₁) ⬝ᵥ (M₀ *ᵥ yCol j₂) =
        (lamG j₂ + (r : ℝ)) * (if j₁ = j₂ then 1 else 0) := by
      calc
        (M₀ *ᵥ yCol j₁) ⬝ᵥ (M₀ *ᵥ yCol j₂)
            = ((M₀ *ᵥ yCol j₁) ᵥ* M₀) ⬝ᵥ yCol j₂ := Matrix.dotProduct_mulVec _ _ _
        _ = (M₀ᵀ *ᵥ (M₀ *ᵥ yCol j₁)) ⬝ᵥ yCol j₂ := by rw [← Matrix.mulVec_transpose]
        _ = ((M₀ᵀ * M₀) *ᵥ yCol j₁) ⬝ᵥ yCol j₂ := by rw [Matrix.mulVec_mulVec]
        _ = (lamG j₁ + (r : ℝ)) * (yCol j₁ ⬝ᵥ yCol j₂) := by
              rw [hMtM_y j₁, smul_dotProduct, smul_eq_mul]
        _ = (lamG j₂ + (r : ℝ)) * (if j₁ = j₂ then 1 else 0) := by
              rw [hy_dot]
              by_cases h12 : j₁ = j₂ <;> simp [h12]
    rw [hinner]
    by_cases h12 : j₁ = j₂
    · subst h12
      simp only [↓reduceIte, mul_one, one_div]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp₁.le, inv_mul_cancel₀ hp₁.ne']
    · simp [h12]
  obtain ⟨U, hU_orth, hU_act, hU_rest⟩ :=
    extend_partial_orthonormal_to_orthogonalGroup hmn S xRaw hxRaw_dot
  -- 1. First column of `U` is `(1 / √m) 𝟏_m`
  have hU_col0 : (fun x ↦ U x ⟨0, hm⟩) = ((1 : ℝ) / Real.sqrt m) • onesVec (Fin m) := by
    have hact0 := hU_act ⟨0, hn⟩ hzN_mem_S
    rw [hact0]
    simp only [xRaw, hzN_mem_S, ↓reduceIte, hlamG0]
    have hy0 : yCol ⟨0, hn⟩ = ((1 : ℝ) / Real.sqrt n) • onesVec (Fin n) := hV_col0
    rw [hy0, Matrix.mulVec_smul, hM₀_ones, smul_smul, smul_smul]
    congr 1
    have h2m : 2 * m = n * r := by
      rw [← hcE, ← hcV]
      exact two_mul_card_edgeSet_eq_card_mul_degree hG
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hr_pos : (0 : ℝ) < (r : ℝ) + r := by
      have : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
      linarith
    have hprod_sqrt : Real.sqrt ((r : ℝ) + r) * Real.sqrt n = 2 * Real.sqrt m := by
      have hsq_eq : (Real.sqrt ((r : ℝ) + r) * Real.sqrt n) ^ 2 = (2 * Real.sqrt m) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hr_pos.le, Real.sq_sqrt hn_pos.le,
          Real.sq_sqrt hm_pos.le]
        have h2m_r : (2 : ℝ) * m = n * r := by exact_mod_cast h2m
        linarith
      have hnn1 : 0 ≤ Real.sqrt ((r : ℝ) + r) * Real.sqrt n := by positivity
      have hnn2 : 0 ≤ 2 * Real.sqrt m := by positivity
      nlinarith [sq_nonneg (Real.sqrt ((r : ℝ) + r) * Real.sqrt n - 2 * Real.sqrt m)]
    have hsm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hsr_ne : Real.sqrt ((r : ℝ) + r) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    field_simp [hsm_ne, hsn_ne, hsr_ne]
    have hrr : (r : ℝ) * (1 + 1) = (r : ℝ) + r := by ring
    rw [hrr]
    linarith
  -- 2. `M₀ * V_orth = U * rectDiag m n (fun j ↦ √(lamG j + r))`
  have hM₀_V : M₀ * V_orth = U * rectDiag m n (fun j ↦ Real.sqrt (lamG j + (r : ℝ))) := by
    ext x j
    have hLHS : (M₀ * V_orth) x j = (M₀ *ᵥ yCol j) x := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, yCol]
    have hRHS : (U * rectDiag m n (fun k ↦ Real.sqrt (lamG k + (r : ℝ)))) x j =
        Real.sqrt (lamG j + (r : ℝ)) * U x ⟨j.1, lt_of_lt_of_le j.2 hmn⟩ := by
      simp only [Matrix.mul_apply, rectDiag_apply]
      rw [Finset.sum_eq_single ⟨j.1, lt_of_lt_of_le j.2 hmn⟩]
      · simp [mul_comm]
      · intro i _ hi_ne
        have hval_ne : (i : ℕ) ≠ (j : ℕ) := fun hv ↦ hi_ne (Fin.ext hv)
        simp [hval_ne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    rw [hLHS, hRHS]
    by_cases hjS : j ∈ S
    · have hp : 0 < lamG j + (r : ℝ) := (Finset.mem_filter.mp hjS).2
      have hU_j := congrFun (hU_act j hjS) x
      rw [hU_j]
      simp only [xRaw, hjS, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_one_div_cancel (Real.sqrt_pos.mpr hp).ne', one_mul]
    · have hle : lamG j + (r : ℝ) ≤ 0 := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjS
        exact hjS
      have h0 : lamG j + (r : ℝ) = 0 := le_antisymm hle (hlamG_nn j)
      rw [h0, Real.sqrt_zero, zero_mul]
      have hnorm0 : (M₀ *ᵥ yCol j) ⬝ᵥ (M₀ *ᵥ yCol j) = 0 := by
        calc
          (M₀ *ᵥ yCol j) ⬝ᵥ (M₀ *ᵥ yCol j)
              = ((M₀ *ᵥ yCol j) ᵥ* M₀) ⬝ᵥ yCol j := Matrix.dotProduct_mulVec _ _ _
          _ = (M₀ᵀ *ᵥ (M₀ *ᵥ yCol j)) ⬝ᵥ yCol j := by rw [← Matrix.mulVec_transpose]
          _ = ((M₀ᵀ * M₀) *ᵥ yCol j) ⬝ᵥ yCol j := by rw [Matrix.mulVec_mulVec]
          _ = (lamG j + (r : ℝ)) * (yCol j ⬝ᵥ yCol j) := by
                rw [hMtM_y j, smul_dotProduct, smul_eq_mul]
          _ = 0 := by rw [h0, zero_mul]
      have hsum0 : ∑ i : Fin m, (M₀ *ᵥ yCol j) i ^ 2 = 0 := by
        simpa only [dotProduct, sq] using hnorm0
      have hx0 : (M₀ *ᵥ yCol j) x ^ 2 = 0 :=
        le_antisymm
          ((Finset.single_le_sum (fun i _ ↦ sq_nonneg ((M₀ *ᵥ yCol j) i))
            (Finset.mem_univ x)).trans hsum0.le)
          (sq_nonneg _)
      exact sq_eq_zero_iff.mp hx0
  have hM₀_eq : M₀ = U * rectDiag m n (fun j ↦ Real.sqrt (lamG j + (r : ℝ))) * V_orthᵀ := by
    rw [← hM₀_V, Matrix.mul_assoc, orth_mul_tr' hV_orth, Matrix.mul_one]
  -- 3. `L_mat * U = U * Matrix.diagonal lamL`
  have hL_U : L_mat * U = U * Matrix.diagonal lamL := by
    ext x i
    let u_i : Fin m → ℝ := fun r' ↦ U r' i
    suffices hLu : (L_mat *ᵥ u_i) x = lamL i * u_i x by
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, u_i, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        mul_comm (lamL i)] using hLu
    have hL_rel : L_mat *ᵥ u_i = (M₀ * M₀ᵀ) *ᵥ u_i - (2 : ℝ) • u_i := by
      rw [hMMt, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, add_sub_cancel_right]
    by_cases hi_act : ∃ hlt : i.1 < n, (⟨i.1, hlt⟩ : Fin n) ∈ S
    · obtain ⟨hlt, hjS⟩ := hi_act
      let j : Fin n := ⟨i.1, hlt⟩
      have hui_eq : u_i = xRaw j := hU_act j hjS
      have hMMt_x : (M₀ * M₀ᵀ) *ᵥ xRaw j = (lamG j + (r : ℝ)) • xRaw j := by
        have hj_mem : j ∈ S := hjS
        simp only [xRaw, hj_mem, ↓reduceIte]
        rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ M₀ᵀ M₀, hMtM_y j,
          Matrix.mulVec_smul, smul_comm]
      rw [hL_rel, hui_eq, hMMt_x]
      simp only [lamL, hlt, ↓reduceDIte, j, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · push Not at hi_act
      have hMt_ui : M₀ᵀ *ᵥ u_i = 0 := by
        have hVy : ∀ j : Fin n, (M₀ᵀ *ᵥ u_i) ⬝ᵥ yCol j = 0 := by
          intro j
          have hadj : (M₀ᵀ *ᵥ u_i) ⬝ᵥ yCol j = u_i ⬝ᵥ (M₀ *ᵥ yCol j) := by
            rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
          rw [hadj]
          by_cases hjS : j ∈ S
          · have hp : 0 < lamG j + (r : ℝ) := (Finset.mem_filter.mp hjS).2
            have horth := hU_rest i hi_act j hjS
            simp only [xRaw, hjS, ↓reduceIte, smul_dotProduct, smul_eq_mul] at horth
            have hc : (1 : ℝ) / Real.sqrt (lamG j + (r : ℝ)) ≠ 0 :=
              one_div_ne_zero (Real.sqrt_pos.mpr hp).ne'
            rw [dotProduct_comm]
            exact mul_left_cancel₀ hc (horth.trans (mul_zero _).symm)
          · have hle : lamG j + (r : ℝ) ≤ 0 := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjS
              exact hjS
            have h0 : lamG j + (r : ℝ) = 0 := le_antisymm hle (hlamG_nn j)
            have hMy0 : M₀ *ᵥ yCol j = 0 := by
              ext y'
              change (M₀ * V_orth) y' j = 0
              rw [hM₀_V]
              simp [Matrix.mul_apply, rectDiag_apply, h0]
            rw [hMy0, dotProduct_zero]
        have hVt_z : V_orthᵀ *ᵥ (M₀ᵀ *ᵥ u_i) = 0 := by
          ext j
          change yCol j ⬝ᵥ (M₀ᵀ *ᵥ u_i) = 0
          rw [dotProduct_comm]
          exact hVy j
        calc
          M₀ᵀ *ᵥ u_i = (V_orth * V_orthᵀ) *ᵥ (M₀ᵀ *ᵥ u_i) := by
            rw [orth_mul_tr' hV_orth, Matrix.one_mulVec]
          _ = V_orth *ᵥ (V_orthᵀ *ᵥ (M₀ᵀ *ᵥ u_i)) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hVt_z, Matrix.mulVec_zero]
      have hMMt_0 : (M₀ * M₀ᵀ) *ᵥ u_i = 0 := by
        rw [← Matrix.mulVec_mulVec, hMt_ui, Matrix.mulVec_zero]
      have hlamL_i : lamL i = -2 := by
        by_cases hlt : i.1 < n
        · have hj_not : (⟨i.1, hlt⟩ : Fin n) ∉ S := hi_act hlt
          have hle : lamG ⟨i.1, hlt⟩ + (r : ℝ) ≤ 0 := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj_not
            exact hj_not
          have h0 : lamG ⟨i.1, hlt⟩ + (r : ℝ) = 0 := le_antisymm hle (hlamG_nn ⟨i.1, hlt⟩)
          simp only [lamL, hlt, ↓reduceDIte, h0, zero_sub]
        · simp [lamL, hlt]
      rw [hL_rel, hMMt_0, hlamL_i, zero_sub]
      simp [Pi.smul_apply, smul_eq_mul]
  have hL_eq : L_mat = U * Matrix.diagonal lamL * Uᵀ := by
    rw [← hL_U, Matrix.mul_assoc, orth_mul_tr' hU_orth, Matrix.mul_one]
  exact ⟨U, V_orth, hU_orth, hV_orth, hU_col0, hV_col0, hA_eq, hM₀_eq, hL_eq⟩

private lemma map_univ_lamL_eq {m n : ℕ} (hmn : n ≤ m) (f : Fin n → ℝ) (c : ℝ) :
    (Finset.univ.val.map fun i : Fin m ↦ if h : i.1 < n then f ⟨i.1, h⟩ else c) =
      Finset.univ.val.map f + Multiset.replicate (m - n) c := by
  let g : Fin m → ℝ := fun i ↦ if h : i.1 < n then f ⟨i.1, h⟩ else c
  let splitEqv : Fin n ⊕ Fin (m - n) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))
  ext z
  simp only [Multiset.count_add, Multiset.count_map, Multiset.count_replicate,
    ← Finset.filter_val, ← Finset.card_def]
  have hcard :
      (Finset.univ.filter fun k : Fin m ↦ z = g k).card =
        (Finset.univ.filter fun s : Fin n ⊕ Fin (m - n) ↦ z = g (splitEqv s)).card := by
    apply Finset.card_bij (fun k _ ↦ splitEqv.symm k)
    · intro k hk; simpa [splitEqv.apply_symm_apply] using hk
    · intro _ _ _ _ h; exact splitEqv.symm.injective h
    · intro s hs; exact ⟨splitEqv s, by simpa using hs, splitEqv.symm_apply_apply s⟩
  change (Finset.univ.filter fun k : Fin m ↦ z = g k).card = _
  rw [hcard]
  let f_inl : Fin n ↪ Fin n ⊕ Fin (m - n) := ⟨Sum.inl, Sum.inl_injective⟩
  let f_inr : Fin (m - n) ↪ Fin n ⊕ Fin (m - n) := ⟨Sum.inr, Sum.inr_injective⟩
  let S₁ := (Finset.univ.filter fun j : Fin n ↦ z = g (splitEqv (Sum.inl j))).map f_inl
  let S₂ := (Finset.univ.filter fun k : Fin (m - n) ↦ z = g (splitEqv (Sum.inr k))).map f_inr
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rcases Finset.mem_map.mp hs1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hs2 with ⟨_, _, h_eq⟩
    simp [f_inl, f_inr] at h_eq
  have hunion : (Finset.univ.filter fun s : Fin n ⊕ Fin (m - n) ↦ z = g (splitEqv s)) =
      S₁ ∪ S₂ := by
    ext s; rcases s with j | k <;> simp [S₁, S₂, f_inl, f_inr]
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  congr 1
  · congr 1; ext j; simp [g, splitEqv]
  · have hconst : ∀ k : Fin (m - n), g (splitEqv (Sum.inr k)) = c := fun k ↦ by
      have hge : ¬((n + k.1) < n) := by omega
      simp [g, splitEqv, hge]
    simp only [hconst]
    by_cases hz : c = z
    · subst hz; simp
    · have hz' : z ≠ c := fun h ↦ hz h.symm
      simp [hz, hz']

/-- **Lemma 3.1(b) (repaired spectrum multiset)**
(`Distance_spectra_of_some_double_join.tex:234-235`):
For any `r`-regular graph `G` with `2 ≤ r` (`n = |V(G)|`, `m = |E(G)|`, so `m ≥ n`), the adjacency
spectrum multiset of the line graph `L(G)` consists of `λ_i(G) + r - 2` (`i = 1, …, n`) together
with `-2` of multiplicity `m - n` (correcting the literal `0, …, 0` misprint on `L235`). -/
theorem spectrumMultiset_lineGraph_of_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r) :
    G.lineGraph.spectrumMultiset =
      (Finset.univ.val.map fun j : Fin (Fintype.card V) ↦ G.adjEigenvalues j + (r : ℝ) - 2) +
        Multiset.replicate (Fintype.card G.edgeSet - Fintype.card V) (-2 : ℝ) := by
  let n := Fintype.card V
  let m := Fintype.card G.edgeSet
  have hmn : n ≤ m := card_le_card_edgeSet_of_two_le_degree hG hr
  by_cases hn : 0 < n
  · let eV : Fin n ≃ V := (Fintype.equivFin V).symm
    let eE : Fin m ≃ G.edgeSet := (Fintype.equivFin G.edgeSet).symm
    obtain ⟨U, _, hU_orth, _, _, _, _, _, hL_eq⟩ :=
      exists_incidence_lineGraph_svd hn eE eV rfl rfl hG hr
    let lamL : Fin m → ℝ := fun i ↦
      if h : i.1 < n then G.adjEigenvalues ⟨i.1, h⟩ + (r : ℝ) - 2 else -2
    have hL_cp : (G.lineGraph.adjMatrix ℝ).charpoly =
        ∏ i : Fin m, (Polynomial.X - Polynomial.C (lamL i)) := by
      have h1 : ((G.lineGraph.adjMatrix ℝ).reindex eE.symm eE.symm).charpoly =
          (G.lineGraph.adjMatrix ℝ).charpoly := Matrix.charpoly_reindex _ _
      have hconj : Uᵀ * (G.lineGraph.adjMatrix ℝ).reindex eE.symm eE.symm * U =
          Matrix.diagonal lamL := by
        calc
          Uᵀ * (G.lineGraph.adjMatrix ℝ).reindex eE.symm eE.symm * U
              = (Uᵀ * U) * Matrix.diagonal lamL * (Uᵀ * U) := by
                rw [hL_eq]
                simp only [lamL, finCongr_refl, Equiv.refl_apply, Matrix.mul_assoc]
          _ = Matrix.diagonal lamL := by
                rw [orth_tr_mul' hU_orth, Matrix.one_mul, Matrix.mul_one]
      have hcp2 : (Uᵀ * (G.lineGraph.adjMatrix ℝ).reindex eE.symm eE.symm * U).charpoly =
          ((G.lineGraph.adjMatrix ℝ).reindex eE.symm eE.symm).charpoly := by
        rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc U Uᵀ, orth_mul_tr' hU_orth, Matrix.one_mul]
      rw [← h1, ← hcp2, hconj, Matrix.charpoly_diagonal]
    have hmon : (∏ i : Fin m, (Polynomial.X - Polynomial.C (lamL i))).Monic :=
      Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    rw [G.lineGraph.spectrumMultiset_eq_map_adjEigenvalues,
      ← G.lineGraph.roots_charpoly_adjMatrix_real, hL_cp, Polynomial.roots_prod _ _ hmon.ne_zero]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    exact map_univ_lamL_eq hmn (fun j ↦ G.adjEigenvalues j + (r : ℝ) - 2) (-2)
  · have hn0 : Fintype.card V = 0 := by omega
    have hm0 : Fintype.card G.edgeSet = 0 := by
      have h2m := two_mul_card_edgeSet_eq_card_mul_degree hG
      rw [hn0, zero_mul] at h2m
      omega
    rw [G.lineGraph.spectrumMultiset_eq_map_adjEigenvalues]
    simp [hn0, hm0]

/-- **Lemma 3.1(b) (sorted eigenvalues form)**:
For any `r`-regular graph `G` with `2 ≤ r`, the sorted non-increasing eigenvalues
`G.lineGraph.adjEigenvalues` equal `G.adjEigenvalues i + r - 2` for `i < |V(G)|` and `-2` for
`i ≥ |V(G)|`. -/
theorem adjEigenvalues_lineGraph_of_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    (i : Fin (Fintype.card G.edgeSet)) :
    G.lineGraph.adjEigenvalues i =
      if h : i.1 < Fintype.card V then G.adjEigenvalues ⟨i.1, h⟩ + (r : ℝ) - 2 else -2 := by
  let n := Fintype.card V
  let m := Fintype.card G.edgeSet
  have hmn : n ≤ m := card_le_card_edgeSet_of_two_le_degree hG hr
  let lamL : Fin m → ℝ := fun k ↦
    if h : k.1 < n then G.adjEigenvalues ⟨k.1, h⟩ + (r : ℝ) - 2 else -2
  have hlamL_anti : Antitone lamL := by
    intro a b hab
    by_cases ha : a.1 < n <;> by_cases hb : b.1 < n
    · simp only [lamL, ha, hb, ↓reduceDIte]
      have hle : G.adjEigenvalues ⟨b.1, hb⟩ ≤ G.adjEigenvalues ⟨a.1, ha⟩ :=
        G.adjEigenvalues_antitone hab
      linarith
    · simp only [lamL, ha, hb, ↓reduceDIte]
      have hnn := adjEigenvalues_add_degree_nonneg hG ⟨a.1, ha⟩
      linarith
    · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hab) hb) ha
    · simp [lamL, ha, hb]
  have hmap_eq : Finset.univ.val.map G.lineGraph.adjEigenvalues = Finset.univ.val.map lamL := by
    rw [← G.lineGraph.spectrumMultiset_eq_map_adjEigenvalues,
      spectrumMultiset_lineGraph_of_isRegularOfDegree hG hr,
      ← map_univ_lamL_eq hmn (fun j ↦ G.adjEigenvalues j + (r : ℝ) - 2) (-2)]
  exact congrFun (eq_of_antitone_of_map_univ_eq G.lineGraph.adjEigenvalues_antitone hlamL_anti
    hmap_eq) i

/-- **Shared-carrier disproof of literal Lemma 3.1(b)**
(`Distance_spectra_of_some_double_join.tex:235`):
On `G = K₄` (`⊤ : SimpleGraph (Fin 4)`), `G` is `3`-regular on `n = 4` vertices and `m = 6` edges,
yet the literal multiset `{λ_1(G)+r-2, …, λ_n(G)+r-2, 0, …, 0}` with `m - n = 2` zeros has sum `4`
whereas `G.lineGraph.spectrumMultiset` has sum `0` (its `m - n` extra eigenvalues are `-2`, not
`0`). -/
theorem not_lemma3_1b_literal_zero_padding :
    let G : SimpleGraph (Fin 4) := ⊤
    G.IsRegularOfDegree 3 ∧
    Fintype.card G.edgeSet = 6 ∧
    G.lineGraph.spectrumMultiset ≠
      (Finset.univ.val.map fun j : Fin (Fintype.card (Fin 4)) ↦ G.adjEigenvalues j + 3 - 2) +
        Multiset.replicate (Fintype.card G.edgeSet - Fintype.card (Fin 4)) (0 : ℝ) := by
  intro G
  have hreg : G.IsRegularOfDegree 3 := by intro v; fin_cases v <;> decide
  have hm : Fintype.card G.edgeSet = 6 := by decide
  refine ⟨hreg, hm, fun h_eq ↦ ?_⟩
  have hsum_lhs : G.lineGraph.spectrumMultiset.sum = 0 := by
    rw [G.lineGraph.spectrumMultiset_eq_map_adjEigenvalues, ← Finset.sum_eq_multiset_sum,
      G.lineGraph.sum_adjEigenvalues_eq_zero]
  have hsum_rhs :
      ((Finset.univ.val.map fun j : Fin (Fintype.card (Fin 4)) ↦ G.adjEigenvalues j + 3 - 2) +
          Multiset.replicate (Fintype.card G.edgeSet - Fintype.card (Fin 4)) (0 : ℝ)).sum = 4 := by
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_zero, add_zero,
      ← Finset.sum_eq_multiset_sum]
    have h1 :
        (∑ j : Fin (Fintype.card (Fin 4)), (G.adjEigenvalues j + 3 - 2)) =
          (∑ j : Fin (Fintype.card (Fin 4)), G.adjEigenvalues j) +
            ∑ _j : Fin (Fintype.card (Fin 4)), (1 : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h1, G.sum_adjEigenvalues_eq_zero, zero_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    norm_num
  have hcontra := congrArg Multiset.sum h_eq
  linarith

/-- **Remark 3.2 packaged as `SharedSVDDecomposition`**
(`Distance_spectra_of_some_double_join.tex:238-240`, ):
For any `r`-regular graph `G` with `2 ≤ r` (`0 < n ≤ m`), any `A = aJ • J_m + aI • I_m + aL • L(G)`,
any `B = bJ • J_n + bI • I_n + bA • A(G)`, and any `M = cJ • J_{m × n} + cM • M(G)` with
`cJ * n + 2 * cM ≠ 0`, constructs a genuine `SharedSVDDecomposition hn A B M` with explicit
eigenvalue and singular-value formulas. -/
theorem exists_sharedSVD_of_regularGraph {m n : ℕ} (hn : 0 < n)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (eE : Fin m ≃ G.edgeSet) (eV : Fin n ≃ V)
    (hcE : Fintype.card G.edgeSet = m) (hcV : Fintype.card V = n)
    {r : ℕ} (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    (aJ aI aL bJ bI bA cJ cM : ℝ) (ht_ne : cJ * (n : ℝ) + 2 * cM ≠ 0) :
    let L_mat : Matrix (Fin m) (Fin m) ℝ := (G.lineGraph.adjMatrix ℝ).reindex eE.symm eE.symm
    let A_mat : Matrix (Fin n) (Fin n) ℝ := (G.adjMatrix ℝ).reindex eV.symm eV.symm
    let M₀ : Matrix (Fin m) (Fin n) ℝ := (edgeVertexIncMatrix G ℝ).reindex eE.symm eV.symm
    let A : Matrix (Fin m) (Fin m) ℝ := aJ • onesMatrix (Fin m) (Fin m) + aI • 1 + aL • L_mat
    let B : Matrix (Fin n) (Fin n) ℝ := bJ • onesMatrix (Fin n) (Fin n) + bI • 1 + bA • A_mat
    let M : Matrix (Fin m) (Fin n) ℝ := cJ • onesMatrix (Fin m) (Fin n) + cM • M₀
    let lamG : Fin n → ℝ := fun j ↦ G.adjEigenvalues (finCongr hcV.symm j)
    let lamL : Fin m → ℝ := fun i ↦ if h : i.1 < n then lamG ⟨i.1, h⟩ + (r : ℝ) - 2 else -2
    ∃ svd : SharedSVDDecomposition hn A B M,
      svd.t = cJ * (n : ℝ) + 2 * cM ∧
      (∀ i : Fin m, (i : ℕ) ≠ 0 → svd.aEig i = aI + aL * lamL i) ∧
      (∀ j : Fin n, (j : ℕ) ≠ 0 → svd.bEig j = bI + bA * lamG j) ∧
      (∀ j : Fin n, (j : ℕ) ≠ 0 → svd.σ j = cM * Real.sqrt (lamG j + (r : ℝ))) := by
  intro L_mat A_mat M₀ A B M lamG lamL
  have hmn : n ≤ m := hcV ▸ hcE ▸ card_le_card_edgeSet_of_two_le_degree hG hr
  have hm : 0 < m := lt_of_lt_of_le hn hmn
  obtain ⟨U, V_orth, hU_orth, hV_orth, hU_col0, hV_col0, hA_eq, hM₀_eq, hL_eq⟩ :=
    exists_incidence_lineGraph_svd hn eE eV hcE hcV hG hr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  -- Express `onesMatrix (Fin m) (Fin n)` as `U * (√m * √n) • firstCornerMatrix m n * V_orthᵀ`
  have hJ_svd :
      onesMatrix (Fin m) (Fin n) =
        U * ((Real.sqrt m * Real.sqrt n) • firstCornerMatrix m n) * V_orthᵀ := by
    have hU0 : onesVec (Fin m) = Real.sqrt m • fun x ↦ U x ⟨0, hm⟩ := by
      rw [hU_col0, smul_smul, mul_one_div_cancel hsm_ne, one_smul]
    have hV0 : onesVec (Fin n) = Real.sqrt n • fun y ↦ V_orth y ⟨0, hn⟩ := by
      rw [hV_col0, smul_smul, mul_one_div_cancel hsn_ne, one_smul]
    ext x y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, firstCornerMatrix_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · rw [Finset.sum_eq_single ⟨0, hm⟩]
      · simp only [and_self, ↓reduceIte, onesMatrix_apply]
        have hx := congrFun hU0 x
        have hy := congrFun hV0 y
        simp only [onesVec_apply, Pi.smul_apply, smul_eq_mul] at hx hy
        calc
          (1 : ℝ) = 1 * 1 := (mul_one 1).symm
          _ = (Real.sqrt m * U x ⟨0, hm⟩) * (Real.sqrt n * V_orth y ⟨0, hn⟩) := by rw [← hx, ← hy]
          _ = U x ⟨0, hm⟩ * (Real.sqrt m * Real.sqrt n) * V_orth y ⟨0, hn⟩ := by ring
      · intro i _ hi_ne
        have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi_ne (Fin.ext h)
        simp [hi0]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    · intro j _ hj_ne
      have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hj_ne (Fin.ext h)
      have h0 : ∑ i : Fin m,
          (if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then U x i * (Real.sqrt m * Real.sqrt n) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [hj0]
      rw [h0, zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  -- Define `σ_fn`, `aEig_fn`, `bEig_fn`
  let σ_fn : Fin n → ℝ := fun j ↦
    if (j : ℕ) = 0 then (cJ * (n : ℝ) + 2 * cM) * Real.sqrt m / Real.sqrt n
    else cM * Real.sqrt (lamG j + (r : ℝ))
  let aEig_fn : Fin m → ℝ := fun i ↦
    if (i : ℕ) = 0 then aJ * (m : ℝ) + aI + aL * (2 * (r : ℝ) - 2)
    else aI + aL * lamL i
  let bEig_fn : Fin n → ℝ := fun j ↦
    if (j : ℕ) = 0 then bJ * (n : ℝ) + bI + bA * (r : ℝ)
    else bI + bA * lamG j
  have h2m : (2 : ℝ) * m = n * r := by
    have hnat : 2 * m = n * r := by
      rw [← hcE, ← hcV]
      exact two_mul_card_edgeSet_eq_card_mul_degree hG
    exact_mod_cast hnat
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (hcV ▸ hn)
  have hlamG0 : lamG ⟨0, hn⟩ = (r : ℝ) := by
    have hidx : finCongr hcV.symm ⟨0, hn⟩ = ⟨0, Fintype.card_pos⟩ := Fin.ext rfl
    simp only [lamG, hidx, adjEigenvalues_zero_eq_degree hG]
  have hprod_sqrt : Real.sqrt ((r : ℝ) + r) * Real.sqrt n = 2 * Real.sqrt m := by
    have hr_pos : (0 : ℝ) < (r : ℝ) + r := by
      have : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
      linarith
    have hsq_eq : (Real.sqrt ((r : ℝ) + r) * Real.sqrt n) ^ 2 = (2 * Real.sqrt m) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hr_pos.le, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hm_pos.le]
      linarith
    have hnn1 : 0 ≤ Real.sqrt ((r : ℝ) + r) * Real.sqrt n := by positivity
    have hnn2 : 0 ≤ 2 * Real.sqrt m := by positivity
    nlinarith [sq_nonneg (Real.sqrt ((r : ℝ) + r) * Real.sqrt n - 2 * Real.sqrt m)]
  have hM_svd : M = U * rectDiag m n σ_fn * V_orthᵀ := by
    have hcomb :
        (cJ * (Real.sqrt m * Real.sqrt n)) • firstCornerMatrix m n +
          cM • rectDiag m n (fun j ↦ Real.sqrt (lamG j + (r : ℝ))) = rectDiag m n σ_fn := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, firstCornerMatrix_apply, rectDiag_apply,
        smul_eq_mul, σ_fn]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · rw [hij]
        by_cases hj0 : (j : ℕ) = 0
        · have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
          simp only [and_self, ↓reduceIte, hj_eq, hlamG0]
          have hsn2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
          field_simp [hsn_ne]
          have hrr : (r : ℝ) * (1 + 1) = (r : ℝ) + r := by ring
          rw [hrr]
          linear_combination cJ * Real.sqrt m * hsn2 + cM * hprod_sqrt
        · simp [hj0]
      · have hnot0 : ¬((i : ℕ) = 0 ∧ (j : ℕ) = 0) := fun ⟨h1, h2⟩ ↦ hij (h1.trans h2.symm)
        simp [hij, hnot0]
    calc
      M = cJ • (U * ((Real.sqrt m * Real.sqrt n) • firstCornerMatrix m n) * V_orthᵀ) +
            cM • (U * rectDiag m n (fun j ↦ Real.sqrt (lamG j + (r : ℝ))) * V_orthᵀ) := by
          simp only [M, M₀, hJ_svd, hM₀_eq]; rfl
      _ = U * ((cJ * (Real.sqrt m * Real.sqrt n)) • firstCornerMatrix m n +
            cM • rectDiag m n (fun j ↦ Real.sqrt (lamG j + (r : ℝ)))) * V_orthᵀ := by
          ext x y
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
            Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = U * rectDiag m n σ_fn * V_orthᵀ := by rw [hcomb]
  have hM_ones : M *ᵥ onesVec (Fin n) = (cJ * (n : ℝ) + 2 * cM) • onesVec (Fin m) := by
    have hM₀_ones : M₀ *ᵥ onesVec (Fin n) = (2 : ℝ) • onesVec (Fin m) := by
      ext i
      have h1 := congrFun (edgeVertexIncMatrix_mulVec_ones G) (eE i)
      simp only [M₀, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Equiv.symm_symm,
        Matrix.submatrix_apply, onesVec_apply, mul_one, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      rw [← h1]
      exact Equiv.sum_comp eV (fun v ↦ edgeVertexIncMatrix G ℝ (eE i) v)
    have hJ_ones : onesMatrix (Fin m) (Fin n) *ᵥ onesVec (Fin n) = (n : ℝ) • onesVec (Fin m) := by
      ext i; simp [Matrix.mulVec, dotProduct]
    ext i
    simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, hJ_ones, hM₀_ones,
      Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul]
    ring
  have ha_eigvec : ∀ i : Fin m, A *ᵥ (fun x ↦ U x i) = aEig_fn i • (fun x ↦ U x i) := by
    intro i
    let u_i : Fin m → ℝ := fun x ↦ U x i
    change A *ᵥ u_i = aEig_fn i • u_i
    have hL_ui : L_mat *ᵥ u_i = lamL i • u_i := by
      have hLU : L_mat * U = U * Matrix.diagonal lamL := by
        change (G.lineGraph.adjMatrix ℝ).reindex eE.symm eE.symm * U = U * Matrix.diagonal lamL
        rw [hL_eq, Matrix.mul_assoc, orth_tr_mul' hU_orth, Matrix.mul_one]
      ext x
      have hx := congrFun (congrFun hLU x) i
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, u_i, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply,
        smul_eq_mul, mul_comm (lamL i)] using hx
    have hJ_ui : onesMatrix (Fin m) (Fin m) *ᵥ u_i =
        (if (i : ℕ) = 0 then (m : ℝ) else 0) • u_i := by
      by_cases hi0 : (i : ℕ) = 0
      · have hi_eq : i = ⟨0, hm⟩ := Fin.ext hi0
        have hu0 : u_i = ((1 : ℝ) / Real.sqrt m) • onesVec (Fin m) := by
          dsimp only [u_i]; rw [hi_eq]; exact hU_col0
        simp only [hi0, ↓reduceIte, hu0, Matrix.mulVec_smul]
        have h1 : onesMatrix (Fin m) (Fin m) *ᵥ onesVec (Fin m) = (m : ℝ) • onesVec (Fin m) := by
          ext x; simp [Matrix.mulVec, dotProduct]
        rw [h1, smul_comm]
      · have hi_ne : i ≠ ⟨0, hm⟩ := fun h ↦ hi0 (by simp [h])
        have hdot0 : onesVec (Fin m) ⬝ᵥ u_i = 0 := by
          have hones_eq : onesVec (Fin m) = Real.sqrt m • fun x ↦ U x ⟨0, hm⟩ := by
            rw [hU_col0, smul_smul, mul_one_div_cancel hsm_ne, one_smul]
          rw [hones_eq, smul_dotProduct]
          have h1 := congrFun (congrFun (orth_tr_mul' hU_orth) ⟨0, hm⟩) i
          have h0 : (fun x ↦ U x ⟨0, hm⟩) ⬝ᵥ u_i = 0 := by
            simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hi_ne.symm,
              ↓reduceIte, dotProduct, u_i] using h1
          rw [h0, smul_zero]
        simp only [hi0, ↓reduceIte, zero_smul]
        ext x
        rw [onesVec_def] at hdot0
        simpa only [Matrix.mulVec, onesMatrix_apply, Pi.zero_apply] using hdot0
    simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hJ_ui, hL_ui]
    ext x
    by_cases hi0 : (i : ℕ) = 0
    · have hlam0 : lamL i = 2 * (r : ℝ) - 2 := by
        have hi_lt : i.1 < n := hi0 ▸ hn
        have hj_eq : (⟨i.1, hi_lt⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext hi0
        simp only [lamL, hi_lt, ↓reduceDIte, hj_eq, hlamG0]
        ring
      rw [hlam0]
      simp only [aEig_fn, hi0, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [aEig_fn, hi0, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hb_eigvec : ∀ j : Fin n, B *ᵥ (fun y ↦ V_orth y j) = bEig_fn j • (fun y ↦ V_orth y j) := by
    intro j
    let v_j : Fin n → ℝ := fun y ↦ V_orth y j
    change B *ᵥ v_j = bEig_fn j • v_j
    have hA_vj : A_mat *ᵥ v_j = lamG j • v_j := by
      have hAV : A_mat * V_orth = V_orth * Matrix.diagonal lamG := by
        change (G.adjMatrix ℝ).reindex eV.symm eV.symm * V_orth = V_orth * Matrix.diagonal lamG
        rw [hA_eq, Matrix.mul_assoc, orth_tr_mul' hV_orth, Matrix.mul_one]
      ext y
      have hy := congrFun (congrFun hAV y) j
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, v_j, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply,
        smul_eq_mul, mul_comm (lamG j)] using hy
    have hJ_vj : onesMatrix (Fin n) (Fin n) *ᵥ v_j =
        (if (j : ℕ) = 0 then (n : ℝ) else 0) • v_j := by
      by_cases hj0 : (j : ℕ) = 0
      · have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
        have hv0 : v_j = ((1 : ℝ) / Real.sqrt n) • onesVec (Fin n) := by
          dsimp only [v_j]; rw [hj_eq]; exact hV_col0
        simp only [hj0, ↓reduceIte, hv0, Matrix.mulVec_smul]
        have h1 : onesMatrix (Fin n) (Fin n) *ᵥ onesVec (Fin n) = (n : ℝ) • onesVec (Fin n) := by
          ext y; simp [Matrix.mulVec, dotProduct]
        rw [h1, smul_comm]
      · have hj_ne : j ≠ ⟨0, hn⟩ := fun h ↦ hj0 (by simp [h])
        have hdot0 : onesVec (Fin n) ⬝ᵥ v_j = 0 := by
          have hones_eq : onesVec (Fin n) = Real.sqrt n • fun y ↦ V_orth y ⟨0, hn⟩ := by
            rw [hV_col0, smul_smul, mul_one_div_cancel hsn_ne, one_smul]
          rw [hones_eq, smul_dotProduct]
          have h1 := congrFun (congrFun (orth_tr_mul' hV_orth) ⟨0, hn⟩) j
          have h0 : (fun y ↦ V_orth y ⟨0, hn⟩) ⬝ᵥ v_j = 0 := by
            simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hj_ne.symm,
              ↓reduceIte, dotProduct, v_j] using h1
          rw [h0, smul_zero]
        simp only [hj0, ↓reduceIte, zero_smul]
        ext y
        rw [onesVec_def] at hdot0
        simpa only [Matrix.mulVec, onesMatrix_apply, Pi.zero_apply] using hdot0
    simp only [B, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hJ_vj, hA_vj]
    ext y
    by_cases hj0 : (j : ℕ) = 0
    · have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
      have hlj : lamG j = (r : ℝ) := by rw [hj_eq, hlamG0]
      rw [hlj]
      simp only [bEig_fn, hj0, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [bEig_fn, hj0, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hσ0_ne : σ_fn ⟨0, hn⟩ ≠ 0 := by
    simp only [σ_fn, ↓reduceIte]
    exact div_ne_zero (mul_ne_zero ht_ne hsm_ne) hsn_ne
  refine ⟨⟨U, V_orth, σ_fn, aEig_fn, bEig_fn, cJ * (n : ℝ) + 2 * cM, hU_orth, hV_orth,
    hσ0_ne, hM_svd, ha_eigvec, hb_eigvec, hM_ones, hV_col0⟩, rfl, ?_, ?_, ?_⟩
  · intro i hi0; simp [aEig_fn, hi0]
  · intro j hj0; simp [bEig_fn, hj0]
  · intro j hj0; simp [σ_fn, hj0]

end JointSVDAndLineGraph

end Papers.arxiv_2209_11440
