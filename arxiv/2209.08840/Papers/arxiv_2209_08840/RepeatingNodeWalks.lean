module

/- Source paper attribution (adapted work):
   Adapted from: Ivan Jokić and Piet Van Mieghem, "Number of paths in a graph",
   arXiv:2209.08840 (v1), https://arxiv.org/abs/2209.08840.
   Copyright (c) 2022 Ivan Jokić and Piet Van Mieghem, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
public import Papers.arxiv_2209_08840.WalkMatrices

/-!
# Repeating-Node Walk Matrices and Path-Matrix Subtraction

Formalization in Lean 4 (with standard axioms `propext`, `Classical.choice`, `Quot.sound`) of
Sections 3 and 3.1 (together with the Section 2.1 strict-inclusion remark
$\mathcal{P}[k] \subsetneq \mathcal{W}[k]$ for $k \ge 2$) of Ivan Jokić and Piet Van Mieghem,
*Number of paths in a graph* (`arXiv:2209.08840v1`).

## Main declarations

- **Repeating-node walk sets, closed walks, and matrix factorization**:
  `Papers.arxiv_2209_08840.repeatWalkFinset`, `Papers.arxiv_2209_08840.repeatWalkFinset_def`,
  `Papers.arxiv_2209_08840.mem_repeatWalkFinset_iff`,
  `Papers.arxiv_2209_08840.repeatWalkMatrix`, `Papers.arxiv_2209_08840.repeatWalkMatrix_def`,
  `Papers.arxiv_2209_08840.repeatWalkMatrix_apply`,
  `Papers.arxiv_2209_08840.repeatWalkFinset_symm`,
  `Papers.arxiv_2209_08840.repeatWalkFinset_diag`,
  `Papers.arxiv_2209_08840.repeatWalkFinset_succ_eq_empty`,
  `Papers.arxiv_2209_08840.closedWalkMatrix_eq_one_hadamard`,
  `Papers.arxiv_2209_08840.trace_repeatWalkMatrix_zero_eq_trace_adjMatrix_pow`,
  `Papers.arxiv_2209_08840.trace_repeatWalkMatrix_zero_eq_sum_adjEigenvalues_pow`,
  `Papers.arxiv_2209_08840.sum_repeatWalkMatrix_zero_eq_sum_adjEigenvalues_pow`,
  `Papers.arxiv_2209_08840.repeatWalkMatrix_eq`,
  `Papers.arxiv_2209_08840.repeatWalkMatrix_reverse_eq_transpose`.
- **General path-matrix decomposition and strict inclusion**:
  `Papers.arxiv_2209_08840.repeatPairs`, `Papers.arxiv_2209_08840.repeatPairs_def`,
  `Papers.arxiv_2209_08840.mem_repeatPairs_iff`, `Papers.arxiv_2209_08840.card_repeatPairs`,
  `Papers.arxiv_2209_08840.finsetWalkLength_eq_biUnion_repeatWalkFinset_union_pathFinset`,
  `Papers.arxiv_2209_08840.disjoint_repeatWalkFinset_pathFinset`,
  `Papers.arxiv_2209_08840.pathMatrix_eq_adjMatrix_pow_sub_repeatUnion`,
  `Papers.arxiv_2209_08840.pathFinset_oscillating_ne_finsetWalkLength_of_adj`,
  `Papers.arxiv_2209_08840.pathFinset_ne_finsetWalkLength_of_adj`,
  `Papers.arxiv_2209_08840.pathMatrix_ne_adjMatrix_pow_of_adj`.

## Source correspondence

Corresponds to `20220919_Network_Paths_ArXiv.tex`
(`arXiv:2209.08840v1`), Section 2.1 (strict-inclusion remark) and Sections 3–3.1:
- Section 2.1:
  `pathFinset_oscillating_ne_finsetWalkLength_of_adj`, `pathFinset_ne_finsetWalkLength_of_adj`,
  `pathMatrix_ne_adjMatrix_pow_of_adj`.
- : `repeatWalkFinset`, `repeatWalkMatrix`,
  `repeatWalkFinset_symm`, `repeatWalkFinset_diag`, `repeatWalkFinset_succ_eq_empty`.
- : `closedWalkMatrix_eq_one_hadamard`,
  `trace_repeatWalkMatrix_zero_eq_trace_adjMatrix_pow`,
  `trace_repeatWalkMatrix_zero_eq_sum_adjEigenvalues_pow`,
  `sum_repeatWalkMatrix_zero_eq_sum_adjEigenvalues_pow`
  (via `SimpleGraph.trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow` in
  `PaperLib.Combinatorics.SpectralGraph.OddCycleMoments`).
- : `repeatWalkMatrix_eq`.
- : `repeatWalkMatrix_reverse_eq_transpose`.
- , : `repeatPairs`,
  `card_repeatPairs`, `finsetWalkLength_eq_biUnion_repeatWalkFinset_union_pathFinset`.
- : `disjoint_repeatWalkFinset_pathFinset`.
- : `pathMatrix_eq_adjMatrix_pow_sub_repeatUnion`.

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2209_08840

/-! ### 1. Repeating-Node Walk Sets, Closed Walks, and Matrix Factorization -/

section RepeatingNodeWalks

/-- The finset of walks of length `k` from `u` to `v` whose vertices at positions `i` and `j`
coincide. -/
def repeatWalkFinset {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k i j : ℕ) (u v : V) : Finset (G.Walk u v) :=
  {w ∈ G.finsetWalkLength k u v | w.getVert i = w.getVert j}

/-- Definitional unfolding of `repeatWalkFinset`. -/
theorem repeatWalkFinset_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k i j : ℕ) (u v : V) :
    repeatWalkFinset G k i j u v =
      {w ∈ G.finsetWalkLength k u v | w.getVert i = w.getVert j} := by
  simp only [repeatWalkFinset]

/-- Membership characterization for `repeatWalkFinset`. -/
@[simp, grind =]
theorem mem_repeatWalkFinset_iff {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k i j : ℕ} {u v : V} {w : G.Walk u v} :
    w ∈ repeatWalkFinset G k i j u v ↔ w.length = k ∧ w.getVert i = w.getVert j := by
  simp [repeatWalkFinset_def, mem_finsetWalkLength_iff]

/-- The matrix counting length-`k` walks whose vertices at positions `i` and `j` coincide. -/
def repeatWalkMatrix {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [NatCast R] (k i j : ℕ) : Matrix V V R :=
  walkSetMatrix G R (repeatWalkFinset G k i j)

/-- Definitional unfolding of `repeatWalkMatrix`. -/
theorem repeatWalkMatrix_def {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [NatCast R] (k i j : ℕ) :
    repeatWalkMatrix G R k i j = walkSetMatrix G R (repeatWalkFinset G k i j) := by
  simp only [repeatWalkMatrix]

/-- Entrywise evaluation of `repeatWalkMatrix`. -/
@[simp, grind =]
theorem repeatWalkMatrix_apply {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [NatCast R] (k i j : ℕ) (u v : V) :
    repeatWalkMatrix G R k i j u v = ((repeatWalkFinset G k i j u v).card : R) := by
  rw [repeatWalkMatrix_def, walkSetMatrix_apply]

/-- Symmetry in the position indices: `W_{(i,j)}[k] = W_{(j,i)}[k]`. -/
theorem repeatWalkFinset_symm {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k i j : ℕ) (u v : V) :
    repeatWalkFinset G k i j u v = repeatWalkFinset G k j i u v := by
  ext w
  simp [mem_repeatWalkFinset_iff, eq_comm]

/-- On the diagonal `i = j`, every walk of length `k` satisfies `w.getVert i = w.getVert i`. -/
@[simp]
theorem repeatWalkFinset_diag {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k i : ℕ) (u v : V) :
    repeatWalkFinset G k i i u v = G.finsetWalkLength k u v := by
  ext w
  simp [mem_repeatWalkFinset_iff, mem_finsetWalkLength_iff]

/-- Because simple graphs have no self-loops, no walk of length `k` can revisit the same vertex
at consecutive indices `i` and `i + 1` when `i < k`. -/
theorem repeatWalkFinset_succ_eq_empty {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k i : ℕ} (hi : i < k) (u v : V) :
    repeatWalkFinset G k i (i + 1) u v = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [mem_repeatWalkFinset_iff] at hw
  have hadj := w.adj_getVert_succ (hw.1 ▸ hi)
  exact G.ne_of_adj hadj hw.2

/-- The closed-walk matrix `repeatWalkMatrix G R k 0 k` equals `1 ⊙ (G.adjMatrix R ^ k)`. -/
theorem closedWalkMatrix_eq_one_hadamard {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Semiring R] (k : ℕ) :
    repeatWalkMatrix G R k 0 k = 1 ⊙ (G.adjMatrix R ^ k) := by
  ext u v
  rw [repeatWalkMatrix_apply, Matrix.hadamard_apply, Matrix.one_apply,
    ← walkSetMatrix_finsetWalkLength_eq_adjMatrix_pow, walkSetMatrix_apply]
  by_cases huv : u = v
  · subst huv
    have hset : repeatWalkFinset G k 0 k u u = G.finsetWalkLength k u u := by
      ext w
      simp only [mem_repeatWalkFinset_iff, mem_finsetWalkLength_iff, Walk.getVert_zero,
        and_iff_left_iff_imp]
      intro hl
      rw [← hl, Walk.getVert_length]
    simp [hset]
  · have hset : repeatWalkFinset G k 0 k u v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [mem_repeatWalkFinset_iff] at hw
      have h0 : w.getVert 0 = u := Walk.getVert_zero w
      have hk : w.getVert k = v := hw.1 ▸ Walk.getVert_length w
      exact huv (h0.symm.trans (hw.2.trans hk))
    simp [hset, huv]

/-- Over any semiring `R`, the trace of the closed-walk matrix `repeatWalkMatrix G R k 0 k`
equals `((G.adjMatrix R) ^ k).trace`. -/
theorem trace_repeatWalkMatrix_zero_eq_trace_adjMatrix_pow {V : Type*} (G : SimpleGraph V)
    (R : Type*) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] (k : ℕ) :
    (repeatWalkMatrix G R k 0 k).trace = ((G.adjMatrix R) ^ k).trace := by
  rw [closedWalkMatrix_eq_one_hadamard, Matrix.one_hadamard, Matrix.trace_diagonal]
  rfl

/-- Over `ℝ`, the trace of the closed-walk matrix `repeatWalkMatrix G ℝ k 0 k` equals the `k`-th
adjacency spectral moment `∑ i, G.adjEigenvalues i ^ k`. -/
theorem trace_repeatWalkMatrix_zero_eq_sum_adjEigenvalues_pow {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (k : ℕ) :
    (repeatWalkMatrix G ℝ k 0 k).trace = ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ k := by
  rw [trace_repeatWalkMatrix_zero_eq_trace_adjMatrix_pow G ℝ k,
    trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow G k]

/-- Over `ℝ`, the sum of all entries of the closed-walk matrix `repeatWalkMatrix G ℝ k 0 k`
equals the `k`-th adjacency spectral moment `∑ i, G.adjEigenvalues i ^ k`. -/
theorem sum_repeatWalkMatrix_zero_eq_sum_adjEigenvalues_pow {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (k : ℕ) :
    ∑ u : V, ∑ v : V, repeatWalkMatrix G ℝ k 0 k u v =
      ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ k := by
  rw [← trace_repeatWalkMatrix_zero_eq_sum_adjEigenvalues_pow G k, Matrix.trace]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.diag_apply, closedWalkMatrix_eq_one_hadamard, Matrix.one_hadamard]
  simp [Matrix.diagonal_apply]

private lemma append_inj_of_length_eq {V : Type*} {G : SimpleGraph V} {u z v : V}
    {p₁ p₂ : G.Walk u z} {q₁ q₂ : G.Walk z v}
    (happ : p₁.append q₁ = p₂.append q₂) (hlen : p₁.length = p₂.length) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hdarts := congrArg Walk.darts happ
  simp only [Walk.darts_append] at hdarts
  have hdlen : p₁.darts.length = p₂.darts.length := by simpa using hlen
  obtain ⟨hp, hq⟩ := List.append_inj hdarts hdlen
  exact ⟨Walk.darts_injective hp, Walk.darts_injective hq⟩

private lemma walk_split_three {V : Type*} {G : SimpleGraph V} {u v : V} {k i j : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) (w : G.Walk u v) (hlen : w.length = k)
    (heq : w.getVert i = w.getVert j) :
    let z := w.getVert i
    let w₁ : G.Walk u z := w.take i
    let w₂ : G.Walk z z :=
      ((w.drop i).take (j - i)).copy rfl
        ((Walk.drop_getVert w i (j - i)).trans (by rw [Nat.add_sub_cancel' hij, ← heq]))
    let w₃ : G.Walk z v := (w.drop j).copy heq.symm rfl
    w₁.length = i ∧ w₂.length = j - i ∧ w₃.length = k - j ∧
      w₁.append (w₂.append w₃) = w := by
  intro z w₁ w₂ w₃
  have hw1 : w₁.length = i := by simp [w₁, hlen, Nat.min_eq_left (hij.trans hjk)]
  have hw2 : w₂.length = j - i := by
    simp [w₂, hlen, Nat.min_eq_left (Nat.sub_le_sub_right hjk i)]
  have hw3 : w₃.length = k - j := by simp [w₃, hlen]
  refine ⟨hw1, hw2, hw3, ?_⟩
  apply Walk.ext_getVert_le_length
  · rw [Walk.length_append, Walk.length_append, hw1, hw2, hw3, hlen]
    omega
  · intro m hm
    rw [Walk.length_append, Walk.length_append, hw1, hw2, hw3] at hm
    by_cases hmi : m ≤ i
    · have hle : m ≤ w₁.length := hw1 ▸ hmi
      simp only [Walk.getVert_append', hle, ↓reduceIte, w₁, Walk.take_getVert,
        Nat.min_eq_right hmi]
    · by_cases hmj : m ≤ j
      · rw [Walk.getVert_append]
        split_ifs with hlt1
        · omega
        · rw [Walk.getVert_append']
          split_ifs with hle2
          · simp only [w₂, Walk.getVert_copy, Walk.take_getVert, Walk.drop_getVert]
            rw [hw1, Nat.min_eq_right (by omega), Nat.add_sub_cancel' (by omega)]
          · omega
      · rw [Walk.getVert_append]
        split_ifs with hlt1
        · omega
        · rw [Walk.getVert_append]
          split_ifs with hlt2
          · omega
          · simp only [w₃, Walk.getVert_copy, Walk.drop_getVert]
            rw [hw1, hw2, show j + (m - i - (j - i)) = m by omega]

private lemma card_repeatWalkFinset_eq {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k i j : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (u v : V) :
    (repeatWalkFinset G k i j u v).card =
      ∑ z : V, (G.finsetWalkLength i u z).card *
        (G.finsetWalkLength (j - i) z z).card * (G.finsetWalkLength (k - j) z v).card := by
  let T : Finset (Σ z : V, G.Walk u z × G.Walk z z × G.Walk z v) :=
    Finset.univ.sigma fun z ↦
      G.finsetWalkLength i u z ×ˢ (G.finsetWalkLength (j - i) z z ×ˢ G.finsetWalkLength (k - j) z v)
  have hcardT :
      T.card = ∑ z : V, (G.finsetWalkLength i u z).card *
        (G.finsetWalkLength (j - i) z z).card * (G.finsetWalkLength (k - j) z v).card := by
    simp only [T, Finset.card_sigma, Finset.card_product, mul_assoc]
  rw [← hcardT]
  refine (Finset.card_bij
    (fun t _ ↦ t.2.1.append (t.2.2.1.append t.2.2.2)) ?_ ?_ ?_).symm
  · rintro ⟨z, w₁, w₂, w₃⟩ ht
    simp only [T, Finset.mem_sigma, Finset.mem_univ, Finset.mem_product,
      mem_finsetWalkLength_iff, true_and] at ht
    obtain ⟨hl1, hl2, hl3⟩ := ht
    rw [mem_repeatWalkFinset_iff]
    refine ⟨?_, ?_⟩
    · simp only [Walk.length_append, hl1, hl2, hl3]
      omega
    · have hi1 : (w₁.append (w₂.append w₃)).getVert i = z := by
        rw [Walk.getVert_append']
        split_ifs
        · rw [← hl1, Walk.getVert_length]
        · omega
      have hj1 : (w₁.append (w₂.append w₃)).getVert j = z := by
        by_cases hij_eq : i = j
        · subst hij_eq; exact hi1
        · rw [Walk.getVert_append]
          split_ifs
          · omega
          · rw [Walk.getVert_append']
            split_ifs
            · rw [show j - w₁.length = w₂.length by omega, Walk.getVert_length w₂]
            · omega
      exact hi1.trans hj1.symm
  · rintro ⟨z₁, w₁, w₂, w₃⟩ ht₁ ⟨z₂, w₁', w₂', w₃'⟩ ht₂ happ
    simp only [T, Finset.mem_sigma, Finset.mem_univ, Finset.mem_product,
      mem_finsetWalkLength_iff, true_and] at ht₁ ht₂
    have hz : z₁ = z₂ := by
      have h1 : (w₁.append (w₂.append w₃)).getVert i = z₁ := by
        rw [Walk.getVert_append']
        split_ifs
        · rw [← ht₁.1, Walk.getVert_length]
        · omega
      have h2 : (w₁'.append (w₂'.append w₃')).getVert i = z₂ := by
        rw [Walk.getVert_append']
        split_ifs
        · rw [← ht₂.1, Walk.getVert_length]
        · omega
      rw [← h1, ← h2]
      exact congrArg (Walk.getVert · i) happ
    subst hz
    obtain ⟨rfl, happ2⟩ := append_inj_of_length_eq happ (ht₁.1.trans ht₂.1.symm)
    obtain ⟨rfl, rfl⟩ := append_inj_of_length_eq happ2 (ht₁.2.1.trans ht₂.2.1.symm)
    rfl
  · intro w hw
    rw [mem_repeatWalkFinset_iff] at hw
    obtain ⟨hl1, hl2, hl3, happ⟩ := walk_split_three hij hjk w hw.1 hw.2
    refine ⟨⟨w.getVert i, w.take i,
      ((w.drop i).take (j - i)).copy rfl
        ((Walk.drop_getVert w i (j - i)).trans (by rw [Nat.add_sub_cancel' hij, ← hw.2])),
      (w.drop j).copy hw.2.symm rfl⟩, ?_, happ⟩
    simp only [T, Finset.mem_sigma, Finset.mem_univ, Finset.mem_product,
      mem_finsetWalkLength_iff, true_and]
    exact ⟨hl1, hl2, hl3⟩

/-- Matrix factorization for repeating-node walks: for `i ≤ j ≤ k`, the walk matrix
`repeatWalkMatrix G R k i j` equals `A^i * (1 ⊙ A^(j - i)) * A^(k - j)`. -/
theorem repeatWalkMatrix_eq {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Semiring R] {k i j : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    repeatWalkMatrix G R k i j =
      G.adjMatrix R ^ i * (1 ⊙ (G.adjMatrix R ^ (j - i))) * G.adjMatrix R ^ (k - j) := by
  ext u v
  rw [repeatWalkMatrix_apply, card_repeatWalkFinset_eq G hij hjk u v, Nat.cast_sum]
  rw [Matrix.one_hadamard, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal, Matrix.diag_apply, Nat.cast_mul]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [← walkSetMatrix_finsetWalkLength_eq_adjMatrix_pow, walkSetMatrix_apply]

private lemma transpose_adjMatrix_pow {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Semiring R] (a : ℕ) :
    (G.adjMatrix R ^ a)ᵀ = G.adjMatrix R ^ a := by
  rw [← walkSetMatrix_finsetWalkLength_eq_adjMatrix_pow, walkSetMatrix_transpose]
  congr 1
  ext u v w
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_finsetWalkLength_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w', hl, rfl⟩
    simpa using hl
  · intro hl
    exact ⟨w.reverse, by simpa using hl, Walk.reverse_reverse w⟩

/-- Reversal symmetry for repeating-node walk matrices: for `i ≤ j ≤ k`, reversing walks yields
`repeatWalkMatrix G R k (k - j) (k - i) = (repeatWalkMatrix G R k i j)ᵀ`. -/
theorem repeatWalkMatrix_reverse_eq_transpose {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] {k i j : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) :
    repeatWalkMatrix G R k (k - j) (k - i) = (repeatWalkMatrix G R k i j)ᵀ := by
  have hkj_le : k - j ≤ k - i := Nat.sub_le_sub_left hij k
  have hki_le : k - i ≤ k := Nat.sub_le k i
  rw [repeatWalkMatrix_eq G R hkj_le hki_le, repeatWalkMatrix_eq G R hij hjk]
  rw [show (k - i) - (k - j) = j - i by omega, show k - (k - i) = i by omega]
  ext u v
  rw [Matrix.transpose_apply, Matrix.one_hadamard, Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal, Matrix.diag_apply,
    ← walkSetMatrix_finsetWalkLength_eq_adjMatrix_pow, walkSetMatrix_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hrev (a : ℕ) (x y : V) :
      (G.finsetWalkLength a x y).card = (G.finsetWalkLength a y x).card := by
    have h := congrFun (congrFun (transpose_adjMatrix_pow G ℕ a) x) y
    simpa [← walkSetMatrix_finsetWalkLength_eq_adjMatrix_pow, walkSetMatrix_apply] using h.symm
  rw [hrev (k - j) u z, hrev i z v]
  simp only [← Nat.cast_mul]
  congr 1
  ring

end RepeatingNodeWalks

/-! ### 2. General Path-Matrix Decomposition and Strict Inclusion -/

section PathDecomposition

/-- The finset of ordered index pairs `(i, j)` with `i + 2 ≤ j ≤ k`. -/
@[expose] def repeatPairs (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter fun p ↦ p.1 + 2 ≤ p.2

/-- Definitional unfolding of `repeatPairs`. -/
theorem repeatPairs_def (k : ℕ) :
    repeatPairs k =
      (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter fun p ↦ p.1 + 2 ≤ p.2 := rfl

/-- Membership characterization for `repeatPairs`. -/
@[simp, grind =]
theorem mem_repeatPairs_iff {k : ℕ} {p : ℕ × ℕ} :
    p ∈ repeatPairs k ↔ p.1 + 2 ≤ p.2 ∧ p.2 ≤ k := by
  simp only [repeatPairs_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff]
  omega

/-- There are `k * (k - 1) / 2` pairs `(i, j)` with `i + 2 ≤ j ≤ k`. -/
theorem card_repeatPairs (k : ℕ) : (repeatPairs k).card = k * (k - 1) / 2 := by
  induction k with
  | zero => simp [repeatPairs_def]
  | succ k ih =>
    let slice : Finset (ℕ × ℕ) := (Finset.range k).image fun i ↦ (i, k + 1)
    have hsplit : repeatPairs (k + 1) = repeatPairs k ∪ slice := by
      ext ⟨i, j⟩
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, mem_repeatPairs_iff,
        slice, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hj : j = k + 1
        · exact Or.inr ⟨i, by omega, rfl, hj.symm⟩
        · exact Or.inl ⟨h1, by omega⟩
      · rintro (⟨h1, h2⟩ | ⟨i', hi', rfl, hj⟩)
        · exact ⟨h1, by omega⟩
        · exact ⟨by omega, by omega⟩
    have hdisj : Disjoint (repeatPairs k) slice := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      rw [mem_repeatPairs_iff] at h1
      simp only [slice, Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h2
      obtain ⟨_, _, _, hj_eq⟩ := h2
      dsimp only at h1
      omega
    have hcard_slice : slice.card = k := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), Finset.card_range]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, hcard_slice]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      have hmul1 : 2 * ((k + 1) * k / 2) = (k + 1) * k :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd
      have hmul2 : 2 * ((k + 1 + 1) * (k + 1) / 2) = (k + 1 + 1) * (k + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1 + 1)).two_dvd
      have hstep : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      omega

/-- Every walk of length `k` from `u` to `v` is either a simple path or belongs to
`repeatWalkFinset G k i j u v` for some `(i, j) ∈ repeatPairs k`. -/
theorem finsetWalkLength_eq_biUnion_repeatWalkFinset_union_pathFinset {V : Type*}
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (k : ℕ) (u v : V) :
    G.finsetWalkLength k u v =
      ((repeatPairs k).biUnion fun p ↦ repeatWalkFinset G k p.1 p.2 u v) ∪ pathFinset G k u v := by
  ext w
  simp only [Finset.mem_union, Finset.mem_biUnion, mem_repeatPairs_iff,
    mem_repeatWalkFinset_iff, mem_pathFinset_iff, mem_finsetWalkLength_iff]
  refine ⟨fun hlen ↦ ?_, ?_⟩
  · by_cases hp : w.IsPath
    · exact Or.inr ⟨hp, hlen⟩
    · refine Or.inl ?_
      rw [Walk.isPath_iff_injective_get_support] at hp
      have hne : ∃ a b : Fin w.support.length, a ≠ b ∧ w.support.get a = w.support.get b := by
        by_contra! hinj
        exact hp fun a b hab ↦ by by_contra hne'; exact hinj a b hne' hab
      obtain ⟨a, b, hab, hget⟩ := hne
      wlog hlt : a < b generalizing a b
      · exact this b a hab.symm hget.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
      have ha_lt : (a : ℕ) < w.length + 1 := Walk.length_support w ▸ a.isLt
      have hb_lt : (b : ℕ) < w.length + 1 := Walk.length_support w ▸ b.isLt
      have ha_le : (a : ℕ) ≤ w.length := by omega
      have hb_le : (b : ℕ) ≤ w.length := by omega
      have hvert : w.getVert a = w.getVert b := by
        rw [Walk.getVert_eq_support_getElem w ha_le, Walk.getVert_eq_support_getElem w hb_le]
        simpa using hget
      have hnot_succ : (b : ℕ) ≠ (a : ℕ) + 1 := by
        intro hsucc
        have hadj := w.adj_getVert_succ (i := a) (by omega)
        rw [← hsucc] at hadj
        exact G.ne_of_adj hadj hvert
      refine ⟨(a, b), ⟨by omega, hlen ▸ hb_le⟩, hlen, hvert⟩
  · rintro (⟨_, _, hlen, _⟩ | ⟨_, hlen⟩) <;> exact hlen

/-- No walk of length `k` can simultaneously lie in `repeatWalkFinset G k p.1 p.2 u v`
(for `p ∈ repeatPairs k`) and be a simple path in `pathFinset G k u v`. -/
theorem disjoint_repeatWalkFinset_pathFinset {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ repeatPairs k) (u v : V) :
    Disjoint (repeatWalkFinset G k p.1 p.2 u v) (pathFinset G k u v) := by
  rw [Finset.disjoint_left]
  intro w hrep hpath
  rw [mem_repeatPairs_iff] at hp
  rw [mem_repeatWalkFinset_iff] at hrep
  rw [mem_pathFinset_iff] at hpath
  have hinj := (Walk.isPath_iff_injective_get_support w).mp hpath.1
  have h1_lt : p.1 < w.support.length := by rw [Walk.length_support, hpath.2]; omega
  have h2_lt : p.2 < w.support.length := by rw [Walk.length_support, hpath.2]; omega
  have hget : w.support.get ⟨p.1, h1_lt⟩ = w.support.get ⟨p.2, h2_lt⟩ := by
    simp only [List.get_eq_getElem]
    rw [← Walk.getVert_eq_support_getElem w (by omega),
      ← Walk.getVert_eq_support_getElem w (by omega)]
    exact hrep.2
  have heq : (⟨p.1, h1_lt⟩ : Fin w.support.length) = ⟨p.2, h2_lt⟩ := hinj hget
  have hval := congrArg Fin.val heq
  dsimp only at hval
  omega

/-- General set-subtraction identity for the path matrix of length `k` over a ring `R`:
`pathMatrix G R k` equals `G.adjMatrix R ^ k` minus the walk-set matrix of the union of all
repeating-node walk sets `repeatWalkFinset G k p.1 p.2` with `p ∈ repeatPairs k`. -/
theorem pathMatrix_eq_adjMatrix_pow_sub_repeatUnion {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Ring R] (k : ℕ) :
    pathMatrix G R k =
      G.adjMatrix R ^ k -
        walkSetMatrix G R
          (fun u v ↦ (repeatPairs k).biUnion fun p ↦ repeatWalkFinset G k p.1 p.2 u v) := by
  rw [← walkSetMatrix_finsetWalkLength_eq_adjMatrix_pow]
  have hsub : ∀ u v : V,
      ((repeatPairs k).biUnion fun p ↦ repeatWalkFinset G k p.1 p.2 u v) ⊆
        G.finsetWalkLength k u v := by
    intro u v w hw
    rw [finsetWalkLength_eq_biUnion_repeatWalkFinset_union_pathFinset]
    exact Finset.mem_union_left _ hw
  rw [walkSetMatrix_sub G R hsub, pathMatrix_def]
  congr 1
  ext u v w
  rw [Finset.mem_sdiff, finsetWalkLength_eq_biUnion_repeatWalkFinset_union_pathFinset,
    Finset.mem_union]
  refine ⟨fun hw_path ↦ ⟨Or.inr hw_path, fun hw_in ↦ ?_⟩, ?_⟩
  · rw [Finset.mem_biUnion] at hw_in
    obtain ⟨p, hp, hwp⟩ := hw_in
    exact (Finset.disjoint_left.mp (disjoint_repeatWalkFinset_pathFinset G hp u v) hwp) hw_path
  · rintro ⟨hw_in | hw_path, hw_not⟩
    · exact (hw_not hw_in).elim
    · exact hw_path

private def oscillateWalk {V : Type*} {G : SimpleGraph V} (u v : V) (hadj : G.Adj u v) :
    (k : ℕ) → G.Walk u (if Even k then u else v)
  | 0 => Walk.nil
  | k + 1 =>
    (Walk.cons hadj (oscillateWalk v u hadj.symm k)).copy rfl
      (by simp only [Nat.even_add_one, ite_not])

private lemma oscillateWalk_length {V : Type*} {G : SimpleGraph V} (u v : V) (hadj : G.Adj u v)
    (k : ℕ) :
    (oscillateWalk u v hadj k).length = k := by
  induction k generalizing u v with
  | zero => rfl
  | succ k ih =>
    simp [oscillateWalk, ih v u hadj.symm]

private lemma oscillateWalk_getVert_two {V : Type*} {G : SimpleGraph V} (u v : V)
    (hadj : G.Adj u v) (k : ℕ) :
    (oscillateWalk u v hadj (k + 2)).getVert 2 = u := by
  simp [oscillateWalk]

/-- For `k ≥ 2` and an edge `G.Adj u v`, oscillating along `u ↔ v` yields a length-`k` walk from
`u` to `if Even k then u else v` that is not a simple path. -/
theorem pathFinset_oscillating_ne_finsetWalkLength_of_adj {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) {u v : V}
    (hadj : G.Adj u v) :
    pathFinset G k u (if Even k then u else v) ≠
      G.finsetWalkLength k u (if Even k then u else v) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let w := oscillateWalk u v hadj (m + 2)
  have hmem_walk : w ∈ G.finsetWalkLength (m + 2) u (if Even (m + 2) then u else v) := by
    rw [mem_finsetWalkLength_iff]
    exact oscillateWalk_length u v hadj (m + 2)
  have hnot_path : w ∉ pathFinset G (m + 2) u (if Even (m + 2) then u else v) := by
    rw [mem_pathFinset_iff_getVert_inj]
    rintro ⟨_, hinj⟩
    have h02 : w.getVert ((⟨0, by omega⟩ : Fin (m + 2 + 1)) : ℕ) =
        w.getVert ((⟨2, by omega⟩ : Fin (m + 2 + 1)) : ℕ) := by
      dsimp only
      rw [Walk.getVert_zero, oscillateWalk_getVert_two]
    have heq := Fin.mk.inj (hinj h02)
    omega
  intro heq
  rw [heq] at hnot_path
  exact hnot_path hmem_walk

/-- For `k ≥ 2`, on any graph with an edge `G.Adj u v`, the length-`k` path finset family
`pathFinset G k` is strictly smaller than the length-`k` walk finset family
`G.finsetWalkLength k` (Section 2.1 remark `\mathcal{P}[k] \subsetneq \mathcal{W}[k]`). -/
theorem pathFinset_ne_finsetWalkLength_of_adj {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {k : ℕ} {u v : V} (hk : 2 ≤ k) (hadj : G.Adj u v) :
    pathFinset G k ≠ G.finsetWalkLength k := by
  intro heq
  exact pathFinset_oscillating_ne_finsetWalkLength_of_adj G hk hadj
    (congrFun (congrFun heq u) (if Even k then u else v))

/-- Over any characteristic-zero semiring `R`, for `k ≥ 2` and an edge `G.Adj u v`, the path
matrix `pathMatrix G R k` differs from `G.adjMatrix R ^ k`. -/
theorem pathMatrix_ne_adjMatrix_pow_of_adj {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] [CharZero R]
    {k : ℕ} {u v : V} (hk : 2 ≤ k) (hadj : G.Adj u v) :
    pathMatrix G R k ≠ G.adjMatrix R ^ k := by
  let t := if Even k then u else v
  have hsub : pathFinset G k u t ⊆ G.finsetWalkLength k u t :=
    pathFinset_subset_finsetWalkLength G k u t
  have hne : pathFinset G k u t ≠ G.finsetWalkLength k u t :=
    pathFinset_oscillating_ne_finsetWalkLength_of_adj G hk hadj
  have hlt : (pathFinset G k u t).card < (G.finsetWalkLength k u t).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  intro heq
  have hentry := congrFun (congrFun heq u) t
  rw [pathMatrix_apply, ← walkSetMatrix_finsetWalkLength_eq_adjMatrix_pow,
    walkSetMatrix_apply, Nat.cast_inj] at hentry
  omega

end PathDecomposition

end Papers.arxiv_2209_08840
