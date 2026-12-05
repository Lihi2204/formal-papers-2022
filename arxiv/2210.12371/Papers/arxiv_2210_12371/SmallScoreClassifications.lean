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

public import Papers.arxiv_2210_12371.SmallMatrices

import Mathlib.Tactic.FinCases

/-!
# Small-Order Score-Vector Classifications and Pairwise Non-Isomorphisms

Isomorphism classifications and pairwise non-isomorphism theorems for small tournament matrices
from Matt Burnham, *Structure of singular and nonsingular tournament matrices*
(`arXiv:2210.12371v1`, `main.tex`).

## Main declarations

- `not_submatrix_perm_alt7Mat1_paper7Mat2`, `not_submatrix_perm_alt7Mat1_paper7Mat3`,
  `not_submatrix_perm_paper7Mat2_paper7Mat3`, `pairwise_not_submatrix_perm_order7_singular`,
  `pairwise_isEmpty_iso_matrixToDigraph_order7_singular`: pairwise non-isomorphism of the three
  order-`7` singular maximizers `alt7Mat1`, `paper7Mat2`, `paper7Mat3` of score vector
  `(1, 2, 2, 3, 4, 4, 5)` (`main.tex`, lines 209–233).
- `exists_iso_upsetOrder3Mat_of_sortedOutDegreeSeq`,
  `exists_iso_upsetOrder4Mat_of_sortedOutDegreeSeq`,
  `exists_iso_upsetOrder5Mat_of_sortedOutDegreeSeq`: score-vector uniqueness and isomorphism
  classifications of tournaments of orders `3`, `4`, and `5` with upset score vectors
  `(1, 1, 1)`, `(1, 1, 2, 2)`, and `(1, 1, 2, 3, 3)` (`main.tex`, lines 353–385).
-/

public section

namespace Papers.arxiv_2210_12371

open Matrix

/-! ### 1. Pairwise Non-Isomorphism of the Three Order-7 Singular Maximizers -/

private lemma order7ScoreVec_perm_bounds :
    ∀ p : Fin 7 × Fin 7, order7ScoreVec p.1 = order7ScoreVec p.2 →
      (p.2 = 0 → p.1 = 0) ∧ (p.2 = 3 → p.1 = 3) ∧ (p.2 = 6 → p.1 = 6) ∧
      (p.2 = 1 → p.1 = 1 ∨ p.1 = 2) ∧ (p.2 = 2 → p.1 = 1 ∨ p.1 = 2) ∧
      (p.2 = 4 → p.1 = 4 ∨ p.1 = 5) ∧ (p.2 = 5 → p.1 = 4 ∨ p.1 = 5) := by
  simp only [order7ScoreVec_apply]
  decide

private lemma perm_eq_of_rowSum_order7 {A B : Matrix (Fin 7) (Fin 7) ℤ}
    (hA : ∀ i : Fin 7, ∑ j : Fin 7, A i j = (order7ScoreVec i : ℤ))
    (hB : ∀ i : Fin 7, ∑ j : Fin 7, B i j = (order7ScoreVec i : ℤ))
    {σ : Equiv.Perm (Fin 7)} (h : A.submatrix σ σ = B) :
    σ 0 = 0 ∧ σ 3 = 3 ∧ σ 6 = 6 ∧ (σ 1 = 1 ∨ σ 1 = 2) ∧ (σ 2 = 1 ∨ σ 2 = 2) ∧
      (σ 4 = 4 ∨ σ 4 = 5) ∧ (σ 5 = 4 ∨ σ 5 = 5) := by
  have hscore : ∀ i : Fin 7, order7ScoreVec (σ i) = order7ScoreVec i := fun i ↦ by
    have hi : ∑ j : Fin 7, (A.submatrix σ σ) i j = ∑ j : Fin 7, B i j := by rw [h]
    have hsum : ∑ j : Fin 7, A (σ i) (σ j) = ∑ j : Fin 7, A (σ i) j :=
      Equiv.sum_comp σ (fun j ↦ A (σ i) j)
    simp only [submatrix_apply] at hi
    rw [hsum, hA (σ i), hB i] at hi; exact Nat.cast_injective hi
  exact ⟨(order7ScoreVec_perm_bounds (σ 0, 0) (hscore 0)).1 rfl,
    (order7ScoreVec_perm_bounds (σ 3, 3) (hscore 3)).2.1 rfl,
    (order7ScoreVec_perm_bounds (σ 6, 6) (hscore 6)).2.2.1 rfl,
    (order7ScoreVec_perm_bounds (σ 1, 1) (hscore 1)).2.2.2.1 rfl,
    (order7ScoreVec_perm_bounds (σ 2, 2) (hscore 2)).2.2.2.2.1 rfl,
    (order7ScoreVec_perm_bounds (σ 4, 4) (hscore 4)).2.2.2.2.2.1 rfl,
    (order7ScoreVec_perm_bounds (σ 5, 5) (hscore 5)).2.2.2.2.2.2 rfl⟩

private lemma submatrix_perm_entry {A B : Matrix (Fin 7) (Fin 7) ℤ} {σ : Equiv.Perm (Fin 7)}
    (h : A.submatrix σ σ = B) (i j : Fin 7) : A (σ i) (σ j) = B i j := by
  simpa [submatrix_apply] using congrFun (congrFun h i) j

/-- `alt7Mat1` and `paper7Mat2` are not permutation-isomorphic. -/
theorem not_submatrix_perm_alt7Mat1_paper7Mat2 :
    ∀ σ : Equiv.Perm (Fin 7), alt7Mat1.submatrix σ σ ≠ paper7Mat2 := by
  intro σ h
  obtain ⟨h0, _, h6, h1, h2, _, h5⟩ := perm_eq_of_rowSum_order7
    alt7Mat1_tournament_and_scores.2.2 paper7Mat2_tournament_and_scores.2.2 h
  have hσ2 : σ 2 = 1 := h2.resolve_right fun h22 ↦ by
    have h02 := submatrix_perm_entry h 0 2
    rw [h0, h22] at h02
    exact (by simp [alt7Mat1_apply, paper7Mat2_apply] : alt7Mat1 0 2 ≠ paper7Mat2 0 2) h02
  have hσ1 : σ 1 = 2 := h1.resolve_left fun h11 ↦
    (by decide : (1 : Fin 7) ≠ 2) (σ.injective (h11.trans hσ2.symm))
  have hσ5 : σ 5 = 5 := h5.resolve_left fun h54 ↦ by
    have h56 := submatrix_perm_entry h 5 6
    rw [h54, h6] at h56
    exact (by simp [alt7Mat1_apply, paper7Mat2_apply] : alt7Mat1 4 6 ≠ paper7Mat2 5 6) h56
  have h15 := submatrix_perm_entry h 1 5
  rw [hσ1, hσ5] at h15
  exact (by simp [alt7Mat1_apply, paper7Mat2_apply] : alt7Mat1 2 5 ≠ paper7Mat2 1 5) h15

/-- `alt7Mat1` and `paper7Mat3` are not permutation-isomorphic. -/
theorem not_submatrix_perm_alt7Mat1_paper7Mat3 :
    ∀ σ : Equiv.Perm (Fin 7), alt7Mat1.submatrix σ σ ≠ paper7Mat3 := by
  intro σ h
  obtain ⟨h0, h3, _, h1, h2, _, _⟩ := perm_eq_of_rowSum_order7
    alt7Mat1_tournament_and_scores.2.2 paper7Mat3_tournament_and_scores.2.2 h
  have hσ2 : σ 2 = 1 := h2.resolve_right fun h22 ↦ by
    have h02 := submatrix_perm_entry h 0 2
    rw [h0, h22] at h02
    exact (by simp [alt7Mat1_apply, paper7Mat3_apply] : alt7Mat1 0 2 ≠ paper7Mat3 0 2) h02
  have hσ1 : σ 1 = 2 := h1.resolve_left fun h11 ↦
    (by decide : (1 : Fin 7) ≠ 2) (σ.injective (h11.trans hσ2.symm))
  have h13 := submatrix_perm_entry h 1 3
  rw [hσ1, h3] at h13
  exact (by simp [alt7Mat1_apply, paper7Mat3_apply] : alt7Mat1 2 3 ≠ paper7Mat3 1 3) h13

/-- `paper7Mat2` and `paper7Mat3` are not permutation-isomorphic. -/
theorem not_submatrix_perm_paper7Mat2_paper7Mat3 :
    ∀ σ : Equiv.Perm (Fin 7), paper7Mat2.submatrix σ σ ≠ paper7Mat3 := by
  intro σ h
  obtain ⟨h0, h3, _, h1, h2, _, _⟩ := perm_eq_of_rowSum_order7
    paper7Mat2_tournament_and_scores.2.2 paper7Mat3_tournament_and_scores.2.2 h
  have hσ2 : σ 2 = 2 := h2.resolve_left fun h21 ↦ by
    have h02 := submatrix_perm_entry h 0 2
    rw [h0, h21] at h02
    exact (by simp [paper7Mat2_apply, paper7Mat3_apply] : paper7Mat2 0 1 ≠ paper7Mat3 0 2) h02
  have hσ1 : σ 1 = 1 := h1.resolve_right fun h12 ↦
    (by decide : (1 : Fin 7) ≠ 2) (σ.injective (h12.trans hσ2.symm))
  have h13 := submatrix_perm_entry h 1 3
  rw [hσ1, h3] at h13
  exact (by simp [paper7Mat2_apply, paper7Mat3_apply] : paper7Mat2 1 3 ≠ paper7Mat3 1 3) h13

private lemma not_submatrix_perm_symm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (h : ∀ σ : Equiv.Perm (Fin n), A.submatrix σ σ ≠ B) :
    ∀ σ : Equiv.Perm (Fin n), B.submatrix σ σ ≠ A := fun σ hBA ↦ by
  apply h σ.symm
  ext i j
  have h' := congrFun (congrFun hBA (σ.symm i)) (σ.symm j)
  simpa [submatrix_apply] using h'.symm

/-- The three singular order-7 tournament matrices `alt7Mat1`, `paper7Mat2`, and `paper7Mat3` of
score vector `(1, 2, 2, 3, 4, 4, 5)` are pairwise non-isomorphic. -/
theorem pairwise_not_submatrix_perm_order7_singular :
    Pairwise (fun i j : Fin 3 ↦ ∀ σ : Equiv.Perm (Fin 7),
      (![alt7Mat1, paper7Mat2, paper7Mat3] i).submatrix σ σ ≠
        ![alt7Mat1, paper7Mat2, paper7Mat3] j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact (hij rfl).elim
    | exact not_submatrix_perm_alt7Mat1_paper7Mat2
    | exact not_submatrix_perm_alt7Mat1_paper7Mat3
    | exact not_submatrix_perm_paper7Mat2_paper7Mat3
    | exact not_submatrix_perm_symm not_submatrix_perm_alt7Mat1_paper7Mat2
    | exact not_submatrix_perm_symm not_submatrix_perm_alt7Mat1_paper7Mat3
    | exact not_submatrix_perm_symm not_submatrix_perm_paper7Mat2_paper7Mat3

/-- The digraphs associated to `alt7Mat1`, `paper7Mat2`, and `paper7Mat3` are pairwise
non-isomorphic. -/
theorem pairwise_isEmpty_iso_matrixToDigraph_order7_singular :
    Pairwise (fun i j : Fin 3 ↦
      IsEmpty ((matrixToDigraph (![alt7Mat1, paper7Mat2, paper7Mat3] i)).Iso
        (matrixToDigraph (![alt7Mat1, paper7Mat2, paper7Mat3] j)))) := by
  intro i j hij
  have hT : ∀ k : Fin 3, IsTournamentMatrix (![alt7Mat1, paper7Mat2, paper7Mat3] k) := fun k ↦ by
    fin_cases k
    exacts [isTournamentMatrix_alt7Mat1, isTournamentMatrix_paper7Mat2,
      isTournamentMatrix_paper7Mat3]
  exact isEmpty_iso_matrixToDigraph_of_not_submatrix_perm (hT i) (hT j)
    (pairwise_not_submatrix_perm_order7_singular hij)

/-! ### 2. Order-3, 4, and 5 Score-Vector Classifications -/

private lemma exists_iso_fin_sorted_of_sortedOutDegreeSeq {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {n : ℕ} (hcard : Fintype.card V = n) {target : Fin n → ℕ}
    (hseq : ∀ i : Fin n, D.sortedOutDegreeSeq (i.cast hcard.symm) = target i) :
    ∃ D' : Digraph (Fin n), Nonempty (D.Iso D') ∧ D'.IsTournament ∧
      ∀ i : Fin n, D'.outDegree i = target i := by
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let σ₀ : Equiv.Perm (Fin (Fintype.card V)) := Tuple.sort (D.outDegree ∘ e₀.symm)
  let φ : V ≃ Fin n := (e₀.trans σ₀.symm).trans (finCongr hcard)
  let D' : Digraph (Fin n) := D.mapEquiv φ
  refine ⟨D', ⟨D.isoMapEquiv φ⟩, (D.isoMapEquiv φ).isTournament_iff.mp hD, fun i ↦ ?_⟩
  have h1 : D'.outDegree i = D.outDegree (φ.symm i) := by
    simpa [D', Digraph.isoMapEquiv_apply] using (D.isoMapEquiv φ).outDegree_eq (φ.symm i)
  have h2 : D.outDegree (φ.symm i) = D.sortedOutDegreeSeq (i.cast hcard.symm) := by
    rw [D.sortedOutDegreeSeq_eq_comp_sort e₀]; rfl
  rw [h1, h2, hseq i]

private lemma exists_swap_iso_fin {n : ℕ} {D : Digraph (Fin n)} {target : Fin n → ℕ}
    (hD : D.IsTournament) (hdeg : ∀ i : Fin n, D.outDegree i = target i)
    {a b : Fin n} (htab : target a = target b) :
    let D' := D.mapEquiv (Equiv.swap a b)
    Nonempty (D.Iso D') ∧ D'.IsTournament ∧ (∀ i : Fin n, D'.outDegree i = target i) ∧
      ∀ u v : Fin n, D'.Adj u v ↔ D.Adj (Equiv.swap a b u) (Equiv.swap a b v) := by
  let e : Equiv.Perm (Fin n) := Equiv.swap a b
  let D' := D.mapEquiv e
  refine ⟨⟨D.isoMapEquiv e⟩, (D.isoMapEquiv e).isTournament_iff.mp hD, fun i ↦ ?_,
    fun u v ↦ by simp [Digraph.mapEquiv_adj]⟩
  have h1 : D'.outDegree i = D.outDegree (e.symm i) := by
    simpa [D', Digraph.isoMapEquiv_apply] using (D.isoMapEquiv e).outDegree_eq (e.symm i)
  rw [h1, hdeg]
  change target (Equiv.swap a b i) = target i
  by_cases ha : i = a
  · subst ha; simp [htab]
  · by_cases hb : i = b
    · subst hb; simp [htab]
    · simp [Equiv.swap_apply_of_ne_of_ne ha hb]

private lemma wlog_adj_swap {n : ℕ} {D : Digraph (Fin n)} {target : Fin n → ℕ}
    (hD : D.IsTournament) (hdeg : ∀ i : Fin n, D.outDegree i = target i)
    {a b : Fin n} (hne : a ≠ b) (htab : target a = target b) :
    ∃ D' : Digraph (Fin n),
      Nonempty (D.Iso D') ∧ D'.IsTournament ∧ (∀ i : Fin n, D'.outDegree i = target i) ∧
      D'.Adj a b := by
  by_cases hab : D.Adj a b
  · exact ⟨D, ⟨RelIso.refl _⟩, hD, hdeg, hab⟩
  · have hba : D.Adj b a := (hD.adj_iff_not_adj hne.symm).mpr hab
    obtain ⟨hiso, hD', hdeg', hadj'⟩ := exists_swap_iso_fin hD hdeg htab
    exact ⟨_, hiso, hD', hdeg', (hadj' a b).mpr (by simpa using hba)⟩

private lemma adj_of_outNeighbors {n : ℕ} {D : Digraph (Fin n)} (hD : D.IsTournament)
    {u w : Fin n} (S : Finset (Fin n)) (hcard : D.outDegree u = S.card)
    (hS : ∀ v ∈ S, D.Adj u v) (hwu : w ≠ u) (hw : w ∉ S) : D.Adj w u := by
  classical
  refine (hD.adj_iff_not_adj hwu).mpr fun huw ↦ ?_
  have hsub : insert w S ⊆ Finset.univ.filter (D.Adj u ·) := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxS <;> [simpa using huw; simpa using hS x hxS]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hw, ← D.outDegree_eq_card_filter, hcard] at hle
  omega

private lemma exists_adj_notMem_of_card_lt_outDegree {V : Type*} [Fintype V]
    {D : Digraph V} {u : V} {S : Finset V} (hlt : S.card < D.outDegree u) :
    ∃ w : V, w ∉ S ∧ D.Adj u w := by
  classical
  by_contra! h
  have hsub : Finset.univ.filter (D.Adj u ·) ⊆ S := fun w hw ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    by_contra hwS; exact h w hwS hw
  have hle := Finset.card_le_card hsub
  rw [← D.outDegree_eq_card_filter] at hle; omega

private lemma eq_of_isTournament_le {V : Type*} {D E : Digraph V} (hD : D.IsTournament)
    (hE : E.IsTournament) (hle : ∀ u v, E.Adj u v → D.Adj u v) : D = E := by
  ext u v
  refine ⟨fun huv ↦ ?_, hle u v⟩
  by_contra hnuv
  exact hD.isOriented.not_adj_symm huv
    (hle v u ((hE.adj_iff_not_adj (hD.isLoopless.ne_of_adj huv).symm).mpr hnuv))

/-- Every tournament of order `3` with sorted score vector `(1, 1, 1)` is isomorphic to
`matrixToDigraph upsetOrder3Mat`. -/
theorem exists_iso_upsetOrder3Mat_of_sortedOutDegreeSeq {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) (hcard : Fintype.card V = 3)
    (hseq : ∀ i : Fin 3, D.sortedOutDegreeSeq (i.cast hcard.symm) = 1) :
    Nonempty (D.Iso (matrixToDigraph upsetOrder3Mat)) := by
  obtain ⟨D₀, ⟨iso0⟩, hD₀, hdeg₀⟩ := exists_iso_fin_sorted_of_sortedOutDegreeSeq hD hcard hseq
  obtain ⟨D₁, ⟨iso1⟩, hD₁, hdeg₁, h01⟩ :=
    wlog_adj_swap hD₀ hdeg₀ (by decide : (0 : Fin 3) ≠ 1) rfl
  have h20 : D₁.Adj 2 0 :=
    adj_of_outNeighbors hD₁ {1} (hdeg₁ 0) (by simpa using h01) (by decide) (by decide)
  have h12 : D₁.Adj 1 2 :=
    adj_of_outNeighbors hD₁ {0} (hdeg₁ 2) (by simpa using h20) (by decide) (by decide)
  have heq : D₁ = matrixToDigraph upsetOrder3Mat := by
    refine eq_of_isTournament_le hD₁
      (isTournamentMatrix_upsetOrder3Mat.isTournament_toDigraph (by norm_num))
      fun i j hij ↦ ?_
    replace hij := (Matrix.toDigraph_adj _ i j).mp hij
    fin_cases i <;> fin_cases j <;> simp [upsetOrder3Mat_apply] at hij <;>
      first | exact h01 | exact h12 | exact h20
  exact ⟨heq ▸ (iso0.trans iso1)⟩

/-- Every tournament of order `4` with sorted score vector `(1, 1, 2, 2)` is isomorphic to
`matrixToDigraph upsetOrder4Mat`. -/
theorem exists_iso_upsetOrder4Mat_of_sortedOutDegreeSeq {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) (hcard : Fintype.card V = 4)
    (hseq : ∀ i : Fin 4, D.sortedOutDegreeSeq (i.cast hcard.symm) = ![1, 1, 2, 2] i) :
    Nonempty (D.Iso (matrixToDigraph upsetOrder4Mat)) := by
  obtain ⟨D₀, ⟨iso0⟩, hD₀, hdeg₀⟩ := exists_iso_fin_sorted_of_sortedOutDegreeSeq hD hcard hseq
  obtain ⟨D₁, ⟨iso1⟩, hD₁, hdeg₁, h01⟩ :=
    wlog_adj_swap hD₀ hdeg₀ (by decide : (0 : Fin 4) ≠ 1) rfl
  have h1_alt : D₁.Adj 1 2 ∨ D₁.Adj 1 3 := by
    obtain ⟨w, hw⟩ := D₁.outDegree_pos_iff.mp (by rw [hdeg₁ 1]; decide)
    fin_cases w
    exacts [absurd hw (hD₁.isOriented.not_adj_symm h01),
      absurd hw (hD₁.isLoopless.not_adj_self 1), .inl hw, .inr hw]
  obtain ⟨D₂, ⟨iso2⟩, hD₂, hdeg₂, h01', h12'⟩ : ∃ D₂ : Digraph (Fin 4),
      Nonempty (D₁.Iso D₂) ∧ D₂.IsTournament ∧
      (∀ i : Fin 4, D₂.outDegree i = ![1, 1, 2, 2] i) ∧ D₂.Adj 0 1 ∧ D₂.Adj 1 2 := by
    by_cases h12 : D₁.Adj 1 2
    · exact ⟨D₁, ⟨RelIso.refl _⟩, hD₁, hdeg₁, h01, h12⟩
    · have h13 : D₁.Adj 1 3 := h1_alt.resolve_left h12
      obtain ⟨hiso, hD₂, hdeg₂, hadj₂⟩ :=
        exists_swap_iso_fin hD₁ hdeg₁ (by decide : ![1, 1, 2, 2] 2 = ![1, 1, 2, 2] 3)
      have hsw : Equiv.swap (2 : Fin 4) 3 0 = 0 ∧ Equiv.swap (2 : Fin 4) 3 1 = 1 ∧
          Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
      exact ⟨_, hiso, hD₂, hdeg₂, (hadj₂ 0 1).mpr (by rw [hsw.1, hsw.2.1]; exact h01),
        (hadj₂ 1 2).mpr (by rw [hsw.2.1, hsw.2.2]; exact h13)⟩
  have h20 : D₂.Adj 2 0 :=
    adj_of_outNeighbors hD₂ {1} (hdeg₂ 0) (by simpa using h01') (by decide) (by decide)
  have h30 : D₂.Adj 3 0 :=
    adj_of_outNeighbors hD₂ {1} (hdeg₂ 0) (by simpa using h01') (by decide) (by decide)
  have h31 : D₂.Adj 3 1 :=
    adj_of_outNeighbors hD₂ {2} (hdeg₂ 1) (by simpa using h12') (by decide) (by decide)
  have h23 : D₂.Adj 2 3 :=
    adj_of_outNeighbors hD₂ {0, 1} (hdeg₂ 3)
      (fun v hv ↦ by rcases Finset.mem_insert.mp hv with rfl | hv'
                     · exact h30
                     · exact Finset.mem_singleton.mp hv' ▸ h31) (by decide) (by decide)
  have heq : D₂ = matrixToDigraph upsetOrder4Mat := by
    refine eq_of_isTournament_le hD₂
      (isTournamentMatrix_upsetOrder4Mat.isTournament_toDigraph (by norm_num))
      fun i j hij ↦ ?_
    replace hij := (Matrix.toDigraph_adj _ i j).mp hij
    fin_cases i <;> fin_cases j <;> simp [upsetOrder4Mat_apply] at hij <;>
      first | exact h01' | exact h12' | exact h20 | exact h23 | exact h30 | exact h31
  exact ⟨heq ▸ ((iso0.trans iso1).trans iso2)⟩

/-- Every tournament of order `5` with sorted score vector `(1, 1, 2, 3, 3)` is isomorphic to
either `matrixToDigraph upsetOrder5MatA` or `matrixToDigraph upsetOrder5MatB`. -/
theorem exists_iso_upsetOrder5Mat_of_sortedOutDegreeSeq {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) (hcard : Fintype.card V = 5)
    (hseq : ∀ i : Fin 5, D.sortedOutDegreeSeq (i.cast hcard.symm) = ![1, 1, 2, 3, 3] i) :
    Nonempty (D.Iso (matrixToDigraph upsetOrder5MatA)) ∨
      Nonempty (D.Iso (matrixToDigraph upsetOrder5MatB)) := by
  obtain ⟨D₀, ⟨iso0⟩, hD₀, hdeg₀⟩ := exists_iso_fin_sorted_of_sortedOutDegreeSeq hD hcard hseq
  obtain ⟨D₁, ⟨iso1⟩, hD₁, hdeg₁, h01⟩ :=
    wlog_adj_swap hD₀ hdeg₀ (by decide : (0 : Fin 5) ≠ 1) rfl
  by_cases h12 : D₁.Adj 1 2
  · left
    have h2_alt : D₁.Adj 2 3 ∨ D₁.Adj 2 4 := by
      have hlt : ({0} : Finset (Fin 5)).card < D₁.outDegree 2 := by rw [hdeg₁ 2]; decide
      obtain ⟨w, hw_ne, hw⟩ := exists_adj_notMem_of_card_lt_outDegree hlt
      fin_cases w
      exacts [absurd (Finset.mem_singleton.mpr rfl) hw_ne,
        absurd hw (hD₁.isOriented.not_adj_symm h12),
        absurd hw (hD₁.isLoopless.not_adj_self 2), .inl hw, .inr hw]
    obtain ⟨D₂, ⟨iso2⟩, hD₂, hdeg₂, h01', h12', h23'⟩ : ∃ D₂ : Digraph (Fin 5),
        Nonempty (D₁.Iso D₂) ∧ D₂.IsTournament ∧
        (∀ i : Fin 5, D₂.outDegree i = ![1, 1, 2, 3, 3] i) ∧
        D₂.Adj 0 1 ∧ D₂.Adj 1 2 ∧ D₂.Adj 2 3 := by
      by_cases h23 : D₁.Adj 2 3
      · exact ⟨D₁, ⟨RelIso.refl _⟩, hD₁, hdeg₁, h01, h12, h23⟩
      · have h24 : D₁.Adj 2 4 := h2_alt.resolve_left h23
        obtain ⟨hiso, hD₂, hdeg₂, hadj₂⟩ :=
          exists_swap_iso_fin hD₁ hdeg₁ (by decide : ![1, 1, 2, 3, 3] 3 = ![1, 1, 2, 3, 3] 4)
        have hsw : Equiv.swap (3 : Fin 5) 4 0 = 0 ∧ Equiv.swap (3 : Fin 5) 4 1 = 1 ∧
            Equiv.swap (3 : Fin 5) 4 2 = 2 ∧ Equiv.swap (3 : Fin 5) 4 3 = 4 := by decide
        exact ⟨_, hiso, hD₂, hdeg₂, (hadj₂ 0 1).mpr (by rw [hsw.1, hsw.2.1]; exact h01),
          (hadj₂ 1 2).mpr (by rw [hsw.2.1, hsw.2.2.1]; exact h12),
          (hadj₂ 2 3).mpr (by rw [hsw.2.2.1, hsw.2.2.2]; exact h24)⟩
    have h20' : D₂.Adj 2 0 :=
      adj_of_outNeighbors hD₂ {1} (hdeg₂ 0) (by simpa using h01') (by decide) (by decide)
    have h30' : D₂.Adj 3 0 :=
      adj_of_outNeighbors hD₂ {1} (hdeg₂ 0) (by simpa using h01') (by decide) (by decide)
    have h40' : D₂.Adj 4 0 :=
      adj_of_outNeighbors hD₂ {1} (hdeg₂ 0) (by simpa using h01') (by decide) (by decide)
    have h31' : D₂.Adj 3 1 :=
      adj_of_outNeighbors hD₂ {2} (hdeg₂ 1) (by simpa using h12') (by decide) (by decide)
    have h41' : D₂.Adj 4 1 :=
      adj_of_outNeighbors hD₂ {2} (hdeg₂ 1) (by simpa using h12') (by decide) (by decide)
    have h42' : D₂.Adj 4 2 :=
      adj_of_outNeighbors hD₂ {0, 3} (hdeg₂ 2)
        (fun v hv ↦ by rcases Finset.mem_insert.mp hv with rfl | hv'
                       · exact h20'
                       · exact Finset.mem_singleton.mp hv' ▸ h23') (by decide) (by decide)
    have h34' : D₂.Adj 3 4 :=
      adj_of_outNeighbors hD₂ {0, 1, 2} (hdeg₂ 4)
        (fun v hv ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                       rcases hv with rfl | rfl | rfl <;> assumption) (by decide) (by decide)
    have heq : D₂ = matrixToDigraph upsetOrder5MatA := by
      refine eq_of_isTournament_le hD₂
        (isTournamentMatrix_upsetOrder5MatA.isTournament_toDigraph (by norm_num))
        fun i j hij ↦ ?_
      replace hij := (Matrix.toDigraph_adj _ i j).mp hij
      fin_cases i <;> fin_cases j <;> simp [upsetOrder5MatA_apply] at hij <;>
        first | exact h01' | exact h12' | exact h20' | exact h23' | exact h30' | exact h31' |
          exact h34' | exact h40' | exact h41' | exact h42'
    exact ⟨heq ▸ ((iso0.trans iso1).trans iso2)⟩
  · right
    have h1_alt : D₁.Adj 1 3 ∨ D₁.Adj 1 4 := by
      obtain ⟨w, hw⟩ := D₁.outDegree_pos_iff.mp (by rw [hdeg₁ 1]; decide)
      fin_cases w
      exacts [absurd hw (hD₁.isOriented.not_adj_symm h01),
        absurd hw (hD₁.isLoopless.not_adj_self 1), absurd hw h12, .inl hw, .inr hw]
    obtain ⟨D₂, ⟨iso2⟩, hD₂, hdeg₂, h01', hn12', h13'⟩ : ∃ D₂ : Digraph (Fin 5),
        Nonempty (D₁.Iso D₂) ∧ D₂.IsTournament ∧
        (∀ i : Fin 5, D₂.outDegree i = ![1, 1, 2, 3, 3] i) ∧
        D₂.Adj 0 1 ∧ ¬ D₂.Adj 1 2 ∧ D₂.Adj 1 3 := by
      by_cases h13 : D₁.Adj 1 3
      · exact ⟨D₁, ⟨RelIso.refl _⟩, hD₁, hdeg₁, h01, h12, h13⟩
      · have h14 : D₁.Adj 1 4 := h1_alt.resolve_left h13
        obtain ⟨hiso, hD₂, hdeg₂, hadj₂⟩ :=
          exists_swap_iso_fin hD₁ hdeg₁ (by decide : ![1, 1, 2, 3, 3] 3 = ![1, 1, 2, 3, 3] 4)
        have hsw : Equiv.swap (3 : Fin 5) 4 0 = 0 ∧ Equiv.swap (3 : Fin 5) 4 1 = 1 ∧
            Equiv.swap (3 : Fin 5) 4 2 = 2 ∧ Equiv.swap (3 : Fin 5) 4 3 = 4 := by decide
        exact ⟨_, hiso, hD₂, hdeg₂, (hadj₂ 0 1).mpr (by rw [hsw.1, hsw.2.1]; exact h01),
          fun h ↦ h12 (by rw [← hsw.2.1, ← hsw.2.2.1]; exact (hadj₂ 1 2).mp h),
          (hadj₂ 1 3).mpr (by rw [hsw.2.1, hsw.2.2.2]; exact h14)⟩
    have h21' : D₂.Adj 2 1 := (hD₂.adj_iff_not_adj (by decide)).mpr hn12'
    have h20' : D₂.Adj 2 0 :=
      adj_of_outNeighbors hD₂ {1} (hdeg₂ 0) (by simpa using h01') (by decide) (by decide)
    have h30' : D₂.Adj 3 0 :=
      adj_of_outNeighbors hD₂ {1} (hdeg₂ 0) (by simpa using h01') (by decide) (by decide)
    have h40' : D₂.Adj 4 0 :=
      adj_of_outNeighbors hD₂ {1} (hdeg₂ 0) (by simpa using h01') (by decide) (by decide)
    have h41' : D₂.Adj 4 1 :=
      adj_of_outNeighbors hD₂ {3} (hdeg₂ 1) (by simpa using h13') (by decide) (by decide)
    have h32' : D₂.Adj 3 2 :=
      adj_of_outNeighbors hD₂ {0, 1} (hdeg₂ 2)
        (fun v hv ↦ by rcases Finset.mem_insert.mp hv with rfl | hv'
                       · exact h20'
                       · exact Finset.mem_singleton.mp hv' ▸ h21') (by decide) (by decide)
    have h42' : D₂.Adj 4 2 :=
      adj_of_outNeighbors hD₂ {0, 1} (hdeg₂ 2)
        (fun v hv ↦ by rcases Finset.mem_insert.mp hv with rfl | hv'
                       · exact h20'
                       · exact Finset.mem_singleton.mp hv' ▸ h21') (by decide) (by decide)
    have h34' : D₂.Adj 3 4 :=
      adj_of_outNeighbors hD₂ {0, 1, 2} (hdeg₂ 4)
        (fun v hv ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                       rcases hv with rfl | rfl | rfl <;> assumption) (by decide) (by decide)
    have heq : D₂ = matrixToDigraph upsetOrder5MatB := by
      refine eq_of_isTournament_le hD₂
        (isTournamentMatrix_upsetOrder5MatB.isTournament_toDigraph (by norm_num))
        fun i j hij ↦ ?_
      replace hij := (Matrix.toDigraph_adj _ i j).mp hij
      fin_cases i <;> fin_cases j <;> simp [upsetOrder5MatB_apply] at hij <;>
        first | exact h01' | exact h13' | exact h20' | exact h21' | exact h30' | exact h32' |
          exact h34' | exact h40' | exact h41' | exact h42'
    exact ⟨heq ▸ ((iso0.trans iso1).trans iso2)⟩

end Papers.arxiv_2210_12371
