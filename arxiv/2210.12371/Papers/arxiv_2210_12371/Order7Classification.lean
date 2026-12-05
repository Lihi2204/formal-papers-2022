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

public import Papers.arxiv_2210_12371.ExtremalWitnesses

import Mathlib.Tactic.FinCases

/-!
# Exhaustive Classification of Order-7 Nontrivial Singular Maximizers of `C₃`

Formalizes Section 2 of Matt Burnham, *Structure of singular and nonsingular tournament matrices*
(`arXiv:2210.12371v1`, `main.tex`, lines 209–233), proving there are **exactly three** nonisomorphic
nontrivial singular maximizers of `C₃` of order `7`, all with score vector `(1, 2, 2, 3, 4, 4, 5)`
and isomorphic to `alt7Mat1`, `paper7Mat2`, or `paper7Mat3`.

## Main declarations

- `score_seq_order7_strong_maximizer`: strongly connected order-`7` maximizers have score vector
  `(1, 1, 3, 4, 4, 4, 4)`, `(1, 2, 2, 3, 4, 4, 5)`, or `(2, 2, 2, 2, 3, 5, 5)`.
- `not_det_eq_zero_of_sortedOutDegreeSeq_1134444`,
  `not_det_eq_zero_of_sortedOutDegreeSeq_2222355`: order-`7` tournaments with score vector
  `(1, 1, 3, 4, 4, 4, 4)` or `(2, 2, 2, 2, 3, 5, 5)` are nonsingular over `ℤ`.
- `iso_order7_singular_of_sortedOutDegreeSeq_order7ScoreVec`: singular order-`7` tournaments with
  score vector `(1, 2, 2, 3, 4, 4, 5)` are isomorphic to `alt7Mat1`, `paper7Mat2`, or `paper7Mat3`.
- `order7_nontrivial_singular_maximizer_classification`,
  `order7_nontrivial_singular_maximizer_matrix_classification`,
  `order7_exact_three_nontrivial_singular_maximizers`: exhaustive order-`7` classification.

## Source correspondence & formalization notes

- `main.tex`: Section 2 (lines 209–233).
- Formalization note (`ExtremalWitnesses.lean`): `paper7Mat1` has determinant `1`; `alt7Mat1`
  realizes the third nontrivial singular maximizer class.
-/

public section

namespace Papers.arxiv_2210_12371

open Matrix

/-! ### 1. Score-Vector Exhaustion for Strongly Connected Order-7 Maximizers -/

private def checkScore7 : Bool :=
  (List.range' 1 5).all fun a0 ↦ (List.range' a0 (6 - a0)).all fun a1 ↦
  (List.range' a1 (6 - a1)).all fun a2 ↦ (List.range' a2 (6 - a2)).all fun a3 ↦
  (List.range' a3 (6 - a3)).all fun a4 ↦ (List.range' a4 (6 - a4)).all fun a5 ↦
  (List.range' a5 (6 - a5)).all fun a6 ↦
    if a0 + a1 + a2 + a3 + a4 + a5 + a6 == 21 &&
       a0.choose 2 + a1.choose 2 + a2.choose 2 + a3.choose 2 +
         a4.choose 2 + a5.choose 2 + a6.choose 2 == 27 then
      (a0 == 1 && a1 == 1 && a2 == 3 && a3 == 4 && a4 == 4 && a5 == 4 && a6 == 4) ||
      (a0 == 1 && a1 == 2 && a2 == 2 && a3 == 3 && a4 == 4 && a5 == 4 && a6 == 5) ||
      (a0 == 2 && a1 == 2 && a2 == 2 && a3 == 2 && a4 == 3 && a5 == 5 && a6 == 5)
    else true

private lemma checkScore7_eq_true : checkScore7 = true := by decide

private lemma mem_range'_of_le {a x : ℕ} (hax : a ≤ x) (hx5 : x ≤ 5) :
    x ∈ List.range' a (6 - a) := List.mem_range'.mpr ⟨x - a, by omega, by omega⟩

private lemma order7ScoreVec_eq_vec (i : Fin 7) :
    order7ScoreVec i = ![1, 2, 2, 3, 4, 4, 5] i := by
  fin_cases i <;> simp [order7ScoreVec_apply]

/-- Every strongly connected tournament of order `7` with `C₃ = 8` has sorted score vector
`(1, 1, 3, 4, 4, 4, 4)`, `order7ScoreVec = (1, 2, 2, 3, 4, 4, 5)`, or
`(2, 2, 2, 2, 3, 5, 5)`. -/
theorem score_seq_order7_strong_maximizer {V : Type*} [Fintype V] {D : Digraph V}
    (hcard : Fintype.card V = 7) (hD : D.IsTournament) (hstrong : D.IsStronglyConnected)
    (hC3 : threeCycleCount D = 8) :
    (∀ i : Fin 7, D.sortedOutDegreeSeq (i.cast hcard.symm) = ![1, 1, 3, 4, 4, 4, 4] i) ∨
      (∀ i : Fin 7, D.sortedOutDegreeSeq (i.cast hcard.symm) = order7ScoreVec i) ∨
      (∀ i : Fin 7, D.sortedOutDegreeSeq (i.cast hcard.symm) = ![2, 2, 2, 2, 3, 5, 5] i) := by
  let s : Fin 7 → ℕ := fun i ↦ D.sortedOutDegreeSeq (i.cast hcard.symm)
  have hmono : Monotone s := fun _ _ hij ↦ D.monotone_sortedOutDegreeSeq hij
  have hdeg_bnds : ∀ v : V, 1 ≤ D.outDegree v ∧ D.outDegree v ≤ 5 := fun v ↦ by
    obtain ⟨w, hwv⟩ : ∃ w : V, w ≠ v := by
      by_contra! hall
      have hle : Fintype.card V ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
      omega
    have hout : 0 < D.outDegree v := by
      rcases Relation.ReflTransGen.cases_head (hstrong v w) with rfl | ⟨y, hy, _⟩
      exacts [absurd rfl hwv.symm, D.outDegree_pos_iff.mpr ⟨y, hy⟩]
    have hin : 0 < D.inDegree v := by
      rcases Relation.ReflTransGen.cases_tail (hstrong w v) with rfl | ⟨y, _, hy⟩
      exacts [absurd rfl hwv, D.inDegree_pos_iff.mpr ⟨y, hy⟩]
    have hadd := hD.outDegree_add_inDegree v; omega
  have hb : ∀ i : Fin 7, 1 ≤ s i ∧ s i ≤ 5 := fun i ↦ by
    have hdef := congrFun (D.sortedOutDegreeSeq_eq_comp_sort (Fintype.equivFin V))
      (i.cast hcard.symm)
    simp only [Function.comp_apply] at hdef
    dsimp [s]; rw [hdef]; exact hdeg_bnds _
  have h1' : s 0 + s 1 + s 2 + s 3 + s 4 + s 5 + s 6 = 21 := by
    let e := Fintype.equivFin V; let σ := Tuple.sort (D.outDegree ∘ e.symm)
    have hsum : ∑ i : Fin 7, s i = 21 := by
      have h1 : ∑ i : Fin 7, s i = ∑ j : Fin (Fintype.card V), D.sortedOutDegreeSeq j := by
        simpa [s] using Equiv.sum_comp (finCongr hcard.symm) D.sortedOutDegreeSeq
      have h2 : ∑ j, ((D.outDegree ∘ e.symm) ∘ σ) j = ∑ j, D.outDegree (e.symm j) :=
        Equiv.sum_comp σ fun j ↦ D.outDegree (e.symm j)
      rw [h1, D.sortedOutDegreeSeq_eq_comp_sort e, h2, Equiv.sum_comp e.symm D.outDegree,
        D.sum_outDegree_eq_arcCount, hD.arcCount_eq_choose_two, hcard]; decide
    simpa [Fin.sum_univ_succ, add_assoc] using hsum
  have h2' : (s 0).choose 2 + (s 1).choose 2 + (s 2).choose 2 + (s 3).choose 2 +
      (s 4).choose 2 + (s 5).choose 2 + (s 6).choose 2 = 27 := by
    have hs := threeCycleCount_eq_choose_sub_sum_sorted hD
    have h35 : (Fintype.card V).choose 3 = 35 := by rw [hcard]; decide
    have hsum : ∑ i : Fin 7, (s i).choose 2 = 27 := by
      have h1 : ∑ i : Fin 7, (s i).choose 2 =
          ∑ j : Fin (Fintype.card V), (D.sortedOutDegreeSeq j).choose 2 := by
        simpa [s] using
          Equiv.sum_comp (finCongr hcard.symm) fun j ↦ (D.sortedOutDegreeSeq j).choose 2
      rw [h1]; omega
    simpa [Fin.sum_univ_succ, add_assoc] using hsum
  have hchk := checkScore7_eq_true
  dsimp only [checkScore7] at hchk
  have h0 := List.all_eq_true.mp hchk (s 0) (mem_range'_of_le (hb 0).1 (hb 0).2)
  have h1 := List.all_eq_true.mp h0 (s 1) (mem_range'_of_le (hmono (by decide)) (hb 1).2)
  have h2 := List.all_eq_true.mp h1 (s 2) (mem_range'_of_le (hmono (by decide)) (hb 2).2)
  have h3 := List.all_eq_true.mp h2 (s 3) (mem_range'_of_le (hmono (by decide)) (hb 3).2)
  have h4 := List.all_eq_true.mp h3 (s 4) (mem_range'_of_le (hmono (by decide)) (hb 4).2)
  have h5 := List.all_eq_true.mp h4 (s 5) (mem_range'_of_le (hmono (by decide)) (hb 5).2)
  have h6 := List.all_eq_true.mp h5 (s 6) (mem_range'_of_le (hmono (by decide)) (hb 6).2)
  simp only [h1', h2', beq_self_eq_true, Bool.and_self, ↓reduceIte, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq] at h6
  rcases h6 with (⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩ |
      ⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩) |
      ⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩
  · exact .inl fun i ↦ by change s i = _; fin_cases i <;> assumption
  · exact .inr (.inl fun i ↦ by
      rw [order7ScoreVec_eq_vec i]; change s i = _; fin_cases i <;> assumption)
  · exact .inr (.inr fun i ↦ by change s i = _; fin_cases i <;> assumption)

/-! ### 2. Canonical Vertex Labeling and Degree Uniqueness Helpers -/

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
  let e : Equiv.Perm (Fin n) := Equiv.swap a b; let D' := D.mapEquiv e
  refine ⟨⟨D.isoMapEquiv e⟩, (D.isoMapEquiv e).isTournament_iff.mp hD, fun i ↦ ?_,
    fun u v ↦ by simp [Digraph.mapEquiv_adj]⟩
  have h1 : D'.outDegree i = D.outDegree (e.symm i) := by
    simpa [D', Digraph.isoMapEquiv_apply] using (D.isoMapEquiv e).outDegree_eq (e.symm i)
  rw [h1, hdeg]; change target (Equiv.swap a b i) = target i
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

private lemma det_adjMatrix_eq_of_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    (D.adjMatrix ℤ).det = (E.adjMatrix ℤ).det := by
  classical
  have hmat : D.adjMatrix ℤ = (E.adjMatrix ℤ).submatrix φ.toEquiv φ.toEquiv := by
    ext u v; simp [Digraph.adjMatrix_apply, φ.map_rel_iff]
  rw [hmat, Matrix.det_submatrix_equiv_self φ.toEquiv (E.adjMatrix ℤ)]

private lemma unique_out_neighbor {n : ℕ} {D : Digraph (Fin n)} {u v : Fin n}
    (hdeg : D.outDegree u = 1) (huv : D.Adj u v) : ∀ k, D.Adj u k ↔ k = v := by
  classical
  refine fun k ↦ ⟨fun huk ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ huv⟩
  have hc := Finset.card_le_card (s := ({v, k} : Finset (Fin n)))
    (t := Finset.univ.filter (D.Adj u ·)) fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simpa using huv
      · rw [Finset.mem_singleton.mp hx']; simpa using huk
  rw [Finset.card_pair (Ne.symm hne), ← D.outDegree_eq_card_filter, hdeg] at hc; omega

private lemma unique_in_neighbor {n : ℕ} {D : Digraph (Fin n)} {u v : Fin n}
    (hdeg : D.inDegree v = 1) (huv : D.Adj u v) : ∀ k, D.Adj k v ↔ k = u := by
  classical
  refine fun k ↦ ⟨fun hkv ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ huv⟩
  have hc := Finset.card_le_card (s := ({u, k} : Finset (Fin n)))
    (t := Finset.univ.filter (D.Adj · v)) fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simpa using huv
      · rw [Finset.mem_singleton.mp hx']; simpa using hkv
  rw [Finset.card_pair (Ne.symm hne), ← D.inDegree_eq_card_filter, hdeg] at hc; omega

/-! ### 3. Elimination of `(1, 1, 3, 4, 4, 4, 4)` and `(2, 2, 2, 2, 3, 5, 5)` -/

private def b2z (b : Bool) : ℤ := if b then 1 else 0
private lemma b2z_true : b2z true = 1 := rfl
private lemma b2z_false : b2z false = 0 := rfl

private lemma ite_eq_b2z_decide (P : Prop) [Decidable P] :
    (if P then (1 : ℤ) else 0) = b2z (decide P) := by
  by_cases h : P <;> simp [b2z, h]

private lemma ite_eq_b2z_not_decide {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {b a : V} (hba : b ≠ a) [Decidable (D.Adj b a)] [Decidable (D.Adj a b)] :
    (if D.Adj b a then (1 : ℤ) else 0) = b2z (!decide (D.Adj a b)) := by
  by_cases h : D.Adj a b <;> simp [b2z, h, hD.adj_iff_not_adj hba]

private lemma sum_fin7_eq (f : Fin 7 → ℤ) :
    ∑ k : Fin 7, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  have h : ∑ k : Fin 7, f k = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
  rw [h]; ring

private lemma sum_fin7_val {f : Fin 7 → ℤ} {t : ℤ} (hf : ∑ k : Fin 7, f k = t)
    (s a0 a1 a2 a3 a4 a5 a6 : ℤ) (ht : t = s := by simp)
    (heq : f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 = a0 + a1 + a2 + a3 + a4 + a5 + a6 := by
      rfl) : a0 + a1 + a2 + a3 + a4 + a5 + a6 = s := by
  rw [sum_fin7_eq, ht] at hf; exact heq ▸ hf

private def allBool (f : Bool → Bool) : Bool := f false && f true
private lemma allBool_eq_true {f : Bool → Bool} (h : allBool f = true) (b : Bool) :
    f b = true := by cases b <;> simp_all [allBool]

private def mat1134444 (w3 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56 : Bool) :
    Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i k ↦
    if i == k then 0
    else if i == 0 then b2z (k == 1) else if k == 0 then b2z (i != 1)
    else if i == 1 then b2z (k == if w3 then (3 : Fin 7) else 2)
    else if k == 1 then b2z (i != if w3 then (3 : Fin 7) else 2)
    else match i.1, k.1 with
      | 2, 3 => b2z e23 | 3, 2 => b2z (!e23) | 2, 4 => b2z e24 | 4, 2 => b2z (!e24)
      | 2, 5 => b2z e25 | 5, 2 => b2z (!e25) | 2, 6 => b2z e26 | 6, 2 => b2z (!e26)
      | 3, 4 => b2z e34 | 4, 3 => b2z (!e34) | 3, 5 => b2z e35 | 5, 3 => b2z (!e35)
      | 3, 6 => b2z e36 | 6, 3 => b2z (!e36) | 4, 5 => b2z e45 | 5, 4 => b2z (!e45)
      | 4, 6 => b2z e46 | 6, 4 => b2z (!e46) | 5, 6 => b2z e56 | 6, 5 => b2z (!e56)
      | _, _ => 0

private def check1134444_leaf (w3 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56 : Bool) : Bool :=
  let s5 := 2 + b2z (!e25) + b2z (!e35) + b2z (!e45) + b2z e56
  let s6 := 2 + b2z (!e26) + b2z (!e36) + b2z (!e46) + b2z (!e56)
  if s5 != 4 || s6 != 4 then true else
    let p := pairListDet 7 (intMatRows (mat1134444 w3 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56))
    p.2 == 1 && p.1 != 0

private def check1134444_row4 (w3 e23 e24 e25 e26 e34 e35 e36 : Bool) : Bool :=
  allBool fun e45 ↦ allBool fun e46 ↦
    if 2 + b2z (!e24) + b2z (!e34) + b2z e45 + b2z e46 != 4 then true
    else allBool fun e56 ↦ check1134444_leaf w3 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56

private def check1134444_row3 (w3 e23 e24 e25 e26 : Bool) : Bool :=
  allBool fun e34 ↦ allBool fun e35 ↦ allBool fun e36 ↦
    if 1 + b2z (!w3) + b2z (!e23) + b2z e34 + b2z e35 + b2z e36 != 4 then true
    else check1134444_row4 w3 e23 e24 e25 e26 e34 e35 e36

private def check1134444_row2 (w3 : Bool) : Bool :=
  allBool fun e23 ↦ allBool fun e24 ↦ allBool fun e25 ↦ allBool fun e26 ↦
    if 1 + b2z w3 + b2z e23 + b2z e24 + b2z e25 + b2z e26 != 3 then true
    else check1134444_row3 w3 e23 e24 e25 e26

private lemma check1134444_false : check1134444_row2 false = true := by decide
private lemma check1134444_true : check1134444_row2 true = true := by decide

private lemma det_mat1134444_ne_zero {w3 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56 : Bool}
    (hs2 : 1 + b2z w3 + b2z e23 + b2z e24 + b2z e25 + b2z e26 = 3)
    (hs3 : 1 + b2z (!w3) + b2z (!e23) + b2z e34 + b2z e35 + b2z e36 = 4)
    (hs4 : 2 + b2z (!e24) + b2z (!e34) + b2z e45 + b2z e46 = 4)
    (hs5 : 2 + b2z (!e25) + b2z (!e35) + b2z (!e45) + b2z e56 = 4)
    (hs6 : 2 + b2z (!e26) + b2z (!e36) + b2z (!e46) + b2z (!e56) = 4) :
    (mat1134444 w3 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56).det ≠ 0 := by
  have hw : check1134444_row2 w3 = true := by
    cases w3 <;> [exact check1134444_false; exact check1134444_true]
  have h2 := allBool_eq_true (allBool_eq_true (allBool_eq_true (allBool_eq_true hw e23) e24) e25)
    e26
  split_ifs at h2 with hb2; · simp [hs2] at hb2
  have h3 := allBool_eq_true (allBool_eq_true (allBool_eq_true h2 e34) e35) e36
  split_ifs at h3 with hb3; · simp [hs3] at hb3
  have h4 := allBool_eq_true (allBool_eq_true h3 e45) e46
  split_ifs at h4 with hb4; · simp [hs4] at hb4
  have h5 := allBool_eq_true h4 e56
  dsimp only [check1134444_leaf] at h5; split_ifs at h5 with hb5; · simp [hs5, hs6] at hb5
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h5
  let M := mat1134444 w3 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56
  let p := pairListDet 7 (intMatRows M)
  rw [det_int_eq_of_pairListDet M p.1 (Prod.ext rfl h5.1)]; exact h5.2

private lemma mat1134444_rowSums {w3 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56 : Bool}
    (hrow : ∀ i : Fin 7, ∑ k : Fin 7,
      mat1134444 w3 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56 i k =
        (![1, 1, 3, 4, 4, 4, 4] i : ℤ)) :
    1 + b2z w3 + b2z e23 + b2z e24 + b2z e25 + b2z e26 = 3 ∧
    1 + b2z (!w3) + b2z (!e23) + b2z e34 + b2z e35 + b2z e36 = 4 ∧
    2 + b2z (!e24) + b2z (!e34) + b2z e45 + b2z e46 = 4 ∧
    2 + b2z (!e25) + b2z (!e35) + b2z (!e45) + b2z e56 = 4 ∧
    2 + b2z (!e26) + b2z (!e36) + b2z (!e46) + b2z (!e56) = 4 := by
  cases w3
  · have h2 := sum_fin7_val (hrow 2) 3 1 (b2z false) 0 (b2z e23) (b2z e24) (b2z e25) (b2z e26)
    have h3 := sum_fin7_val (hrow 3) 4 1 (b2z (!false)) (b2z (!e23)) 0 (b2z e34) (b2z e35)
      (b2z e36)
    have h4 := sum_fin7_val (hrow 4) 4 1 1 (b2z (!e24)) (b2z (!e34)) 0 (b2z e45) (b2z e46)
    have h5 := sum_fin7_val (hrow 5) 4 1 1 (b2z (!e25)) (b2z (!e35)) (b2z (!e45)) 0 (b2z e56)
    have h6 := sum_fin7_val (hrow 6) 4 1 1 (b2z (!e26)) (b2z (!e36)) (b2z (!e46)) (b2z (!e56)) 0
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · have h2 := sum_fin7_val (hrow 2) 3 1 (b2z true) 0 (b2z e23) (b2z e24) (b2z e25) (b2z e26)
    have h3 := sum_fin7_val (hrow 3) 4 1 (b2z (!true)) (b2z (!e23)) 0 (b2z e34) (b2z e35)
      (b2z e36)
    have h4 := sum_fin7_val (hrow 4) 4 1 1 (b2z (!e24)) (b2z (!e34)) 0 (b2z e45) (b2z e46)
    have h5 := sum_fin7_val (hrow 5) 4 1 1 (b2z (!e25)) (b2z (!e35)) (b2z (!e45)) 0 (b2z e56)
    have h6 := sum_fin7_val (hrow 6) 4 1 1 (b2z (!e26)) (b2z (!e36)) (b2z (!e46)) (b2z (!e56)) 0
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Every order-`7` tournament with sorted score vector `(1, 1, 3, 4, 4, 4, 4)` is nonsingular
over `ℤ`. -/
theorem not_det_eq_zero_of_sortedOutDegreeSeq_1134444 {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hcard : Fintype.card V = 7) (hD : D.IsTournament)
    (hseq : ∀ i : Fin 7, D.sortedOutDegreeSeq (i.cast hcard.symm) = ![1, 1, 3, 4, 4, 4, 4] i) :
    (D.adjMatrix ℤ).det ≠ 0 := by
  classical
  obtain ⟨D₀, ⟨iso0⟩, hD₀, hdeg₀⟩ := exists_iso_fin_sorted_of_sortedOutDegreeSeq hD hcard hseq
  obtain ⟨D₁, ⟨iso1⟩, hD₁, hdeg₁, h01⟩ :=
    wlog_adj_swap hD₀ hdeg₀ (by decide : (0 : Fin 7) ≠ 1) rfl
  obtain ⟨w, hw⟩ := D₁.outDegree_pos_iff.mp (by rw [hdeg₁ 1]; decide)
  have hw0 : w ≠ 0 := fun h ↦ hD₁.isOriented.not_adj_symm h01 (h ▸ hw)
  have hw1 : w ≠ 1 := fun h ↦ hD₁.isLoopless.not_adj_self 1 (h ▸ hw)
  obtain ⟨D₂, ⟨iso2⟩, hD₂, hdeg₂, h01', h1w⟩ : ∃ D₂ : Digraph (Fin 7),
      Nonempty (D₁.Iso D₂) ∧ D₂.IsTournament ∧
      (∀ i : Fin 7, D₂.outDegree i = ![1, 1, 3, 4, 4, 4, 4] i) ∧
      D₂.Adj 0 1 ∧ (D₂.Adj 1 2 ∨ D₂.Adj 1 3) := by
    by_cases hw2 : w = 2
    · exact ⟨D₁, ⟨RelIso.refl _⟩, hD₁, hdeg₁, h01, .inl (hw2 ▸ hw)⟩
    · have htw : (![1, 1, 3, 4, 4, 4, 4] : Fin 7 → ℕ) 3 = ![1, 1, 3, 4, 4, 4, 4] w := by
        fin_cases w <;> simp_all
      obtain ⟨hiso, hD₂, hdeg₂, hadj₂⟩ := exists_swap_iso_fin hD₁ hdeg₁ htw
      have hsw0 : Equiv.swap (3 : Fin 7) w 0 = 0 :=
        Equiv.swap_apply_of_ne_of_ne (by decide) hw0.symm
      have hsw1 : Equiv.swap (3 : Fin 7) w 1 = 1 :=
        Equiv.swap_apply_of_ne_of_ne (by decide) hw1.symm
      exact ⟨_, hiso, hD₂, hdeg₂, (hadj₂ 0 1).mpr (by rw [hsw0, hsw1]; exact h01),
        .inr ((hadj₂ 1 3).mpr (by rw [hsw1, Equiv.swap_apply_left]; exact hw))⟩
  have hadj0 := unique_out_neighbor (hdeg₂ 0) h01'
  let w3 : Bool := decide (D₂.Adj 1 3)
  have hw_eq : D₂.Adj 1 (if w3 then (3 : Fin 7) else 2) := by
    by_cases h13 : D₂.Adj 1 3 <;> simp [w3, h13, h1w.resolve_right]
  have hadj1 := unique_out_neighbor (hdeg₂ 1) hw_eq
  let e23 := decide (D₂.Adj 2 3); let e24 := decide (D₂.Adj 2 4); let e25 := decide (D₂.Adj 2 5)
  let e26 := decide (D₂.Adj 2 6); let e34 := decide (D₂.Adj 3 4); let e35 := decide (D₂.Adj 3 5)
  let e36 := decide (D₂.Adj 3 6); let e45 := decide (D₂.Adj 4 5); let e46 := decide (D₂.Adj 4 6)
  let e56 := decide (D₂.Adj 5 6)
  let M := mat1134444 w3 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56
  have hmat : D₂.adjMatrix ℤ = M := by
    ext i k; rw [Digraph.adjMatrix_apply]
    by_cases hik : i = k
    · subst hik; simp [M, mat1134444, hD₂.isLoopless.not_adj_self]
    · by_cases hi0 : i = 0
      · subst hi0; by_cases hk1 : k = 1
        · subst hk1; simp [M, mat1134444, hadj0, b2z]
        · simp [M, mat1134444, hik, hk1, hadj0, b2z]
      · by_cases hk0 : k = 0
        · subst hk0; by_cases hi1 : i = 1
          · subst hi1; simp [M, mat1134444, hD₂.isOriented.not_adj_symm h01', b2z]
          · simp [M, mat1134444, hik, hi1, hD₂.adj_iff_not_adj hi0, hadj0, b2z]
        · by_cases hi1 : i = 1
          · subst hi1; cases hw3 : w3
            · by_cases hk2 : k = 2
              · subst hk2; simp [M, mat1134444, hadj1, b2z, hw3]
              · simp [M, mat1134444, hik, hk0, hadj1, hk2, b2z, hw3]
            · by_cases hk3 : k = 3
              · subst hk3; simp [M, mat1134444, hadj1, b2z, hw3]
              · simp [M, mat1134444, hik, hk0, hadj1, hk3, b2z, hw3]
          · by_cases hk1 : k = 1
            · subst hk1; cases hw3 : w3
              · by_cases hi2 : i = 2
                · subst hi2; simp [M, mat1134444, hD₂.adj_iff_not_adj hik, hadj1, b2z, hw3]
                · simp [M, mat1134444, hik, hi0, hi2, hD₂.adj_iff_not_adj hik, hadj1, b2z, hw3]
              · by_cases hi3 : i = 3
                · subst hi3; simp [M, mat1134444, hD₂.adj_iff_not_adj hik, hadj1, b2z, hw3]
                · simp [M, mat1134444, hik, hi0, hi3, hD₂.adj_iff_not_adj hik, hadj1, b2z, hw3]
            · fin_cases i <;> (try exact absurd rfl hi0) <;> (try exact absurd rfl hi1) <;>
                fin_cases k <;> (try exact absurd rfl hk0) <;> (try exact absurd rfl hk1) <;>
                (try exact absurd rfl hik)
              all_goals
                dsimp only
                first
                | exact ite_eq_b2z_decide _
                | exact ite_eq_b2z_not_decide hD₂ (by decide)
  have hrow : ∀ i : Fin 7, ∑ k : Fin 7, M i k = (![1, 1, 3, 4, 4, 4, 4] i : ℤ) := fun i ↦ by
    rw [← hmat, Digraph.sum_adjMatrix_row D₂ ℤ i, hdeg₂ i]; fin_cases i <;> rfl
  obtain ⟨hs2, hs3, hs4, hs5, hs6⟩ := mat1134444_rowSums hrow
  have hne : M.det ≠ 0 := det_mat1134444_ne_zero hs2 hs3 hs4 hs5 hs6
  rw [← hmat] at hne; rwa [det_adjMatrix_eq_of_iso ((iso0.trans iso1).trans iso2)]

/-- Every order-`7` tournament with sorted score vector `(2, 2, 2, 2, 3, 5, 5)` is nonsingular
over `ℤ`. -/
theorem not_det_eq_zero_of_sortedOutDegreeSeq_2222355 {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hcard : Fintype.card V = 7) (hD : D.IsTournament)
    (hseq : ∀ i : Fin 7, D.sortedOutDegreeSeq (i.cast hcard.symm) = ![2, 2, 2, 2, 3, 5, 5] i) :
    (D.adjMatrix ℤ).det ≠ 0 := by
  classical
  let e₀ := Fintype.equivFin V
  let σ₀ := Tuple.sort (D.outDegree ∘ e₀.symm)
  let e : V ≃ Fin 7 := ((e₀.trans σ₀.symm).trans (finCongr hcard)).trans Fin.revPerm
  have hrev_deg : ∀ j : Fin 7, D.reverse.outDegree (e.symm j) = ![1, 1, 3, 4, 4, 4, 4] j := by
    intro j
    have hrev := D.outDegree_reverse (e.symm j)
    have hadd := hD.outDegree_add_inDegree (e.symm j)
    have h1 : D.outDegree (e.symm j) = D.sortedOutDegreeSeq ((Fin.rev j).cast hcard.symm) := by
      rw [D.sortedOutDegreeSeq_eq_comp_sort e₀]; rfl
    rw [hrev]; rw [hcard] at hadd; rw [hseq (Fin.rev j)] at h1
    fin_cases j <;> simp_all <;> omega
  let f : Fin 7 → ℕ := ![1, 1, 3, 4, 4, 4, 4]
  have hf_mono : Monotone f := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [f]
  have hcnt : ∀ k : ℕ, (Finset.univ.filter fun v : V ↦ D.reverse.outDegree v < k).card =
      (Finset.univ.filter fun j : Fin 7 ↦ f j < k).card := fun k ↦
    Finset.card_equiv e fun v ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hv := hrev_deg (e v); rw [Equiv.symm_apply_apply] at hv; rw [hv]
  have hrev_seq : ∀ i : Fin 7,
      D.reverse.sortedOutDegreeSeq (i.cast hcard.symm) = ![1, 1, 3, 4, 4, 4, 4] i := fun i ↦ by
    refine le_antisymm ?_ ?_
    · rw [← Nat.lt_succ_iff, Digraph.sortedOutDegreeSeq_lt_iff]
      change i.1 < (Finset.univ.filter fun v : V ↦ D.reverse.outDegree v < _).card
      rw [hcnt]; exact (Tuple.lt_card_lt_iff_apply_lt_of_monotone hf_mono).mpr (Nat.lt_succ_self _)
    · rw [Digraph.le_sortedOutDegreeSeq_iff]
      change (Finset.univ.filter fun v : V ↦ D.reverse.outDegree v < _).card ≤ i.1
      rw [hcnt, ← not_lt]
      exact fun h ↦ Nat.lt_irrefl _ ((Tuple.lt_card_lt_iff_apply_lt_of_monotone hf_mono).mp h)
  have hdet_rev := not_det_eq_zero_of_sortedOutDegreeSeq_1134444 hcard
    (Digraph.isTournament_reverse_iff.mpr hD) hrev_seq
  have hT : D.reverse.adjMatrix ℤ = (D.adjMatrix ℤ)ᵀ := by
    ext i j; simp [Digraph.adjMatrix_apply, Digraph.reverse_adj]
  rwa [hT, Matrix.det_transpose] at hdet_rev

/-! ### 4. Exhaustive Classification for Score Vector `(1, 2, 2, 3, 4, 4, 5)` -/

private def alt7Local : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i j ↦
    (([[0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0],
       [1, 0, 1, 0, 0, 1, 0], [1, 1, 0, 1, 0, 1, 0], [1, 1, 1, 0, 0, 0, 1],
       [1, 1, 1, 1, 1, 0, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0

private def paper7Local2 : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i j ↦
    (([[0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0], [0, 1, 0, 1, 0, 0, 0],
       [1, 1, 0, 0, 1, 0, 0], [1, 1, 1, 0, 0, 1, 0], [1, 0, 1, 1, 0, 0, 1],
       [1, 1, 1, 1, 1, 0, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0

private def paper7Local3 : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i j ↦
    (([[0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0],
       [1, 0, 1, 0, 1, 0, 0], [1, 1, 1, 0, 0, 0, 1], [1, 1, 0, 1, 1, 0, 0],
       [1, 1, 1, 1, 0, 1, 0]] : List (List ℤ)).getD i.1 []).getD j.1 0

private lemma alt7Mat1_eq_local : alt7Mat1 = alt7Local := Matrix.ext alt7Mat1_apply
private lemma paper7Mat2_eq_local : paper7Mat2 = paper7Local2 := Matrix.ext paper7Mat2_apply
private lemma paper7Mat3_eq_local : paper7Mat3 = paper7Local3 := Matrix.ext paper7Mat3_apply

private def mat1223445 (j0 j6 : Fin 7) (e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 : Bool) :
    Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i k ↦
    if i == k then 0
    else if i == 0 then b2z (k == j0) else if k == 0 then b2z (j0 != i)
    else if i == 6 then b2z (k != j6) else if k == 6 then b2z (j6 == i)
    else match i.1, k.1 with
      | 1, 2 => b2z e12 | 2, 1 => b2z (!e12) | 1, 3 => b2z e13 | 3, 1 => b2z (!e13)
      | 1, 4 => b2z e14 | 4, 1 => b2z (!e14) | 1, 5 => b2z e15 | 5, 1 => b2z (!e15)
      | 2, 3 => b2z e23 | 3, 2 => b2z (!e23) | 2, 4 => b2z e24 | 4, 2 => b2z (!e24)
      | 2, 5 => b2z e25 | 5, 2 => b2z (!e25) | 3, 4 => b2z e34 | 4, 3 => b2z (!e34)
      | 3, 5 => b2z e35 | 5, 3 => b2z (!e35) | 4, 5 => b2z e45 | 5, 4 => b2z (!e45)
      | _, _ => 0

private def apply12_45 (sw12 sw45 : Bool) (i : Fin 7) : Fin 7 :=
  let i1 := if sw12 then (if i == 1 then 2 else if i == 2 then 1 else i) else i
  if sw45 then (if i1 == 4 then 5 else if i1 == 5 then 4 else i1) else i1

private def perm12_45 (sw12 sw45 : Bool) : Equiv.Perm (Fin 7) :=
  (if sw12 then Equiv.swap 1 2 else 1) * (if sw45 then Equiv.swap 4 5 else 1)

private lemma perm12_45_apply (sw12 sw45 : Bool) (i : Fin 7) :
    perm12_45 sw12 sw45 i = apply12_45 sw12 sw45 i := by
  cases sw12 <;> cases sw45 <;> fin_cases i <;> decide

private def witnessTarget (j0 j6 : Fin 7)
    (e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 : Bool) : Option (Fin 3 × Bool × Bool) :=
  match j0.1, j6.1, e12, e13, e14, e15, e23, e24, e25, e34, e35, e45 with
  | 1, 4, true, false, false, true, true, false, false, true, false, false => some (2, true, false)
  | 1, 4, true, true, false, false, false, false, true, true, false, false => some (0, false, true)
  | 1, 4, true, true, false, false, false, true, false, false, true, false => some (1, true, true)
  | 1, 5, true, false, true, false, true, false, false, false, true, true => some (2, true, true)
  | 1, 5, true, true, false, false, false, false, true, true, false, true => some (1, true, false)
  | 1, 5, true, true, false, false, false, true, false, false, true, true => some (0, false, false)
  | 2, 4, false, false, false, true, true, false, false, true, false, false => some (0, true, true)
  | 2, 4, false, false, true, false, true, false, false, false, true, false => some (1, false, true)
  | 2, 4, false, true, false, false, false, false, true, true, false, false =>
    some (2, false, false)
  | 2, 5, false, false, false, true, true, false, false, true, false, true => some (1, false, false)
  | 2, 5, false, false, true, false, true, false, false, false, true, true => some (0, true, false)
  | 2, 5, false, true, false, false, false, true, false, false, true, true => some (2, false, true)
  | _, _, _, _, _, _, _, _, _, _, _, _ => none

private def check1223445_leaf (j0 j6 : Fin 7)
    (e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 : Bool) : Bool :=
  let s4 := b2z (j0 != 4) + b2z (!e14) + b2z (!e24) + b2z (!e34) + b2z e45 + b2z (j6 == 4)
  let s5 := b2z (j0 != 5) + b2z (!e15) + b2z (!e25) + b2z (!e35) + b2z (!e45) + b2z (j6 == 5)
  if s4 != 4 || s5 != 4 then true else
    let M := mat1223445 j0 j6 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45
    match witnessTarget j0 j6 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 with
    | none => let p := pairListDet 7 (intMatRows M); p.2 == 1 && p.1 != 0
    | some (cls, sw12, sw45) =>
      let T := match cls with | 0 => alt7Local | 1 => paper7Local2 | 2 => paper7Local3
      (List.finRange 7).all fun i ↦ (List.finRange 7).all fun k ↦
        M i k ==
          T (apply12_45 sw12 sw45 i) (apply12_45 sw12 sw45 k)

private def check1223445_row3 (j0 j6 : Fin 7) (e12 e13 e14 e15 e23 e24 e25 : Bool) : Bool :=
  allBool fun e34 ↦ allBool fun e35 ↦
    if b2z (j0 != 3) + b2z (!e13) + b2z (!e23) + b2z e34 + b2z e35 + b2z (j6 == 3) != 3 then true
    else allBool fun e45 ↦ check1223445_leaf j0 j6 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45

private def check1223445_row2 (j0 j6 : Fin 7) (e12 e13 e14 e15 : Bool) : Bool :=
  allBool fun e23 ↦ allBool fun e24 ↦ allBool fun e25 ↦
    if b2z (j0 != 2) + b2z (!e12) + b2z e23 + b2z e24 + b2z e25 + b2z (j6 == 2) != 2 then true
    else check1223445_row3 j0 j6 e12 e13 e14 e15 e23 e24 e25

private def check1223445_j0j6 (j0 j6 : Fin 7) : Bool :=
  if (j0 == 6) != (j6 == 0) then true else
    allBool fun e12 ↦ allBool fun e13 ↦ allBool fun e14 ↦ allBool fun e15 ↦
      if b2z (j0 != 1) + b2z e12 + b2z e13 + b2z e14 + b2z e15 + b2z (j6 == 1) != 2 then true
      else check1223445_row2 j0 j6 e12 e13 e14 e15

private def allFin6 (f : Fin 7 → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4 && f 5

private lemma allFin6_eq_true {f : Fin 7 → Bool} (h : allFin6 f = true) {j : Fin 7}
    (hj : j ≠ 6) : f j = true := by fin_cases j <;> simp_all [allFin6]

private def check1223445_j0 (j0 : Fin 7) : Bool := allFin6 fun j6 ↦ check1223445_j0j6 j0 j6

private lemma check1223445_j0_1 : check1223445_j0 1 = true := by decide
private lemma check1223445_j0_2 : check1223445_j0 2 = true := by decide
private lemma check1223445_j0_3 : check1223445_j0 3 = true := by decide
private lemma check1223445_j0_4 : check1223445_j0 4 = true := by decide
private lemma check1223445_j0_5 : check1223445_j0 5 = true := by decide
private lemma check1223445_j0_6 : check1223445_j0 6 = true := by decide

private lemma check1223445_j0_eq_true {j0 : Fin 7} (hj0 : j0 ≠ 0) :
    check1223445_j0 j0 = true := by
  fin_cases j0
  exacts [(hj0 rfl).elim, check1223445_j0_1, check1223445_j0_2, check1223445_j0_3,
    check1223445_j0_4, check1223445_j0_5, check1223445_j0_6]

private lemma mat1223445_singular_cases {j0 j6 : Fin 7} (hj0 : j0 ≠ 0) (hj6 : j6 ≠ 6)
    (hj06 : j0 = 6 ↔ j6 = 0) {e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 : Bool}
    (hs1 : b2z (j0 != 1) + b2z e12 + b2z e13 + b2z e14 + b2z e15 + b2z (j6 == 1) = 2)
    (hs2 : b2z (j0 != 2) + b2z (!e12) + b2z e23 + b2z e24 + b2z e25 + b2z (j6 == 2) = 2)
    (hs3 : b2z (j0 != 3) + b2z (!e13) + b2z (!e23) + b2z e34 + b2z e35 + b2z (j6 == 3) = 3)
    (hs4 : b2z (j0 != 4) + b2z (!e14) + b2z (!e24) + b2z (!e34) + b2z e45 + b2z (j6 == 4) = 4)
    (hs5 : b2z (j0 != 5) + b2z (!e15) + b2z (!e25) + b2z (!e35) + b2z (!e45) + b2z (j6 == 5) = 4)
    (hdet0 : (mat1223445 j0 j6 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45).det = 0) :
    ∃ (cls : Fin 3) (σ : Equiv.Perm (Fin 7)),
      mat1223445 j0 j6 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 =
        (![alt7Mat1, paper7Mat2, paper7Mat3] cls).submatrix σ σ := by
  have h06_bool : (j0 == 6) = (j6 == 0) := by
    cases h1 : j0 == 6 <;> cases h2 : j6 == 0 <;> simp_all
  have h0 := allFin6_eq_true (check1223445_j0_eq_true hj0) hj6
  dsimp only [check1223445_j0j6] at h0; split_ifs at h0 with hb0; · simp [h06_bool] at hb0
  have h1 := allBool_eq_true (allBool_eq_true (allBool_eq_true (allBool_eq_true h0 e12) e13) e14)
    e15
  split_ifs at h1 with hb1; · simp [hs1] at hb1
  have h2 := allBool_eq_true (allBool_eq_true (allBool_eq_true h1 e23) e24) e25
  split_ifs at h2 with hb2; · simp [hs2] at hb2
  have h3 := allBool_eq_true (allBool_eq_true h2 e34) e35
  split_ifs at h3 with hb3; · simp [hs3] at hb3
  have h4 := allBool_eq_true h3 e45
  dsimp only [check1223445_leaf] at h4; split_ifs at h4 with hb4; · simp [hs4, hs5] at hb4
  let M := mat1223445 j0 j6 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45
  cases hwt : witnessTarget j0 j6 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 with
  | none =>
    rw [hwt] at h4
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h4
    let p := pairListDet 7 (intMatRows M)
    have hdet : M.det = p.1 := det_int_eq_of_pairListDet M p.1 (Prod.ext rfl h4.1)
    exact absurd (hdet.symm.trans hdet0) h4.2
  | some val =>
    rcases val with ⟨cls, sw12, sw45⟩
    rw [hwt] at h4
    simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h4
    refine ⟨cls, perm12_45 sw12 sw45, ?_⟩
    ext i k; simp only [Matrix.submatrix_apply, perm12_45_apply]
    have hik := h4 i k
    fin_cases cls <;>
      simpa [alt7Mat1_eq_local, paper7Mat2_eq_local, paper7Mat3_eq_local] using hik

/-- Every singular order-`7` tournament with sorted score vector `(1, 2, 2, 3, 4, 4, 5)` is
isomorphic to `matrixToDigraph alt7Mat1`, `matrixToDigraph paper7Mat2`, or
`matrixToDigraph paper7Mat3`. -/
theorem iso_order7_singular_of_sortedOutDegreeSeq_order7ScoreVec {V : Type*} [Fintype V]
    [DecidableEq V] {D : Digraph V} (hcard : Fintype.card V = 7) (hD : D.IsTournament)
    (hseq : ∀ i : Fin 7, D.sortedOutDegreeSeq (i.cast hcard.symm) = order7ScoreVec i)
    (hsing : (D.adjMatrix ℤ).det = 0) :
    Nonempty (D.Iso (matrixToDigraph alt7Mat1)) ∨
      Nonempty (D.Iso (matrixToDigraph paper7Mat2)) ∨
      Nonempty (D.Iso (matrixToDigraph paper7Mat3)) := by
  classical
  have hseq' : ∀ i : Fin 7, D.sortedOutDegreeSeq (i.cast hcard.symm) = ![1, 2, 2, 3, 4, 4, 5] i :=
    fun i ↦ (hseq i).trans (order7ScoreVec_eq_vec i)
  obtain ⟨D', ⟨iso0⟩, hD', hdeg⟩ := exists_iso_fin_sorted_of_sortedOutDegreeSeq hD hcard hseq'
  have hsing' : (D'.adjMatrix ℤ).det = 0 := by rwa [← det_adjMatrix_eq_of_iso iso0]
  obtain ⟨j0, hj0_adj⟩ := D'.outDegree_pos_iff.mp (by rw [hdeg 0]; decide)
  have hj0 : j0 ≠ 0 := (hD'.isLoopless.ne_of_adj hj0_adj).symm
  have hadj0 := unique_out_neighbor (hdeg 0) hj0_adj
  have hd6 : D'.outDegree 6 = 5 := by rw [hdeg 6]; decide
  have hin6 : D'.inDegree 6 = 1 := by
    have h := hD'.outDegree_add_inDegree 6; rw [hd6, Fintype.card_fin] at h; omega
  obtain ⟨j6, hj6_adj⟩ := D'.inDegree_pos_iff.mp (by rw [hin6]; decide)
  have hj6 : j6 ≠ 6 := hD'.isLoopless.ne_of_adj hj6_adj
  have hadj6 := unique_in_neighbor hin6 hj6_adj
  have hj06 : j0 = 6 ↔ j6 = 0 :=
    ⟨fun h ↦ ((hadj6 0).mp ((hadj0 6).mpr h.symm)).symm,
     fun h ↦ ((hadj0 6).mp ((hadj6 0).mpr h.symm)).symm⟩
  let e12 := decide (D'.Adj 1 2); let e13 := decide (D'.Adj 1 3); let e14 := decide (D'.Adj 1 4)
  let e15 := decide (D'.Adj 1 5); let e23 := decide (D'.Adj 2 3); let e24 := decide (D'.Adj 2 4)
  let e25 := decide (D'.Adj 2 5); let e34 := decide (D'.Adj 3 4); let e35 := decide (D'.Adj 3 5)
  let e45 := decide (D'.Adj 4 5)
  let M := mat1223445 j0 j6 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45
  have hmat : D'.adjMatrix ℤ = M := by
    ext i k; rw [Digraph.adjMatrix_apply]
    by_cases hik : i = k
    · subst hik; simp [M, mat1223445, hD'.isLoopless.not_adj_self]
    · by_cases hi0 : i = 0
      · subst hi0; by_cases hkj : k = j0
        · subst hkj; simp [M, mat1223445, hj0.symm, hadj0, b2z]
        · simp [M, mat1223445, hik, hadj0, hkj, b2z]
      · by_cases hk0 : k = 0
        · subst hk0; by_cases hij : i = j0
          · subst hij; simp [M, mat1223445, hj0, hD'.adj_iff_not_adj hi0, hadj0, b2z]
          · simp [M, mat1223445, hik, hD'.adj_iff_not_adj hi0, hadj0, hij, Ne.symm hij, b2z]
        · by_cases hi6 : i = 6
          · subst hi6; by_cases hkj : k = j6
            · subst hkj; simp [M, mat1223445, hk0, hD'.isOriented.not_adj_symm hj6_adj, b2z]
            · simp [M, mat1223445, hik, hk0, hD'.adj_iff_not_adj hik, hadj6, hkj, b2z]
          · by_cases hk6 : k = 6
            · subst hk6; by_cases hij : i = j6
              · subst hij; simp [M, mat1223445, hj6, hi0, hadj6, b2z]
              · simp [M, mat1223445, hik, hi0, hadj6, hij, Ne.symm hij, b2z]
            · fin_cases i <;> (try exact absurd rfl hi0) <;> (try exact absurd rfl hi6) <;>
                fin_cases k <;> (try exact absurd rfl hk0) <;> (try exact absurd rfl hk6) <;>
                (try exact absurd rfl hik)
              all_goals
                dsimp only
                first
                | exact ite_eq_b2z_decide _
                | exact ite_eq_b2z_not_decide hD' (by decide)
  have hrow : ∀ i : Fin 7, ∑ k : Fin 7, M i k = (![1, 2, 2, 3, 4, 4, 5] i : ℤ) := fun i ↦ by
    rw [← hmat, Digraph.sum_adjMatrix_row D' ℤ i, hdeg i]; fin_cases i <;> rfl
  have hs1 : b2z (j0 != 1) + b2z e12 + b2z e13 + b2z e14 + b2z e15 + b2z (j6 == 1) = 2 := by
    have := sum_fin7_val (hrow 1) 2 (b2z (j0 != 1)) 0 (b2z e12) (b2z e13) (b2z e14) (b2z e15)
      (b2z (j6 == 1)); omega
  have hs2 : b2z (j0 != 2) + b2z (!e12) + b2z e23 + b2z e24 + b2z e25 + b2z (j6 == 2) = 2 := by
    have := sum_fin7_val (hrow 2) 2 (b2z (j0 != 2)) (b2z (!e12)) 0 (b2z e23) (b2z e24) (b2z e25)
      (b2z (j6 == 2)); omega
  have hs3 : b2z (j0 != 3) + b2z (!e13) + b2z (!e23) + b2z e34 + b2z e35 + b2z (j6 == 3) = 3 := by
    have := sum_fin7_val (hrow 3) 3 (b2z (j0 != 3)) (b2z (!e13)) (b2z (!e23)) 0 (b2z e34)
      (b2z e35) (b2z (j6 == 3)); omega
  have hs4 : b2z (j0 != 4) + b2z (!e14) + b2z (!e24) + b2z (!e34) + b2z e45 +
      b2z (j6 == 4) = 4 := by
    have := sum_fin7_val (hrow 4) 4 (b2z (j0 != 4)) (b2z (!e14)) (b2z (!e24)) (b2z (!e34)) 0
      (b2z e45) (b2z (j6 == 4)); omega
  have hs5 : b2z (j0 != 5) + b2z (!e15) + b2z (!e25) + b2z (!e35) + b2z (!e45) +
      b2z (j6 == 5) = 4 := by
    have := sum_fin7_val (hrow 5) 4 (b2z (j0 != 5)) (b2z (!e15)) (b2z (!e25)) (b2z (!e35))
      (b2z (!e45)) 0 (b2z (j6 == 5)); omega
  have hM0 : M.det = 0 := by rw [← hmat]; exact hsing'
  obtain ⟨cls, σ, hsub⟩ :=
    mat1223445_singular_cases hj0 hj6 hj06 hs1 hs2 hs3 hs4 hs5 hM0
  have heq : D' = matrixToDigraph ((![alt7Mat1, paper7Mat2, paper7Mat3] cls).submatrix σ σ) := by
    rw [← matrixToDigraph_adjMatrix (R := ℤ) D', hmat]; dsimp only [M]; rw [hsub]
  let ψ : D'.Iso (matrixToDigraph (![alt7Mat1, paper7Mat2, paper7Mat3] cls)) :=
    { toEquiv := σ
      map_rel_iff' := fun {a b} ↦ by
        rw [heq, Matrix.toDigraph_adj, Matrix.toDigraph_adj, Matrix.submatrix_apply] }
  have hiso : Nonempty (D.Iso (matrixToDigraph (![alt7Mat1, paper7Mat2, paper7Mat3] cls))) :=
    ⟨iso0.trans ψ⟩
  fin_cases cls
  exacts [.inl hiso, .inr (.inl hiso), .inr (.inr hiso)]

/-! ### 5. Main Order-7 Exhaustive Classification Theorems (`main.tex:209-233`) -/

/-- **Order-7 Nontrivial Singular Maximizer Classification (`main.tex`, lines 209–210)**:
every nontrivial singular maximizer `D` of `C₃` of order `7` has sorted score vector
`(1, 2, 2, 3, 4, 4, 5)` and is isomorphic to one of `alt7Mat1`, `paper7Mat2`, or `paper7Mat3`. -/
theorem order7_nontrivial_singular_maximizer_classification {V : Type*} [Fintype V]
    [DecidableEq V] {D : Digraph V} (hcard : Fintype.card V = 7)
    (hmax : IsSingularMaximizer D) (hntriv : ¬ IsTrivialSingularMaximizer D) :
    (∀ i : Fin 7, D.sortedOutDegreeSeq (i.cast hcard.symm) = order7ScoreVec i) ∧
      (Nonempty (D.Iso (matrixToDigraph alt7Mat1)) ∨
        Nonempty (D.Iso (matrixToDigraph paper7Mat2)) ∨
        Nonempty (D.Iso (matrixToDigraph paper7Mat3))) := by
  obtain ⟨hD, hsing, hC3⟩ := isSingularMaximizer_iff.mp hmax
  rw [hcard, maxSingularThreeCycleCount_seven] at hC3
  have hstrong : D.IsStronglyConnected :=
    (not_isTrivialSingularMaximizer_iff_isStronglyConnected (by omega) hmax).mp hntriv
  rcases score_seq_order7_strong_maximizer hcard hD hstrong hC3 with h113 | h122 | h222
  · exact absurd hsing (not_det_eq_zero_of_sortedOutDegreeSeq_1134444 hcard hD h113)
  · exact ⟨h122, iso_order7_singular_of_sortedOutDegreeSeq_order7ScoreVec hcard hD h122 hsing⟩
  · exact absurd hsing (not_det_eq_zero_of_sortedOutDegreeSeq_2222355 hcard hD h222)

/-- **Order-7 Nontrivial Singular Maximizer Classification (Matrix Form, `main.tex`, lines
209–233)**: every `7 × 7` nontrivial singular tournament matrix `M` over `ℤ` maximizing `C₃` has
score vector `(1, 2, 2, 3, 4, 4, 5)` and is permutation-isomorphic to `alt7Mat1`, `paper7Mat2`, or
`paper7Mat3`. -/
theorem order7_nontrivial_singular_maximizer_matrix_classification {V : Type*} [Fintype V]
    [DecidableEq V] {M : Matrix V V ℤ} (hM : IsTournamentMatrix M)
    (hcard : Fintype.card V = 7) (hdet : M.det = 0)
    (hC3 : threeCycleCount (matrixToDigraph M) = maxSingularThreeCycleCount 7)
    (hntriv : ¬ IsTrivialSingularMaximizer (matrixToDigraph M)) :
    (∀ i : Fin 7, (matrixToDigraph M).sortedOutDegreeSeq (i.cast hcard.symm) =
        order7ScoreVec i) ∧
      ((∃ e : Fin 7 ≃ V, M.submatrix e e = alt7Mat1) ∨
        (∃ e : Fin 7 ≃ V, M.submatrix e e = paper7Mat2) ∨
        (∃ e : Fin 7 ≃ V, M.submatrix e e = paper7Mat3)) := by
  have hmax : IsSingularMaximizer (matrixToDigraph M) := by
    rw [isSingularMaximizer_iff, hM.adjMatrix_toDigraph, hcard]
    exact ⟨hM.isTournament_toDigraph (by norm_num), hdet, hC3⟩
  obtain ⟨hseq, hiso⟩ := order7_nontrivial_singular_maximizer_classification hcard hmax hntriv
  refine ⟨hseq, ?_⟩
  have lift : ∀ {T : Matrix (Fin 7) (Fin 7) ℤ}, IsTournamentMatrix T →
      Nonempty ((matrixToDigraph M).Iso (matrixToDigraph T)) →
      ∃ e : Fin 7 ≃ V, M.submatrix e e = T := by
    intro T hT ⟨φ⟩
    refine ⟨φ.symm.toEquiv, ?_⟩
    have h1 := adjMatrix_of_iso_matrixToDigraph hT φ
    rw [hM.adjMatrix_toDigraph] at h1
    ext i j; simpa [Matrix.submatrix_apply] using congrFun (congrFun h1 (φ.symm i)) (φ.symm j)
  rcases hiso with h1 | h2 | h3
  · exact .inl (lift isTournamentMatrix_alt7Mat1 h1)
  · exact .inr (.inl (lift isTournamentMatrix_paper7Mat2 h2))
  · exact .inr (.inr (lift isTournamentMatrix_paper7Mat3 h3))

/-- **Exact Enumeration of Order-7 Nontrivial Singular Maximizers (`main.tex`, lines 209–233)**:
`alt7Mat1`, `paper7Mat2`, and `paper7Mat3` are pairwise non-isomorphic nontrivial singular
maximizers of `C₃` of order `7`, and every nontrivial order-`7` singular maximizer of `C₃` has
score vector `(1, 2, 2, 3, 4, 4, 5)` and is isomorphic to one of these three. -/
theorem order7_exact_three_nontrivial_singular_maximizers :
    ((IsSingularMaximizer (matrixToDigraph alt7Mat1) ∧
        ¬ IsTrivialSingularMaximizer (matrixToDigraph alt7Mat1)) ∧
      (IsSingularMaximizer (matrixToDigraph paper7Mat2) ∧
        ¬ IsTrivialSingularMaximizer (matrixToDigraph paper7Mat2)) ∧
      (IsSingularMaximizer (matrixToDigraph paper7Mat3) ∧
        ¬ IsTrivialSingularMaximizer (matrixToDigraph paper7Mat3)) ∧
      Pairwise (fun i j : Fin 3 ↦
        IsEmpty ((matrixToDigraph (![alt7Mat1, paper7Mat2, paper7Mat3] i)).Iso
          (matrixToDigraph (![alt7Mat1, paper7Mat2, paper7Mat3] j))))) ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V} (hcard : Fintype.card V = 7),
      IsSingularMaximizer D → ¬ IsTrivialSingularMaximizer D →
        (∀ i : Fin 7, D.sortedOutDegreeSeq (i.cast hcard.symm) = order7ScoreVec i) ∧
          (Nonempty (D.Iso (matrixToDigraph alt7Mat1)) ∨
            Nonempty (D.Iso (matrixToDigraph paper7Mat2)) ∨
            Nonempty (D.Iso (matrixToDigraph paper7Mat3))) :=
  ⟨order7_three_nontrivial_singular_maximizers,
    fun hcard ↦ order7_nontrivial_singular_maximizer_classification hcard⟩

end Papers.arxiv_2210_12371
