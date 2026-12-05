module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Mallik, Bahattin Yildiz, "Codes
   from incidence matrices of hypergraphs", arXiv:2210.06733 (v1),
   https://arxiv.org/abs/2210.06733. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.InformationTheory.Coding.Equivalence
public import Papers.arxiv_2210_06733.ProjectiveGeometry

/-!
# Equality Characterizations, Minimum Distance, and the Fano Plane Code

This module completes the formalization of Subsection 2.2 of Sudipta Mallik and Bahattin Yildiz,
*Codes from incidence matrices of hypergraphs* (`arXiv:2210.06733v1`), under standard Lean axioms.

## Main Results

- `pg_eonv_eq_empty_iff_exists_affineHyperovalVec`, `isPGHyperoval_iff_exists_affineHyperoval`,
  and `card_of_isPGHyperoval`: characterization of hyperovals in `PG(n - 1, 2)` as affine
  hyperplane complements `{p | w ⬝ᵥ p = 1}` of cardinality `2^(n - 1)`.
- `pg_card_eonv_eq_two_pow_sub_one_iff`: equality characterization for Theorem 2.9(2).
- `pg_card_eonv_ge_two_pow_sub_four`, `pg_card_eonv_ge_two_pow_sub_four_of_gt`,
  `pg_card_eonv_eq_two_pow_sub_four_iff`, and `pg_card_eonv_eq_two_pow_sub_four_iff_index`:
  Theorem 2.9(3) lower bound and equality characterization.
- `pg_le_hammingMinDist_hypergraphCode` and `pg_hammingMinDist_hypergraphCode_eq`:
  Corollary 2.10, establishing `d(C(PG(n - 1, 2))) ≥ min(2^(n - 1) - 1, 2^n - 4)` and
  `d(C(PG(n - 1, 2))) = 2^(n - 1) - 1` for `n ≥ 3`.
- `fanoPointVec`, `fanoPointEquiv`, `fanoHypergraph`, `fanoLineEquiv`, `fanoIncMatrix`,
  `fanoHypergraph_incMatrix_eq`, `fanoHypergraph_isPermutationEquivalent_binaryHammingCode`,
  `fanoHypergraph_finrank_hypergraphCode`, `fanoHypergraph_hammingMinDist_hypergraphCode`, and
  `fanoHypergraph_parameters`: Example 2.11 (the `[7, 4, 3]` binary Hamming code from the Fano
  plane `PG(2, 2)`).
-/

namespace Papers.arxiv_2210_06733

public section

open Finset Matrix Submodule TauCeti

/-! ### Helper arithmetic over `ZMod 2` -/

private lemma two_pow_eq_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    2 ^ n = 2 * 2 ^ (n - 1) := by
  have : n = (n - 1) + 1 := by omega
  conv_lhs => rw [this, pow_succ']

private lemma four_le_two_pow_sub_one {n : ℕ} (hn : 3 ≤ n) :
    4 ≤ 2 ^ (n - 1) := by
  have : 2 ≤ n - 1 := by omega
  calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) this

private lemma zmod2_add_self' (x : ZMod 2) : x + x = 0 := by
  revert x
  decide

private lemma zmod2_eq_zero_or_one' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

private lemma vec_add_self' {n : ℕ} (v : Fin n → ZMod 2) : v + v = 0 := by
  ext i
  exact zmod2_add_self' (v i)

private lemma vec_add_cancel_right' {n : ℕ} (u v : Fin n → ZMod 2) : (u + v) + v = u := by
  rw [add_assoc, vec_add_self', add_zero]

private lemma exists_apply_eq_one_of_ne_zero' {n : ℕ} {v : Fin n → ZMod 2} (hv : v ≠ 0) :
    ∃ i : Fin n, v i = 1 := by
  by_contra! h
  apply hv
  ext i
  rcases zmod2_eq_zero_or_one' (v i) with h0 | h1
  · exact h0
  · exact (h i h1).elim

private lemma single_dotProduct_one' {n : ℕ} (i : Fin n) (v : Fin n → ZMod 2) :
    (Pi.single i (1 : ZMod 2)) ⬝ᵥ v = v i := by
  simp [dotProduct, Pi.single_apply]

private lemma dotProduct_single_one' {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    v ⬝ᵥ (Pi.single i (1 : ZMod 2)) = v i := by
  rw [dotProduct_comm, single_dotProduct_one']

private lemma exists_dotProduct_eq_of_additive {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (hf0 : f 0 = 0) (hf : ∀ x y, f (x + y) = f x + f y) :
    ∃ w : Fin n → ZMod 2, ∀ x, f x = w ⬝ᵥ x := by
  refine ⟨fun i ↦ f (Pi.single i 1), fun x ↦ ?_⟩
  have hbasis : ∀ S : Finset (Fin n),
      f (∑ i ∈ S, x i • Pi.single i (1 : ZMod 2)) = ∑ i ∈ S, f (Pi.single i 1) * x i := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp [hf0]
    | insert j S hj ih =>
      rw [Finset.sum_insert hj, hf, ih, Finset.sum_insert hj]
      congr 1
      rcases zmod2_eq_zero_or_one' (x j) with h0 | h1
      · simp [h0, hf0]
      · simp [h1]
  have hdecomp : (∑ i : Fin n, x i • Pi.single i (1 : ZMod 2)) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h := hbasis Finset.univ
  rw [hdecomp] at h
  exact h

/-! ### Hyperovals as affine hyperplane complements -/

/-- A point set `A ⊆ PG(n - 1, 2)` satisfies `eonv(A) = ∅` if and only if `A` is an affine
hyperplane complement `{p | w ⬝ᵥ p = 1}` for some `w : Fin n → ZMod 2` (possibly `w = 0`, giving
`A = ∅`). -/
theorem pg_eonv_eq_empty_iff_exists_affineHyperovalVec {n : ℕ} (A : Finset (PGPoint n)) :
    (pgHypergraph n).eonv A = ∅ ↔ ∃ w : Fin n → ZMod 2, A = affineHyperovalVec w := by
  constructor
  · intro h
    have hdef := (pg_eonv_eq_empty_iff_forall_pgDefect_eq_zero A).mp h
    have hadd : ∀ x y : Fin n → ZMod 2, pgInd A (x + y) = pgInd A x + pgInd A y := by
      intro x y
      have h0 := hdef x y
      rw [pgDefect_apply] at h0
      calc
        pgInd A (x + y) =
            (pgInd A (x + y) + pgInd A x + pgInd A y) + (pgInd A x + pgInd A y) := by
          have hx : pgInd A x + pgInd A x = 0 := zmod2_add_self' _
          have hy : pgInd A y + pgInd A y = 0 := zmod2_add_self' _
          calc
            pgInd A (x + y) = pgInd A (x + y) + 0 + 0 := by simp
            _ = pgInd A (x + y) + (pgInd A x + pgInd A x) + (pgInd A y + pgInd A y) := by
              rw [hx, hy]
            _ = (pgInd A (x + y) + pgInd A x + pgInd A y) + (pgInd A x + pgInd A y) := by abel
        _ = pgInd A x + pgInd A y := by rw [h0, zero_add]
    rcases exists_dotProduct_eq_of_additive (pgInd A) (pgInd_zero A) hadd with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    ext p
    have hp := hw p.1
    rw [pgInd_coe] at hp
    rw [mem_affineHyperovalVec]
    by_cases hmem : p ∈ A
    · simp [hmem, hp.symm]
    · simp [hmem, hp.symm]
  · rintro ⟨w, rfl⟩
    exact pg_eonv_affineHyperovalVec w

/-- A point set `H ⊆ PG(n - 1, 2)` is a hyperoval if and only if `H = affineHyperoval w` for some
nonzero vector `w : PGPoint n`. -/
theorem isPGHyperoval_iff_exists_affineHyperoval {n : ℕ} (H : Finset (PGPoint n)) :
    IsPGHyperoval H ↔ ∃ w : PGPoint n, H = affineHyperoval w := by
  constructor
  · intro hH
    rcases (isPGHyperoval_iff_nonempty_and_eonv_eq_empty H).mp hH with ⟨hHne, hHeonv⟩
    rcases (pg_eonv_eq_empty_iff_exists_affineHyperovalVec H).mp hHeonv with ⟨w, rfl⟩
    have hw : w ≠ 0 := by
      rintro rfl
      simp at hHne
    exact ⟨⟨w, hw⟩, (affineHyperoval_def ⟨w, hw⟩).symm⟩
  · rintro ⟨w, rfl⟩
    exact isPGHyperoval_affineHyperoval w

/-- Every hyperoval in `PG(n - 1, 2)` has cardinality `2^(n - 1)`. -/
theorem card_of_isPGHyperoval {n : ℕ} {H : Finset (PGPoint n)} (hH : IsPGHyperoval H) :
    #H = 2 ^ (n - 1) := by
  rcases (isPGHyperoval_iff_exists_affineHyperoval H).mp hH with ⟨w, rfl⟩
  exact card_affineHyperoval w

/-! ### Hyperplane double counting and subsets of affine hyperovals -/

private def hyperplaneVec {n : ℕ} (u : PGPoint n) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ u.1 ⬝ᵥ x = 0)

@[simp]
private lemma mem_hyperplaneVec {n : ℕ} (u : PGPoint n) (x : Fin n → ZMod 2) :
    x ∈ hyperplaneVec u ↔ u.1 ⬝ᵥ x = 0 := by
  simp [hyperplaneVec]

private lemma hyperplaneVec_add_closed {n : ℕ} (u : PGPoint n) :
    ∀ x ∈ hyperplaneVec u, ∀ y ∈ hyperplaneVec u, x + y ∈ hyperplaneVec u := by
  intro x hx y hy
  rw [mem_hyperplaneVec] at hx hy ⊢
  rw [dotProduct_add, hx, hy, add_zero]

private lemma card_hyperplaneVec {n : ℕ} (u : PGPoint n) :
    #(hyperplaneVec u) = 2 ^ (n - 1) :=
  (card_univ_filter_dotProduct_eq u).1

private lemma exists_dotProduct_zero_one {n : ℕ} {p q : PGPoint n} (hpq : p ≠ q) :
    ∃ e : Fin n → ZMod 2, e ⬝ᵥ p.1 = 0 ∧ e ⬝ᵥ q.1 = 1 := by
  have hne : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
  have hex : ∃ i : Fin n, p.1 i ≠ q.1 i := by
    by_contra! h
    exact hne (funext h)
  rcases hex with ⟨i, hi⟩
  rcases zmod2_eq_zero_or_one' (p.1 i) with hp0 | hp1 <;>
    rcases zmod2_eq_zero_or_one' (q.1 i) with hq0 | hq1
  · exact (hi (hp0.trans hq0.symm)).elim
  · refine ⟨Pi.single i 1, ?_, ?_⟩
    · rw [single_dotProduct_one', hp0]
    · rw [single_dotProduct_one', hq1]
  · rcases exists_apply_eq_one_of_ne_zero' q.2 with ⟨j, hj⟩
    rcases zmod2_eq_zero_or_one' (p.1 j) with hpj0 | hpj1
    · refine ⟨Pi.single j 1, ?_, ?_⟩
      · rw [single_dotProduct_one', hpj0]
      · rw [single_dotProduct_one', hj]
    · refine ⟨Pi.single i 1 + Pi.single j 1, ?_, ?_⟩
      · rw [add_dotProduct, single_dotProduct_one', single_dotProduct_one', hp1, hpj1]
        decide
      · rw [add_dotProduct, single_dotProduct_one', single_dotProduct_one', hq0, hj, zero_add]
  · exact (hi (hp1.trans hq1.symm)).elim

private lemma card_filter_pgLinesIn_hyperplaneVec {n : ℕ} (hn : 2 ≤ n) (L : PGLine n) :
    #(Finset.univ.filter (fun u : PGPoint n ↦ L ∈ pgLinesIn (hyperplaneVec u))) =
      2 ^ (n - 2) - 1 := by
  rcases (isPGLine_iff L.1).mp L.2 with ⟨p, q, hpq, hL⟩
  set U := Finset.univ.filter (fun w : Fin n → ZMod 2 ↦ w ⬝ᵥ p.1 = 0)
  have hU_closed : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U := by
    intro x hx y hy
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
    rw [add_dotProduct, hx, hy, add_zero]
  have hU_card : #U = 2 ^ (n - 1) := by
    have hcomm : U = Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ p.1 ⬝ᵥ x = 0) := by
      ext x
      simp [U, dotProduct_comm]
    rw [hcomm]
    exact (card_univ_filter_dotProduct_eq p).1
  rcases exists_dotProduct_zero_one hpq with ⟨e, hep, heq⟩
  have heU : e ∈ U := by simp [U, hep]
  have hhalf := (card_filter_dotProduct_eq U hU_closed heU heq).1
  rw [hU_card] at hhalf
  set V := U.filter (fun w : Fin n → ZMod 2 ↦ w ⬝ᵥ q.1 = 0)
  have hV_card : #V = 2 ^ (n - 2) := by
    have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := two_pow_eq_two_mul_sub_one (by omega)
    omega
  have h0V : (0 : Fin n → ZMod 2) ∈ V := by simp [V, U]
  have hmap :
      (Finset.univ.filter (fun u : PGPoint n ↦ L ∈ pgLinesIn (hyperplaneVec u))).map
          ⟨Subtype.val, Subtype.val_injective⟩ = V.erase 0 := by
    ext w
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, mem_pgLinesIn, mem_hyperplaneVec, Finset.mem_erase, V, U]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u.2, ?_, ?_⟩
      · exact hu p (by simp [hL])
      · exact hu q (by simp [hL])
    · rintro ⟨hw0, hwp, hwq⟩
      refine ⟨⟨w, hw0⟩, fun r hr ↦ ?_, rfl⟩
      rw [hL] at hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact hwp
      · exact hwq
      · rw [pgThirdPoint_val, dotProduct_add, hwp, hwq, add_zero]
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap,
    Finset.card_erase_of_mem h0V, hV_card]

private lemma sum_card_eonv_inter_pgLinesIn_hyperplaneVec {n : ℕ} (hn : 2 ≤ n)
    (A : Finset (PGPoint n)) :
    (2 ^ (n - 2) - 1) * #((pgHypergraph n).eonv A) =
      ∑ u : PGPoint n, #((pgHypergraph n).eonv A ∩ pgLinesIn (hyperplaneVec u)) := by
  have hrhs :
      (∑ u : PGPoint n, #((pgHypergraph n).eonv A ∩ pgLinesIn (hyperplaneVec u))) =
        ∑ u : PGPoint n, ∑ L ∈ (pgHypergraph n).eonv A,
          (if L ∈ pgLinesIn (hyperplaneVec u) then 1 else 0) := by
    refine Finset.sum_congr rfl (fun u _ ↦ ?_)
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
  rw [hrhs, Finset.sum_comm]
  have hlhs :
      (∑ L ∈ (pgHypergraph n).eonv A,
          ∑ u : PGPoint n, (if L ∈ pgLinesIn (hyperplaneVec u) then 1 else 0)) =
        ∑ L ∈ (pgHypergraph n).eonv A, (2 ^ (n - 2) - 1) := by
    refine Finset.sum_congr rfl (fun L _ ↦ ?_)
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      card_filter_pgLinesIn_hyperplaneVec hn L]
  rw [hlhs, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_eonv_of_subset_affineHyperoval {n : ℕ} {u : PGPoint n}
    {A : Finset (PGPoint n)} (hA : A ⊆ affineHyperoval u) :
    #((pgHypergraph n).eonv A) = #A * (2 ^ (n - 1) - #A) := by
  have hle_card : #A ≤ 2 ^ (n - 1) := by
    calc
      #A ≤ #(affineHyperoval u) := Finset.card_le_card hA
      _ = 2 ^ (n - 1) := card_affineHyperoval u
  have hline_le_two : ∀ L : PGLine n, #(L.1 ∩ A) ≤ 2 := by
    intro L
    have hH := (isPGHyperoval_iff _).mp (isPGHyperoval_affineHyperoval u)
    have hsub : L.1 ∩ A ⊆ (pgHypergraph n).edge L ∩ affineHyperoval u := by
      rw [pgHypergraph_edge]
      exact Finset.inter_subset_inter Subset.rfl hA
    rcases hH.2 L with h0 | h2
    · exact (Finset.card_le_card hsub).trans (by omega)
    · exact (Finset.card_le_card hsub).trans (by omega)
  have hmem_eonv : ∀ L : PGLine n, L ∈ (pgHypergraph n).eonv A ↔ #(L.1 ∩ A) = 1 := by
    intro L
    rw [IndexedHypergraph.mem_eonv, pgHypergraph_edge]
    have hle := hline_le_two L
    generalize #(L.1 ∩ A) = k at hle ⊢
    interval_cases k <;> decide
  set E₁ := (pgHypergraph n).eonv A
  set E₂ := Finset.univ.filter (fun L : PGLine n ↦ #(L.1 ∩ A) = 2)
  have hE₁_eq : E₁ = A.biUnion (fun p ↦ (pgHypergraph n).incEdges p ∩ E₁) := by
    ext L
    simp only [Finset.mem_biUnion, Finset.mem_inter, IndexedHypergraph.mem_incEdges,
      pgHypergraph_edge]
    constructor
    · intro hL
      have hcard1 : #(L.1 ∩ A) = 1 := (hmem_eonv L).mp hL
      rcases Finset.card_pos.mp (by omega : 0 < #(L.1 ∩ A)) with ⟨p, hp⟩
      rcases Finset.mem_inter.mp hp with ⟨hpL, hpA⟩
      exact ⟨p, hpA, hpL, hL⟩
    · rintro ⟨_, _, _, hL⟩
      exact hL
  have hdisj : Set.PairwiseDisjoint (A : Set (PGPoint n))
      (fun p ↦ (pgHypergraph n).incEdges p ∩ E₁) := by
    intro p₁ hp₁A p₂ hp₂A hne
    change Disjoint ((pgHypergraph n).incEdges p₁ ∩ E₁) ((pgHypergraph n).incEdges p₂ ∩ E₁)
    rw [Finset.disjoint_left]
    intro L hL₁ hL₂
    rcases Finset.mem_inter.mp hL₁ with ⟨hp₁L, hLE₁⟩
    rcases Finset.mem_inter.mp hL₂ with ⟨hp₂L, _⟩
    rw [IndexedHypergraph.mem_incEdges, pgHypergraph_edge] at hp₁L hp₂L
    have hsub : ({p₁, p₂} : Finset (PGPoint n)) ⊆ L.1 ∩ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hp₁L, hp₁A⟩
      · exact Finset.mem_inter.mpr ⟨hp₂L, hp₂A⟩
    have h2 : 2 ≤ #(L.1 ∩ A) :=
      calc
        2 = #({p₁, p₂} : Finset (PGPoint n)) := (Finset.card_pair hne).symm
        _ ≤ #(L.1 ∩ A) := Finset.card_le_card hsub
    have h1 := (hmem_eonv L).mp hLE₁
    omega
  have hcard_each : ∀ p ∈ A, #((pgHypergraph n).incEdges p ∩ E₁) = 2 ^ (n - 1) - #A := by
    intro p hpA
    have hpart : (pgHypergraph n).incEdges p =
        ((pgHypergraph n).incEdges p ∩ E₁) ∪ ((pgHypergraph n).incEdges p ∩ E₂) := by
      ext L
      simp only [Finset.mem_union, Finset.mem_inter, IndexedHypergraph.mem_incEdges,
        pgHypergraph_edge, Finset.mem_filter, Finset.mem_univ, true_and, E₂]
      constructor
      · intro hpL
        have hpos : 1 ≤ #(L.1 ∩ A) :=
          Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr ⟨hpL, hpA⟩⟩
        have hle := hline_le_two L
        rcases (by omega : #(L.1 ∩ A) = 1 ∨ #(L.1 ∩ A) = 2) with h1 | h2
        · exact Or.inl ⟨hpL, (hmem_eonv L).mpr h1⟩
        · exact Or.inr ⟨hpL, h2⟩
      · rintro (⟨hpL, _⟩ | ⟨hpL, _⟩) <;> exact hpL
    have hdisj12 : Disjoint ((pgHypergraph n).incEdges p ∩ E₁)
        ((pgHypergraph n).incEdges p ∩ E₂) := by
      rw [Finset.disjoint_left]
      intro L h1 h2
      have hc1 := (hmem_eonv L).mp (Finset.mem_inter.mp h1).2
      have hc2 : #(L.1 ∩ A) = 2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
      omega
    have hE₂_card : #((pgHypergraph n).incEdges p ∩ E₂) = #(A.erase p) := by
      refine (Finset.card_bij (fun q hq ↦ pgLineOfPair p q (Finset.mem_erase.mp hq).1.symm)
        ?_ ?_ ?_).symm
      · intro q hq
        rcases Finset.mem_erase.mp hq with ⟨hqp, hqA⟩
        simp only [Finset.mem_inter, IndexedHypergraph.mem_incEdges, pgHypergraph_edge, E₂,
          Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨mem_pgLineOfPair_left p q hqp.symm, ?_⟩
        have hle := hline_le_two (pgLineOfPair p q hqp.symm)
        have hsub : ({p, q} : Finset (PGPoint n)) ⊆ (pgLineOfPair p q hqp.symm).1 ∩ A := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hxp | hxq
          · rw [hxp]
            exact Finset.mem_inter.mpr ⟨mem_pgLineOfPair_left p q hqp.symm, hpA⟩
          · rw [hxq]
            exact Finset.mem_inter.mpr ⟨mem_pgLineOfPair_right p q hqp.symm, hqA⟩
        have hge : 2 ≤ #((pgLineOfPair p q hqp.symm).1 ∩ A) :=
          calc
            2 = #({p, q} : Finset (PGPoint n)) := (Finset.card_pair hqp.symm).symm
            _ ≤ #((pgLineOfPair p q hqp.symm).1 ∩ A) := Finset.card_le_card hsub
        omega
      · intro q₁ hq₁ q₂ hq₂ heq
        rcases Finset.mem_erase.mp hq₁ with ⟨hq₁p, hq₁A⟩
        rcases Finset.mem_erase.mp hq₂ with ⟨hq₂p, hq₂A⟩
        have hmem : q₂ ∈ (pgLineOfPair p q₁ hq₁p.symm).1 := by
          rw [heq]
          exact mem_pgLineOfPair_right p q₂ hq₂p.symm
        rw [pgLineOfPair_val] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | hthird
        · exact (hq₂p rfl).elim
        · rfl
        · have hpu : u.1 ⬝ᵥ p.1 = 1 := (mem_affineHyperoval u p).mp (hA hpA)
          have hq₁u : u.1 ⬝ᵥ q₁.1 = 1 := (mem_affineHyperoval u q₁).mp (hA hq₁A)
          have hq₂u : u.1 ⬝ᵥ q₂.1 = 1 := (mem_affineHyperoval u q₂).mp (hA hq₂A)
          have h0 : u.1 ⬝ᵥ q₂.1 = 0 := by
            rw [hthird, pgThirdPoint_val, dotProduct_add, hpu, hq₁u]
            decide
          exact absurd (h0.symm.trans hq₂u) zero_ne_one
      · intro L hL
        rcases Finset.mem_inter.mp hL with ⟨hpL, hLE₂⟩
        rw [IndexedHypergraph.mem_incEdges, pgHypergraph_edge] at hpL
        have hc2 : #(L.1 ∩ A) = 2 := (Finset.mem_filter.mp hLE₂).2
        have hpLA : p ∈ L.1 ∩ A := Finset.mem_inter.mpr ⟨hpL, hpA⟩
        have herase : #((L.1 ∩ A).erase p) = 1 := by
          rw [Finset.card_erase_of_mem hpLA, hc2]
        rcases Finset.card_pos.mp (by omega : 0 < #((L.1 ∩ A).erase p)) with ⟨q, hq⟩
        rcases Finset.mem_erase.mp hq with ⟨hqp, hqLA⟩
        rcases Finset.mem_inter.mp hqLA with ⟨hqL, hqA⟩
        exact ⟨q, Finset.mem_erase.mpr ⟨hqp, hqA⟩, (pgLine_eq_pgLineOfPair L hpL hqL hqp.symm).symm⟩
    have hsum := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj12, card_incEdges_pgHypergraph, hE₂_card,
      Finset.card_erase_of_mem hpA] at hsum
    have hApos : 1 ≤ #A := Finset.card_pos.mpr ⟨p, hpA⟩
    omega
  rw [hE₁_eq, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_each, Finset.sum_const,
    smul_eq_mul]

private lemma exists_subset_affineHyperoval_of_eonv_inter_empty {n : ℕ}
    (A : Finset (PGPoint n)) (u : PGPoint n)
    (hempty : (pgHypergraph n).eonv A ∩ pgLinesIn (hyperplaneVec u) = ∅) :
    ∃ w : Fin n → ZMod 2,
      symmDiff A (affineHyperovalVec w) ⊆ affineHyperoval u ∧
        (pgHypergraph n).eonv (symmDiff A (affineHyperovalVec w)) = (pgHypergraph n).eonv A := by
  have hdef_W : ∀ x ∈ hyperplaneVec u, ∀ y ∈ hyperplaneVec u, pgDefect A x y = 0 := by
    intro x hx y hy
    by_cases hx0 : x = 0
    · subst hx0; exact pgDefect_zero_left A y
    · by_cases hy0 : y = 0
      · subst hy0; exact pgDefect_zero_right A x
      · by_cases hxy : x = y
        · subst hxy; exact pgDefect_self A x
        · have hpq : (⟨x, hx0⟩ : PGPoint n) ≠ ⟨y, hy0⟩ := fun h ↦ hxy (congrArg Subtype.val h)
          have hL_in : pgLineOfPair ⟨x, hx0⟩ ⟨y, hy0⟩ hpq ∈ pgLinesIn (hyperplaneVec u) := by
            rw [mem_pgLinesIn]
            intro r hr
            rw [pgLineOfPair_val] at hr
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl
            · exact hx
            · exact hy
            · rw [pgThirdPoint_val]
              exact hyperplaneVec_add_closed u x hx y hy
          have hnot : pgLineOfPair ⟨x, hx0⟩ ⟨y, hy0⟩ hpq ∉ (pgHypergraph n).eonv A := by
            intro hmem
            have : pgLineOfPair ⟨x, hx0⟩ ⟨y, hy0⟩ hpq ∈
                (pgHypergraph n).eonv A ∩ pgLinesIn (hyperplaneVec u) :=
              Finset.mem_inter.mpr ⟨hmem, hL_in⟩
            rw [hempty] at this
            exact Finset.notMem_empty _ this
          rw [pgLineOfPair_mem_eonv_iff] at hnot
          rcases zmod2_eq_zero_or_one' (pgDefect A x y) with h0 | h1
          · exact h0
          · exact (hnot h1).elim
  have hadd_W : ∀ x ∈ hyperplaneVec u, ∀ y ∈ hyperplaneVec u,
      pgInd A (x + y) = pgInd A x + pgInd A y := by
    intro x hx y hy
    have h0 := hdef_W x hx y hy
    rw [pgDefect_apply] at h0
    have hxx : pgInd A x + pgInd A x = 0 := zmod2_add_self' _
    have hyy : pgInd A y + pgInd A y = 0 := zmod2_add_self' _
    calc
      pgInd A (x + y) =
          (pgInd A (x + y) + pgInd A x + pgInd A y) + (pgInd A x + pgInd A y) := by
        calc
          pgInd A (x + y) = pgInd A (x + y) + 0 + 0 := by simp
          _ = pgInd A (x + y) + (pgInd A x + pgInd A x) + (pgInd A y + pgInd A y) := by
            rw [hxx, hyy]
          _ = (pgInd A (x + y) + pgInd A x + pgInd A y) + (pgInd A x + pgInd A y) := by abel
      _ = pgInd A x + pgInd A y := by rw [h0, zero_add]
  rcases exists_apply_eq_one_of_ne_zero' u.2 with ⟨i₀, hi₀⟩
  let x₀ : Fin n → ZMod 2 := Pi.single i₀ 1
  have hx₀ : u.1 ⬝ᵥ x₀ = 1 := by
    rw [dotProduct_single_one', hi₀]
  let f : (Fin n → ZMod 2) → ZMod 2 :=
    fun x ↦ if u.1 ⬝ᵥ x = 0 then pgInd A x else pgInd A (x + x₀)
  have hf0 : f 0 = 0 := by simp [f]
  have hf_add : ∀ x y : Fin n → ZMod 2, f (x + y) = f x + f y := by
    intro x y
    rcases zmod2_eq_zero_or_one' (u.1 ⬝ᵥ x) with hx | hx <;>
      rcases zmod2_eq_zero_or_one' (u.1 ⬝ᵥ y) with hy | hy
    · have hxy : u.1 ⬝ᵥ (x + y) = 0 := by rw [dotProduct_add, hx, hy, add_zero]
      simp only [f, hx, hy, hxy, ↓reduceIte]
      exact hadd_W x ((mem_hyperplaneVec u x).mpr hx) y ((mem_hyperplaneVec u y).mpr hy)
    · have hxy : u.1 ⬝ᵥ (x + y) = 1 := by rw [dotProduct_add, hx, hy, zero_add]
      have hy0 : u.1 ⬝ᵥ (y + x₀) = 0 := by rw [dotProduct_add, hy, hx₀]; decide
      simp only [f, hx, hy, hxy, ↓reduceIte, one_ne_zero]
      rw [add_assoc]
      exact hadd_W x ((mem_hyperplaneVec u x).mpr hx) (y + x₀) ((mem_hyperplaneVec u _).mpr hy0)
    · have hxy : u.1 ⬝ᵥ (x + y) = 1 := by rw [dotProduct_add, hx, hy, add_zero]
      have hx' : u.1 ⬝ᵥ (x + x₀) = 0 := by rw [dotProduct_add, hx, hx₀]; decide
      simp only [f, hx, hy, hxy, ↓reduceIte, one_ne_zero]
      have heq : (x + y) + x₀ = (x + x₀) + y := by abel
      rw [heq]
      exact hadd_W (x + x₀) ((mem_hyperplaneVec u _).mpr hx') y ((mem_hyperplaneVec u y).mpr hy)
    · have hxy : u.1 ⬝ᵥ (x + y) = 0 := by rw [dotProduct_add, hx, hy]; decide
      have hx' : u.1 ⬝ᵥ (x + x₀) = 0 := by rw [dotProduct_add, hx, hx₀]; decide
      have hy' : u.1 ⬝ᵥ (y + x₀) = 0 := by rw [dotProduct_add, hy, hx₀]; decide
      simp only [f, hx, hy, hxy, ↓reduceIte, one_ne_zero]
      have heq : x + y = (x + x₀) + (y + x₀) := by
        calc
          x + y = x + y + (x₀ + x₀) := by rw [vec_add_self', add_zero]
          _ = (x + x₀) + (y + x₀) := by abel
      rw [heq]
      exact hadd_W (x + x₀) ((mem_hyperplaneVec u _).mpr hx')
        (y + x₀) ((mem_hyperplaneVec u _).mpr hy')
  rcases exists_dotProduct_eq_of_additive f hf0 hf_add with ⟨w, hw⟩
  refine ⟨w, ?_, pg_eonv_symmDiff_of_eonv_eq_empty A _ (pg_eonv_affineHyperovalVec w)⟩
  intro p hp
  rw [mem_affineHyperoval]
  by_contra hne
  have h0 : u.1 ⬝ᵥ p.1 = 0 := by
    rcases zmod2_eq_zero_or_one' (u.1 ⬝ᵥ p.1) with h0 | h1
    · exact h0
    · exact (hne h1).elim
  have hfp : pgInd A p.1 = w ⬝ᵥ p.1 := by
    have := hw p.1
    simpa [f, h0] using this
  have hind : pgInd (symmDiff A (affineHyperovalVec w)) p.1 = 0 := by
    rw [pgInd_symmDiff, hfp, pgInd_affineHyperovalVec, zmod2_add_self']
  rw [pgInd_coe] at hind
  simp [hp] at hind

private lemma card_eonv_pair {n : ℕ} (hn : 3 ≤ n) {p q : PGPoint n} (hpq : p ≠ q) :
    #((pgHypergraph n).eonv {p, q}) = 2 ^ n - 4 := by
  set L₀ := pgLineOfPair p q hpq
  have hL₀p : L₀ ∈ (pgHypergraph n).incEdges p := by
    rw [IndexedHypergraph.mem_incEdges, pgHypergraph_edge]
    exact mem_pgLineOfPair_left p q hpq
  have hL₀q : L₀ ∈ (pgHypergraph n).incEdges q := by
    rw [IndexedHypergraph.mem_incEdges, pgHypergraph_edge]
    exact mem_pgLineOfPair_right p q hpq
  have heq : (pgHypergraph n).eonv {p, q} =
      ((pgHypergraph n).incEdges p).erase L₀ ∪ ((pgHypergraph n).incEdges q).erase L₀ := by
    ext L
    simp only [IndexedHypergraph.mem_eonv, pgHypergraph_edge, Finset.mem_union, Finset.mem_erase,
      IndexedHypergraph.mem_incEdges]
    have hcard : #(L.1 ∩ {p, q}) = (if p ∈ L.1 then 1 else 0) + (if q ∈ L.1 then 1 else 0) := by
      by_cases hp : p ∈ L.1 <;> by_cases hq : q ∈ L.1
      · have hpair : L.1 ∩ {p, q} = {p, q} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun h ↦ h.2
          · rintro (rfl | rfl) <;> simp [hp, hq]
        rw [hpair, Finset.card_pair hpq]
        simp [hp, hq]
      · have hsing : L.1 ∩ {p, q} = {p} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxL, rfl | rfl⟩
            · rfl
            · exact (hq hxL).elim
          · rintro rfl
            exact ⟨hp, Or.inl rfl⟩
        rw [hsing, Finset.card_singleton]
        simp [hp, hq]
      · have hsing : L.1 ∩ {p, q} = {q} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxL, rfl | rfl⟩
            · exact (hp hxL).elim
            · rfl
          · rintro rfl
            exact ⟨hq, Or.inr rfl⟩
        rw [hsing, Finset.card_singleton]
        simp [hp, hq]
      · have hempty : L.1 ∩ {p, q} = ∅ := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
            iff_false, not_and]
          rintro hxL (rfl | rfl)
          · exact hp hxL
          · exact hq hxL
        rw [hempty, Finset.card_empty]
        simp [hp, hq]
    rw [hcard]
    by_cases hp : p ∈ L.1 <;> by_cases hq : q ∈ L.1
    · have hLL₀ : L = L₀ := pgLine_eq_pgLineOfPair L hp hq hpq
      simp only [hp, hq, ↓reduceIte]
      simp only [hLL₀, ne_eq, not_true_eq_false, false_and, or_self, iff_false]
      decide
    · have hLL₀ : L ≠ L₀ := by
        rintro rfl
        exact hq (mem_pgLineOfPair_right p q hpq)
      simp [hp, hq, hLL₀, odd_one]
    · have hLL₀ : L ≠ L₀ := by
        rintro rfl
        exact hp (mem_pgLineOfPair_left p q hpq)
      simp [hp, hq, hLL₀, odd_one]
    · simp [hp, hq]
  have hdisj : Disjoint (((pgHypergraph n).incEdges p).erase L₀)
      (((pgHypergraph n).incEdges q).erase L₀) := by
    rw [Finset.disjoint_left]
    intro L hLp hLq
    rcases Finset.mem_erase.mp hLp with ⟨hne, hpL⟩
    have hqL := Finset.mem_of_mem_erase hLq
    rw [IndexedHypergraph.mem_incEdges, pgHypergraph_edge] at hpL hqL
    exact hne (pgLine_eq_pgLineOfPair L hpL hqL hpq)
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hL₀p,
    Finset.card_erase_of_mem hL₀q, card_incEdges_pgHypergraph, card_incEdges_pgHypergraph]
  have hpow := two_pow_eq_two_mul_sub_one (by omega : 1 ≤ n)
  have hge4 := four_le_two_pow_sub_one hn
  omega

private lemma symmDiff_affineHyperovalVec_card_one_iff {n : ℕ} (A : Finset (PGPoint n)) :
    (∃ (w : Fin n → ZMod 2) (p : PGPoint n), A = symmDiff (affineHyperovalVec w) {p}) ↔
      (∃ p, A = {p}) ∨
        (∃ H p, IsPGHyperoval H ∧ p ∉ H ∧ A = insert p H) ∨
        (∃ H p, IsPGHyperoval H ∧ p ∈ H ∧ A = H.erase p) := by
  constructor
  · rintro ⟨w, p, rfl⟩
    by_cases hw : w = 0
    · subst hw
      left
      refine ⟨p, ?_⟩
      ext x
      simp [Finset.mem_symmDiff]
    · let H := affineHyperoval ⟨w, hw⟩
      have hH : IsPGHyperoval H := isPGHyperoval_affineHyperoval ⟨w, hw⟩
      have hHeq : affineHyperovalVec w = H := (affineHyperoval_def ⟨w, hw⟩).symm
      rw [hHeq]
      by_cases hp : p ∈ H
      · right; right
        refine ⟨H, p, hH, hp, ?_⟩
        ext x
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        by_cases hxp : x = p
        · subst hxp; simp [hp]
        · simp [hxp]
      · right; left
        refine ⟨H, p, hH, hp, ?_⟩
        ext x
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        by_cases hxp : x = p
        · subst hxp; simp [hp]
        · simp [hxp]
  · rintro (⟨p, rfl⟩ | ⟨H, p, hH, hp, rfl⟩ | ⟨H, p, hH, hp, rfl⟩)
    · refine ⟨0, p, ?_⟩
      ext x
      simp [Finset.mem_symmDiff]
    · rcases (isPGHyperoval_iff_exists_affineHyperoval H).mp hH with ⟨w, rfl⟩
      refine ⟨w.1, p, ?_⟩
      rw [← affineHyperoval_def w]
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hxp : x = p
      · subst hxp; simp [hp]
      · simp [hxp]
    · rcases (isPGHyperoval_iff_exists_affineHyperoval H).mp hH with ⟨w, rfl⟩
      refine ⟨w.1, p, ?_⟩
      rw [← affineHyperoval_def w]
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hxp : x = p
      · subst hxp; simp [hp]
      · simp [hxp]

private lemma symmDiff_affineHyperovalVec_card_two_iff {n : ℕ} (A : Finset (PGPoint n)) :
    (∃ (w : Fin n → ZMod 2) (p q : PGPoint n),
        p ≠ q ∧ A = symmDiff (affineHyperovalVec w) {p, q}) ↔
      (∃ p q, p ≠ q ∧ A = {p, q}) ∨
        (∃ H D E, IsPGHyperoval H ∧ D ⊆ H ∧ Disjoint E H ∧ #D + #E = 2 ∧
          A = (H \ D) ∪ E) := by
  constructor
  · rintro ⟨w, p, q, hpq, rfl⟩
    by_cases hw : w = 0
    · subst hw
      left
      refine ⟨p, q, hpq, ?_⟩
      ext x
      simp [Finset.mem_symmDiff]
    · right
      let H := affineHyperoval ⟨w, hw⟩
      have hH : IsPGHyperoval H := isPGHyperoval_affineHyperoval ⟨w, hw⟩
      have hHeq : affineHyperovalVec w = H := (affineHyperoval_def ⟨w, hw⟩).symm
      rw [hHeq]
      refine ⟨H, H ∩ {p, q}, {p, q} \ H, hH, Finset.inter_subset_left,
        Finset.sdiff_disjoint, ?_, ?_⟩
      · have hcomm : H ∩ {p, q} = {p, q} ∩ H := Finset.inter_comm _ _
        rw [hcomm, Finset.card_inter_add_card_sdiff, Finset.card_pair hpq]
      · ext x
        simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        tauto
  · rintro (⟨p, q, hpq, rfl⟩ | ⟨H, D, E, hH, hDH, hEH, hcard, rfl⟩)
    · refine ⟨0, p, q, hpq, ?_⟩
      ext x
      simp [Finset.mem_symmDiff]
    · rcases (isPGHyperoval_iff_exists_affineHyperoval H).mp hH with ⟨w, rfl⟩
      have hDE_disj : Disjoint D E := Disjoint.mono_left hDH hEH.symm
      have hcard_union : #(D ∪ E) = 2 := by
        rw [Finset.card_union_of_disjoint hDE_disj, hcard]
      rcases Finset.card_eq_two.mp hcard_union with ⟨p, q, hpq, hDE_eq⟩
      refine ⟨w.1, p, q, hpq, ?_⟩
      rw [← affineHyperoval_def w, ← hDE_eq]
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_symmDiff]
      have hxD : x ∈ D → x ∈ affineHyperoval w := fun hx ↦ hDH hx
      have hxE : x ∈ E → x ∉ affineHyperoval w := fun hx ↦
        Finset.disjoint_left.mp hEH hx
      tauto

private lemma symmDiff_involutive_eq {α : Type*} [DecidableEq α] (A B C : Finset α)
    (h : symmDiff A B = C) : A = symmDiff B C := by
  ext x
  have hx : x ∈ symmDiff A B ↔ x ∈ C := by rw [h]
  simp only [Finset.mem_symmDiff] at hx ⊢
  tauto

/-- Core dichotomy for `|eonv(A)|` in `PG(n - 1, 2)` (`n ≥ 3`): either `|eonv(A)| > 2^n - 4`,
or `A` is a symmetric difference of an affine hyperplane complement and a set of size at most 2,
with exact `|eonv(A)| ∈ {0, 2^(n - 1) - 1, 2^n - 4}`. -/
private lemma pg_eonv_trichotomy {n : ℕ} (hn : 3 ≤ n) (A : Finset (PGPoint n)) :
    (∃ w : Fin n → ZMod 2, A = affineHyperovalVec w) ∨
      (∃ (w : Fin n → ZMod 2) (p : PGPoint n), A = symmDiff (affineHyperovalVec w) {p}) ∨
      (∃ (w : Fin n → ZMod 2) (p q : PGPoint n),
        p ≠ q ∧ A = symmDiff (affineHyperovalVec w) {p, q}) ∨
      2 ^ n - 4 < #((pgHypergraph n).eonv A) := by
  have h2 : 2 ≤ n := by omega
  have hpow := two_pow_eq_two_mul_sub_one (by omega : 1 ≤ n)
  have hpow2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    have hsub : n - 1 - 1 = n - 2 := by omega
    simpa [hsub] using two_pow_eq_two_mul_sub_one (by omega : 1 ≤ n - 1)
  have hge4 := four_le_two_pow_sub_one hn
  by_cases hall : ∀ u : PGPoint n,
      ((pgHypergraph n).eonv A ∩ pgLinesIn (hyperplaneVec u)).Nonempty
  · right; right; right
    have hsum := sum_card_eonv_inter_pgLinesIn_hyperplaneVec h2 A
    have hterm : ∀ u : PGPoint n,
        2 ^ (n - 2) - 1 ≤ #((pgHypergraph n).eonv A ∩ pgLinesIn (hyperplaneVec u)) := by
      intro u
      rcases hall u with ⟨L₀, hL₀⟩
      have hge := card_eonv_inter_pgLinesIn_ge A (hyperplaneVec u) (hyperplaneVec_add_closed u) hL₀
      rw [card_hyperplaneVec, hpow2, Nat.mul_div_cancel_left _ (by norm_num)] at hge
      exact hge
    have hbound : (2 ^ n - 1) * (2 ^ (n - 2) - 1) ≤
        (2 ^ (n - 2) - 1) * #((pgHypergraph n).eonv A) := by
      rw [hsum]
      calc
        (2 ^ n - 1) * (2 ^ (n - 2) - 1) = ∑ _u : PGPoint n, (2 ^ (n - 2) - 1) := by
          rw [Finset.sum_const, Finset.card_univ, card_pgPoint, smul_eq_mul]
        _ ≤ ∑ u : PGPoint n, #((pgHypergraph n).eonv A ∩ pgLinesIn (hyperplaneVec u)) :=
          Finset.sum_le_sum (fun u _ ↦ hterm u)
    rw [mul_comm (2 ^ n - 1)] at hbound
    have hpos : 0 < 2 ^ (n - 2) - 1 := by omega
    have hge : 2 ^ n - 1 ≤ #((pgHypergraph n).eonv A) := Nat.le_of_mul_le_mul_left hbound hpos
    omega
  · push Not at hall
    rcases hall with ⟨u, hu⟩
    rcases exists_subset_affineHyperoval_of_eonv_inter_empty A u hu with ⟨w, hsub, heonv_eq⟩
    set A' := symmDiff A (affineHyperovalVec w)
    have hcard_eonv : #((pgHypergraph n).eonv A) = #A' * (2 ^ (n - 1) - #A') := by
      rw [← heonv_eq]
      exact card_eonv_of_subset_affineHyperoval hsub
    have hA'_le : #A' ≤ 2 ^ (n - 1) := by
      calc
        #A' ≤ #(affineHyperoval u) := Finset.card_le_card hsub
        _ = 2 ^ (n - 1) := card_affineHyperoval u
    set B := affineHyperoval u \ A'
    have hB_card : #B = 2 ^ (n - 1) - #A' := by
      rw [Finset.card_sdiff_of_subset hsub, card_affineHyperoval]
    have hB_eq : symmDiff A (affineHyperovalVec (w + u.1)) = B := by
      rw [affineHyperovalVec_add, ← symmDiff_assoc, ← affineHyperoval_def u]
      ext x
      have hx : x ∈ symmDiff A (affineHyperovalVec w) → x ∈ affineHyperoval u := fun h ↦ hsub h
      simp only [Finset.mem_symmDiff, Finset.mem_sdiff, B, A'] at hx ⊢
      tauto
    by_cases h0 : #A' = 0
    · left
      have hA'e : A' = ∅ := Finset.card_eq_zero.mp h0
      refine ⟨w, ?_⟩
      have hAeq := symmDiff_involutive_eq A (affineHyperovalVec w) ∅ hA'e
      ext x
      rw [hAeq]
      simp [Finset.mem_symmDiff]
    · by_cases hM : #A' = 2 ^ (n - 1)
      · left
        have hBe : B = ∅ := Finset.card_eq_zero.mp (by omega)
        refine ⟨w + u.1, ?_⟩
        have hAeq := symmDiff_involutive_eq A (affineHyperovalVec (w + u.1)) ∅ (hB_eq.trans hBe)
        ext x
        rw [hAeq]
        simp [Finset.mem_symmDiff]
      · by_cases h1 : #A' = 1
        · right; left
          rcases Finset.card_eq_one.mp h1 with ⟨p, hp⟩
          exact ⟨w, p, symmDiff_involutive_eq A (affineHyperovalVec w) {p} hp⟩
        · by_cases hM1 : #A' = 2 ^ (n - 1) - 1
          · right; left
            have hB1 : #B = 1 := by omega
            rcases Finset.card_eq_one.mp hB1 with ⟨p, hp⟩
            exact ⟨w + u.1, p,
              symmDiff_involutive_eq A (affineHyperovalVec (w + u.1)) {p} (hB_eq.trans hp)⟩
          · by_cases h2' : #A' = 2
            · right; right; left
              rcases Finset.card_eq_two.mp h2' with ⟨p, q, hpq, hpq_eq⟩
              exact ⟨w, p, q, hpq, symmDiff_involutive_eq A (affineHyperovalVec w) {p, q} hpq_eq⟩
            · by_cases hM2 : #A' = 2 ^ (n - 1) - 2
              · right; right; left
                have hB2 : #B = 2 := by omega
                rcases Finset.card_eq_two.mp hB2 with ⟨p, q, hpq, hpq_eq⟩
                exact ⟨w + u.1, p, q, hpq,
                  symmDiff_involutive_eq A (affineHyperovalVec (w + u.1)) {p, q}
                    (hB_eq.trans hpq_eq)⟩
              · right; right; right
                have ha3 : 3 ≤ #A' := by omega
                have hMa3 : 3 ≤ 2 ^ (n - 1) - #A' := by omega
                rcases Nat.exists_eq_add_of_le ha3 with ⟨k, hk⟩
                rcases Nat.exists_eq_add_of_le hMa3 with ⟨l, hl⟩
                rw [hcard_eonv, hl, hk]
                have hM_eq : 2 ^ (n - 1) = 6 + k + l := by omega
                have hmul : (3 + k) * (3 + l) = 9 + 3 * k + 3 * l + k * l := by ring
                omega

/-! ### Theorem 2.9(2) equality, Theorem 2.9(3), and Corollary 2.10 -/

/-- **Theorem 2.9(2) (equality characterization)**:
For `n ≥ 3` and a set of points `A` in `PG(n - 1, 2)`, `|eonv(A)| = 2^(n - 1) - 1` if and only if
`A` is a single point, the union of a hyperoval and a point outside it, or a hyperoval with one
point deleted. -/
theorem pg_card_eonv_eq_two_pow_sub_one_iff {n : ℕ} (hn : 3 ≤ n) (A : Finset (PGPoint n)) :
    #((pgHypergraph n).eonv A) = 2 ^ (n - 1) - 1 ↔
      (∃ p, A = {p}) ∨
        (∃ H p, IsPGHyperoval H ∧ p ∉ H ∧ A = insert p H) ∨
        (∃ H p, IsPGHyperoval H ∧ p ∈ H ∧ A = H.erase p) := by
  rw [← symmDiff_affineHyperovalVec_card_one_iff]
  have hpow := two_pow_eq_two_mul_sub_one (by omega : 1 ≤ n)
  have hge4 := four_le_two_pow_sub_one hn
  constructor
  · intro hcard
    rcases pg_eonv_trichotomy hn A with ⟨w, rfl⟩ | h1 | ⟨w, p, q, hpq, rfl⟩ | hgt
    · simp only [pg_eonv_affineHyperovalVec, Finset.card_empty] at hcard
      omega
    · exact h1
    · rw [symmDiff_comm,
        pg_eonv_symmDiff_of_eonv_eq_empty _ _ (pg_eonv_affineHyperovalVec w),
        card_eonv_pair hn hpq] at hcard
      omega
    · omega
  · rintro ⟨w, p, rfl⟩
    rw [symmDiff_comm, pg_eonv_symmDiff_of_eonv_eq_empty _ _ (pg_eonv_affineHyperovalVec w),
      card_pg_eonv_singleton]

/-- **Theorem 2.9(3) (sharper lower bound)**:
For `n ≥ 3` and a set of points `A` in `PG(n - 1, 2)`, if `|eonv(A)| > 2^(n - 1) - 1`, then
`|eonv(A)| ≥ 2^n - 4`. -/
theorem pg_card_eonv_ge_two_pow_sub_four {n : ℕ} (hn : 3 ≤ n) (A : Finset (PGPoint n))
    (h : 2 ^ (n - 1) - 1 < #((pgHypergraph n).eonv A)) :
    2 ^ n - 4 ≤ #((pgHypergraph n).eonv A) := by
  rcases pg_eonv_trichotomy hn A with ⟨w, rfl⟩ | ⟨w, p, rfl⟩ | ⟨w, p, q, hpq, rfl⟩ | hgt
  · simp only [pg_eonv_affineHyperovalVec, Finset.card_empty] at h
    omega
  · rw [symmDiff_comm, pg_eonv_symmDiff_of_eonv_eq_empty _ _ (pg_eonv_affineHyperovalVec w),
      card_pg_eonv_singleton] at h
    omega
  · rw [symmDiff_comm, pg_eonv_symmDiff_of_eonv_eq_empty _ _ (pg_eonv_affineHyperovalVec w),
      card_eonv_pair hn hpq]
  · omega

/-- **Theorem 2.9(3) (lower bound)**:
For `n ≥ 3` and a set of points `A` in `PG(n - 1, 2)`, if `|eonv(A)| > 2^(n - 1)`, then
`|eonv(A)| ≥ 2^n - 4`. -/
theorem pg_card_eonv_ge_two_pow_sub_four_of_gt {n : ℕ} (hn : 3 ≤ n) (A : Finset (PGPoint n))
    (h : 2 ^ (n - 1) < #((pgHypergraph n).eonv A)) :
    2 ^ n - 4 ≤ #((pgHypergraph n).eonv A) := by
  have hge4 := four_le_two_pow_sub_one hn
  exact pg_card_eonv_ge_two_pow_sub_four hn A (by omega)

/-- **Theorem 2.9(3) (equality characterization)**:
For `n ≥ 3` and a set of points `A` in `PG(n - 1, 2)`, `|eonv(A)| = 2^n - 4` if and only if `A`
consists of two distinct points, or `A = (H \ D) ∪ E` where `H` is a hyperoval, `D ⊆ H`,
`E` is disjoint from `H`, and `|D| + |E| = 2`. -/
theorem pg_card_eonv_eq_two_pow_sub_four_iff {n : ℕ} (hn : 3 ≤ n) (A : Finset (PGPoint n)) :
    #((pgHypergraph n).eonv A) = 2 ^ n - 4 ↔
      (∃ p q, p ≠ q ∧ A = {p, q}) ∨
        (∃ H D E, IsPGHyperoval H ∧ D ⊆ H ∧ Disjoint E H ∧ #D + #E = 2 ∧
          A = (H \ D) ∪ E) := by
  rw [← symmDiff_affineHyperovalVec_card_two_iff]
  have hpow := two_pow_eq_two_mul_sub_one (by omega : 1 ≤ n)
  have hge4 := four_le_two_pow_sub_one hn
  constructor
  · intro hcard
    rcases pg_eonv_trichotomy hn A with ⟨w, rfl⟩ | ⟨w, p, rfl⟩ | h2 | hgt
    · simp only [pg_eonv_affineHyperovalVec, Finset.card_empty] at hcard
      omega
    · rw [symmDiff_comm, pg_eonv_symmDiff_of_eonv_eq_empty _ _ (pg_eonv_affineHyperovalVec w),
        card_pg_eonv_singleton] at hcard
      omega
    · exact h2
    · omega
  · rintro ⟨w, p, q, hpq, rfl⟩
    rw [symmDiff_comm, pg_eonv_symmDiff_of_eonv_eq_empty _ _ (pg_eonv_affineHyperovalVec w),
      card_eonv_pair hn hpq]

/-- Indexed form of **Theorem 2.9(3) (equality characterization)** matching the explicit
`i ∈ {0, 1, 2}` phrasing: `|eonv(A)| = 2^n - 4` if and only if `A` is a pair of distinct points or
the union of a hyperoval with `i` points deleted and `2 - i` points off the hyperoval
(`i ∈ {0, 1, 2}`). -/
theorem pg_card_eonv_eq_two_pow_sub_four_iff_index {n : ℕ} (hn : 3 ≤ n)
    (A : Finset (PGPoint n)) :
    #((pgHypergraph n).eonv A) = 2 ^ n - 4 ↔
      (∃ p q, p ≠ q ∧ A = {p, q}) ∨
        (∃ H D E, ∃ i ∈ ({0, 1, 2} : Finset ℕ),
          IsPGHyperoval H ∧ D ⊆ H ∧ Disjoint E H ∧ #D = i ∧ #E = 2 - i ∧
          A = (H \ D) ∪ E) := by
  rw [pg_card_eonv_eq_two_pow_sub_four_iff hn A]
  constructor
  · rintro (h | ⟨H, D, E, hH, hDH, hEH, hsum, rfl⟩)
    · exact Or.inl h
    · right
      refine ⟨H, D, E, #D, ?_, hH, hDH, hEH, rfl, by omega, rfl⟩
      have hle : #D ≤ 2 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
  · rintro (h | ⟨H, D, E, i, hi, hH, hDH, hEH, hD, hE, rfl⟩)
    · exact Or.inl h
    · right
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      exact ⟨H, D, E, hH, hDH, hEH, by omega, rfl⟩

/-- **Corollary 2.10**:
If `C` is the binary code generated by the incidence matrix of `PG(n - 1, 2)` (`n ≥ 3`), then its
minimum distance satisfies `d(C) ≥ min(2^(n - 1) - 1, 2^n - 4)`. -/
theorem pg_le_hammingMinDist_hypergraphCode {n : ℕ} (hn : 3 ≤ n) :
    min (2 ^ (n - 1) - 1) (2 ^ n - 4) ≤
      Set.hammingMinDist ((pgHypergraph n).hypergraphCode : Set (PGLine n → ZMod 2)) := by
  let p₀ : PGPoint n := ⟨Pi.single ⟨0, by omega⟩ 1, by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp at this⟩
  have hne : ∃ S : Finset (PGPoint n), ((pgHypergraph n).eonv S).Nonempty := by
    refine ⟨{p₀}, ?_⟩
    rw [← Finset.card_pos, card_pg_eonv_singleton]
    have h4 := four_le_two_pow_sub_one hn
    omega
  rw [(pgHypergraph n).le_hammingMinDist_hypergraphCode_iff hne]
  intro S _hS hEonv
  have hpos : 0 < #((pgHypergraph n).eonv S) := Finset.card_pos.mpr hEonv
  exact (min_le_left _ _).trans (pg_card_eonv_ge_of_pos S hpos)

/-- Exact minimum distance of the projective geometry hypergraph code `C(PG(n - 1, 2))` for
`n ≥ 3`: `d(C(PG(n - 1, 2))) = 2^(n - 1) - 1`. -/
theorem pg_hammingMinDist_hypergraphCode_eq {n : ℕ} (hn : 3 ≤ n) :
    Set.hammingMinDist ((pgHypergraph n).hypergraphCode : Set (PGLine n → ZMod 2)) =
      2 ^ (n - 1) - 1 := by
  let p₀ : PGPoint n := ⟨Pi.single ⟨0, by omega⟩ 1, by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp at this⟩
  have hpow := two_pow_eq_two_mul_sub_one (by omega : 1 ≤ n)
  have hge4 := four_le_two_pow_sub_one hn
  have hle : 2 ^ (n - 1) - 1 ≤
      Set.hammingMinDist ((pgHypergraph n).hypergraphCode : Set (PGLine n → ZMod 2)) := by
    have hmin := pg_le_hammingMinDist_hypergraphCode hn
    have heq : min (2 ^ (n - 1) - 1) (2 ^ n - 4) = 2 ^ (n - 1) - 1 := min_eq_left (by omega)
    rwa [heq] at hmin
  have hEonv : ((pgHypergraph n).eonv {p₀}).Nonempty := by
    rw [← Finset.card_pos, card_pg_eonv_singleton]
    omega
  have hge : Set.hammingMinDist ((pgHypergraph n).hypergraphCode : Set (PGLine n → ZMod 2)) ≤
      2 ^ (n - 1) - 1 := by
    calc
      Set.hammingMinDist ((pgHypergraph n).hypergraphCode : Set (PGLine n → ZMod 2)) ≤
          #((pgHypergraph n).eonv {p₀}) :=
        (pgHypergraph n).hammingMinDist_hypergraphCode_le_card_eonv hEonv
      _ = 2 ^ (n - 1) - 1 := card_pg_eonv_singleton p₀
  exact le_antisymm hge hle

/-! ### Example 2.11: The Fano plane `PG(2, 2)` and the `[7, 4, 3]` binary Hamming code -/

/-- The 7 points of the Fano plane `PG(2, 2)` ordered as in Example 2.11:
`0 ↦ (0,0,1)`, `1 ↦ (0,1,0)`, `2 ↦ (1,0,0)`, `3 ↦ (0,1,1)`, `4 ↦ (1,1,0)`, `5 ↦ (1,1,1)`,
`6 ↦ (1,0,1)`. -/
@[expose]
def fanoPointVec : Fin 7 → PGPoint 3
  | 0 => ⟨![0, 0, 1], by decide⟩
  | 1 => ⟨![0, 1, 0], by decide⟩
  | 2 => ⟨![1, 0, 0], by decide⟩
  | 3 => ⟨![0, 1, 1], by decide⟩
  | 4 => ⟨![1, 1, 0], by decide⟩
  | 5 => ⟨![1, 1, 1], by decide⟩
  | 6 => ⟨![1, 0, 1], by decide⟩

private def fanoPointInv (p : PGPoint 3) : Fin 7 :=
  if p.1 = ![0, 0, 1] then 0
  else if p.1 = ![0, 1, 0] then 1
  else if p.1 = ![1, 0, 0] then 2
  else if p.1 = ![0, 1, 1] then 3
  else if p.1 = ![1, 1, 0] then 4
  else if p.1 = ![1, 1, 1] then 5
  else 6

private lemma fanoPointEquiv_left_inv : Function.LeftInverse fanoPointInv fanoPointVec := by
  decide

private lemma fanoPointEquiv_right_inv : Function.RightInverse fanoPointInv fanoPointVec := by
  intro ⟨v, hv⟩
  apply Subtype.ext
  revert v hv
  decide

/-- Bijection between `Fin 7` and the points `PGPoint 3` of the Fano plane `PG(2, 2)`. -/
def fanoPointEquiv : Fin 7 ≃ PGPoint 3 where
  toFun := fanoPointVec
  invFun := fanoPointInv
  left_inv := fanoPointEquiv_left_inv
  right_inv := fanoPointEquiv_right_inv

@[simp]
lemma fanoPointEquiv_apply (i : Fin 7) : fanoPointEquiv i = fanoPointVec i := by rfl

/-- The Fano plane hypergraph `PG(2, 2)` on vertex set `Fin 7` with the 7 line triples
`{0,1,3}, {1,2,4}, {2,3,5}, {3,4,6}, {4,5,0}, {5,6,1}, {6,0,2}` from Example 2.11 and Figure 1. -/
@[expose]
def fanoHypergraph : IndexedHypergraph (Fin 7) (Fin 7) where
  edge
    | 0 => {0, 1, 3}
    | 1 => {1, 2, 4}
    | 2 => {2, 3, 5}
    | 3 => {3, 4, 6}
    | 4 => {4, 5, 0}
    | 5 => {5, 6, 1}
    | 6 => {6, 0, 2}

private lemma pgThirdPoint_eq_mk {n : ℕ} (p q : PGPoint n) (hpq : p ≠ q)
    (h : p.1 + q.1 ≠ 0) :
    pgThirdPoint p q hpq = ⟨p.1 + q.1, h⟩ :=
  Subtype.ext (pgThirdPoint_val p q hpq)

private def fanoLineOfIdx (j : Fin 7) : PGLine 3 :=
  ⟨(fanoHypergraph.edge j).image fanoPointVec, by
    rw [isPGLine_iff]
    fin_cases j
    · refine ⟨fanoPointVec 0, fanoPointVec 1, by decide, ?_⟩
      rw [pgThirdPoint_eq_mk _ _ _ (by decide)]; decide
    · refine ⟨fanoPointVec 1, fanoPointVec 2, by decide, ?_⟩
      rw [pgThirdPoint_eq_mk _ _ _ (by decide)]; decide
    · refine ⟨fanoPointVec 2, fanoPointVec 3, by decide, ?_⟩
      rw [pgThirdPoint_eq_mk _ _ _ (by decide)]; decide
    · refine ⟨fanoPointVec 3, fanoPointVec 4, by decide, ?_⟩
      rw [pgThirdPoint_eq_mk _ _ _ (by decide)]; decide
    · refine ⟨fanoPointVec 4, fanoPointVec 5, by decide, ?_⟩
      rw [pgThirdPoint_eq_mk _ _ _ (by decide)]; decide
    · refine ⟨fanoPointVec 5, fanoPointVec 6, by decide, ?_⟩
      rw [pgThirdPoint_eq_mk _ _ _ (by decide)]; decide
    · refine ⟨fanoPointVec 6, fanoPointVec 0, by decide, ?_⟩
      rw [pgThirdPoint_eq_mk _ _ _ (by decide)]; decide⟩

private lemma fanoLineOfIdx_injective : Function.Injective fanoLineOfIdx := by
  intro i j h
  have hval : (fanoLineOfIdx i).1 = (fanoLineOfIdx j).1 := congrArg Subtype.val h
  revert i j hval
  decide

private lemma fanoLineOfIdx_surjective : Function.Surjective fanoLineOfIdx := by
  intro L
  rcases (isPGLine_iff L.1).mp L.2 with ⟨p, q, hpq, hL⟩
  obtain ⟨i, rfl⟩ := fanoPointEquiv.surjective p
  obtain ⟨k, rfl⟩ := fanoPointEquiv.surjective q
  have hik : i ≠ k := fun h ↦ hpq (congrArg fanoPointEquiv h)
  have hcheck : ∀ a b : Fin 7, a ≠ b → ∃ j : Fin 7,
      ((fanoHypergraph.edge j).image (fun v ↦ (fanoPointVec v).1)) =
        {(fanoPointVec a).1, (fanoPointVec b).1, (fanoPointVec a).1 + (fanoPointVec b).1} := by
    decide
  rcases hcheck i k hik with ⟨j, hj⟩
  refine ⟨j, Subtype.ext ?_⟩
  rw [hL]
  ext r
  have hr : r.1 ∈ (fanoHypergraph.edge j).image (fun v ↦ (fanoPointVec v).1) ↔
      r.1 ∈ ({(fanoPointVec i).1, (fanoPointVec k).1,
        (fanoPointVec i).1 + (fanoPointVec k).1} : Finset (Fin 3 → ZMod 2)) := by
    rw [hj]
  change r ∈ (fanoHypergraph.edge j).image fanoPointVec ↔ _
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
    fanoPointEquiv_apply, pgThirdPoint_val] at hr ⊢
  exact hr

/-- Bijection between `Fin 7` and the projective lines `PGLine 3` of `PG(2, 2)`, matching the line
ordering of Example 2.11. -/
noncomputable def fanoLineEquiv : Fin 7 ≃ PGLine 3 :=
  Equiv.ofBijective fanoLineOfIdx ⟨fanoLineOfIdx_injective, fanoLineOfIdx_surjective⟩

/-- Isomorphism between `fanoHypergraph` and `pgHypergraph 3`: a vertex `v : Fin 7` lies on the
`j`-th Fano line if and only if `fanoPointEquiv v` lies on `fanoLineEquiv j`. -/
theorem fanoHypergraph_iso_pgHypergraph (v j : Fin 7) :
    v ∈ fanoHypergraph.edge j ↔ fanoPointEquiv v ∈ (pgHypergraph 3).edge (fanoLineEquiv j) := by
  rw [pgHypergraph_edge, fanoPointEquiv_apply]
  change v ∈ fanoHypergraph.edge j ↔ fanoPointVec v ∈ (fanoHypergraph.edge j).image fanoPointVec
  simp only [Finset.mem_image]
  constructor
  · intro hv
    exact ⟨v, hv, rfl⟩
  · rintro ⟨w, hw, hvw⟩
    have hweq : w = v := fanoPointEquiv.injective hvw
    rwa [← hweq]

/-- The explicit `7 × 7` binary vertex-edge incidence matrix of the Fano plane from Example 2.11. -/
@[expose]
def fanoIncMatrix : Matrix (Fin 7) (Fin 7) (ZMod 2) :=
  !![1, 0, 0, 0, 1, 0, 1;
     1, 1, 0, 0, 0, 1, 0;
     0, 1, 1, 0, 0, 0, 1;
     1, 0, 1, 1, 0, 0, 0;
     0, 1, 0, 1, 1, 0, 0;
     0, 0, 1, 0, 1, 1, 0;
     0, 0, 0, 1, 0, 1, 1]

/-- The incidence matrix of `fanoHypergraph` equals the matrix displayed in Example 2.11. -/
theorem fanoHypergraph_incMatrix_eq : fanoHypergraph.incMatrix = fanoIncMatrix := by
  ext i j
  rw [IndexedHypergraph.incMatrix_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- Normal vector in `NonzeroBitVec 3` for each of the 7 lines of the Fano plane, defining the
coordinate bijection to `TauCeti.binaryHammingCode 3`. -/
private def fanoNormalVec : Fin 7 → NonzeroBitVec 3
  | 0 => ⟨![1, 0, 0], by decide⟩
  | 1 => ⟨![0, 0, 1], by decide⟩
  | 2 => ⟨![0, 1, 1], by decide⟩
  | 3 => ⟨![1, 1, 1], by decide⟩
  | 4 => ⟨![1, 1, 0], by decide⟩
  | 5 => ⟨![1, 0, 1], by decide⟩
  | 6 => ⟨![0, 1, 0], by decide⟩

private def fanoNormalInv (v : NonzeroBitVec 3) : Fin 7 :=
  if v.1 = ![1, 0, 0] then 0
  else if v.1 = ![0, 0, 1] then 1
  else if v.1 = ![0, 1, 1] then 2
  else if v.1 = ![1, 1, 1] then 3
  else if v.1 = ![1, 1, 0] then 4
  else if v.1 = ![1, 0, 1] then 5
  else 6

private lemma fanoNormalEquiv_left_inv : Function.LeftInverse fanoNormalInv fanoNormalVec := by
  decide

private lemma fanoNormalEquiv_right_inv : Function.RightInverse fanoNormalInv fanoNormalVec := by
  intro ⟨v, hv⟩
  apply Subtype.ext
  revert v hv
  decide

private def fanoNormalEquiv : Fin 7 ≃ NonzeroBitVec 3 where
  toFun := fanoNormalVec
  invFun := fanoNormalInv
  left_inv := fanoNormalEquiv_left_inv
  right_inv := fanoNormalEquiv_right_inv

private lemma fanoHypergraph_map_le_binaryHammingCode :
    fanoHypergraph.hypergraphCode.map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) fanoNormalEquiv.symm :
          (Fin 7 → ZMod 2) →ₗ[ZMod 2] (NonzeroBitVec 3 → ZMod 2)) ≤
      binaryHammingCode 3 := by
  rw [IndexedHypergraph.hypergraphCode_eq_span_rows, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, mem_binaryHammingCode_iff]
  change ∑ v : NonzeroBitVec 3, fanoHypergraph.incMatrix.row i (fanoNormalEquiv.symm v) • v.1 = 0
  rw [← Equiv.sum_comp fanoNormalEquiv]
  simp only [Equiv.symm_apply_apply, fanoHypergraph_incMatrix_eq]
  have hcheck : ∀ k : Fin 7, ∑ j : Fin 7, fanoIncMatrix.row k j • (fanoNormalVec j).1 = 0 := by
    decide
  exact hcheck i

private lemma fanoHypergraph_four_le_finrank :
    4 ≤ Module.finrank (ZMod 2) fanoHypergraph.hypergraphCode := by
  let g : Fin 4 → fanoHypergraph.hypergraphCode := fun k ↦
    ⟨fanoHypergraph.incMatrix.row ⟨k.1, by omega⟩, by
      rw [IndexedHypergraph.hypergraphCode_def]
      exact Matrix.row_mem_generatedBy fanoHypergraph.incMatrix ⟨k.1, by omega⟩⟩
  have hli : LinearIndependent (ZMod 2) g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : ∑ k : Fin 4, c k • fanoIncMatrix.row ⟨k.1, by omega⟩ = 0 := by
      have := congrArg Subtype.val hc
      simpa [g, fanoHypergraph_incMatrix_eq] using this
    have h3 : c 3 = 0 := by
      have := congrFun hval 3
      simpa [Fin.sum_univ_four, fanoIncMatrix] using this
    have h0 : c 0 = 0 := by
      have := congrFun hval 4
      simpa [Fin.sum_univ_four, fanoIncMatrix] using this
    have h1 : c 1 = 0 := by
      have := congrFun hval 5
      simpa [Fin.sum_univ_four, fanoIncMatrix] using this
    have h2 : c 2 = 0 := by
      have := congrFun hval 6
      simpa [Fin.sum_univ_four, fanoIncMatrix, h0] using this
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  calc
    4 = Fintype.card (Fin 4) := by simp
    _ ≤ Module.finrank (ZMod 2) fanoHypergraph.hypergraphCode := hli.fintype_card_le_finrank

/-- **Example 2.11**: The binary code generated by the incidence matrix of the Fano plane is
permutation-equivalent to the `[7, 4, 3]` binary Hamming code `TauCeti.binaryHammingCode 3`. -/
theorem fanoHypergraph_isPermutationEquivalent_binaryHammingCode :
    IsPermutationEquivalent fanoHypergraph.hypergraphCode (binaryHammingCode 3) := by
  rw [isPermutationEquivalent_iff]
  refine ⟨fanoNormalEquiv, ?_⟩
  have hle : fanoHypergraph.hypergraphCode.map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) fanoNormalEquiv.symm :
          (Fin 7 → ZMod 2) →ₗ[ZMod 2] (NonzeroBitVec 3 → ZMod 2)) ≤
      binaryHammingCode 3 :=
    fanoHypergraph_map_le_binaryHammingCode
  have hfin_map :
      Module.finrank (ZMod 2) (fanoHypergraph.hypergraphCode.map
          (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) fanoNormalEquiv.symm :
            (Fin 7 → ZMod 2) →ₗ[ZMod 2] (NonzeroBitVec 3 → ZMod 2))) =
        Module.finrank (ZMod 2) fanoHypergraph.hypergraphCode :=
    LinearEquiv.finrank_map_eq
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) fanoNormalEquiv.symm)
      fanoHypergraph.hypergraphCode
  have hfin_ham : Module.finrank (ZMod 2) (binaryHammingCode 3) = 4 := by
    rw [finrank_binaryHammingCode]
    norm_num
  have hle_fin :
      Module.finrank (ZMod 2) (fanoHypergraph.hypergraphCode.map
          (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) fanoNormalEquiv.symm :
            (Fin 7 → ZMod 2) →ₗ[ZMod 2] (NonzeroBitVec 3 → ZMod 2))) ≤
        Module.finrank (ZMod 2) (binaryHammingCode 3) :=
    Submodule.finrank_mono hle
  have hge4 := fanoHypergraph_four_le_finrank
  have heq_fin :
      Module.finrank (ZMod 2) (fanoHypergraph.hypergraphCode.map
          (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) fanoNormalEquiv.symm :
            (Fin 7 → ZMod 2) →ₗ[ZMod 2] (NonzeroBitVec 3 → ZMod 2))) =
        Module.finrank (ZMod 2) (binaryHammingCode 3) := by omega
  exact Submodule.eq_of_le_of_finrank_eq hle heq_fin

/-- The binary code of the Fano plane has dimension `4`. -/
theorem fanoHypergraph_finrank_hypergraphCode :
    Module.finrank (ZMod 2) fanoHypergraph.hypergraphCode = 4 := by
  rw [fanoHypergraph_isPermutationEquivalent_binaryHammingCode.finrank_eq,
    finrank_binaryHammingCode]
  norm_num

/-- The binary code of the Fano plane has minimum distance `3` (`= 2^(3 - 1) - 1`). -/
theorem fanoHypergraph_hammingMinDist_hypergraphCode :
    Set.hammingMinDist (fanoHypergraph.hypergraphCode : Set (Fin 7 → ZMod 2)) = 3 := by
  rw [fanoHypergraph_isPermutationEquivalent_binaryHammingCode.hammingMinDist_eq,
    hammingMinDist_binaryHammingCode (by norm_num)]

/-- Combined `[7, 4, 3]` parameter verification for **Example 2.11**: the binary code generated by
the Fano plane incidence matrix has length `7`, dimension `4`, and minimum distance
`3 = 2^(3 - 1) - 1`. -/
theorem fanoHypergraph_parameters :
    Fintype.card (Fin 7) = 7 ∧
      Module.finrank (ZMod 2) fanoHypergraph.hypergraphCode = 4 ∧
      Set.hammingMinDist (fanoHypergraph.hypergraphCode : Set (Fin 7 → ZMod 2)) = 3 :=
  ⟨Fintype.card_fin 7, fanoHypergraph_finrank_hypergraphCode,
    fanoHypergraph_hammingMinDist_hypergraphCode⟩

end

end Papers.arxiv_2210_06733
