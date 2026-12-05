module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Ba, Heping Zhang, "The structure
   connectivity of Data Center Networks", arXiv:2212.13003, https://arxiv.org/abs/2212.13003.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BCDCGraph
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Neighborhood Structure, Extra Connectivity Erratum, and $K_{1,1}$-Connectivity of $B_n$

This module formalizes Section 4 (Lemmas 4.3--4.4 and Theorem 4.5) of Ba--Zhang
(`arXiv:2212.13003v1`) on the $n$-dimensional BCDC graph $B_n$ (`bcdcGraph n`), together with
reusable base-vertex neighborhood indexing and Hamming-weight witness infrastructure for
downstream star-, path-, and cycle-structure connectivity proofs.

All results in this module are proved under standard Lean axioms.

## Main declarations

* Lemma 4.3 erratum (sharp repair and counterexample):
  `Papers.arxiv_2212_13003.extraVertexConnectivity_bcdcGraph_sharp_repair`,
  `Papers.arxiv_2212_13003.extraVertexConnectivity_bcdcGraph_five_two_le`,
  `Papers.arxiv_2212_13003.not_lemma_four_three_general`.
* Lemma 4.4 neighborhood decomposition:
  `Papers.arxiv_2212_13003.bcdcNbrFinset_left`,
  `Papers.arxiv_2212_13003.bcdcNbrFinset_right`,
  `Papers.arxiv_2212_13003.exists_neighborSet_split_bcdcGraph`,
  `Papers.arxiv_2212_13003.bcdcGraph_induce_neighborSet_iso`.
* Reusable base-vertex, bridge, and Hamming-weight witness API:
  `Papers.arxiv_2212_13003.baseV`, `Papers.arxiv_2212_13003.baseW`,
  `Papers.arxiv_2212_13003.baseU`, `Papers.arxiv_2212_13003.baseVNbr`,
  `Papers.arxiv_2212_13003.baseWNbr`, `Papers.arxiv_2212_13003.bcdcLeftVert`,
  `Papers.arxiv_2212_13003.bcdcRightVert`, `Papers.arxiv_2212_13003.bcdcBridgeOne`,
  `Papers.arxiv_2212_13003.bcdcBridgeLast`, `Papers.arxiv_2212_13003.boolWeight`,
  `Papers.arxiv_2212_13003.topV`, `Papers.arxiv_2212_13003.topNbr0`,
  `Papers.arxiv_2212_13003.topEdge`,
  `Papers.arxiv_2212_13003.isVertexCut_of_neighborSet_subset_of_compl`,
  `Papers.arxiv_2212_13003.topEdge_notMem_of_weight_le_two`,
  `Papers.arxiv_2212_13003.topEdge_notMem_of_weight_le_three`.
* Theorem 4.5 ($K_{1,1}$-structure and substructure connectivity):
  `Papers.arxiv_2212_13003.structureConnectivity_bcdcGraph_K11_eq`,
  `Papers.arxiv_2212_13003.substructureConnectivity_bcdcGraph_K11_eq`.

## Source correspondence

* `arxiv.tex:435-484` (Section 4):
  * Lemma 4.3 (`arxiv.tex:435-444`): `extraVertexConnectivity_bcdcGraph_sharp_repair`,
    `extraVertexConnectivity_bcdcGraph_five_two_le`, `not_lemma_four_three_general`.
  * Lemma 4.4 (`arxiv.tex:446-450`): `bcdcGraph_induce_neighborSet_iso`,
    `exists_neighborSet_split_bcdcGraph`.
  * Theorem 4.5 (`arxiv.tex:456-483`): `structureConnectivity_bcdcGraph_K11_eq`,
    `substructureConnectivity_bcdcGraph_K11_eq`.

## Formalization Notes

* Lemma 4.3 (`arxiv.tex:435-444`, `arXiv:2212.13003v1`) states that for all $n \ge 3$ and
  $0 \le g \le n - 3$, $\kappa_g(B_n) = 4$ for $n = 3$ and $2n + g(n - 2) - 2$ for $n \ge 4$.
  This formula is false for $n = 5, g = 2$: the claimed value is $14$, whereas deleting the
  $12$ cut edges of the $4$-cycle $\{00000, 10000, 11000, 01000\}$ in $CQ_5$ produces a
  $2$-extra vertex cut of $B_5$ of size $12$, giving $\kappa_2(B_5) \le 12 < 14$
  (`extraVertexConnectivity_bcdcGraph_five_two_le`, `not_lemma_four_three_general`).
  The formula holds sharply for $g \in \{0, 1\}$ with $g \le n - 3$
  (`extraVertexConnectivity_bcdcGraph_sharp_repair`), which suffices for all downstream proofs.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2212_13003

/-! ### 1. Lemma 4.3: Sharp Repair ($g \in \{0, 1\}$) and Counterexample ($n = 5, g = 2$) -/

/-- Sharp `g`-extra vertex connectivity formula for $B_n$ in the valid range `g ≤ min 1 (n - 3)`
(`3 ≤ n`): `κ_g(B_n)` equals `4` when `n = 3` and `2 * n + g * (n - 2) - 2` when `4 ≤ n`. -/
theorem extraVertexConnectivity_bcdcGraph_sharp_repair {n g : ℕ} (hn : 3 ≤ n)
    (hg : g ≤ min 1 (n - 3)) :
    (bcdcGraph n).extraVertexConnectivity g =
      if n = 3 then 4 else ((2 * n + g * (n - 2) - 2 : ℕ) : ℕ∞) := by
  have hg1 : g = 0 ∨ g = 1 := by omega
  rcases hg1 with rfl | rfl
  · rw [extraVertexConnectivity_bcdcGraph_zero hn]
    split_ifs with h3
    · subst h3; norm_num
    · congr 1; omega
  · have hn4 : 4 ≤ n := by omega
    have hne3 : n ≠ 3 := by omega
    rw [extraVertexConnectivity_bcdcGraph_one hn4, ite_eq_right_iff.mpr fun h ↦ absurd h hne3]
    congr 1; omega

private def c4Vert (a b : Bool) : Fin 5 → Bool
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => false
  | ⟨3, _⟩ => false
  | ⟨4, _⟩ => false

private theorem c4Vert_mem_iff (x : Fin 5 → Bool) :
    (x = c4Vert false false ∨ x = c4Vert true false ∨
      x = c4Vert true true ∨ x = c4Vert false true) ↔
      x 2 = false ∧ x 3 = false ∧ x 4 = false := by
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> decide
  · rintro ⟨h2, h3, h4⟩
    cases h0 : x 0 <;> cases h1 : x 1
    · left; funext i; fin_cases i <;> simp [c4Vert, h0, h1, h2, h3, h4]
    · right; right; right; funext i; fin_cases i <;> simp [c4Vert, h0, h1, h2, h3, h4]
    · right; left; funext i; fin_cases i <;> simp [c4Vert, h0, h1, h2, h3, h4]
    · right; right; left; funext i; fin_cases i <;> simp [c4Vert, h0, h1, h2, h3, h4]

private theorem c4Vert_adj_zero (a b : Bool) :
    (crossedCubeGraph 5).Adj (c4Vert a b) (c4Vert (!a) b) := by
  have heq : crossedCubeNbr 5 (c4Vert a b) 0 = c4Vert (!a) b := by
    funext i; fin_cases i <;> simp [crossedCubeNbr_apply, c4Vert]
  exact heq ▸ crossedCubeNbr_adj 5 (c4Vert a b) 0

private theorem c4Vert_adj_one (a b : Bool) :
    (crossedCubeGraph 5).Adj (c4Vert a b) (c4Vert a (!b)) := by
  have heq : crossedCubeNbr 5 (c4Vert a b) 1 = c4Vert a (!b) := by
    funext i; fin_cases i <;> simp [crossedCubeNbr_apply, c4Vert]
  exact heq ▸ crossedCubeNbr_adj 5 (c4Vert a b) 1

private theorem c4Vert_not_adj_diag (a b : Bool) :
    ¬ (crossedCubeGraph 5).Adj (c4Vert a b) (c4Vert (!a) (!b)) :=
  not_adj_of_adj_of_adj_crossedCubeGraph (c4Vert_adj_zero a b) (c4Vert_adj_one (!a) b)

private theorem c4Vert_injective {a₁ b₁ a₂ b₂ : Bool} (h : c4Vert a₁ b₁ = c4Vert a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨by simpa [c4Vert] using congrFun h 0, by simpa [c4Vert] using congrFun h 1⟩

private theorem three_le_encard_of_three_mem {α : Type*} {s : Set α} {a b c : α}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (2 + 1 : ℕ∞) ≤ s.encard := by
  have hsub : ({a, b, c} : Set α) ⊆ s := by
    intro z hz; rcases hz with rfl | rfl | rfl <;> assumption
  have h3 : (2 + 1 : ℕ∞) = ({a, b, c} : Set α).encard := by
    rw [Set.encard_insert_of_notMem (by simp [hab, hac]), Set.encard_pair hbc]
  exact h3.le.trans (Set.encard_le_encard hsub)

/-- Explicit upper bound at `n = 5, g = 2`: deleting the `12` cut edges of the $4$-cycle
`{00000, 10000, 11000, 01000}` in $CQ_5$ produces a `2`-extra vertex cut of $B_5$ of size `12`,
so `κ_2(B_5) ≤ 12`. -/
theorem extraVertexConnectivity_bcdcGraph_five_two_le :
    (bcdcGraph 5).extraVertexConnectivity 2 ≤ 12 := by
  let v00 := c4Vert false false
  let v10 := c4Vert true false
  let v11 := c4Vert true true
  let v01 := c4Vert false true
  let A : Finset (Fin 5 → Bool) := {v00, v10, v11, v01}
  have hmemA : ∀ x : Fin 5 → Bool,
      x ∈ A ↔ x 2 = false ∧ x 3 = false ∧ x 4 = false := fun x ↦ by
    simpa [A, v00, v10, v11, v01, Finset.mem_insert, Finset.mem_singleton] using c4Vert_mem_iff x
  have hne : v00 ≠ v10 ∧ v00 ≠ v11 ∧ v00 ≠ v01 ∧ v10 ≠ v11 ∧ v10 ≠ v01 ∧ v11 ≠ v01 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
      obtain ⟨h1, h2⟩ := c4Vert_injective h <;> cases h1 <;> cases h2
  have hA_card : A.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [hne]
  have hadj1 : (crossedCubeGraph 5).Adj v00 v10 := c4Vert_adj_zero false false
  have hadj2 : (crossedCubeGraph 5).Adj v10 v11 := c4Vert_adj_one true false
  have hadj3 : (crossedCubeGraph 5).Adj v11 v01 := by
    simpa [v11, v01] using c4Vert_adj_zero true true
  have hadj4 : (crossedCubeGraph 5).Adj v01 v00 := by
    simpa [v01, v00] using c4Vert_adj_one false true
  have hna1 : ¬ (crossedCubeGraph 5).Adj v00 v11 := c4Vert_not_adj_diag false false
  have hna2 : ¬ (crossedCubeGraph 5).Adj v10 v01 := by
    simpa [v10, v01] using c4Vert_not_adj_diag true false
  let S : Set (BCDCVertex 5) := {e | e.1 ∈ (crossedCubeGraph 5).cutEdgeFinset A}
  have hS_card : S.encard = 12 := by
    have himg :
        Subtype.val '' S = (((crossedCubeGraph 5).cutEdgeFinset A : Finset _) : Set _) := by
      ext e
      simp only [S, Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨mem_edgeFinset.1 ((mem_edgeBoundaryFinset _).1 h).1, h⟩⟩
    rw [← Subtype.val_injective.encard_image, himg, Set.encard_coe_eq_coe_finsetCard]
    have hsum := two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset (crossedCubeGraph 5) A
    have hdeg : ∑ x ∈ A, (crossedCubeGraph 5).degree x = 20 := by
      simp [degree_crossedCubeGraph, hA_card]
    have hint_eq : (crossedCubeGraph 5).internalEdgeFinset A =
        {s(v00, v10), s(v10, v11), s(v11, v01), s(v01, v00)} := by
      ext e; induction e using Sym2.ind with | _ x y =>
      rw [mk_mem_internalEdgeFinset]; simp only [A, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hadj, rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl⟩ <;>
          first
          | exact (hadj.ne rfl).elim
          | exact (hna1 hadj).elim | exact (hna1 hadj.symm).elim
          | exact (hna2 hadj).elim | exact (hna2 hadj.symm).elim
          | exact Or.inl rfl | exact Or.inl Sym2.eq_swap
          | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap)
          | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
          | exact Or.inr (Or.inr (Or.inr rfl)) | exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
      · rintro (h | h | h | h) <;> rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hadj1, Or.inl rfl, Or.inr (Or.inl rfl)⟩
        · exact ⟨hadj1.symm, Or.inr (Or.inl rfl), Or.inl rfl⟩
        · exact ⟨hadj2, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨hadj2.symm, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl)⟩
        · exact ⟨hadj3, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))⟩
        · exact ⟨hadj3.symm, Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨hadj4, Or.inr (Or.inr (Or.inr rfl)), Or.inl rfl⟩
        · exact ⟨hadj4.symm, Or.inl rfl, Or.inr (Or.inr (Or.inr rfl))⟩
    have hint_card : ((crossedCubeGraph 5).internalEdgeFinset A).card = 4 := by
      rw [hint_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2,
          hne.1.symm, hne.2.1.symm, hne.2.2.1.symm]
    have hcut_card : ((crossedCubeGraph 5).cutEdgeFinset A).card = 12 := by omega
    rw [hcut_card]; norm_num
  have hsplit_e : ∀ (e : BCDCVertex 5), e ∉ S →
      (∀ x ∈ (e : Sym2 _), x ∈ A) ∨ (∀ x ∈ (e : Sym2 _), x ∉ A) := by
    intro e he; by_contra h; push Not at h
    obtain ⟨⟨x, hxe, hxA⟩, ⟨y, hye, hyA⟩⟩ := h
    exact he ((mem_edgeBoundaryFinset _).2 ⟨mem_edgeFinset.2 e.2, ⟨y, hyA, hye⟩, ⟨x, hxA, hxe⟩⟩)
  have hdeg_out : ∀ x ∉ A, 4 ≤ (((crossedCubeGraph 5).neighborFinset x) \ A).card := by
    intro x hxA
    have hinter_le : (((crossedCubeGraph 5).neighborFinset x) ∩ A).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a₁ ha₁ a₂ ha₂
      obtain ⟨d₁, rfl⟩ := crossedCubeGraph_adj_iff_exists_nbr.1
        ((mem_neighborFinset _ _ _).1 (Finset.mem_inter.1 ha₁).1)
      obtain ⟨d₂, rfl⟩ := crossedCubeGraph_adj_iff_exists_nbr.1
        ((mem_neighborFinset _ _ _).1 (Finset.mem_inter.1 ha₂).1)
      have hdim : ∀ d : Fin 5, crossedCubeNbr 5 x d ∈ A →
          x d = true ∧ (∀ j : Fin 5, d.1 < j.1 → x j = false) := by
        intro d hd
        obtain ⟨hd2, hd3, hd4⟩ := (hmemA _).1 hd
        have hab : ∀ j : Fin 5, d.1 < j.1 → 2 ≤ j.1 → x j = false := by
          intro j hlt hj2
          have hne' : j ≠ d := fun h ↦ by subst h; omega
          have hnotlt : ¬ (j.1 < d.1 ∧ j.1 % 2 = 1) := by omega
          have heq : crossedCubeNbr 5 x d j = x j := by
            rw [crossedCubeNbr_apply]; simp only [hne', hnotlt, ↓reduceIte]
          exact heq.symm.trans (by fin_cases j <;> simp_all)
        have hd_ge2 : 2 ≤ d.1 := by
          by_contra hlt2; apply hxA; rw [hmemA]
          exact ⟨hab 2 (by omega) (by decide), hab 3 (by omega) (by decide),
            hab 4 (by omega) (by decide)⟩
        have hxd : x d = true := by
          have hflip : crossedCubeNbr 5 x d d = !x d := by simp [crossedCubeNbr_apply]
          have hfalse : crossedCubeNbr 5 x d d = false := by fin_cases d <;> simp_all
          cases hxd' : x d
          · rw [hxd'] at hflip; exact (Bool.false_ne_true (hfalse.symm.trans hflip)).elim
          · rfl
        exact ⟨hxd, fun j hlt ↦ hab j hlt (by omega)⟩
      obtain ⟨hx1, hab1⟩ := hdim d₁ (Finset.mem_inter.1 ha₁).2
      obtain ⟨hx2, hab2⟩ := hdim d₂ (Finset.mem_inter.1 ha₂).2
      have hd_eq : d₁ = d₂ := by
        by_contra hne'
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hlt
        · exact Bool.false_ne_true ((hab1 d₂ hlt).symm.trans hx2)
        · exact Bool.false_ne_true ((hab2 d₁ hlt).symm.trans hx1)
      rw [hd_eq]
    have hpart := Finset.card_sdiff_add_card_inter ((crossedCubeGraph 5).neighborFinset x) A
    rw [card_neighborFinset_eq_degree, degree_crossedCubeGraph] at hpart; omega
  let e1 : BCDCVertex 5 := ⟨s(v00, v10), (crossedCubeGraph 5).mem_edgeSet.2 hadj1⟩
  let e2 : BCDCVertex 5 := ⟨s(v10, v11), (crossedCubeGraph 5).mem_edgeSet.2 hadj2⟩
  let e3 : BCDCVertex 5 := ⟨s(v11, v01), (crossedCubeGraph 5).mem_edgeSet.2 hadj3⟩
  let e4 : BCDCVertex 5 := ⟨s(v01, v00), (crossedCubeGraph 5).mem_edgeSet.2 hadj4⟩
  have hnotS_inA : ∀ e : BCDCVertex 5, (∀ z ∈ (e : Sym2 _), z ∈ A) → e ∉ S := fun e he hS ↦ by
    obtain ⟨_, _, z, hzA, hze⟩ := (mem_edgeBoundaryFinset _).1 (Set.mem_ofPred.1 hS)
    exact hzA (he z hze)
  have he1S : e1 ∉ S := hnotS_inA e1 fun z hz ↦
    (Sym2.mem_iff.1 hz).elim (fun h ↦ by simp [A, h]) (fun h ↦ by simp [A, h])
  have he2S : e2 ∉ S := hnotS_inA e2 fun z hz ↦
    (Sym2.mem_iff.1 hz).elim (fun h ↦ by simp [A, h]) (fun h ↦ by simp [A, h])
  have he3S : e3 ∉ S := hnotS_inA e3 fun z hz ↦
    (Sym2.mem_iff.1 hz).elim (fun h ↦ by simp [A, h]) (fun h ↦ by simp [A, h])
  have he4S : e4 ∉ S := hnotS_inA e4 fun z hz ↦
    (Sym2.mem_iff.1 hz).elim (fun h ↦ by simp [A, h]) (fun h ↦ by simp [A, h])
  have he_ne : e1 ≠ e2 ∧ e2 ≠ e3 ∧ e1 ≠ e3 ∧ e3 ≠ e4 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have hval := congrArg Subtype.val h <;>
      simp [e1, e2, e3, e4, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1,
        hne.2.2.2.2.2, hne.2.1.symm, hne.2.2.1.symm] at hval
  have hadj_e12 : ((bcdcGraph 5).induce Sᶜ).Adj ⟨e1, he1S⟩ ⟨e2, he2S⟩ :=
    bcdcGraph_adj_iff.2 ⟨he_ne.1, v10, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
  have hadj_e23 : ((bcdcGraph 5).induce Sᶜ).Adj ⟨e2, he2S⟩ ⟨e3, he3S⟩ :=
    bcdcGraph_adj_iff.2 ⟨he_ne.2.1, v11, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
  have hadj_e34 : ((bcdcGraph 5).induce Sᶜ).Adj ⟨e3, he3S⟩ ⟨e4, he4S⟩ :=
    bcdcGraph_adj_iff.2 ⟨he_ne.2.2.2, v01, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
  have hcut : (bcdcGraph 5).IsExtraVertexCut 2 S := by
    rw [isExtraVertexCut_def]
    constructor
    · intro hpre
      let t0 : Fin 5 → Bool := fun _ ↦ true
      let t1 : Fin 5 → Bool := crossedCubeNbr 5 t0 0
      have ht0A : t0 ∉ A := by rw [hmemA]; decide
      have ht1A : t1 ∉ A := by
        rw [hmemA]; intro h; have := h.1; simp [t1, t0, crossedCubeNbr_apply] at this
      let eo : BCDCVertex 5 :=
        ⟨s(t0, t1), (crossedCubeGraph 5).mem_edgeSet.2 (crossedCubeNbr_adj 5 t0 0)⟩
      have heoS : eo ∉ S := fun h ↦ by
        obtain ⟨_, ⟨z, hzA, hze⟩, _⟩ := (mem_edgeBoundaryFinset _).1 (Set.mem_ofPred.1 h)
        rcases Sym2.mem_iff.1 hze with rfl | rfl <;> first | exact ht0A hzA | exact ht1A hzA
      have hpres : ∀ {a b : ↑(Sᶜ : Set (BCDCVertex 5))},
          ((bcdcGraph 5).induce Sᶜ).Reachable a b →
          (∀ z ∈ (a.1 : Sym2 _), z ∈ A) → (∀ z ∈ (b.1 : Sym2 _), z ∈ A) := by
        rintro a b ⟨p⟩
        induction p with
        | nil => exact id
        | @cons c d _ hadj _ ih =>
          intro hc; obtain ⟨_, z, hzc, hzd⟩ := bcdcGraph_adj_iff.1 hadj
          exact ih ((hsplit_e d.1 d.2).elim id fun hNone ↦ (hNone z hzd (hc z hzc)).elim)
      exact ht0A (hpres (hpre ⟨e1, he1S⟩ ⟨eo, heoS⟩)
        (fun z hz ↦ (Sym2.mem_iff.1 hz).elim (fun h ↦ by simp [A, h]) (fun h ↦ by simp [A, h]))
        t0 (Sym2.mem_mk_left _ _))
    · intro C
      obtain ⟨⟨e, heS⟩, heC⟩ := C.nonempty_supp
      rcases hsplit_e e heS with hAll | hNone
      · have hcases : e = e1 ∨ e = e2 ∨ e = e3 ∨ e = e4 := by
          rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ x y =>
          have hxy : (crossedCubeGraph 5).Adj x y := (crossedCubeGraph 5).mem_edgeSet.1 he'
          have hxA := hAll x (Sym2.mem_mk_left _ _); have hyA := hAll y (Sym2.mem_mk_right _ _)
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA hyA
          rcases hxA with rfl | rfl | rfl | rfl <;> rcases hyA with rfl | rfl | rfl | rfl <;>
            first
            | exact (hxy.ne rfl).elim
            | exact (hna1 hxy).elim | exact (hna1 hxy.symm).elim
            | exact (hna2 hxy).elim | exact (hna2 hxy.symm).elim
            | exact Or.inl rfl | exact Or.inl (Subtype.ext Sym2.eq_swap)
            | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl (Subtype.ext Sym2.eq_swap))
            | exact Or.inr (Or.inr (Or.inl rfl))
            | exact Or.inr (Or.inr (Or.inl (Subtype.ext Sym2.eq_swap)))
            | exact Or.inr (Or.inr (Or.inr rfl))
            | exact Or.inr (Or.inr (Or.inr (Subtype.ext Sym2.eq_swap)))
        have hreach1 : ((bcdcGraph 5).induce Sᶜ).Reachable ⟨e, heS⟩ ⟨e1, he1S⟩ := by
          rcases hcases with rfl | rfl | rfl | rfl
          · exact Reachable.refl _
          · exact hadj_e12.reachable.symm
          · exact hadj_e23.reachable.symm.trans hadj_e12.reachable.symm
          · exact hadj_e34.reachable.symm.trans
              (hadj_e23.reachable.symm.trans hadj_e12.reachable.symm)
        have h1C : (⟨e1, he1S⟩ : ↑(Sᶜ : Set _)) ∈ C.supp := by
          change ((bcdcGraph 5).induce Sᶜ).connectedComponentMk ⟨e1, he1S⟩ = C
          rw [← heC, ConnectedComponent.eq]; exact hreach1.symm
        have h2C : (⟨e2, he2S⟩ : ↑(Sᶜ : Set _)) ∈ C.supp := by
          change ((bcdcGraph 5).induce Sᶜ).connectedComponentMk ⟨e2, he2S⟩ = C
          rw [← h1C, ConnectedComponent.eq]; exact hadj_e12.reachable.symm
        have h3C : (⟨e3, he3S⟩ : ↑(Sᶜ : Set _)) ∈ C.supp := by
          change ((bcdcGraph 5).induce Sᶜ).connectedComponentMk ⟨e3, he3S⟩ = C
          rw [← h2C, ConnectedComponent.eq]; exact hadj_e23.reachable.symm
        exact three_le_encard_of_three_mem h1C h2C h3C
          (fun h ↦ he_ne.1 (congrArg Subtype.val h))
          (fun h ↦ he_ne.2.2.1 (congrArg Subtype.val h))
          (fun h ↦ he_ne.2.1 (congrArg Subtype.val h))
      · rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ x y =>
        have hxy : (crossedCubeGraph 5).Adj x y := (crossedCubeGraph 5).mem_edgeSet.1 he'
        have hxA : x ∉ A := hNone x (Sym2.mem_mk_left _ _)
        have hcard4 := hdeg_out x hxA
        have hcard3 : 2 ≤ ((((crossedCubeGraph 5).neighborFinset x) \ A).erase y).card := by
          by_cases hm : y ∈ ((crossedCubeGraph 5).neighborFinset x) \ A
          · rw [Finset.card_erase_of_mem hm]; omega
          · rw [Finset.erase_eq_of_notMem hm]; omega
        obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := Finset.one_lt_card.1 (by omega :
          1 < ((((crossedCubeGraph 5).neighborFinset x) \ A).erase y).card)
        obtain ⟨hz1y, hz1m⟩ := Finset.mem_erase.1 hz₁
        obtain ⟨hz2y, hz2m⟩ := Finset.mem_erase.1 hz₂
        obtain ⟨hxz1, hz1A⟩ := Finset.mem_sdiff.1 hz1m
        obtain ⟨hxz2, hz2A⟩ := Finset.mem_sdiff.1 hz2m
        let f₁ : BCDCVertex 5 :=
          ⟨s(x, z₁), (crossedCubeGraph 5).mem_edgeSet.2 ((mem_neighborFinset _ _ _).1 hxz1)⟩
        let f₂ : BCDCVertex 5 :=
          ⟨s(x, z₂), (crossedCubeGraph 5).mem_edgeSet.2 ((mem_neighborFinset _ _ _).1 hxz2)⟩
        have hf1S : f₁ ∉ S := fun h ↦ by
          obtain ⟨_, ⟨p, hpA, hpf⟩, _⟩ := (mem_edgeBoundaryFinset _).1 (Set.mem_ofPred.1 h)
          rcases Sym2.mem_iff.1 hpf with rfl | rfl <;> first | exact hxA hpA | exact hz1A hpA
        have hf2S : f₂ ∉ S := fun h ↦ by
          obtain ⟨_, ⟨p, hpA, hpf⟩, _⟩ := (mem_edgeBoundaryFinset _).1 (Set.mem_ofPred.1 h)
          rcases Sym2.mem_iff.1 hpf with rfl | rfl <;> first | exact hxA hpA | exact hz2A hpA
        have hne_ef1 : (⟨s(x, y), he'⟩ : BCDCVertex 5) ≠ f₁ := fun h ↦
          (Sym2.eq_iff.1 (congrArg Subtype.val h)).elim (fun h ↦ hz1y h.2.symm)
            (fun h ↦ hxy.ne h.2.symm)
        have hne_ef2 : (⟨s(x, y), he'⟩ : BCDCVertex 5) ≠ f₂ := fun h ↦
          (Sym2.eq_iff.1 (congrArg Subtype.val h)).elim (fun h ↦ hz2y h.2.symm)
            (fun h ↦ hxy.ne h.2.symm)
        have hne_f12 : f₁ ≠ f₂ := fun h ↦
          (Sym2.eq_iff.1 (congrArg Subtype.val h)).elim (fun h ↦ hz12 h.2)
            (fun h ↦ ((mem_neighborFinset _ _ _).1 hxz1).ne h.2.symm)
        have hadj_ef1 : ((bcdcGraph 5).induce Sᶜ).Adj ⟨⟨s(x, y), he'⟩, heS⟩ ⟨f₁, hf1S⟩ :=
          bcdcGraph_adj_iff.2 ⟨hne_ef1, x, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
        have hadj_ef2 : ((bcdcGraph 5).induce Sᶜ).Adj ⟨⟨s(x, y), he'⟩, heS⟩ ⟨f₂, hf2S⟩ :=
          bcdcGraph_adj_iff.2 ⟨hne_ef2, x, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
        have hf1C : (⟨f₁, hf1S⟩ : ↑(Sᶜ : Set _)) ∈ C.supp := by
          change ((bcdcGraph 5).induce Sᶜ).connectedComponentMk ⟨f₁, hf1S⟩ = C
          rw [← heC, ConnectedComponent.eq]; exact hadj_ef1.reachable.symm
        have hf2C : (⟨f₂, hf2S⟩ : ↑(Sᶜ : Set _)) ∈ C.supp := by
          change ((bcdcGraph 5).induce Sᶜ).connectedComponentMk ⟨f₂, hf2S⟩ = C
          rw [← heC, ConnectedComponent.eq]; exact hadj_ef2.reachable.symm
        exact three_le_encard_of_three_mem heC hf1C hf2C
          (fun h ↦ hne_ef1 (congrArg Subtype.val h))
          (fun h ↦ hne_ef2 (congrArg Subtype.val h))
          (fun h ↦ hne_f12 (congrArg Subtype.val h))
  exact (extraVertexConnectivity_le_encard hcut).trans hS_card.le

/-- Refutation of the general `g`-extra connectivity formula for `n ≥ 3, g ≤ n - 3`: at
`n = 5, g = 2`, the formula gives `14`, contradicting `κ_2(B_5) ≤ 12`. -/
theorem not_lemma_four_three_general :
    ¬ (∀ n ≥ 3, ∀ g ≤ n - 3,
      (bcdcGraph n).extraVertexConnectivity g =
        if n = 3 then 4 else ((2 * n + g * (n - 2) - 2 : ℕ) : ℕ∞)) := by
  intro h
  have h52 := h 5 (by decide) 2 (by decide)
  have hle := extraVertexConnectivity_bcdcGraph_five_two_le
  rw [h52] at hle; norm_num at hle

/-! ### 2. Lemma 4.4: Open Neighborhood Decomposition of $B_n$ -/

/-- The `n - 1` neighbors of `⟨s(v, w), hadj⟩` in $B_n$ sharing endpoint `v`. -/
def bcdcNbrFinset_left {n : ℕ} {v w : Fin n → Bool}
    (_hadj : (crossedCubeGraph n).Adj v w) : Finset (BCDCVertex n) :=
  Finset.univ.filter fun e ↦ v ∈ (e : Sym2 (Fin n → Bool)) ∧ w ∉ (e : Sym2 (Fin n → Bool))

theorem bcdcNbrFinset_left_def {n : ℕ} {v w : Fin n → Bool}
    (hadj : (crossedCubeGraph n).Adj v w) :
    bcdcNbrFinset_left hadj =
      Finset.univ.filter fun e : BCDCVertex n ↦
        v ∈ (e : Sym2 (Fin n → Bool)) ∧ w ∉ (e : Sym2 (Fin n → Bool)) := by
  rfl

@[simp, grind =]
theorem mem_bcdcNbrFinset_left {n : ℕ} {v w : Fin n → Bool}
    (hadj : (crossedCubeGraph n).Adj v w) (e : BCDCVertex n) :
    e ∈ bcdcNbrFinset_left hadj ↔
      v ∈ (e : Sym2 (Fin n → Bool)) ∧ w ∉ (e : Sym2 (Fin n → Bool)) := by
  simp [bcdcNbrFinset_left_def]

/-- The `n - 1` neighbors of `⟨s(v, w), hadj⟩` in $B_n$ sharing endpoint `w`. -/
def bcdcNbrFinset_right {n : ℕ} {v w : Fin n → Bool}
    (_hadj : (crossedCubeGraph n).Adj v w) : Finset (BCDCVertex n) :=
  Finset.univ.filter fun e ↦ w ∈ (e : Sym2 (Fin n → Bool)) ∧ v ∉ (e : Sym2 (Fin n → Bool))

theorem bcdcNbrFinset_right_def {n : ℕ} {v w : Fin n → Bool}
    (hadj : (crossedCubeGraph n).Adj v w) :
    bcdcNbrFinset_right hadj =
      Finset.univ.filter fun e : BCDCVertex n ↦
        w ∈ (e : Sym2 (Fin n → Bool)) ∧ v ∉ (e : Sym2 (Fin n → Bool)) := by
  rfl

@[simp, grind =]
theorem mem_bcdcNbrFinset_right {n : ℕ} {v w : Fin n → Bool}
    (hadj : (crossedCubeGraph n).Adj v w) (e : BCDCVertex n) :
    e ∈ bcdcNbrFinset_right hadj ↔
      w ∈ (e : Sym2 (Fin n → Bool)) ∧ v ∉ (e : Sym2 (Fin n → Bool)) := by
  simp [bcdcNbrFinset_right_def]

theorem bcdcNbrFinset_right_eq_left_symm {n : ℕ} {v w : Fin n → Bool}
    (hadj : (crossedCubeGraph n).Adj v w) :
    bcdcNbrFinset_right hadj = bcdcNbrFinset_left hadj.symm := by
  ext e; simp

theorem disjoint_bcdcNbrFinset_left_right {n : ℕ} {v w : Fin n → Bool}
    (hadj : (crossedCubeGraph n).Adj v w) :
    Disjoint (bcdcNbrFinset_left hadj) (bcdcNbrFinset_right hadj) :=
  Finset.disjoint_left.2 fun _ h1 h2 ↦
    ((mem_bcdcNbrFinset_left hadj _).1 h1).2 ((mem_bcdcNbrFinset_right hadj _).1 h2).1

theorem bcdcNbrFinset_left_union_right {n : ℕ} {v w : Fin n → Bool}
    (hadj : (crossedCubeGraph n).Adj v w) :
    bcdcNbrFinset_left hadj ∪ bcdcNbrFinset_right hadj =
      (bcdcGraph n).neighborFinset ⟨s(v, w), (crossedCubeGraph n).mem_edgeSet.2 hadj⟩ := by
  ext e; rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ x y =>
  simp only [Finset.mem_union, mem_bcdcNbrFinset_left, mem_bcdcNbrFinset_right,
    mem_neighborFinset, bcdcGraph_adj_iff]
  constructor
  · rintro (⟨hv, hw⟩ | ⟨hw, hv⟩)
    · refine ⟨fun h ↦ hw ?_, v, Sym2.mem_mk_left _ _, hv⟩
      have hval := congrArg Subtype.val h; dsimp at hval; rw [← hval]; exact Sym2.mem_mk_right _ _
    · refine ⟨fun h ↦ hv ?_, w, Sym2.mem_mk_right _ _, hw⟩
      have hval := congrArg Subtype.val h; dsimp at hval; rw [← hval]; exact Sym2.mem_mk_left _ _
  · rintro ⟨hne, z, hz1, hz2⟩
    have hnotboth : ¬ (v ∈ s(x, y) ∧ w ∈ s(x, y)) := by
      rintro ⟨hv, hw⟩; apply hne; apply Subtype.ext; dsimp
      rcases Sym2.mem_iff.1 hv with rfl | rfl <;> rcases Sym2.mem_iff.1 hw with rfl | rfl <;>
        first | exact (hadj.ne rfl).elim | rfl | exact Sym2.eq_swap
    rcases Sym2.mem_iff.1 hz1 with rfl | rfl
    · exact Or.inl ⟨hz2, fun hw ↦ hnotboth ⟨hz2, hw⟩⟩
    · exact Or.inr ⟨hz2, fun hv ↦ hnotboth ⟨hv, hz2⟩⟩

theorem bcdcNbrFinset_left_card {n : ℕ} {v w : Fin n → Bool}
    (hadj : (crossedCubeGraph n).Adj v w) :
    (bcdcNbrFinset_left hadj).card = n - 1 := by
  let f : (Fin n → Bool) → Sym2 (Fin n → Bool) := fun x ↦ s(v, x)
  have himg : (bcdcNbrFinset_left hadj).image Subtype.val =
      (((crossedCubeGraph n).neighborFinset v).erase w).image f := by
    ext e; induction e using Sym2.ind with | _ x y =>
    simp only [Finset.mem_image, mem_bcdcNbrFinset_left, Finset.mem_erase, mem_neighborFinset, f]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨hv, hw⟩, rfl⟩
      have ha' : (crossedCubeGraph n).Adj x y := (crossedCubeGraph n).mem_edgeSet.1 ha
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact ⟨y, ⟨fun hyw ↦ hw (hyw ▸ Sym2.mem_mk_right _ _), ha'⟩, rfl⟩
      · exact ⟨x, ⟨fun hxw ↦ hw (hxw ▸ Sym2.mem_mk_left _ _), ha'.symm⟩, Sym2.eq_swap⟩
    · rintro ⟨z, ⟨hzw, hvz⟩, hxy⟩
      refine ⟨⟨s(v, z), (crossedCubeGraph n).mem_edgeSet.2 hvz⟩, ⟨Sym2.mem_mk_left _ _, ?_⟩, hxy⟩
      intro hw
      rcases Sym2.mem_iff.1 hw with hvw | hzw'
      · exact hadj.ne hvw.symm
      · exact hzw hzw'.symm
  have hinj : Function.Injective f := fun x y h ↦
    (Sym2.eq_iff.1 h).elim (fun h ↦ h.2) (fun h ↦ h.2.trans h.1)
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
    Finset.card_image_of_injective _ hinj,
    Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).2 hadj),
    card_neighborFinset_eq_degree, degree_crossedCubeGraph]

theorem bcdcNbrFinset_right_card {n : ℕ} {v w : Fin n → Bool}
    (hadj : (crossedCubeGraph n).Adj v w) :
    (bcdcNbrFinset_right hadj).card = n - 1 := by
  rw [bcdcNbrFinset_right_eq_left_symm]; exact bcdcNbrFinset_left_card hadj.symm

theorem bcdcNbrFinset_left_adj {n : ℕ} {v w : Fin n → Bool}
    (hadj : (crossedCubeGraph n).Adj v w) {e₁ e₂ : BCDCVertex n}
    (h₁ : e₁ ∈ bcdcNbrFinset_left hadj) (h₂ : e₂ ∈ bcdcNbrFinset_left hadj) (hne : e₁ ≠ e₂) :
    (bcdcGraph n).Adj e₁ e₂ :=
  bcdcGraph_adj_iff.2 ⟨hne, v, ((mem_bcdcNbrFinset_left hadj _).1 h₁).1,
    ((mem_bcdcNbrFinset_left hadj _).1 h₂).1⟩

theorem bcdcNbrFinset_right_adj {n : ℕ} {v w : Fin n → Bool}
    (hadj : (crossedCubeGraph n).Adj v w) {e₁ e₂ : BCDCVertex n}
    (h₁ : e₁ ∈ bcdcNbrFinset_right hadj) (h₂ : e₂ ∈ bcdcNbrFinset_right hadj) (hne : e₁ ≠ e₂) :
    (bcdcGraph n).Adj e₁ e₂ :=
  bcdcGraph_adj_iff.2 ⟨hne, w, ((mem_bcdcNbrFinset_right hadj _).1 h₁).1,
    ((mem_bcdcNbrFinset_right hadj _).1 h₂).1⟩

theorem bcdcNbrFinset_left_right_not_adj {n : ℕ} {v w : Fin n → Bool}
    (hadj : (crossedCubeGraph n).Adj v w) {e₁ e₂ : BCDCVertex n}
    (h₁ : e₁ ∈ bcdcNbrFinset_left hadj) (h₂ : e₂ ∈ bcdcNbrFinset_right hadj) :
    ¬ (bcdcGraph n).Adj e₁ e₂ := by
  intro hadj12
  obtain ⟨_, z, hz1, hz2⟩ := bcdcGraph_adj_iff.1 hadj12
  obtain ⟨hv1, hw1⟩ := (mem_bcdcNbrFinset_left hadj _).1 h₁
  obtain ⟨hw2, hv2⟩ := (mem_bcdcNbrFinset_right hadj _).1 h₂
  have hzv : z ≠ v := fun h ↦ hv2 (h ▸ hz2)
  have hzw : z ≠ w := fun h ↦ hw1 (h ▸ hz1)
  have hmem_adj : ∀ {a b : Fin n → Bool} {e : BCDCVertex n},
      a ∈ (e : Sym2 _) → b ∈ (e : Sym2 _) → a ≠ b → (crossedCubeGraph n).Adj a b := by
    intro a b ⟨e, he⟩ ha hb hab; induction e using Sym2.ind with | _ x y =>
    have hxy : (crossedCubeGraph n).Adj x y := (crossedCubeGraph n).mem_edgeSet.1 he
    rcases Sym2.mem_iff.1 ha with rfl | rfl <;> rcases Sym2.mem_iff.1 hb with rfl | rfl <;>
      first | exact (hab rfl).elim | exact hxy | exact hxy.symm
  exact not_adj_of_adj_of_adj_crossedCubeGraph hadj
    (hmem_adj hw2 hz2 hzw.symm) (hmem_adj hv1 hz1 hzv.symm)

/-- Neighborhood splitting of any vertex `u` in $B_n$ into two disjoint cliques of size `n - 1`
with no cross-edges between them. -/
theorem exists_neighborSet_split_bcdcGraph {n : ℕ} (_hn : 2 ≤ n) (u : BCDCVertex n) :
    ∃ (L R : Finset (BCDCVertex n)),
      L.card = n - 1 ∧ R.card = n - 1 ∧ Disjoint L R ∧
      L ∪ R = (bcdcGraph n).neighborFinset u ∧
      (∀ e₁ ∈ L, ∀ e₂ ∈ L, e₁ ≠ e₂ → (bcdcGraph n).Adj e₁ e₂) ∧
      (∀ e₁ ∈ R, ∀ e₂ ∈ R, e₁ ≠ e₂ → (bcdcGraph n).Adj e₁ e₂) ∧
      (∀ e₁ ∈ L, ∀ e₂ ∈ R, ¬ (bcdcGraph n).Adj e₁ e₂) := by
  rcases u with ⟨e, he⟩; induction e using Sym2.ind with | _ v w =>
  have hadj : (crossedCubeGraph n).Adj v w := (crossedCubeGraph n).mem_edgeSet.1 he
  exact ⟨bcdcNbrFinset_left hadj, bcdcNbrFinset_right hadj,
    bcdcNbrFinset_left_card hadj, bcdcNbrFinset_right_card hadj,
    disjoint_bcdcNbrFinset_left_right hadj, bcdcNbrFinset_left_union_right hadj,
    fun _ h₁ _ h₂ hne ↦ bcdcNbrFinset_left_adj hadj h₁ h₂ hne,
    fun _ h₁ _ h₂ hne ↦ bcdcNbrFinset_right_adj hadj h₁ h₂ hne,
    fun _ h₁ _ h₂ ↦ bcdcNbrFinset_left_right_not_adj hadj h₁ h₂⟩

/-- For `2 ≤ n` and any vertex `u` of $B_n$, the subgraph induced by the open neighborhood
`N_{B_n}(u)` is isomorphic to the disjoint union of two complete graphs `K_{n-1}`. -/
noncomputable def bcdcGraph_induce_neighborSet_iso {n : ℕ} (hn : 2 ≤ n) (u : BCDCVertex n) :
    (bcdcGraph n).induce ((bcdcGraph n).neighborSet u) ≃g
      (⊤ : SimpleGraph (Fin (n - 1))) ⊕g (⊤ : SimpleGraph (Fin (n - 1))) := by
  classical
  have hsplit := exists_neighborSet_split_bcdcGraph hn u
  let L := hsplit.choose
  let R := hsplit.choose_spec.choose
  have hspec := hsplit.choose_spec.choose_spec
  let eL : ↑(L : Set (BCDCVertex n)) ≃ Fin (n - 1) := L.equivFinOfCardEq hspec.1
  let eR : ↑(R : Set (BCDCVertex n)) ≃ Fin (n - 1) := R.equivFinOfCardEq hspec.2.1
  have hmem_iff : ∀ x : BCDCVertex n, x ∈ (bcdcGraph n).neighborSet u ↔ x ∈ L ∨ x ∈ R := fun x ↦ by
    rw [mem_neighborSet, ← mem_neighborFinset, ← hspec.2.2.2.1, Finset.mem_union]
  refine
    { toFun := fun x ↦
        if hx : x.1 ∈ L then Sum.inl (eL ⟨x.1, hx⟩)
        else Sum.inr (eR ⟨x.1, ((hmem_iff x.1).1 x.2).resolve_left hx⟩)
      invFun := fun s ↦ match s with
        | Sum.inl i => ⟨(eL.symm i).1, (hmem_iff _).2 (Or.inl (eL.symm i).2)⟩
        | Sum.inr j => ⟨(eR.symm j).1, (hmem_iff _).2 (Or.inr (eR.symm j).2)⟩
      left_inv := fun x ↦ by by_cases hx : x.1 ∈ L <;> simp [hx]
      right_inv := fun s ↦ by
        cases s with
        | inl i => simp
        | inr j =>
          have hjL : (eR.symm j).1 ∉ L := Finset.disjoint_right.1 hspec.2.2.1 (eR.symm j).2
          simp [hjL]
      map_rel_iff' := by
        intro a b
        by_cases ha : a.1 ∈ L <;> by_cases hb : b.1 ∈ L
        · suffices h : eL ⟨a.1, ha⟩ ≠ eL ⟨b.1, hb⟩ ↔ (bcdcGraph n).Adj a.1 b.1 by
            simpa [ha, hb] using h
          exact ⟨fun hne ↦ hspec.2.2.2.2.1 a.1 ha b.1 hb
              fun heq ↦ hne (congrArg eL (Subtype.ext heq)),
            fun hadj h ↦ hadj.ne (congrArg (Subtype.val : ↑L → BCDCVertex n) (eL.injective h))⟩
        · have hbR : b.1 ∈ R := ((hmem_iff b.1).1 b.2).resolve_left hb
          exact iff_of_false (by simp [ha, hb]) (hspec.2.2.2.2.2.2 a.1 ha b.1 hbR)
        · have haR : a.1 ∈ R := ((hmem_iff a.1).1 a.2).resolve_left ha
          exact iff_of_false (by simp [ha, hb]) (fun h ↦ hspec.2.2.2.2.2.2 b.1 hb a.1 haR h.symm)
        · have haR : a.1 ∈ R := ((hmem_iff a.1).1 a.2).resolve_left ha
          have hbR : b.1 ∈ R := ((hmem_iff b.1).1 b.2).resolve_left hb
          suffices h : eR ⟨a.1, haR⟩ ≠ eR ⟨b.1, hbR⟩ ↔ (bcdcGraph n).Adj a.1 b.1 by
            simpa [ha, hb] using h
          exact ⟨fun hne ↦ hspec.2.2.2.2.2.1 a.1 haR b.1 hbR
              fun heq ↦ hne (congrArg eR (Subtype.ext heq)),
            fun hadj h ↦ hadj.ne (congrArg (Subtype.val : ↑R → BCDCVertex n) (eR.injective h))⟩ }

/-! ### 3. Base-Vertex $u_0 = [v_0, w_0]$, Bridges, and Hamming-Weight Witness API -/

/-- The all-zeros vertex `v₀ = 00...0` of $CQ_n$. -/
def baseV (n : ℕ) : Fin n → Bool := fun _ ↦ false

theorem baseV_def (n : ℕ) : baseV n = fun _ ↦ false := by rfl

@[simp, grind =]
theorem baseV_apply (n : ℕ) (j : Fin n) : baseV n j = false := by rfl

/-- The top-dimension neighbor `w₀ = 10...0` of `baseV n` in $CQ_n$ (`1 ≤ n`). -/
def baseW (n : ℕ) (hn : 1 ≤ n) : Fin n → Bool :=
  crossedCubeNbr n (baseV n) ⟨n - 1, by omega⟩

theorem baseW_def (n : ℕ) (hn : 1 ≤ n) :
    baseW n hn = crossedCubeNbr n (baseV n) ⟨n - 1, by omega⟩ := by rfl

@[simp, grind =]
theorem baseW_apply (n : ℕ) (hn : 1 ≤ n) (j : Fin n) :
    baseW n hn j = decide (j.1 = n - 1) := by
  rw [baseW_def, crossedCubeNbr_apply]
  by_cases hj : j = ⟨n - 1, by omega⟩
  · subst hj; simp
  · simp [hj, show j.1 ≠ n - 1 from fun h ↦ hj (Fin.ext h)]

/-- `baseV n` and `baseW n hn` are adjacent in $CQ_n$. -/
theorem baseV_adj_baseW {n : ℕ} (hn : 1 ≤ n) :
    (crossedCubeGraph n).Adj (baseV n) (baseW n hn) :=
  crossedCubeNbr_adj n (baseV n) ⟨n - 1, by omega⟩

/-- The canonical base vertex `u₀ = [v₀, w₀]` of $B_n$ (`1 ≤ n`). -/
def baseU (n : ℕ) (hn : 1 ≤ n) : BCDCVertex n :=
  ⟨s(baseV n, baseW n hn), (crossedCubeGraph n).mem_edgeSet.2 (baseV_adj_baseW hn)⟩

theorem baseU_def (n : ℕ) (hn : 1 ≤ n) :
    baseU n hn =
      ⟨s(baseV n, baseW n hn), (crossedCubeGraph n).mem_edgeSet.2 (baseV_adj_baseW hn)⟩ := by
  rfl

@[simp, grind =]
theorem baseU_val (n : ℕ) (hn : 1 ≤ n) :
    (baseU n hn : Sym2 (Fin n → Bool)) = s(baseV n, baseW n hn) := by rfl

/-- The `i`-th lower-dimension neighbor `v₀^i` of `baseV n` in $CQ_n$ (`i : Fin (n - 1)`). -/
def baseVNbr (n : ℕ) (i : Fin (n - 1)) : Fin n → Bool :=
  crossedCubeNbr n (baseV n) ⟨i.1, by omega⟩

theorem baseVNbr_def (n : ℕ) (i : Fin (n - 1)) :
    baseVNbr n i = crossedCubeNbr n (baseV n) ⟨i.1, by omega⟩ := by rfl

@[simp, grind =]
theorem baseVNbr_apply (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    baseVNbr n i j = decide (j.1 = i.1) := by
  rw [baseVNbr_def, crossedCubeNbr_apply]
  by_cases hj : j = ⟨i.1, by omega⟩
  · subst hj; simp
  · simp [hj, show j.1 ≠ i.1 from fun h ↦ hj (Fin.ext h)]

/-- The `i`-th lower-dimension neighbor `w₀^i` of `baseW n hn` in $CQ_n$ (`i : Fin (n - 1)`). -/
def baseWNbr (n : ℕ) (hn : 1 ≤ n) (i : Fin (n - 1)) : Fin n → Bool :=
  crossedCubeNbr n (baseW n hn) ⟨i.1, by omega⟩

theorem baseWNbr_def (n : ℕ) (hn : 1 ≤ n) (i : Fin (n - 1)) :
    baseWNbr n hn i = crossedCubeNbr n (baseW n hn) ⟨i.1, by omega⟩ := by rfl

@[simp, grind =]
theorem baseWNbr_apply (n : ℕ) (hn : 1 ≤ n) (i : Fin (n - 1)) (j : Fin n) :
    baseWNbr n hn i j = decide (j.1 = i.1 ∨ j.1 = n - 1) := by
  rw [baseWNbr_def, crossedCubeNbr_apply]
  have hi : i.1 < n - 1 := i.2
  by_cases hj : j = ⟨i.1, by omega⟩
  · subst hj; simp [Nat.ne_of_lt hi]
  · have hne : j.1 ≠ i.1 := fun h ↦ hj (Fin.ext h)
    by_cases hlt : j.1 < i.1 ∧ j.1 % 2 = 1
    · simp [hj, hne, hlt, show j.1 ≠ n - 1 by omega, show j.1 - 1 ≠ n - 1 by omega]
    · simp [hj, hne, hlt]

theorem baseV_adj_baseVNbr {n : ℕ} (i : Fin (n - 1)) :
    (crossedCubeGraph n).Adj (baseV n) (baseVNbr n i) :=
  crossedCubeNbr_adj n (baseV n) ⟨i.1, by omega⟩

theorem baseW_adj_baseWNbr {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    (crossedCubeGraph n).Adj (baseW n hn) (baseWNbr n hn i) :=
  crossedCubeNbr_adj n (baseW n hn) ⟨i.1, by omega⟩

theorem baseVNbr_injective {n : ℕ} : Function.Injective (baseVNbr n) := fun i _ h ↦ by
  have := congrFun h ⟨i.1, by omega⟩
  rw [baseVNbr_apply, baseVNbr_apply, decide_eq_true rfl, eq_comm, decide_eq_true_iff] at this
  exact Fin.ext this

theorem baseWNbr_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (baseWNbr n hn) :=
  fun i _ h ↦ by
    have := congrFun h ⟨i.1, by omega⟩
    rw [baseWNbr_apply, baseWNbr_apply, decide_eq_true (Or.inl rfl), eq_comm,
      decide_eq_true_iff] at this
    exact Fin.ext (this.resolve_right (Nat.ne_of_lt i.2))

theorem baseVNbr_ne_baseV {n : ℕ} (i : Fin (n - 1)) : baseVNbr n i ≠ baseV n :=
  (baseV_adj_baseVNbr i).ne.symm

theorem baseVNbr_ne_baseW {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) : baseVNbr n i ≠ baseW n hn :=
  fun h ↦ by have := congrFun h ⟨i.1, by omega⟩; simp [Nat.ne_of_lt i.2] at this

theorem baseWNbr_ne_baseV {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) : baseWNbr n hn i ≠ baseV n :=
  fun h ↦ by have := congrFun h ⟨i.1, by omega⟩; simp at this

theorem baseWNbr_ne_baseW {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) : baseWNbr n hn i ≠ baseW n hn :=
  (baseW_adj_baseWNbr hn i).ne.symm

theorem baseVNbr_ne_baseWNbr {n : ℕ} (hn : 1 ≤ n) (i j : Fin (n - 1)) :
    baseVNbr n i ≠ baseWNbr n hn j := fun h ↦ by
  have := congrFun h ⟨n - 1, by omega⟩; simp [(Nat.ne_of_lt i.2).symm] at this

/-- The `i`-th left neighbor `[v₀, v₀^i]` of `baseU n hn` in $B_n$. -/
def bcdcLeftVert {n : ℕ} (_hn : 1 ≤ n) (i : Fin (n - 1)) : BCDCVertex n :=
  ⟨s(baseV n, baseVNbr n i), (crossedCubeGraph n).mem_edgeSet.2 (baseV_adj_baseVNbr i)⟩

theorem bcdcLeftVert_def {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    bcdcLeftVert hn i =
      ⟨s(baseV n, baseVNbr n i), (crossedCubeGraph n).mem_edgeSet.2 (baseV_adj_baseVNbr i)⟩ := by
  rfl

@[simp, grind =]
theorem bcdcLeftVert_val {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    (bcdcLeftVert hn i : Sym2 (Fin n → Bool)) = s(baseV n, baseVNbr n i) := by rfl

/-- The `i`-th right neighbor `[w₀, w₀^i]` of `baseU n hn` in $B_n$. -/
def bcdcRightVert {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) : BCDCVertex n :=
  ⟨s(baseW n hn, baseWNbr n hn i), (crossedCubeGraph n).mem_edgeSet.2 (baseW_adj_baseWNbr hn i)⟩

theorem bcdcRightVert_def {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    bcdcRightVert hn i =
      ⟨s(baseW n hn, baseWNbr n hn i),
        (crossedCubeGraph n).mem_edgeSet.2 (baseW_adj_baseWNbr hn i)⟩ := by rfl

@[simp, grind =]
theorem bcdcRightVert_val {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    (bcdcRightVert hn i : Sym2 (Fin n → Bool)) = s(baseW n hn, baseWNbr n hn i) := by rfl

theorem bcdcLeftVert_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (bcdcLeftVert hn) := by
  intro i j h
  have hval := congrArg Subtype.val h; simp only [bcdcLeftVert_val, Sym2.eq_iff] at hval
  exact hval.elim (fun h ↦ baseVNbr_injective h.2) (fun h ↦ (baseVNbr_ne_baseV j h.1.symm).elim)

theorem bcdcRightVert_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (bcdcRightVert hn) := by
  intro i j h
  have hval := congrArg Subtype.val h; simp only [bcdcRightVert_val, Sym2.eq_iff] at hval
  exact hval.elim (fun h ↦ baseWNbr_injective hn h.2)
    (fun h ↦ (baseWNbr_ne_baseW hn j h.1.symm).elim)

theorem bcdcLeftVert_ne_bcdcRightVert {n : ℕ} (hn : 1 ≤ n) (i j : Fin (n - 1)) :
    bcdcLeftVert hn i ≠ bcdcRightVert hn j := fun h ↦ by
  have hval := congrArg Subtype.val h
  simp only [bcdcLeftVert_val, bcdcRightVert_val, Sym2.eq_iff] at hval
  exact hval.elim (fun h ↦ (baseV_adj_baseW hn).ne h.1) (fun h ↦ baseWNbr_ne_baseV hn j h.1.symm)

theorem bcdcLeftVert_ne_baseU {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    bcdcLeftVert hn i ≠ baseU n hn := fun h ↦ by
  have hval := congrArg Subtype.val h
  simp only [bcdcLeftVert_val, baseU_val, Sym2.eq_iff] at hval
  exact hval.elim (fun h ↦ baseVNbr_ne_baseW hn i h.2) (fun h ↦ (baseV_adj_baseW hn).ne h.1)

theorem bcdcRightVert_ne_baseU {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    bcdcRightVert hn i ≠ baseU n hn := fun h ↦ by
  have hval := congrArg Subtype.val h
  simp only [bcdcRightVert_val, baseU_val, Sym2.eq_iff] at hval
  exact hval.elim (fun h ↦ (baseV_adj_baseW hn).ne h.1.symm) (fun h ↦ baseWNbr_ne_baseV hn i h.2)

theorem bcdcLeftVert_mem_neighborSet_baseU {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    bcdcLeftVert hn i ∈ (bcdcGraph n).neighborSet (baseU n hn) :=
  bcdcGraph_adj_iff.2 ⟨(bcdcLeftVert_ne_baseU hn i).symm, baseV n,
    Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩

theorem bcdcRightVert_mem_neighborSet_baseU {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    bcdcRightVert hn i ∈ (bcdcGraph n).neighborSet (baseU n hn) :=
  bcdcGraph_adj_iff.2 ⟨(bcdcRightVert_ne_baseU hn i).symm, baseW n hn,
    Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩

theorem bcdcLeftVert_adj {n : ℕ} (hn : 1 ≤ n) {i j : Fin (n - 1)} (hij : i ≠ j) :
    (bcdcGraph n).Adj (bcdcLeftVert hn i) (bcdcLeftVert hn j) :=
  bcdcGraph_adj_iff.2 ⟨fun h ↦ hij (bcdcLeftVert_injective hn h), baseV n,
    Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩

theorem bcdcRightVert_adj {n : ℕ} (hn : 1 ≤ n) {i j : Fin (n - 1)} (hij : i ≠ j) :
    (bcdcGraph n).Adj (bcdcRightVert hn i) (bcdcRightVert hn j) :=
  bcdcGraph_adj_iff.2 ⟨fun h ↦ hij (bcdcRightVert_injective hn h), baseW n hn,
    Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩

theorem bcdcLeftVert_not_adj_bcdcRightVert {n : ℕ} (hn : 1 ≤ n) (i j : Fin (n - 1)) :
    ¬ (bcdcGraph n).Adj (bcdcLeftVert hn i) (bcdcRightVert hn j) := by
  have hL : bcdcLeftVert hn i ∈ bcdcNbrFinset_left (baseV_adj_baseW hn) := by
    rw [mem_bcdcNbrFinset_left, bcdcLeftVert_val]
    exact ⟨Sym2.mem_mk_left _ _, fun hw ↦ (Sym2.mem_iff.1 hw).elim
      (fun h ↦ (baseV_adj_baseW hn).ne h.symm) (fun h ↦ baseVNbr_ne_baseW hn i h.symm)⟩
  have hR : bcdcRightVert hn j ∈ bcdcNbrFinset_right (baseV_adj_baseW hn) := by
    rw [mem_bcdcNbrFinset_right, bcdcRightVert_val]
    exact ⟨Sym2.mem_mk_left _ _, fun hv ↦ (Sym2.mem_iff.1 hv).elim
      (fun h ↦ (baseV_adj_baseW hn).ne h) (fun h ↦ baseWNbr_ne_baseV hn j h.symm)⟩
  exact bcdcNbrFinset_left_right_not_adj (baseV_adj_baseW hn) hL hR

/-- Exhaustive characterization of `N_{B_n}(baseU n hn)` as the left and right indexed families. -/
theorem mem_neighborSet_baseU_iff {n : ℕ} (hn : 1 ≤ n) (e : BCDCVertex n) :
    e ∈ (bcdcGraph n).neighborSet (baseU n hn) ↔
      (∃ i : Fin (n - 1), e = bcdcLeftVert hn i) ∨
        (∃ i : Fin (n - 1), e = bcdcRightVert hn i) := by
  constructor
  · intro he
    have he' : e ∈ bcdcNbrFinset_left (baseV_adj_baseW hn) ∪
        bcdcNbrFinset_right (baseV_adj_baseW hn) := by
      rw [bcdcNbrFinset_left_union_right, mem_neighborFinset]; exact he
    rcases Finset.mem_union.1 he' with hL | hR
    · left
      obtain ⟨hv, hw⟩ := (mem_bcdcNbrFinset_left _ _).1 hL
      rcases e with ⟨a, ha⟩; induction a using Sym2.ind with | _ x y =>
      have hxy : (crossedCubeGraph n).Adj x y := (crossedCubeGraph n).mem_edgeSet.1 ha
      obtain ⟨z, hs, hadjz, hzw⟩ : ∃ z, s(x, y) = s(baseV n, z) ∧
          (crossedCubeGraph n).Adj (baseV n) z ∧ z ≠ baseW n hn := by
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact ⟨y, rfl, hxy, fun h ↦ hw (h ▸ Sym2.mem_mk_right _ _)⟩
        · exact ⟨x, Sym2.eq_swap, hxy.symm, fun h ↦ hw (h ▸ Sym2.mem_mk_left _ _)⟩
      obtain ⟨d, rfl⟩ := crossedCubeGraph_adj_iff_exists_nbr.1 hadjz
      have hd_lt : d.1 < n - 1 := by
        have : d.1 ≠ n - 1 := fun h ↦ hzw (by rw [show d = ⟨n - 1, by omega⟩ from Fin.ext h,
          baseW_def])
        omega
      exact ⟨⟨d.1, hd_lt⟩, Subtype.ext (by simpa [bcdcLeftVert_val, baseVNbr_def] using hs)⟩
    · right
      obtain ⟨hw, hv⟩ := (mem_bcdcNbrFinset_right _ _).1 hR
      rcases e with ⟨a, ha⟩; induction a using Sym2.ind with | _ x y =>
      have hxy : (crossedCubeGraph n).Adj x y := (crossedCubeGraph n).mem_edgeSet.1 ha
      obtain ⟨z, hs, hadjz, hzv⟩ : ∃ z, s(x, y) = s(baseW n hn, z) ∧
          (crossedCubeGraph n).Adj (baseW n hn) z ∧ z ≠ baseV n := by
        rcases Sym2.mem_iff.1 hw with rfl | rfl
        · exact ⟨y, rfl, hxy, fun h ↦ hv (h ▸ Sym2.mem_mk_right _ _)⟩
        · exact ⟨x, Sym2.eq_swap, hxy.symm, fun h ↦ hv (h ▸ Sym2.mem_mk_left _ _)⟩
      obtain ⟨d, rfl⟩ := crossedCubeGraph_adj_iff_exists_nbr.1 hadjz
      have hd_lt : d.1 < n - 1 := by
        have : d.1 ≠ n - 1 := fun h ↦ hzv (by
          rw [show d = ⟨n - 1, by omega⟩ from Fin.ext h, baseW_def, crossedCubeNbr_involutive])
        omega
      exact ⟨⟨d.1, hd_lt⟩, Subtype.ext (by simpa [bcdcRightVert_val, baseWNbr_def] using hs)⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact bcdcLeftVert_mem_neighborSet_baseU hn i
    · exact bcdcRightVert_mem_neighborSet_baseU hn i

private theorem baseVNbr_adj_baseWNbr_of_no_odd_succ {n : ℕ} (hn : 2 ≤ n) {i : Fin (n - 1)}
    (h : ∀ j : Fin n, j.1 < n - 1 → j.1 % 2 = 1 → j.1 - 1 ≠ i.1) :
    (crossedCubeGraph n).Adj (baseVNbr n i) (baseWNbr n (by omega) i) := by
  have heq : crossedCubeNbr n (baseVNbr n i) ⟨n - 1, by omega⟩ = baseWNbr n (by omega) i := by
    funext j; rw [crossedCubeNbr_apply, baseWNbr_apply]
    by_cases hj : j = ⟨n - 1, by omega⟩
    · subst hj; simp [(Nat.ne_of_lt i.2).symm]
    · have hj_ne : j.1 ≠ n - 1 := fun h' ↦ hj (Fin.ext h')
      by_cases hlt : j.1 < n - 1 ∧ j.1 % 2 = 1
      · simp [hj, hj_ne, hlt, h j hlt.1 hlt.2]
      · simp [hj, hj_ne, hlt]
  exact heq ▸ crossedCubeNbr_adj n (baseVNbr n i) ⟨n - 1, by omega⟩

/-- Cross-edge between `baseVNbr n i` and `baseWNbr n _ i` for any odd index `i`. -/
theorem baseVNbr_adj_baseWNbr_of_odd {n : ℕ} (hn : 2 ≤ n) {i : Fin (n - 1)} (hi : Odd i.1) :
    (crossedCubeGraph n).Adj (baseVNbr n i) (baseWNbr n (by omega) i) :=
  baseVNbr_adj_baseWNbr_of_no_odd_succ hn fun _ _ hodd ↦ by rcases hi with ⟨k, hk⟩; omega

/-- Cross-edge between `baseVNbr n ⟨n - 2, _⟩` and `baseWNbr n _ ⟨n - 2, _⟩` for all `2 ≤ n`. -/
theorem baseVNbr_adj_baseWNbr_last {n : ℕ} (hn : 2 ≤ n) :
    (crossedCubeGraph n).Adj (baseVNbr n ⟨n - 2, by omega⟩)
      (baseWNbr n (by omega) ⟨n - 2, by omega⟩) :=
  baseVNbr_adj_baseWNbr_of_no_odd_succ hn fun _ hlt _ ↦ by dsimp; omega

/-- The dimension-`1` bridge vertex `[v₀^1, w₀^1]` of $B_n$ (`3 ≤ n`). -/
def bcdcBridgeOne {n : ℕ} (hn : 3 ≤ n) : BCDCVertex n :=
  ⟨s(baseVNbr n ⟨1, by omega⟩, baseWNbr n (by omega) ⟨1, by omega⟩),
    (crossedCubeGraph n).mem_edgeSet.2
      (baseVNbr_adj_baseWNbr_of_odd (by omega) (i := ⟨1, by omega⟩) ⟨0, rfl⟩)⟩

theorem bcdcBridgeOne_def {n : ℕ} (hn : 3 ≤ n) :
    bcdcBridgeOne hn =
      ⟨s(baseVNbr n ⟨1, by omega⟩, baseWNbr n (by omega) ⟨1, by omega⟩),
        (crossedCubeGraph n).mem_edgeSet.2
          (baseVNbr_adj_baseWNbr_of_odd (by omega) (i := ⟨1, by omega⟩) ⟨0, rfl⟩)⟩ := by rfl

@[simp, grind =]
theorem bcdcBridgeOne_val {n : ℕ} (hn : 3 ≤ n) :
    (bcdcBridgeOne hn : Sym2 (Fin n → Bool)) =
      s(baseVNbr n ⟨1, by omega⟩, baseWNbr n (by omega) ⟨1, by omega⟩) := by rfl

/-- The top-index bridge vertex `[v₀^{n-2}, w₀^{n-2}]` of $B_n$ (`2 ≤ n`). -/
def bcdcBridgeLast {n : ℕ} (hn : 2 ≤ n) : BCDCVertex n :=
  ⟨s(baseVNbr n ⟨n - 2, by omega⟩, baseWNbr n (by omega) ⟨n - 2, by omega⟩),
    (crossedCubeGraph n).mem_edgeSet.2 (baseVNbr_adj_baseWNbr_last hn)⟩

theorem bcdcBridgeLast_def {n : ℕ} (hn : 2 ≤ n) :
    bcdcBridgeLast hn =
      ⟨s(baseVNbr n ⟨n - 2, by omega⟩, baseWNbr n (by omega) ⟨n - 2, by omega⟩),
        (crossedCubeGraph n).mem_edgeSet.2 (baseVNbr_adj_baseWNbr_last hn)⟩ := by rfl

@[simp, grind =]
theorem bcdcBridgeLast_val {n : ℕ} (hn : 2 ≤ n) :
    (bcdcBridgeLast hn : Sym2 (Fin n → Bool)) =
      s(baseVNbr n ⟨n - 2, by omega⟩, baseWNbr n (by omega) ⟨n - 2, by omega⟩) := by rfl

private theorem bridge_ne_of_val {n : ℕ} {hn : 1 ≤ n} {e : BCDCVertex n} {k : Fin (n - 1)}
    (he : (e : Sym2 (Fin n → Bool)) = s(baseVNbr n k, baseWNbr n hn k)) :
    e ≠ baseU n hn ∧ (∀ i, e ≠ bcdcLeftVert hn i) ∧ (∀ i, e ≠ bcdcRightVert hn i) := by
  refine ⟨fun h ↦ ?_, fun i h ↦ ?_, fun i h ↦ ?_⟩
  · have hval := congrArg Subtype.val h; rw [he, baseU_val, Sym2.eq_iff] at hval
    exact hval.elim (fun h ↦ baseVNbr_ne_baseV k h.1) (fun h ↦ baseWNbr_ne_baseV hn k h.2)
  · have hval := congrArg Subtype.val h; rw [he, bcdcLeftVert_val, Sym2.eq_iff] at hval
    exact hval.elim (fun h ↦ baseVNbr_ne_baseV k h.1) (fun h ↦ baseWNbr_ne_baseV hn k h.2)
  · have hval := congrArg Subtype.val h; rw [he, bcdcRightVert_val, Sym2.eq_iff] at hval
    exact hval.elim (fun h ↦ baseVNbr_ne_baseW hn k h.1) (fun h ↦ baseWNbr_ne_baseW hn k h.2)

theorem bcdcBridgeOne_ne_baseU {n : ℕ} (hn : 3 ≤ n) :
    bcdcBridgeOne hn ≠ baseU n (by omega) := (bridge_ne_of_val (bcdcBridgeOne_val hn)).1

theorem bcdcBridgeLast_ne_baseU {n : ℕ} (hn : 2 ≤ n) :
    bcdcBridgeLast hn ≠ baseU n (by omega) := (bridge_ne_of_val (bcdcBridgeLast_val hn)).1

theorem bcdcBridgeOne_ne_bcdcLeftVert {n : ℕ} (hn : 3 ≤ n) (i : Fin (n - 1)) :
    bcdcBridgeOne hn ≠ bcdcLeftVert (by omega) i := (bridge_ne_of_val (bcdcBridgeOne_val hn)).2.1 i

theorem bcdcBridgeOne_ne_bcdcRightVert {n : ℕ} (hn : 3 ≤ n) (i : Fin (n - 1)) :
    bcdcBridgeOne hn ≠ bcdcRightVert (by omega) i := (bridge_ne_of_val (bcdcBridgeOne_val hn)).2.2 i

theorem bcdcBridgeLast_ne_bcdcLeftVert {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    bcdcBridgeLast hn ≠ bcdcLeftVert (by omega) i :=
  (bridge_ne_of_val (bcdcBridgeLast_val hn)).2.1 i

theorem bcdcBridgeLast_ne_bcdcRightVert {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    bcdcBridgeLast hn ≠ bcdcRightVert (by omega) i :=
  (bridge_ne_of_val (bcdcBridgeLast_val hn)).2.2 i

theorem bcdcBridgeOne_ne_bcdcBridgeLast {n : ℕ} (hn : 4 ≤ n) :
    bcdcBridgeOne (n := n) (by omega) ≠ bcdcBridgeLast (n := n) (by omega) := fun h ↦ by
  have hval := congrArg Subtype.val h
  simp only [bcdcBridgeOne_val, bcdcBridgeLast_val, Sym2.eq_iff] at hval
  rcases hval with ⟨h1, _⟩ | ⟨h1, _⟩
  · have := congrArg Fin.val (baseVNbr_injective h1); dsimp at this; omega
  · exact baseVNbr_ne_baseWNbr (by omega) _ _ h1

theorem bcdcLeftVert_one_adj_bcdcBridgeOne {n : ℕ} (hn : 3 ≤ n) :
    (bcdcGraph n).Adj (bcdcLeftVert (by omega) ⟨1, by omega⟩) (bcdcBridgeOne hn) :=
  bcdcGraph_adj_iff.2 ⟨(bcdcBridgeOne_ne_bcdcLeftVert hn _).symm,
    baseVNbr n ⟨1, by omega⟩, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩

theorem bcdcRightVert_one_adj_bcdcBridgeOne {n : ℕ} (hn : 3 ≤ n) :
    (bcdcGraph n).Adj (bcdcRightVert (by omega) ⟨1, by omega⟩) (bcdcBridgeOne hn) :=
  bcdcGraph_adj_iff.2 ⟨(bcdcBridgeOne_ne_bcdcRightVert hn _).symm,
    baseWNbr n (by omega) ⟨1, by omega⟩, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩

theorem bcdcLeftVert_last_adj_bcdcBridgeLast {n : ℕ} (hn : 2 ≤ n) :
    (bcdcGraph n).Adj (bcdcLeftVert (by omega) ⟨n - 2, by omega⟩) (bcdcBridgeLast hn) :=
  bcdcGraph_adj_iff.2 ⟨(bcdcBridgeLast_ne_bcdcLeftVert hn _).symm,
    baseVNbr n ⟨n - 2, by omega⟩, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩

theorem bcdcRightVert_last_adj_bcdcBridgeLast {n : ℕ} (hn : 2 ≤ n) :
    (bcdcGraph n).Adj (bcdcRightVert (by omega) ⟨n - 2, by omega⟩) (bcdcBridgeLast hn) :=
  bcdcGraph_adj_iff.2 ⟨(bcdcBridgeLast_ne_bcdcRightVert hn _).symm,
    baseWNbr n (by omega) ⟨n - 2, by omega⟩, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩

/-- Hamming weight (number of `true` coordinates) of a binary vector in `Fin n → Bool`. -/
def boolWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = true).card

theorem boolWeight_def {n : ℕ} (x : Fin n → Bool) :
    boolWeight x = (Finset.univ.filter fun i ↦ x i = true).card := by rfl

/-- The all-ones vertex `11...1` of $CQ_n$. -/
def topV (n : ℕ) : Fin n → Bool := fun _ ↦ true

theorem topV_def (n : ℕ) : topV n = fun _ ↦ true := by rfl

@[simp, grind =]
theorem topV_apply (n : ℕ) (j : Fin n) : topV n j = true := by rfl

/-- The `0`-dimensional neighbor `(11...1)^0` of `topV n` in $CQ_n$ (`1 ≤ n`). -/
def topNbr0 (n : ℕ) (hn : 1 ≤ n) : Fin n → Bool :=
  crossedCubeNbr n (topV n) ⟨0, hn⟩

theorem topNbr0_def (n : ℕ) (hn : 1 ≤ n) :
    topNbr0 n hn = crossedCubeNbr n (topV n) ⟨0, hn⟩ := by rfl

@[simp, grind =]
theorem topNbr0_apply (n : ℕ) (hn : 1 ≤ n) (j : Fin n) :
    topNbr0 n hn j = decide (j.1 ≠ 0) := by
  rw [topNbr0_def, crossedCubeNbr_apply]
  by_cases hj : j = ⟨0, hn⟩
  · subst hj; simp
  · simp [hj, show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)]

theorem topV_adj_topNbr0 {n : ℕ} (hn : 1 ≤ n) :
    (crossedCubeGraph n).Adj (topV n) (topNbr0 n hn) :=
  crossedCubeNbr_adj n (topV n) ⟨0, hn⟩

/-- The top witness vertex `[11...1, (11...1)^0]` of $B_n$ (`1 ≤ n`). -/
def topEdge (n : ℕ) (hn : 1 ≤ n) : BCDCVertex n :=
  ⟨s(topV n, topNbr0 n hn), (crossedCubeGraph n).mem_edgeSet.2 (topV_adj_topNbr0 hn)⟩

theorem topEdge_def (n : ℕ) (hn : 1 ≤ n) :
    topEdge n hn =
      ⟨s(topV n, topNbr0 n hn), (crossedCubeGraph n).mem_edgeSet.2 (topV_adj_topNbr0 hn)⟩ := by
  rfl

@[simp, grind =]
theorem topEdge_val (n : ℕ) (hn : 1 ≤ n) :
    (topEdge n hn : Sym2 (Fin n → Bool)) = s(topV n, topNbr0 n hn) := by rfl

@[simp]
theorem boolWeight_baseV (n : ℕ) : boolWeight (baseV n) = 0 := by simp [boolWeight_def]

@[simp]
theorem boolWeight_baseW (n : ℕ) (hn : 1 ≤ n) : boolWeight (baseW n hn) = 1 := by
  rw [boolWeight_def]
  have h : (Finset.univ.filter fun j : Fin n ↦ baseW n hn j = true) = {⟨n - 1, by omega⟩} := by
    ext j; simp [Fin.ext_iff]
  rw [h, Finset.card_singleton]

@[simp]
theorem boolWeight_baseVNbr (n : ℕ) (i : Fin (n - 1)) : boolWeight (baseVNbr n i) = 1 := by
  rw [boolWeight_def]
  have h : (Finset.univ.filter fun j : Fin n ↦ baseVNbr n i j = true) = {⟨i.1, by omega⟩} := by
    ext j; simp [Fin.ext_iff]
  rw [h, Finset.card_singleton]

@[simp]
theorem boolWeight_baseWNbr (n : ℕ) (hn : 1 ≤ n) (i : Fin (n - 1)) :
    boolWeight (baseWNbr n hn i) = 2 := by
  rw [boolWeight_def]
  have h : (Finset.univ.filter fun j : Fin n ↦ baseWNbr n hn i j = true) =
      {⟨i.1, by omega⟩, ⟨n - 1, by omega⟩} := by ext j; simp [Fin.ext_iff]
  have hne : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h' ↦ by
    have := congrArg Fin.val h'; dsimp at this; omega
  rw [h, Finset.card_pair hne]

@[simp]
theorem boolWeight_topV (n : ℕ) : boolWeight (topV n) = n := by simp [boolWeight_def]

@[simp]
theorem boolWeight_topNbr0 (n : ℕ) (hn : 1 ≤ n) : boolWeight (topNbr0 n hn) = n - 1 := by
  rw [boolWeight_def]
  have h : (Finset.univ.filter fun j : Fin n ↦ topNbr0 n hn j = true) =
      Finset.univ.erase ⟨0, hn⟩ := by ext j; simp [Fin.ext_iff]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- General disconnection criterion for $B_n$: if `u ∉ S`, `N(u) ⊆ S`, and there exists another
vertex `z ∉ S` with `z ≠ u`, then `Sᶜ` is nonempty and `S` is a vertex cut of $B_n$. -/
theorem isVertexCut_of_neighborSet_subset_of_compl {n : ℕ} {S : Set (BCDCVertex n)}
    {u z : BCDCVertex n} (hu : u ∉ S) (hN : (bcdcGraph n).neighborSet u ⊆ S)
    (hz : z ∉ S) (hzu : z ≠ u) :
    Sᶜ.Nonempty ∧ (bcdcGraph n).IsVertexCut S := by
  refine ⟨⟨u, hu⟩, (isVertexCut_iff_not_preconnected_or_subsingleton _ _).2 (Or.inl fun hpre ↦ ?_)⟩
  obtain ⟨p⟩ := hpre ⟨u, hu⟩ ⟨z, hz⟩
  cases p with
  | nil => exact hzu rfl
  | @cons _ y _ hadj _ => exact y.2 (hN hadj)

/-- Subgraph-cut specialization of `isVertexCut_of_neighborSet_subset_of_compl`. -/
theorem isSubgraphCut_of_neighborSet_subset_of_compl {n : ℕ}
    {F : Set (bcdcGraph n).Subgraph} {u z : BCDCVertex n}
    (hu : u ∉ subgraphSetVerts F) (hN : (bcdcGraph n).neighborSet u ⊆ subgraphSetVerts F)
    (hz : z ∉ subgraphSetVerts F) (hzu : z ≠ u) :
    (bcdcGraph n).IsSubgraphCut F :=
  (isSubgraphCut_iff _ _).2 (isVertexCut_of_neighborSet_subset_of_compl hu hN hz hzu)

private theorem topEdge_notMem_of_weight_le {n k : ℕ} (hk : k + 1 < n) {S : Set (BCDCVertex n)}
    (hS : ∀ e ∈ S, ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ k) :
    topEdge n (by omega) ∉ S ∧ topEdge n (by omega) ≠ baseU n (by omega) := by
  constructor
  · intro hmem; obtain ⟨x, hx, hwx⟩ := hS _ hmem; rw [topEdge_val] at hx
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · rw [boolWeight_topV] at hwx; omega
    · rw [boolWeight_topNbr0] at hwx; omega
  · intro heq; have hval := congrArg Subtype.val heq
    simp only [topEdge_val, baseU_val, Sym2.eq_iff] at hval
    rcases hval with ⟨h1, _⟩ | ⟨_, h2⟩
    · have := congrArg boolWeight h1; simp at this; omega
    · have := congrArg boolWeight h2; simp at this; omega

/-- If `4 ≤ n` and every vertex in `S` has an endpoint of Hamming weight at most `2`, then
`topEdge n _` lies outside `S` and differs from `baseU n _`. -/
theorem topEdge_notMem_of_weight_le_two {n : ℕ} (hn : 4 ≤ n) {S : Set (BCDCVertex n)}
    (hS : ∀ e ∈ S, ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2) :
    topEdge n (by omega) ∉ S ∧ topEdge n (by omega) ≠ baseU n (by omega) :=
  topEdge_notMem_of_weight_le (by omega) hS

/-- If `5 ≤ n` and every vertex in `S` has an endpoint of Hamming weight at most `3`, then
`topEdge n _` lies outside `S` and differs from `baseU n _`. -/
theorem topEdge_notMem_of_weight_le_three {n : ℕ} (hn : 5 ≤ n) {S : Set (BCDCVertex n)}
    (hS : ∀ e ∈ S, ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 3) :
    topEdge n (by omega) ∉ S ∧ topEdge n (by omega) ≠ baseU n (by omega) :=
  topEdge_notMem_of_weight_le (by omega) hS

/-! ### 4. Theorem 4.5: $K_{1,1}$-Structure and Substructure Connectivity of $B_n$ -/

private def edgeSubgraphIsoK11 {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {x y : V} (hadj : G.Adj x y) :
    (G.subgraphOfAdj hadj).coe ≃g starGraph (none : Option (Fin 1)) where
  toFun a := if a.1 = x then none else some 0
  invFun
    | none => ⟨x, by simp⟩
    | some _ => ⟨y, by simp⟩
  left_inv a := by
    rcases (show a.1 = x ∨ a.1 = y by simpa using a.2) with ha | ha
    · ext; simp [ha]
    · ext; simp [ha, hadj.ne.symm]
  right_inv b := by
    cases b with
    | none => simp
    | some i => fin_cases i; simp [hadj.ne.symm]
  map_rel_iff' := by
    intro a b; have hne : x ≠ y := hadj.ne
    rcases (show a.1 = x ∨ a.1 = y by simpa using a.2) with ha | ha <;>
      rcases (show b.1 = x ∨ b.1 = y by simpa using b.2) with hb | hb <;>
      simp [ha, hb, hne, hne.symm, subgraphOfAdj_adj]

private theorem encard_verts_le_two_of_isContained_K11 {n : ℕ} {T : (bcdcGraph n).Subgraph}
    (h : T.coe ⊑ starGraph (none : Option (Fin 1))) : T.verts.encard ≤ 2 := by
  simpa [ENat.card_eq_coe_fintype_card] using encard_verts_le_of_isContained h

private theorem not_inter_both_of_connected_of_encard_le_two {n : ℕ}
    {L R : Finset (BCDCVertex n)} (hdisj : Disjoint L R)
    (hno : ∀ e₁ ∈ L, ∀ e₂ ∈ R, ¬ (bcdcGraph n).Adj e₁ e₂)
    {T : (bcdcGraph n).Subgraph} (hT : T.Connected) (hcard : T.verts.encard ≤ 2) :
    ¬ ((T.verts ∩ (L : Set (BCDCVertex n))).Nonempty ∧
      (T.verts ∩ (R : Set (BCDCVertex n))).Nonempty) := by
  classical
  rintro ⟨⟨x, hxT, hxL⟩, ⟨y, hyT, hyR⟩⟩
  have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.1 hdisj hxL (h ▸ hyR)
  have hfin : T.verts.Finite := Set.finite_of_encard_le_coe hcard
  have hsub : ({x, y} : Finset (BCDCVertex n)) ⊆ hfin.toFinset := by
    intro z hz; rw [Set.Finite.mem_toFinset]
    rcases by simpa using hz with rfl | rfl <;> assumption
  have hcard_fin : hfin.toFinset.card ≤ ({x, y} : Finset (BCDCVertex n)).card := by
    rw [Finset.card_pair hxy]
    have h1 : (hfin.toFinset.card : ℕ∞) = T.verts.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    exact_mod_cast (h1.trans_le hcard)
  have heq : ({x, y} : Set (BCDCVertex n)) = T.verts := by
    simpa [Set.Finite.coe_toFinset] using
      congrArg (fun s : Finset (BCDCVertex n) ↦ (s : Set (BCDCVertex n)))
        (Finset.eq_of_subset_of_card_le hsub hcard_fin)
  obtain ⟨w⟩ := hT ⟨x, hxT⟩ ⟨y, hyT⟩
  cases w with
  | nil => exact hxy rfl
  | @cons _ z _ hxz _ =>
    rcases (heq.symm ▸ z.2 : z.1 ∈ ({x, y} : Set (BCDCVertex n))) with hzx | hzy
    · exact hxz.ne (Subtype.ext hzx.symm)
    · exact hno x hxL y hyR (hzy ▸ T.adj_sub hxz)

private theorem lower_substructureConnectivity_bcdcGraph_K11 {n : ℕ} (hn : 4 ≤ n) :
    (if Even n then (n : ℕ∞) else ((n - 1 : ℕ) : ℕ∞)) ≤
      (bcdcGraph n).substructureConnectivity (starGraph (none : Option (Fin 1))) := by
  split_ifs with hev
  · rw [le_substructureConnectivity_iff]
    intro F hF
    obtain ⟨hFcut, hFmem⟩ := (isSubstructureCut_iff _ _ _).1 hF
    by_contra! hlt
    have hFle : F.encard ≤ ((n - 1 : ℕ) : ℕ∞) := by
      have h1 : F.encard < (((n - 1) + 1 : ℕ) : ℕ∞) := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hlt
      exact Order.le_of_lt_add_one (by simpa using h1)
    have hverts_lt : (subgraphSetVerts F).encard < (bcdcGraph n).extraVertexConnectivity 1 := by
      rw [extraVertexConnectivity_bcdcGraph_one hn]
      have hbound : (subgraphSetVerts F).encard ≤ (2 : ℕ∞) * F.encard :=
        encard_subgraphSetVerts_le_mul fun T hTF ↦
          encard_verts_le_two_of_isContained_K11 (hFmem T hTF).2
      have hmul : (2 : ℕ∞) * F.encard ≤ (2 : ℕ∞) * ((n - 1 : ℕ) : ℕ∞) :=
        mul_le_mul_right hFle 2
      have hstrict : ((2 * (n - 1) : ℕ) : ℕ∞) < ((3 * n - 4 : ℕ) : ℕ∞) := by
        exact_mod_cast (by omega : 2 * (n - 1) < 3 * n - 4)
      exact (hbound.trans hmul).trans_lt (by simpa [Nat.cast_mul] using hstrict)
    obtain ⟨u, _, huN⟩ :=
      exists_neighborSet_subset_of_isSubgraphCut_of_lt_extraVertexConnectivity hFcut hverts_lt
    obtain ⟨L, R, hLcard, hRcard, hdisj, hunion, _, _, hLR⟩ :=
      exists_neighborSet_split_bcdcGraph (by omega) u
    let FL : Set (bcdcGraph n).Subgraph := {T ∈ F | (T.verts ∩ (L : Set (BCDCVertex n))).Nonempty}
    let FR : Set (bcdcGraph n).Subgraph := {T ∈ F | (T.verts ∩ (R : Set (BCDCVertex n))).Nonempty}
    have hdisjF : Disjoint FL FR := Set.disjoint_left.2 fun T hTL hTR ↦
      not_inter_both_of_connected_of_encard_le_two hdisj hLR
        (hFmem T hTL.1).1 (encard_verts_le_two_of_isContained_K11 (hFmem T hTL.1).2)
        ⟨hTL.2, hTR.2⟩
    have hcovL : (L : Set (BCDCVertex n)) ⊆ subgraphSetVerts FL := by
      intro x hxL
      have hxN : x ∈ (bcdcGraph n).neighborSet u := by
        rw [mem_neighborSet, ← mem_neighborFinset, ← hunion]; exact Finset.mem_union_left _ hxL
      obtain ⟨T, hTF, hxT⟩ := mem_subgraphSetVerts.1 (huN hxN)
      exact mem_subgraphSetVerts.2 ⟨T, ⟨hTF, ⟨x, hxT, hxL⟩⟩, hxT⟩
    have hcovR : (R : Set (BCDCVertex n)) ⊆ subgraphSetVerts FR := by
      intro x hxR
      have hxN : x ∈ (bcdcGraph n).neighborSet u := by
        rw [mem_neighborSet, ← mem_neighborFinset, ← hunion]; exact Finset.mem_union_right _ hxR
      obtain ⟨T, hTF, hxT⟩ := mem_subgraphSetVerts.1 (huN hxN)
      exact mem_subgraphSetVerts.2 ⟨T, ⟨hTF, ⟨x, hxT, hxR⟩⟩, hxT⟩
    have hLmul : ((n - 1 : ℕ) : ℕ∞) ≤ (2 : ℕ∞) * FL.encard := by
      rw [← hLcard, ← Set.encard_coe_eq_coe_finsetCard]
      exact encard_le_mul_encard_of_subset_subgraphSetVerts hcovL fun T hT ↦
        (Set.encard_le_encard Set.inter_subset_left).trans
          (encard_verts_le_two_of_isContained_K11 (hFmem T hT.1).2)
    have hRmul : ((n - 1 : ℕ) : ℕ∞) ≤ (2 : ℕ∞) * FR.encard := by
      rw [← hRcard, ← Set.encard_coe_eq_coe_finsetCard]
      exact encard_le_mul_encard_of_subset_subgraphSetVerts hcovR fun T hT ↦
        (Set.encard_le_encard Set.inter_subset_left).trans
          (encard_verts_le_two_of_isContained_K11 (hFmem T hT.1).2)
    obtain ⟨k, hk⟩ := hev
    have hceilL : (k : ℕ∞) ≤ FL.encard := by
      have := natCast_ceil_div_le_of_mul_ge (a := n - 1) (m := 2) (by decide) hLmul
      rwa [show (n - 1 + 2 - 1) / 2 = k by omega] at this
    have hceilR : (k : ℕ∞) ≤ FR.encard := by
      have := natCast_ceil_div_le_of_mul_ge (a := n - 1) (m := 2) (by decide) hRmul
      rwa [show (n - 1 + 2 - 1) / 2 = k by omega] at this
    have hsum : (n : ℕ∞) ≤ F.encard := calc
      (n : ℕ∞) = (k : ℕ∞) + (k : ℕ∞) := by exact_mod_cast hk
      _ ≤ FL.encard + FR.encard := add_le_add hceilL hceilR
      _ = (FL ∪ FR).encard := (Set.encard_union_eq hdisjF).symm
      _ ≤ F.encard := Set.encard_le_encard (Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1))
    exact hlt.not_ge hsum
  · refine le_substructureConnectivity_of_vertexConnectivity (m := 2)
      (fun _ _ hsub ↦ encard_verts_le_two_of_isContained_K11 hsub) fun k hk ↦ ?_
    rw [vertexConnectivity_bcdcGraph (by omega)]
    cases k with
    | top => exact (not_top_lt hk).elim
    | coe c =>
      have hc : c < n - 1 := by exact_mod_cast hk
      exact_mod_cast (by omega : 2 * c < 2 * n - 2)

private theorem upper_structureConnectivity_bcdcGraph_K11 {n : ℕ} (hn : 4 ≤ n) :
    (bcdcGraph n).structureConnectivity (starGraph (none : Option (Fin 1))) ≤
      if Even n then (n : ℕ∞) else ((n - 1 : ℕ) : ℕ∞) := by
  classical
  have hn1 : 1 ≤ n := by omega
  let m : ℕ := (n - 1) / 2
  let leftPair (j : Fin m) : (bcdcGraph n).Subgraph :=
    (bcdcGraph n).subgraphOfAdj
      (bcdcLeftVert_adj hn1 (i := ⟨2 * j.1, by omega⟩) (j := ⟨2 * j.1 + 1, by omega⟩)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega))
  let rightPair (j : Fin m) : (bcdcGraph n).Subgraph :=
    (bcdcGraph n).subgraphOfAdj
      (bcdcRightVert_adj hn1 (i := ⟨2 * j.1, by omega⟩) (j := ⟨2 * j.1 + 1, by omega⟩)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega))
  let FPairs : Set (bcdcGraph n).Subgraph := Set.range leftPair ∪ Set.range rightPair
  have hPairs_card : FPairs.encard ≤ ((2 * m : ℕ) : ℕ∞) := by
    have hrange : ∀ f : Fin m → (bcdcGraph n).Subgraph, (Set.range f).encard ≤ (m : ℕ∞) :=
      fun f ↦ by
        calc (Set.range f).encard ≤ (Set.univ : Set (Fin m)).encard := by
              rw [← Set.image_univ]; exact Set.encard_image_le _ _
          _ = (m : ℕ∞) := by simp
    calc FPairs.encard ≤ (Set.range leftPair).encard + (Set.range rightPair).encard :=
          Set.encard_union_le _ _
      _ ≤ (m : ℕ∞) + (m : ℕ∞) := add_le_add (hrange leftPair) (hrange rightPair)
      _ = ((2 * m : ℕ) : ℕ∞) := by rw [two_mul, Nat.cast_add]
  have hPairs_iso : ∀ T ∈ FPairs, Nonempty (T.coe ≃g starGraph (none : Option (Fin 1))) := by
    rintro T (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> exact ⟨edgeSubgraphIsoK11 _⟩
  have hPairs_wt : ∀ e ∈ subgraphSetVerts FPairs,
      ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2 := by
    intro e he; obtain ⟨T, hTF, heT⟩ := mem_subgraphSetVerts.1 he
    rcases hTF with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [leftPair, subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at heT
      rcases heT with rfl | rfl <;> exact ⟨baseV n, Sym2.mem_mk_left _ _, by simp⟩
    · simp only [rightPair, subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at heT
      rcases heT with rfl | rfl <;> exact ⟨baseW n hn1, Sym2.mem_mk_left _ _, by simp⟩
  have hPairs_noU : baseU n hn1 ∉ subgraphSetVerts FPairs := by
    intro hmem; obtain ⟨T, hTF, huT⟩ := mem_subgraphSetVerts.1 hmem
    rcases hTF with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [leftPair, subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at huT
      rcases huT with h | h <;> exact bcdcLeftVert_ne_baseU hn1 _ h.symm
    · simp only [rightPair, subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at huT
      rcases huT with h | h <;> exact bcdcRightVert_ne_baseU hn1 _ h.symm
  have hPairs_cov_lt : ∀ i : Fin (n - 1), i.1 < 2 * m →
      bcdcLeftVert hn1 i ∈ subgraphSetVerts FPairs ∧
        bcdcRightVert hn1 i ∈ subgraphSetVerts FPairs := by
    intro i hi
    let j : Fin m := ⟨i.1 / 2, by omega⟩
    have hpar : i.1 = 2 * j.1 ∨ i.1 = 2 * j.1 + 1 := by dsimp [j]; omega
    constructor
    · refine mem_subgraphSetVerts.2 ⟨leftPair j, Or.inl ⟨j, rfl⟩, ?_⟩
      simp only [leftPair, subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hpar with h | h
      · left; congr 1; exact Fin.ext h
      · right; congr 1; exact Fin.ext h
    · refine mem_subgraphSetVerts.2 ⟨rightPair j, Or.inr ⟨j, rfl⟩, ?_⟩
      simp only [rightPair, subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hpar with h | h
      · left; congr 1; exact Fin.ext h
      · right; congr 1; exact Fin.ext h
  split_ifs with hev
  · let tL : (bcdcGraph n).Subgraph :=
      (bcdcGraph n).subgraphOfAdj (bcdcLeftVert_last_adj_bcdcBridgeLast (by omega))
    let tR : (bcdcGraph n).Subgraph :=
      (bcdcGraph n).subgraphOfAdj (bcdcRightVert_last_adj_bcdcBridgeLast (by omega))
    let F : Set (bcdcGraph n).Subgraph := insert tL (insert tR FPairs)
    have hm_eq : 2 * m = n - 2 := by rcases hev with ⟨k, hk⟩; dsimp [m]; omega
    have hF_card : F.encard ≤ (n : ℕ∞) := calc
      F.encard ≤ (insert tR FPairs).encard + 1 := Set.encard_insert_le _ _
      _ ≤ (FPairs.encard + 1) + 1 := add_le_add (Set.encard_insert_le _ _) le_rfl
      _ ≤ (((2 * m : ℕ) : ℕ∞) + 1) + 1 :=
        add_le_add (add_le_add hPairs_card le_rfl) le_rfl
      _ = ((2 * m + 2 : ℕ) : ℕ∞) := by norm_cast
      _ = (n : ℕ∞) := by rw [show 2 * m + 2 = n by omega]
    have hF_noU : baseU n hn1 ∉ subgraphSetVerts F := by
      intro hmem
      simp only [F, subgraphSetVerts_insert, Set.mem_union, tL, tR, subgraphOfAdj_verts,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with (h | h) | (h | h) | h
      · exact bcdcLeftVert_ne_baseU hn1 _ h.symm
      · exact bcdcBridgeLast_ne_baseU (by omega) h.symm
      · exact bcdcRightVert_ne_baseU hn1 _ h.symm
      · exact bcdcBridgeLast_ne_baseU (by omega) h.symm
      · exact hPairs_noU h
    have hF_wt : ∀ e ∈ subgraphSetVerts F,
        ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2 := by
      intro e he
      simp only [F, subgraphSetVerts_insert, Set.mem_union, tL, tR, subgraphOfAdj_verts,
        Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with (rfl | rfl) | (rfl | rfl) | h
      · exact ⟨baseV n, Sym2.mem_mk_left _ _, by simp⟩
      · exact ⟨baseVNbr n ⟨n - 2, by omega⟩, Sym2.mem_mk_left _ _, by simp⟩
      · exact ⟨baseW n hn1, Sym2.mem_mk_left _ _, by simp⟩
      · exact ⟨baseVNbr n ⟨n - 2, by omega⟩, Sym2.mem_mk_left _ _, by simp⟩
      · exact hPairs_wt e h
    have hF_cov : (bcdcGraph n).neighborSet (baseU n hn1) ⊆ subgraphSetVerts F := by
      intro e he
      rcases (mem_neighborSet_baseU_iff hn1 e).1 he with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · by_cases hi : i.1 < 2 * m
        · exact subgraphSetVerts_mono (fun _ h ↦ Or.inr (Or.inr h)) (hPairs_cov_lt i hi).1
        · have hi_eq : i = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; have := i.2; omega)
          rw [hi_eq]; exact mem_subgraphSetVerts.2 ⟨tL, Or.inl rfl, by simp [tL]⟩
      · by_cases hi : i.1 < 2 * m
        · exact subgraphSetVerts_mono (fun _ h ↦ Or.inr (Or.inr h)) (hPairs_cov_lt i hi).2
        · have hi_eq : i = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; have := i.2; omega)
          rw [hi_eq]; exact mem_subgraphSetVerts.2 ⟨tR, Or.inr (Or.inl rfl), by simp [tR]⟩
    have htop := topEdge_notMem_of_weight_le_two hn hF_wt
    have hcut : (bcdcGraph n).IsStructureCut (starGraph (none : Option (Fin 1))) F :=
      (isStructureCut_iff _ _ _).2
        ⟨isSubgraphCut_of_neighborSet_subset_of_compl hF_noU hF_cov htop.1 htop.2, by
          rintro T (rfl | rfl | h)
          · exact ⟨edgeSubgraphIsoK11 _⟩
          · exact ⟨edgeSubgraphIsoK11 _⟩
          · exact hPairs_iso T h⟩
    exact (structureConnectivity_le_encard hcut).trans hF_card
  · have hm_eq : 2 * m = n - 1 := by
      have hodd : n % 2 = 1 := by by_contra h; exact hev ⟨n / 2, by omega⟩
      dsimp [m]; omega
    have hPairs_cov : (bcdcGraph n).neighborSet (baseU n hn1) ⊆ subgraphSetVerts FPairs := by
      intro e he
      rcases (mem_neighborSet_baseU_iff hn1 e).1 he with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact (hPairs_cov_lt i (by omega)).1
      · exact (hPairs_cov_lt i (by omega)).2
    have htop := topEdge_notMem_of_weight_le_two hn hPairs_wt
    have hcut : (bcdcGraph n).IsStructureCut (starGraph (none : Option (Fin 1))) FPairs :=
      (isStructureCut_iff _ _ _).2
        ⟨isSubgraphCut_of_neighborSet_subset_of_compl hPairs_noU hPairs_cov htop.1 htop.2,
          hPairs_iso⟩
    exact (structureConnectivity_le_encard hcut).trans (hm_eq ▸ hPairs_card)

/-- For `4 ≤ n`, the `K_{1,1}`-structure connectivity of $B_n$ equals `n` when `n` is even and
`n - 1` when `n` is odd. -/
theorem structureConnectivity_bcdcGraph_K11_eq {n : ℕ} (hn : 4 ≤ n) :
    (bcdcGraph n).structureConnectivity (starGraph (none : Option (Fin 1))) =
      if Even n then (n : ℕ∞) else ((n - 1 : ℕ) : ℕ∞) :=
  le_antisymm (upper_structureConnectivity_bcdcGraph_K11 hn)
    ((lower_substructureConnectivity_bcdcGraph_K11 hn).trans
      (substructureConnectivity_le_structureConnectivity (connected_starGraph _)))

/-- For `4 ≤ n`, the `K_{1,1}`-substructure connectivity of $B_n$ equals `n` when `n` is even and
`n - 1` when `n` is odd. -/
theorem substructureConnectivity_bcdcGraph_K11_eq {n : ℕ} (hn : 4 ≤ n) :
    (bcdcGraph n).substructureConnectivity (starGraph (none : Option (Fin 1))) =
      if Even n then (n : ℕ∞) else ((n - 1 : ℕ) : ℕ∞) :=
  le_antisymm
    ((substructureConnectivity_le_structureConnectivity (connected_starGraph _)).trans
      (upper_structureConnectivity_bcdcGraph_K11 hn))
    (lower_substructureConnectivity_bcdcGraph_K11 hn)

end Papers.arxiv_2212_13003
