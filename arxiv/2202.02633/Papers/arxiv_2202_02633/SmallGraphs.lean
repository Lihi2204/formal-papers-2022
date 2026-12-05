module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Scott Dahlgren, Zachary Gershkoff,
   Leslie Hogben, Sara Motlaghian, Derek Young, "Inverse eigenvalue and related problems for
   hollow matrices described by graphs", arXiv:2202.02633 (v1),
   https://arxiv.org/abs/2202.02633, DOI: https://doi.org/10.13001/ela.2022.6941. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import Papers.arxiv_2202_02633.CompleteBipartite
public import Papers.arxiv_2202_02633.NonnegHollow
public import Papers.arxiv_2202_02633.GeneralizedCycles
public import Papers.arxiv_2202_02633.Bipartite
public import Papers.arxiv_2202_02633.BasicResults

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Small Graphs of Order at Most Four

This module formalizes Section 4.2 (`Small graphs`) of `arXiv:2202.02633v1`
(`main.tex`, lines 843--940) on canonical `SimpleGraph` and `Matrix`
carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Graph isomorphisms**: `diamondGraphIsoCompleteSplit`
  (`SimpleGraph.diamondGraph ≃g (⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin 2))`),
  `pathGraphThreeIsoCompleteBipartite` ($P_3 \simeq K_{1,2}$), and
  `cycleGraphFourIsoCompleteBipartite` ($C_4 \simeq K_{2,2}$), using canonical
  `SimpleGraph.diamondGraph` (`PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection`) and
  `SimpleGraph.pawGraph` (`PaperLib.Combinatorics.SimpleGraph.CoTreeBridge`).
- **Observation 4.15 (`main.tex:850--870`)**: complete HIEP-$G$ solutions for $K_1$, $K_2$, and
  $P_3$.
- **Proposition 4.16 (`main.tex:872--879`)**: complete HIEP-$G$ solution for $K_3$.
- **Observation 4.17 (`main.tex:884--890`)**: complete HIEP-$G$ solutions for $K_{1,3}$, $C_4$,
  and $P_4$.
- **Remark 4.18 (`main.tex:893--900`)**: complete HIEP-$G$ solutions for the order-$4$
  disconnected graphs $4K_1$, $K_2 \sqcup 2K_1$, $P_3 \sqcup K_1$, and $K_3 \sqcup K_1$.
- **Proposition 4.19 (`\label{K4}`, `main.tex:903--909`)**:
  `hollowOrderedMultiplicityLists_top_fin_four` and `minHollowRank_top_fin_four`
  ($\mathrm{mr}_0(K_4) = 3$).
- **Proposition 4.20 (`\label{K4-e}`, `main.tex:913--926`)**:
  `hollowOrderedMultiplicityLists_diamondGraph` and `minHollowRank_diamondGraph`
  ($\mathrm{mr}_0(K_4 - e) = 3$).
- **Proposition 4.21 (`\label{paw}`, `main.tex:929--938`)**:
  `hollowOrderedMultiplicityLists_pawGraph`, `maxPosSemidefNullity_pawGraph`, and
  `minHollowRank_pawGraph` ($\mathrm{mr}_0(\mathrm{paw}) = 4$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.02633v1`), Section 4.2
(lines 843--940).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2202_02633

open Finset Matrix Polynomial SimpleGraph

/-! ### 1. Graph Isomorphisms for Order-3 and Order-4 Small Graphs -/

section SmallGraphDefs

/-- Graph isomorphism
`SimpleGraph.diamondGraph ≃g (⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin 2))`
identifying `{0, 3}` with the independent pair and `{1, 2}` with the adjacent pair. -/
def diamondGraphIsoCompleteSplit :
    SimpleGraph.diamondGraph ≃g (⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin 2)) where
  toEquiv :=
    { toFun := ![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1]
      invFun := Sum.elim ![0, 3] ![1, 2]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by rintro (i | i) <;> fin_cases i <;> rfl }
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [diamondGraph_adj, SimpleGraph.join_adj]

/-- Graph isomorphism `pathGraph 3 ≃g completeBipartiteGraph (Fin 1) (Fin 2)` sending the center
vertex `1` to `Sum.inl 0` and the endpoints `0, 2` to `Sum.inr 0, Sum.inr 1`. -/
def pathGraphThreeIsoCompleteBipartite :
    pathGraph 3 ≃g completeBipartiteGraph (Fin 1) (Fin 2) where
  toEquiv :=
    { toFun := ![Sum.inr 0, Sum.inl 0, Sum.inr 1]
      invFun := Sum.elim (fun _ ↦ 1) ![0, 2]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by rintro (i | i) <;> fin_cases i <;> rfl }
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [pathGraph_adj, completeBipartiteGraph_adj]

/-- Graph isomorphism `cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2)` sending `{0, 2}` to
the left part and `{1, 3}` to the right part. -/
def cycleGraphFourIsoCompleteBipartite :
    cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toEquiv :=
    { toFun := ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]
      invFun := Sum.elim ![0, 2] ![1, 3]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by rintro (i | i) <;> fin_cases i <;> rfl }
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp only [cycleGraph_adj, completeBipartiteGraph_adj] <;> decide

end SmallGraphDefs

/-! ### 2. Private Helpers for Spectra, Induced `P_3` Minors, and Order-4 Matchings -/

section PrivateHelpers

private lemma exists_mem_hollowSymmPattern_iso_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Multiset ℝ) :
    (∃ A ∈ hollowSymmPattern G ℝ, symmSpectrum A = S) ↔
      ∃ B ∈ hollowSymmPattern H ℝ, symmSpectrum B = S :=
  ⟨fun ⟨A, hA, hS⟩ ↦ ⟨A.reindex e e, (reindex_mem_hollowSymmPattern_iff ℝ e).mpr hA,
      by rw [symmSpectrum_reindex, hS]⟩,
   fun ⟨B, hB, hS⟩ ↦ ⟨B.reindex e.symm e.symm, (reindex_mem_hollowSymmPattern_iff ℝ e.symm).mpr hB,
      by rw [symmSpectrum_reindex, hS]⟩⟩

private lemma multiset_neg_symm_split {S : Multiset ℝ} (hS : S.map Neg.neg = S) :
    let Spos := S.filter (fun x : ℝ ↦ 0 < x)
    S.filter (· ≠ 0) = Spos + Spos.map Neg.neg ∧
      S = Spos + Spos.map Neg.neg + Multiset.replicate (S.count 0) 0 := by
  intro Spos
  let Sneg := S.filter (fun x : ℝ ↦ x < 0)
  have hneg_eq : Sneg = Spos.map Neg.neg := by
    ext x
    have hcnt : S.count (-x) = S.count x := by
      conv_lhs => rw [← hS]
      exact Multiset.count_map_eq_count' Neg.neg S neg_injective x
    have hmap : (Spos.map Neg.neg).count x = Spos.count (-x) := by
      simpa using Multiset.count_map_eq_count' Neg.neg Spos neg_injective (-x)
    rw [hmap]
    simp only [Spos, Sneg, Multiset.count_filter, hcnt]
    by_cases hx : x < 0
    · simp [hx, neg_pos.mpr hx]
    · simp [hx, show ¬ 0 < -x by linarith]
  refine ⟨?_, ?_⟩
  · ext x
    rw [← hneg_eq, Multiset.count_add, Multiset.count_filter, Multiset.count_filter,
      Multiset.count_filter]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [hx, hx.ne, not_lt_of_gt hx]
    · simp
    · simp [hx, hx.ne', not_lt_of_gt hx]
  · ext x
    rw [← hneg_eq, Multiset.count_add, Multiset.count_add, Multiset.count_filter,
      Multiset.count_filter, Multiset.count_replicate]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [hx, hx.ne.symm, not_lt_of_gt hx]
    · simp
    · simp [hx, hx.ne, not_lt_of_gt hx]

private lemma filter_ne_zero_three (a : ℝ) (ha : a ≠ 0) :
    ({-a, 0, a} : Multiset ℝ).filter (· ≠ 0) = {-a, a} := by
  rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons,
    Multiset.filter_cons, ite_eq_left_iff.mpr (fun h ↦ absurd (neg_ne_zero.mpr ha) h),
    Multiset.filter_cons, ite_eq_right_iff.mpr (fun h ↦ absurd rfl h),
    Multiset.filter_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]
  rfl

private lemma filter_ne_zero_four_zeros (a : ℝ) (ha : a ≠ 0) :
    ({-a, 0, 0, a} : Multiset ℝ).filter (· ≠ 0) = {-a, a} := by
  rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
    Multiset.filter_cons, ite_eq_left_iff.mpr (fun h ↦ absurd (neg_ne_zero.mpr ha) h),
    Multiset.filter_cons, ite_eq_right_iff.mpr (fun h ↦ absurd rfl h),
    Multiset.filter_cons, ite_eq_right_iff.mpr (fun h ↦ absurd rfl h),
    Multiset.filter_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]
  rfl

private lemma filter_ne_zero_four {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ({-b, -a, a, b} : Multiset ℝ).filter (· ≠ 0) = {-b, -a, a, b} :=
  Multiset.filter_eq_self.mpr fun x hx ↦ by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [ha, hb]

private lemma hollow_isSymm {V : Type*} {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) : A.IsSymm :=
  (mem_hollowSymmPattern_iff.mp hA).1.1

private lemma two_le_length_of_mem_hollowOrderedMultiplicityLists {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} (hne : G ≠ ⊥) {m : List ℕ}
    (hm : m ∈ hollowOrderedMultiplicityLists G) : 2 ≤ m.length := by
  obtain ⟨A, hA, rfl⟩ := mem_hollowOrderedMultiplicityLists_iff.mp hm
  rw [length_orderedMultiplicityList]
  have hpos := minHollowDistinctEigenvalues_pos G
  have hne1 : minHollowDistinctEigenvalues G ≠ 1 :=
    mt minHollowDistinctEigenvalues_eq_one_iff.mp hne
  exact (show 2 ≤ minHollowDistinctEigenvalues G by omega).trans
    (minHollowDistinctEigenvalues_le hA)

private lemma list_pos_sum_four {m : List ℕ} (hpos : ∀ k ∈ m, 0 < k) (hsum : m.sum = 4)
    (hlen : 2 ≤ m.length) :
    m = [3, 1] ∨ m = [2, 2] ∨ m = [1, 3] ∨ m = [2, 1, 1] ∨ m = [1, 2, 1] ∨
      m = [1, 1, 2] ∨ m = [1, 1, 1, 1] := by
  rcases m with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | e⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · have ha := hpos a (by simp); have hb := hpos b (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have hcases : (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨ (a = 1 ∧ b = 3) := by omega
    rcases hcases with ⟨ha3, hb1⟩ | ⟨ha2, hb2⟩ | ⟨ha1, hb3⟩
    · simp [ha3, hb1]
    · simp [ha2, hb2]
    · simp [ha1, hb3]
  · have ha := hpos a (by simp); have hb := hpos b (by simp); have hc := hpos c (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have hcases :
        (a = 2 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 2) := by
      omega
    rcases hcases with ⟨ha2, hb1, hc1⟩ | ⟨ha1, hb2, hc1⟩ | ⟨ha1, hb1, hc2⟩
    · simp [ha2, hb1, hc1]
    · simp [ha1, hb2, hc1]
    · simp [ha1, hb1, hc2]
  · have ha := hpos a (by simp); have hb := hpos b (by simp)
    have hc := hpos c (by simp); have hd := hpos d (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have hcases : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega
    rcases hcases with ⟨ha1, hb1, hc1, hd1⟩
    simp [ha1, hb1, hc1, hd1]
  · rename_i f
    have ha := hpos a (by simp); have hb := hpos b (by simp)
    have hc := hpos c (by simp); have hd := hpos d (by simp)
    have he := hpos e (by simp)
    simp only [List.sum_cons] at hsum
    omega

private lemma mem_hollowOrderedMultiplicityLists_fin_four_cases {G : SimpleGraph (Fin 4)}
    (hne : G ≠ ⊥) {m : List ℕ} (hm : m ∈ hollowOrderedMultiplicityLists G) :
    m = [3, 1] ∨ m = [2, 2] ∨ m = [1, 3] ∨ m = [2, 1, 1] ∨ m = [1, 2, 1] ∨
      m = [1, 1, 2] ∨ m = [1, 1, 1, 1] := by
  obtain ⟨A, hA, rfl⟩ := mem_hollowOrderedMultiplicityLists_iff.mp hm
  have hpos : ∀ k ∈ orderedMultiplicityList A, 0 < k :=
    fun k hk ↦ pos_of_mem_orderedMultiplicityList hk
  have hsum : (orderedMultiplicityList A).sum = 4 := by
    simpa using sum_orderedMultiplicityList (hollow_isSymm hA)
  have hlen : 2 ≤ (orderedMultiplicityList A).length :=
    two_le_length_of_mem_hollowOrderedMultiplicityLists hne hm
  exact list_pos_sum_four hpos hsum hlen

private lemma eigenvalueMultiplicity_le_card_sub_two_of_induced_path3 {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hGuv : G.Adj u v) (hGvw : G.Adj v w) (hGuw : ¬ G.Adj u w)
    {A : Matrix V V ℝ} (hA : A ∈ G.symmPattern ℝ) (μ : ℝ) :
    eigenvalueMultiplicity A μ ≤ Fintype.card V - 2 := by
  classical
  let M : Matrix (Fin 2) (Fin 2) ℝ := (A - μ • (1 : Matrix V V ℝ)).submatrix ![u, v] ![v, w]
  have huw0 : A u w = 0 := not_ne_iff.mp ((hA.2 u w huw).not.mpr hGuw)
  have huv_ne : A u v ≠ 0 := (hA.2 u v huv).mpr hGuv
  have hvw_ne : A v w ≠ 0 := (hA.2 v w hvw).mpr hGvw
  have hdet : M.det = A u v * A v w := by
    rw [Matrix.det_fin_two]
    dsimp only [M]
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Matrix.one_apply_ne huv, Matrix.one_apply_ne hvw, Matrix.one_apply_ne huw,
      Matrix.one_apply_eq, huw0]
    ring
  have hdet_ne : M.det ≠ 0 := hdet ▸ mul_ne_zero huv_ne hvw_ne
  have hM_rank : M.rank = 2 := by simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet_ne
  have hrank : 2 ≤ (A - μ • (1 : Matrix V V ℝ)).rank :=
    hM_rank ▸ Matrix.rank_submatrix_le (A - μ • (1 : Matrix V V ℝ)) ![u, v] ![v, w]
  rw [eigenvalueMultiplicity_eq_sub_rank hA.1 μ]
  omega

private lemma not_three_one_mem_of_induced_path3 {G : SimpleGraph (Fin 4)} {u v w : Fin 4}
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hGuv : G.Adj u v) (hGvw : G.Adj v w) (hGuw : ¬ G.Adj u w) :
    [3, 1] ∉ hollowOrderedMultiplicityLists G := by
  intro hmem
  obtain ⟨B, hB, homl⟩ := mem_hollowOrderedMultiplicityLists_iff.mp hmem
  have h3_in : 3 ∈ orderedMultiplicityList B := by rw [homl]; simp
  rw [orderedMultiplicityList_def, List.mem_map] at h3_in
  obtain ⟨μ, _, hμ⟩ := h3_in
  have hle := eigenvalueMultiplicity_le_card_sub_two_of_induced_path3
    huv hvw huw hGuv hGvw hGuw (hollowSymmPattern_subset_symmPattern _ ℝ hB) μ
  rw [Fintype.card_fin] at hle
  omega

private def pairSwapPerm : Equiv.Perm (Finset.univ : Finset (Fin 4)) where
  toFun x := ⟨![1, 0, 3, 2] x.1, Finset.mem_univ _⟩
  invFun x := ⟨![1, 0, 3, 2] x.1, Finset.mem_univ _⟩
  left_inv x := by rcases x with ⟨i, _⟩; fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨i, _⟩; fin_cases i <;> rfl

private lemma pairSwapPerm_val (x : (Finset.univ : Finset (Fin 4))) :
    (pairSwapPerm x).1 = ![1, 0, 3, 2] x.1 := rfl

private lemma all_one_mem_hollowOrderedMultiplicityLists_of_pair_edges
    {G : SimpleGraph (Fin 4)} (h01 : G.Adj 0 1) (h23 : G.Adj 2 3) :
    [1, 1, 1, 1] ∈ hollowOrderedMultiplicityLists G := by
  have hσ : ∀ x : (Finset.univ : Finset (Fin 4)), G.Adj x.1 (pairSwapPerm x).1 := by
    rintro ⟨i, _⟩
    fin_cases i
    · exact h01
    · exact h01.symm
    · exact h23
    · exact h23.symm
  let C : G.Subgraph := subgraphOfPerm G Finset.univ pairSwapPerm hσ
  have hgc : IsGeneralizedCycle G C := isGeneralizedCycle_subgraphOfPerm hσ
  have hord : generalizedCycleOrder C = 4 := by
    rw [generalizedCycleOrder_def, subgraphOfPerm_verts]; simp
  have hle : Fintype.card (Fin 4) - 1 ≤ maxHollowRank G := by
    rw [Fintype.card_fin, maxHollowRank_eq_maxGeneralizedCycleOrder]
    have h4 := generalizedCycleOrder_le_maxGeneralizedCycleOrder hgc
    rw [hord] at h4
    exact Nat.le_trans (by decide) h4
  obtain ⟨A, hA, homl⟩ := exists_hollowSymmPattern_all_one_of_card_sub_one_le_maxHollowRank hle
  rw [Fintype.card_fin] at homl
  exact mem_hollowOrderedMultiplicityLists_iff.mpr ⟨A, hA, homl⟩

end PrivateHelpers

/-! ### 3. Observation 4.15: Graphs of Order at Most 3 ($K_1, K_2, P_3$) -/

section Observation415

/-- **Observation 4.15 ($K_1$, part 1)**: Every matrix in
`hollowSymmPattern (⊤ : SimpleGraph (Fin 1)) ℝ` has spectrum `{0}`. -/
theorem symmSpectrum_of_mem_hollowSymmPattern_top_fin_one
    {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : A ∈ hollowSymmPattern (⊤ : SimpleGraph (Fin 1)) ℝ) :
    symmSpectrum A = {0} := by
  have hbot : (⊤ : SimpleGraph (Fin 1)) = ⊥ := Subsingleton.elim _ _
  rw [hbot, mem_hollowSymmPattern_bot_iff] at hA
  rw [hA, symmSpectrum_zero, Fintype.card_fin, Multiset.replicate_one]

/-- **Observation 4.15 ($K_1$, equivalence)**: A multiset `S` is the spectrum of some matrix in
`hollowSymmPattern (⊤ : SimpleGraph (Fin 1)) ℝ` if and only if `S = {0}`. -/
theorem exists_mem_hollowSymmPattern_top_fin_one_symmSpectrum_eq_iff {S : Multiset ℝ} :
    (∃ A ∈ hollowSymmPattern (⊤ : SimpleGraph (Fin 1)) ℝ, symmSpectrum A = S) ↔ S = {0} := by
  refine ⟨fun ⟨A, hA, hS⟩ ↦ hS ▸ symmSpectrum_of_mem_hollowSymmPattern_top_fin_one hA, ?_⟩
  rintro rfl
  have hbot : (⊤ : SimpleGraph (Fin 1)) = ⊥ := Subsingleton.elim _ _
  refine ⟨0, ?_, by rw [symmSpectrum_zero, Fintype.card_fin, Multiset.replicate_one]⟩
  rw [hbot, mem_hollowSymmPattern_bot_iff]

/-- **Observation 4.15 ($K_2$, part 1)**: Every matrix
`A ∈ hollowSymmPattern (⊤ : SimpleGraph (Fin 2)) ℝ` has spectrum `{-lam, lam}` for some
`lam ≠ 0`. -/
theorem symmSpectrum_of_mem_hollowSymmPattern_top_fin_two
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A ∈ hollowSymmPattern (⊤ : SimpleGraph (Fin 2)) ℝ) :
    ∃ lam : ℝ, lam ≠ 0 ∧ symmSpectrum A = {-lam, lam} := by
  obtain ⟨hSym, hHol, hOff⟩ := (mem_hollowSymmPattern_top_iff ℝ).mp hA
  have hHol' := isHollow_iff.mp hHol
  let lam : ℝ := A 0 1
  have hlam : lam ≠ 0 := hOff 0 1 (by decide)
  have hA_eq : A = !![0, lam; lam, 0] := by
    ext i j; fin_cases i <;> fin_cases j
    · exact hHol' 0
    · rfl
    · dsimp; exact (hSym.apply 1 0).symm
    · exact hHol' 1
  have hcp : A.charpoly = (X - C (-lam)) * (X - C lam) := by
    rw [hA_eq, Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_zero, sub_zero, map_neg]
    ring
  refine ⟨lam, hlam, ?_⟩
  rw [symmSpectrum_eq_charpoly_roots, hcp,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

/-- **Observation 4.15 ($K_2$, equivalence)**: A multiset `S` is the spectrum of some matrix in
`hollowSymmPattern (⊤ : SimpleGraph (Fin 2)) ℝ` if and only if `S = {-lam, lam}` for some
`lam ≠ 0`. -/
theorem exists_mem_hollowSymmPattern_top_fin_two_symmSpectrum_eq_iff {S : Multiset ℝ} :
    (∃ A ∈ hollowSymmPattern (⊤ : SimpleGraph (Fin 2)) ℝ, symmSpectrum A = S) ↔
      ∃ lam : ℝ, lam ≠ 0 ∧ S = {-lam, lam} := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact symmSpectrum_of_mem_hollowSymmPattern_top_fin_two hA
  · rintro ⟨lam, hlam, rfl⟩
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, lam; lam, 0]
    have hA : A ∈ hollowSymmPattern (⊤ : SimpleGraph (Fin 2)) ℝ := by
      rw [mem_hollowSymmPattern_top_iff, isHollow_iff]
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A],
        fun i ↦ by fin_cases i <;> simp [A],
        fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hlam⟩
    have hcp : A.charpoly = (X - C (-lam)) * (X - C lam) := by
      rw [Matrix.charpoly, Matrix.det_fin_two]
      simp only [A, Matrix.charmatrix_apply_eq,
        Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
        Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        map_zero, sub_zero, map_neg]
      ring
    refine ⟨A, hA, ?_⟩
    rw [symmSpectrum_eq_charpoly_roots, hcp,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl

/-- **Observation 4.15 ($P_3$, equivalence)**: Since
`pathGraph 3 ≃g completeBipartiteGraph (Fin 1) (Fin 2)`, a multiset `S` is the spectrum of some
matrix in `hollowSymmPattern (pathGraph 3) ℝ` if and only if `S = {-lam, 0, lam}` for some
`lam ≠ 0`. -/
theorem exists_mem_hollowSymmPattern_pathGraph_three_symmSpectrum_eq_iff {S : Multiset ℝ} :
    (∃ A ∈ hollowSymmPattern (pathGraph 3) ℝ, symmSpectrum A = S) ↔
      ∃ lam : ℝ, lam ≠ 0 ∧ S = {-lam, 0, lam} := by
  rw [exists_mem_hollowSymmPattern_iso_iff pathGraphThreeIsoCompleteBipartite]
  constructor
  · rintro ⟨B, hB, rfl⟩
    have hcard : (symmSpectrum B).card = 1 + 2 := by
      simpa using card_symmSpectrum (hollow_isSymm hB)
    obtain ⟨hsym, hlo, hhi⟩ :=
      (exists_mem_hollowSymmPattern_completeBipartiteGraph_symmSpectrum_eq_iff
        le_rfl (by norm_num) hcard).mp ⟨B, hB, rfl⟩
    obtain ⟨hfilt, hdecomp⟩ := multiset_neg_symm_split hsym
    set Spos := (symmSpectrum B).filter (fun x : ℝ ↦ 0 < x)
    have h2 : 2 * Spos.card = ((symmSpectrum B).filter (· ≠ 0)).card := by
      rw [hfilt, Multiset.card_add, Multiset.card_map, two_mul]
    have hpos_card : Spos.card = 1 := by omega
    obtain ⟨lam, hlam_eq⟩ := Multiset.card_eq_one.mp hpos_card
    have hlam_pos : 0 < lam := by
      have hm : lam ∈ Spos := by rw [hlam_eq]; simp
      exact (Multiset.mem_filter.mp hm).2
    have hz_card : (symmSpectrum B).count 0 = 1 := by
      have hc := congrArg Multiset.card hdecomp
      rw [hcard, hlam_eq, Multiset.map_singleton, Multiset.card_add, Multiset.card_add,
        Multiset.card_singleton, Multiset.card_singleton, Multiset.card_replicate] at hc
      omega
    refine ⟨lam, hlam_pos.ne', ?_⟩
    conv_lhs => rw [hdecomp, hlam_eq, hz_card]
    simp only [Multiset.map_singleton, Multiset.replicate_one, Multiset.insert_eq_cons,
      ← Multiset.singleton_add]
    ac_rfl
  · rintro ⟨lam, hlam, rfl⟩
    have hcard : ({-lam, 0, lam} : Multiset ℝ).card = 1 + 2 := by simp
    refine (exists_mem_hollowSymmPattern_completeBipartiteGraph_symmSpectrum_eq_iff
      le_rfl (by norm_num) hcard).mpr ⟨?_, ?_, ?_⟩
    · simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.map_add,
        Multiset.map_singleton, neg_neg, neg_zero]
      ac_rfl
    · rw [filter_ne_zero_three lam hlam]; simp
    · rw [filter_ne_zero_three lam hlam]; simp

/-- **Observation 4.15 ($P_3$, part 1)**: Every matrix `A ∈ hollowSymmPattern (pathGraph 3) ℝ`
has spectrum `{-lam, 0, lam}` for some `lam ≠ 0`. -/
theorem symmSpectrum_of_mem_hollowSymmPattern_pathGraph_three
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ hollowSymmPattern (pathGraph 3) ℝ) :
    ∃ lam : ℝ, lam ≠ 0 ∧ symmSpectrum A = {-lam, 0, lam} :=
  exists_mem_hollowSymmPattern_pathGraph_three_symmSpectrum_eq_iff.mp ⟨A, hA, rfl⟩

end Observation415

/-! ### 4. Proposition 4.16: Complete Graph $K_3$ -/

section Proposition416

/-- **Proposition 4.16 ($K_3$, realization)**: For any real numbers `lam₁ < lam₂ < 0`, each of
`{lam₁, lam₁, -2 * lam₁}`, `{2 * lam₁, -lam₁, -lam₁}`, `{lam₁, lam₂, -lam₁ - lam₂}`, and
`{lam₁ + lam₂, -lam₂, -lam₁}` is realized by some matrix in
`hollowSymmPattern (⊤ : SimpleGraph (Fin 3)) ℝ`. -/
theorem exists_mem_hollowSymmPattern_top_fin_three_of_lt {lam₁ lam₂ : ℝ} (h12 : lam₁ < lam₂)
    (h20 : lam₂ < 0) :
    (∃ A ∈ hollowSymmPattern (⊤ : SimpleGraph (Fin 3)) ℝ,
        symmSpectrum A = {lam₁, lam₁, -2 * lam₁}) ∧
      (∃ A ∈ hollowSymmPattern (⊤ : SimpleGraph (Fin 3)) ℝ,
        symmSpectrum A = {2 * lam₁, -lam₁, -lam₁}) ∧
      (∃ A ∈ hollowSymmPattern (⊤ : SimpleGraph (Fin 3)) ℝ,
        symmSpectrum A = {lam₁, lam₂, -lam₁ - lam₂}) ∧
      (∃ A ∈ hollowSymmPattern (⊤ : SimpleGraph (Fin 3)) ℝ,
        symmSpectrum A = {lam₁ + lam₂, -lam₂, -lam₁}) := by
  have h10 : lam₁ < 0 := h12.trans h20
  let v₁ : Fin 3 → ℝ := ![lam₁, lam₁, -2 * lam₁]
  have hv₁_mono : Monotone v₁ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [v₁] <;>
      first | exact absurd hij (by decide) | exact le_rfl | linarith
  have hv₁_neg : ∀ i : Fin 3, i.1 < 3 - 1 → v₁ i < 0 := fun i hi ↦ by
    fin_cases i <;> simp [v₁] at hi ⊢ <;> linarith
  obtain ⟨A₁, hA₁, _, _, hspec₁⟩ := jm12_completeGraph (n := 3) (by norm_num) v₁ hv₁_mono
    hv₁_neg (by simp [v₁]; linarith) (by simp [v₁, Fin.sum_univ_three]; ring)
  have hspec₁' : symmSpectrum A₁ = {lam₁, lam₁, -2 * lam₁} := by
    rw [hspec₁, Fin.univ_val_map, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    rfl
  let v₂ : Fin 3 → ℝ := ![lam₁, lam₂, -lam₁ - lam₂]
  have hv₂_mono : Monotone v₂ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [v₂] <;>
      first | exact absurd hij (by decide) | exact le_rfl | linarith
  have hv₂_neg : ∀ i : Fin 3, i.1 < 3 - 1 → v₂ i < 0 := fun i hi ↦ by
    fin_cases i <;> simp [v₂] at hi ⊢ <;> linarith
  obtain ⟨A₂, hA₂, _, _, hspec₂⟩ := jm12_completeGraph (n := 3) (by norm_num) v₂ hv₂_mono
    hv₂_neg (by simp [v₂]; linarith) (by simp [v₂, Fin.sum_univ_three])
  have hspec₂' : symmSpectrum A₂ = {lam₁, lam₂, -lam₁ - lam₂} := by
    rw [hspec₂, Fin.univ_val_map, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    rfl
  refine ⟨⟨A₁, hA₁, hspec₁'⟩, ⟨-A₁, neg_mem_hollowSymmPattern _ ℝ hA₁, ?_⟩,
    ⟨A₂, hA₂, hspec₂'⟩, ⟨-A₂, neg_mem_hollowSymmPattern _ ℝ hA₂, ?_⟩⟩
  · rw [symmSpectrum_neg (hollow_isSymm hA₁), hspec₁']
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.map_add,
      Multiset.map_singleton]
    rw [show (-(-2 * lam₁) : ℝ) = 2 * lam₁ by ring]
    ac_rfl
  · rw [symmSpectrum_neg (hollow_isSymm hA₂), hspec₂']
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.map_add,
      Multiset.map_singleton]
    rw [show (-(-lam₁ - lam₂) : ℝ) = lam₁ + lam₂ by ring]
    ac_rfl

/-- **Proposition 4.16 ($K_3$, classification)**: For every matrix
`A ∈ hollowSymmPattern (⊤ : SimpleGraph (Fin 3)) ℝ`, `symmSpectrum A` has one of the four forms
`{lam₁, lam₁, -2 * lam₁}`, `{2 * lam₁, -lam₁, -lam₁}`, `{lam₁, lam₂, -lam₁ - lam₂}`, or
`{lam₁ + lam₂, -lam₂, -lam₁}` for some `lam₁ < lam₂ < 0`. -/
theorem symmSpectrum_of_mem_hollowSymmPattern_top_fin_three
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ hollowSymmPattern (⊤ : SimpleGraph (Fin 3)) ℝ) :
    ∃ lam₁ lam₂ : ℝ, lam₁ < lam₂ ∧ lam₂ < 0 ∧
      (symmSpectrum A = {lam₁, lam₁, -2 * lam₁} ∨
        symmSpectrum A = {2 * lam₁, -lam₁, -lam₁} ∨
        symmSpectrum A = {lam₁, lam₂, -lam₁ - lam₂} ∨
        symmSpectrum A = {lam₁ + lam₂, -lam₂, -lam₁}) := by
  have hSym := hollow_isSymm hA
  have hHol := (mem_hollowSymmPattern_iff.mp hA).2
  have hHerm := isHermitian_of_isSymm hSym
  have hrank_le : A.rank ≤ 3 := A.rank_le_card_width
  have hrank_ge : 3 ≤ A.rank := three_le_rank_of_mem_hollowSymmPattern_top (n := 3) le_rfl hA
  have h0_not : (0 : ℝ) ∉ symmSpectrum A := by
    rw [← eigenvalueMultiplicity_eq_zero_iff, eigenvalueMultiplicity_zero hSym, Fintype.card_fin]
    omega
  let eigs : Fin 3 → ℝ := fun i ↦ hHerm.eigenvaluesInc (finCongr (Fintype.card_fin 3).symm i)
  have hspec : symmSpectrum A = {eigs 0, eigs 1, eigs 2} := by
    let c := finCongr (Fintype.card_fin 3).symm
    have hperm : Finset.univ.val.map c =
        (Finset.univ : Finset (Fin (Fintype.card (Fin 3)))).val :=
      congrArg Finset.val (Finset.map_univ_equiv c)
    rw [symmSpectrum_eq_map_eigenvaluesInc hSym, ← hperm, Multiset.map_map]
    change Finset.univ.val.map eigs = {eigs 0, eigs 1, eigs 2}
    rw [Fin.univ_val_map, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    rfl
  have hsum : eigs 0 + eigs 1 + eigs 2 = 0 := by
    have hs := sum_symmSpectrum_eq_zero_of_isHollow hSym hHol
    rw [hspec] at hs
    simpa [add_assoc] using hs
  have h01 : eigs 0 ≤ eigs 1 := hHerm.eigenvaluesInc_mono (by decide)
  have h12 : eigs 1 ≤ eigs 2 := hHerm.eigenvaluesInc_mono (by decide)
  have hne0 : eigs 0 ≠ 0 := fun h ↦ h0_not (by rw [hspec, ← h]; simp)
  have hne1 : eigs 1 ≠ 0 := fun h ↦ h0_not (by rw [hspec, ← h]; simp)
  have hne2 : eigs 2 ≠ 0 := fun h ↦ h0_not (by rw [hspec, ← h]; simp)
  rcases lt_or_gt_of_ne hne1 with h1neg | h1pos
  · rcases eq_or_lt_of_le h01 with h0eq1 | h0lt1
    · refine ⟨eigs 0, eigs 0 / 2, by linarith, by linarith, Or.inl ?_⟩
      rw [hspec, h0eq1, show eigs 2 = -2 * eigs 1 by linarith]
    · refine ⟨eigs 0, eigs 1, h0lt1, h1neg, Or.inr (Or.inr (Or.inl ?_))⟩
      rw [hspec, show eigs 2 = -eigs 0 - eigs 1 by linarith]
  · rcases eq_or_lt_of_le h12 with h1eq2 | h1lt2
    · refine ⟨-eigs 1, -eigs 1 / 2, by linarith, by linarith, Or.inr (Or.inl ?_)⟩
      rw [hspec, ← h1eq2, show eigs 0 = 2 * (-eigs 1) by linarith, neg_neg]
    · refine ⟨-eigs 2, -eigs 1, by linarith, by linarith, Or.inr (Or.inr (Or.inr ?_))⟩
      rw [hspec, neg_neg, neg_neg, show eigs 0 = -eigs 2 + -eigs 1 by linarith]

/-- **Proposition 4.16 ($K_3$, equivalence)**: Characterization of all realizable spectra in
`hollowSymmPattern (⊤ : SimpleGraph (Fin 3)) ℝ`. -/
theorem exists_mem_hollowSymmPattern_top_fin_three_symmSpectrum_eq_iff {S : Multiset ℝ} :
    (∃ A ∈ hollowSymmPattern (⊤ : SimpleGraph (Fin 3)) ℝ, symmSpectrum A = S) ↔
      ∃ lam₁ lam₂ : ℝ, lam₁ < lam₂ ∧ lam₂ < 0 ∧
        (S = {lam₁, lam₁, -2 * lam₁} ∨ S = {2 * lam₁, -lam₁, -lam₁} ∨
          S = {lam₁, lam₂, -lam₁ - lam₂} ∨ S = {lam₁ + lam₂, -lam₂, -lam₁}) := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact symmSpectrum_of_mem_hollowSymmPattern_top_fin_three hA
  · rintro ⟨lam₁, lam₂, h12, h20, hS⟩
    obtain ⟨c₁, c₂, c₃, c₄⟩ := exists_mem_hollowSymmPattern_top_fin_three_of_lt h12 h20
    rcases hS with rfl | rfl | rfl | rfl <;> assumption

end Proposition416

/-! ### 5. Observation 4.17: Connected Order-4 Graphs $K_{1,3}, C_4, P_4$ -/

section Observation417

/-- **Observation 4.17 ($K_{1,3}$)**: A multiset `S` is the spectrum of some matrix in
`hollowSymmPattern (completeBipartiteGraph (Fin 1) (Fin 3)) ℝ` if and only if
`S = {-lam₁, 0, 0, lam₁}` for some `lam₁ ≠ 0`. -/
theorem exists_mem_hollowSymmPattern_star_three_symmSpectrum_eq_iff {S : Multiset ℝ} :
    (∃ A ∈ hollowSymmPattern (completeBipartiteGraph (Fin 1) (Fin 3)) ℝ, symmSpectrum A = S) ↔
      ∃ lam₁ : ℝ, lam₁ ≠ 0 ∧ S = {-lam₁, 0, 0, lam₁} := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    have hcard : (symmSpectrum A).card = 1 + 3 := by
      simpa using card_symmSpectrum (hollow_isSymm hA)
    obtain ⟨hsym, hlo, hhi⟩ :=
      (exists_mem_hollowSymmPattern_completeBipartiteGraph_symmSpectrum_eq_iff
        le_rfl (by norm_num) hcard).mp ⟨A, hA, rfl⟩
    obtain ⟨hfilt, hdecomp⟩ := multiset_neg_symm_split hsym
    set Spos := (symmSpectrum A).filter (fun x : ℝ ↦ 0 < x)
    have h2 : 2 * Spos.card = ((symmSpectrum A).filter (· ≠ 0)).card := by
      rw [hfilt, Multiset.card_add, Multiset.card_map, two_mul]
    have hpos_card : Spos.card = 1 := by omega
    obtain ⟨lam₁, hlam₁_eq⟩ := Multiset.card_eq_one.mp hpos_card
    have hlam₁_pos : 0 < lam₁ := by
      have hm : lam₁ ∈ Spos := by rw [hlam₁_eq]; simp
      exact (Multiset.mem_filter.mp hm).2
    have hz_card : (symmSpectrum A).count 0 = 2 := by
      have hc := congrArg Multiset.card hdecomp
      rw [hcard, hlam₁_eq, Multiset.map_singleton, Multiset.card_add, Multiset.card_add,
        Multiset.card_singleton, Multiset.card_singleton, Multiset.card_replicate] at hc
      omega
    refine ⟨lam₁, hlam₁_pos.ne', ?_⟩
    conv_lhs => rw [hdecomp, hlam₁_eq, hz_card]
    simp only [Multiset.map_singleton, Multiset.replicate_succ, Multiset.replicate_zero,
      Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.add_zero]
    ac_rfl
  · rintro ⟨lam₁, hlam₁, rfl⟩
    have hcard : ({-lam₁, 0, 0, lam₁} : Multiset ℝ).card = 1 + 3 := by simp
    refine (exists_mem_hollowSymmPattern_completeBipartiteGraph_symmSpectrum_eq_iff
      le_rfl (by norm_num) hcard).mpr ⟨?_, ?_, ?_⟩
    · simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.map_add,
        Multiset.map_singleton, neg_neg, neg_zero]
      ac_rfl
    · rw [filter_ne_zero_four_zeros lam₁ hlam₁]; simp
    · rw [filter_ne_zero_four_zeros lam₁ hlam₁]; simp

/-- **Observation 4.17 ($C_4$)**: Since `cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2)`, a
multiset `S` is the spectrum of some matrix in `hollowSymmPattern (cycleGraph 4) ℝ` if and only if
`S = {-lam₁, 0, 0, lam₁}` (`lam₁ ≠ 0`) or `S = {-lam₂, -lam₁, lam₁, lam₂}` (`lam₁, lam₂ ≠ 0`). -/
theorem exists_mem_hollowSymmPattern_cycleGraph_four_symmSpectrum_eq_iff {S : Multiset ℝ} :
    (∃ A ∈ hollowSymmPattern (cycleGraph 4) ℝ, symmSpectrum A = S) ↔
      (∃ lam₁ : ℝ, lam₁ ≠ 0 ∧ S = {-lam₁, 0, 0, lam₁}) ∨
        (∃ lam₁ lam₂ : ℝ, lam₁ ≠ 0 ∧ lam₂ ≠ 0 ∧ S = {-lam₂, -lam₁, lam₁, lam₂}) := by
  rw [exists_mem_hollowSymmPattern_iso_iff cycleGraphFourIsoCompleteBipartite]
  constructor
  · rintro ⟨B, hB, rfl⟩
    have hcard : (symmSpectrum B).card = 2 + 2 := by
      simpa using card_symmSpectrum (hollow_isSymm hB)
    obtain ⟨hsym, hlo, hhi⟩ :=
      (exists_mem_hollowSymmPattern_completeBipartiteGraph_symmSpectrum_eq_iff
        (by norm_num) le_rfl hcard).mp ⟨B, hB, rfl⟩
    obtain ⟨hfilt, hdecomp⟩ := multiset_neg_symm_split hsym
    set Spos := (symmSpectrum B).filter (fun x : ℝ ↦ 0 < x)
    have h2 : 2 * Spos.card = ((symmSpectrum B).filter (· ≠ 0)).card := by
      rw [hfilt, Multiset.card_add, Multiset.card_map, two_mul]
    rcases (by omega : Spos.card = 1 ∨ Spos.card = 2) with h1 | h2c
    · left
      obtain ⟨lam₁, hlam₁_eq⟩ := Multiset.card_eq_one.mp h1
      have hlam₁_pos : 0 < lam₁ := by
        have hm : lam₁ ∈ Spos := by rw [hlam₁_eq]; simp
        exact (Multiset.mem_filter.mp hm).2
      have hz_card : (symmSpectrum B).count 0 = 2 := by
        have hc := congrArg Multiset.card hdecomp
        rw [hcard, hlam₁_eq, Multiset.map_singleton, Multiset.card_add, Multiset.card_add,
          Multiset.card_singleton, Multiset.card_singleton, Multiset.card_replicate] at hc
        omega
      refine ⟨lam₁, hlam₁_pos.ne', ?_⟩
      conv_lhs => rw [hdecomp, hlam₁_eq, hz_card]
      simp only [Multiset.map_singleton, Multiset.replicate_succ, Multiset.replicate_zero,
        Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.add_zero]
      ac_rfl
    · right
      obtain ⟨lam₁, lam₂, hlam_eq⟩ := Multiset.card_eq_two.mp h2c
      have hlam₁_pos : 0 < lam₁ := by
        have hm : lam₁ ∈ Spos := by rw [hlam_eq]; simp
        exact (Multiset.mem_filter.mp hm).2
      have hlam₂_pos : 0 < lam₂ := by
        have hm : lam₂ ∈ Spos := by rw [hlam_eq]; simp
        exact (Multiset.mem_filter.mp hm).2
      have hz_card : (symmSpectrum B).count 0 = 0 := by
        have hc := congrArg Multiset.card hdecomp
        rw [hcard, hlam_eq, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          Multiset.card_add, Multiset.card_add, Multiset.card_cons, Multiset.card_singleton,
          Multiset.card_cons, Multiset.card_singleton, Multiset.card_replicate] at hc
        omega
      refine ⟨lam₁, lam₂, hlam₁_pos.ne', hlam₂_pos.ne', ?_⟩
      conv_lhs => rw [hdecomp, hlam_eq, hz_card]
      simp only [Multiset.insert_eq_cons, Multiset.replicate_zero, ← Multiset.singleton_add,
        Multiset.add_zero, Multiset.map_add, Multiset.map_singleton]
      ac_rfl
  · rintro (⟨lam₁, hlam₁, rfl⟩ | ⟨lam₁, lam₂, hlam₁, hlam₂, rfl⟩)
    · have hcard : ({-lam₁, 0, 0, lam₁} : Multiset ℝ).card = 2 + 2 := by simp
      refine (exists_mem_hollowSymmPattern_completeBipartiteGraph_symmSpectrum_eq_iff
        (by norm_num) le_rfl hcard).mpr ⟨?_,
        by rw [filter_ne_zero_four_zeros lam₁ hlam₁]; simp,
        by rw [filter_ne_zero_four_zeros lam₁ hlam₁]; simp⟩
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.map_add,
        Multiset.map_singleton, neg_neg, neg_zero]
      ac_rfl
    · have hcard : ({-lam₂, -lam₁, lam₁, lam₂} : Multiset ℝ).card = 2 + 2 := by simp
      refine (exists_mem_hollowSymmPattern_completeBipartiteGraph_symmSpectrum_eq_iff
        (by norm_num) le_rfl hcard).mpr ⟨?_,
        by rw [filter_ne_zero_four hlam₁ hlam₂]; simp,
        by rw [filter_ne_zero_four hlam₁ hlam₂]; simp⟩
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.map_add,
        Multiset.map_singleton, neg_neg]
      ac_rfl

private lemma charpoly_path4 (a b c : ℝ) :
    (!![0, a, 0, 0; a, 0, b, 0; 0, b, 0, c; 0, 0, c, 0] : Matrix (Fin 4) (Fin 4) ℝ).charpoly =
      X ^ 4 - C (a ^ 2 + b ^ 2 + c ^ 2) * X ^ 2 + C (a ^ 2 * c ^ 2) := by
  let A4 : Matrix (Fin 4) (Fin 4) ℝ := !![0, a, 0, 0; a, 0, b, 0; 0, b, 0, c; 0, 0, c, 0]
  let M : Matrix (Fin 4) (Fin 4) ℝ[X] := A4.charmatrix
  let M₀ : Matrix (Fin 3) (Fin 3) ℝ[X] := !![X, -C b, 0; -C b, X, -C c; 0, -C c, X]
  let M₁ : Matrix (Fin 3) (Fin 3) ℝ[X] := !![-C a, -C b, 0; 0, X, -C c; 0, -C c, X]
  have hM0 : M.submatrix Fin.succ (Fin.succAbove 0) = M₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, A4, M₀]
  have hM1 : M.submatrix Fin.succ (Fin.succAbove 1) = M₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, A4, M₁, Fin.succAbove]
  have hM00 : M 0 0 = X := by simp [M, A4]
  have hM01 : M 0 1 = -C a := by simp [M, A4]
  have hM02 : M 0 2 = 0 := by simp [M, A4]
  have hM03 : M 0 3 = 0 := by simp [M, A4]
  change M.det = _
  rw [Matrix.det_succ_row_zero (n := 3) M, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, Fin.val_two,
    show (-1 : ℝ[X]) ^ (2 : ℕ) = 1 by norm_num, show (3 : Fin 4).1 = 3 from rfl,
    hM00, hM01, hM02, hM03, hM0, hM1,
    zero_mul, add_zero, sub_eq_add_neg, neg_neg, Matrix.det_fin_three]
  simp only [M₀, M₁, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_add, map_mul, map_pow]
  ring

private lemma symmSpectrum_path4_of_charpoly {A : Matrix (Fin 4) (Fin 4) ℝ}
    {s₁ s₂ : ℝ} (hcp : A.charpoly = X ^ 4 - C (s₁ ^ 2 + s₂ ^ 2) * X ^ 2 + C (s₁ ^ 2 * s₂ ^ 2)) :
    symmSpectrum A = {-s₂, -s₁, s₁, s₂} := by
  have hfac : A.charpoly = (X - C (-s₂)) * (X - C (-s₁)) * (X - C s₁) * (X - C s₂) := by
    rw [hcp]
    simp only [map_add, map_mul, map_pow, map_neg]
    ring
  rw [symmSpectrum_eq_charpoly_roots, hfac,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)) (Polynomial.X_sub_C_ne_zero _))
      (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C]
  rfl

/-- **Observation 4.17 ($P_4$)**: A multiset `S` is the spectrum of some matrix in
`hollowSymmPattern (pathGraph 4) ℝ` if and only if `S = {-lam₂, -lam₁, lam₁, lam₂}` with
`0 < lam₁ < lam₂`. -/
theorem exists_mem_hollowSymmPattern_pathGraph_four_symmSpectrum_eq_iff {S : Multiset ℝ} :
    (∃ A ∈ hollowSymmPattern (pathGraph 4) ℝ, symmSpectrum A = S) ↔
      ∃ lam₁ lam₂ : ℝ, 0 < lam₁ ∧ lam₁ < lam₂ ∧ S = {-lam₂, -lam₁, lam₁, lam₂} := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨⟨hSym, hOff⟩, hHol⟩ := mem_hollowSymmPattern_iff.mp hA
    have hHol' := isHollow_iff.mp hHol
    let a : ℝ := A 0 1
    let b : ℝ := A 1 2
    let c : ℝ := A 2 3
    have ha : a ≠ 0 := (hOff 0 1 (by decide)).mpr (by simp [pathGraph_adj])
    have hb : b ≠ 0 := (hOff 1 2 (by decide)).mpr (by simp [pathGraph_adj])
    have hc : c ≠ 0 := (hOff 2 3 (by decide)).mpr (by simp [pathGraph_adj])
    have hA_eq : A = !![0, a, 0, 0; a, 0, b, 0; 0, b, 0, c; 0, 0, c, 0] := by
      ext i j
      fin_cases i <;> fin_cases j
      · exact hHol' 0
      · rfl
      · exact not_ne_iff.mp ((hOff 0 2 (by decide)).not.mpr (by simp [pathGraph_adj]))
      · exact not_ne_iff.mp ((hOff 0 3 (by decide)).not.mpr (by simp [pathGraph_adj]))
      · dsimp; exact (hSym.apply 1 0).symm
      · exact hHol' 1
      · rfl
      · exact not_ne_iff.mp ((hOff 1 3 (by decide)).not.mpr (by simp [pathGraph_adj]))
      · exact not_ne_iff.mp ((hOff 2 0 (by decide)).not.mpr (by simp [pathGraph_adj]))
      · dsimp; exact (hSym.apply 2 1).symm
      · exact hHol' 2
      · rfl
      · exact not_ne_iff.mp ((hOff 3 0 (by decide)).not.mpr (by simp [pathGraph_adj]))
      · exact not_ne_iff.mp ((hOff 3 1 (by decide)).not.mpr (by simp [pathGraph_adj]))
      · dsimp; exact (hSym.apply 3 2).symm
      · exact hHol' 3
    let B : ℝ := a ^ 2 + b ^ 2 + c ^ 2
    let D : ℝ := (a ^ 2 - c ^ 2) ^ 2 + 2 * b ^ 2 * (a ^ 2 + c ^ 2) + b ^ 4
    have hD_pos : 0 < D := by
      have h1 : 0 ≤ (a ^ 2 - c ^ 2) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ 2 * b ^ 2 * (a ^ 2 + c ^ 2) := by positivity
      have h3 : 0 < b ^ 4 := by
        have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
        linarith [show b ^ 4 = (b ^ 2) ^ 2 by ring, sq_pos_of_pos hb2]
      linarith
    have hBD : B ^ 2 - D = 4 * a ^ 2 * c ^ 2 := by dsimp [B, D]; ring
    have hB_pos : 0 < B := by positivity
    have hD_lt_B2 : D < B ^ 2 := by
      have hac : 0 < 4 * a ^ 2 * c ^ 2 := by positivity
      linarith
    have hsqrtD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
    have hsqrtD_lt_B : Real.sqrt D < B := by
      rw [← Real.sqrt_sq hB_pos.le]
      exact Real.sqrt_lt_sqrt hD_pos.le hD_lt_B2
    let s₁ : ℝ := (B - Real.sqrt D) / 2
    let s₂ : ℝ := (B + Real.sqrt D) / 2
    have hs₁_pos : 0 < s₁ := by dsimp [s₁]; linarith
    have hs₁₂ : s₁ < s₂ := by dsimp [s₁, s₂]; linarith
    have hs_sum : s₁ + s₂ = B := by dsimp [s₁, s₂]; ring
    have hs_mul : s₁ * s₂ = a ^ 2 * c ^ 2 := by
      dsimp [s₁, s₂]
      have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
      linear_combination (hBD - hsq) / 4
    let lam₁ : ℝ := Real.sqrt s₁
    let lam₂ : ℝ := Real.sqrt s₂
    have hlam₁_pos : 0 < lam₁ := Real.sqrt_pos.mpr hs₁_pos
    have hlam₁₂ : lam₁ < lam₂ := Real.sqrt_lt_sqrt hs₁_pos.le hs₁₂
    have hcp : A.charpoly =
        X ^ 4 - C (lam₁ ^ 2 + lam₂ ^ 2) * X ^ 2 + C (lam₁ ^ 2 * lam₂ ^ 2) := by
      rw [hA_eq, charpoly_path4]
      have hsq₁ : lam₁ ^ 2 = s₁ := Real.sq_sqrt hs₁_pos.le
      have hsq₂ : lam₂ ^ 2 = s₂ := Real.sq_sqrt (hs₁_pos.le.trans hs₁₂.le)
      rw [hsq₁, hsq₂, hs_sum, hs_mul]
    exact ⟨lam₁, lam₂, hlam₁_pos, hlam₁₂, symmSpectrum_path4_of_charpoly hcp⟩
  · rintro ⟨lam₁, lam₂, h1pos, h12, rfl⟩
    let a : ℝ := Real.sqrt (lam₁ * lam₂)
    let b : ℝ := lam₂ - lam₁
    let A : Matrix (Fin 4) (Fin 4) ℝ := !![0, a, 0, 0; a, 0, b, 0; 0, b, 0, a; 0, 0, a, 0]
    have ha_ne : a ≠ 0 := (Real.sqrt_pos.mpr (mul_pos h1pos (h1pos.trans h12))).ne'
    have hb_ne : b ≠ 0 := sub_ne_zero.mpr h12.ne'
    have hA_mem : A ∈ hollowSymmPattern (pathGraph 4) ℝ := by
      rw [mem_hollowSymmPattern_iff, isHollow_iff]
      refine ⟨⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A],
          fun i j hij ↦ by
            fin_cases i <;> fin_cases j <;>
              simp [A, pathGraph_adj, ha_ne, hb_ne] at hij ⊢⟩,
        fun i ↦ by fin_cases i <;> simp [A]⟩
    have ha2 : a ^ 2 = lam₁ * lam₂ := Real.sq_sqrt (mul_pos h1pos (h1pos.trans h12)).le
    have hsum : a ^ 2 + b ^ 2 + a ^ 2 = lam₁ ^ 2 + lam₂ ^ 2 := by
      rw [ha2]; dsimp [b]; ring
    have hprod : a ^ 2 * a ^ 2 = lam₁ ^ 2 * lam₂ ^ 2 := by
      rw [ha2]; ring
    have hcp : A.charpoly =
        X ^ 4 - C (lam₁ ^ 2 + lam₂ ^ 2) * X ^ 2 + C (lam₁ ^ 2 * lam₂ ^ 2) := by
      rw [charpoly_path4, hsum, hprod]
    exact ⟨A, hA_mem, symmSpectrum_path4_of_charpoly hcp⟩

end Observation417

/-! ### 6. Remark 4.18: Disconnected Graphs of Order 4 -/

section Remark418

/-- **Remark 4.18 ($4K_1$)**: Every matrix in `hollowSymmPattern (⊥ : SimpleGraph (Fin 4)) ℝ`
has spectrum `{0, 0, 0, 0}`. -/
theorem symmSpectrum_of_mem_hollowSymmPattern_bot_fin_four
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A ∈ hollowSymmPattern (⊥ : SimpleGraph (Fin 4)) ℝ) :
    symmSpectrum A = {0, 0, 0, 0} := by
  rw [mem_hollowSymmPattern_bot_iff] at hA
  rw [hA, symmSpectrum_zero, Fintype.card_fin]
  rfl

/-- **Remark 4.18 ($4K_1$, equivalence)**: A multiset `S` is the spectrum of some matrix in
`hollowSymmPattern (⊥ : SimpleGraph (Fin 4)) ℝ` if and only if `S = {0, 0, 0, 0}`. -/
theorem exists_mem_hollowSymmPattern_bot_fin_four_symmSpectrum_eq_iff {S : Multiset ℝ} :
    (∃ A ∈ hollowSymmPattern (⊥ : SimpleGraph (Fin 4)) ℝ, symmSpectrum A = S) ↔
      S = {0, 0, 0, 0} := by
  refine ⟨fun ⟨A, hA, hS⟩ ↦ hS ▸ symmSpectrum_of_mem_hollowSymmPattern_bot_fin_four hA, ?_⟩
  rintro rfl
  exact ⟨0, (mem_hollowSymmPattern_bot_iff ℝ).mpr rfl,
    by rw [symmSpectrum_zero, Fintype.card_fin]; rfl⟩

/-- **Remark 4.18 ($K_2 \sqcup 2K_1$)**: A multiset `S` is the spectrum of some matrix in
`hollowSymmPattern ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 2))) ℝ` if and only if
`S = {-lam₁, 0, 0, lam₁}` for some `lam₁ > 0`. -/
theorem exists_mem_hollowSymmPattern_top_two_sum_bot_two_symmSpectrum_eq_iff {S : Multiset ℝ} :
    (∃ A ∈ hollowSymmPattern ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 2))) ℝ,
        symmSpectrum A = S) ↔
      ∃ lam₁ : ℝ, 0 < lam₁ ∧ S = {-lam₁, 0, 0, lam₁} := by
  rw [exists_mem_hollowSymmPattern_sum_symmSpectrum_eq_iff]
  constructor
  · rintro ⟨A₁, hA₁, A₂, hA₂, rfl⟩
    obtain ⟨lam, hlam, hspec₁⟩ := symmSpectrum_of_mem_hollowSymmPattern_top_fin_two hA₁
    have hA₂_zero : A₂ = 0 := (mem_hollowSymmPattern_bot_iff ℝ).mp hA₂
    have hspec₂ : symmSpectrum A₂ = {0, 0} := by
      rw [hA₂_zero, symmSpectrum_zero, Fintype.card_fin]; rfl
    refine ⟨|lam|, abs_pos.mpr hlam, ?_⟩
    rw [hspec₁, hspec₂]
    rcases le_or_gt 0 lam with hnn | hneg
    · rw [abs_of_nonneg hnn]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
      ac_rfl
    · rw [abs_of_neg hneg, neg_neg]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
      ac_rfl
  · rintro ⟨lam₁, hlam₁, rfl⟩
    obtain ⟨A₁, hA₁, hspec₁⟩ :=
      exists_mem_hollowSymmPattern_top_fin_two_symmSpectrum_eq_iff.mpr ⟨lam₁, hlam₁.ne', rfl⟩
    refine ⟨A₁, hA₁, 0, (mem_hollowSymmPattern_bot_iff ℝ).mpr rfl, ?_⟩
    rw [hspec₁, symmSpectrum_zero, Fintype.card_fin]
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.insert_eq_cons,
      ← Multiset.singleton_add, Multiset.add_zero]
    ac_rfl

/-- **Remark 4.18 ($P_3 \sqcup K_1$)**: A multiset `S` is the spectrum of some matrix in
`hollowSymmPattern (pathGraph 3 ⊕g (⊤ : SimpleGraph (Fin 1))) ℝ` if and only if
`S = {-lam₁, 0, 0, lam₁}` for some `lam₁ > 0`. -/
theorem exists_mem_hollowSymmPattern_path_three_sum_top_one_symmSpectrum_eq_iff {S : Multiset ℝ} :
    (∃ A ∈ hollowSymmPattern (pathGraph 3 ⊕g (⊤ : SimpleGraph (Fin 1))) ℝ,
        symmSpectrum A = S) ↔
      ∃ lam₁ : ℝ, 0 < lam₁ ∧ S = {-lam₁, 0, 0, lam₁} := by
  rw [exists_mem_hollowSymmPattern_sum_symmSpectrum_eq_iff]
  constructor
  · rintro ⟨A₁, hA₁, A₂, hA₂, rfl⟩
    obtain ⟨lam, hlam, hspec₁⟩ := symmSpectrum_of_mem_hollowSymmPattern_pathGraph_three hA₁
    have hspec₂ := symmSpectrum_of_mem_hollowSymmPattern_top_fin_one hA₂
    refine ⟨|lam|, abs_pos.mpr hlam, ?_⟩
    rw [hspec₁, hspec₂]
    rcases le_or_gt 0 lam with hnn | hneg
    · rw [abs_of_nonneg hnn]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
      ac_rfl
    · rw [abs_of_neg hneg, neg_neg]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
      ac_rfl
  · rintro ⟨lam₁, hlam₁, rfl⟩
    obtain ⟨A₁, hA₁, hspec₁⟩ :=
      exists_mem_hollowSymmPattern_pathGraph_three_symmSpectrum_eq_iff.mpr ⟨lam₁, hlam₁.ne', rfl⟩
    obtain ⟨A₂, hA₂, hspec₂⟩ :=
      exists_mem_hollowSymmPattern_top_fin_one_symmSpectrum_eq_iff.mpr rfl
    refine ⟨A₁, hA₁, A₂, hA₂, ?_⟩
    rw [hspec₁, hspec₂]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl

/-- **Remark 4.18 ($K_3 \sqcup K_1$, realization)**: For `lam₁ < lam₂ < 0`, each of the four
multisets `{lam₁, lam₁, 0, -2 * lam₁}`, `{2 * lam₁, 0, -lam₁, -lam₁}`,
`{lam₁, lam₂, 0, -lam₁ - lam₂}`, and `{lam₁ + lam₂, 0, -lam₂, -lam₁}` is realized in
`hollowSymmPattern ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))) ℝ`. -/
theorem exists_mem_hollowSymmPattern_top_three_sum_top_one_of_lt {lam₁ lam₂ : ℝ} (h12 : lam₁ < lam₂)
    (h20 : lam₂ < 0) :
    (∃ A ∈ hollowSymmPattern ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))) ℝ,
        symmSpectrum A = {lam₁, lam₁, 0, -2 * lam₁}) ∧
      (∃ A ∈ hollowSymmPattern ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))) ℝ,
        symmSpectrum A = {2 * lam₁, 0, -lam₁, -lam₁}) ∧
      (∃ A ∈ hollowSymmPattern ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))) ℝ,
        symmSpectrum A = {lam₁, lam₂, 0, -lam₁ - lam₂}) ∧
      (∃ A ∈ hollowSymmPattern ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))) ℝ,
        symmSpectrum A = {lam₁ + lam₂, 0, -lam₂, -lam₁}) := by
  obtain ⟨⟨A₁, hA₁, hs₁⟩, ⟨A₂, hA₂, hs₂⟩, ⟨A₃, hA₃, hs₃⟩, ⟨A₄, hA₄, hs₄⟩⟩ :=
    exists_mem_hollowSymmPattern_top_fin_three_of_lt h12 h20
  obtain ⟨Z, hZ, hsZ⟩ := exists_mem_hollowSymmPattern_top_fin_one_symmSpectrum_eq_iff.mpr rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact exists_mem_hollowSymmPattern_sum_symmSpectrum_eq_iff.mpr ⟨A₁, hA₁, Z, hZ, by
      rw [hs₁, hsZ]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
      ac_rfl⟩
  · exact exists_mem_hollowSymmPattern_sum_symmSpectrum_eq_iff.mpr ⟨A₂, hA₂, Z, hZ, by
      rw [hs₂, hsZ]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
      ac_rfl⟩
  · exact exists_mem_hollowSymmPattern_sum_symmSpectrum_eq_iff.mpr ⟨A₃, hA₃, Z, hZ, by
      rw [hs₃, hsZ]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
      ac_rfl⟩
  · exact exists_mem_hollowSymmPattern_sum_symmSpectrum_eq_iff.mpr ⟨A₄, hA₄, Z, hZ, by
      rw [hs₄, hsZ]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
      ac_rfl⟩

/-- **Remark 4.18 ($K_3 \sqcup K_1$, classification)**: Every matrix in
`hollowSymmPattern ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))) ℝ` has spectrum of one
of the four $K_3 \sqcup K_1$ forms for some `lam₁ < lam₂ < 0`. -/
theorem symmSpectrum_of_mem_hollowSymmPattern_top_three_sum_top_one
    {A : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ}
    (hA : A ∈ hollowSymmPattern ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))) ℝ) :
    ∃ lam₁ lam₂ : ℝ, lam₁ < lam₂ ∧ lam₂ < 0 ∧
      (symmSpectrum A = {lam₁, lam₁, 0, -2 * lam₁} ∨
        symmSpectrum A = {2 * lam₁, 0, -lam₁, -lam₁} ∨
        symmSpectrum A = {lam₁, lam₂, 0, -lam₁ - lam₂} ∨
        symmSpectrum A = {lam₁ + lam₂, 0, -lam₂, -lam₁}) := by
  obtain ⟨A₁, hA₁, A₂, hA₂, hS⟩ :=
    exists_mem_hollowSymmPattern_sum_symmSpectrum_eq_iff.mp ⟨A, hA, rfl⟩
  obtain ⟨lam₁, lam₂, h12, h20, hspec₁⟩ :=
    symmSpectrum_of_mem_hollowSymmPattern_top_fin_three hA₁
  have hspec₂ := symmSpectrum_of_mem_hollowSymmPattern_top_fin_one hA₂
  refine ⟨lam₁, lam₂, h12, h20, ?_⟩
  rw [← hS, hspec₂]
  rcases hspec₁ with h | h | h | h <;> rw [h]
  · left
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
  · right; left
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
  · right; right; left
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
  · right; right; right
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl

/-- **Remark 4.18 ($K_3 \sqcup K_1$, equivalence)**: Characterization of all realizable spectra in
`hollowSymmPattern ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))) ℝ`. -/
theorem exists_mem_hollowSymmPattern_top_three_sum_top_one_symmSpectrum_eq_iff {S : Multiset ℝ} :
    (∃ A ∈ hollowSymmPattern ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))) ℝ,
        symmSpectrum A = S) ↔
      ∃ lam₁ lam₂ : ℝ, lam₁ < lam₂ ∧ lam₂ < 0 ∧
        (S = {lam₁, lam₁, 0, -2 * lam₁} ∨ S = {2 * lam₁, 0, -lam₁, -lam₁} ∨
          S = {lam₁, lam₂, 0, -lam₁ - lam₂} ∨ S = {lam₁ + lam₂, 0, -lam₂, -lam₁}) := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact symmSpectrum_of_mem_hollowSymmPattern_top_three_sum_top_one hA
  · rintro ⟨lam₁, lam₂, h12, h20, hS⟩
    obtain ⟨c₁, c₂, c₃, c₄⟩ := exists_mem_hollowSymmPattern_top_three_sum_top_one_of_lt h12 h20
    rcases hS with rfl | rfl | rfl | rfl <;> assumption

end Remark418

/-! ### 7. Proposition 4.19: The Complete Graph $K_4$ -/

section Proposition419

/-- **Proposition 4.19 (`\label{K4}`, part 1)**: The set of hollow ordered multiplicity lists of
$K_4$ is `{[3, 1], [1, 3], [2, 1, 1], [1, 1, 2], [1, 2, 1], [1, 1, 1, 1]}`. -/
theorem hollowOrderedMultiplicityLists_top_fin_four :
    hollowOrderedMultiplicityLists (⊤ : SimpleGraph (Fin 4)) =
      {[3, 1], [1, 3], [2, 1, 1], [1, 1, 2], [1, 2, 1], [1, 1, 1, 1]} := by
  ext m
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hm
    have hne : (⊤ : SimpleGraph (Fin 4)) ≠ ⊥ := fun hbot ↦ by
      have hadj : (⊤ : SimpleGraph (Fin 4)).Adj 0 1 := by decide
      rw [hbot] at hadj; exact hadj
    rcases mem_hollowOrderedMultiplicityLists_fin_four_cases hne hm with
      h | h | h | h | h | h | h
    · exact Or.inl h
    · exact False.elim
        (not_mem_hollowOrderedMultiplicityLists_completeGraph_four_two_two (h ▸ hm))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact pred_one_mem_hollowOrderedMultiplicityLists_top (n := 4) (by norm_num)
    · exact one_pred_mem_hollowOrderedMultiplicityLists_top (n := 4) (by norm_num)
    · obtain ⟨h211, -⟩ := jm12_cor_completeGraph (n := 4) (s := 2) (by norm_num) (m := ![2, 1])
        (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_two])
      simpa [List.ofFn_succ, List.ofFn_zero] using h211
    · obtain ⟨-, h112⟩ := jm12_cor_completeGraph (n := 4) (s := 2) (by norm_num) (m := ![2, 1])
        (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_two])
      simpa [List.ofFn_succ, List.ofFn_zero] using h112
    · obtain ⟨h121, -⟩ := jm12_cor_completeGraph (n := 4) (s := 2) (by norm_num) (m := ![1, 2])
        (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_two])
      simpa [List.ofFn_succ, List.ofFn_zero] using h121
    · exact all_one_mem_hollowOrderedMultiplicityLists_of_pair_edges (by decide) (by decide)

/-- **Proposition 4.19 (`\label{K4}`, part 2)**: $\mathrm{mr}_0(K_4) = 3$. -/
theorem minHollowRank_top_fin_four : minHollowRank (⊤ : SimpleGraph (Fin 4)) = 3 :=
  minHollowRank_top_eq_three (n := 4) (by norm_num)

end Proposition419

/-! ### 8. Proposition 4.20: The Diamond Graph $K_4 - e$ -/

section Proposition420

/-- **Proposition 4.20 (`\label{K4-e}`, part 1)**: $\mathrm{mr}_0(K_4 - e) = 3$. -/
theorem minHollowRank_diamondGraph : minHollowRank SimpleGraph.diamondGraph = 3 := by
  refine le_antisymm ?_ ?_
  · have hA_mem : SimpleGraph.diamondGraph.adjMatrix ℝ ∈
        hollowSymmPattern SimpleGraph.diamondGraph ℝ :=
      adjMatrix_mem_hollowSymmPattern SimpleGraph.diamondGraph ℝ
    let v : Fin 4 → ℝ := ![1, 0, 0, -1]
    have hmul : SimpleGraph.diamondGraph.adjMatrix ℝ *ᵥ v = 0 := by
      ext i; fin_cases i <;> simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        SimpleGraph.adjMatrix_apply, diamondGraph_adj]
    have hlt : (SimpleGraph.diamondGraph.adjMatrix ℝ).rank < 4 := by
      by_contra! hle
      have hcard : (SimpleGraph.diamondGraph.adjMatrix ℝ).rank = Fintype.card (Fin 4) :=
        le_antisymm (SimpleGraph.diamondGraph.adjMatrix ℝ).rank_le_card_width (by simpa using hle)
      obtain ⟨w, hw⟩ := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hcard v
      have hcomm := (hollow_isSymm hA_mem).dotProduct_mulVec_comm (x := v) (y := w)
      rw [hw, hmul, dotProduct_zero] at hcomm
      norm_num [v, dotProduct, Fin.sum_univ_four] at hcomm
    exact (minHollowRank_le hA_mem).trans (by omega)
  · rw [le_minHollowRank_iff]
    intro A hA
    let f : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by norm_num)
    let M : Matrix (Fin 3) (Fin 3) ℝ := A.submatrix f f
    have hM_mem : M ∈ hollowSymmPattern (⊤ : SimpleGraph (Fin 3)) ℝ := by
      rw [mem_hollowSymmPattern_top_iff, isHollow_iff]
      refine ⟨(hollow_isSymm hA).submatrix f,
        fun i ↦ isHollow_iff.mp (mem_hollowSymmPattern_iff.mp hA).2 (f i),
        fun i j hij ↦ ?_⟩
      have hadj : SimpleGraph.diamondGraph.Adj (f i) (f j) := by
        rw [diamondGraph_adj]
        refine ⟨f.injective.ne hij, ?_⟩
        fin_cases i <;> fin_cases j <;> simp [f]
      exact ((mem_hollowSymmPattern_iff.mp hA).1.2 (f i) (f j) (f.injective.ne hij)).mpr hadj
    exact (three_le_rank_of_mem_hollowSymmPattern_top (n := 3) le_rfl hM_mem).trans
      (Matrix.rank_submatrix_le A f f)

/-- **Proposition 4.20 (`\label{K4-e}`, part 2)**: The set of hollow ordered multiplicity lists of
`SimpleGraph.diamondGraph` ($K_4 - e$) is `{[2, 1, 1], [1, 1, 2], [1, 1, 1, 1]}`. -/
theorem hollowOrderedMultiplicityLists_diamondGraph :
    hollowOrderedMultiplicityLists SimpleGraph.diamondGraph =
      {[2, 1, 1], [1, 1, 2], [1, 1, 1, 1]} := by
  ext m
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hm
    have hne : SimpleGraph.diamondGraph ≠ ⊥ := fun hbot ↦ by
      have hadj : SimpleGraph.diamondGraph.Adj 0 1 := by simp [diamondGraph_adj]
      rw [hbot] at hadj; exact hadj
    have h31 : [3, 1] ∉ hollowOrderedMultiplicityLists SimpleGraph.diamondGraph :=
      not_three_one_mem_of_induced_path3 (G := SimpleGraph.diamondGraph) (u := 0) (v := 2) (w := 3)
        (by decide) (by decide) (by decide)
        (by simp [diamondGraph_adj]) (by simp [diamondGraph_adj]) (by simp [diamondGraph_adj])
    have h13 : [1, 3] ∉ hollowOrderedMultiplicityLists SimpleGraph.diamondGraph :=
      fun hmem ↦ h31 (by simpa using reverse_mem_hollowOrderedMultiplicityLists hmem)
    have h22 : [2, 2] ∉ hollowOrderedMultiplicityLists SimpleGraph.diamondGraph :=
      not_mem_hollowOrderedMultiplicityLists_pair_of_existsUnique_common_neighbor
        (r := 2) (by simp) ⟨0, 1, by decide, 2,
          ⟨by simp [diamondGraph_adj], by simp [diamondGraph_adj]⟩,
          fun u ⟨hu0, hu1⟩ ↦ by fin_cases u <;> simp [diamondGraph_adj] at hu0 hu1 ⊢⟩
    have h121 : [1, 2, 1] ∉ hollowOrderedMultiplicityLists SimpleGraph.diamondGraph := by
      have hbipart :
          ∃ v : Fin 4, (SimpleGraph.diamondGraph.induce {u : Fin 4 | u ≠ v}).IsBipartite := by
        refine ⟨1, ⟨Coloring.mk (fun u ↦ ![0, 0, 1, 0] u.1) fun {x y} hadj ↦ ?_⟩⟩
        rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
        fin_cases x <;> fin_cases y <;> simp [diamondGraph_adj] at hadj hx hy ⊢
      simpa using not_mem_hollowOrderedMultiplicityLists_two_mid_of_induce_isBipartite
        (G := SimpleGraph.diamondGraph) (m₁ := [1]) (m₂ := [1]) ⟨2, rfl⟩
        (by simp [minHollowRank_diamondGraph]) hbipart (by simp) (by simp)
    rcases mem_hollowOrderedMultiplicityLists_fin_four_cases hne hm with
      h | h | h | h | h | h | h
    · exact False.elim (h31 (h ▸ hm))
    · exact False.elim (h22 (h ▸ hm))
    · exact False.elim (h13 (h ▸ hm))
    · exact Or.inl h
    · exact False.elim (h121 (h ▸ hm))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (rfl | rfl | rfl)
    · obtain ⟨h211, -⟩ := jm12_cor_completeSplitGraph (n := 4) (r := 2) (s := 1)
        le_rfl (by norm_num) le_rfl (m := ![2]) (fun _ ↦ by norm_num) (by simp)
      rw [hollowOrderedMultiplicityLists_iso_eq diamondGraphIsoCompleteSplit]
      simpa [List.ofFn_succ, List.ofFn_zero] using h211
    · obtain ⟨-, h112⟩ := jm12_cor_completeSplitGraph (n := 4) (r := 2) (s := 1)
        le_rfl (by norm_num) le_rfl (m := ![2]) (fun _ ↦ by norm_num) (by simp)
      rw [hollowOrderedMultiplicityLists_iso_eq diamondGraphIsoCompleteSplit]
      simpa [List.ofFn_succ, List.ofFn_zero] using h112
    · exact all_one_mem_hollowOrderedMultiplicityLists_of_pair_edges
        (by simp [diamondGraph_adj]) (by simp [diamondGraph_adj])

end Proposition420

/-! ### 9. Proposition 4.21: The Paw Graph -/

section Proposition421

/-- **Proposition 4.21 (`\label{paw}`, part 1)**: $\mathrm{mr}_0(\mathrm{paw}) = 4$. -/
theorem minHollowRank_pawGraph : minHollowRank SimpleGraph.pawGraph = 4 := by
  have hσ : ∀ x : (Finset.univ : Finset (Fin 4)),
      SimpleGraph.pawGraph.Adj x.1 (pairSwapPerm x).1 := by
    rintro ⟨i, _⟩
    fin_cases i <;> simp [pairSwapPerm_val]
  let C₀ : SimpleGraph.pawGraph.Subgraph :=
    subgraphOfPerm SimpleGraph.pawGraph Finset.univ pairSwapPerm hσ
  have hC₀ : IsGeneralizedCycle SimpleGraph.pawGraph C₀ := isGeneralizedCycle_subgraphOfPerm hσ
  have hord : generalizedCycleOrder C₀ = 4 := by
    rw [generalizedCycleOrder_def, subgraphOfPerm_verts]; simp
  have hno : ∀ C : SimpleGraph.pawGraph.Subgraph, IsGeneralizedCycle SimpleGraph.pawGraph C →
      generalizedCycleOrder C ≤ 4 := fun C _ ↦ by
    rw [generalizedCycleOrder_def]
    exact (Set.ncard_le_ncard (Set.subset_univ C.verts) Set.finite_univ).trans_eq (by simp)
  have huniq : ∀ C : SimpleGraph.pawGraph.Subgraph, IsGeneralizedCycle SimpleGraph.pawGraph C →
      generalizedCycleOrder C = 4 → C = C₀ := by
    intro C hC hCord
    have hverts : C.verts = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, ← generalizedCycleOrder_def,
        hCord]) Set.finite_univ
    have h3_sub : C.neighborSet 3 ⊆ {2} := fun w hw ↦ by
      have hadj := C.adj_sub hw
      fin_cases w <;> first | rfl | exact absurd hadj (by decide)
    have h3_ne : (C.neighborSet 3).Nonempty := Set.nonempty_of_ncard_ne_zero (by
      rcases hC.ncard_eq_one_or_two (hverts ▸ Set.mem_univ 3) with h | h <;> omega)
    have h3_eq : C.neighborSet 3 = {2} := by
      obtain ⟨w, hw⟩ := h3_ne
      exact h3_sub.antisymm
        (Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp (h3_sub hw)) ▸ hw))
    have hC32 : C.Adj 3 2 := (C.mem_neighborSet 3 2).mp (h3_eq ▸ Set.mem_singleton 2)
    have h2_ncard : (C.neighborSet 2).ncard = 1 := by
      rw [← hC.ncard_eq_of_adj hC32, h3_eq, Set.ncard_singleton]
    have h2_eq : C.neighborSet 2 = {3} := by
      refine (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hC32.symm)
        (by rw [h2_ncard, Set.ncard_singleton]) (Set.toFinite _)).symm
    have h0_sub : C.neighborSet 0 ⊆ {1} := fun w hw ↦ by
      have hadj := C.adj_sub hw
      fin_cases w
      · exact absurd hadj (by decide)
      · rfl
      · have hmem : (0 : Fin 4) ∈ C.neighborSet 2 := hw.symm
        rw [h2_eq, Set.mem_singleton_iff] at hmem
        exact absurd hmem (by decide)
      · exact absurd hadj (by decide)
    have h0_ne : (C.neighborSet 0).Nonempty := Set.nonempty_of_ncard_ne_zero (by
      rcases hC.ncard_eq_one_or_two (hverts ▸ Set.mem_univ 0) with h | h <;> omega)
    have h0_eq : C.neighborSet 0 = {1} := by
      obtain ⟨w, hw⟩ := h0_ne
      exact h0_sub.antisymm
        (Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp (h0_sub hw)) ▸ hw))
    have hC01 : C.Adj 0 1 := (C.mem_neighborSet 0 1).mp (h0_eq ▸ Set.mem_singleton 1)
    have h1_ncard : (C.neighborSet 1).ncard = 1 := by
      rw [← hC.ncard_eq_of_adj hC01, h0_eq, Set.ncard_singleton]
    have h1_eq : C.neighborSet 1 = {0} := by
      refine (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hC01.symm)
        (by rw [h1_ncard, Set.ncard_singleton]) (Set.toFinite _)).symm
    ext x y
    · simp [hverts, C₀]
    · fin_cases x <;> fin_cases y <;>
        simp [← C.mem_neighborSet, h0_eq, h1_eq, h2_eq, h3_eq, C₀, subgraphOfPerm_adj,
          pairSwapPerm_val, Subtype.ext_iff]
  exact minHollowRank_eq_of_unique_generalizedCycle hno C₀ hC₀ hord huniq

/-- The maximum positive semidefinite nullity of `SimpleGraph.pawGraph` is `2`. -/
theorem maxPosSemidefNullity_pawGraph : maxPosSemidefNullity SimpleGraph.pawGraph = 2 := by
  refine le_antisymm ?_ ?_
  · rw [maxPosSemidefNullity_le_iff]
    intro A hA _
    have hmult :=
      eigenvalueMultiplicity_le_card_sub_two_of_induced_path3 (G := SimpleGraph.pawGraph)
        (u := 0) (v := 2) (w := 3) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hA 0
    rw [eigenvalueMultiplicity_zero hA.1] at hmult
    exact hmult
  · rw [le_maxPosSemidefNullity_iff]
    let R : Matrix (Fin 2) (Fin 4) ℝ := !![1, 1, 1, 0; 0, 0, 1, 1]
    let M : Matrix (Fin 4) (Fin 4) ℝ := Rᵀ * R
    have hM_sym : M.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hM_pat : M ∈ SimpleGraph.pawGraph.symmPattern ℝ := by
      refine ⟨hM_sym, fun i j hij ↦ ?_⟩
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij |
          simp [M, R, Matrix.mul_apply, Fin.sum_univ_two]
    have hM_psd : M.PosSemidef :=
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_of_isSymm hM_sym) fun x ↦ by
        dsimp only [M]
        rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
        exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hM_rank : M.rank ≤ 2 := by
      simpa using (Matrix.rank_mul_le_left Rᵀ R).trans Rᵀ.rank_le_width
    exact ⟨M, hM_pat, hM_psd, by simp only [Fintype.card_fin]; omega⟩

/-- **Proposition 4.21 (`\label{paw}`, part 2)**: The set of hollow ordered multiplicity lists of
`SimpleGraph.pawGraph` is `{[2, 1, 1], [1, 1, 2], [1, 1, 1, 1]}`. -/
theorem hollowOrderedMultiplicityLists_pawGraph :
    hollowOrderedMultiplicityLists SimpleGraph.pawGraph = {[2, 1, 1], [1, 1, 2], [1, 1, 1, 1]} := by
  have hnoiso : ∀ v : Fin 4, ¬ SimpleGraph.pawGraph.IsIsolated v := fun v hv ↦ by
    fin_cases v
    · exact hv 1 (by decide)
    · exact hv 0 (by decide)
    · exact hv 3 (by decide)
    · exact hv 2 (by decide)
  have hne : SimpleGraph.pawGraph ≠ ⊥ := fun hbot ↦ hnoiso 0 (hbot ▸ SimpleGraph.IsIsolated.bot)
  have h31 : [3, 1] ∉ hollowOrderedMultiplicityLists SimpleGraph.pawGraph :=
    not_three_one_mem_of_induced_path3 (G := SimpleGraph.pawGraph) (u := 0) (v := 2) (w := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13 : [1, 3] ∉ hollowOrderedMultiplicityLists SimpleGraph.pawGraph :=
    fun hmem ↦ h31 (by simpa using reverse_mem_hollowOrderedMultiplicityLists hmem)
  have h22 : [2, 2] ∉ hollowOrderedMultiplicityLists SimpleGraph.pawGraph := by
    have hconn : SimpleGraph.pawGraph.Connected := by
      refine ⟨fun i j ↦ ?_⟩
      have h2 : ∀ k : Fin 4, SimpleGraph.pawGraph.Reachable k 2 := fun k ↦ by
        fin_cases k
        · exact SimpleGraph.Adj.reachable (by decide)
        · exact SimpleGraph.Adj.reachable (by decide)
        · exact SimpleGraph.Reachable.refl 2
        · exact SimpleGraph.Adj.reachable (by decide)
      exact (h2 i).trans (h2 j).symm
    have hleaf : ∃ v : Fin 4, SimpleGraph.pawGraph.degree v = 1 := by
      refine ⟨3, ?_⟩
      rw [← SimpleGraph.pawGraph.card_neighborFinset_eq_degree, Finset.card_eq_one]
      refine ⟨2, Finset.ext fun w ↦ ?_⟩
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      fin_cases w <;> decide
    exact not_mem_hollowOrderedMultiplicityLists_pair_of_connected_of_exists_degree_eq_one
      (r := 2) (by simp) (by simp) hconn hleaf
  have h121 : [1, 2, 1] ∉ hollowOrderedMultiplicityLists SimpleGraph.pawGraph := by
    have hbipart :
        ∃ v : Fin 4, (SimpleGraph.pawGraph.induce {u : Fin 4 | u ≠ v}).IsBipartite := by
      refine ⟨0, ⟨Coloring.mk (fun u ↦ ![0, 0, 1, 0] u.1) fun {x y} hadj ↦ ?_⟩⟩
      rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
      have hadj' : SimpleGraph.pawGraph.Adj x y := hadj
      fin_cases x <;> fin_cases y <;> dsimp at hadj' hx hy ⊢ <;>
        first | exact absurd hadj' (by decide) | simp at hx hy ⊢
    simpa using not_mem_hollowOrderedMultiplicityLists_two_mid_of_induce_isBipartite
      (G := SimpleGraph.pawGraph) (m₁ := [1]) (m₂ := [1]) ⟨2, rfl⟩
      (by simp [minHollowRank_pawGraph]) hbipart (by simp) (by simp)
  have h_only : ∀ m ∈ hollowOrderedMultiplicityLists SimpleGraph.pawGraph,
      m = [2, 1, 1] ∨ m = [1, 1, 2] ∨ m = [1, 1, 1, 1] := by
    intro m hm
    rcases mem_hollowOrderedMultiplicityLists_fin_four_cases hne hm with
      h | h | h | h | h | h | h
    · exact False.elim (h31 (h ▸ hm))
    · exact False.elim (h22 (h ▸ hm))
    · exact False.elim (h13 (h ▸ hm))
    · exact Or.inl h
    · exact False.elim (h121 (h ▸ hm))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have h211 : [2, 1, 1] ∈ hollowOrderedMultiplicityLists SimpleGraph.pawGraph := by
    obtain ⟨B, hB, _, hhead⟩ :=
      exists_mem_hollowSymmPattern_head_orderedMultiplicityList_eq_maxPosSemidefNullity hnoiso
    rw [maxPosSemidefNullity_pawGraph] at hhead
    have hB_mem : orderedMultiplicityList B ∈ hollowOrderedMultiplicityLists SimpleGraph.pawGraph :=
      mem_hollowOrderedMultiplicityLists_iff.mpr ⟨B, hB, rfl⟩
    rcases h_only _ hB_mem with h | h | h <;> rw [h] at hhead <;> simp at hhead
    exact h ▸ hB_mem
  have h112 : [1, 1, 2] ∈ hollowOrderedMultiplicityLists SimpleGraph.pawGraph := by
    simpa using reverse_mem_hollowOrderedMultiplicityLists h211
  have h1111 : [1, 1, 1, 1] ∈ hollowOrderedMultiplicityLists SimpleGraph.pawGraph :=
    all_one_mem_hollowOrderedMultiplicityLists_of_pair_edges (by decide) (by decide)
  ext m
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨h_only m, by rintro (rfl | rfl | rfl) <;> assumption⟩

end Proposition421

end Papers.arxiv_2202_02633
