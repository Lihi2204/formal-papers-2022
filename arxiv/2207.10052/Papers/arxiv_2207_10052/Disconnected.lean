module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raffaella Mulas, Jiaxi Nie, "On Tur\'an
   numbers for disconnected hypergraphs", arXiv:2207.10052, https://arxiv.org/abs/2207.10052,
   DOI: https://doi.org/10.1007/s10474-023-01340-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10052.CompDensity
public import Papers.arxiv_2207_10052.Connected
public import Papers.arxiv_2207_10052.Sidorenko
public import Papers.arxiv_2207_10052.ThreeFive

/-!
# Dual Turán Numbers and Densities for Disconnected Hypergraphs

This module formalizes Section 5 (, *Turán numbers for disconnected
`3`-graphs*) together with the asymptotic density consequences of Section 3 (line 338) of Raffaella
Mulas and Jiaxi Nie, *On Turán numbers for disconnected hypergraphs* (`arXiv:2207.10052v2`,
`Turan.tex`), inside `namespace Papers.arxiv_2207_10052`.

We prove that `k`-component covers of `(r - 1) * k + 1`-subsets can be matched or improved by fewer
connected components when `2 ≤ k` and `k ∣ n`, evaluate the
Section 3 component-constrained dual densities `t_{3,5}(2) = 1 / 4` and `t_{3,5}(3) = 1`, establish
the general sandwich inequality `\eqref{equation:general}` and multiset averaging inequalities,
and determine the exact disconnected `3`-uniform dual Turán densities
`t_{3, 2m+1}(m) = 1 / m^2` and `t_{3, 2m+2}(m) = (m - 1 + t_{3,4}^{-1/2})^{-2}` for all `m ≥ 1`.

## Main declarations

- **Suboptimality of `k`-component covers**:
  `Papers.arxiv_2207_10052.dualTuranComp_lt_le_of_dvd`,
  `dualTuranComp_not_better_counterexample_k_one`, `dualTuranComp_three_ten_five_witness`.
- **Section 3 component-constrained `3`-graph densities (line 338)**:
  `Papers.arxiv_2207_10052.dualTuranCompDensity_three_five_two`,
  `one_sub_dualTuranCompDensity_three_five_two`,
  `dualTuranCompDensity_three_five_two_ne_three_fourths`, `dualTuranCompDensity_three_five_three`,
  `dualTuranCompDensity_three_five_two_le_three`,
  `dualTuranCompDensity_three_five_two_le_of_le_three`.
- **Singleton density bounds and multiset averaging (`\eqref{equation:general}`,
  )**:
  `Papers.arxiv_2207_10052.one_div_choose_le_dualTuranDensity_add_one`,
  `dualTuranDensity_add_one_le_dualTuranSeqDensity_singleton`,
  `dualTuranSeqDensity_singleton_le_div_pow`, `dualTuranSeqDensity_singleton_le_sq_div_sq`,
  `inv_choose_le_dualTuranDensity_le_dualTuranSeqDensity_le_four_div_sq`,
  `dualTuranSeqDensity_three_replicate_two`, `dualTuranSeqDensity_three_add_replicate_two`,
  `dualTuranSeqDensity_replicate_two_lt_add_replicate_one`,
  `dualTuranSeqDensity_three_add_replicate_two_lt_add_replicate_one`.
- **Exact disconnected `3`-graph dual Turán densities**:
  `Papers.arxiv_2207_10052.dualTuranDensity_three_four_eq_dualTuranSeqDensity_three_three`,
  `dualTuranCompDensity_three_two_mul_add_one`, `dualTuranCompDensity_three_two_mul_add_two`.

## Source correspondence

All labels and line numbers below refer to `Turan.tex`
(`arXiv:2207.10052v2`):

-  (lines 123–128 and 372–379):
  `dualTuranComp_lt_le_of_dvd`, `dualTuranComp_not_better_counterexample_k_one`,
  `dualTuranComp_three_ten_five_witness`.
- Section 3 (, line 338):
  `dualTuranCompDensity_three_five_two`, `one_sub_dualTuranCompDensity_three_five_two`,
  `dualTuranCompDensity_three_five_two_ne_three_fourths`, `dualTuranCompDensity_three_five_three`,
  `dualTuranCompDensity_three_five_two_le_three`,
  `dualTuranCompDensity_three_five_two_le_of_le_three`.
- `\eqref{equation:general}` (lines 395–406):
  `one_div_choose_le_dualTuranDensity_add_one`,
  `dualTuranDensity_add_one_le_dualTuranSeqDensity_singleton`,
  `dualTuranSeqDensity_singleton_le_div_pow`,
  `dualTuranSeqDensity_singleton_le_sq_div_sq`,
  `inv_choose_le_dualTuranDensity_le_dualTuranSeqDensity_le_four_div_sq`.
-  (lines 384–422):
  `dualTuranSeqDensity_three_replicate_two`, `dualTuranSeqDensity_three_add_replicate_two`,
  `dualTuranSeqDensity_replicate_two_lt_add_replicate_one`,
  `dualTuranSeqDensity_three_add_replicate_two_lt_add_replicate_one`.
-  (lines 131–138 and 425–438):
  `dualTuranDensity_three_four_eq_dualTuranSeqDensity_three_three`,
  `dualTuranCompDensity_three_two_mul_add_one`,
  `dualTuranCompDensity_three_two_mul_add_two`.

## Formalization Notes

1. ** (`arXiv:2207.10052v2`, lines 123–128 and 372–379)**:
   the statement writes `k ≥ 1`, whereas at `k = 1` there is no positive component count `m < 1`
   (and Case 2 of the proof uses `m = 1 < k`). Theorem `dualTuranComp_lt_le_of_dvd` proves the
   sharp repaired bound for `2 ≤ k`, while `dualTuranComp_not_better_counterexample_k_one` records
   the `k = 1` boundary obstruction at `r = 3, k = 1, n = 3`.
2. **Section 3 remark (`arXiv:2207.10052v2`, line 338)**: the prose remark writes
   `3/4 = t_{3,5}(2) ≤ t_{3,5}(m)` for `m ≥ 2`, substituting the complementary primal Turán density
   `1 - t_{3,5}(2) = 3/4` for the dual density `t_{3,5}(2) = 1/4` (consistent with
    at `m = 2`, which gives `t_{3,5}(2) = 1/2^2 = 1/4`); moreover,
   for `n ≥ 6` only `m ∈ {2, 3}` are realizable disconnected component counts by
   . We prove `dualTuranCompDensity_three_five_two`,
   `one_sub_dualTuranCompDensity_three_five_two`,
   `dualTuranCompDensity_three_five_two_ne_three_fourths`,
   `dualTuranCompDensity_three_five_three`, and
   `dualTuranCompDensity_three_five_two_le_of_le_three`.
-/

public section

open Finset Filter TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2207_10052

/-! ### Suboptimality of `k`-Component Covers -/

section DisconnectedNotBetter

private lemma le_choose_of_one_le_of_lt {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j < m) :
    m ≤ m.choose j := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hj1 with rfl | hjgt
    · simp
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjm) with rfl | hjlt
      · simp
      · have hsuc : (j - 1).succ = j := by omega
        rw [← hsuc, Nat.choose_succ_succ, hsuc]
        have h1 := ih (by omega : 1 ≤ j - 1) (by omega)
        have h2 := ih (by omega : 1 ≤ j) hjlt
        omega

private lemma exists_componentCount_eq_and_isSubsetEdgeCover {r k n : ℕ} (hr : 2 ≤ r)
    (hq : r ≤ n / k) (hdvd : k ∣ n) :
    ∃ H₀ : UniformHypergraph r (Fin n),
      componentCount H₀ = k ∧ IsSubsetEdgeCover ((r - 1) * k + 1) H₀ := by
  let q := n / k
  have hkq : k * q = n := Nat.mul_div_cancel' hdvd
  obtain ⟨C₀, hC₀⟩ := exists_indepSeq_eq_singleton hr (le_refl (r - 1))
    (show max r ((r - 1) + 1) ≤ q by omega)
  let F : Fin k → UniformHypergraph r (Fin q) := fun _ ↦ C₀
  let H₀ : UniformHypergraph r (Fin n) :=
    (disjointUnionFin F).mapEquiv
      (finCongr (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hkq]))
  have hseq : indepSeq H₀ = Multiset.replicate k (r - 1) := by
    rw [← iso_indepSeq_eq ((disjointUnionFin F).isoMapEquiv _),
      indepSeq_disjointUnionFin (by omega),
      Finset.sum_congr rfl fun _ _ ↦ hC₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Multiset.nsmul_singleton]
  refine ⟨H₀, ?_, (isSubsetEdgeCover_iff_indepNum_lt (by omega)).mpr ?_⟩
  · rw [← card_indepSeq, hseq, Multiset.card_replicate]
  · rw [← sum_indepSeq (by omega), hseq, Multiset.sum_replicate, smul_eq_mul, mul_comm]
    omega

private lemma sum_pair_erase {α : Type*} [AddCommMonoid α] {k : ℕ} {i j : Fin k} (hij : i ≠ j)
    (f : Fin k → α) :
    ∑ x : Fin k, f x = f i + f j + ∑ x ∈ (univ.erase i).erase j, f x := by
  rw [← add_sum_erase _ f (mem_univ i),
    ← add_sum_erase _ f (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), add_assoc]

private lemma mul_choose_le_sum_choose_aux {r k q : ℕ} (hr : 1 < r) :
    ∀ (D : ℕ) (c : Fin k → ℕ),
      (∀ i, r ≤ c i) → ∑ i, c i = k * q → ∑ i, (c i - q) = D →
        k * q.choose r ≤ ∑ i, (c i).choose r := by
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro c hc hsum hD
    by_cases hD0 : D = 0
    · subst hD0
      have hle_q : ∀ i ∈ (univ : Finset (Fin k)), c i ≤ q := fun i _ ↦ by
        have hz : c i - q = 0 := (Finset.sum_eq_zero_iff.mp hD) i (mem_univ i)
        omega
      have hsum_q : ∑ _i : Fin k, q = k * q := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      have heq_q : ∀ i ∈ (univ : Finset (Fin k)), c i = q :=
        (Finset.sum_eq_sum_iff_of_le hle_q).mp (hsum.trans hsum_q.symm)
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [heq_q i hi], sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul]
    · have hex_gt : ∃ j : Fin k, q < c j := by
        by_contra hall
        push Not at hall
        have hz : ∑ i : Fin k, (c i - q) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Nat.sub_eq_zero_of_le (hall i)
        omega
      obtain ⟨j, hj⟩ := hex_gt
      have hex_lt : ∃ i : Fin k, c i < q := by
        by_contra hall
        push Not at hall
        have hlt_sum : ∑ _i : Fin k, q < ∑ i : Fin k, c i :=
          Finset.sum_lt_sum (fun x _ ↦ hall x) ⟨j, mem_univ j, hj⟩
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hsum] at hlt_sum
        omega
      obtain ⟨i, hi⟩ := hex_lt
      have hij : i ≠ j := fun hEq ↦ by subst hEq; omega
      let c' : Fin k → ℕ := fun x ↦ if x = i then c i + 1 else if x = j then c j - 1 else c x
      have hc'_rest : ∀ x ∈ (univ.erase i).erase j, c' x = c x := fun x hx ↦ by
        have hxj : x ≠ j := (mem_erase.mp hx).1
        have hxi : x ≠ i := (mem_erase.mp (mem_erase.mp hx).2).1
        simp [c', hxi, hxj]
      have hc'_i : c' i = c i + 1 := by simp [c']
      have hc'_j : c' j = c j - 1 := by simp [c', hij.symm]
      have hc'_ge : ∀ x : Fin k, r ≤ c' x := fun x ↦ by
        by_cases hxi : x = i
        · subst hxi; rw [hc'_i]; exact Nat.le_succ_of_le (hc x)
        · by_cases hxj : x = j
          · subst hxj; rw [hc'_j]; have := hc i; omega
          · simp [c', hxi, hxj, hc x]
      have hsum' : ∑ x : Fin k, c' x = k * q := by
        have hrest_eq : ∑ x ∈ (univ.erase i).erase j, c' x = ∑ x ∈ (univ.erase i).erase j, c x :=
          Finset.sum_congr rfl fun x hx ↦ hc'_rest x hx
        rw [sum_pair_erase hij c', hc'_i, hc'_j, hrest_eq]
        have hsum_c := sum_pair_erase hij c
        rw [hsum] at hsum_c
        omega
      have hpot' : ∑ x : Fin k, (c' x - q) = D - 1 := by
        rw [sum_pair_erase hij (fun x ↦ c' x - q), hc'_i, hc'_j,
          Finset.sum_congr rfl fun x hx ↦ by rw [hc'_rest x hx]]
        have hpot_c := sum_pair_erase hij (fun x ↦ c x - q)
        omega
      have hch_lt : ∑ x : Fin k, (c' x).choose r < ∑ x : Fin k, (c x).choose r := by
        rw [sum_pair_erase hij (fun x ↦ (c' x).choose r),
          sum_pair_erase hij (fun x ↦ (c x).choose r), hc'_i, hc'_j,
          Finset.sum_congr rfl fun x hx ↦ by rw [hc'_rest x hx]]
        have hpair := choose_add_choose_lt_of_le (r := r) (a := c i + 1) (b := c j - 1)
          hr (by have := hc i; omega) (by omega)
        rw [show c i + 1 - 1 = c i by omega, show c j - 1 + 1 = c j by omega] at hpair
        omega
      exact (ih (D - 1) (by omega) c' hc'_ge hsum' hpot').trans hch_lt.le

private lemma mul_choose_le_card_edges_of_no_isolated {r k n : ℕ} (hr : 3 ≤ r) (hdvd : k ∣ n)
    {G : UniformHypergraph r (Fin n)} (hcomp : componentCount G = k)
    (hcov : IsSubsetEdgeCover ((r - 1) * k + 1) G) (hnoiso : ∀ u : Fin n, ¬ IsIsolated G u) :
    k * (n / k).choose r ≤ #G.edges := by
  classical
  let hfin := G.toHypergraph.finite_components (Set.toFinite _)
  let K : Finset (Set (Fin n)) := hfin.toFinset
  have hK_card : #K = k := by
    rw [componentCount_def, Hypergraph.componentCount_def, Set.ncard_eq_toFinset_card _ hfin]
      at hcomp
    exact hcomp
  have hC_two : ∀ C ∈ K, 2 ≤ C.ncard := fun C hCK ↦ by
    have hC : C ∈ G.toHypergraph.components := hfin.mem_toFinset.mp hCK
    have hpos : 1 ≤ C.ncard :=
      (Set.ncard_pos (Set.toFinite C)).mpr (G.toHypergraph.nonempty_of_mem_components hC)
    by_contra hlt2
    obtain ⟨u, rfl⟩ := Set.ncard_eq_one.mp (show C.ncard = 1 by omega)
    exact hnoiso u ((isIsolated_iff_singleton_mem_components (H := G) (by omega)).mpr hC)
  have hC_r : ∀ C ∈ K, r ≤ C.ncard := fun C hCK ↦
    G.toHypergraph.le_ncard_of_mem_components_of_two_le_ncard G.isUniform_toHypergraph
      (Set.toFinite _) (hfin.mem_toFinset.mp hCK) (hC_two C hCK)
  have hC_ind_ge : ∀ C ∈ K, r - 1 ≤ (G.toHypergraph.induce C).indepNum := fun C hCK ↦
    G.toHypergraph.sub_one_le_induce_indepNum_of_mem_components (by omega) G.isUniform_toHypergraph
      (Set.toFinite _) (hfin.mem_toFinset.mp hCK) (hC_two C hCK)
  have hind_lt : G.toHypergraph.indepNum < (r - 1) * k + 1 := by
    rw [G.toHypergraph_indepNum (by omega)]
    exact (isSubsetEdgeCover_iff_indepNum_lt (by omega)).mp hcov
  have hind_sum : ∑ C ∈ K, (G.toHypergraph.induce C).indepNum = G.toHypergraph.indepNum :=
    (G.toHypergraph.indepNum_eq_sum_components_induce (Set.toFinite _)
      (G.isUniform_toHypergraph.hasNonemptyEdges (by omega))).symm
  have hind_eq : ∀ C ∈ K, (G.toHypergraph.induce C).indepNum = r - 1 := by
    have hconst : ∑ _C ∈ K, (r - 1) = (r - 1) * k := by
      rw [sum_const, hK_card, smul_eq_mul, mul_comm]
    have hle_sum : ∑ C ∈ K, (G.toHypergraph.induce C).indepNum ≤ ∑ _C ∈ K, (r - 1) := by
      omega
    exact fun C hCK ↦
      ((Finset.sum_eq_sum_iff_of_le hC_ind_ge).mp (le_antisymm (sum_le_sum hC_ind_ge) hle_sum)
        C hCK).symm
  let fC : Set (Fin n) → Finset (Fin n) := fun C ↦ (Set.toFinite C).toFinset
  have hchoose_le : ∀ C ∈ K, C.ncard.choose r ≤ #(G.edges.filter (· ⊆ fC C)) := fun C hCK ↦ by
    have hcard_fC : #(fC C) = C.ncard := (Set.ncard_eq_toFinset_card C (Set.toFinite C)).symm
    rw [← hcard_fC, ← card_powersetCard]
    refine card_le_card fun e he ↦ ?_
    rcases mem_powersetCard.mp he with ⟨he_sub, he_card⟩
    refine mem_filter.mpr ⟨?_, he_sub⟩
    by_contra he_not
    have heV : (e : Set (Fin n)) ⊆ (G.toHypergraph.induce C).vertexSet := fun x hx ↦ by
      rw [Hypergraph.induce_vertexSet, toHypergraph_vertexSet]
      exact ⟨Set.mem_univ x, (Set.toFinite C).mem_toFinset.mp (he_sub hx)⟩
    have heI : (G.toHypergraph.induce C).IsStrongIndep (e : Set (Fin n)) := by
      rw [Hypergraph.isStrongIndep_iff]
      intro e' he' he'e
      rcases (Hypergraph.mem_induce_edgeSet_iff.mp he').1 |> (toHypergraph_edgeSet G ▸ ·) with
        ⟨f, hfG, rfl⟩
      have hfe : f ⊆ e := Finset.coe_subset.mp he'e
      have hEq : f = e := eq_of_subset_of_card_le hfe (by rw [G.edge_card f hfG, he_card])
      exact he_not (hEq ▸ hfG)
    have hle_ind :=
      (G.toHypergraph.induce C).ncard_le_indepNum_of_isStrongIndep (Set.toFinite _) heV heI
    rw [Set.ncard_coe_finset, he_card, hind_eq C hCK] at hle_ind
    omega
  have hdisj_edges :
      (K : Set (Set (Fin n))).PairwiseDisjoint (fun C ↦ G.edges.filter (· ⊆ fC C)) := by
    intro C₁ hC₁ C₂ hC₂ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    rcases mem_filter.mp he₁ with ⟨heG, heC₁⟩
    rcases mem_filter.mp he₂ with ⟨_, heC₂⟩
    obtain ⟨v, hve⟩ := card_pos.mp (show 0 < #e by rw [G.edge_card e heG]; omega)
    exact Set.disjoint_left.mp
      (G.toHypergraph.pairwiseDisjoint_components (hfin.mem_toFinset.mp hC₁)
        (hfin.mem_toFinset.mp hC₂) hne)
      ((Set.toFinite C₁).mem_toFinset.mp (heC₁ hve))
      ((Set.toFinite C₂).mem_toFinset.mp (heC₂ hve))
  have hsum_edges : ∑ C ∈ K, C.ncard.choose r ≤ #G.edges := by
    calc
      ∑ C ∈ K, C.ncard.choose r
        ≤ ∑ C ∈ K, #(G.edges.filter (· ⊆ fC C)) := sum_le_sum hchoose_le
      _ = #(K.biUnion fun C ↦ G.edges.filter (· ⊆ fC C)) := (card_biUnion hdisj_edges).symm
      _ ≤ #G.edges := card_le_card (biUnion_subset.mpr fun _ _ ↦ filter_subset _ _)
  have hsum_ncard : ∑ C ∈ K, C.ncard = k * (n / k) := by
    have huniv : K.biUnion fC = Finset.univ := by
      ext v
      simp only [fC, mem_biUnion, Set.Finite.mem_toFinset, mem_univ, iff_true]
      exact ⟨G.toHypergraph.componentOf v,
        hfin.mem_toFinset.mpr (G.toHypergraph.componentOf_mem_components (by simp)),
        G.toHypergraph.mem_componentOf_self (by simp)⟩
    have hdisj_fC : (K : Set (Set (Fin n))).PairwiseDisjoint fC := fun C₁ hC₁ C₂ hC₂ hne ↦
      Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ Set.disjoint_left.mp
        (G.toHypergraph.pairwiseDisjoint_components (hfin.mem_toFinset.mp hC₁)
          (hfin.mem_toFinset.mp hC₂) hne)
        ((Set.toFinite C₁).mem_toFinset.mp hv₁) ((Set.toFinite C₂).mem_toFinset.mp hv₂)
    rw [sum_congr rfl fun C _ ↦ Set.ncard_eq_toFinset_card C (Set.toFinite C),
      ← card_biUnion hdisj_fC, huniv, card_univ, Fintype.card_fin]
    exact (Nat.mul_div_cancel' hdvd).symm
  let φ : Fin k ≃ ↥K :=
    ((Fintype.equivFin ↥K).trans (finCongr (by rw [Fintype.card_coe, hK_card]))).symm
  let c : Fin k → ℕ := fun i ↦ (φ i).1.ncard
  have hc_sum : ∑ i : Fin k, c i = k * (n / k) := by
    rw [← hsum_ncard, ← Finset.sum_attach K]
    exact Fintype.sum_equiv φ (fun i ↦ c i) (fun x ↦ x.1.ncard) fun _ ↦ rfl
  have hc_choose_sum : ∑ i : Fin k, (c i).choose r = ∑ C ∈ K, C.ncard.choose r := by
    rw [← Finset.sum_attach K]
    exact Fintype.sum_equiv φ (fun i ↦ (c i).choose r) (fun x ↦ x.1.ncard.choose r) fun _ ↦ rfl
  have hconv := mul_choose_le_sum_choose_aux (r := r) (k := k) (q := n / k) (by omega)
    (∑ i : Fin k, (c i - n / k)) c (fun i ↦ hC_r (φ i).1 (φ i).2) hc_sum rfl
  exact hconv.trans (hc_choose_sum.le.trans hsum_edges)

/-- For integers `3 ≤ r`, `2 ≤ k`, and `(r - 1) * k + 1 + ((r - 1) * k - 1).choose (r - 1) ≤ n`
with `k ∣ n`, there exists a positive component count `1 ≤ m < k` such that
`dualTuranComp r n ((r - 1) * k + 1) m ≤ dualTuranComp r n ((r - 1) * k + 1) k`. -/
theorem dualTuranComp_lt_le_of_dvd {r k n : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k)
    (hn : (r - 1) * k + 1 + ((r - 1) * k - 1).choose (r - 1) ≤ n) (hdvd : k ∣ n) :
    ∃ m : ℕ, 1 ≤ m ∧ m < k ∧
      dualTuranComp r n ((r - 1) * k + 1) m ≤ dualTuranComp r n ((r - 1) * k + 1) k := by
  let k' := (r - 1) * k + 1
  have hkq : k * (n / k) = n := Nat.mul_div_cancel' hdvd
  have h2r1_k : 2 * (r - 1) ≤ (r - 1) * k := by
    rw [mul_comm 2 (r - 1)]; exact Nat.mul_le_mul_left (r - 1) hk
  have hle_ch : (r - 1) * k - 1 ≤ ((r - 1) * k - 1).choose (r - 1) :=
    le_choose_of_one_le_of_lt (by omega) (by omega)
  have h2rk : 2 * ((r - 1) * k) ≤ k * (n / k) := by omega
  have h2r_le_q : 2 * (r - 1) ≤ n / k :=
    Nat.le_of_mul_le_mul_left (show k * (2 * (r - 1)) ≤ k * (n / k) by linarith) (by omega)
  obtain ⟨H₀, hH₀_comp, hH₀_cov⟩ :=
    exists_componentCount_eq_and_isSubsetEdgeCover (by omega : 2 ≤ r) (by omega : r ≤ n / k) hdvd
  obtain ⟨G, hG_comp, hG_cov, hG_card⟩ :=
    exists_card_edges_eq_dualTuranComp ⟨H₀, hH₀_comp, hH₀_cov⟩
  by_cases hiso : ∃ u : Fin n, IsIsolated G u
  · have hrk' : r < k' := by dsimp only [k']; omega
    have hnk' : k' + (k' - 2).choose (r - 1) ≤ n := by
      have hk'2 : k' - 2 = (r - 1) * k - 1 := by dsimp only [k']; omega
      rw [hk'2]; exact hn
    obtain ⟨G_opt, hopt_cov, hopt_card⟩ :=
      exists_isSubsetEdgeCover_card_edges_eq_dualTuranNumber (r := r) (n := n) (k := k') hrk'.le
    have hne_fin : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let m := componentCount G_opt
    have hm1 : 1 ≤ m := one_le_componentCount G_opt
    have hm_le_div : m ≤ (k' - 1) / (r - 1) :=
      componentCount_le_of_card_edges_eq_dualTuranNumber (by omega) hrk'
        (by rw [Fintype.card_fin]; exact hnk') hopt_cov
        (by simpa [Fintype.card_fin] using hopt_card)
    have hdiv_eq : (k' - 1) / (r - 1) = k := by
      have hk'1 : k' - 1 = (r - 1) * k := by dsimp only [k']; omega
      rw [hk'1, Nat.mul_div_right k (by omega)]
    have hm_le_k : m ≤ k := hm_le_div.trans_eq hdiv_eq
    have hcomp_m_le : dualTuranComp r n k' m ≤ dualTuranNumber r n k' := by
      have hle := dualTuranComp_le_card_edges (G := G_opt) rfl hopt_cov
      rwa [Fintype.card_fin, hopt_card] at hle
    have hle_G : dualTuranNumber r n k' ≤ #G.edges := by
      simpa [Fintype.card_fin] using dualTuranNumber_le_card_edges hG_cov
    have hne_G : #G.edges ≠ dualTuranNumber r n k' := fun hEq ↦ by
      rcases hiso with ⟨u, hu⟩
      exact not_isIsolated_of_card_edges_eq_dualTuranNumber (by omega) hrk'
        (by rw [Fintype.card_fin]; exact hnk') hG_cov
        (by simpa [Fintype.card_fin] using hEq) u hu
    have hG_card' : #G.edges = dualTuranComp r n k' k := hG_card
    have hlt_comp : dualTuranComp r n k' m < dualTuranComp r n k' k := by omega
    have hmk : m ≠ k := fun hEq ↦ (hlt_comp.ne (hEq ▸ rfl))
    exact ⟨m, hm1, by omega, hlt_comp.le⟩
  · push Not at hiso
    have hG_ge := mul_choose_le_card_edges_of_no_isolated hr hdvd hG_comp hG_cov hiso
    have h1_le := dualTuranComp_one_le_mul_choose hr hk hn hdvd
    exact ⟨1, le_rfl, hk, h1_le.trans (hG_card ▸ hG_ge)⟩

/-- Boundary counterexample at `r = 3, k = 1, n = 3`: all arithmetic hypotheses
`3 ≤ r`, `1 ≤ k`, `(r - 1) * k + 1 + ((r - 1) * k - 1).choose (r - 1) ≤ n`, and `k ∣ n` hold and
a `1`-component `3`-subset edge cover exists on `Fin 3`, yet no positive component count `1 ≤ m < 1`
exists and no `3`-uniform hypergraph on `Fin 3` has fewer than `1` connected component. -/
theorem dualTuranComp_not_better_counterexample_k_one :
    3 ≤ 3 ∧ 1 ≤ 1 ∧ (3 - 1) * 1 + 1 + ((3 - 1) * 1 - 1).choose (3 - 1) ≤ 3 ∧ (1 : ℕ) ∣ 3 ∧
      (∃ G : UniformHypergraph 3 (Fin 3),
        componentCount G = 1 ∧ IsSubsetEdgeCover ((3 - 1) * 1 + 1) G) ∧
      (¬ ∃ m : ℕ, 1 ≤ m ∧ m < 1 ∧
        dualTuranComp 3 3 ((3 - 1) * 1 + 1) m ≤ dualTuranComp 3 3 ((3 - 1) * 1 + 1) 1) ∧
      ∀ m : ℕ, m < 1 → ¬ ∃ G : UniformHypergraph 3 (Fin 3), componentCount G = m := by
  refine ⟨le_rfl, le_rfl, by decide, one_dvd 3, ?_, ?_, ?_⟩
  · exact exists_componentCount_eq_and_isSubsetEdgeCover (by decide) (by decide) (one_dvd 3)
  · rintro ⟨m, hm1, hmk, _⟩
    omega
  · rintro m hm ⟨G, hGc⟩
    have h1 : 1 ≤ componentCount G := one_le_componentCount G
    omega

/-- Intended-domain witness at `r = 3, k = 2, n = 10`: all hypotheses of
`dualTuranComp_lt_le_of_dvd` hold, `dualTuranComp 3 10 5 2 = 20`, and
`dualTuranComp 3 10 5 1 ≤ 20`. -/
theorem dualTuranComp_three_ten_five_witness :
    (3 - 1) * 2 + 1 + ((3 - 1) * 2 - 1).choose (3 - 1) ≤ 10 ∧ (2 : ℕ) ∣ 10 ∧
      dualTuranComp 3 10 5 2 = 20 ∧ dualTuranComp 3 10 5 1 ≤ dualTuranComp 3 10 5 2 := by
  have h2 : dualTuranComp 3 10 5 2 = 20 := by
    have heven := dualTuranComp_three_five_two_even (m := 5) (by decide)
    norm_num at heven ⊢
    exact heven
  obtain ⟨m, hm1, hm2, hle⟩ :=
    dualTuranComp_lt_le_of_dvd (r := 3) (k := 2) (n := 10) (by decide) (by decide) (by decide)
      (by decide)
  have hm_eq : m = 1 := by omega
  subst hm_eq
  exact ⟨by decide, by decide, h2, hle⟩

end DisconnectedNotBetter

/-! ### Section 3 Component-Constrained `3`-Graph Densities (Line 338) -/

section ThreeFiveDensities

private lemma six_mul_choose_three (a : ℕ) :
    6 * a.choose 3 = a * (a - 1) * (a - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose a 3
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Nat.sub_zero, show (3 : ℕ).factorial = 6 by decide] at h
  linarith

private lemma cast_choose_three {N : ℕ} (hN : 2 ≤ N) :
    (N.choose 3 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / 6 := by
  have hnat : ((6 * N.choose 3 : ℕ) : ℝ) = ((N * (N - 1) * (N - 2) : ℕ) : ℝ) :=
    by exact_mod_cast six_mul_choose_three N
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (show 1 ≤ N by omega),
    Nat.cast_sub hN, Nat.cast_one] at hnat
  linarith

/-- The `2`-component `K_5^{(3)}` dual Turán density equals `1 / 4`:
`dualTuranCompDensity 3 5 2 = 1 / 4`. -/
theorem dualTuranCompDensity_three_five_two :
    dualTuranCompDensity 3 5 2 = 1 / 4 := by
  have hsub :=
    (tendsto_dualTuranComp_div_choose (r := 3) (k := 5) (m := 2) (by decide) (by decide)
      (by decide)).comp (tendsto_atTop_atTop (f := fun m : ℕ ↦ 2 * m) |>.mpr
        fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
  have h0 : Tendsto (fun m : ℕ ↦ (2 : ℝ) / (m : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hquot := (tendsto_const_nhds (x := (1 : ℝ)).sub h0).div
    (tendsto_const_nhds (x := (4 : ℝ)).sub h0) (by norm_num)
  rw [show ((1 : ℝ) - 0) / ((4 : ℝ) - 0) = 1 / 4 by norm_num] at hquot
  refine tendsto_nhds_unique hsub (hquot.congr' ?_)
  filter_upwards [eventually_ge_atTop 3] with m hm
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  dsimp only [Pi.div_apply, Function.comp_apply]
  rw [dualTuranComp_three_five_two_even hm, Nat.cast_mul, Nat.cast_ofNat,
    cast_choose_three (by omega), cast_choose_three (by omega)]
  push_cast
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have h4m : (4 : ℝ) - 2 / (m : ℝ) ≠ 0 := by
    have : 2 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    linarith
  have hden_rhs : 2 * (m : ℝ) * (2 * (m : ℝ) - 1) * (2 * (m : ℝ) - 2) / 6 ≠ 0 :=
    (div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by norm_num)).ne'
  rw [div_eq_div_iff h4m hden_rhs]
  field_simp [hm0]
  ring

/-- Complementary primal `2`-component `K_5^{(3)}`-free asymptotic edge density:
`1 - dualTuranCompDensity 3 5 2 = 3 / 4`. -/
theorem one_sub_dualTuranCompDensity_three_five_two :
    1 - dualTuranCompDensity 3 5 2 = 3 / 4 := by
  rw [dualTuranCompDensity_three_five_two]; norm_num

/-- Disproof of the literal dual-density value `3 / 4`:
`dualTuranCompDensity 3 5 2 ≠ 3 / 4`. -/
theorem dualTuranCompDensity_three_five_two_ne_three_fourths :
    dualTuranCompDensity 3 5 2 ≠ 3 / 4 := by
  rw [dualTuranCompDensity_three_five_two]; norm_num

/-- The `3`-component `K_5^{(3)}` dual Turán density equals `1`:
`dualTuranCompDensity 3 5 3 = 1`. -/
theorem dualTuranCompDensity_three_five_three :
    dualTuranCompDensity 3 5 3 = 1 := by
  refine dualTuranCompDensity_eq_of_tendsto ?_
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hprod := (tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_const_nhds (x := (3 : ℝ)).mul h0)
    ).mul ((tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_const_nhds (x := (4 : ℝ)).mul h0)).div
      (tendsto_const_nhds (x := (1 : ℝ)).sub h0) (by norm_num))
  rw [show ((1 : ℝ) - 3 * 0) * (((1 : ℝ) - 4 * 0) / ((1 : ℝ) - 0)) = 1 by norm_num] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 6] with n hn
  have hnR : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  dsimp only [Pi.div_apply]
  rw [dualTuranComp_three_five_three hn, cast_choose_three (by omega),
    cast_choose_three (by omega), Nat.cast_sub (by omega : 2 ≤ n)]
  push_cast
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have h1n : (1 : ℝ) - 1 / (n : ℝ) ≠ 0 := by
    have : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  field_simp [hn0, hn1, hn2, h1n]
  ring

/-- Monotonicity between the `2`-component and `3`-component `K_5^{(3)}` dual Turán densities:
`dualTuranCompDensity 3 5 2 ≤ dualTuranCompDensity 3 5 3`. -/
theorem dualTuranCompDensity_three_five_two_le_three :
    dualTuranCompDensity 3 5 2 ≤ dualTuranCompDensity 3 5 3 := by
  rw [dualTuranCompDensity_three_five_two, dualTuranCompDensity_three_five_three]
  norm_num

/-- For every realizable disconnected component count `2 ≤ m ≤ 3` at `r = 3, k = 5`,
`dualTuranCompDensity 3 5 2 ≤ dualTuranCompDensity 3 5 m`. -/
theorem dualTuranCompDensity_three_five_two_le_of_le_three {m : ℕ} (hm2 : 2 ≤ m) (hm3 : m ≤ 3) :
    dualTuranCompDensity 3 5 2 ≤ dualTuranCompDensity 3 5 m := by
  rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl
  · exact le_rfl
  · exact dualTuranCompDensity_three_five_two_le_three

end ThreeFiveDensities

/-! ### Singleton Density Bounds and Multiset Averaging (`\eqref{equation:general}`,
) -/

section AverageInequalities

private lemma two_mul_choose_two (a : ℕ) :
    2 * a.choose 2 = a * (a - 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose a 2
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
    show (2 : ℕ).factorial = 2 by decide] at h
  linarith

private lemma cast_choose_two {N : ℕ} (hN : 1 ≤ N) :
    (N.choose 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  have hnat : ((2 * N.choose 2 : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) :=
    by exact_mod_cast two_mul_choose_two N
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hN, Nat.cast_one] at hnat
  linarith

private lemma isAdmissibleSeq_three_singleton {s : ℕ} (hs : 2 ≤ s) :
    IsAdmissibleSeq 3 {s} :=
  isAdmissibleSeq_iff.mpr
    ⟨fun x hx ↦ Or.inr (by rw [Multiset.mem_singleton.mp hx]; omega),
      s, Multiset.mem_singleton_self s, by omega⟩

/-- For `2 ≤ r` and `r - 1 ≤ l`, `1 / (l.choose (r - 1) : ℝ) ≤ dualTuranDensity r (l + 1)`. -/
theorem one_div_choose_le_dualTuranDensity_add_one {r l : ℕ} (hr : 2 ≤ r) (hl : r - 1 ≤ l) :
    1 / (l.choose (r - 1) : ℝ) ≤ dualTuranDensity r (l + 1) := by
  rcases eq_or_lt_of_le hl with hEq | hlt
  · rw [← hEq, Nat.choose_self, Nat.cast_one, div_one, Nat.sub_add_cancel (by omega),
      dualTuranDensity_self (by omega)]
  · simpa using one_div_choose_le_dualTuranDensity hr (show r < l + 1 by omega)

/-- For `3 ≤ r` and `r - 1 ≤ l`,
`dualTuranDensity r (l + 1) ≤ dualTuranSeqDensity r {l}`. -/
theorem dualTuranDensity_add_one_le_dualTuranSeqDensity_singleton {r l : ℕ} (hr : 3 ≤ r)
    (hl : r - 1 ≤ l) :
    dualTuranDensity r (l + 1) ≤ dualTuranSeqDensity r {l} := by
  have hadm : IsAdmissibleSeq r {l} :=
    isAdmissibleSeq_iff.mpr ⟨fun s hs ↦ Or.inr (by rw [Multiset.mem_singleton.mp hs]; exact hl),
      l, Multiset.mem_singleton_self l, hl⟩
  refine le_of_tendsto_of_tendsto
    (tendsto_dualTuranNumber_div_choose (r := r) (k := l + 1) (by omega))
    (tendsto_dualTuranSeq_div_choose hr hadm) ?_
  filter_upwards [eventually_ge_atTop (max r (l + 1))] with n hn
  obtain ⟨H, hHseq, hHcard⟩ := exists_card_edges_eq_dualTuranSeq (S := {l})
    (exists_indepSeq_eq_singleton (by omega) hl hn)
  have hHind : H.indepNum = l := ((indepSeq_eq_singleton_iff (by omega)).mp hHseq).2
  have hcov : IsSubsetEdgeCover (l + 1) H :=
    (isSubsetEdgeCover_iff_indepNum_lt (by omega)).mpr (by omega)
  have hle : dualTuranNumber r n (l + 1) ≤ dualTuranSeq r {l} n := by
    rw [← hHcard]
    simpa [Fintype.card_fin] using dualTuranNumber_le_card_edges hcov
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)

/-- For `3 ≤ r` and `r - 1 ≤ l`,
`dualTuranSeqDensity r {l} ≤ ((r - 1 : ℝ) / (l : ℝ)) ^ (r - 1)`. -/
theorem dualTuranSeqDensity_singleton_le_div_pow {r l : ℕ} (hr : 3 ≤ r) (hl : r - 1 ≤ l) :
    dualTuranSeqDensity r {l} ≤ ((r - 1 : ℝ) / (l : ℝ)) ^ (r - 1) := by
  obtain ⟨ub, hub, hG⟩ := exists_isConnected_indepNum_eq_eventually_card_le hr hl
  refine le_of_tendsto_of_tendsto (tendsto_dualTuranSeq_singleton_div_choose (by omega) hl) hub ?_
  filter_upwards [eventually_ge_atTop (2 * l)] with n hn
  obtain ⟨G, hconn, hind, hle⟩ := hG n hn
  have hseq : indepSeq G = {l} := (indepSeq_eq_singleton_iff (by omega)).mpr ⟨hconn, hind⟩
  have hseq_le : dualTuranSeq r {l} n ≤ #G.edges := by
    simpa [Fintype.card_fin] using dualTuranSeq_le_card_edges hseq
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hseq_le) (by positivity)).trans hle

/-- For `3 ≤ r` and `r - 1 ≤ l`,
`dualTuranSeqDensity r {l} ≤ (r - 1 : ℝ) ^ 2 / (l : ℝ) ^ 2`. -/
theorem dualTuranSeqDensity_singleton_le_sq_div_sq {r l : ℕ} (hr : 3 ≤ r) (hl : r - 1 ≤ l) :
    dualTuranSeqDensity r {l} ≤ (r - 1 : ℝ) ^ 2 / (l : ℝ) ^ 2 :=
  (dualTuranSeqDensity_singleton_le_div_pow hr hl).trans (div_pow_sub_one_le_sq_div_sq hr hl)

/-- For every integer `2 ≤ l`,
`1 / (l.choose 2 : ℝ) ≤ dualTuranDensity 3 (l + 1) ≤ dualTuranSeqDensity 3 {l} ≤ 4 / (l : ℝ) ^ 2`.
-/
theorem inv_choose_le_dualTuranDensity_le_dualTuranSeqDensity_le_four_div_sq {l : ℕ} (hl : 2 ≤ l) :
    1 / (l.choose 2 : ℝ) ≤ dualTuranDensity 3 (l + 1) ∧
      dualTuranDensity 3 (l + 1) ≤ dualTuranSeqDensity 3 {l} ∧
      dualTuranSeqDensity 3 {l} ≤ 4 / (l : ℝ) ^ 2 := by
  refine ⟨one_div_choose_le_dualTuranDensity_add_one (r := 3) (by decide) hl,
    dualTuranDensity_add_one_le_dualTuranSeqDensity_singleton (by decide) hl, ?_⟩
  have h := dualTuranSeqDensity_singleton_le_sq_div_sq (r := 3) (by decide) hl
  norm_num at h ⊢
  exact h

/-- For every integer `1 ≤ m`,
`dualTuranSeqDensity 3 (Multiset.replicate m 2) = 1 / (m : ℝ) ^ 2`. -/
theorem dualTuranSeqDensity_three_replicate_two {m : ℕ} (hm : 1 ≤ m) :
    dualTuranSeqDensity 3 (Multiset.replicate m 2) = 1 / (m : ℝ) ^ 2 := by
  have hne : Multiset.replicate m 2 ≠ 0 := by
    intro h0
    have hcard := congrArg Multiset.card h0
    rw [Multiset.card_replicate, Multiset.card_zero] at hcard
    omega
  have hge : ∀ s ∈ Multiset.replicate m 2, 3 - 1 ≤ s := fun s hs ↦ by
    rw [Multiset.eq_of_mem_replicate hs]
  rw [dualTuranSeqDensity_eq_sum_rpow (r := 3) (by decide) hne hge, Multiset.map_replicate,
    dualTuranSeqDensity_three_two, Real.one_rpow, Multiset.sum_replicate, nsmul_eq_mul, mul_one]
  push_cast
  rw [show -(3 : ℝ) + 1 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg m),
    Real.rpow_natCast, one_div]

/-- For every natural number `c`,
`dualTuranSeqDensity 3 ({3} + Multiset.replicate c 2) =
((c : ℝ) + (dualTuranSeqDensity 3 {3}) ^ (-1 / 2)) ^ (-2)`. -/
theorem dualTuranSeqDensity_three_add_replicate_two (c : ℕ) :
    dualTuranSeqDensity 3 ({3} + Multiset.replicate c 2) =
      ((c : ℝ) + (dualTuranSeqDensity 3 {3}) ^ (-(1 : ℝ) / 2)) ^ (-(2 : ℝ)) := by
  let S : Multiset ℕ := {3} + Multiset.replicate c 2
  have hne : S ≠ 0 := by
    intro h0
    have hmem : 3 ∈ S := Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self 3))
    rw [h0] at hmem
    exact Multiset.notMem_zero 3 hmem
  have hge : ∀ s ∈ S, 3 - 1 ≤ s := fun s hs ↦ by
    rcases Multiset.mem_add.mp hs with h1 | h2
    · rw [Multiset.mem_singleton.mp h1]; decide
    · rw [Multiset.eq_of_mem_replicate h2]
  rw [dualTuranSeqDensity_eq_sum_rpow (r := 3) (by decide) hne hge]
  simp only [S, Multiset.map_add, Multiset.map_singleton, Multiset.map_replicate,
    dualTuranSeqDensity_three_two, Real.one_rpow, Multiset.sum_add, Multiset.sum_singleton,
    Multiset.sum_replicate, nsmul_eq_mul, mul_one]
  push_cast
  rw [show -(1 : ℝ) / ((3 : ℝ) - 1) = -(1 : ℝ) / 2 by norm_num,
    show -(3 : ℝ) + 1 = -(2 : ℝ) by norm_num, add_comm]

/-- For every integer `2 ≤ l`, replacing `{l + 1} + Multiset.replicate (l - 1) 1` by `l` copies of
`2` strictly decreases the `3`-uniform independence-sequence dual Turán density:
`dualTuranSeqDensity 3 (Multiset.replicate l 2) <
dualTuranSeqDensity 3 ({l + 1} + Multiset.replicate (l - 1) 1)`. -/
theorem dualTuranSeqDensity_replicate_two_lt_add_replicate_one {l : ℕ} (hl : 2 ≤ l) :
    dualTuranSeqDensity 3 (Multiset.replicate l 2) <
      dualTuranSeqDensity 3 ({l + 1} + Multiset.replicate (l - 1) 1) := by
  rw [dualTuranSeqDensity_add_replicate_one (by decide)
    (isAdmissibleSeq_three_singleton (by omega)) (l - 1),
    dualTuranSeqDensity_three_replicate_two (by omega)]
  have hbd := inv_choose_le_dualTuranDensity_le_dualTuranSeqDensity_le_four_div_sq
    (l := l + 1) (by omega)
  have hlR : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hch : ((l + 1).choose 2 : ℝ) = ((l : ℝ) + 1) * (l : ℝ) / 2 := by
    rw [cast_choose_two (by omega)]
    push_cast
    ring
  have hch_pos : 0 < ((l + 1).choose 2 : ℝ) := by rw [hch]; positivity
  have hch_lt_sq : ((l + 1).choose 2 : ℝ) < (l : ℝ) ^ 2 := by rw [hch]; nlinarith
  exact (one_div_lt_one_div_of_lt hch_pos hch_lt_sq).trans_le (hbd.1.trans hbd.2.1)

/-- For every integer `2 ≤ l`, replacing `{l + 2} + Multiset.replicate (l - 1) 1` by
`{3} + Multiset.replicate (l - 1) 2` strictly decreases the `3`-uniform independence-sequence dual
Turán density:
`dualTuranSeqDensity 3 ({3} + Multiset.replicate (l - 1) 2) <
dualTuranSeqDensity 3 ({l + 2} + Multiset.replicate (l - 1) 1)`. -/
theorem dualTuranSeqDensity_three_add_replicate_two_lt_add_replicate_one {l : ℕ} (hl : 2 ≤ l) :
    dualTuranSeqDensity 3 ({3} + Multiset.replicate (l - 1) 2) <
      dualTuranSeqDensity 3 ({l + 2} + Multiset.replicate (l - 1) 1) := by
  rw [dualTuranSeqDensity_add_replicate_one (by decide)
    (isAdmissibleSeq_three_singleton (by omega)) (l - 1),
    dualTuranSeqDensity_three_add_replicate_two (l - 1)]
  have hbd_rhs :=
    inv_choose_le_dualTuranDensity_le_dualTuranSeqDensity_le_four_div_sq (l := l + 2) (by omega)
  have hbd_3 :=
    inv_choose_le_dualTuranDensity_le_dualTuranSeqDensity_le_four_div_sq (l := 3) (by decide)
  have ht3_pos : 0 < dualTuranSeqDensity 3 {3} :=
    dualTuranSeqDensity_singleton_pos (r := 3) (s := 3) (by decide) (by decide)
  have ht3_le : dualTuranSeqDensity 3 {3} ≤ 4 / 9 := by
    have h := hbd_3.2.2
    norm_num at h
    exact h
  have hfour_ninths : (4 / 9 : ℝ) ^ (-(1 : ℝ) / 2) = 3 / 2 := by
    have hsq : (4 / 9 : ℝ) = (2 / 3 : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [hsq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
      show (2 : ℝ) * (-(1 : ℝ) / 2) = -((1 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2 / 3), Real.rpow_natCast]
    norm_num
  have hrpow_ge : (3 / 2 : ℝ) ≤ (dualTuranSeqDensity 3 {3}) ^ (-(1 : ℝ) / 2) := by
    rw [← hfour_ninths]
    exact Real.rpow_le_rpow_of_nonpos ht3_pos ht3_le (by norm_num)
  have hlR : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hsub_cast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hbase_ge : (2 * (l : ℝ) + 1) / 2 ≤
      ((l - 1 : ℕ) : ℝ) + (dualTuranSeqDensity 3 {3}) ^ (-(1 : ℝ) / 2) := by
    rw [hsub_cast]; linarith
  have hbase_pos : 0 < (2 * (l : ℝ) + 1) / 2 := by linarith
  have hlhs_le :
      (((l - 1 : ℕ) : ℝ) + (dualTuranSeqDensity 3 {3}) ^ (-(1 : ℝ) / 2)) ^ (-(2 : ℝ)) ≤
        4 / (2 * (l : ℝ) + 1) ^ 2 := by
    calc
      (((l - 1 : ℕ) : ℝ) + (dualTuranSeqDensity 3 {3}) ^ (-(1 : ℝ) / 2)) ^ (-(2 : ℝ))
        ≤ ((2 * (l : ℝ) + 1) / 2) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hbase_pos hbase_ge (by norm_num)
      _ = 4 / (2 * (l : ℝ) + 1) ^ 2 := by
          rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hbase_pos.le,
            Real.rpow_natCast]
          have hne : 2 * (l : ℝ) + 1 ≠ 0 := by linarith
          field_simp [hne]
          ring
  have hch : ((l + 2).choose 2 : ℝ) = ((l : ℝ) + 2) * ((l : ℝ) + 1) / 2 := by
    rw [cast_choose_two (by omega)]
    push_cast
    ring
  have hstrict : 4 / (2 * (l : ℝ) + 1) ^ 2 < 1 / ((l + 2).choose 2 : ℝ) := by
    rw [hch]
    have hden1 : 0 < (2 * (l : ℝ) + 1) ^ 2 := by positivity
    have hden2 : 0 < ((l : ℝ) + 2) * ((l : ℝ) + 1) / 2 := by positivity
    rw [div_lt_div_iff₀ hden1 hden2, one_mul]
    nlinarith [sq_nonneg ((l : ℝ) - 2)]
  exact (hlhs_le.trans_lt hstrict).trans_le (hbd_rhs.1.trans hbd_rhs.2.1)

end AverageInequalities

/-! ### Exact Disconnected `3`-Graph Dual Turán Densities -/

section DisconnectedThreeGraph

private lemma isAdmissibleSeq_three_replicate_two {m : ℕ} (hm : 1 ≤ m) :
    IsAdmissibleSeq 3 (Multiset.replicate m 2) :=
  isAdmissibleSeq_iff.mpr
    ⟨fun x hx ↦ Or.inr (by rw [Multiset.eq_of_mem_replicate hx]),
      2, Multiset.mem_replicate.mpr ⟨by omega, rfl⟩, by decide⟩

private lemma eq_replicate_two_of_sum_le_two_mul_card {M : Multiset ℕ}
    (hge : ∀ x ∈ M, 2 ≤ x) (hsum : M.sum ≤ 2 * M.card) :
    M = Multiset.replicate M.card 2 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a M ih =>
    have ha : 2 ≤ a := hge a (Multiset.mem_cons_self a M)
    have hM : ∀ x ∈ M, 2 ≤ x := fun x hx ↦ hge x (Multiset.mem_cons_of_mem hx)
    have hM_sum : 2 * M.card ≤ M.sum := by
      simpa [mul_comm] using Multiset.card_nsmul_le_sum hM
    rw [Multiset.sum_cons, Multiset.card_cons] at hsum
    have ha2 : a = 2 := by omega
    have hM_le : M.sum ≤ 2 * M.card := by omega
    rw [Multiset.card_cons, Multiset.replicate_succ, ha2, ← ih hM hM_le]

private lemma exists_three_le_of_two_mul_card_lt_sum {M : Multiset ℕ}
    (hsum : 2 * M.card < M.sum) :
    ∃ s ∈ M, 3 ≤ s := by
  by_contra hno
  push Not at hno
  have hle : M.sum ≤ M.card • 2 :=
    Multiset.sum_le_card_nsmul M 2 fun x hx ↦ Nat.lt_succ_iff.mp (hno x hx)
  rw [smul_eq_mul, mul_comm] at hle
  omega

private lemma split_filter_ne_one (S : Multiset ℕ) :
    S = S.filter (· ≠ 1) + Multiset.replicate (S.count 1) 1 := by
  ext x
  rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
  by_cases hx : x = 1
  · subst hx; simp
  · simp [hx, Ne.symm hx]

private lemma exists_smaller_count_one_of_le_add_two {S A' : Multiset ℕ} {s c₁ : ℕ}
    (hsplit : S = (s ::ₘ A') + Multiset.replicate c₁ 1) (hA'_ge : ∀ x ∈ A', 2 ≤ x)
    (hs3 : 3 ≤ s) (hs_le : s ≤ c₁ + 2) :
    ∃ S' : Multiset ℕ,
      S'.card = S.card ∧ S'.sum = S.sum ∧ IsAdmissibleSeq 3 S' ∧ S'.count 1 < c₁ ∧
        dualTuranSeqDensity 3 S' < dualTuranSeqDensity 3 S := by
  let l := s - 1
  have hl2 : 2 ≤ l := by omega
  have hsl : s = l + 1 := by omega
  have hl_le : l - 1 ≤ c₁ := by omega
  let R : Multiset ℕ := A' + Multiset.replicate (c₁ - (l - 1)) 1
  let S₁ : Multiset ℕ := {l + 1} + Multiset.replicate (l - 1) 1
  let S₂ : Multiset ℕ := Multiset.replicate l 2
  have hS_decomp : S = S₁ + R := by
    rw [hsplit, hsl, ← Multiset.singleton_add]
    dsimp only [S₁, R]
    have hrep : Multiset.replicate c₁ 1 =
        Multiset.replicate (l - 1) 1 + Multiset.replicate (c₁ - (l - 1)) 1 := by
      rw [← Multiset.replicate_add, Nat.add_sub_cancel' hl_le]
    rw [hrep]
    abel
  let S' : Multiset ℕ := S₂ + R
  have hS₁_adm : IsAdmissibleSeq 3 S₁ :=
    (isAdmissibleSeq_three_singleton (by omega)).add_replicate_one (l - 1)
  have hS₂_adm : IsAdmissibleSeq 3 S₂ := isAdmissibleSeq_three_replicate_two (by omega)
  have hR_mem : ∀ x ∈ R, x = 1 ∨ 3 - 1 ≤ x := fun x hx ↦ by
    rcases Multiset.mem_add.mp hx with hxA' | hx1
    · exact Or.inr (hA'_ge x hxA')
    · exact Or.inl (Multiset.eq_of_mem_replicate hx1)
  have hA'_no1 : A'.count 1 = 0 := Multiset.count_eq_zero.mpr fun h1 ↦ by
    have := hA'_ge 1 h1; omega
  refine ⟨S', ?_, ?_, hS₂_adm.add hR_mem, ?_, ?_⟩
  · rw [hS_decomp]
    simp only [S', S₁, S₂, R, Multiset.card_add, Multiset.card_singleton, Multiset.card_replicate]
    omega
  · rw [hS_decomp]
    simp only [S', S₁, S₂, R, Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_replicate,
      smul_eq_mul, mul_one]
    omega
  · have hS₂_no1 : S₂.count 1 = 0 :=
      Multiset.count_eq_zero.mpr fun h ↦ absurd (Multiset.eq_of_mem_replicate h) (by decide)
    simp only [S', R, Multiset.count_add, Multiset.count_replicate_self, hS₂_no1, hA'_no1]
    omega
  · rw [hS_decomp]
    exact dualTuranSeqDensity_add_lt_of_lt (by decide) hS₁_adm hS₂_adm hR_mem
      (dualTuranSeqDensity_replicate_two_lt_add_replicate_one hl2)

/-- The unconstrained `K_4^{(3)}` dual Turán density equals the connected independence-`3`
sequence density: `dualTuranDensity 3 4 = dualTuranSeqDensity 3 {3}`. -/
theorem dualTuranDensity_three_four_eq_dualTuranSeqDensity_three_three :
    dualTuranDensity 3 4 = dualTuranSeqDensity 3 {3} := by
  rw [dualTuranDensity_eq_dualTuranCompDensity_one (r := 3) (k := 4)
    (by decide) (by decide) (by decide)]
  have hleast := isLeast_dualTuranCompDensity_three (k := 4) (m := 1) (by decide) (by decide)
  refine le_antisymm ?_ ?_
  · exact hleast.2 ⟨{3}, Multiset.card_singleton 3, Multiset.sum_singleton 3,
      isAdmissibleSeq_three_singleton (by decide), rfl⟩
  · rcases hleast.1 with ⟨S, hcard, hsum, _, hEq⟩
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hcard
    rw [Multiset.sum_singleton] at hsum
    have ha3 : a = 3 := hsum
    subst ha3
    exact hEq.le

private lemma split_filter_ne_one_props {S : Multiset ℕ} {c₁ : ℕ} (hadm : IsAdmissibleSeq 3 S)
    (hc₁ : S.count 1 = c₁) :
    ∃ A : Multiset ℕ, S = A + Multiset.replicate c₁ 1 ∧ (∀ x ∈ A, 2 ≤ x) ∧
      A.card + c₁ = S.card ∧ A.sum + c₁ = S.sum := by
  let A := S.filter (· ≠ 1)
  have hsplit : S = A + Multiset.replicate c₁ 1 := hc₁ ▸ split_filter_ne_one S
  have hA_ge : ∀ x ∈ A, 2 ≤ x := fun x hx ↦ by
    rcases Multiset.mem_filter.mp hx with ⟨hxS, hne1⟩
    exact ((isAdmissibleSeq_iff.mp hadm).1 x hxS).resolve_left hne1
  have hcard : A.card + c₁ = S.card := by
    have h := congrArg Multiset.card hsplit
    rw [Multiset.card_add, Multiset.card_replicate] at h
    exact h.symm
  have hsum : A.sum + c₁ = S.sum := by
    have h := congrArg Multiset.sum hsplit
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at h
    exact h.symm
  exact ⟨A, hsplit, hA_ge, hcard, hsum⟩

private lemma exists_cons_of_two_mul_card_lt {A : Multiset ℕ} (hA_ge : ∀ x ∈ A, 2 ≤ x)
    (hlt : 2 * A.card < A.sum) :
    ∃ (s : ℕ) (A' : Multiset ℕ), A = s ::ₘ A' ∧ 3 ≤ s ∧ (∀ x ∈ A', 2 ≤ x) ∧
      2 * A'.card ≤ A'.sum ∧ A.card = A'.card + 1 ∧ A.sum = s + A'.sum := by
  obtain ⟨s, hsA, hs3⟩ := exists_three_le_of_two_mul_card_lt_sum hlt
  obtain ⟨A', hA'⟩ := Multiset.exists_cons_of_mem hsA
  have hA'_ge : ∀ x ∈ A', 2 ≤ x := fun x hx ↦ hA_ge x (hA' ▸ Multiset.mem_cons_of_mem hx)
  refine ⟨s, A', hA', hs3, hA'_ge, by simpa [mul_comm] using Multiset.card_nsmul_le_sum hA'_ge,
    by rw [hA', Multiset.card_cons], by rw [hA', Multiset.sum_cons]⟩

private lemma dualTuranSeqDensity_replicate_two_le_of_card_sum {m : ℕ} :
    ∀ (c₁ : ℕ) (S : Multiset ℕ),
      S.card = m → S.sum = 2 * m → IsAdmissibleSeq 3 S → S.count 1 = c₁ →
        dualTuranSeqDensity 3 (Multiset.replicate m 2) ≤ dualTuranSeqDensity 3 S := by
  intro c₁
  induction c₁ using Nat.strong_induction_on with
  | ind c₁ ih =>
    intro S hcard hsum hadm hc₁
    obtain ⟨A, hsplit, hA_ge, hA_card, hA_sum⟩ := split_filter_ne_one_props hadm hc₁
    by_cases hc₁0 : c₁ = 0
    · subst hc₁0
      rw [Multiset.replicate_zero, add_zero] at hsplit
      rw [hsplit, eq_replicate_two_of_sum_le_two_mul_card hA_ge (by omega),
        show A.card = m by omega]
    · obtain ⟨s, A', hA', hs3, hA'_ge, hA'_sum_ge, hA'_card, hA'_sum⟩ :=
        exists_cons_of_two_mul_card_lt hA_ge (by omega)
      obtain ⟨S', hS'_card, hS'_sum, hS'_adm, hS'_lt, hlt_dens⟩ :=
        exists_smaller_count_one_of_le_add_two (hA' ▸ hsplit) hA'_ge hs3 (by omega)
      exact (ih (S'.count 1) hS'_lt S' (hS'_card.trans hcard) (hS'_sum.trans hsum)
        hS'_adm rfl).trans hlt_dens.le

/-- For every integer `1 ≤ m`,
`dualTuranCompDensity 3 (2 * m + 1) m = 1 / (m : ℝ) ^ 2`. -/
theorem dualTuranCompDensity_three_two_mul_add_one {m : ℕ} (hm : 1 ≤ m) :
    dualTuranCompDensity 3 (2 * m + 1) m = 1 / (m : ℝ) ^ 2 := by
  have hleast := isLeast_dualTuranCompDensity_three (k := 2 * m + 1) (m := m) hm (by omega)
  let S₀ : Multiset ℕ := Multiset.replicate m 2
  have hS₀_sum : S₀.sum = 2 * m := by simp [S₀, mul_comm]
  rw [← dualTuranSeqDensity_three_replicate_two hm]
  refine le_antisymm
    (hleast.2 ⟨S₀, Multiset.card_replicate m 2, hS₀_sum, isAdmissibleSeq_three_replicate_two hm,
      rfl⟩) ?_
  rcases hleast.1 with ⟨S, hcard, hsum, hadm, hEq⟩
  exact (dualTuranSeqDensity_replicate_two_le_of_card_sum (S.count 1) S hcard (by omega)
    hadm rfl).trans_eq hEq

private lemma dualTuranSeqDensity_three_add_replicate_two_le_of_card_sum {m : ℕ} (hm : 1 ≤ m) :
    ∀ (c₁ : ℕ) (S : Multiset ℕ),
      S.card = m → S.sum = 2 * m + 1 → IsAdmissibleSeq 3 S → S.count 1 = c₁ →
        dualTuranSeqDensity 3 ({3} + Multiset.replicate (m - 1) 2) ≤
          dualTuranSeqDensity 3 S := by
  intro c₁
  induction c₁ using Nat.strong_induction_on with
  | ind c₁ ih =>
    intro S hcard hsum hadm hc₁
    obtain ⟨A, hsplit, hA_ge, hA_card, hA_sum⟩ := split_filter_ne_one_props hadm hc₁
    obtain ⟨s, A', hA', hs3, hA'_ge, hA'_sum_ge, hA'_card, hA'_sum⟩ :=
      exists_cons_of_two_mul_card_lt hA_ge (by omega)
    by_cases hc₁0 : c₁ = 0
    · subst hc₁0
      rw [Multiset.replicate_zero, add_zero] at hsplit
      have hs_eq : s = 3 := by omega
      have hA'_eq : A' = Multiset.replicate (m - 1) 2 := by
        have h1 := eq_replicate_two_of_sum_le_two_mul_card hA'_ge (by omega)
        rwa [show A'.card = m - 1 by omega] at h1
      rw [hsplit, hA', hs_eq, hA'_eq, Multiset.singleton_add]
    · by_cases hs_le : s ≤ c₁ + 2
      · obtain ⟨S', hS'_card, hS'_sum, hS'_adm, hS'_lt, hlt_dens⟩ :=
          exists_smaller_count_one_of_le_add_two (hA' ▸ hsplit) hA'_ge hs3 hs_le
        exact (ih (S'.count 1) hS'_lt S' (hS'_card.trans hcard) (hS'_sum.trans hsum)
          hS'_adm rfl).trans hlt_dens.le
      · let l := c₁ + 1
        have hl2 : 2 ≤ l := by omega
        have hc₁_eq : c₁ = l - 1 := by omega
        have hsl : s = l + 2 := by omega
        have hA'_eq : A' = Multiset.replicate (m - l) 2 := by
          have h1 := eq_replicate_two_of_sum_le_two_mul_card hA'_ge (by omega)
          rwa [show A'.card = m - l by omega] at h1
        let S₁ : Multiset ℕ := {l + 2} + Multiset.replicate (l - 1) 1
        let S₂ : Multiset ℕ := {3} + Multiset.replicate (l - 1) 2
        let R : Multiset ℕ := Multiset.replicate (m - l) 2
        have hS_decomp : S = S₁ + R := by
          rw [hsplit, hA', hsl, hc₁_eq, hA'_eq, ← Multiset.singleton_add]
          dsimp only [S₁, R]
          abel
        have htarget_eq : ({3} : Multiset ℕ) + Multiset.replicate (m - 1) 2 = S₂ + R := by
          dsimp only [S₂, R]
          rw [add_assoc, ← Multiset.replicate_add, show (l - 1) + (m - l) = m - 1 by omega]
        have hS₁_adm : IsAdmissibleSeq 3 S₁ :=
          (isAdmissibleSeq_three_singleton (by omega)).add_replicate_one (l - 1)
        have hS₂_adm : IsAdmissibleSeq 3 S₂ :=
          (isAdmissibleSeq_three_singleton (by decide)).add fun x hx ↦
            Or.inr (by rw [Multiset.eq_of_mem_replicate hx])
        have hR_mem : ∀ x ∈ R, x = 1 ∨ 3 - 1 ≤ x := fun x hx ↦
          Or.inr (by rw [Multiset.eq_of_mem_replicate hx])
        rw [htarget_eq, hS_decomp]
        exact (dualTuranSeqDensity_add_lt_of_lt (by decide) hS₁_adm hS₂_adm hR_mem
          (dualTuranSeqDensity_three_add_replicate_two_lt_add_replicate_one hl2)).le

/-- For every integer `1 ≤ m`,
`dualTuranCompDensity 3 (2 * m + 2) m =
((m : ℝ) - 1 + (dualTuranDensity 3 4) ^ (-1 / 2)) ^ (-2)`. -/
theorem dualTuranCompDensity_three_two_mul_add_two {m : ℕ} (hm : 1 ≤ m) :
    dualTuranCompDensity 3 (2 * m + 2) m =
      ((m : ℝ) - 1 + (dualTuranDensity 3 4) ^ (-(1 : ℝ) / 2)) ^ (-(2 : ℝ)) := by
  have hleast := isLeast_dualTuranCompDensity_three (k := 2 * m + 2) (m := m) hm (by omega)
  let S₀ : Multiset ℕ := {3} + Multiset.replicate (m - 1) 2
  have hS₀_adm : IsAdmissibleSeq 3 S₀ :=
    (isAdmissibleSeq_three_singleton (by decide)).add fun x hx ↦
      Or.inr (by rw [Multiset.eq_of_mem_replicate hx])
  have hS₀_card : S₀.card = m := by
    simp only [S₀, Multiset.card_add, Multiset.card_singleton, Multiset.card_replicate]
    omega
  have hS₀_sum : S₀.sum = 2 * m + 1 := by
    simp only [S₀, Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_replicate, smul_eq_mul]
    omega
  have hS₀_dens :
      dualTuranSeqDensity 3 S₀ =
        ((m : ℝ) - 1 + (dualTuranDensity 3 4) ^ (-(1 : ℝ) / 2)) ^ (-(2 : ℝ)) := by
    rw [dualTuranSeqDensity_three_add_replicate_two (m - 1), Nat.cast_sub hm, Nat.cast_one,
      dualTuranDensity_three_four_eq_dualTuranSeqDensity_three_three]
  rw [← hS₀_dens]
  refine le_antisymm (hleast.2 ⟨S₀, hS₀_card, hS₀_sum, hS₀_adm, rfl⟩) ?_
  rcases hleast.1 with ⟨S, hcard, hsum, hadm, hEq⟩
  exact (dualTuranSeqDensity_three_add_replicate_two_le_of_card_sum hm (S.count 1) S hcard
    (by omega) hadm rfl).trans_eq hEq

end DisconnectedThreeGraph

end Papers.arxiv_2207_10052
