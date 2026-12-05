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

public import Papers.arxiv_2207_10052.SequenceBounds

/-!
# Isolated-Vertex Invariance, Concatenation, and Component-Constrained Density

This module formalizes the remaining Section 2 results of Raffaella Mulas and Jiaxi Nie,
*On Turán numbers for disconnected hypergraphs* (`arXiv:2207.10052v2`,
`Turan.tex`), inside `namespace Papers.arxiv_2207_10052`.

## Main declarations

- **Isolated-vertex invariance and general sequence convergence**:
  `Papers.arxiv_2207_10052.dualTuranSeq_add_replicate_one_eq`,
  `tendsto_dualTuranSeq_div_choose`, `dualTuranSeqDensity_add_replicate_one`,
  `dualTuranSeqDensity_eq_filter_ne_one`, `dualTuranSeqDensity_pos_of_isAdmissibleSeq`.
- **Concatenation lemma**:
  `Papers.arxiv_2207_10052.dualTuranSeqDensity_add_le_of_le`,
  `dualTuranSeqDensity_add_lt_of_lt`.
- **Singleton monotonicity and component-constrained density (line 172)**:
  `Papers.arxiv_2207_10052.dualTuranSeq_singleton_succ_le_add_one`,
  `dualTuranSeqDensity_singleton_anti`, `dualTuranSeqDensity_singleton_antitone`,
  `tendsto_dualTuranComp_div_choose`, `isLeast_dualTuranCompDensity`,
  `dualTuranCompDensity_eq_sInf`, `isLeast_dualTuranCompDensity_three`.

## Source correspondence

All labels and line numbers below refer to `Turan.tex`
(`arXiv:2207.10052v2`):

- Section 2 (, lines 171–174):
  `tendsto_dualTuranComp_div_choose`, `isLeast_dualTuranCompDensity`,
  `dualTuranCompDensity_eq_sInf`, `isLeast_dualTuranCompDensity_three`.
-  (lines 177–188):
  `dualTuranSeqDensity_add_le_of_le`, `dualTuranSeqDensity_add_lt_of_lt`.

## Formalization Notes

None.
-/

public section

open Finset Filter TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2207_10052

/-! ### Isolated-Vertex Invariance and Concatenation -/

section Concatenate

private lemma indepSeq_empty_fin_one (r : ℕ) : indepSeq (empty r (Fin 1)) = {1} := by
  have hconn : IsConnected (empty r (Fin 1)) := by
    rw [isConnected_def, Hypergraph.isConnected_def]
    refine ⟨⟨0, by rw [toHypergraph_vertexSet]; exact Set.mem_univ _⟩, fun u _ v _ ↦ ?_⟩
    obtain rfl : u = v := Subsingleton.elim u v
    exact Hypergraph.VertReachable.refl (by rw [toHypergraph_vertexSet]; exact Set.mem_univ _)
  rw [indepSeq_eq_singleton_iff_toHypergraph]
  refine ⟨hconn, ?_⟩
  have htriv : (empty r (Fin 1)).toHypergraph = Hypergraph.trivialOn Set.univ := by
    ext x <;> simp [toHypergraph_edgeSet]
  rw [htriv, Hypergraph.trivialOn_indepNum (Set.toFinite _), Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma indepSeq_empty_fin (r c : ℕ) (hr : 1 ≤ r) :
    indepSeq (empty r (Fin c)) = Multiset.replicate c 1 := by
  induction c with
  | zero =>
    rw [Multiset.replicate_zero, ← Multiset.card_eq_zero, card_indepSeq]
    exact Nat.eq_zero_of_le_zero ((componentCount_le_card (empty r (Fin 0))).trans (by simp))
  | succ c ih =>
    let G := (disjointUnionPair (empty r (Fin 1)) (empty r (Fin c))).mapEquiv
      (finCongr (by omega : 1 + c = c + 1))
    have hG_edges : G.edges = ∅ := by
      rw [← Finset.card_eq_zero, card_edges_mapEquiv, card_edges_disjointUnionPair hr,
        edges_empty, edges_empty, Finset.card_empty, Finset.card_empty, add_zero]
    have hG_eq : G = empty r (Fin (c + 1)) := by
      ext e
      simp [hG_edges]
    rw [← hG_eq,
      ← iso_indepSeq_eq ((disjointUnionPair (empty r (Fin 1)) (empty r (Fin c))).isoMapEquiv _),
      indepSeq_disjointUnionPair hr, indepSeq_empty_fin_one, ih, Multiset.singleton_add,
      ← Multiset.replicate_succ]

private lemma card_eq_of_indepSeq_eq_replicate_one {r n c : ℕ} (hr : 3 ≤ r)
    {H : UniformHypergraph r (Fin n)} (hH : indepSeq H = Multiset.replicate c 1) :
    n = c := by
  classical
  let K := (H.toHypergraph.finite_components (Set.toFinite _)).toFinset
  have hncard_one : ∀ C ∈ K, C.ncard = 1 := by
    intro C hCK
    have hC : C ∈ H.toHypergraph.components :=
      (H.toHypergraph.finite_components (Set.toFinite _)).mem_toFinset.mp hCK
    have hCpos : 1 ≤ C.ncard :=
      (Set.ncard_pos (Set.toFinite C)).mpr (H.toHypergraph.nonempty_of_mem_components hC)
    by_contra hne
    have hCgt : 1 < C.ncard := by omega
    have hind_ge : r - 1 ≤ (H.toHypergraph.induce C).indepNum :=
      H.toHypergraph.sub_one_le_induce_indepNum_of_mem_components (by omega)
        H.isUniform_toHypergraph (Set.toFinite _) hC hCgt
    have hind_mem : (H.toHypergraph.induce C).indepNum ∈ indepSeq H := by
      rw [indepSeq_def]
      exact Multiset.mem_map.mpr ⟨C, hCK, rfl⟩
    rw [hH] at hind_mem
    have h1 := Multiset.eq_of_mem_replicate hind_mem
    omega
  have hdisj :
      Set.PairwiseDisjoint (K : Set (Set (Fin n))) (fun C ↦ (Set.toFinite C).toFinset) := by
    intro C₁ hC₁ C₂ hC₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    have h₁ : C₁ ∈ H.toHypergraph.components :=
      (H.toHypergraph.finite_components (Set.toFinite _)).mem_toFinset.mp hC₁
    have h₂ : C₂ ∈ H.toHypergraph.components :=
      (H.toHypergraph.finite_components (Set.toFinite _)).mem_toFinset.mp hC₂
    have hEq := (H.toHypergraph.componentOf_eq_of_mem_components h₁
      ((Set.toFinite C₁).mem_toFinset.mp hv₁)).symm.trans
      (H.toHypergraph.componentOf_eq_of_mem_components h₂
        ((Set.toFinite C₂).mem_toFinset.mp hv₂))
    exact hne hEq
  have huniv : K.biUnion (fun C ↦ (Set.toFinite C).toFinset) = Finset.univ := by
    ext v
    simp only [mem_biUnion, Set.Finite.mem_toFinset, mem_univ, iff_true]
    exact ⟨H.toHypergraph.componentOf v,
      (H.toHypergraph.finite_components (Set.toFinite _)).mem_toFinset.mpr
        (H.toHypergraph.componentOf_mem_components
          (by rw [toHypergraph_vertexSet]; exact Set.mem_univ _)),
      H.toHypergraph.mem_componentOf_self (by rw [toHypergraph_vertexSet]; exact Set.mem_univ _)⟩
  have hord : n = ∑ C ∈ K, C.ncard := by
    calc n = #(Finset.univ : Finset (Fin n)) := (Fintype.card_fin n).symm
      _ = #(K.biUnion fun C ↦ (Set.toFinite C).toFinset) := by rw [huniv]
      _ = ∑ C ∈ K, #((Set.toFinite C).toFinset) := Finset.card_biUnion hdisj
      _ = ∑ C ∈ K, C.ncard := by
          refine Finset.sum_congr rfl fun C _ ↦ ?_
          exact (Set.ncard_eq_toFinset_card C (Set.toFinite C)).symm
  have hsum_one : ∑ C ∈ K, C.ncard = K.card := by
    rw [Finset.sum_congr rfl hncard_one, Finset.sum_const, smul_eq_mul, mul_one]
  have hKcard : K.card = c := by
    have h1 : (indepSeq H).card = K.card := by
      rw [indepSeq_def, Multiset.card_map, Finset.card_val]
    rw [← h1, hH, Multiset.card_replicate]
  omega

/-- When `3 ≤ r` and `S` is `r`-admissible, appending `c` isolated vertices (`1`s) shifts the
minimum edge count on `n` vertices to `dualTuranSeq r S (n - c)` for all large `n`. -/
theorem dualTuranSeq_add_replicate_one_eq {r : ℕ} (hr : 3 ≤ r) {S : Multiset ℕ}
    (hS : IsAdmissibleSeq r S) (c : ℕ) :
    ∀ᶠ n in atTop, dualTuranSeq r (S + Multiset.replicate c 1) n = dualTuranSeq r S (n - c) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (exists_indepSeq_eq_of_isAdmissibleSeq (by omega) hS)
  rw [eventually_atTop]
  refine ⟨N₀ + c, fun n hn ↦ ?_⟩
  have hnc : N₀ ≤ n - c := by omega
  refine le_antisymm ?_ ?_
  · obtain ⟨H₀, hH₀seq, hH₀card⟩ := exists_card_edges_eq_dualTuranSeq (hN₀ (n - c) hnc)
    let H : UniformHypergraph r (Fin n) :=
      (disjointUnionPair H₀ (empty r (Fin c))).mapEquiv (finCongr (by omega : (n - c) + c = n))
    have hHseq : indepSeq H = S + Multiset.replicate c 1 := by
      rw [← iso_indepSeq_eq ((disjointUnionPair H₀ (empty r (Fin c))).isoMapEquiv _),
        indepSeq_disjointUnionPair (by omega), hH₀seq, indepSeq_empty_fin r c (by omega)]
    have hHedges : #H.edges = dualTuranSeq r S (n - c) := by
      rw [card_edges_mapEquiv, card_edges_disjointUnionPair (by omega), edges_empty,
        Finset.card_empty, add_zero, hH₀card]
    rw [← hHedges]
    simpa [Fintype.card_fin] using dualTuranSeq_le_card_edges hHseq
  · have hex_add : ∃ H : UniformHypergraph r (Fin n), indepSeq H = S + Multiset.replicate c 1 := by
      obtain ⟨H₀, hH₀seq, _⟩ := exists_card_edges_eq_dualTuranSeq (hN₀ (n - c) hnc)
      let H : UniformHypergraph r (Fin n) :=
        (disjointUnionPair H₀ (empty r (Fin c))).mapEquiv (finCongr (by omega : (n - c) + c = n))
      refine ⟨H, ?_⟩
      rw [← iso_indepSeq_eq ((disjointUnionPair H₀ (empty r (Fin c))).isoMapEquiv _),
        indepSeq_disjointUnionPair (by omega), hH₀seq, indepSeq_empty_fin r c (by omega)]
    obtain ⟨H, hHseq, hHcard⟩ := exists_card_edges_eq_dualTuranSeq hex_add
    obtain ⟨n₁, n₂, hsum, H₁, H₂, hS₁, hS₂, hE⟩ := exists_split_of_indepSeq_add (by omega) hHseq
    have hn₂ : n₂ = c := card_eq_of_indepSeq_eq_replicate_one hr hS₂
    have hn₁ : n₁ = n - c := by omega
    rw [← hHcard, hE]
    have hle : dualTuranSeq r S (n - c) ≤ #H₁.edges := by
      have h1 := dualTuranSeq_le_card_edges hS₁
      rw [Fintype.card_fin] at h1
      exact hn₁ ▸ h1
    omega

private lemma split_replicate_one_of_isAdmissibleSeq {r : ℕ} (hr : 3 ≤ r) {S : Multiset ℕ}
    (hS : IsAdmissibleSeq r S) :
    S = S.filter (· ≠ 1) + Multiset.replicate (S.count 1) 1 ∧
      S.filter (· ≠ 1) ≠ 0 ∧ ∀ s ∈ S.filter (· ≠ 1), r - 1 ≤ s := by
  classical
  have hpart : S = S.filter (· ≠ 1) + S.filter (· = 1) := by
    rw [add_comm]
    exact (Multiset.filter_add_not (fun s ↦ s = 1) S).symm
  have hrep : S.filter (· = 1) = Multiset.replicate (S.count 1) 1 := by
    ext a
    rw [Multiset.count_filter, Multiset.count_replicate]
    by_cases ha : a = 1
    · subst ha; simp
    · simp [ha, Ne.symm ha]
  have hS' := isAdmissibleSeq_iff.mp hS
  have hge : ∀ s ∈ S.filter (· ≠ 1), r - 1 ≤ s := by
    intro s hs
    rcases Multiset.mem_filter.mp hs with ⟨hsS, hne⟩
    exact (hS'.1 s hsS).resolve_left hne
  have hne0 : S.filter (· ≠ 1) ≠ 0 := by
    rcases hS'.2 with ⟨s₀, hs₀, hle⟩
    have hne : s₀ ≠ 1 := by omega
    intro h0
    have hmem : s₀ ∈ S.filter (· ≠ 1) := Multiset.mem_filter.mpr ⟨hs₀, hne⟩
    rw [h0] at hmem
    exact Multiset.notMem_zero _ hmem
  exact ⟨hrep ▸ hpart, hne0, hge⟩

private lemma tendsto_choose_sub_div_choose (r c : ℕ) (_hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ ((n - c).choose r : ℝ) / (n.choose r : ℝ)) atTop (nhds 1) := by
  have hsub : Tendsto (fun n : ℕ ↦ ((n - c : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (c : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (c : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub h0
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (max c 1)] with n hn
    have hcn : c ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right _ _) hn)
    rw [Nat.cast_sub hcn, sub_div, div_self hn_pos.ne']
  have htop : Tendsto (fun n : ℕ ↦ n - c) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + c, fun n hn ↦ by omega⟩
  have hmain : Tendsto (fun n : ℕ ↦
      ((r.factorial : ℝ) * ((n - c).choose r : ℝ) / ((n - c : ℕ) : ℝ) ^ r) *
      (((n - c : ℕ) : ℝ) / (n : ℝ)) ^ r /
      ((r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r)) atTop (nhds (1 * 1 ^ r / 1)) :=
    (((tendsto_factorial_mul_choose_div_pow r).comp htop).mul (hsub.pow r)).div
      (tendsto_factorial_mul_choose_div_pow r) one_ne_zero
  rw [one_pow, one_mul, div_one] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop (max r 1), htop.eventually_ge_atTop (max r 1)] with
    n hn hnc
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right _ _) hn)
  have hnc_pos : (0 : ℝ) < ((n - c : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (le_trans (le_max_right _ _) hnc)
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by positivity
  have hc_pos : (0 : ℝ) < (n.choose r : ℝ) :=
    by exact_mod_cast Nat.choose_pos (le_trans (le_max_left _ _) hn)
  rw [div_pow]
  field_simp [hn_pos.ne', hnc_pos.ne', hfac_pos.ne', hc_pos.ne']

/-- When `3 ≤ r` and `S` is `r`-admissible, `(dualTuranSeq r S n : ℝ) / (n.choose r : ℝ)`
converges to `dualTuranSeqDensity r S` as `n → ∞`. -/
theorem tendsto_dualTuranSeq_div_choose {r : ℕ} (hr : 3 ≤ r) {S : Multiset ℕ}
    (hS : IsAdmissibleSeq r S) :
    Tendsto (fun n : ℕ ↦ (dualTuranSeq r S n : ℝ) / (n.choose r : ℝ))
      atTop (nhds (dualTuranSeqDensity r S)) := by
  obtain ⟨hsplit, hne0, hge⟩ := split_replicate_one_of_isAdmissibleSeq hr hS
  let S₀ := S.filter (· ≠ 1)
  let c := S.count 1
  have hS₀_adm : IsAdmissibleSeq r S₀ := by
    rw [isAdmissibleSeq_iff]
    refine ⟨fun s hs ↦ Or.inr (hge s hs), ?_⟩
    obtain ⟨s, hs⟩ := Multiset.exists_mem_of_ne_zero hne0
    exact ⟨s, hs, hge s hs⟩
  have hlim₀ := tendsto_dualTuranSeq_div_choose_of_sub_one_le (by omega) hne0 hge
  have hsub_top : Tendsto (fun n : ℕ ↦ n - c) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + c, fun n hn ↦ by omega⟩
  have hprod := (hlim₀.comp hsub_top).mul (tendsto_choose_sub_div_choose r c (by omega))
  rw [mul_one] at hprod
  have hconv : Tendsto (fun n : ℕ ↦ (dualTuranSeq r S n : ℝ) / (n.choose r : ℝ)) atTop
      (nhds ((S₀.map (fun s ↦ (dualTuranSeqDensity r {s}) ^
        (-(1 : ℝ) / ((r : ℝ) - 1)))).sum ^ (-(r : ℝ) + 1))) := by
    refine hprod.congr' ?_
    have hev_eq := dualTuranSeq_add_replicate_one_eq hr hS₀_adm c
    filter_upwards [hev_eq, hsub_top.eventually_ge_atTop (max r 1),
      eventually_ge_atTop (max r 1)] with n hEq hnc hn
    have hnc_choose_pos : (0 : ℝ) < ((n - c).choose r : ℝ) :=
      by exact_mod_cast Nat.choose_pos (le_trans (le_max_left _ _) hnc)
    have hn_choose_pos : (0 : ℝ) < (n.choose r : ℝ) :=
      by exact_mod_cast Nat.choose_pos (le_trans (le_max_left _ _) hn)
    have hS_eq : S = S₀ + Multiset.replicate c 1 := hsplit
    rw [← hS_eq] at hEq
    change (dualTuranSeq r S₀ (n - c) : ℝ) / ((n - c).choose r : ℝ) *
      (((n - c).choose r : ℝ) / (n.choose r : ℝ)) =
      (dualTuranSeq r S n : ℝ) / (n.choose r : ℝ)
    rw [hEq]
    field_simp [hnc_choose_pos.ne', hn_choose_pos.ne']
  simpa [dualTuranSeqDensity_eq_of_tendsto hconv] using hconv

/-- Appending `c` isolated vertices (`1`s) does not change `dualTuranSeqDensity r S` for `3 ≤ r`
and `r`-admissible `S`. -/
theorem dualTuranSeqDensity_add_replicate_one {r : ℕ} (hr : 3 ≤ r) {S : Multiset ℕ}
    (hS : IsAdmissibleSeq r S) (c : ℕ) :
    dualTuranSeqDensity r (S + Multiset.replicate c 1) = dualTuranSeqDensity r S := by
  have hS' : IsAdmissibleSeq r (S + Multiset.replicate c 1) := hS.add_replicate_one c
  have hlim1 := tendsto_dualTuranSeq_div_choose hr hS
  have hlim2 := tendsto_dualTuranSeq_div_choose hr hS'
  have hsub_top : Tendsto (fun n : ℕ ↦ n - c) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + c, fun n hn ↦ by omega⟩
  have hprod := (hlim1.comp hsub_top).mul (tendsto_choose_sub_div_choose r c (by omega))
  rw [mul_one] at hprod
  have hlim2' : Tendsto (fun n : ℕ ↦ (dualTuranSeq r (S + Multiset.replicate c 1) n : ℝ) /
      (n.choose r : ℝ)) atTop (nhds (dualTuranSeqDensity r S)) := by
    refine hprod.congr' ?_
    filter_upwards [dualTuranSeq_add_replicate_one_eq hr hS c,
      hsub_top.eventually_ge_atTop (max r 1), eventually_ge_atTop (max r 1)] with n hEq hnc hn
    have hnc_choose_pos : (0 : ℝ) < ((n - c).choose r : ℝ) :=
      by exact_mod_cast Nat.choose_pos (le_trans (le_max_left _ _) hnc)
    have hn_choose_pos : (0 : ℝ) < (n.choose r : ℝ) :=
      by exact_mod_cast Nat.choose_pos (le_trans (le_max_left _ _) hn)
    rw [hEq]
    dsimp only [Function.comp_apply]
    field_simp [hnc_choose_pos.ne', hn_choose_pos.ne']
  exact tendsto_nhds_unique hlim2 hlim2'

/-- Closed-form decomposition of `dualTuranSeqDensity r S` for any `r`-admissible `S` (`3 ≤ r`),
filtering out `1`s. -/
theorem dualTuranSeqDensity_eq_filter_ne_one {r : ℕ} (hr : 3 ≤ r) {S : Multiset ℕ}
    (hS : IsAdmissibleSeq r S) :
    dualTuranSeqDensity r S =
      ((S.filter (· ≠ 1)).map (fun s ↦ (dualTuranSeqDensity r {s}) ^
        (-(1 : ℝ) / ((r : ℝ) - 1)))).sum ^ (-(r : ℝ) + 1) := by
  obtain ⟨hsplit, hne0, hge⟩ := split_replicate_one_of_isAdmissibleSeq hr hS
  have hS₀_adm : IsAdmissibleSeq r (S.filter (· ≠ 1)) := by
    rw [isAdmissibleSeq_iff]
    refine ⟨fun s hs ↦ Or.inr (hge s hs), ?_⟩
    obtain ⟨s, hs⟩ := Multiset.exists_mem_of_ne_zero hne0
    exact ⟨s, hs, hge s hs⟩
  conv_lhs => rw [hsplit, dualTuranSeqDensity_add_replicate_one hr hS₀_adm]
  exact dualTuranSeqDensity_eq_sum_rpow (by omega) hne0 hge

/-- Every `r`-admissible multiset (`3 ≤ r`) has strictly positive `dualTuranSeqDensity r S`. -/
theorem dualTuranSeqDensity_pos_of_isAdmissibleSeq {r : ℕ} (hr : 3 ≤ r) {S : Multiset ℕ}
    (hS : IsAdmissibleSeq r S) :
    0 < dualTuranSeqDensity r S := by
  rw [dualTuranSeqDensity_eq_filter_ne_one hr hS]
  obtain ⟨_, hne0, hge⟩ := split_replicate_one_of_isAdmissibleSeq hr hS
  obtain ⟨s₀, hs₀⟩ := Multiset.exists_mem_of_ne_zero hne0
  have hpos_mem : ∀ x ∈ (S.filter (· ≠ 1)).map (fun s ↦ (dualTuranSeqDensity r {s}) ^
      (-(1 : ℝ) / ((r : ℝ) - 1))), 0 < x := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨s, hs, rfl⟩
    exact Real.rpow_pos_of_pos (dualTuranSeqDensity_singleton_pos (by omega) (hge s hs)) _
  have hsum_pos : 0 < ((S.filter (· ≠ 1)).map (fun s ↦ (dualTuranSeqDensity r {s}) ^
      (-(1 : ℝ) / ((r : ℝ) - 1)))).sum := by
    have hmem : (dualTuranSeqDensity r {s₀}) ^ (-(1 : ℝ) / ((r : ℝ) - 1)) ∈
        (S.filter (· ≠ 1)).map (fun s ↦ (dualTuranSeqDensity r {s}) ^
          (-(1 : ℝ) / ((r : ℝ) - 1))) := Multiset.mem_map_of_mem _ hs₀
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
    rw [ht, Multiset.sum_cons]
    have ht_nn : 0 ≤ t.sum := Multiset.sum_nonneg fun x hx ↦
      (hpos_mem x (ht.symm ▸ Multiset.mem_cons_of_mem hx)).le
    have hhead_pos := hpos_mem _ (ht.symm ▸ Multiset.mem_cons_self _ _)
    linarith
  exact Real.rpow_pos_of_pos hsum_pos _

/-- **Concatenation lemma (, non-strict)**: for `3 ≤ r`, `r`-admissible
`S₁`, `S₂`, and any multiset `S` with entries in `{1} ∪ [r - 1, ∞)`,
`dualTuranSeqDensity r S₂ ≤ dualTuranSeqDensity r S₁` implies
`dualTuranSeqDensity r (S₂ + S) ≤ dualTuranSeqDensity r (S₁ + S)`. -/
theorem dualTuranSeqDensity_add_le_of_le {r : ℕ} (hr : 3 ≤ r) {S₁ S₂ S : Multiset ℕ}
    (hS₁ : IsAdmissibleSeq r S₁) (hS₂ : IsAdmissibleSeq r S₂)
    (hS : ∀ s ∈ S, s = 1 ∨ r - 1 ≤ s)
    (hle : dualTuranSeqDensity r S₂ ≤ dualTuranSeqDensity r S₁) :
    dualTuranSeqDensity r (S₂ + S) ≤ dualTuranSeqDensity r (S₁ + S) := by
  let f : ℕ → ℝ := fun s ↦ (dualTuranSeqDensity r {s}) ^ (-(1 : ℝ) / ((r : ℝ) - 1))
  let A₁ := ((S₁.filter (· ≠ 1)).map f).sum
  let A₂ := ((S₂.filter (· ≠ 1)).map f).sum
  let B := ((S.filter (· ≠ 1)).map f).sum
  have hA₂_pos : 0 < A₂ := by
    obtain ⟨_, hne0, hge⟩ := split_replicate_one_of_isAdmissibleSeq hr hS₂
    obtain ⟨s₀, hs₀⟩ := Multiset.exists_mem_of_ne_zero hne0
    have hmem : f s₀ ∈ (S₂.filter (· ≠ 1)).map f := Multiset.mem_map_of_mem _ hs₀
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
    have hf_nn : ∀ x ∈ t, 0 ≤ x := fun x hx ↦ by
      have hx' : x ∈ (S₂.filter (· ≠ 1)).map f := ht.symm ▸ Multiset.mem_cons_of_mem hx
      rcases Multiset.mem_map.mp hx' with ⟨s, hs, rfl⟩
      exact (Real.rpow_pos_of_pos (dualTuranSeqDensity_singleton_pos (by omega) (hge s hs)) _).le
    have hhead : 0 < f s₀ :=
      Real.rpow_pos_of_pos (dualTuranSeqDensity_singleton_pos (by omega) (hge s₀ hs₀)) _
    change 0 < ((S₂.filter (· ≠ 1)).map f).sum
    rw [ht, Multiset.sum_cons]
    linarith [Multiset.sum_nonneg hf_nn]
  have hB_nn : 0 ≤ B := Multiset.sum_nonneg fun x hx ↦ by
    rcases Multiset.mem_map.mp hx with ⟨s, hs, rfl⟩
    rcases Multiset.mem_filter.mp hs with ⟨hsS, hne⟩
    have hs_ge : r - 1 ≤ s := (hS s hsS).resolve_left hne
    exact (Real.rpow_pos_of_pos (dualTuranSeqDensity_singleton_pos (by omega) hs_ge) _).le
  have hexp_neg : -(r : ℝ) + 1 < 0 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  rw [dualTuranSeqDensity_eq_filter_ne_one hr hS₁, dualTuranSeqDensity_eq_filter_ne_one hr hS₂]
    at hle
  have hA_le : A₁ ≤ A₂ := by
    by_contra hlt
    have hA₂₁ : A₂ < A₁ := not_le.mp hlt
    have hpow := Real.rpow_lt_rpow_of_neg hA₂_pos hA₂₁ hexp_neg
    change A₂ ^ (-(r : ℝ) + 1) ≤ A₁ ^ (-(r : ℝ) + 1) at hle
    linarith
  rw [dualTuranSeqDensity_eq_filter_ne_one hr (hS₁.add hS),
    dualTuranSeqDensity_eq_filter_ne_one hr (hS₂.add hS)]
  have hfilter_add : ∀ T : Multiset ℕ, ((T + S).filter (· ≠ 1)).map f =
      (T.filter (· ≠ 1)).map f + (S.filter (· ≠ 1)).map f := fun T ↦ by
    rw [Multiset.filter_add, Multiset.map_add]
  change (((S₂ + S).filter (· ≠ 1)).map f).sum ^ (-(r : ℝ) + 1) ≤
    (((S₁ + S).filter (· ≠ 1)).map f).sum ^ (-(r : ℝ) + 1)
  rw [hfilter_add S₁, hfilter_add S₂, Multiset.sum_add, Multiset.sum_add]
  have hA₁_pos : 0 < A₁ := by
    obtain ⟨_, hne0, hge⟩ := split_replicate_one_of_isAdmissibleSeq hr hS₁
    obtain ⟨s₀, hs₀⟩ := Multiset.exists_mem_of_ne_zero hne0
    have hmem : f s₀ ∈ (S₁.filter (· ≠ 1)).map f := Multiset.mem_map_of_mem _ hs₀
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
    have hf_nn : ∀ x ∈ t, 0 ≤ x := fun x hx ↦ by
      have hx' : x ∈ (S₁.filter (· ≠ 1)).map f := ht.symm ▸ Multiset.mem_cons_of_mem hx
      rcases Multiset.mem_map.mp hx' with ⟨s, hs, rfl⟩
      exact (Real.rpow_pos_of_pos (dualTuranSeqDensity_singleton_pos (by omega) (hge s hs)) _).le
    have hhead : 0 < f s₀ :=
      Real.rpow_pos_of_pos (dualTuranSeqDensity_singleton_pos (by omega) (hge s₀ hs₀)) _
    change 0 < ((S₁.filter (· ≠ 1)).map f).sum
    rw [ht, Multiset.sum_cons]
    linarith [Multiset.sum_nonneg hf_nn]
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hexp_neg.le

/-- **Concatenation lemma (, strict)**: for `3 ≤ r`, `r`-admissible
`S₁`, `S₂`, and any multiset `S` with entries in `{1} ∪ [r - 1, ∞)`,
`dualTuranSeqDensity r S₂ < dualTuranSeqDensity r S₁` implies
`dualTuranSeqDensity r (S₂ + S) < dualTuranSeqDensity r (S₁ + S)`. -/
theorem dualTuranSeqDensity_add_lt_of_lt {r : ℕ} (hr : 3 ≤ r) {S₁ S₂ S : Multiset ℕ}
    (hS₁ : IsAdmissibleSeq r S₁) (hS₂ : IsAdmissibleSeq r S₂)
    (hS : ∀ s ∈ S, s = 1 ∨ r - 1 ≤ s)
    (hlt : dualTuranSeqDensity r S₂ < dualTuranSeqDensity r S₁) :
    dualTuranSeqDensity r (S₂ + S) < dualTuranSeqDensity r (S₁ + S) := by
  let f : ℕ → ℝ := fun s ↦ (dualTuranSeqDensity r {s}) ^ (-(1 : ℝ) / ((r : ℝ) - 1))
  let A₁ := ((S₁.filter (· ≠ 1)).map f).sum
  let A₂ := ((S₂.filter (· ≠ 1)).map f).sum
  let B := ((S.filter (· ≠ 1)).map f).sum
  have hA₁_pos : 0 < A₁ := by
    obtain ⟨_, hne0, hge⟩ := split_replicate_one_of_isAdmissibleSeq hr hS₁
    obtain ⟨s₀, hs₀⟩ := Multiset.exists_mem_of_ne_zero hne0
    have hmem : f s₀ ∈ (S₁.filter (· ≠ 1)).map f := Multiset.mem_map_of_mem _ hs₀
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
    have hf_nn : ∀ x ∈ t, 0 ≤ x := fun x hx ↦ by
      have hx' : x ∈ (S₁.filter (· ≠ 1)).map f := ht.symm ▸ Multiset.mem_cons_of_mem hx
      rcases Multiset.mem_map.mp hx' with ⟨s, hs, rfl⟩
      exact (Real.rpow_pos_of_pos (dualTuranSeqDensity_singleton_pos (by omega) (hge s hs)) _).le
    have hhead : 0 < f s₀ :=
      Real.rpow_pos_of_pos (dualTuranSeqDensity_singleton_pos (by omega) (hge s₀ hs₀)) _
    change 0 < ((S₁.filter (· ≠ 1)).map f).sum
    rw [ht, Multiset.sum_cons]
    linarith [Multiset.sum_nonneg hf_nn]
  have hB_nn : 0 ≤ B := Multiset.sum_nonneg fun x hx ↦ by
    rcases Multiset.mem_map.mp hx with ⟨s, hs, rfl⟩
    rcases Multiset.mem_filter.mp hs with ⟨hsS, hne⟩
    have hs_ge : r - 1 ≤ s := (hS s hsS).resolve_left hne
    exact (Real.rpow_pos_of_pos (dualTuranSeqDensity_singleton_pos (by omega) hs_ge) _).le
  have hexp_neg : -(r : ℝ) + 1 < 0 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  rw [dualTuranSeqDensity_eq_filter_ne_one hr hS₁, dualTuranSeqDensity_eq_filter_ne_one hr hS₂]
    at hlt
  have hA_lt : A₁ < A₂ := by
    by_contra hle
    have hA₂₁ : A₂ ≤ A₁ := not_lt.mp hle
    have hA₂_pos : 0 < A₂ := by
      obtain ⟨_, hne0, hge⟩ := split_replicate_one_of_isAdmissibleSeq hr hS₂
      obtain ⟨s₀, hs₀⟩ := Multiset.exists_mem_of_ne_zero hne0
      have hmem : f s₀ ∈ (S₂.filter (· ≠ 1)).map f := Multiset.mem_map_of_mem _ hs₀
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
      have hf_nn : ∀ x ∈ t, 0 ≤ x := fun x hx ↦ by
        have hx' : x ∈ (S₂.filter (· ≠ 1)).map f := ht.symm ▸ Multiset.mem_cons_of_mem hx
        rcases Multiset.mem_map.mp hx' with ⟨s, hs, rfl⟩
        exact (Real.rpow_pos_of_pos
          (dualTuranSeqDensity_singleton_pos (by omega) (hge s hs)) _).le
      have hhead : 0 < f s₀ :=
        Real.rpow_pos_of_pos (dualTuranSeqDensity_singleton_pos (by omega) (hge s₀ hs₀)) _
      change 0 < ((S₂.filter (· ≠ 1)).map f).sum
      rw [ht, Multiset.sum_cons]
      linarith [Multiset.sum_nonneg hf_nn]
    have hpow := Real.rpow_le_rpow_of_nonpos hA₂_pos hA₂₁ hexp_neg.le
    change A₂ ^ (-(r : ℝ) + 1) < A₁ ^ (-(r : ℝ) + 1) at hlt
    linarith
  rw [dualTuranSeqDensity_eq_filter_ne_one hr (hS₁.add hS),
    dualTuranSeqDensity_eq_filter_ne_one hr (hS₂.add hS)]
  have hfilter_add : ∀ T : Multiset ℕ, ((T + S).filter (· ≠ 1)).map f =
      (T.filter (· ≠ 1)).map f + (S.filter (· ≠ 1)).map f := fun T ↦ by
    rw [Multiset.filter_add, Multiset.map_add]
  change (((S₂ + S).filter (· ≠ 1)).map f).sum ^ (-(r : ℝ) + 1) <
    (((S₁ + S).filter (· ≠ 1)).map f).sum ^ (-(r : ℝ) + 1)
  rw [hfilter_add S₁, hfilter_add S₂, Multiset.sum_add, Multiset.sum_add]
  exact Real.rpow_lt_rpow_of_neg (by linarith) (by linarith) hexp_neg

end Concatenate

/-! ### Singleton Monotonicity and Component-Constrained Density (Line 172) -/

section CompDensity

/-- **One-vertex extension bound for singleton independence sequences**: for `2 ≤ r`, `r - 1 ≤ s`,
and `max r (s + 1) ≤ n`, `dualTuranSeq r {s + 1} (n + 1) ≤ dualTuranSeq r {s} n + 1`. -/
theorem dualTuranSeq_singleton_succ_le_add_one {r s n : ℕ} (hr : 2 ≤ r) (hs : r - 1 ≤ s)
    (hn : max r (s + 1) ≤ n) :
    dualTuranSeq r {s + 1} (n + 1) ≤ dualTuranSeq r {s} n + 1 := by
  obtain ⟨H, hHseq, hHcard⟩ := exists_card_edges_eq_dualTuranSeq (S := {s})
    (exists_indepSeq_eq_singleton hr hs hn)
  rcases (indepSeq_eq_singleton_iff (by omega)).mp hHseq with ⟨hHconn, hHind⟩
  obtain ⟨I, hIind, hIcard⟩ := H.exists_isStrongIndep_card_eq_indepNum (by omega)
  have hsn : s + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hrn : r ≤ n := le_trans (le_max_left _ _) hn
  have hdiff_ne : (Finset.univ \ I : Finset (Fin n)).Nonempty := by
    rw [← Finset.card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      hIcard, hHind]
    omega
  obtain ⟨u₀, hu₀⟩ := hdiff_ne
  have hu₀_notI : u₀ ∉ I := (mem_sdiff.mp hu₀).2
  have hsub_u₀ : r - 2 ≤ #(Finset.univ \ ({u₀} : Finset (Fin n))) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_singleton]
    omega
  obtain ⟨f₀, hf₀_sub, hf₀_card⟩ := Finset.exists_subset_card_eq hsub_u₀
  have hu₀_notf₀ : u₀ ∉ f₀ := fun h ↦ (mem_sdiff.mp (hf₀_sub h)).2 (mem_singleton_self u₀)
  let f : Finset (Fin n) := insert u₀ f₀
  have hf_card : #f = r - 1 := by
    rw [card_insert_of_notMem hu₀_notf₀, hf₀_card]
    omega
  let e_new : Finset (Fin (n + 1)) := insert (Fin.last n) (f.map Fin.castSuccEmb)
  have hlast_not : Fin.last n ∉ f.map Fin.castSuccEmb := by
    intro h
    rcases mem_map.mp h with ⟨v, _, hv⟩
    exact Fin.castSucc_lt_last v |>.ne hv
  have he_new_card : #e_new = r := by
    rw [card_insert_of_notMem hlast_not, card_map, hf_card]
    omega
  let G : UniformHypergraph r (Fin (n + 1)) :=
    { edges := insert e_new (H.edges.map ⟨Finset.map Fin.castSuccEmb,
        Finset.map_injective Fin.castSuccEmb⟩)
      edge_card := fun e he ↦ by
        rcases mem_insert.mp he with rfl | heH
        · exact he_new_card
        · rcases mem_map.mp heH with ⟨e₀, he₀, rfl⟩
          simpa using H.edge_card e₀ he₀ }
  have hmem_G : ∀ e : Finset (Fin (n + 1)),
      e ∈ G.edges ↔ e = e_new ∨ ∃ e₀ ∈ H.edges, e₀.map Fin.castSuccEmb = e := by
    intro e
    simp only [G, Finset.mem_insert, Finset.mem_map]
    rfl
  have hGconn : IsConnected G := by
    rw [isConnected_def, Hypergraph.isConnected_def]
    have hlast_V : Fin.last n ∈ G.toHypergraph.vertexSet := by
      rw [toHypergraph_vertexSet]; exact Set.mem_univ _
    have hcast_reach : ∀ v : Fin n, G.toHypergraph.VertReachable u₀.castSucc v.castSucc := by
      intro v
      rw [isConnected_def, Hypergraph.isConnected_def] at hHconn
      have hv_reach : H.toHypergraph.VertReachable u₀ v := hHconn.2 (by simp) (by simp)
      rcases hv_reach with ⟨-, -, hrel⟩
      refine ⟨by simp, by simp, ?_⟩
      induction hrel with
      | refl => exact .refl
      | @tail a b _ hadj ih =>
        refine ih.tail ?_
        rcases hadj with ⟨e, he, hae, hbe⟩
        rw [toHypergraph_edgeSet] at he
        rcases he with ⟨e₀, he₀, rfl⟩
        have he₀' : e₀.map Fin.castSuccEmb ∈ G.edges := (hmem_G _).mpr (Or.inr ⟨e₀, he₀, rfl⟩)
        exact ⟨((e₀.map Fin.castSuccEmb : Finset (Fin (n + 1))) : Set (Fin (n + 1))),
          coe_mem_toHypergraph_edgeSet.mpr he₀',
          Finset.mem_coe.mpr (mem_map_of_mem _ (Finset.mem_coe.mp hae)),
          Finset.mem_coe.mpr (mem_map_of_mem _ (Finset.mem_coe.mp hbe))⟩
    have hlast_reach : G.toHypergraph.VertReachable (Fin.last n) u₀.castSucc :=
      Hypergraph.VertReachable.of_mem_edgeSet
        (coe_mem_toHypergraph_edgeSet.mpr ((hmem_G e_new).mpr (Or.inl rfl)))
        (Finset.mem_coe.mpr (mem_insert_self _ _))
        (Finset.mem_coe.mpr (mem_insert_of_mem (mem_map_of_mem _ (mem_insert_self u₀ f₀))))
    have hall_reach : ∀ w : Fin (n + 1), G.toHypergraph.VertReachable u₀.castSucc w := by
      intro w
      cases w using Fin.lastCases with
      | last => exact hlast_reach.symm
      | cast v => exact hcast_reach v
    refine ⟨⟨Fin.last n, hlast_V⟩, fun a _ b _ ↦ ?_⟩
    exact (hall_reach a).symm.trans (hall_reach b)
  have hGind : G.indepNum = s + 1 := by
    refine le_antisymm ?_ ?_
    · rw [indepNum_def]
      refine Finset.sup_le fun J hJ ↦ ?_
      have hJind : G.IsStrongIndep J := (mem_filter.mp hJ).2
      let J₀ : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter fun v ↦ v.castSucc ∈ J
      have hJ₀_ind : H.IsStrongIndep J₀ := by
        rw [isStrongIndep_iff]
        intro e he heJ₀
        have heG : e.map Fin.castSuccEmb ∈ G.edges := (hmem_G _).mpr (Or.inr ⟨e, he, rfl⟩)
        have heJ : e.map Fin.castSuccEmb ⊆ J := by
          intro w hw
          rcases mem_map.mp hw with ⟨v, hv, rfl⟩
          exact (mem_filter.mp (heJ₀ hv)).2
        exact isStrongIndep_iff.mp hJind _ heG heJ
      have hJ₀_le : #J₀ ≤ s := hHind ▸ H.card_le_indepNum_of_isStrongIndep hJ₀_ind
      have hJ_sub : J ⊆ insert (Fin.last n) (J₀.map Fin.castSuccEmb) := by
        intro w hw
        cases w using Fin.lastCases with
        | last => exact mem_insert_self _ _
        | cast v =>
          exact mem_insert_of_mem (mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _, hw⟩))
      calc #J ≤ #(insert (Fin.last n) (J₀.map Fin.castSuccEmb)) := card_le_card hJ_sub
        _ ≤ #(J₀.map Fin.castSuccEmb) + 1 := card_insert_le _ _
        _ = #J₀ + 1 := by rw [card_map]
        _ ≤ s + 1 := Nat.add_le_add_right hJ₀_le 1
    · let I' : Finset (Fin (n + 1)) := insert (Fin.last n) (I.map Fin.castSuccEmb)
      have hlast_I : Fin.last n ∉ I.map Fin.castSuccEmb := by
        intro h
        rcases mem_map.mp h with ⟨v, _, hv⟩
        exact (Fin.castSucc_lt_last v).ne hv
      have hI'_card : #I' = s + 1 := by
        rw [card_insert_of_notMem hlast_I, card_map, hIcard, hHind]
      have hI'_ind : G.IsStrongIndep I' := by
        rw [isStrongIndep_iff]
        intro e he heI'
        rcases (hmem_G e).mp he with rfl | ⟨e₀, he₀, rfl⟩
        · have hu₀_mem : u₀.castSucc ∈ e_new :=
            mem_insert_of_mem (mem_map_of_mem _ (mem_insert_self u₀ f₀))
          have hu₀_in : u₀.castSucc ∈ I' := heI' hu₀_mem
          rcases mem_insert.mp hu₀_in with hlast | hmap
          · exact (Fin.castSucc_lt_last u₀).ne hlast
          · rcases mem_map.mp hmap with ⟨v, hvI, hvEq⟩
            have hvu : v = u₀ := Fin.castSucc_injective n hvEq
            exact hu₀_notI (hvu ▸ hvI)
        · refine isStrongIndep_iff.mp hIind e₀ he₀ fun v hv ↦ ?_
          have hv_mem : v.castSucc ∈ I' := heI' (mem_map_of_mem _ hv)
          rcases mem_insert.mp hv_mem with hlast | hmap
          · exact absurd hlast (Fin.castSucc_lt_last v).ne
          · rcases mem_map.mp hmap with ⟨w, hwI, hwEq⟩
            exact (Fin.castSucc_injective n hwEq) ▸ hwI
      exact hI'_card ▸ G.card_le_indepNum_of_isStrongIndep hI'_ind
  have hGseq : indepSeq G = {s + 1} := (indepSeq_eq_singleton_iff (by omega)).mpr ⟨hGconn, hGind⟩
  have hle : dualTuranSeq r {s + 1} (n + 1) ≤ #G.edges := by
    simpa [Fintype.card_fin] using dualTuranSeq_le_card_edges hGseq
  have hGedges : #G.edges ≤ #H.edges + 1 := by
    dsimp only [G]
    exact (card_insert_le _ _).trans (by rw [card_map])
  omega

/-- For `2 ≤ r` and `r - 1 ≤ s`, `dualTuranSeqDensity r {s + 1} ≤ dualTuranSeqDensity r {s}`. -/
theorem dualTuranSeqDensity_singleton_anti {r s : ℕ} (hr : 2 ≤ r) (hs : r - 1 ≤ s) :
    dualTuranSeqDensity r {s + 1} ≤ dualTuranSeqDensity r {s} := by
  have h1 := tendsto_dualTuranSeq_singleton_div_choose hr hs
  have h2 := tendsto_dualTuranSeq_singleton_div_choose hr (show r - 1 ≤ s + 1 by omega)
  have hshift : Tendsto (fun n : ℕ ↦ (dualTuranSeq r {s + 1} (n + 1) : ℝ) /
      ((n + 1).choose r : ℝ)) atTop (nhds (dualTuranSeqDensity r {s + 1})) :=
    h2.comp (tendsto_add_atTop_nat 1)
  have hchoose_ratio : Tendsto (fun n : ℕ ↦ (n.choose r : ℝ) / ((n + 1).choose r : ℝ))
      atTop (nhds 1) := by
    have hsub := tendsto_choose_sub_div_choose r 1 (by omega)
    exact (hsub.comp (tendsto_add_atTop_nat 1)).congr (fun n ↦ by simp)
  have hinv_choose : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1).choose r : ℝ)) atTop (nhds 0) := by
    have htop : Tendsto (fun n : ℕ ↦ ((n + 1).choose r : ℝ)) atTop atTop := by
      have hsub : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      have hfac := (tendsto_factorial_mul_choose_div_pow r).comp (tendsto_add_atTop_nat 1)
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨M, hM⟩ := exists_nat_gt (b * (r.factorial : ℝ))
      have hlt : ∀ᶠ n : ℕ in atTop,
          (1 / 2 : ℝ) < (r.factorial : ℝ) * ((n + 1).choose r : ℝ) / ((n + 1 : ℕ) : ℝ) ^ r :=
        hfac.eventually (Ioi_mem_nhds (by norm_num))
      obtain ⟨K, hK⟩ := eventually_atTop.mp hlt
      refine ⟨max K (max (2 * M) 1), fun n hn ↦ ?_⟩
      have hKn : K ≤ n := le_trans (le_max_left _ _) hn
      have hMn : 2 * M ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hn1_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
      have hpow_ge : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ r := by
        simpa using pow_le_pow_right₀ hn1_ge1 (by omega : 1 ≤ r)
      have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by positivity
      have h1' : (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ r <
          (r.factorial : ℝ) * ((n + 1).choose r : ℝ) :=
        (lt_div_iff₀ (pow_pos hn1_pos r)).mp (hK n hKn)
      have h2' : (M : ℝ) < (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) := by
        have : 2 * (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hMn
        have : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
        linarith
      have h3' : b * (r.factorial : ℝ) < (r.factorial : ℝ) * ((n + 1).choose r : ℝ) := by
        have h1M : b * (r.factorial : ℝ) < (M : ℝ) := hM
        have h4 : (M : ℝ) < (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ r :=
          h2'.trans_le (mul_le_mul_of_nonneg_left hpow_ge (by positivity))
        linarith
      rw [mul_comm (r.factorial : ℝ)] at h3'
      exact (lt_of_mul_lt_mul_right h3' hfac_pos.le).le
    exact tendsto_const_nhds.div_atTop htop
  have hrhs : Tendsto (fun n : ℕ ↦
      ((dualTuranSeq r {s} n : ℝ) / (n.choose r : ℝ)) *
        ((n.choose r : ℝ) / ((n + 1).choose r : ℝ)) +
      (1 : ℝ) / ((n + 1).choose r : ℝ)) atTop (nhds (dualTuranSeqDensity r {s} * 1 + 0)) :=
    (h1.mul hchoose_ratio).add hinv_choose
  rw [mul_one, add_zero] at hrhs
  refine le_of_tendsto_of_tendsto hshift hrhs ?_
  filter_upwards [eventually_ge_atTop (max r (s + 1))] with n hn
  have hrn : r ≤ n := le_trans (le_max_left _ _) hn
  have hc_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn
  have hc1_pos : (0 : ℝ) < ((n + 1).choose r : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_succ_of_le hrn)
  have hle_nat := dualTuranSeq_singleton_succ_le_add_one hr hs hn
  have hle_real : (dualTuranSeq r {s + 1} (n + 1) : ℝ) ≤ (dualTuranSeq r {s} n : ℝ) + 1 := by
    exact_mod_cast hle_nat
  have hdiv := div_le_div_of_nonneg_right hle_real hc1_pos.le
  rw [add_div] at hdiv
  have hmul : ((dualTuranSeq r {s} n : ℝ) / (n.choose r : ℝ)) *
      ((n.choose r : ℝ) / ((n + 1).choose r : ℝ)) =
      (dualTuranSeq r {s} n : ℝ) / ((n + 1).choose r : ℝ) := by
    field_simp [hc_pos.ne', hc1_pos.ne']
  rw [hmul]
  exact hdiv

/-- `s ↦ dualTuranSeqDensity r {s}` is antitone on `{s | r - 1 ≤ s}` for `2 ≤ r`. -/
theorem dualTuranSeqDensity_singleton_antitone {r s₁ s₂ : ℕ} (hr : 2 ≤ r) (hs₁ : r - 1 ≤ s₁)
    (hle : s₁ ≤ s₂) :
    dualTuranSeqDensity r {s₂} ≤ dualTuranSeqDensity r {s₁} := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc]
    exact (dualTuranSeqDensity_singleton_anti hr (by omega)).trans (ih (by omega))

private lemma exists_fin_sum_singleton_of_card_eq {S : Multiset ℕ} {m : ℕ} (hcard : S.card = m) :
    ∃ s : Fin m → ℕ, S = ∑ i : Fin m, {s i} := by
  induction m generalizing S with
  | zero =>
    rw [Multiset.card_eq_zero] at hcard
    subst hcard
    exact ⟨Fin.elim0, by simp⟩
  | succ m ih =>
    have hne : S ≠ 0 := by
      intro h0; rw [h0, Multiset.card_zero] at hcard; omega
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨S', hS'⟩ := Multiset.exists_cons_of_mem ha
    have hcard' : S'.card = m := by
      rw [hS', Multiset.card_cons] at hcard
      omega
    obtain ⟨s', hs'⟩ := ih hcard'
    refine ⟨Fin.cons a s', ?_⟩
    rw [Fin.sum_univ_succ, hS', Multiset.singleton_add]
    simp [Fin.cons_zero, Fin.cons_succ, ← hs']

private lemma finite_multiset_card_sum_le (r k m : ℕ) :
    {S : Multiset ℕ | S.card = m ∧ S.sum ≤ k - 1 ∧ IsAdmissibleSeq r S}.Finite := by
  let 𝒰 : Finset (Multiset ℕ) :=
    (Finset.univ : Finset (Fin m → Fin (k + 1))).image fun f ↦ ∑ i : Fin m, {(f i).1}
  refine (𝒰.finite_toSet).subset fun S hS ↦ ?_
  rcases hS with ⟨hcard, hsum, _⟩
  obtain ⟨s, rfl⟩ := exists_fin_sum_singleton_of_card_eq hcard
  have hs_lt : ∀ i : Fin m, s i < k + 1 := fun i ↦ by
    have hmem : s i ∈ ∑ j : Fin m, ({s j} : Multiset ℕ) :=
      Multiset.mem_sum.mpr ⟨i, mem_univ i, Multiset.mem_singleton_self _⟩
    have hle : s i ≤ (∑ j : Fin m, ({s j} : Multiset ℕ)).sum :=
      Multiset.le_sum_of_mem hmem
    omega
  rw [Finset.mem_coe, mem_image]
  refine ⟨fun i ↦ ⟨s i, hs_lt i⟩, mem_univ _, rfl⟩

private lemma exists_admissible_card_sum_eq {r k m : ℕ} (hr : 3 ≤ r) (hm : 0 < m)
    (hk : m + r - 1 ≤ k) :
    ∃ S : Multiset ℕ, S.card = m ∧ S.sum = k - 1 ∧ IsAdmissibleSeq r S := by
  let S : Multiset ℕ := {k - m} + Multiset.replicate (m - 1) 1
  refine ⟨S, ?_, ?_, ?_⟩
  · simp [S, Nat.sub_add_cancel hm]
  · simp only [S, Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_replicate, smul_eq_mul,
      mul_one]
    omega
  · rw [isAdmissibleSeq_iff]
    refine ⟨fun s hs ↦ ?_, k - m, Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _)),
      by omega⟩
    rcases Multiset.mem_add.mp hs with h1 | h2
    · rw [Multiset.mem_singleton.mp h1]; exact Or.inr (by omega)
    · exact Or.inl (Multiset.eq_of_mem_replicate h2)

/-- **Section 2 line 172 identity**: for `3 ≤ r`, `0 < m`, and `m + r - 1 ≤ k`,
`(dualTuranComp r n k m : ℝ) / (n.choose r : ℝ)` converges to the minimum of
`dualTuranSeqDensity r S` over all `r`-admissible multisets `S` with `S.card = m` and
`S.sum = k - 1`. -/
theorem tendsto_dualTuranComp_div_choose_sInf {r k m : ℕ} (hr : 3 ≤ r) (hm : 0 < m)
    (hk : m + r - 1 ≤ k) :
    let ℱ : Set (Multiset ℕ) :=
      {S : Multiset ℕ | S.card = m ∧ S.sum = k - 1 ∧ IsAdmissibleSeq r S}
    let D : Set ℝ := (fun S ↦ dualTuranSeqDensity r S) '' ℱ
    ∃ L ∈ D, IsLeast D L ∧
      Tendsto (fun n : ℕ ↦ (dualTuranComp r n k m : ℝ) / (n.choose r : ℝ)) atTop (nhds L) := by
  intro ℱ D
  let ℱ_le : Set (Multiset ℕ) :=
    {S : Multiset ℕ | S.card = m ∧ S.sum ≤ k - 1 ∧ IsAdmissibleSeq r S}
  have hℱ_fin : ℱ.Finite := (finite_multiset_card_sum_le r k m).subset fun _ h ↦
    ⟨h.1, h.2.1.le, h.2.2⟩
  have hℱ_ne : ℱ.Nonempty := exists_admissible_card_sum_eq hr hm hk
  have hD_fin : D.Finite := hℱ_fin.image _
  have hD_ne : D.Nonempty := hℱ_ne.image _
  obtain ⟨L, hLD, hL_least⟩ :=
    hD_fin.toFinset.exists_min_image id (hD_fin.toFinset_nonempty.mpr hD_ne)
  rw [Set.Finite.mem_toFinset] at hLD
  have hL_least' : ∀ x ∈ D, L ≤ x := fun x hx ↦
    hL_least x (hD_fin.mem_toFinset.mpr hx)
  rcases hLD with ⟨S_min, hS_min_mem, rfl⟩
  refine ⟨dualTuranSeqDensity r S_min, ⟨S_min, hS_min_mem, rfl⟩,
    ⟨⟨S_min, hS_min_mem, rfl⟩, hL_least'⟩, ?_⟩
  let f : ℕ → ℝ := fun n ↦ (dualTuranComp r n k m : ℝ) / (n.choose r : ℝ)
  have hupper : ∀ᶠ n : ℕ in atTop,
      f n ≤ (dualTuranSeq r S_min n : ℝ) / (n.choose r : ℝ) := by
    filter_upwards [exists_indepSeq_eq_of_isAdmissibleSeq (by omega) hS_min_mem.2.2,
      eventually_ge_atTop r] with n hex hrn
    have hc_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn
    obtain ⟨H, hHseq, hHcard⟩ := exists_card_edges_eq_dualTuranSeq hex
    have hHcomp : componentCount H = m := by
      rw [← card_indepSeq, hHseq, hS_min_mem.1]
    have hHind : H.indepNum < k := by
      rw [← sum_indepSeq (by omega), hHseq, hS_min_mem.2.1]
      have hr1 : 1 ≤ r := by omega
      omega
    have hcomp_le : dualTuranComp r n k m ≤ #H.edges := by
      simpa [Fintype.card_fin] using dualTuranComp_le_card_edges hHcomp
        ((isSubsetEdgeCover_iff_indepNum_lt (by omega)).mpr hHind)
    rw [hHcard] at hcomp_le
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcomp_le) hc_pos.le
  have hℱ_le_lower : ∀ S ∈ ℱ_le, dualTuranSeqDensity r S_min ≤ dualTuranSeqDensity r S := by
    intro S hS
    rcases hS with ⟨hcard, hsum, hadm⟩
    have hadm' := isAdmissibleSeq_iff.mp hadm
    rcases hadm'.2 with ⟨s₀, hs₀, hs₀_ge⟩
    obtain ⟨S_rest, hS_rest⟩ := Multiset.exists_cons_of_mem hs₀
    let s₀' := s₀ + (k - 1 - S.sum)
    let S' := s₀' ::ₘ S_rest
    have hS'_mem : S' ∈ ℱ := by
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [S']
        rw [Multiset.card_cons]
        have := congrArg Multiset.card hS_rest
        rw [Multiset.card_cons] at this
        omega
      · dsimp only [S']
        have h1 := congrArg Multiset.sum hS_rest
        rw [Multiset.sum_cons] at h1
        rw [Multiset.sum_cons]
        omega
      · rw [isAdmissibleSeq_iff]
        refine ⟨fun s hs ↦ ?_, s₀', Multiset.mem_cons_self _ _, by omega⟩
        rcases Multiset.mem_cons.mp hs with rfl | hs'
        · exact Or.inr (by omega)
        · exact hadm'.1 s (hS_rest.symm ▸ Multiset.mem_cons_of_mem hs')
    have hL_le_S' : dualTuranSeqDensity r S_min ≤ dualTuranSeqDensity r S' :=
      hL_least' _ ⟨S', hS'_mem, rfl⟩
    have hsingle : dualTuranSeqDensity r {s₀'} ≤ dualTuranSeqDensity r {s₀} :=
      dualTuranSeqDensity_singleton_antitone (by omega) hs₀_ge (Nat.le_add_right _ _)
    have hs₀_adm : IsAdmissibleSeq r {s₀} := isAdmissibleSeq_iff.mpr
      ⟨fun s hs ↦ Or.inr ((Multiset.mem_singleton.mp hs) ▸ hs₀_ge),
        s₀, Multiset.mem_singleton_self _, hs₀_ge⟩
    have hs₀'_adm : IsAdmissibleSeq r {s₀'} := isAdmissibleSeq_iff.mpr
      ⟨fun s hs ↦ Or.inr ((Multiset.mem_singleton.mp hs) ▸ (by omega : r - 1 ≤ s₀')),
        s₀', Multiset.mem_singleton_self _, by omega⟩
    have hrest_mem : ∀ s ∈ S_rest, s = 1 ∨ r - 1 ≤ s := fun s hs ↦
      hadm'.1 s (hS_rest.symm ▸ Multiset.mem_cons_of_mem hs)
    have hconcat := dualTuranSeqDensity_add_le_of_le hr hs₀_adm hs₀'_adm hrest_mem hsingle
    rw [Multiset.singleton_add, Multiset.singleton_add, ← hS_rest] at hconcat
    exact hL_le_S'.trans hconcat
  have hℱ_le_fin : ℱ_le.Finite := finite_multiset_card_sum_le r k m
  have hlower_ev : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, dualTuranSeqDensity r S_min - ε ≤ f n := by
    intro ε hε
    let ℱ_fin := hℱ_le_fin.toFinset
    have hS_ev : ∀ S ∈ ℱ_fin, ∀ᶠ n : ℕ in atTop,
        dualTuranSeqDensity r S_min - ε ≤ (dualTuranSeq r S n : ℝ) / (n.choose r : ℝ) := by
      intro S hS_fin
      have hS_mem : S ∈ ℱ_le := hℱ_le_fin.mem_toFinset.mp hS_fin
      have hlim := tendsto_dualTuranSeq_div_choose hr hS_mem.2.2
      have hlt : dualTuranSeqDensity r S_min - ε < dualTuranSeqDensity r S :=
        by linarith [hℱ_le_lower S hS_mem]
      exact (hlim.eventually (Ici_mem_nhds hlt)).mono fun _ hn ↦ hn
    have hall_ev : ∀ᶠ n : ℕ in atTop, ∀ S ∈ ℱ_fin,
        dualTuranSeqDensity r S_min - ε ≤ (dualTuranSeq r S n : ℝ) / (n.choose r : ℝ) :=
      (eventually_all_finset ℱ_fin).mpr hS_ev
    filter_upwards [hall_ev, exists_indepSeq_eq_of_isAdmissibleSeq (by omega) hS_min_mem.2.2,
      eventually_ge_atTop (max (m + 1) r)] with n hS_bd hex_min hn
    have hrn : r ≤ n := le_trans (le_max_right _ _) hn
    have hmn : m < n := le_trans (le_max_left _ _) hn
    have hc_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn
    have hex_comp : ∃ H : UniformHypergraph r (Fin n),
        componentCount H = m ∧ IsSubsetEdgeCover k H := by
      obtain ⟨H₀, hH₀seq⟩ := hex_min
      refine ⟨H₀, ?_, (isSubsetEdgeCover_iff_indepNum_lt (by omega)).mpr ?_⟩
      · rw [← card_indepSeq, hH₀seq, hS_min_mem.1]
      · rw [← sum_indepSeq (by omega), hH₀seq, hS_min_mem.2.1]
        omega
    obtain ⟨H, hHcomp, hHcov, hHcard⟩ := exists_card_edges_eq_dualTuranComp hex_comp
    have hHind : H.indepNum < k := (isSubsetEdgeCover_iff_indepNum_lt (by omega)).mp hHcov
    have hS_card : (indepSeq H).card = m := by rw [card_indepSeq, hHcomp]
    have hS_sum : (indepSeq H).sum ≤ k - 1 := by
      rw [sum_indepSeq (by omega)]
      omega
    have hS_adm : IsAdmissibleSeq r (indepSeq H) := by
      rw [isAdmissibleSeq_iff]
      refine ⟨fun s hs ↦ mem_indepSeq_eq_one_or_sub_one_le (by omega) hs, ?_⟩
      by_contra hno
      push Not at hno
      have hall1 : ∀ s ∈ indepSeq H, s = 1 := fun s hs ↦
        (mem_indepSeq_eq_one_or_sub_one_le (by omega) hs).resolve_right (not_le.mpr (hno s hs))
      have hrep : indepSeq H = Multiset.replicate m 1 := by
        rw [← hS_card]
        exact Multiset.eq_replicate_card.mpr hall1
      have hnm := card_eq_of_indepSeq_eq_replicate_one hr hrep
      omega
    have hS_fin : indepSeq H ∈ ℱ_fin :=
      hℱ_le_fin.mem_toFinset.mpr ⟨hS_card, hS_sum, hS_adm⟩
    have hbd := hS_bd (indepSeq H) hS_fin
    have hle_edges : dualTuranSeq r (indepSeq H) n ≤ #H.edges := by
      simpa [Fintype.card_fin] using dualTuranSeq_le_card_edges (H := H) rfl
    have hle_comp : dualTuranSeq r (indepSeq H) n ≤ dualTuranComp r n k m :=
      hHcard ▸ hle_edges
    have hle_real : (dualTuranSeq r (indepSeq H) n : ℝ) / (n.choose r : ℝ) ≤ f n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hle_comp) hc_pos.le
    exact hbd.trans hle_real
  have hlim_min := tendsto_dualTuranSeq_div_choose hr hS_min_mem.2.2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hupper
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hlower_ev (ε / 2) (by linarith))
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hlim_min (ε / 2) (by linarith)
  refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := hN₂ n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
  have h3 := hN₃ n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  rw [Real.dist_eq, abs_lt] at h3 ⊢
  constructor <;> linarith

/-- Convergence of `(dualTuranComp r n k m : ℝ) / (n.choose r : ℝ)` to
`dualTuranCompDensity r k m` for `3 ≤ r`, `0 < m`, and `m + r - 1 ≤ k`. -/
theorem tendsto_dualTuranComp_div_choose {r k m : ℕ} (hr : 3 ≤ r) (hm : 0 < m)
    (hk : m + r - 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ (dualTuranComp r n k m : ℝ) / (n.choose r : ℝ))
      atTop (nhds (dualTuranCompDensity r k m)) := by
  obtain ⟨L, _, _, hlim⟩ := tendsto_dualTuranComp_div_choose_sInf hr hm hk
  have hEq : dualTuranCompDensity r k m = L := by
    rw [dualTuranCompDensity_def]
    exact hlim.limUnder_eq
  rwa [hEq]

/-- **Section 2 line 172 characterization**: for `3 ≤ r`, `0 < m`, and `m + r - 1 ≤ k`,
`dualTuranCompDensity r k m` is the least element of `{dualTuranSeqDensity r S | S.card = m ∧
S.sum = k - 1 ∧ IsAdmissibleSeq r S}`. -/
theorem isLeast_dualTuranCompDensity {r k m : ℕ} (hr : 3 ≤ r) (hm : 0 < m)
    (hk : m + r - 1 ≤ k) :
    IsLeast {dualTuranSeqDensity r S | (S : Multiset ℕ)
        (_ : S.card = m) (_ : S.sum = k - 1) (_ : IsAdmissibleSeq r S)}
      (dualTuranCompDensity r k m) := by
  obtain ⟨L, _, hL_least, hlim⟩ := tendsto_dualTuranComp_div_choose_sInf hr hm hk
  have hEq : dualTuranCompDensity r k m = L := by
    rw [dualTuranCompDensity_def]
    exact hlim.limUnder_eq
  rw [hEq]
  refine ⟨?_, ?_⟩
  · rcases hL_least.1 with ⟨S, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨S, h1, h2, h3, rfl⟩
  · rintro x ⟨S, h1, h2, h3, rfl⟩
    exact hL_least.2 ⟨S, ⟨h1, h2, h3⟩, rfl⟩

/-- `dualTuranCompDensity r k m` equals the infimum of `dualTuranSeqDensity r S` over all
`r`-admissible multisets `S` with `S.card = m` and `S.sum = k - 1`. -/
theorem dualTuranCompDensity_eq_sInf {r k m : ℕ} (hr : 3 ≤ r) (hm : 0 < m)
    (hk : m + r - 1 ≤ k) :
    dualTuranCompDensity r k m =
      sInf {dualTuranSeqDensity r S | (S : Multiset ℕ)
        (_ : S.card = m) (_ : S.sum = k - 1) (_ : IsAdmissibleSeq r S)} :=
  (isLeast_dualTuranCompDensity hr hm hk).csInf_eq.symm

/-- Specialisation of `isLeast_dualTuranCompDensity` to `r = 3` (`m + 2 ≤ k`). -/
theorem isLeast_dualTuranCompDensity_three {k m : ℕ} (hm : 0 < m) (hk : m + 2 ≤ k) :
    IsLeast {dualTuranSeqDensity 3 S | (S : Multiset ℕ)
        (_ : S.card = m) (_ : S.sum = k - 1) (_ : IsAdmissibleSeq 3 S)}
      (dualTuranCompDensity 3 k m) :=
  isLeast_dualTuranCompDensity (by decide) hm (by omega)

end CompDensity

end Papers.arxiv_2207_10052
