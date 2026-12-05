module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Stephen G. Z. Smith,
   "Extending Grundy domination to $k$-Grundy domination", arXiv:2212.09861,
   https://arxiv.org/abs/2212.09861. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.KGrundy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Section 2: Degree-Based Bounds and Parameter Comparisons

Formalizes Section 2 of *Extending Grundy domination to $k$-Grundy domination* (`arXiv:2212.09861`),
establishing the maximal-$k$-$L$-sequence coverage and last-vertex properties, the minimum-degree
upper bound for the $k$-$L$-Grundy domination number, monotonicity in $k$, parameter comparison
inequalities under the standing hypothesis $1 \le k \le \delta(G)$, the resulting minimum-degree
upper bounds for the remaining variants, and explicit non-vacuity, tightness, and sharpness
witnesses.

## Main declarations

- **Strict separation & maximal-$k$-$L$-sequence coverage**:
  `kGrundyDominationNumber_add_one_le_kLGrundyDominationNumber_of_forall`,
  `kGrundyDominationNumber_add_one_le_kLGrundyDominationNumber`,
  `isKLGrundySeq_length_pos_of_maximal`,
  `forall_k_le_ncard_filter_neighborSet_of_maximal`,
  `exists_ncard_lt_adj_last_of_maximal_isKLGrundySeq`.
- **Minimum-degree upper bound on $\gamma_{\mathrm{gr}}^{L, k}$**:
  `kLGrundyDominationNumber_le_card_sub_minDegree_add`, `thm_degreeL`,
  `thm_degreeL_natCard`, `thm_degreeL_isRegularOfDegree`, `thm_degreeL_zero_eq`,
  `thm_degreeL_tight_cycleGraph_five`, `thm_degreeL_tight_top_fin_four`.
- **Monotonicity in $k$**: `prop_mono_k`, `prop_mono_k_le`, `prop_mono_k_witnesses`.
- **Comparison chain and sharpness**: `prop_comparison`, `prop_comparison_of_forall`,
  `prop_comparison_unconditional`,
  `not_kGrundy_le_kLGrundy_sub_one_top_fin_one`, `not_kGrundy_le_kLGrundy_sub_one_top_fin_two`,
  `not_kGrundy_le_kLGrundy_sub_one_pathGraph_three`, `not_kGrundy_le_kLGrundy_sub_one_zero_int`.
- **Derived degree bounds**: `kTGrundyDominationNumber_le_card_sub_minDegree_add`,
  `kGrundyDominationNumber_le_card_sub_minDegree_add_sub_one`,
  `kZGrundyDominationNumber_le_card_sub_minDegree_add_sub_one`,
  `cor_degreebound`, `cor_degreebound_kZGrundy`,
  `cor_degreebound_isRegularOfDegree`, `cor_degreebound_tight_cycleGraph_five`,
  `cor_degreebound_tight_top_fin_four`.

## Source correspondence

- `thm:degreeL` (`Main.tex:181`): `thm_degreeL` (with `Nat.card`, regular-graph, and $k = 0$
  companion statements `thm_degreeL_natCard`, `thm_degreeL_isRegularOfDegree`,
  `thm_degreeL_zero_eq`, plus non-complete and complete tightness benchmarks).
- Monotonicity proposition (`Main.tex:259`): `prop_mono_k` (exact $k < j$ quantifier) and
  `prop_mono_k_le` ($k \le j$ form).
- `prop:comparison` (`Main.tex:267`, under standing Section 1 assumption $1 \le k \le \delta(G)$ at
  `Main.tex:162`): `prop_comparison`, `prop_comparison_of_forall`,
  `prop_comparison_unconditional` (without `- 1`), and explicit sharpness witnesses when
  $k \le \delta(G)$ or $1 \le k$ is dropped.
- Corollary 2.4 (under standing assumption $1 \le k \le \delta(G)$):
  `cor_degreebound`, `cor_degreebound_kZGrundy`, `cor_degreebound_isRegularOfDegree`, and
  tightness witnesses on `cycleGraph 5` and `⊤ : SimpleGraph (Fin 4)`.
-/

@[expose] public section

namespace Papers.arxiv_2212_09861

open SimpleGraph

/-! ### 1. Strict Separation, Maximal-Sequence Coverage, and Minimum-Degree Upper Bounds -/

section DegreeL

variable {V : Type*}

private lemma ncard_lt_two_of_empty {α : Type*} {s : Set α} (hs : ∀ x, x ∉ s) : s.ncard < 2 := by
  have hemp : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr hs
  rw [hemp, Set.ncard_empty]
  decide

private lemma ncard_lt_two_of_subset_singleton {α : Type*} [Finite α] (s : Set α) (x : α)
    (hsub : ∀ a ∈ s, a = x) : s.ncard < 2 := by
  have hs : s ⊆ {x} := fun a ha ↦ Set.mem_singleton_iff.mpr (hsub a ha)
  exact lt_of_le_of_lt ((Set.ncard_le_ncard hs (Set.toFinite _)).trans_eq
    (Set.ncard_singleton x)) (by decide)

private lemma ncard_filter_neighborSet_eq (G : SimpleGraph V) {S : List V}
    (hnd : S.Nodup) (u : V) :
    ({j : Fin S.length | u ∈ G.neighborSet S[j]}).ncard =
      (G.neighborSet u ∩ {x : V | x ∈ S}).ncard := by
  let f : Fin S.length → V := fun j ↦ S[j]
  have hfinj : Function.Injective f := List.nodup_iff_injective_getElem.mp hnd
  have himg : f '' {j : Fin S.length | u ∈ G.neighborSet S[j]} =
      G.neighborSet u ∩ {x : V | x ∈ S} := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_neighborSet, f]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨hj.symm, List.getElem_mem _⟩
    · rintro ⟨hux, hxS⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxS; exact ⟨⟨j, hj⟩, hux.symm, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ hfinj]

private lemma ncard_mem_list_eq {S : List V} (hnd : S.Nodup) :
    ({x : V | x ∈ S} : Set V).ncard = S.length := by
  classical
  rw [show ({x : V | x ∈ S} : Set V) = (S.toFinset : Set V) by ext; simp,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]

/-- Vertex-wise strict separation: if `G` is a finite nonempty graph with `1 ≤ k` and every vertex
has at least `k` neighbors, then $\gamma_{\mathrm{gr}}^k(G) + 1 \le \gamma_{\mathrm{gr}}^{L, k}(G)$.
-/
theorem kGrundyDominationNumber_add_one_le_kLGrundyDominationNumber_of_forall [Finite V]
    [Nonempty V] {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ u : V, k ≤ (G.neighborSet u).ncard) :
    G.kGrundyDominationNumber k + 1 ≤ G.kLGrundyDominationNumber k := by
  obtain ⟨S, hS, hSlen⟩ := G.exists_isKGrundySeq_length_eq k
  have hSpos : 1 ≤ S.length := by rw [hSlen]; exact G.one_le_kGrundyDominationNumber hk
  let lastIdx : Fin S.length := ⟨S.length - 1, by omega⟩
  obtain ⟨u, hu⟩ := hS.2 lastIdx; rw [mem_kGrundyFootprint_iff] at hu
  let A_closed : Set (Fin S.length) :=
    {j : Fin S.length | j < lastIdx ∧ u ∈ G.closedNeighborSet S[j]}
  by_cases huS : u ∈ S
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem huS
    let mIdx : Fin S.length := ⟨m, hm⟩
    let B_open : Set (Fin S.length) := {j : Fin S.length | S[mIdx] ∈ G.neighborSet S[j]}
    let A_all : Set (Fin S.length) := {j : Fin S.length | S[mIdx] ∈ G.closedNeighborSet S[j]}
    have hA_all_eq : A_all = insert lastIdx A_closed := by
      ext j; simp only [A_all, A_closed, Set.mem_ofPred_eq, Set.mem_insert_iff]
      refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
      · rcases lt_trichotomy j lastIdx with hlt | rfl | hgt
        · exact Or.inr ⟨hlt, hj⟩
        · exact Or.inl rfl
        · exfalso; change lastIdx.1 < j.1 at hgt; have := j.2; dsimp [lastIdx] at hgt; omega
      · rcases hj with rfl | h
        · exact hu.1
        · exact h.2
    have hnot_last : lastIdx ∉ A_closed := fun h ↦ lt_irrefl _ h.1
    have hA_all_card : A_all.ncard = A_closed.ncard + 1 := by
      rw [hA_all_eq, Set.ncard_insert_of_notMem hnot_last (Set.toFinite _)]
    have hB_sub : B_open ⊆ A_all \ {mIdx} := fun j hj ↦
      ⟨G.neighborSet_subset_closedNeighborSet _ hj, fun hjm ↦ by
        rw [hjm] at hj; exact G.loopless.irrefl S[mIdx] hj⟩
    have hm_mem : mIdx ∈ A_all := G.self_mem_closedNeighborSet S[mIdx]
    have hB_card_lt : B_open.ncard < k := by
      have hdiff : (A_all \ {mIdx}).ncard + 1 = A_all.ncard := by
        rw [← Set.ncard_insert_of_notMem (fun (h : mIdx ∈ A_all \ {mIdx}) ↦ h.2 rfl)
          (Set.toFinite _), Set.insert_sdiff_singleton, Set.insert_eq_of_mem hm_mem]
      have hle := Set.ncard_le_ncard hB_sub (Set.toFinite _)
      have hlt : A_closed.ncard < k := hu.2
      omega
    have hinter_card : (G.neighborSet S[mIdx] ∩ {x : V | x ∈ S}).ncard < k :=
      (ncard_filter_neighborSet_eq G hS.nodup S[mIdx]).symm.trans_lt hB_card_lt
    have hex_w : ∃ w ∈ G.neighborSet S[mIdx], w ∉ S := by
      by_contra hnone; push Not at hnone
      rw [Set.inter_eq_left.mpr fun w hw ↦ hnone w hw] at hinter_card
      exact absurd hinter_card (not_lt_of_ge (hdeg S[mIdx]))
    obtain ⟨w, hw_adj, hwS⟩ := hex_w
    have hSw : G.IsKLGrundySeq k (S ++ [w]) := (G.isKLGrundySeq_concat_iff k S w).mpr
      ⟨hS.isKLGrundySeq, hwS, S[mIdx], G.neighborSet_subset_closedNeighborSet _ hw_adj.symm,
        hB_card_lt⟩
    have hle := hSw.length_le_kLGrundyDominationNumber
    simp only [List.length_append, List.length_singleton, hSlen] at hle; exact hle
  · let S₀ := S.take (S.length - 1)
    let v_last := S[lastIdx]
    have hS₀_len : S₀.length = S.length - 1 := by simp [S₀]
    have huS₀ : u ∉ S₀ := fun h ↦ huS (List.take_subset _ _ h)
    have hv_not_S₀ : v_last ∉ S₀ := by
      have hS_eq : S₀ ++ [v_last] = S := by
        simp [S₀, v_last, lastIdx, Nat.sub_add_cancel hSpos]
      intro hv; exact (List.nodup_append.mp (hS_eq ▸ hS.nodup)).2.2 v_last hv v_last (by simp) rfl
    have hv_ne_u : v_last ≠ u := fun heq ↦ huS (heq ▸ List.getElem_mem _)
    have hS₀_L : G.IsKLGrundySeq k S₀ := IsKLGrundySeq.take hS.isKLGrundySeq (S.length - 1)
    have hle_take : S₀.length ≤ S.length := (List.length_take_le _ _).trans (Nat.sub_le _ _)
    have hS₀u : G.IsKLGrundySeq k (S₀ ++ [u]) := by
      refine (G.isKLGrundySeq_concat_iff k S₀ u).mpr
        ⟨hS₀_L, huS₀, u, G.self_mem_closedNeighborSet u, ?_⟩
      let ι : Fin S₀.length → Fin S.length := Fin.castLE hle_take
      have hsub : ι '' {j : Fin S₀.length | u ∈ G.neighborSet S₀[j]} ⊆ A_closed := by
        rintro _ ⟨j, hj, rfl⟩
        exact ⟨by change j.1 < S.length - 1; omega, G.neighborSet_subset_closedNeighborSet _
          (by simpa [ι, S₀, List.getElem_take] using hj)⟩
      calc
        ({j : Fin S₀.length | u ∈ G.neighborSet S₀[j]}).ncard
          = (ι '' {j : Fin S₀.length | u ∈ G.neighborSet S₀[j]}).ncard :=
            (Set.ncard_image_of_injective _ (Fin.castLE_injective hle_take)).symm
        _ ≤ A_closed.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ < k := hu.2
    have hS' : G.IsKLGrundySeq k ((S₀ ++ [u]) ++ [v_last]) := by
      refine (G.isKLGrundySeq_concat_iff k (S₀ ++ [u]) v_last).mpr
        ⟨hS₀u, by simp [hv_not_S₀, hv_ne_u], u, hu.1, ?_⟩
      let B := {j : Fin (S₀ ++ [u]).length | u ∈ G.neighborSet (S₀ ++ [u])[j]}
      have hsub : Fin.val '' B ⊆ Fin.val '' A_closed := by
        rintro _ ⟨j, hj, rfl⟩
        have hj_ne : j.1 ≠ S₀.length := fun heq ↦ by
          have hget : (S₀ ++ [u])[j] = u := by simp [heq]
          change u ∈ G.neighborSet (S₀ ++ [u])[j] at hj
          rw [hget] at hj; exact G.loopless.irrefl u hj
        have hjlt : j.1 < S₀.length := by have := j.2; simp at this; omega
        refine ⟨⟨j.1, lt_of_lt_of_le hjlt hle_take⟩,
          ⟨by change j.1 < S.length - 1; omega, G.neighborSet_subset_closedNeighborSet _ ?_⟩, rfl⟩
        change u ∈ G.neighborSet (S₀ ++ [u])[j] at hj
        exact show u ∈ G.neighborSet S[j.1] by
          simpa [S₀, List.getElem_append_left hjlt, List.getElem_take] using hj
      calc
        B.ncard = (Fin.val '' B).ncard := (Set.ncard_image_of_injective B Fin.val_injective).symm
        _ ≤ (Fin.val '' A_closed).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = A_closed.ncard := Set.ncard_image_of_injective A_closed Fin.val_injective
        _ < k := hu.2
    have hle := hS'.length_le_kLGrundyDominationNumber
    simp only [List.length_append, List.length_singleton, hS₀_len] at hle; omega

/-- **Strict separation under minimum degree**: if `G` is a finite nonempty graph with `1 ≤ k`
and `k ≤ G.minDegree`, then $\gamma_{\mathrm{gr}}^k(G) + 1 \le \gamma_{\mathrm{gr}}^{L, k}(G)$. -/
theorem kGrundyDominationNumber_add_one_le_kLGrundyDominationNumber [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hdeg : k ≤ G.minDegree) :
    G.kGrundyDominationNumber k + 1 ≤ G.kLGrundyDominationNumber k :=
  kGrundyDominationNumber_add_one_le_kLGrundyDominationNumber_of_forall hk fun u ↦ by
    rw [G.ncard_neighborSet]; exact hdeg.trans (G.minDegree_le_degree u)

/-- Any inclusion-maximal $k$-$L$-sequence in a nonempty graph with `1 ≤ k` is nonempty. -/
lemma isKLGrundySeq_length_pos_of_maximal [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) {S : List V} (_hS : G.IsKLGrundySeq k S)
    (hmax : ∀ w : V, w ∉ S → ¬ G.IsKLGrundySeq k (S ++ [w])) : 0 < S.length := by
  by_contra hzero
  have hnil : S = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hzero)
  subst hnil; obtain ⟨v⟩ := ‹Nonempty V›
  exact hmax v List.not_mem_nil ((G.isKLGrundySeq_singleton_iff k v).mpr hk)

/-- **Maximal-$k$-$L$-sequence neighborhood coverage**: if every vertex of `G` has at least `k`
neighbors and `S` is an inclusion-maximal $k$-$L$-sequence, then every vertex `u` appears in at
least `k` open neighborhoods among the vertices of `S`. -/
theorem forall_k_le_ncard_filter_neighborSet_of_maximal
    {G : SimpleGraph V} {k : ℕ} (hdeg : ∀ u : V, k ≤ (G.neighborSet u).ncard)
    {S : List V} (hS : G.IsKLGrundySeq k S)
    (hmax : ∀ w : V, w ∉ S → ¬ G.IsKLGrundySeq k (S ++ [w])) (u : V) :
    k ≤ ({j : Fin S.length | S[j] ∈ G.neighborSet u} : Set (Fin S.length)).ncard := by
  by_contra hlt; push Not at hlt
  have heq : {j : Fin S.length | S[j] ∈ G.neighborSet u} =
      {j : Fin S.length | u ∈ G.neighborSet S[j]} := by
    ext j; simp only [Set.mem_ofPred_eq, mem_neighborSet, adj_comm]
  rw [heq] at hlt
  by_cases huS : u ∈ S
  · have hinter : (G.neighborSet u ∩ {x : V | x ∈ S}).ncard < k := by
      rwa [← ncard_filter_neighborSet_eq G hS.nodup u]
    have hex_w : ∃ w ∈ G.neighborSet u, w ∉ S := by
      by_contra hnone; push Not at hnone
      rw [Set.inter_eq_left.mpr fun w hw ↦ hnone w hw] at hinter
      exact absurd hinter (not_lt_of_ge (hdeg u))
    obtain ⟨w, hw_adj, hwS⟩ := hex_w
    exact hmax w hwS ((G.isKLGrundySeq_concat_iff k S w).mpr
      ⟨hS, hwS, u, G.neighborSet_subset_closedNeighborSet _ hw_adj.symm, hlt⟩)
  · exact hmax u huS ((G.isKLGrundySeq_concat_iff k S u).mpr
      ⟨hS, huS, u, G.self_mem_closedNeighborSet u, hlt⟩)

/-- Minimum-degree specialization of `forall_k_le_ncard_filter_neighborSet_of_maximal`. -/
theorem forall_k_le_ncard_filter_neighborSet_of_maximal_minDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hdeg : k ≤ G.minDegree) {S : List V}
    (hS : G.IsKLGrundySeq k S) (hmax : ∀ w : V, w ∉ S → ¬ G.IsKLGrundySeq k (S ++ [w]))
    (u : V) :
    k ≤ ({j : Fin S.length | S[j] ∈ G.neighborSet u} : Set (Fin S.length)).ncard :=
  forall_k_le_ncard_filter_neighborSet_of_maximal (fun v ↦ by
    rw [G.ncard_neighborSet]; exact hdeg.trans (G.minDegree_le_degree v)) hS hmax u

/-- Regular-graph specialization of `forall_k_le_ncard_filter_neighborSet_of_maximal`. -/
theorem forall_k_le_ncard_filter_neighborSet_of_maximal_isRegularOfDegree
    {G : SimpleGraph V} [LocallyFinite G] {d k : ℕ} (hreg : G.IsRegularOfDegree d) (hkd : k ≤ d)
    {S : List V} (hS : G.IsKLGrundySeq k S)
    (hmax : ∀ w : V, w ∉ S → ¬ G.IsKLGrundySeq k (S ++ [w])) (u : V) :
    k ≤ ({j : Fin S.length | S[j] ∈ G.neighborSet u} : Set (Fin S.length)).ncard :=
  forall_k_le_ncard_filter_neighborSet_of_maximal (fun v ↦ by
    rw [G.ncard_neighborSet, hreg v]; exact hkd) hS hmax u

/-- **Maximal-$k$-$L$-sequence last-vertex lemma**: under `∀ u, k ≤ (G.neighborSet u).ncard`,
the last vertex `S[S.length - 1]` of any nonempty maximal $k$-$L$-sequence has a neighbor `y` that
appears in exactly `k - 1` strictly earlier open neighborhoods (and `k` open neighborhoods in all
of `S`). -/
theorem exists_ncard_lt_adj_last_of_maximal_isKLGrundySeq {G : SimpleGraph V} {k : ℕ}
    (hdeg : ∀ u : V, k ≤ (G.neighborSet u).ncard) {S : List V}
    (hS : G.IsKLGrundySeq k S) (hmax : ∀ w : V, w ∉ S → ¬ G.IsKLGrundySeq k (S ++ [w]))
    (hpos : 0 < S.length) :
    ∃ y : V, G.Adj (S[S.length - 1]) y ∧
      ({j : Fin S.length | j.1 < S.length - 1 ∧ y ∈ G.neighborSet S[j]}).ncard = k - 1 ∧
      ({j : Fin S.length | y ∈ G.neighborSet S[j]}).ncard = k := by
  let lastIdx : Fin S.length := ⟨S.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
  let x := S[lastIdx]
  have hcov := forall_k_le_ncard_filter_neighborSet_of_maximal hdeg hS hmax
  have hx_not_foot : x ∉ G.kLGrundyFootprint k S lastIdx := by
    intro hmem; have hcard := ((mem_kLGrundyFootprint_iff ..).mp hmem).2
    have hsub : {j : Fin S.length | S[j] ∈ G.neighborSet x} ⊆
        {j : Fin S.length | j < lastIdx ∧ x ∈ G.neighborSet S[j]} := by
      intro j hj
      have hj_ne : j ≠ lastIdx := fun heq ↦ G.loopless.irrefl x (by simp [heq, x] at hj)
      have hjlt : j < lastIdx := lt_of_le_of_ne (by change j.1 ≤ S.length - 1; have := j.2; omega)
        hj_ne
      exact ⟨hjlt, hj.symm⟩
    exact absurd ((hcov x).trans (Set.ncard_le_ncard hsub (Set.toFinite _))) (not_le_of_gt hcard)
  obtain ⟨y, hy_mem⟩ := hS.2 lastIdx; rw [mem_kLGrundyFootprint_iff] at hy_mem
  have hy_ne : y ≠ x := fun heq ↦ hx_not_foot (heq ▸ hy_mem)
  have hxy : G.Adj x y := hy_mem.1.resolve_left hy_ne
  let A_pre := {j : Fin S.length | j.1 < S.length - 1 ∧ y ∈ G.neighborSet S[j]}
  let A_all := {j : Fin S.length | y ∈ G.neighborSet S[j]}
  have hA_eq : A_all = insert lastIdx A_pre := by
    ext j; simp only [A_all, A_pre, Set.mem_ofPred_eq, Set.mem_insert_iff]
    refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
    · by_cases hjeq : j = lastIdx
      · exact Or.inl hjeq
      · exact Or.inr ⟨by have := j.2; have : j.1 ≠ S.length - 1 := fun h ↦ hjeq (Fin.ext h); omega,
          hj⟩
    · rcases hj with rfl | h
      · exact hxy
      · exact h.2
  have hnot_last : lastIdx ∉ A_pre := fun h ↦ lt_irrefl _ h.1
  have hA_card : A_all.ncard = A_pre.ncard + 1 := by
    rw [hA_eq, Set.ncard_insert_of_notMem hnot_last (Set.toFinite _)]
  have hcov_y : k ≤ A_all.ncard := by
    have heq : A_all = {j : Fin S.length | S[j] ∈ G.neighborSet y} := by
      ext j; simp [A_all, mem_neighborSet, adj_comm]
    rw [heq]; exact hcov y
  have hA_pre_eq : A_pre = {j : Fin S.length | j < lastIdx ∧ y ∈ G.neighborSet S[j]} := rfl
  have hpre_lt : A_pre.ncard < k := hA_pre_eq ▸ hy_mem.2
  exact ⟨y, hxy, show A_pre.ncard = k - 1 by omega, show A_all.ncard = k by omega⟩

private lemma kLGrundyDominationNumber_le_natCard_sub_add_of_forall [Finite V] [Nonempty V]
    {G : SimpleGraph V} {d : ℕ} (hdeg : ∀ u : V, d ≤ (G.neighborSet u).ncard) (k : ℕ) :
    G.kLGrundyDominationNumber k ≤ Nat.card V - d + k := by
  have hd_lt : d < Nat.card V := by
    obtain ⟨u⟩ := ‹Nonempty V›
    have hlt := Set.ncard_lt_ncard (s := G.neighborSet u) (t := Set.univ)
      (Set.ssubset_univ_iff.mpr fun heq ↦
        G.loopless.irrefl u (show u ∈ G.neighborSet u from heq ▸ Set.mem_univ u)) (Set.toFinite _)
    rw [Set.ncard_univ] at hlt; exact lt_of_le_of_lt (hdeg u) hlt
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    by_cases hdk : d < k
    · have hle := G.kLGrundyDominationNumber_le_natCard k; omega
    · have hkd : k ≤ d := le_of_not_gt hdk
      obtain ⟨S, hS, hSlen⟩ := G.exists_isKLGrundySeq_length_eq k
      have hmax : ∀ w : V, w ∉ S → ¬ G.IsKLGrundySeq k (S ++ [w]) := fun w _ hSw ↦ by
        have hle := hSw.length_le_kLGrundyDominationNumber
        simp only [List.length_append, List.length_singleton, hSlen] at hle; omega
      have hpos : 0 < S.length := isKLGrundySeq_length_pos_of_maximal hk hS hmax
      obtain ⟨y, _, _, hy_count⟩ := exists_ncard_lt_adj_last_of_maximal_isKLGrundySeq
        (fun u ↦ hkd.trans (hdeg u)) hS hmax hpos
      have hinter : (G.neighborSet y ∩ {x : V | x ∈ S}).ncard = k := by
        rwa [← ncard_filter_neighborSet_eq G hS.nodup y]
      have hsplit_N : (G.neighborSet y ∩ {x : V | x ∈ S}).ncard +
          (G.neighborSet y \ {x : V | x ∈ S}).ncard = (G.neighborSet y).ncard := by
        rw [← Set.ncard_union_eq (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
          (Set.toFinite _) (Set.toFinite _), Set.inter_union_sdiff]
      have hsplit_V : ({x : V | x ∈ S} : Set V).ncard + ({x : V | x ∈ S}ᶜ : Set V).ncard =
          Nat.card V := by
        rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
          Set.union_compl_self, Set.ncard_univ]
      have hdiff_le : (G.neighborSet y \ {x : V | x ∈ S}).ncard ≤
          ({x : V | x ∈ S}ᶜ : Set V).ncard :=
        Set.ncard_le_ncard (fun _ h ↦ h.2) (Set.toFinite _)
      have hS_ncard : ({x : V | x ∈ S} : Set V).ncard = S.length := ncard_mem_list_eq hS.nodup
      have hdy := hdeg y; omega

/-- **Minimum-degree upper bound on $\gamma_{\mathrm{gr}}^{L, k}$**: for every finite nonempty
graph `G` and every $k \in \mathbb{N}$,
$\gamma_{\mathrm{gr}}^{L, k}(G) \le |V(G)| - \delta(G) + k$. -/
theorem kLGrundyDominationNumber_le_card_sub_minDegree_add [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.kLGrundyDominationNumber k ≤ Fintype.card V - G.minDegree + k := by
  simpa [Nat.card_eq_fintype_card] using
    kLGrundyDominationNumber_le_natCard_sub_add_of_forall (G := G) (d := G.minDegree)
      (fun u ↦ by rw [G.ncard_neighborSet]; exact G.minDegree_le_degree u) k

/-- **Minimum-degree upper bound on $\gamma_{\mathrm{gr}}^{t, k}$**: for every finite nonempty
graph `G` and every $k \in \mathbb{N}$,
$\gamma_{\mathrm{gr}}^{t, k}(G) \le |V(G)| - \delta(G) + k$. -/
theorem kTGrundyDominationNumber_le_card_sub_minDegree_add [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.kTGrundyDominationNumber k ≤ Fintype.card V - G.minDegree + k :=
  (G.kTGrundyDominationNumber_le_kLGrundyDominationNumber k).trans
    (kLGrundyDominationNumber_le_card_sub_minDegree_add G k)

/-- **Minimum-degree upper bound on $\gamma_{\mathrm{gr}}^k$**: for every finite nonempty graph
`G` with $1 \le k \le \delta(G)$,
$\gamma_{\mathrm{gr}}^k(G) \le |V(G)| - \delta(G) + k - 1$. -/
theorem kGrundyDominationNumber_le_card_sub_minDegree_add_sub_one [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hdeg : k ≤ G.minDegree) :
    G.kGrundyDominationNumber k ≤ Fintype.card V - G.minDegree + k - 1 := by
  have h1 := kGrundyDominationNumber_add_one_le_kLGrundyDominationNumber G hk hdeg
  have h2 := kLGrundyDominationNumber_le_card_sub_minDegree_add G k
  omega

/-- **Minimum-degree upper bound on $\gamma_{\mathrm{gr}}^{Z, k}$**: for every finite nonempty
graph `G` with $1 \le k \le \delta(G)$,
$\gamma_{\mathrm{gr}}^{Z, k}(G) \le |V(G)| - \delta(G) + k - 1$. -/
theorem kZGrundyDominationNumber_le_card_sub_minDegree_add_sub_one [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hdeg : k ≤ G.minDegree) :
    G.kZGrundyDominationNumber k ≤ Fintype.card V - G.minDegree + k - 1 :=
  (G.kZGrundyDominationNumber_le_kGrundyDominationNumber k).trans
    (kGrundyDominationNumber_le_card_sub_minDegree_add_sub_one G hk hdeg)

/-- Regular-graph specialization of the upper bound for $\gamma_{\mathrm{gr}}^{L, k}$ and
$\gamma_{\mathrm{gr}}^{t, k}$. -/
theorem isRegularOfDegree_kLGrundyDominationNumber_le [Finite V] [Nonempty V] {G : SimpleGraph V}
    [LocallyFinite G] {d : ℕ} (hreg : G.IsRegularOfDegree d) (k : ℕ) :
    G.kLGrundyDominationNumber k ≤ Nat.card V - d + k :=
  kLGrundyDominationNumber_le_natCard_sub_add_of_forall
    (fun u ↦ by rw [G.ncard_neighborSet, hreg u]) k

/-- Regular-graph specialization of the upper bound for $\gamma_{\mathrm{gr}}^k$ and
$\gamma_{\mathrm{gr}}^{Z, k}$ when $1 \le k \le d$. -/
theorem isRegularOfDegree_kGrundyDominationNumber_le [Finite V] [Nonempty V] {G : SimpleGraph V}
    [LocallyFinite G] {d k : ℕ} (hreg : G.IsRegularOfDegree d) (hk : 1 ≤ k) (hkd : k ≤ d) :
    G.kGrundyDominationNumber k ≤ Nat.card V - d + k - 1 := by
  have h1 := kGrundyDominationNumber_add_one_le_kLGrundyDominationNumber_of_forall hk
    (fun u ↦ by rw [G.ncard_neighborSet, hreg u]; exact hkd)
  have h2 := isRegularOfDegree_kLGrundyDominationNumber_le hreg k
  omega

private lemma isKTGrundySeq_two_cycleGraph_five :
    (cycleGraph 5).IsKTGrundySeq 2 [0, 1, 2, 3, 4] := by
  refine ⟨by decide, fun i ↦ ?_⟩
  fin_cases i <;> dsimp
  · refine ⟨1, (mem_kTGrundyFootprint_iff ..).mpr
      ⟨by rw [mem_neighborSet, cycleGraph_adj]; decide,
        ncard_lt_two_of_subset_singleton _ ⟨1, by decide⟩ fun j hj ↦ ?_⟩⟩
    exact absurd hj.1 (Fin.not_lt_zero j)
  · refine ⟨2, (mem_kTGrundyFootprint_iff ..).mpr
      ⟨by rw [mem_neighborSet, cycleGraph_adj]; decide,
        ncard_lt_two_of_subset_singleton _ ⟨1, by decide⟩ fun j ⟨hjlt, hjmem⟩ ↦ ?_⟩⟩
    fin_cases j <;>
      first
      | exact absurd hjlt (by decide)
      | exact absurd hjmem (by rw [mem_neighborSet, cycleGraph_adj]; decide)
  · refine ⟨3, (mem_kTGrundyFootprint_iff ..).mpr
      ⟨by rw [mem_neighborSet, cycleGraph_adj]; decide,
        ncard_lt_two_of_subset_singleton _ ⟨1, by decide⟩ fun j ⟨hjlt, hjmem⟩ ↦ ?_⟩⟩
    fin_cases j <;>
      first
      | rfl
      | exact absurd hjlt (by decide)
      | exact absurd hjmem (by rw [mem_neighborSet, cycleGraph_adj]; decide)
  · refine ⟨2, (mem_kTGrundyFootprint_iff ..).mpr
      ⟨by rw [mem_neighborSet, cycleGraph_adj]; decide,
        ncard_lt_two_of_subset_singleton _ ⟨1, by decide⟩ fun j ⟨hjlt, hjmem⟩ ↦ ?_⟩⟩
    fin_cases j <;>
      first
      | rfl
      | exact absurd hjlt (by decide)
      | exact absurd hjmem (by rw [mem_neighborSet, cycleGraph_adj]; decide)
  · refine ⟨0, (mem_kTGrundyFootprint_iff ..).mpr
      ⟨by rw [mem_neighborSet, cycleGraph_adj]; decide,
        ncard_lt_two_of_subset_singleton _ ⟨1, by decide⟩ fun j ⟨hjlt, hjmem⟩ ↦ ?_⟩⟩
    fin_cases j <;>
      first
      | rfl
      | exact absurd hjlt (by decide)
      | exact absurd hjmem (by rw [mem_neighborSet, cycleGraph_adj]; decide)

private lemma minDegree_cycleGraph_five : (cycleGraph 5).minDegree = 2 := by
  have hreg : (cycleGraph 5).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le (n := 2)
  exact hreg.minDegree_eq

/-- For every finite nonempty graph $G$ and every $k \in \mathbb{N}$,
$\gamma_{\mathrm{gr}}^{L, k}(G) \le |V(G)| - \delta(G) + k$. -/
theorem thm_degreeL [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.kLGrundyDominationNumber k ≤ Fintype.card V - G.minDegree + k :=
  kLGrundyDominationNumber_le_card_sub_minDegree_add G k

/-- `Nat.card` form of the minimum-degree upper bound on $\gamma_{\mathrm{gr}}^{L, k}$. -/
theorem thm_degreeL_natCard [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    G.kLGrundyDominationNumber k ≤ Nat.card V - G.minDegree + k := by
  rw [Nat.card_eq_fintype_card]
  exact thm_degreeL G k

/-- Regular-graph specialization of the upper bound on $\gamma_{\mathrm{gr}}^{L, k}$: if $G$ is a
finite nonempty $d$-regular graph, then $\gamma_{\mathrm{gr}}^{L, k}(G) \le |V(G)| - d + k$. -/
theorem thm_degreeL_isRegularOfDegree [Finite V] [Nonempty V] {G : SimpleGraph V} [LocallyFinite G]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (k : ℕ) :
    G.kLGrundyDominationNumber k ≤ Nat.card V - d + k :=
  isRegularOfDegree_kLGrundyDominationNumber_le hreg k

/-- At $k = 0$, $\gamma_{\mathrm{gr}}^{L, 0}(G) = 0$ and the minimum-degree bound reduces to
$0 \le |V(G)| - \delta(G)$. -/
theorem thm_degreeL_zero_eq [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.kLGrundyDominationNumber 0 = 0 ∧
      G.kLGrundyDominationNumber 0 ≤ Fintype.card V - G.minDegree + 0 :=
  ⟨G.kLGrundyDominationNumber_zero, thm_degreeL G 0⟩

/-- Genuine non-complete benchmark for the minimum-degree bound on `cycleGraph 5` ($C_5 \ne K_5$,
$\delta(C_5) = 2$): equality holds at $k = 2$ ($\gamma_{\mathrm{gr}}^{L, 2}(C_5) = 5$), while
$k = 0$ and $k = 3 > \delta(C_5)$ satisfy strict inequalities. -/
theorem thm_degreeL_tight_cycleGraph_five :
    cycleGraph 5 ≠ ⊤ ∧ (cycleGraph 5).minDegree = 2 ∧
      (cycleGraph 5).kLGrundyDominationNumber 2 = 5 ∧
      (cycleGraph 5).kLGrundyDominationNumber 2 =
        Fintype.card (Fin 5) - (cycleGraph 5).minDegree + 2 ∧
      (cycleGraph 5).kLGrundyDominationNumber 0 <
        Fintype.card (Fin 5) - (cycleGraph 5).minDegree + 0 ∧
      (cycleGraph 5).kLGrundyDominationNumber 3 <
        Fintype.card (Fin 5) - (cycleGraph 5).minDegree + 3 := by
  have hne : cycleGraph 5 ≠ ⊤ := mt cycleGraph_eq_top_iff.mp (by decide)
  have hmin : (cycleGraph 5).minDegree = 2 := minDegree_cycleGraph_five
  have hL2 : (cycleGraph 5).kLGrundyDominationNumber 2 = 5 := by
    have hge : 5 ≤ (cycleGraph 5).kLGrundyDominationNumber 2 :=
      isKTGrundySeq_two_cycleGraph_five.isKLGrundySeq.length_le_kLGrundyDominationNumber
    have hle : (cycleGraph 5).kLGrundyDominationNumber 2 ≤ 5 := by
      simpa [hmin] using thm_degreeL (cycleGraph 5) 2
    exact le_antisymm hle hge
  have hL3 : (cycleGraph 5).kLGrundyDominationNumber 3 = 5 := by
    have hge : 5 ≤ (cycleGraph 5).kLGrundyDominationNumber 3 :=
      (isKTGrundySeq_two_cycleGraph_five.isKLGrundySeq.mono_k
        (by decide : 2 ≤ 3)).length_le_kLGrundyDominationNumber
    have hle : (cycleGraph 5).kLGrundyDominationNumber 3 ≤ 5 := by
      simpa using (cycleGraph 5).kLGrundyDominationNumber_le_card 3
    exact le_antisymm hle hge
  refine ⟨hne, hmin, hL2, ?_, ?_, ?_⟩
  · simp [hL2, hmin]
  · simp [hmin]
  · simp [hL3, hmin]

private lemma isKTGrundySeq_two_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).IsKTGrundySeq 2 [0, 1, 2] := by
  refine ⟨by decide, fun i ↦ ?_⟩
  fin_cases i <;> dsimp
  · refine ⟨1, (mem_kTGrundyFootprint_iff ..).mpr
      ⟨by decide, ncard_lt_two_of_empty fun j hj ↦ absurd hj.1 (Fin.not_lt_zero j)⟩⟩
  · refine ⟨0, (mem_kTGrundyFootprint_iff ..).mpr
      ⟨by decide, ncard_lt_two_of_empty fun j ⟨hjlt, hjmem⟩ ↦ ?_⟩⟩
    have hj0 : j = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp hjlt)
    subst hj0; simp at hjmem
  · refine ⟨0, (mem_kTGrundyFootprint_iff ..).mpr
      ⟨by decide, ncard_lt_two_of_subset_singleton _ ⟨1, by decide⟩ fun j ⟨hjlt, hjmem⟩ ↦ ?_⟩⟩
    fin_cases j
    · simp at hjmem
    · rfl
    · exact absurd hjlt (lt_irrefl _)

private lemma top_fin_four_kTGrundyDominationNumber_two :
    (⊤ : SimpleGraph (Fin 4)).kTGrundyDominationNumber 2 = 3 := by
  have hmin : (⊤ : SimpleGraph (Fin 4)).minDegree = 3 := by rw [minDegree_top, Fintype.card_fin]
  have hle : (⊤ : SimpleGraph (Fin 4)).kTGrundyDominationNumber 2 ≤ 3 := by
    have hup := kTGrundyDominationNumber_le_card_sub_minDegree_add (⊤ : SimpleGraph (Fin 4)) 2
    rw [hmin, Fintype.card_fin] at hup; omega
  have hge : 3 ≤ (⊤ : SimpleGraph (Fin 4)).kTGrundyDominationNumber 2 :=
    isKTGrundySeq_two_top_fin_four.length_le_kTGrundyDominationNumber
  exact le_antisymm hle hge

private lemma top_fin_four_kLGrundyDominationNumber_two :
    (⊤ : SimpleGraph (Fin 4)).kLGrundyDominationNumber 2 = 3 := by
  have hmin : (⊤ : SimpleGraph (Fin 4)).minDegree = 3 := by rw [minDegree_top, Fintype.card_fin]
  have hle : (⊤ : SimpleGraph (Fin 4)).kLGrundyDominationNumber 2 ≤ 3 := by
    have hup := thm_degreeL (⊤ : SimpleGraph (Fin 4)) 2
    rw [hmin, Fintype.card_fin] at hup; omega
  have hge : 3 ≤ (⊤ : SimpleGraph (Fin 4)).kLGrundyDominationNumber 2 :=
    isKTGrundySeq_two_top_fin_four.isKLGrundySeq.length_le_kLGrundyDominationNumber
  exact le_antisymm hle hge

/-- Complete-graph tightness benchmark for the minimum-degree bound on `⊤ : SimpleGraph (Fin 4)`
at $k = 2$: $\gamma_{\mathrm{gr}}^{L, 2}(K_4) = 3 = 4 - \delta(K_4) + 2$. -/
theorem thm_degreeL_tight_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).minDegree = 3 ∧
      (⊤ : SimpleGraph (Fin 4)).kLGrundyDominationNumber 2 = 3 ∧
      (⊤ : SimpleGraph (Fin 4)).kLGrundyDominationNumber 2 =
        Fintype.card (Fin 4) - (⊤ : SimpleGraph (Fin 4)).minDegree + 2 := by
  have hmin : (⊤ : SimpleGraph (Fin 4)).minDegree = 3 := by
    rw [minDegree_top, Fintype.card_fin]
  have hL : (⊤ : SimpleGraph (Fin 4)).kLGrundyDominationNumber 2 = 3 :=
    top_fin_four_kLGrundyDominationNumber_two
  refine ⟨hmin, hL, ?_⟩
  simp [hL, hmin]

end DegreeL

/-! ### 2. Monotonicity in $k$ -/

section Monotonicity

variable {V : Type*}

/-- Monotonicity of all four $k$-Grundy domination numbers under strict increase $k < j$. -/
theorem prop_mono_k [Finite V] (G : SimpleGraph V) {k j : ℕ} (hkj : k < j) :
    G.kGrundyDominationNumber k ≤ G.kGrundyDominationNumber j ∧
      G.kLGrundyDominationNumber k ≤ G.kLGrundyDominationNumber j ∧
      G.kZGrundyDominationNumber k ≤ G.kZGrundyDominationNumber j ∧
      G.kTGrundyDominationNumber k ≤ G.kTGrundyDominationNumber j :=
  ⟨G.kGrundyDominationNumber_mono_k hkj.le, G.kLGrundyDominationNumber_mono_k hkj.le,
    G.kZGrundyDominationNumber_mono_k hkj.le, G.kTGrundyDominationNumber_mono_k hkj.le⟩

/-- Monotonicity of all four $k$-Grundy domination numbers under weak increase $k \le j$. -/
theorem prop_mono_k_le [Finite V] (G : SimpleGraph V) {k j : ℕ} (hkj : k ≤ j) :
    G.kGrundyDominationNumber k ≤ G.kGrundyDominationNumber j ∧
      G.kLGrundyDominationNumber k ≤ G.kLGrundyDominationNumber j ∧
      G.kZGrundyDominationNumber k ≤ G.kZGrundyDominationNumber j ∧
      G.kTGrundyDominationNumber k ≤ G.kTGrundyDominationNumber j :=
  ⟨G.kGrundyDominationNumber_mono_k hkj, G.kLGrundyDominationNumber_mono_k hkj,
    G.kZGrundyDominationNumber_mono_k hkj, G.kTGrundyDominationNumber_mono_k hkj⟩

private lemma isKZGrundySeq_two_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).IsKZGrundySeq 2 [0, 1] := by
  refine ⟨by decide, fun i ↦ ?_⟩
  fin_cases i <;> dsimp
  · refine ⟨2, (mem_kZGrundyFootprint_iff ..).mpr
      ⟨by decide, ncard_lt_two_of_empty fun j hj ↦ absurd hj.1 (Fin.not_lt_zero j)⟩⟩
  · refine ⟨2, (mem_kZGrundyFootprint_iff ..).mpr
      ⟨by decide, ncard_lt_two_of_subset_singleton _ ⟨0, by decide⟩ fun j hj ↦ ?_⟩⟩
    exact Fin.ext (Nat.lt_one_iff.mp hj.1)

private lemma top_fin_four_kGrundyDominationNumber_one :
    (⊤ : SimpleGraph (Fin 4)).kGrundyDominationNumber 1 = 1 := by
  have hmin : (⊤ : SimpleGraph (Fin 4)).minDegree = 3 := by rw [minDegree_top, Fintype.card_fin]
  have hle : (⊤ : SimpleGraph (Fin 4)).kGrundyDominationNumber 1 ≤ 1 := by
    have hup := kGrundyDominationNumber_le_card_sub_minDegree_add_sub_one
      (⊤ : SimpleGraph (Fin 4)) (k := 1) le_rfl (by rw [hmin]; decide)
    rw [hmin, Fintype.card_fin] at hup; omega
  exact le_antisymm hle ((⊤ : SimpleGraph (Fin 4)).one_le_kGrundyDominationNumber le_rfl)

private lemma top_fin_four_kGrundyDominationNumber_two :
    (⊤ : SimpleGraph (Fin 4)).kGrundyDominationNumber 2 = 2 := by
  have hmin : (⊤ : SimpleGraph (Fin 4)).minDegree = 3 := by rw [minDegree_top, Fintype.card_fin]
  have hle : (⊤ : SimpleGraph (Fin 4)).kGrundyDominationNumber 2 ≤ 2 := by
    have hup := kGrundyDominationNumber_le_card_sub_minDegree_add_sub_one
      (⊤ : SimpleGraph (Fin 4)) (k := 2) (by decide) (by rw [hmin]; decide)
    rw [hmin, Fintype.card_fin] at hup; omega
  have hge : 2 ≤ (⊤ : SimpleGraph (Fin 4)).kGrundyDominationNumber 2 :=
    isKZGrundySeq_two_top_fin_four.isKGrundySeq.length_le_kGrundyDominationNumber
  exact le_antisymm hle hge

private lemma top_fin_four_kZGrundyDominationNumber_two :
    (⊤ : SimpleGraph (Fin 4)).kZGrundyDominationNumber 2 = 2 := by
  have hle : (⊤ : SimpleGraph (Fin 4)).kZGrundyDominationNumber 2 ≤ 2 :=
    ((⊤ : SimpleGraph (Fin 4)).kZGrundyDominationNumber_le_kGrundyDominationNumber 2).trans_eq
      top_fin_four_kGrundyDominationNumber_two
  have hge : 2 ≤ (⊤ : SimpleGraph (Fin 4)).kZGrundyDominationNumber 2 :=
    isKZGrundySeq_two_top_fin_four.length_le_kZGrundyDominationNumber
  exact le_antisymm hle hge

/-- Both strict increase and saturation occur in $k \mapsto \gamma_{\mathrm{gr}}^{\cdot, k}(G)$:
$\gamma_{\mathrm{gr}}^1(K_4) = 1 < 2 = \gamma_{\mathrm{gr}}^2(K_4)$ while
$\gamma_{\mathrm{gr}}^{L, 2}(C_5) = 5 = \gamma_{\mathrm{gr}}^{L, 3}(C_5)$. -/
theorem prop_mono_k_witnesses :
    (⊤ : SimpleGraph (Fin 4)).kGrundyDominationNumber 1 <
        (⊤ : SimpleGraph (Fin 4)).kGrundyDominationNumber 2 ∧
      (cycleGraph 5).kLGrundyDominationNumber 2 =
        (cycleGraph 5).kLGrundyDominationNumber 3 := by
  have h1 : (⊤ : SimpleGraph (Fin 4)).kGrundyDominationNumber 1 = 1 :=
    top_fin_four_kGrundyDominationNumber_one
  have h2 : (⊤ : SimpleGraph (Fin 4)).kGrundyDominationNumber 2 = 2 :=
    top_fin_four_kGrundyDominationNumber_two
  have hC2 : (cycleGraph 5).kLGrundyDominationNumber 2 = 5 :=
    thm_degreeL_tight_cycleGraph_five.2.2.1
  have hC3 : (cycleGraph 5).kLGrundyDominationNumber 3 = 5 := by
    refine le_antisymm (by simpa using (cycleGraph 5).kLGrundyDominationNumber_le_card 3) ?_
    exact (isKTGrundySeq_two_cycleGraph_five.isKLGrundySeq.mono_k
      (by decide : 2 ≤ 3)).length_le_kLGrundyDominationNumber
  exact ⟨by omega, hC2.trans hC3.symm⟩

end Monotonicity

/-! ### 3. Parameter Comparisons and Sharpness Witnesses -/

section Comparison

variable {V : Type*}

/-- Parameter comparison inequalities for finite nonempty graphs satisfying the standing
hypothesis $1 \le k \le \delta(G)$:
$\gamma_{\mathrm{gr}}^{Z, k}(G) \le \gamma_{\mathrm{gr}}^k(G) \le$
$\gamma_{\mathrm{gr}}^{L, k}(G) - 1$ and
$\gamma_{\mathrm{gr}}^{Z, k}(G) \le \gamma_{\mathrm{gr}}^{t, k}(G) \le$
$\gamma_{\mathrm{gr}}^{L, k}(G)$.
-/
theorem prop_comparison [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hdeg : k ≤ G.minDegree) :
    G.kZGrundyDominationNumber k ≤ G.kGrundyDominationNumber k ∧
      G.kGrundyDominationNumber k ≤ G.kLGrundyDominationNumber k - 1 ∧
      G.kZGrundyDominationNumber k ≤ G.kTGrundyDominationNumber k ∧
      G.kTGrundyDominationNumber k ≤ G.kLGrundyDominationNumber k := by
  have hsep := kGrundyDominationNumber_add_one_le_kLGrundyDominationNumber G hk hdeg
  exact ⟨G.kZGrundyDominationNumber_le_kGrundyDominationNumber k, by omega,
    G.kZGrundyDominationNumber_le_kTGrundyDominationNumber k,
    G.kTGrundyDominationNumber_le_kLGrundyDominationNumber k⟩

/-- Vertex-wise degree version of the parameter comparison inequalities for finite nonempty graphs
with $1 \le k$ and $\forall u, k \le |N(u)|$. -/
theorem prop_comparison_of_forall [Finite V] [Nonempty V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) (hdeg : ∀ u : V, k ≤ (G.neighborSet u).ncard) :
    G.kZGrundyDominationNumber k ≤ G.kGrundyDominationNumber k ∧
      G.kGrundyDominationNumber k ≤ G.kLGrundyDominationNumber k - 1 ∧
      G.kZGrundyDominationNumber k ≤ G.kTGrundyDominationNumber k ∧
      G.kTGrundyDominationNumber k ≤ G.kLGrundyDominationNumber k := by
  have hsep := kGrundyDominationNumber_add_one_le_kLGrundyDominationNumber_of_forall hk hdeg
  exact ⟨G.kZGrundyDominationNumber_le_kGrundyDominationNumber k, by omega,
    G.kZGrundyDominationNumber_le_kTGrundyDominationNumber k,
    G.kTGrundyDominationNumber_le_kLGrundyDominationNumber k⟩

/-- Unconditional parameter comparison inequalities holding for every finite graph and every
$k \in \mathbb{N}$ without assuming $1 \le k \le \delta(G)$ (with $\le$ rather than $\le \cdot - 1$
between $\gamma_{\mathrm{gr}}^k$ and $\gamma_{\mathrm{gr}}^{L, k}$). -/
theorem prop_comparison_unconditional [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.kZGrundyDominationNumber k ≤ G.kGrundyDominationNumber k ∧
      G.kGrundyDominationNumber k ≤ G.kLGrundyDominationNumber k ∧
      G.kZGrundyDominationNumber k ≤ G.kTGrundyDominationNumber k ∧
      G.kTGrundyDominationNumber k ≤ G.kLGrundyDominationNumber k :=
  ⟨G.kZGrundyDominationNumber_le_kGrundyDominationNumber k,
    G.kGrundyDominationNumber_le_kLGrundyDominationNumber k,
    G.kZGrundyDominationNumber_le_kTGrundyDominationNumber k,
    G.kTGrundyDominationNumber_le_kLGrundyDominationNumber k⟩

/-- Sharpness witness for $k \le \delta(G)$: on $K_1$ ($\delta(K_1) = 0$) at $k = 1$,
$\gamma_{\mathrm{gr}}^1(K_1) = 1 = \gamma_{\mathrm{gr}}^{L, 1}(K_1)$, so
$\gamma_{\mathrm{gr}}^1(K_1) \le \gamma_{\mathrm{gr}}^{L, 1}(K_1) - 1$ fails. -/
theorem not_kGrundy_le_kLGrundy_sub_one_top_fin_one :
    (⊤ : SimpleGraph (Fin 1)).minDegree = 0 ∧
      (⊤ : SimpleGraph (Fin 1)).kGrundyDominationNumber 1 = 1 ∧
      (⊤ : SimpleGraph (Fin 1)).kLGrundyDominationNumber 1 = 1 ∧
      ¬ ((⊤ : SimpleGraph (Fin 1)).kGrundyDominationNumber 1 ≤
          (⊤ : SimpleGraph (Fin 1)).kLGrundyDominationNumber 1 - 1) := by
  have hmin : (⊤ : SimpleGraph (Fin 1)).minDegree = 0 := by
    rw [minDegree_top, Fintype.card_fin]
  have hg1 : (⊤ : SimpleGraph (Fin 1)).kGrundyDominationNumber 1 = 1 :=
    le_antisymm (by simpa using (⊤ : SimpleGraph (Fin 1)).kGrundyDominationNumber_le_card 1)
      ((⊤ : SimpleGraph (Fin 1)).one_le_kGrundyDominationNumber le_rfl)
  have hl1 : (⊤ : SimpleGraph (Fin 1)).kLGrundyDominationNumber 1 = 1 :=
    le_antisymm (by simpa using (⊤ : SimpleGraph (Fin 1)).kLGrundyDominationNumber_le_card 1)
      ((⊤ : SimpleGraph (Fin 1)).one_le_kLGrundyDominationNumber le_rfl)
  exact ⟨hmin, hg1, hl1, by omega⟩

/-- Sharpness witness with positive minimum degree: on $K_2$ ($\delta(K_2) = 1$) at $k = 2$,
$\gamma_{\mathrm{gr}}^2(K_2) = 2 = \gamma_{\mathrm{gr}}^{L, 2}(K_2)$, so
$\gamma_{\mathrm{gr}}^2(K_2) \le \gamma_{\mathrm{gr}}^{L, 2}(K_2) - 1$ fails. -/
theorem not_kGrundy_le_kLGrundy_sub_one_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).minDegree = 1 ∧
      (⊤ : SimpleGraph (Fin 2)).kGrundyDominationNumber 2 = 2 ∧
      (⊤ : SimpleGraph (Fin 2)).kLGrundyDominationNumber 2 = 2 ∧
      ¬ ((⊤ : SimpleGraph (Fin 2)).kGrundyDominationNumber 2 ≤
          (⊤ : SimpleGraph (Fin 2)).kLGrundyDominationNumber 2 - 1) := by
  have hmin : (⊤ : SimpleGraph (Fin 2)).minDegree = 1 := by
    rw [minDegree_top, Fintype.card_fin]
  have hseq : (⊤ : SimpleGraph (Fin 2)).IsKGrundySeq 2 [0, 1] := by
    refine ⟨by decide, fun i ↦ ?_⟩
    fin_cases i <;> dsimp
    · refine ⟨0, (mem_kGrundyFootprint_iff ..).mpr ⟨by simp,
        ncard_lt_two_of_subset_singleton _ ⟨0, by decide⟩ fun j hj ↦ ?_⟩⟩
      exact absurd hj.1 (Fin.not_lt_zero j)
    · refine ⟨0, (mem_kGrundyFootprint_iff ..).mpr ⟨by simp,
        ncard_lt_two_of_subset_singleton _ ⟨0, by decide⟩ fun j hj ↦ ?_⟩⟩
      fin_cases j
      · rfl
      · exact absurd hj.1 (lt_irrefl _)
  have hg2 : (⊤ : SimpleGraph (Fin 2)).kGrundyDominationNumber 2 = 2 :=
    le_antisymm (by simpa using (⊤ : SimpleGraph (Fin 2)).kGrundyDominationNumber_le_card 2)
      hseq.length_le_kGrundyDominationNumber
  have hl2 : (⊤ : SimpleGraph (Fin 2)).kLGrundyDominationNumber 2 = 2 := by
    have hle := (⊤ : SimpleGraph (Fin 2)).kGrundyDominationNumber_le_kLGrundyDominationNumber 2
    have hcard : (⊤ : SimpleGraph (Fin 2)).kLGrundyDominationNumber 2 ≤ 2 := by
      simpa using (⊤ : SimpleGraph (Fin 2)).kLGrundyDominationNumber_le_card 2
    omega
  exact ⟨hmin, hg2, hl2, by omega⟩

/-- Non-complete sharpness witness for $k \le \delta(G)$: on $P_3$ ($\delta(P_3) = 1$) at $k = 2$,
$\gamma_{\mathrm{gr}}^2(P_3) = 3 = \gamma_{\mathrm{gr}}^{L, 2}(P_3)$, so
$\gamma_{\mathrm{gr}}^2(P_3) \le \gamma_{\mathrm{gr}}^{L, 2}(P_3) - 1$ fails. -/
theorem not_kGrundy_le_kLGrundy_sub_one_pathGraph_three :
    (pathGraph 3).minDegree = 1 ∧
      (pathGraph 3).kGrundyDominationNumber 2 = 3 ∧
      (pathGraph 3).kLGrundyDominationNumber 2 = 3 ∧
      ¬ ((pathGraph 3).kGrundyDominationNumber 2 ≤
          (pathGraph 3).kLGrundyDominationNumber 2 - 1) := by
  have hmin : (pathGraph 3).minDegree = 1 := by
    refine le_antisymm ?_ ((pathGraph 3).le_minDegree_of_forall_le_degree 1 fun v ↦ ?_)
    · have h0 : (pathGraph 3).degree 0 = 1 := by
        have hs : (pathGraph 3).neighborFinset 0 = {1} := by
          ext x
          simp only [mem_neighborFinset, Finset.mem_singleton, pathGraph_adj]
          fin_cases x <;> decide
        rw [SimpleGraph.degree, hs, Finset.card_singleton]
      exact h0 ▸ (pathGraph 3).minDegree_le_degree 0
    · fin_cases v
      · exact Finset.card_pos.mpr ⟨1, by simp [mem_neighborFinset, pathGraph_adj]⟩
      · exact Finset.card_pos.mpr ⟨0, by simp [mem_neighborFinset, pathGraph_adj]⟩
      · exact Finset.card_pos.mpr ⟨1, by simp [mem_neighborFinset, pathGraph_adj]⟩
  have hg2 : (pathGraph 3).kGrundyDominationNumber 2 = 3 :=
    le_antisymm (by simpa using (pathGraph 3).kGrundyDominationNumber_le_card 2)
      isKZGrundySeq_two_pathGraph_three.isKGrundySeq.length_le_kGrundyDominationNumber
  have hl2 : (pathGraph 3).kLGrundyDominationNumber 2 = 3 := by
    have hle := (pathGraph 3).kGrundyDominationNumber_le_kLGrundyDominationNumber 2
    have hcard : (pathGraph 3).kLGrundyDominationNumber 2 ≤ 3 := by
      simpa using (pathGraph 3).kLGrundyDominationNumber_le_card 2
    omega
  exact ⟨hmin, hg2, hl2, by omega⟩

/-- Sharpness witness for $1 \le k$ in $\mathbb{Z}$ (avoiding truncated subtraction on
$\mathbb{N}$): at $k = 0$, $\gamma_{\mathrm{gr}}^0(G) = \gamma_{\mathrm{gr}}^{L, 0}(G) = 0$, so
$\gamma_{\mathrm{gr}}^0(G) \le \gamma_{\mathrm{gr}}^{L, 0}(G) - 1$ fails in $\mathbb{Z}$ for every
graph $G$. -/
theorem not_kGrundy_le_kLGrundy_sub_one_zero_int (G : SimpleGraph V) :
    ¬ ((G.kGrundyDominationNumber 0 : ℤ) ≤ (G.kLGrundyDominationNumber 0 : ℤ) - 1) := by
  simp

end Comparison

/-! ### 4. Derived Degree-Based Upper Bounds -/

section DegreeBoundsCor

variable {V : Type*}

private lemma isKZGrundySeq_two_cycleGraph_five :
    (cycleGraph 5).IsKZGrundySeq 2 [0, 1, 2, 3] := by
  refine ⟨by decide, fun i ↦ ?_⟩
  fin_cases i <;> dsimp
  · refine ⟨1, (mem_kZGrundyFootprint_iff ..).mpr
      ⟨by rw [mem_neighborSet, cycleGraph_adj]; decide,
        ncard_lt_two_of_subset_singleton _ ⟨0, by decide⟩ fun j hj ↦ ?_⟩⟩
    exact absurd hj.1 (Fin.not_lt_zero j)
  · refine ⟨2, (mem_kZGrundyFootprint_iff ..).mpr
      ⟨by rw [mem_neighborSet, cycleGraph_adj]; decide,
        ncard_lt_two_of_subset_singleton _ ⟨0, by decide⟩ fun j ⟨hjlt, hjmem⟩ ↦ ?_⟩⟩
    fin_cases j <;>
      first
      | rfl
      | exact absurd hjlt (by decide)
  · refine ⟨3, (mem_kZGrundyFootprint_iff ..).mpr
      ⟨by rw [mem_neighborSet, cycleGraph_adj]; decide,
        ncard_lt_two_of_subset_singleton _ ⟨0, by decide⟩ fun j ⟨hjlt, hjmem⟩ ↦ ?_⟩⟩
    fin_cases j <;>
      first
      | exact absurd hjlt (by decide)
      | exact absurd hjmem (by rw [mem_closedNeighborSet, cycleGraph_adj]; decide)
  · refine ⟨4, (mem_kZGrundyFootprint_iff ..).mpr
      ⟨by rw [mem_neighborSet, cycleGraph_adj]; decide,
        ncard_lt_two_of_subset_singleton _ ⟨0, by decide⟩ fun j ⟨hjlt, hjmem⟩ ↦ ?_⟩⟩
    fin_cases j <;>
      first
      | rfl
      | exact absurd hjlt (by decide)
      | exact absurd hjmem (by rw [mem_closedNeighborSet, cycleGraph_adj]; decide)

/-- Degree-based upper bounds for $\gamma_{\mathrm{gr}}^{t, k}$, $\gamma_{\mathrm{gr}}^{Z, k}$, and
$\gamma_{\mathrm{gr}}^k$ under the standing hypothesis $1 \le k \le \delta(G)$:
$\gamma_{\mathrm{gr}}^{t, k}(G) \le |V(G)| - \delta(G) + k$ and
$\gamma_{\mathrm{gr}}^{Z, k}(G) \le \gamma_{\mathrm{gr}}^k(G) \le |V(G)| - \delta(G) + k - 1$. -/
theorem cor_degreebound [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hdeg : k ≤ G.minDegree) :
    G.kTGrundyDominationNumber k ≤ Fintype.card V - G.minDegree + k ∧
      G.kZGrundyDominationNumber k ≤ G.kGrundyDominationNumber k ∧
      G.kGrundyDominationNumber k ≤ Fintype.card V - G.minDegree + k - 1 :=
  ⟨kTGrundyDominationNumber_le_card_sub_minDegree_add G k,
    G.kZGrundyDominationNumber_le_kGrundyDominationNumber k,
    kGrundyDominationNumber_le_card_sub_minDegree_add_sub_one G hk hdeg⟩

/-- Consequent $\mathbb{N}$-valued minimum-degree upper bound on
$\gamma_{\mathrm{gr}}^{Z, k}(G)$ under $1 \le k \le \delta(G)$:
$\gamma_{\mathrm{gr}}^{Z, k}(G) \le |V(G)| - \delta(G) + k - 1$. -/
theorem cor_degreebound_kZGrundy [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hdeg : k ≤ G.minDegree) :
    G.kZGrundyDominationNumber k ≤ Fintype.card V - G.minDegree + k - 1 :=
  kZGrundyDominationNumber_le_card_sub_minDegree_add_sub_one G hk hdeg

/-- Regular-graph specialization of the derived degree-based upper bounds: if $G$ is a finite
nonempty $d$-regular graph and $1 \le k \le d$, then
$\gamma_{\mathrm{gr}}^{t, k}(G) \le |V(G)| - d + k$ and
$\gamma_{\mathrm{gr}}^{Z, k}(G) \le \gamma_{\mathrm{gr}}^k(G) \le |V(G)| - d + k - 1$. -/
theorem cor_degreebound_isRegularOfDegree [Finite V] [Nonempty V] {G : SimpleGraph V}
    [LocallyFinite G] {d k : ℕ} (hreg : G.IsRegularOfDegree d) (hk : 1 ≤ k) (hkd : k ≤ d) :
    G.kTGrundyDominationNumber k ≤ Nat.card V - d + k ∧
      G.kZGrundyDominationNumber k ≤ G.kGrundyDominationNumber k ∧
      G.kGrundyDominationNumber k ≤ Nat.card V - d + k - 1 :=
  ⟨(G.kTGrundyDominationNumber_le_kLGrundyDominationNumber k).trans
      (isRegularOfDegree_kLGrundyDominationNumber_le hreg k),
    G.kZGrundyDominationNumber_le_kGrundyDominationNumber k,
    isRegularOfDegree_kGrundyDominationNumber_le hreg hk hkd⟩

/-- Simultaneous tightness benchmark on the non-complete graph `cycleGraph 5` at $k = 2$:
$\gamma_{\mathrm{gr}}^{Z, 2}(C_5) = \gamma_{\mathrm{gr}}^2(C_5) = 4 = 5 - \delta(C_5) + 2 - 1$ and
$\gamma_{\mathrm{gr}}^{t, 2}(C_5) = \gamma_{\mathrm{gr}}^{L, 2}(C_5) = 5 = 5 - \delta(C_5) + 2$. -/
theorem cor_degreebound_tight_cycleGraph_five :
    (cycleGraph 5).kZGrundyDominationNumber 2 = 4 ∧
      (cycleGraph 5).kGrundyDominationNumber 2 = 4 ∧
      (cycleGraph 5).kTGrundyDominationNumber 2 = 5 ∧
      (cycleGraph 5).kLGrundyDominationNumber 2 = 5 := by
  have hmin : (cycleGraph 5).minDegree = 2 := minDegree_cycleGraph_five
  have hcor := cor_degreebound (cycleGraph 5) (k := 2) (by decide) (hmin ▸ le_rfl)
  have hZge : 4 ≤ (cycleGraph 5).kZGrundyDominationNumber 2 :=
    isKZGrundySeq_two_cycleGraph_five.length_le_kZGrundyDominationNumber
  have hTge : 5 ≤ (cycleGraph 5).kTGrundyDominationNumber 2 :=
    isKTGrundySeq_two_cycleGraph_five.length_le_kTGrundyDominationNumber
  have hL : (cycleGraph 5).kLGrundyDominationNumber 2 = 5 :=
    thm_degreeL_tight_cycleGraph_five.2.2.1
  have hTle : (cycleGraph 5).kTGrundyDominationNumber 2 ≤ 5 := by
    simpa [hmin] using hcor.1
  have hGle : (cycleGraph 5).kGrundyDominationNumber 2 ≤ 4 := by
    simpa [hmin] using hcor.2.2
  have hZle : (cycleGraph 5).kZGrundyDominationNumber 2 ≤
      (cycleGraph 5).kGrundyDominationNumber 2 :=
    hcor.2.1
  exact ⟨by omega, by omega, by omega, hL⟩

/-- Simultaneous tightness benchmark on `⊤ : SimpleGraph (Fin 4)` at $k = 2$:
$\gamma_{\mathrm{gr}}^{Z, 2}(K_4) = \gamma_{\mathrm{gr}}^2(K_4) = 2 = 4 - \delta(K_4) + 2 - 1$ and
$\gamma_{\mathrm{gr}}^{t, 2}(K_4) = \gamma_{\mathrm{gr}}^{L, 2}(K_4) = 3 = 4 - \delta(K_4) + 2$. -/
theorem cor_degreebound_tight_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).kZGrundyDominationNumber 2 = 2 ∧
      (⊤ : SimpleGraph (Fin 4)).kGrundyDominationNumber 2 = 2 ∧
      (⊤ : SimpleGraph (Fin 4)).kTGrundyDominationNumber 2 = 3 ∧
      (⊤ : SimpleGraph (Fin 4)).kLGrundyDominationNumber 2 = 3 :=
  ⟨top_fin_four_kZGrundyDominationNumber_two,
    top_fin_four_kGrundyDominationNumber_two,
    top_fin_four_kTGrundyDominationNumber_two,
    top_fin_four_kLGrundyDominationNumber_two⟩

end DegreeBoundsCor

end Papers.arxiv_2212_09861
