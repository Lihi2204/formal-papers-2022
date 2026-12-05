module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stacie Baumann and Joseph Briggs, "A Proof of the $(n,k,t)$ Conjectures", arXiv:2210.08370
(https://arxiv.org/abs/2210.08370; The Electronic Journal of Combinatorics, 2025-02-14, DOI
https://doi.org/10.37236/12707). Original paper copyright (c) 2022--2025 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2210_08370.ClusterDecomposition

/-!
# Boundary Cases, Complemented Turán's Theorem, and $\mathrm{Forb}_n(\mathcal{F})$

Formalization of the basic boundary cases, complemented Turán's theorem (`\label{turan}`), the
$t = 2$ corollary, and the forbidden-subgraph characterization $\mathrm{Forb}_n(\mathcal{F})$ from
Section 2 of Baumann and Briggs, *A Proof of the $(n,k,t)$ Conjectures* (`arXiv:2210.08370`,
`main.tex`).

## Main declarations

- **Basic boundary cases**: `isMinNKTGraph_one_iff`, `isMinNKTGraph_one_iso_bot`,
  `isNKTGraph_self_iff_top`, `isMinNKTGraph_self_iff`, `isNKTGraph_self_card_bot_sum_top`,
  `isMinNKTGraph_card_iff`.
- **Complemented Turán API and Turán's theorem**:
  `compl_turanGraph_clique_of_mod_eq`, `compl_turanGraph_indepSetFree`,
  `compl_turanGraph_indepNum`, `compl_turanGraph_natCard_connectedComponent`,
  `compl_turanGraph_component_card_bounds`, `compl_turanGraph_isNKTGraph`,
  `compl_turanGraph_isNKTRGraph`, `card_edgeFinset_compl_turanGraph_le`,
  `isMinEdge_indepSetFree_iff_iso_compl_turanGraph`,
  `isMinEdge_indepNum_eq_imp_iso_compl_turanGraph`,
  `isMinNKTGraph_two_iff_iso_compl_turanGraph`,
  `isNKTGraph_iff_forall_copy_compl_free`.

## Source correspondence

Corresponds to Section 2 of `main.tex` (lines 183--211):
- Basic cases (`t = 1`, `k = t ≥ 2`, `n = k`) ↔ `main.tex` lines 188--190.
- Complemented Turán's theorem and `t = 2` corollary ↔ `\label{turan}` and `main.tex` line 203.
- Forbidden-subgraph formulation $\mathrm{Forb}_n(\mathcal{F})$ ↔ `main.tex` line 206.
-/

public section

open Finset

namespace Papers.arxiv_2210_08370

open SimpleGraph

/-! ### 1. Basic Boundary Cases -/

private lemma card_edgeFinset_bot_eq_zero {V : Type*} [Fintype (⊥ : SimpleGraph V).edgeSet] :
    #(⊥ : SimpleGraph V).edgeFinset = 0 := by
  rw [edgeFinset_card, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨e, he⟩ ↦ by induction e using Sym2.ind; exact he⟩

section BasicCases

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n k t : ℕ}

/-- When `1 ≤ k`, a graph on `V` is a minimum `(n, k, 1)`-graph if and only if
`Fintype.card V = n` and `G = ⊥`. -/
theorem isMinNKTGraph_one_iff [DecidableRel G.Adj] (hk : 1 ≤ k) :
    IsMinNKTGraph G n k 1 ↔ Fintype.card V = n ∧ G = ⊥ := by
  rw [isMinNKTGraph_iff, isNKTGraph_one_right]
  refine ⟨fun ⟨⟨hn, _⟩, hmin⟩ ↦ ⟨hn, ?_⟩, ?_⟩
  · have hbot : (IsNKTGraph (⊥ : SimpleGraph V)) n k 1 := isNKTGraph_one_right.mpr ⟨hn, hk⟩
    have hle : #G.edgeFinset ≤ 0 := by
      simpa [card_edgeFinset_bot_eq_zero] using hmin hbot
    exact edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hle))
  · rintro ⟨hn, hG⟩
    refine ⟨⟨hn, hk⟩, fun _ _ _ ↦ ?_⟩
    rw [edgeFinset_card, Fintype.card_eq_nat_card, hG]
    have : IsEmpty (⊥ : SimpleGraph V).edgeSet :=
      ⟨fun ⟨e, he⟩ ↦ by induction e using Sym2.ind; exact he⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

/-- When `1 ≤ k`, any minimum `(n, k, 1)`-graph is isomorphic to the edgeless graph on `Fin n`.
-/
theorem isMinNKTGraph_one_iso_bot [DecidableRel G.Adj] (hk : 1 ≤ k)
    (hG : IsMinNKTGraph G n k 1) :
    Nonempty (G ≃g (⊥ : SimpleGraph (Fin n))) := by
  obtain ⟨hn, rfl⟩ := (isMinNKTGraph_one_iff hk).mp hG
  exact ⟨⟨Fintype.equivFinOfCardEq hn, by simp⟩⟩

/-- When `2 ≤ k` and `k ≤ n`, a graph on `V` is an `(n, k, k)`-graph if and only if
`Fintype.card V = n` and `G = ⊤`. -/
theorem isNKTGraph_self_iff_top (hk : 2 ≤ k) (hkn : k ≤ n) :
    IsNKTGraph G n k k ↔ Fintype.card V = n ∧ G = ⊤ := by
  classical
  refine ⟨fun h ↦ ⟨h.card_eq, eq_top_iff_forall_ne_adj.mpr fun u v huv ↦ ?_⟩, ?_⟩
  · have hcard : k - 2 ≤ #(Finset.univ \ {u, v}) := by
      have hsub : {u, v} ⊆ (Finset.univ : Finset V) := Finset.subset_univ _
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, h.card_eq, Finset.card_pair huv]
      lia
    obtain ⟨t', ht'sub, ht'card⟩ := Finset.exists_subset_card_eq hcard
    have hdisj : Disjoint {u, v} t' := by
      rw [Finset.disjoint_left]
      intro w hw hwt'
      exact (Finset.mem_sdiff.mp (ht'sub hwt')).2 hw
    let s : Finset V := {u, v} ∪ t'
    have hscard : #s = k := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair huv, ht'card]; lia
    obtain ⟨c, hcs, hc⟩ := (isNKTGraph_iff.mp h).2 s hscard
    have hceq : c = s := Finset.eq_of_subset_of_card_le hcs (by rw [hc.card_eq, hscard])
    subst hceq
    exact hc.isClique (Finset.mem_union_left _ (Finset.mem_insert_self u {v}))
      (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))) huv
  · rintro ⟨hn, rfl⟩
    exact isNKTGraph_iff.mpr ⟨hn, fun s hs ↦ ⟨s, Subset.rfl, ⟨IsClique.top _, hs⟩⟩⟩

/-- When `2 ≤ k` and `k ≤ n`, a graph on `V` is a minimum `(n, k, k)`-graph if and only if
`Fintype.card V = n` and `G = ⊤`. -/
theorem isMinNKTGraph_self_iff [DecidableRel G.Adj] (hk : 2 ≤ k) (hkn : k ≤ n) :
    IsMinNKTGraph G n k k ↔ Fintype.card V = n ∧ G = ⊤ := by
  rw [isMinNKTGraph_iff, isNKTGraph_self_iff_top hk hkn]
  refine ⟨fun h ↦ h.1, fun ⟨hn, hG⟩ ↦ ⟨⟨hn, hG⟩, fun G' _ hG' ↦ ?_⟩⟩
  obtain ⟨-, hG'eq⟩ := (isNKTGraph_self_iff_top hk hkn).mp hG'
  rw [edgeFinset_card, edgeFinset_card, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
    hG, hG'eq]

/-- For `t ≤ n`, the disjoint union `(⊥ : SimpleGraph (Fin (n - t))) ⊕g ⊤` on `(n - t) + t`
vertices is an `(n, n, t)`-graph. -/
theorem isNKTGraph_self_card_bot_sum_top (htn : t ≤ n) :
    IsNKTGraph ((⊥ : SimpleGraph (Fin (n - t))) ⊕g (⊤ : SimpleGraph (Fin t))) n n t := by
  have hcard : Fintype.card (Fin (n - t) ⊕ Fin t) = n := by
    simp only [Fintype.card_sum, Fintype.card_fin]; lia
  refine isNKTGraph_iff.mpr ⟨hcard, fun s hs ↦ ?_⟩
  have hsu : s = Finset.univ := Finset.eq_univ_of_card s (hs.trans hcard.symm)
  let c : Finset (Fin (n - t) ⊕ Fin t) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  refine ⟨c, hsu ▸ Finset.subset_univ c, ⟨?_, by simp [c]⟩⟩
  rintro x hx y hy hne
  rcases Finset.mem_map.mp hx with ⟨a, -, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨b, -, rfl⟩
  exact sum_adj_inr.mpr (fun hab ↦ hne (congrArg Sum.inr hab))

/-- For `t ≤ n`, `G` is a minimum `(n, n, t)`-graph if and only if `Fintype.card V = n` and `G` is
isomorphic to `(⊥ : SimpleGraph (Fin (n - t))) ⊕g (⊤ : SimpleGraph (Fin t))`. -/
theorem isMinNKTGraph_card_iff [DecidableRel G.Adj] (htn : t ≤ n) :
    IsMinNKTGraph G n n t ↔
      Fintype.card V = n ∧
        Nonempty (G ≃g (⊥ : SimpleGraph (Fin (n - t))) ⊕g (⊤ : SimpleGraph (Fin t))) := by
  classical
  let H : SimpleGraph (Fin (n - t) ⊕ Fin t) :=
    (⊥ : SimpleGraph (Fin (n - t))) ⊕g (⊤ : SimpleGraph (Fin t))
  have hH_nkt : IsNKTGraph H n n t := isNKTGraph_self_card_bot_sum_top htn
  have hH_edges : #H.edgeFinset = t.choose 2 := by
    rw [card_edgeFinset_sum, edgeFinset_bot, Finset.card_empty, zero_add,
      card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  refine ⟨fun hG ↦ ⟨hG.isNKTGraph.card_eq, ?_⟩, ?_⟩
  · have hn : Fintype.card V = n := hG.isNKTGraph.card_eq
    have hcard_H : Fintype.card (Fin (n - t) ⊕ Fin t) = n := hH_nkt.card_eq
    have hle_H : #G.edgeFinset ≤ #H.edgeFinset := by
      let e := Fintype.equivOfCardEq (hn.trans hcard_H.symm)
      have isoH : H.comap e ≃g H := Iso.comap e H
      rw [← isoH.card_edgeFinset_eq]
      exact (isMinNKTGraph_iff.mp hG).2 ((Iso.isNKTGraph_iff isoH).mpr hH_nkt)
    obtain ⟨c, -, hc⟩ := (isNKTGraph_iff.mp hG.isNKTGraph).2 Finset.univ (by simp [hn])
    let eV : ((c : Set V)ᶜ : Set V) ⊕ (c : Set V) ≃ V :=
      (Equiv.sumComm _ _).trans (Equiv.Set.sumCompl (c : Set V))
    let K₀ : SimpleGraph (((c : Set V)ᶜ : Set V) ⊕ (c : Set V)) := ⊥ ⊕g ⊤
    let K : SimpleGraph V := K₀.map eV.toEmbedding
    have isoK : K₀ ≃g K := Iso.map eV K₀
    have hK_le : K ≤ G := by
      intro u v huv
      rw [map_adj] at huv
      rcases huv with ⟨x, y, hxy, rfl, rfl⟩
      rcases x with x | x <;> rcases y with y | y
      · simp [K₀] at hxy
      · simp [K₀] at hxy
      · simp [K₀] at hxy
      · simp only [K₀, sum_adj_inr, top_adj] at hxy
        exact hc.isClique x.2 y.2 (fun h ↦ hxy (Subtype.ext h))
    have hK_edges : #K.edgeFinset = t.choose 2 := by
      rw [← isoK.card_edgeFinset_eq, card_edgeFinset_sum, edgeFinset_bot, Finset.card_empty,
        zero_add, card_edgeFinset_top_eq_card_choose_two]
      simp [hc.card_eq]
    have hG_edges_ge : #K.edgeFinset ≤ #G.edgeFinset := Finset.card_le_card (edgeFinset_mono hK_le)
    have hcard_eq : #K.edgeFinset = #G.edgeFinset := le_antisymm hG_edges_ge (by lia)
    have hfinset_eq : K.edgeFinset = G.edgeFinset :=
      Finset.eq_of_subset_of_card_le (edgeFinset_mono hK_le) hcard_eq.ge
    have hGK : G = K := (edgeFinset_inj.mp hfinset_eq).symm
    have hcard_c : Fintype.card (c : Set V) = t := by simp [hc.card_eq]
    have hcard_cc : Fintype.card ((c : Set V)ᶜ : Set V) = n - t := by
      have hsum : Fintype.card ((c : Set V)ᶜ : Set V) + Fintype.card (c : Set V) = n := by
        simpa [hn] using Fintype.card_congr eV
      lia
    let eBot : (⊥ : SimpleGraph ((c : Set V)ᶜ : Set V)) ≃g (⊥ : SimpleGraph (Fin (n - t))) :=
      ⟨Fintype.equivFinOfCardEq hcard_cc, by simp⟩
    let eTop : (⊤ : SimpleGraph (c : Set V)) ≃g (⊤ : SimpleGraph (Fin t)) :=
      Iso.completeGraph (Fintype.equivFinOfCardEq hcard_c)
    have isoGK : G ≃g K := ⟨Equiv.refl V, fun {u v} ↦ by rw [hGK]; rfl⟩
    exact ⟨isoGK.trans (isoK.symm.trans (Iso.sumCongr eBot eTop))⟩
  · rintro ⟨hn, ⟨e⟩⟩
    refine isMinNKTGraph_iff.mpr ⟨(Iso.isNKTGraph_iff e).mpr hH_nkt, fun G' _ hG' ↦ ?_⟩
    obtain ⟨c', -, hc'⟩ := (isNKTGraph_iff.mp hG').2 Finset.univ (by simp [hn])
    let eV : ((c' : Set V)ᶜ : Set V) ⊕ (c' : Set V) ≃ V :=
      (Equiv.sumComm _ _).trans (Equiv.Set.sumCompl (c' : Set V))
    let K₀ : SimpleGraph (((c' : Set V)ᶜ : Set V) ⊕ (c' : Set V)) := ⊥ ⊕g ⊤
    let K : SimpleGraph V := K₀.map eV.toEmbedding
    have isoK : K₀ ≃g K := Iso.map eV K₀
    have hK_le : K ≤ G' := by
      intro u v huv
      rw [map_adj] at huv
      rcases huv with ⟨x, y, hxy, rfl, rfl⟩
      rcases x with x | x <;> rcases y with y | y
      · simp [K₀] at hxy
      · simp [K₀] at hxy
      · simp [K₀] at hxy
      · simp only [K₀, sum_adj_inr, top_adj] at hxy
        exact hc'.isClique x.2 y.2 (fun h ↦ hxy (Subtype.ext h))
    have hK_edges : #K.edgeFinset = t.choose 2 := by
      rw [← isoK.card_edgeFinset_eq, card_edgeFinset_sum, edgeFinset_bot, Finset.card_empty,
        zero_add, card_edgeFinset_top_eq_card_choose_two]
      simp [hc'.card_eq]
    rw [e.card_edgeFinset_eq, hH_edges, ← hK_edges]
    exact Finset.card_le_card (edgeFinset_mono hK_le)

end BasicCases

/-! ### 2. Complemented Turán API, Turán's Theorem, and $\mathrm{Forb}_n(\mathcal{F})$ -/

section TuranAPI

/-- By pigeonhole on residues modulo `r`, any subset of `Fin n` with more than `r * (t - 1)`
vertices contains a `t`-clique of `(turanGraph n r)ᶜ`. -/
theorem compl_turanGraph_clique_of_mod_eq {n t r : ℕ} (hr : 1 ≤ r) {s : Finset (Fin n)}
    (hs : r * (t - 1) < #s) :
    ∃ c ⊆ s, (turanGraph n r)ᶜ.IsNClique t c := by
  let f : Fin n → Fin r := fun v ↦ ⟨v.1 % r, Nat.mod_lt v.1 hr⟩
  have hsum : #s = ∑ i : Fin r, #{v ∈ s | f v = i} :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  have hex : ∃ i : Fin r, t ≤ #{v ∈ s | f v = i} := by
    by_contra! hlt
    have hle : #s ≤ r * (t - 1) := by
      calc #s = ∑ i : Fin r, #{v ∈ s | f v = i} := hsum
        _ ≤ ∑ _i : Fin r, (t - 1) := Finset.sum_le_sum fun i _ ↦ by
            have := hlt i; lia
        _ = r * (t - 1) := by simp
    lia
  obtain ⟨i, hi⟩ := hex
  obtain ⟨c, hcfib, hccard⟩ := Finset.exists_subset_card_eq hi
  refine ⟨c, hcfib.trans (Finset.filter_subset _ _), ⟨?_, hccard⟩⟩
  intro u hu v hv huv
  have hu' := (Finset.mem_filter.mp (hcfib hu)).2
  have hv' := (Finset.mem_filter.mp (hcfib hv)).2
  have hmod : u.1 % r = v.1 % r := by
    have := congrArg Fin.val (hu'.trans hv'.symm)
    simpa [f] using this
  simp [compl_adj, turanGraph_adj, huv, hmod]

/-- For `1 ≤ r`, the complement of `turanGraph n r` has no independent set of size `r + 1`. -/
theorem compl_turanGraph_indepSetFree {n r : ℕ} (hr : 1 ≤ r) :
    (turanGraph n r)ᶜ.IndepSetFree (r + 1) := by
  rw [indepSetFree_compl]
  exact turanGraph_cliqueFree hr

/-- For `1 ≤ r ≤ n`, `(turanGraph n r)ᶜ.indepNum = r`. -/
theorem compl_turanGraph_indepNum {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (turanGraph n r)ᶜ.indepNum = r := by
  refine le_antisymm ?_ ?_
  · exact (indepNum_le_iff_indepSetFree _ r).mpr (compl_turanGraph_indepSetFree hr)
  · let s : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hrn)
    have hind : (turanGraph n r)ᶜ.IsIndepSet s := by
      intro u hu v hv huv hadj
      rcases Finset.mem_map.mp hu with ⟨a, -, rfl⟩
      rcases Finset.mem_map.mp hv with ⟨b, -, rfl⟩
      simp only [compl_adj, turanGraph_adj, not_not] at hadj
      have ha : a.1 % r = a.1 := Nat.mod_eq_of_lt a.2
      have hb : b.1 % r = b.1 := Nat.mod_eq_of_lt b.2
      have hab : a = b := Fin.ext (by simpa [ha, hb] using hadj.2)
      exact huv (congrArg (Fin.castLEEmb hrn) hab)
    simpa [s] using hind.card_le_indepNum

/-- For `1 ≤ r ≤ n`, `(turanGraph n r)ᶜ` has `r` connected components. -/
theorem compl_turanGraph_natCard_connectedComponent {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    Nat.card (turanGraph n r)ᶜ.ConnectedComponent = r := by
  rw [← indepNum_eq_natCard_connectedComponent (isClusterGraph_compl_turanGraph n r)]
  exact compl_turanGraph_indepNum hr hrn

private lemma reachable_compl_turanGraph_iff {n r : ℕ} {u v : Fin n} :
    (turanGraph n r)ᶜ.Reachable u v ↔ u.1 % r = v.1 % r := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain rfl | huv := eq_or_ne u v
    · rfl
    · have hadj := (isClusterGraph_iff_forall_reachable.mp (isClusterGraph_compl_turanGraph n r))
        h huv
      simpa [compl_adj, turanGraph_adj, huv] using hadj
  · obtain rfl | huv := eq_or_ne u v
    · exact Reachable.rfl
    · exact (by simpa [compl_adj, turanGraph_adj, huv] using h :
        (turanGraph n r)ᶜ.Adj u v).reachable

/-- Every connected component of `(turanGraph n r)ᶜ` (`1 ≤ r`) has cardinality between
`n / r` and `n / r + 1`. -/
theorem compl_turanGraph_component_card_bounds {n r : ℕ} (hr : 1 ≤ r)
    (c : (turanGraph n r)ᶜ.ConnectedComponent) :
    n / r ≤ Nat.card c ∧ Nat.card c ≤ n / r + 1 := by
  obtain ⟨u, hu⟩ := c.exists_rep
  let rem : ℕ := u.1 % r
  have hrem : rem < r := Nat.mod_lt u.1 hr
  have hmem : ∀ v : Fin n, v ∈ c ↔ v.1 % r = rem := fun v ↦ by
    change v ∈ c.supp ↔ _
    rw [ConnectedComponent.mem_supp_iff, ← hu]
    change (turanGraph n r)ᶜ.connectedComponentMk v =
      (turanGraph n r)ᶜ.connectedComponentMk u ↔ _
    rw [ConnectedComponent.eq, reachable_compl_turanGraph_iff]
  have hbound : ∀ j : Fin (n / r), r * j.1 + rem < n := fun j ↦ by
    have h1 : r * j.1 + rem < r * (j.1 + 1) := by
      rw [Nat.mul_add_one]; exact Nat.add_lt_add_left hrem _
    have h2 : r * (j.1 + 1) ≤ r * (n / r) := Nat.mul_le_mul_left r j.2
    have h3 : r * (n / r) ≤ n := by have := Nat.div_add_mod n r; lia
    exact h1.trans_le (h2.trans h3)
  let f : Fin (n / r) → c := fun j ↦
    ⟨⟨r * j.1 + rem, hbound j⟩, (hmem _).mpr (by
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrem])⟩
  have hf : Function.Injective f := by
    intro j₁ j₂ heq
    have hv := congrArg (fun x : c ↦ x.1.1) heq
    dsimp [f] at hv
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hr (by lia))
  let g : c → Fin (n / r + 1) := fun v ↦
    ⟨v.1.1 / r, Nat.lt_succ_of_le (Nat.div_le_div_right v.1.2.le)⟩
  have hg : Function.Injective g := by
    intro v₁ v₂ heq
    have hdiv : v₁.1.1 / r = v₂.1.1 / r := congrArg Fin.val heq
    have hmod : v₁.1.1 % r = v₂.1.1 % r := ((hmem v₁.1).mp v₁.2).trans ((hmem v₂.1).mp v₂.2).symm
    apply Subtype.ext; apply Fin.ext
    rw [← Nat.div_add_mod v₁.1.1 r, ← Nat.div_add_mod v₂.1.1 r, hdiv, hmod]
  refine ⟨?_, ?_⟩
  · simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f hf
  · simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective g hg

/-- If `1 ≤ r` and `r * (t - 1) < k`, then `(turanGraph n r)ᶜ` is an `(n, k, t)`-graph. -/
theorem compl_turanGraph_isNKTGraph {n k t r : ℕ} (hr : 1 ≤ r) (hrk : r * (t - 1) < k) :
    IsNKTGraph (turanGraph n r)ᶜ n k t := by
  refine isNKTGraph_iff.mpr ⟨Fintype.card_fin n, fun s hs ↦ ?_⟩
  exact compl_turanGraph_clique_of_mod_eq hr (hs.symm ▸ hrk)

/-- If `1 ≤ r ≤ n` and `r * (t - 1) < k`, then `(turanGraph n r)ᶜ` is an `(n, k, t, r)`-graph.
-/
theorem compl_turanGraph_isNKTRGraph {n k t r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hrk : r * (t - 1) < k) :
    IsNKTRGraph (turanGraph n r)ᶜ n k t r :=
  isNKTRGraph_iff.mpr ⟨compl_turanGraph_isNKTGraph hr hrk, compl_turanGraph_indepNum hr hrn⟩

/-- Any `(r + 1)`-independent-set-free graph on `V` has at least `#(turanGraph (card V) r)ᶜ` edges.
-/
theorem card_edgeFinset_compl_turanGraph_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hfree : G.IndepSetFree (r + 1)) :
    #(turanGraph (Fintype.card V) r)ᶜ.edgeFinset ≤ #G.edgeFinset := by
  classical
  have hcf : Gᶜ.CliqueFree (r + 1) := (cliqueFree_compl G).mpr hfree
  have hle : #Gᶜ.edgeFinset ≤ #(turanGraph (Fintype.card V) r).edgeFinset := hcf.card_edgeFinset_le
  have h1 := card_edgeFinset_compl G
  have h2 := card_edgeFinset_compl (turanGraph (Fintype.card V) r)
  rw [Fintype.card_fin] at h2
  have h1' : #Gᶜ.edgeFinset + #G.edgeFinset = (Fintype.card V).choose 2 := by
    convert h1
  have h2' : #(turanGraph (Fintype.card V) r)ᶜ.edgeFinset +
      #(turanGraph (Fintype.card V) r).edgeFinset = (Fintype.card V).choose 2 := by
    convert h2
  lia

/-- **Turán's Theorem (complemented)**: when `Fintype.card V = n` and `1 ≤ r`, `G` is an
edge-minimum `(r + 1)`-independent-set-free graph on `V` if and only if `G` is isomorphic to
`(turanGraph n r)ᶜ`. -/
theorem isMinEdge_indepSetFree_iff_iso_compl_turanGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n r : ℕ}
    (hn : Fintype.card V = n) (hr : 1 ≤ r) :
    (G.IndepSetFree (r + 1) ∧
      ∀ ⦃G' : SimpleGraph V⦄ [DecidableRel G'.Adj],
        G'.IndepSetFree (r + 1) → #G.edgeFinset ≤ #G'.edgeFinset) ↔
      Nonempty (G ≃g (turanGraph n r)ᶜ) := by
  classical
  have hiff :
      (G.IndepSetFree (r + 1) ∧
        ∀ ⦃G' : SimpleGraph V⦄ [DecidableRel G'.Adj],
          G'.IndepSetFree (r + 1) → #G.edgeFinset ≤ #G'.edgeFinset) ↔
        Gᶜ.IsTuranMaximal r := by
    refine ⟨fun ⟨hfree, hmin⟩ ↦ ⟨(cliqueFree_compl G).mpr hfree, fun H _ hHcf ↦ ?_⟩,
      fun hmax ↦ ⟨(cliqueFree_compl G).mp hmax.1, fun G' _ hG' ↦ ?_⟩⟩
    · have hle : #G.edgeFinset ≤ #Hᶜ.edgeFinset := hmin ((indepSetFree_compl H).mpr hHcf)
      have hG := card_edgeFinset_compl G
      have hH := card_edgeFinset_compl H
      have hG' : #Gᶜ.edgeFinset + #G.edgeFinset = (Fintype.card V).choose 2 := by convert hG
      have hH' : #Hᶜ.edgeFinset + #H.edgeFinset = (Fintype.card V).choose 2 := by convert hH
      lia
    · have hle : #G'ᶜ.edgeFinset ≤ #Gᶜ.edgeFinset := hmax.2 ((cliqueFree_compl G').mpr hG')
      have hG := card_edgeFinset_compl G
      have hG'' := card_edgeFinset_compl G'
      have hG₁ : #Gᶜ.edgeFinset + #G.edgeFinset = (Fintype.card V).choose 2 := by convert hG
      have hG₂ : #G'ᶜ.edgeFinset + #G'.edgeFinset = (Fintype.card V).choose 2 := by convert hG''
      lia
  rw [hiff, isTuranMaximal_iff_nonempty_iso_turanGraph hr, hn]
  exact ⟨fun ⟨e⟩ ↦ ⟨compl_compl G ▸ e.compl⟩,
    fun ⟨e⟩ ↦ ⟨compl_compl (turanGraph n r) ▸ e.compl⟩⟩

/-- If `1 ≤ r ≤ Fintype.card V` and `G` has the fewest edges among all graphs on `V` with
`indepNum = r`, then `G` is isomorphic to `(turanGraph (Fintype.card V) r)ᶜ`. -/
theorem isMinEdge_indepNum_eq_imp_iso_compl_turanGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hrV : r ≤ Fintype.card V)
    (hindep : G.indepNum = r)
    (hmin : ∀ ⦃G' : SimpleGraph V⦄ [DecidableRel G'.Adj],
      G'.indepNum = r → #G.edgeFinset ≤ #G'.edgeFinset) :
    Nonempty (G ≃g (turanGraph (Fintype.card V) r)ᶜ) := by
  classical
  let T : SimpleGraph V := (turanGraph (Fintype.card V) r)ᶜ.comap (Fintype.equivFin V)
  have isoT : T ≃g (turanGraph (Fintype.card V) r)ᶜ := Iso.comap (Fintype.equivFin V) _
  have hT_indep : T.indepNum = r :=
    (indepNum_eq_of_iso isoT).trans (compl_turanGraph_indepNum hr hrV)
  have hG_le_T : #G.edgeFinset ≤ #(turanGraph (Fintype.card V) r)ᶜ.edgeFinset := by
    rw [← isoT.card_edgeFinset_eq]
    exact hmin hT_indep
  refine (isMinEdge_indepSetFree_iff_iso_compl_turanGraph rfl hr).mp
    ⟨(indepNum_le_iff_indepSetFree G r).mp hindep.le, fun G' _ hG' ↦ ?_⟩
  exact hG_le_T.trans (card_edgeFinset_compl_turanGraph_le hG')

/-- For `2 ≤ k`, `G` is a minimum `(n, k, 2)`-graph if and only if `Fintype.card V = n` and `G`
is isomorphic to `(turanGraph n (k - 1))ᶜ`. -/
theorem isMinNKTGraph_two_iff_iso_compl_turanGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k : ℕ} (hk : 2 ≤ k) :
    IsMinNKTGraph G n k 2 ↔
      Fintype.card V = n ∧ Nonempty (G ≃g (turanGraph n (k - 1))ᶜ) := by
  have hk1 : k - 1 + 1 = k := by lia
  have hr : 1 ≤ k - 1 := by lia
  rw [isMinNKTGraph_iff, isNKTGraph_two_iff_indepSetFree]
  constructor
  · rintro ⟨⟨hn, hfree⟩, hmin⟩
    refine ⟨hn, (isMinEdge_indepSetFree_iff_iso_compl_turanGraph hn hr).mp ⟨hk1 ▸ hfree, ?_⟩⟩
    intro G' _ hG'
    exact hmin (isNKTGraph_two_iff_indepSetFree.mpr ⟨hn, hk1 ▸ hG'⟩)
  · rintro ⟨hn, ⟨e⟩⟩
    have hmin := (isMinEdge_indepSetFree_iff_iso_compl_turanGraph hn hr).mpr ⟨e⟩
    refine ⟨⟨hn, hk1 ▸ hmin.1⟩, fun G' _ hG' ↦ ?_⟩
    exact hmin.2 (hk1 ▸ (isNKTGraph_two_iff_indepSetFree.mp hG').2)

/-- Forbidden-subgraph characterization: `G` is an `(n, k, t)`-graph if and only if
`Fintype.card V = n` and `Gᶜ` is `F`-free for every `k`-vertex graph `F` whose complement is
`t`-clique-free. -/
theorem isNKTGraph_iff_forall_copy_compl_free {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k t : ℕ} :
    IsNKTGraph G n k t ↔
      Fintype.card V = n ∧ ∀ F : SimpleGraph (Fin k), Fᶜ.CliqueFree t → F.Free Gᶜ := by
  classical
  refine ⟨fun h ↦ ⟨h.card_eq, fun F hFcf hcopy ↦ ?_⟩, fun ⟨hn, hforb⟩ ↦ ?_⟩
  · obtain ⟨f⟩ := hcopy
    let s : Finset V := Finset.univ.map f.toEmbedding
    have hs : #s = k := by simp [s]
    obtain ⟨c, hcs, hc⟩ := (isNKTGraph_iff.mp h).2 s hs
    let c₀ : Finset (Fin k) := c.preimage f f.injective.injOn
    have hc₀_map : c₀.map f.toEmbedding = c := by
      ext v
      simp only [Finset.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact Finset.mem_preimage.mp ha
      · intro hv
        obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp (hcs hv)
        exact ⟨a, Finset.mem_preimage.mpr hv, rfl⟩
    have hc₀_card : #c₀ = t := by rw [← Finset.card_map f.toEmbedding, hc₀_map, hc.card_eq]
    refine hFcf c₀ ⟨fun a ha b hb hab ↦ ?_, hc₀_card⟩
    simp only [compl_adj, hab, ne_eq, not_false_eq_true, true_and]
    intro hadj
    have hGadj : G.Adj (f a) (f b) :=
      hc.isClique (by rw [← hc₀_map]; exact Finset.mem_map_of_mem _ ha)
        (by rw [← hc₀_map]; exact Finset.mem_map_of_mem _ hb) (f.injective.ne hab)
    exact (f.toHom.map_adj hadj).2 hGadj
  · refine isNKTGraph_iff_induce_not_cliqueFree.mpr ⟨hn, fun s hs hcf ↦ ?_⟩
    let e : Fin k ≃ s := (Finset.equivFinOfCardEq hs).symm
    let F : SimpleGraph (Fin k) := (Gᶜ.induce (s : Set V)).comap e
    have hF_iso : Fᶜ ≃g G.induce (s : Set V) :=
      { toEquiv := e
        map_rel_iff' := fun {x y} ↦ by
          obtain rfl | hxy := eq_or_ne x y
          · simp
          · have hne : (e x : V) ≠ e y := fun h ↦ hxy (e.injective (Subtype.ext h))
            simp [F, compl_adj, hxy, hne] }
    have hFcf : Fᶜ.CliqueFree t := hcf.comap hF_iso.isContained
    refine hforb F hFcf ?_
    exact ((Embedding.induce (s : Set V)).comp
      (Iso.comap e (Gᶜ.induce (s : Set V))).toEmbedding).isContained

end TuranAPI

end Papers.arxiv_2210_08370
