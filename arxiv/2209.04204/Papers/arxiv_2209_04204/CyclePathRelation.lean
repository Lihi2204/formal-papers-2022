module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tayo Charles Adefokun, Opeoluwa Lawrence
   Ogundipe, Kingsley Nosa Onaiwu, and Deborah Olayide Ajayi, "Hamiltonian Complete Number of
   Some Variants of Caterpillar Graphs", arXiv:2209.04204, https://arxiv.org/abs/2209.04204.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties; https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04204.Defs

/-!
# Cycle–Path Relation via Missing Edges in the Complete Graph

Characterizes $\lambda_H(G)$ and $\delta_H(G)$ as the minimum number of non-$G$ edges in a
Hamiltonian cycle or Hamiltonian path of the complete graph $\top$, and proves Remark 3.1:
$\delta_H(G) = \lambda_H(G) - 1$ for every finite non-Hamiltonian graph on at least `3` vertices.

## Main declarations

- `Papers.arxiv_2209_04204.exists_hamiltonianCycle_top_missing_eq`: optimal Hamiltonian cycle in
  `⊤` with exact missing-edge count `hamiltonianCompleteNumber G`.
- `Papers.arxiv_2209_04204.hamiltonianCompleteNumber_le_of_hamiltonianCycle_top`: upper bound
  from any Hamiltonian cycle in `⊤`.
- `Papers.arxiv_2209_04204.exists_hamiltonianPath_top_missing_eq`: optimal Hamiltonian path in
  `⊤` with exact missing-edge count `hamiltonianPathCompleteNumber G`.
- `Papers.arxiv_2209_04204.hamiltonianPathCompleteNumber_le_of_hamiltonianPath_top`: upper bound
  from any Hamiltonian path in `⊤`.
- `Papers.arxiv_2209_04204.hamiltonianPathCompleteNumber_eq_sub_one`: **Remark 3.1**,
  $\delta_H(G) = \lambda_H(G) - 1$.
- `Papers.arxiv_2209_04204.hamiltonianCompleteNumber_eq_path_add_one`:
  $\lambda_H(G) = \delta_H(G) + 1$.

## Source correspondence

Corresponds to Section 3 (Remark 3.1) of `main.tex` (`arXiv:2209.04204v2`).
-/

public section

namespace Papers.arxiv_2209_04204

open SimpleGraph

variable {V : Type*}

private lemma isPath_length_eq_one_of_mem_edges {α : Type*} {G : SimpleGraph α} {a b : α}
    {p : G.Walk a b} (hp : p.IsPath) (hmem : s(a, b) ∈ p.edges) : p.length = 1 := by
  have hsnd := hp.eq_snd_of_mem_edges hmem
  cases p with
  | nil => simp at hmem
  | cons hadj rest =>
    simp only [Walk.snd_cons] at hsnd
    cases rest with
    | nil => rfl
    | cons hadj2 rest2 =>
      have hnd := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      exact (hnd.2.1 (hsnd ▸ Walk.end_mem_support rest2)).elim

/-- A Hamiltonian cycle in `G ⊔ fromEdgeSet E` uses at least `|V| - |E|` edges of `G` and has
at most `|E|` non-`G` edges. More precisely, `λ_H(G)` equals the minimum number of non-`G` edges
in a Hamiltonian cycle of `⊤` (for `3 ≤ |V|`). -/
theorem exists_hamiltonianCycle_top_missing_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V) :
    ∃ (a : V) (c : (⊤ : SimpleGraph V).Walk a a),
      c.IsHamiltonianCycle ∧
        (c.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).length =
          hamiltonianCompleteNumber G := by
  obtain ⟨E, hEc, hE⟩ := exists_card_eq_hamiltonianCompleteNumber G hcard
  rw [isHamiltonianCompletion_iff] at hE
  obtain ⟨_, _, hH⟩ := hE
  obtain ⟨a, c, hc⟩ := hH (by omega)
  let cTop : (⊤ : SimpleGraph V).Walk a a := c.mapLe le_top
  have hcTop : cTop.IsHamiltonianCycle := hc.map Function.bijective_id
  have hsub : (cTop.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).toFinset ⊆ E := by
    intro e he
    rw [List.mem_toFinset, List.mem_filter] at he
    have he_c : e ∈ c.edges := by simpa [cTop] using he.1
    have hmem := c.edges_subset_edgeSet he_c
    have hnotG : e ∉ G.edgeSet := of_decide_eq_true he.2
    induction e using Sym2.ind with | h u v =>
      rw [mem_edgeSet, sup_adj, fromEdgeSet_adj] at hmem
      rcases hmem with hG | ⟨hE, _⟩
      · exact (hnotG hG).elim
      · exact Finset.mem_coe.mp hE
  have hnodup : (cTop.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).Nodup :=
    (hcTop.isCycle.edges_nodup).filter _
  have hle : (cTop.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).length ≤ E.card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card hsub
  have hge : hamiltonianCompleteNumber G ≤
      (cTop.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).length := by
    let E' : Finset (Sym2 V) := (cTop.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).toFinset
    have hE' : IsHamiltonianCompletion G E' := by
      rw [isHamiltonianCompletion_iff]
      refine ⟨fun e he ↦ ?_, ?_, ?_⟩
      · have he' := (List.mem_filter.mp (List.mem_toFinset.mp he)).1
        exact (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet (cTop.edges_subset_edgeSet he')
      · rw [Set.disjoint_left]
        intro e he hG
        have := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp
          (Finset.mem_coe.mp he))).2
        exact this hG
      · have htr : ∀ e ∈ cTop.edges,
            e ∈ (G ⊔ fromEdgeSet (E' : Set (Sym2 V))).edgeSet := by
          intro e he
          have htop_e := cTop.edges_subset_edgeSet he
          induction e using Sym2.ind with | h u v =>
            rw [mem_edgeSet, sup_adj, fromEdgeSet_adj]
            by_cases hG : G.Adj u v
            · exact Or.inl hG
            · refine Or.inr ⟨Finset.mem_coe.mpr (List.mem_toFinset.mpr
                (List.mem_filter.mpr ⟨he, decide_eq_true hG⟩)),
                (⊤ : SimpleGraph V).ne_of_adj htop_e⟩
        exact (hcTop.transfer htr).isHamiltonian
    calc hamiltonianCompleteNumber G ≤ E'.card := hamiltonianCompleteNumber_le hE'
      _ = (cTop.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).length :=
        List.toFinset_card_of_nodup hnodup
  exact ⟨a, cTop, hcTop, le_antisymm (hle.trans hEc.le) hge⟩

/-- Any Hamiltonian cycle in `⊤` yields an upper bound on `hamiltonianCompleteNumber G` equal to
its number of non-`G` edges. -/
theorem hamiltonianCompleteNumber_le_of_hamiltonianCycle_top [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a : V} (c : (⊤ : SimpleGraph V).Walk a a)
    (hc : c.IsHamiltonianCycle) :
    hamiltonianCompleteNumber G ≤
      (c.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).length := by
  let E : Finset (Sym2 V) := (c.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).toFinset
  have hE : IsHamiltonianCompletion G E := by
    rw [isHamiltonianCompletion_iff]
    refine ⟨fun e he ↦ ?_, ?_, ?_⟩
    · exact (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet
        (c.edges_subset_edgeSet (List.mem_filter.mp (List.mem_toFinset.mp he)).1)
    · rw [Set.disjoint_left]
      intro e he hG
      exact of_decide_eq_true
        (List.mem_filter.mp (List.mem_toFinset.mp (Finset.mem_coe.mp he))).2 hG
    · have htr : ∀ e ∈ c.edges, e ∈ (G ⊔ fromEdgeSet (E : Set (Sym2 V))).edgeSet := by
        intro e he
        have htop_e := c.edges_subset_edgeSet he
        induction e using Sym2.ind with | h u v =>
          rw [mem_edgeSet, sup_adj, fromEdgeSet_adj]
          by_cases hG : G.Adj u v
          · exact Or.inl hG
          · refine Or.inr ⟨Finset.mem_coe.mpr (List.mem_toFinset.mpr
              (List.mem_filter.mpr ⟨he, decide_eq_true hG⟩)),
              (⊤ : SimpleGraph V).ne_of_adj htop_e⟩
      exact (hc.transfer htr).isHamiltonian
  calc hamiltonianCompleteNumber G ≤ E.card := hamiltonianCompleteNumber_le hE
    _ ≤ (c.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).length := List.toFinset_card_le _

/-- Existence of a Hamiltonian path in `⊤` whose number of non-`G` edges equals
`hamiltonianPathCompleteNumber G`. -/
theorem exists_hamiltonianPath_top_missing_eq [Finite V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (u v : V) (p : (⊤ : SimpleGraph V).Walk u v),
      p.IsHamiltonian ∧
        (p.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).length =
          hamiltonianPathCompleteNumber G := by
  obtain ⟨E, hEc, hE⟩ := exists_card_eq_hamiltonianPathCompleteNumber G
  rw [isHamiltonianPathCompletion_iff] at hE
  obtain ⟨_, _, u, v, p, hp⟩ := hE
  let pTop : (⊤ : SimpleGraph V).Walk u v := p.mapLe le_top
  have hpTop : pTop.IsHamiltonian := hp.mapLe le_top
  have hsub : (pTop.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).toFinset ⊆ E := by
    intro e he
    rw [List.mem_toFinset, List.mem_filter] at he
    have he_p : e ∈ p.edges := by simpa [pTop] using he.1
    have hmem := p.edges_subset_edgeSet he_p
    have hnotG : e ∉ G.edgeSet := of_decide_eq_true he.2
    induction e using Sym2.ind with | h a b =>
      rw [mem_edgeSet, sup_adj, fromEdgeSet_adj] at hmem
      rcases hmem with hG | ⟨hE, _⟩
      · exact (hnotG hG).elim
      · exact Finset.mem_coe.mp hE
  have hnodup : (pTop.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).Nodup :=
    (hpTop.isPath.isTrail.edges_nodup).filter _
  have hle : (pTop.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).length ≤ E.card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card hsub
  have hge : hamiltonianPathCompleteNumber G ≤
      (pTop.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).length := by
    let E' : Finset (Sym2 V) := (pTop.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).toFinset
    have hE' : IsHamiltonianPathCompletion G E' := by
      rw [isHamiltonianPathCompletion_iff]
      refine ⟨fun e he ↦ ?_, ?_, ?_⟩
      · exact (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet
          (pTop.edges_subset_edgeSet (List.mem_filter.mp (List.mem_toFinset.mp he)).1)
      · rw [Set.disjoint_left]
        intro e he hG
        exact of_decide_eq_true
          (List.mem_filter.mp (List.mem_toFinset.mp (Finset.mem_coe.mp he))).2 hG
      · have htr : ∀ e ∈ pTop.edges,
            e ∈ (G ⊔ fromEdgeSet (E' : Set (Sym2 V))).edgeSet := by
          intro e he
          have htop_e := pTop.edges_subset_edgeSet he
          induction e using Sym2.ind with | h a b =>
            rw [mem_edgeSet, sup_adj, fromEdgeSet_adj]
            by_cases hG : G.Adj a b
            · exact Or.inl hG
            · refine Or.inr ⟨Finset.mem_coe.mpr (List.mem_toFinset.mpr
                (List.mem_filter.mpr ⟨he, decide_eq_true hG⟩)),
                (⊤ : SimpleGraph V).ne_of_adj htop_e⟩
        exact ⟨u, v, pTop.transfer _ htr, hpTop.transfer htr⟩
    calc hamiltonianPathCompleteNumber G ≤ E'.card := hamiltonianPathCompleteNumber_le hE'
      _ = (pTop.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).length :=
        List.toFinset_card_of_nodup hnodup
  exact ⟨u, v, pTop, hpTop, le_antisymm (hle.trans hEc.le) hge⟩

/-- Any Hamiltonian path in `⊤` yields an upper bound on `hamiltonianPathCompleteNumber G`. -/
theorem hamiltonianPathCompleteNumber_le_of_hamiltonianPath_top [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (p : (⊤ : SimpleGraph V).Walk u v)
    (hp : p.IsHamiltonian) :
    hamiltonianPathCompleteNumber G ≤
      (p.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).length := by
  let E : Finset (Sym2 V) := (p.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).toFinset
  have hE : IsHamiltonianPathCompletion G E := by
    rw [isHamiltonianPathCompletion_iff]
    refine ⟨fun e he ↦ ?_, ?_, ?_⟩
    · exact (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet
        (p.edges_subset_edgeSet (List.mem_filter.mp (List.mem_toFinset.mp he)).1)
    · rw [Set.disjoint_left]
      intro e he hG
      exact of_decide_eq_true
        (List.mem_filter.mp (List.mem_toFinset.mp (Finset.mem_coe.mp he))).2 hG
    · have htr : ∀ e ∈ p.edges, e ∈ (G ⊔ fromEdgeSet (E : Set (Sym2 V))).edgeSet := by
        intro e he
        have htop_e := p.edges_subset_edgeSet he
        induction e using Sym2.ind with | h a b =>
          rw [mem_edgeSet, sup_adj, fromEdgeSet_adj]
          by_cases hG : G.Adj a b
          · exact Or.inl hG
          · refine Or.inr ⟨Finset.mem_coe.mpr (List.mem_toFinset.mpr
              (List.mem_filter.mpr ⟨he, decide_eq_true hG⟩)),
              (⊤ : SimpleGraph V).ne_of_adj htop_e⟩
      exact ⟨u, v, p.transfer _ htr, hp.transfer htr⟩
  calc hamiltonianPathCompleteNumber G ≤ E.card := hamiltonianPathCompleteNumber_le hE
    _ ≤ (p.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).length := List.toFinset_card_le _

/-- For any non-Hamiltonian finite simple graph `G` on at least `3` vertices,
`hamiltonianPathCompleteNumber G = hamiltonianCompleteNumber G - 1`. -/
theorem hamiltonianPathCompleteNumber_eq_sub_one [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) (hnotH : ¬ G.IsHamiltonian) :
    hamiltonianPathCompleteNumber G = hamiltonianCompleteNumber G - 1 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hpos : 1 ≤ hamiltonianCompleteNumber G := by
    by_contra h
    have h0 : hamiltonianCompleteNumber G = 0 := by omega
    exact hnotH ((hamiltonianCompleteNumber_eq_zero_iff hcard).mp h0)
  have hle : hamiltonianPathCompleteNumber G ≤ hamiltonianCompleteNumber G - 1 := by
    obtain ⟨a, c, hc, hmiss⟩ := exists_hamiltonianCycle_top_missing_eq G hcard
    have hne : (c.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))) ≠ [] := by
      intro hnil
      have : hamiltonianCompleteNumber G = 0 := by rw [← hmiss, hnil]; rfl
      omega
    obtain ⟨e0, he0⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_filter] at he0
    have he0_mem := he0.1
    have he0_notG : e0 ∉ G.edgeSet := of_decide_eq_true he0.2
    induction e0 using Sym2.ind with | h u v =>
      have hu : u ∈ c.support := Walk.fst_mem_support_of_mem_edges c he0_mem
      let c' := c.rotate u hu
      have hc' : c'.IsHamiltonianCycle := hc.rotate hu
      have he0' : s(u, v) ∈ c'.edges := (c.rotate_edges u hu).mem_iff.mpr he0_mem
      have hperm := (c.rotate_edges u hu).perm
      have hmiss' : (c'.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).length =
          hamiltonianCompleteNumber G := by
        rw [← hmiss]
        exact (hperm.filter _).length_eq
      rcases hc'.isCycle.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges he0' with
        hsnd | hpen
      · have hbound := hamiltonianPathCompleteNumber_le_of_hamiltonianPath_top (G := G)
          c'.tail hc'.isHamiltonian_tail
        have hedges : c'.edges = s(u, c'.snd) :: c'.tail.edges := by
          conv_lhs => rw [← c'.cons_tail_eq hc'.not_nil]
          rfl
        rw [hedges, List.filter_cons] at hmiss'
        have hdec : decide (s(u, c'.snd) ∉ G.edgeSet) = true := by
          rw [← hsnd]; exact decide_eq_true he0_notG
        simp only [hdec, ↓reduceIte, List.length_cons] at hmiss'
        omega
      · have hbound := hamiltonianPathCompleteNumber_le_of_hamiltonianPath_top (G := G)
          c'.dropLast hc'.isHamiltonian_dropLast
        have hedges : c'.edges = c'.dropLast.edges ++ [s(c'.penultimate, u)] := by
          conv_lhs => rw [← c'.concat_dropLast (c'.adj_penultimate hc'.not_nil)]
          rw [Walk.edges_concat, List.concat_eq_append]
        rw [hedges, List.filter_append, List.length_append, List.filter_cons,
          List.filter_nil] at hmiss'
        have hdec : decide (s(c'.penultimate, u) ∉ G.edgeSet) = true := by
          rw [← hpen, Sym2.eq_swap]; exact decide_eq_true he0_notG
        simp only [hdec, ↓reduceIte, List.length_cons, List.length_nil] at hmiss'
        omega
  have hge : hamiltonianCompleteNumber G ≤ hamiltonianPathCompleteNumber G + 1 := by
    obtain ⟨u, v, p, hp, hmiss⟩ := exists_hamiltonianPath_top_missing_eq G
    have hne_uv : u ≠ v := by
      rintro rfl
      have hlen := hp.length_eq
      have h0 : p.length = 0 := by
        cases p with
        | nil => rfl
        | cons h q =>
          have hnd := hp.isPath.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact (hnd.1 (Walk.end_mem_support q)).elim
      omega
    let c : (⊤ : SimpleGraph V).Walk u u := Walk.cons (by simpa using hne_uv) p.reverse
    have hc : c.IsHamiltonianCycle := by
      rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
      refine ⟨?_, ?_⟩
      · have hrev_path : p.reverse.IsPath := hp.isPath.reverse
        have hlen_ge2 : 2 ≤ p.reverse.length := by
          rw [Walk.length_reverse, hp.length_eq]; omega
        exact (Walk.cons_isCycle_iff p.reverse (by simpa using hne_uv)).mpr
          ⟨hrev_path, fun hmem ↦ by
            have := isPath_length_eq_one_of_mem_edges hrev_path (Sym2.eq_swap ▸ hmem)
            omega⟩
      · simp [c, hp.length_eq]; omega
    have hbound := hamiltonianCompleteNumber_le_of_hamiltonianCycle_top (G := G) c hc
    have hedges : c.edges = s(u, v) :: p.reverse.edges := rfl
    rw [hedges, List.filter_cons] at hbound
    have hrev_len : (p.reverse.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).length =
        (p.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).length := by
      rw [Walk.edges_reverse, List.filter_reverse, List.length_reverse]
    by_cases hdec : decide (s(u, v) ∉ G.edgeSet) = true
    · simp only [hdec, ↓reduceIte, List.length_cons, hrev_len, hmiss] at hbound
      exact hbound
    · simp only [Bool.not_eq_true] at hdec
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, hrev_len, hmiss] at hbound
      omega
  omega

/-- Additive relation for any non-Hamiltonian finite simple graph `G` with `3 ≤ Fintype.card V`:
`hamiltonianCompleteNumber G = hamiltonianPathCompleteNumber G + 1`. -/
theorem hamiltonianCompleteNumber_eq_path_add_one [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) (hnotH : ¬ G.IsHamiltonian) :
    hamiltonianCompleteNumber G = hamiltonianPathCompleteNumber G + 1 := by
  have hpos : 1 ≤ hamiltonianCompleteNumber G := by
    by_contra h
    exact hnotH ((hamiltonianCompleteNumber_eq_zero_iff hcard).mp (by omega))
  have h := hamiltonianPathCompleteNumber_eq_sub_one hcard hnotH
  omega

end Papers.arxiv_2209_04204
