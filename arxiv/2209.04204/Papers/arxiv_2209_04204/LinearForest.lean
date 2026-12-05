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

public import PaperLib.Combinatorics.HereditaryGraph.NearOptimal
public import Papers.arxiv_2209_04204.CyclePathRelation

/-!
# Linear-Forest Duality for Hamiltonian Completion Numbers

Establishes the exact spanning linear-forest duality for Hamiltonian completion numbers on
non-Hamiltonian finite simple graphs and acyclic graphs on at least `3` vertices using the
canonical `SimpleGraph.IsLinearForest` predicate from
`PaperLib.Combinatorics.HereditaryGraph.NearOptimal`:
$$\lambda_H(G) = |V(G)| - \max \{|E(F)| : F \le G \text{ linear forest}\}, \qquad
  \delta_H(G) = |V(G)| - 1 - \max \{|E(F)| : F \le G \text{ linear forest}\}.$$

## Main declarations

- `Papers.arxiv_2209_04204.maxLinearForestEdges`: maximum edge count of a spanning
  linear-forest subgraph of `G`.
- `Papers.arxiv_2209_04204.exists_hamiltonianPath_top_sup_linearForest`: any finite linear
  forest extends to a Hamiltonian path in `⊤`.
- `Papers.arxiv_2209_04204.hamiltonianCompleteNumber_eq_card_sub_maxLinearForestEdges`: exact
  duality for $\lambda_H(G)$.
- `hamiltonianPathCompleteNumber_eq_card_sub_one_sub_maxLinearForestEdges` (in
  `Papers.arxiv_2209_04204`): exact duality for $\delta_H(G)$.
- `Papers.arxiv_2209_04204.not_isHamiltonian_of_isAcyclic`: every finite acyclic graph on at
  least `3` vertices is non-Hamiltonian.

## Source correspondence

Foundation for Sections 2–4 of `main.tex` (`arXiv:2209.04204v2`).
-/

public section

namespace Papers.arxiv_2209_04204

open SimpleGraph

variable {V : Type*}

private lemma list_length_filter_add_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x ↦ !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases h : p a <;> simp [h] <;> omega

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

/-- In any finite graph, a subgraph of an acyclic graph satisfies `IsLinearForest` iff every vertex
has degree at most `2`. -/
theorem isLinearForest_iff_forall_degree_le_two_of_isAcyclic [Finite V] {G F : SimpleGraph V}
    (hG : G.IsAcyclic) (hFG : F ≤ G) :
    F.IsLinearForest ↔ ∀ v : V, (F.neighborSet v).ncard ≤ 2 := by
  rw [isLinearForest_iff_of_finite]
  refine ⟨fun h ↦ h.2, fun hdeg ↦ ⟨?_, hdeg⟩⟩
  intro u c hc
  exact hG (c.mapLe hFG) (hc.map Function.injective_id)

/-- The maximum number of edges of a spanning linear-forest subgraph `F ≤ G`. -/
noncomputable def maxLinearForestEdges (G : SimpleGraph V) : ℕ :=
  sSup {m : ℕ | ∃ F : SimpleGraph V, F ≤ G ∧ F.IsLinearForest ∧ F.edgeSet.ncard = m}

lemma maxLinearForestEdges_def (G : SimpleGraph V) :
    maxLinearForestEdges G =
      sSup {m : ℕ | ∃ F : SimpleGraph V, F ≤ G ∧ F.IsLinearForest ∧ F.edgeSet.ncard = m} := by
  unfold maxLinearForestEdges; rfl

private lemma bddAbove_linearForestEdges [Finite V] (G : SimpleGraph V) :
    BddAbove {m : ℕ | ∃ F : SimpleGraph V, F ≤ G ∧ F.IsLinearForest ∧ F.edgeSet.ncard = m} := by
  have := Fintype.ofFinite V
  refine ⟨Fintype.card (Sym2 V), ?_⟩
  rintro m ⟨F, _, _, rfl⟩
  exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [Set.ncard_univ])

private lemma nonempty_linearForestEdges (G : SimpleGraph V) :
    {m : ℕ | ∃ F : SimpleGraph V, F ≤ G ∧ F.IsLinearForest ∧ F.edgeSet.ncard = m}.Nonempty :=
  ⟨0, ⊥, bot_le, (isLinearForest_def ⊥).mpr ⟨isAcyclic_bot, fun v ↦ by simp⟩, by simp⟩

/-- Any spanning linear forest `F ≤ G` gives a lower bound `|E(F)| ≤ maxLinearForestEdges G`. -/
theorem le_maxLinearForestEdges [Finite V] {G F : SimpleGraph V} (hFG : F ≤ G)
    (hF : F.IsLinearForest) :
    F.edgeSet.ncard ≤ maxLinearForestEdges G :=
  le_csSup (bddAbove_linearForestEdges G) ⟨F, hFG, hF, rfl⟩

/-- Existence of a maximum-edge spanning linear forest `F ≤ G`. -/
theorem exists_linearForest_eq_maxLinearForestEdges [Finite V] (G : SimpleGraph V) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.IsLinearForest ∧ F.edgeSet.ncard = maxLinearForestEdges G :=
  Nat.sSup_mem (nonempty_linearForestEdges G) (bddAbove_linearForestEdges G)

/-- For any finite non-Hamiltonian graph `G` with `3 ≤ |V|`, the `G`-edges of any Hamiltonian cycle
in `⊤` form a spanning linear forest `F ≤ G` with `|E(F)| + missing = |V|`, so
`|V| - maxLinearForestEdges G ≤ λ_H(G)`. -/
theorem card_sub_maxLinearForestEdges_le_hamiltonianCompleteNumber [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) (hnotH : ¬ G.IsHamiltonian) :
    Fintype.card V - maxLinearForestEdges G ≤ hamiltonianCompleteNumber G := by
  classical
  obtain ⟨a, c, hc, hmiss⟩ := exists_hamiltonianCycle_top_missing_eq G hcard
  let C : SimpleGraph V := fromEdgeSet {e : Sym2 V | e ∈ c.edges}
  let F : SimpleGraph V := G ⊓ C
  have hFG : F ≤ G := inf_le_left
  have hC_deg : ∀ v : V, (C.neighborSet v).ncard = 2 := by
    intro v
    have hv : v ∈ c.support := hc.mem_support v
    let c' := c.rotate v hv
    have hc' : c'.IsHamiltonianCycle := hc.rotate hv
    have hrot_edges : ∀ e, e ∈ c'.edges ↔ e ∈ c.edges := fun e ↦ (c.rotate_edges v hv).mem_iff
    have hnb : C.neighborSet v = {c'.snd, c'.penultimate} := by
      ext w
      simp only [mem_neighborSet, C, fromEdgeSet_adj, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hw, _⟩
        have hw' : s(v, w) ∈ c'.edges := (hrot_edges _).mpr hw
        exact hc'.isCycle.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges hw'
      · rintro (rfl | rfl)
        · exact ⟨(hrot_edges _).mp (c'.mk_start_snd_mem_edges hc'.not_nil),
            (⊤ : SimpleGraph V).ne_of_adj (c'.adj_snd hc'.not_nil)⟩
        · exact ⟨(hrot_edges _).mp (Sym2.eq_swap ▸ c'.mk_penultimate_end_mem_edges hc'.not_nil),
            ((⊤ : SimpleGraph V).ne_of_adj (c'.adj_penultimate hc'.not_nil)).symm⟩
    rw [hnb, Set.ncard_pair hc'.isCycle.snd_ne_penultimate]
  have hF_deg : ∀ v : V, (F.neighborSet v).ncard ≤ 2 := fun v ↦
    (Set.ncard_le_ncard (neighborSet_mono (inf_le_right : F ≤ C) v)).trans_eq (hC_deg v)
  have hF_acyclic : F.IsAcyclic := by
    intro u q hq
    have hC_conn : C.Connected := by
      have htr : ∀ e ∈ c.edges, e ∈ C.edgeSet := fun e he ↦ by
        induction e using Sym2.ind with | h x y =>
          rw [mem_edgeSet, fromEdgeSet_adj]
          exact ⟨he, (⊤ : SimpleGraph V).ne_of_adj (c.edges_subset_edgeSet he)⟩
      exact (hc.transfer htr).connected
    have hq_all_verts : ∀ x : V, x ∈ q.support := by
      intro x
      obtain ⟨w⟩ := hC_conn.preconnected u x
      suffices ∀ {y z : V} (r : C.Walk y z), y ∈ q.support → z ∈ q.support from
        this w (Walk.start_mem_support q)
      intro y z r
      induction r with
      | nil => exact id
      | @cons y₁ y₂ _ hstep _ ih =>
        intro hy1
        apply ih
        let qC := q.mapLe inf_le_right
        have hy1' : y₁ ∈ qC.support := by simpa [qC] using hy1
        let q' := qC.rotate y₁ hy1'
        have hq' : q'.IsCycle := (hq.map Function.injective_id).rotate hy1'
        have h2_sub : ({q'.snd, q'.penultimate} : Set V) ⊆ C.neighborSet y₁ := by
          intro t ht
          rcases ht with rfl | rfl
          · exact q'.adj_snd hq'.not_nil
          · exact (q'.adj_penultimate hq'.not_nil).symm
        have hEq_nb : ({q'.snd, q'.penultimate} : Set V) = C.neighborSet y₁ :=
          Set.eq_of_subset_of_ncard_le h2_sub
            (by rw [Set.ncard_pair hq'.snd_ne_penultimate, hC_deg y₁]) (Set.toFinite _)
        have hy2_mem : y₂ ∈ ({q'.snd, q'.penultimate} : Set V) := hEq_nb.symm ▸ hstep
        have hy2_q' : y₂ ∈ q'.support := by
          rcases hy2_mem with rfl | rfl
          · exact List.mem_of_mem_tail (q'.snd_mem_tail_support hq'.not_nil)
          · exact List.mem_of_mem_dropLast (q'.penultimate_mem_dropLast_support hq'.not_nil)
        have hy2_qC : y₂ ∈ qC.support := (qC.mem_support_rotate_iff y₁ hy1').mp hy2_q'
        simpa [qC] using hy2_qC
    have hqH : q.IsHamiltonianCycle :=
      Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hq, hq_all_verts⟩
    exact hnotH (hqH.map Function.bijective_id (f := Hom.ofLE inf_le_left)).isHamiltonian
  have hF_lf : F.IsLinearForest := (isLinearForest_iff_of_finite F).mpr ⟨hF_acyclic, hF_deg⟩
  have hF_edges : F.edgeSet.ncard +
      (c.edges.filter (fun e ↦ decide (e ∉ G.edgeSet))).length = Fintype.card V := by
    have hlen_c : c.edges.length = Fintype.card V := by
      rw [Walk.length_edges, hc.length_eq]
    have hpart := list_length_filter_add_not c.edges (fun e ↦ decide (e ∈ G.edgeSet))
    have hnot_eq : c.edges.filter (fun e ↦ !decide (e ∈ G.edgeSet)) =
        c.edges.filter (fun e ↦ decide (e ∉ G.edgeSet)) := by
      apply List.filter_congr; intro e _; simp
    rw [hnot_eq, hlen_c] at hpart
    have hF_set : F.edgeSet = (c.edges.filter (fun e ↦ decide (e ∈ G.edgeSet))).toFinset := by
      ext e
      simp only [F, edgeSet_inf, Set.mem_inter_iff, Finset.mem_coe, List.mem_toFinset,
        List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨hGe, hCe⟩
        induction e using Sym2.ind with | h x y =>
          have hCe' : (fromEdgeSet {e : Sym2 V | e ∈ c.edges}).Adj x y := hCe
          rw [fromEdgeSet_adj] at hCe'
          exact ⟨hCe'.1, hGe⟩
      · rintro ⟨hec, hGe⟩
        refine ⟨hGe, ?_⟩
        induction e using Sym2.ind with | h x y =>
          change (fromEdgeSet {e : Sym2 V | e ∈ c.edges}).Adj x y
          rw [fromEdgeSet_adj]
          exact ⟨hec, (⊤ : SimpleGraph V).ne_of_adj (c.edges_subset_edgeSet hec)⟩
    have hnodup_in : (c.edges.filter (fun e ↦ decide (e ∈ G.edgeSet))).Nodup :=
      hc.isCycle.edges_nodup.filter _
    rw [hF_set, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup_in]
    exact hpart
  have hF_le : F.edgeSet.ncard ≤ maxLinearForestEdges G := le_maxLinearForestEdges hFG hF_lf
  omega

private theorem exists_hamiltonianPath_top_sup_linearForest_aux {u_v : Type*} [DecidableEq u_v] :
    ∀ (n : ℕ) (S : Finset u_v) (_hS : S.Nonempty) (_hcard : S.card = n)
      (F : SimpleGraph {x : u_v // x ∈ S}), F.IsLinearForest →
      ∃ (u v : {x : u_v // x ∈ S}) (p : (⊤ : SimpleGraph {x : u_v // x ∈ S}).Walk u v),
        p.IsHamiltonian ∧ ∀ e ∈ F.edgeSet, e ∈ p.edges := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hS hcard F hF
    let W := {x : u_v // x ∈ S}
    obtain ⟨hF_acyclic, hF_deg⟩ := (isLinearForest_iff_of_finite F).mp hF
    have hW_ne : Nonempty W := ⟨⟨hS.choose, hS.choose_spec⟩⟩
    have hex_deg : ∃ u : W, (F.neighborSet u).ncard ≤ 1 := by
      by_contra hno
      push Not at hno
      let Lset : Set ℕ :=
        Set.range (fun q : Σ a b : W, {p : F.Walk a b // p.IsPath} ↦ q.2.2.1.length)
      have hne_paths : Lset.Nonempty :=
        let ⟨w₀⟩ := hW_ne; ⟨0, ⟨w₀, w₀, ⟨.nil, Walk.IsPath.nil⟩⟩, rfl⟩
      have hbdd : BddAbove Lset := by
        refine ⟨Fintype.card W, ?_⟩
        rintro _ ⟨⟨_, _, ⟨p, hp⟩⟩, rfl⟩
        exact Nat.le_of_lt hp.length_lt
      obtain ⟨⟨a, b, ⟨p, hp⟩⟩, hmax_eq⟩ := Nat.sSup_mem hne_paths hbdd
      dsimp at hmax_eq
      have hdeg_b : 2 ≤ (F.neighborSet b).ncard := hno b
      have hex_nb : ∃ w : W, F.Adj b w ∧ (p.Nil ∨ w ≠ p.penultimate) := by
        cases p with
        | nil =>
          obtain ⟨w, hw⟩ :=
            Set.nonempty_of_ncard_ne_zero (by omega : (F.neighborSet a).ncard ≠ 0)
          exact ⟨w, hw, Or.inl Walk.Nil.nil⟩
        | cons h q =>
          obtain ⟨w, hw, hne⟩ :=
            Set.exists_ne_of_one_lt_ncard (by omega : 1 < (F.neighborSet b).ncard)
              (Walk.cons h q).penultimate
          exact ⟨w, hw, Or.inr hne⟩
      obtain ⟨w, hbw, hcond⟩ := hex_nb
      by_cases hw_mem : w ∈ p.support
      · let q := p.dropUntil w hw_mem
        have hq_path : q.IsPath := hp.dropUntil hw_mem
        have hq_len : 2 ≤ q.length := by
          have hne_wb : w ≠ b := (F.ne_of_adj hbw).symm
          have hq_ne0 : q.length ≠ 0 := fun h0 ↦ hne_wb (Walk.eq_of_length_eq_zero h0)
          have hq_ne1 : q.length ≠ 1 := by
            intro h1
            have hpen_q : q.penultimate = w := by rw [Walk.penultimate, h1]; simp
            have hpen_p : p.penultimate = q.penultimate := by
              have hEq : (p.takeUntil w hw_mem).append q = p := p.take_spec hw_mem
              have hsub : p.length - 1 = (p.takeUntil w hw_mem).length + (q.length - 1) := by
                have := congrArg Walk.length hEq
                rw [Walk.length_append] at this
                omega
              have hget_eq : p.getVert (p.length - 1) =
                  ((p.takeUntil w hw_mem).append q).getVert
                    ((p.takeUntil w hw_mem).length + (q.length - 1)) := by rw [hEq, hsub]
              rw [Walk.penultimate, hget_eq, Walk.getVert_append]
              split_ifs with hlt
              · omega
              · congr 1; omega
            rcases hcond with hnil | hne
            · cases p with
              | nil => exact hne_wb (by simpa using hw_mem)
              | cons _ _ => cases hnil
            · exact hne (hpen_p.trans hpen_q).symm
          omega
        have hcyc : (Walk.cons hbw q).IsCycle :=
          (Walk.cons_isCycle_iff q hbw).mpr ⟨hq_path, fun hmem ↦ by
            have := isPath_length_eq_one_of_mem_edges hq_path (Sym2.eq_swap ▸ hmem)
            omega⟩
        exact hF_acyclic (Walk.cons hbw q) hcyc
      · have hpc : (p.concat hbw).IsPath := hp.concat hw_mem hbw
        have hle_max : (p.concat hbw).length ≤ sSup Lset :=
          le_csSup hbdd ⟨⟨a, w, ⟨p.concat hbw, hpc⟩⟩, rfl⟩
        rw [← hmax_eq, Walk.length_concat] at hle_max
        omega
    obtain ⟨u, hu_deg⟩ := hex_deg
    have hcomp_path : ∃ (v : W) (q : F.Walk u v),
        q.IsPath ∧ (∀ x : W, F.Reachable u x ↔ x ∈ q.support) ∧
        ∀ e ∈ F.edgeSet, (∀ x ∈ e, F.Reachable u x) → e ∈ q.edges := by
      let Pset := Set.range (fun x : Σ b : W, {q : F.Walk u b // q.IsPath} ↦ x.2.1.length)
      have hSne : Pset.Nonempty := ⟨0, ⟨u, ⟨.nil, Walk.IsPath.nil⟩⟩, rfl⟩
      have hSbdd : BddAbove Pset := by
        refine ⟨Fintype.card W, ?_⟩
        rintro _ ⟨⟨_, ⟨q, hq⟩⟩, rfl⟩
        exact Nat.le_of_lt hq.length_lt
      obtain ⟨⟨v, ⟨q, hq⟩⟩, hq_max⟩ := Nat.sSup_mem hSne hSbdd
      dsimp at hq_max
      have hclosed : ∀ x ∈ q.support, ∀ y : W, F.Adj x y → y ∈ q.support := by
        intro x hx y hxy
        by_contra hy_not
        by_cases hxv : x = v
        · subst hxv
          have hqc : (q.concat hxy).IsPath := hq.concat hy_not hxy
          have hle : (q.concat hxy).length ≤ sSup Pset :=
            le_csSup hSbdd ⟨⟨y, ⟨q.concat hxy, hqc⟩⟩, rfl⟩
          rw [← hq_max, Walk.length_concat] at hle
          omega
        · by_cases hxu : x = u
          · subst hxu
            have hq_ne : ¬ q.Nil := fun hn ↦ hxv (by cases hn; rfl)
            have hsnd_adj : F.Adj x q.snd := q.adj_snd hq_ne
            have hy_eq : y = q.snd :=
              (Set.ncard_le_one_iff_subsingleton.mp hu_deg) hxy hsnd_adj
            exact hy_not (hy_eq ▸ List.mem_of_mem_tail (q.snd_mem_tail_support hq_ne))
          · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
            have hi0 : 0 < i := by
              by_contra h0; push Not at h0
              have hi0' : i = 0 := by omega
              exact hxu (by rw [hi0', Walk.getVert_zero])
            have hilt : i < q.length := by
              by_contra hlt; push Not at hlt
              have hieq : i = q.length := by omega
              exact hxv (by rw [hieq, Walk.getVert_length])
            have hadj_prev : F.Adj (q.getVert i) (q.getVert (i - 1)) := by
              have hstep := q.adj_getVert_succ (i := i - 1) (by omega)
              rw [Nat.sub_add_cancel hi0] at hstep
              exact hstep.symm
            have hadj_next : F.Adj (q.getVert i) (q.getVert (i + 1)) := q.adj_getVert_succ hilt
            have hne_pn : q.getVert (i - 1) ≠ q.getVert (i + 1) := fun heq ↦ by
              have := hq.getVert_injOn (by simp; omega) (by simp; omega) heq
              omega
            have hne_yp : y ≠ q.getVert (i - 1) := fun heq ↦
              hy_not (heq ▸ Walk.getVert_mem_support q (i - 1))
            have hne_yn : y ≠ q.getVert (i + 1) := fun heq ↦
              hy_not (heq ▸ Walk.getVert_mem_support q (i + 1))
            have h3 : ({y, q.getVert (i - 1), q.getVert (i + 1)} : Set W) ⊆
                F.neighborSet (q.getVert i) := by
              intro z hz
              rcases hz with rfl | rfl | rfl
              · exact hxy
              · exact hadj_prev
              · exact hadj_next
            have hcard3 : ({y, q.getVert (i - 1), q.getVert (i + 1)} : Set W).ncard = 3 := by
              rw [Set.ncard_insert_of_notMem (by simp [hne_yp, hne_yn]), Set.ncard_pair hne_pn]
            have := (Set.ncard_le_ncard h3).trans (hF_deg (q.getVert i))
            omega
      have hreach : ∀ x : W, F.Reachable u x ↔ x ∈ q.support := by
        intro x
        constructor
        · rintro ⟨w⟩
          suffices ∀ {a b : W} (r : F.Walk a b), a ∈ q.support → b ∈ q.support from
            this w (Walk.start_mem_support q)
          intro a b r
          induction r with
          | nil => exact id
          | @cons a₁ a₂ _ hadj _ ih => exact fun ha₁ ↦ ih (hclosed a₁ ha₁ a₂ hadj)
        · intro hx
          exact (q.takeUntil x hx).reachable
      refine ⟨v, q, hq, hreach, fun e he hre ↦ ?_⟩
      induction e using Sym2.ind with | h a b =>
        have ha : a ∈ q.support := (hreach a).mp (hre a (Sym2.mem_mk_left a b))
        have hb : b ∈ q.support := (hreach b).mp (hre b (Sym2.mem_mk_right a b))
        by_contra hnot_e
        have hsubpath_cycle : ∀ {x y : W} (r : F.Walk x y), r.IsPath → F.Adj x y →
            s(x, y) ∉ r.edges → False := fun r hr hxy hnot ↦ by
          have hcyc : (Walk.cons hxy.symm r).IsCycle :=
            (Walk.cons_isCycle_iff r hxy.symm).mpr ⟨hr, by rwa [Sym2.eq_swap]⟩
          exact hF_acyclic (Walk.cons hxy.symm r) hcyc
        have hsplit := congrArg Walk.support (q.take_spec ha)
        have hb_or : b ∈ (q.takeUntil a ha).support ∨ b ∈ (q.dropUntil a ha).support := by
          rw [← hsplit, Walk.support_append, List.mem_append] at hb
          rcases hb with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_of_mem_tail h2)
        rcases hb_or with hbL | hbR
        · let r := (q.takeUntil a ha).dropUntil b hbL
          have hr_path : r.IsPath := (hq.takeUntil ha).dropUntil hbL
          have hr_not : s(b, a) ∉ r.edges := fun hm ↦ hnot_e (by
            rw [Sym2.eq_swap]
            have h1 : s(b, a) ∈ (q.takeUntil a ha).edges :=
              Walk.edges_dropUntil_subset_edges _ hbL hm
            exact Walk.edges_takeUntil_subset_edges q ha h1)
          exact hsubpath_cycle r hr_path he.symm hr_not
        · let r := (q.dropUntil a ha).takeUntil b hbR
          have hr_path : r.IsPath := (hq.dropUntil ha).takeUntil hbR
          have hr_not : s(a, b) ∉ r.edges := fun hm ↦ hnot_e (by
            have h1 : s(a, b) ∈ (q.dropUntil a ha).edges :=
              Walk.edges_takeUntil_subset_edges _ hbR hm
            exact Walk.edges_dropUntil_subset_edges q ha h1)
          exact hsubpath_cycle r hr_path he hr_not
    obtain ⟨v, q, hq, hreach, hq_edges⟩ := hcomp_path
    let Cset : Set W := {x : W | F.Reachable u x}
    by_cases hfull : ∀ x : W, x ∈ Cset
    · have hqH : q.IsHamiltonian := hq.isHamiltonian_of_mem fun x ↦ (hreach x).mp (hfull x)
      refine ⟨u, v, q.mapLe le_top, hqH.mapLe le_top, fun e he ↦ ?_⟩
      simpa using hq_edges e he (fun x _ ↦ hfull x)
    · push Not at hfull
      obtain ⟨w₀, hw₀⟩ := hfull
      let S' : Finset u_v :=
        S.filter (fun x ↦ if hx : x ∈ S then (⟨x, hx⟩ : W) ∉ Cset else False)
      have hS'_sub : S' ⊆ S := Finset.filter_subset _ _
      have hS'_ne : S'.Nonempty := by
        refine ⟨w₀.1, Finset.mem_filter.mpr ⟨w₀.2, ?_⟩⟩
        simp [w₀.2, hw₀]
      have hS'_lt : S'.card < n := by
        rw [← hcard]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS'_sub, fun hEq ↦ ?_⟩)
        have hu_in : u.1 ∈ S' := by rw [hEq]; exact u.2
        have hcond := (Finset.mem_filter.mp hu_in).2
        simp only [u.2, ↓reduceDIte] at hcond
        exact hcond (Reachable.refl u)
      let emb : {x : u_v // x ∈ S'} ↪ W :=
        ⟨fun x ↦ ⟨x.1, hS'_sub x.2⟩, fun a b h ↦ by
          have hv : a.1 = b.1 := congrArg (fun z : W ↦ z.1) h
          exact Subtype.ext hv⟩
      let FR : SimpleGraph {x : u_v // x ∈ S'} := F.comap emb
      have hFR : FR.IsLinearForest := hF.of_embedding ⟨emb, Iff.rfl⟩
      obtain ⟨aR, bR, pR, hpR, hpR_edges⟩ := ih S'.card hS'_lt S' hS'_ne rfl FR hFR
      have hv_in : v ∈ Cset := (hreach v).mpr (Walk.end_mem_support q)
      have haR_not : emb aR ∉ Cset := by
        have hcond := (Finset.mem_filter.mp aR.2).2
        have haS : aR.1 ∈ S := hS'_sub aR.2
        simp only [haS, ↓reduceDIte] at hcond
        exact hcond
      have hne_va : v ≠ emb aR := fun h ↦ haR_not (h ▸ hv_in)
      let pR_W : (⊤ : SimpleGraph W).Walk (emb aR) (emb bR) :=
        pR.map ⟨emb, fun h ↦ emb.injective.ne h⟩
      let pAll : (⊤ : SimpleGraph W).Walk u (emb bR) :=
        (q.mapLe le_top).append (Walk.cons (by simpa using hne_va) pR_W)
      have hpAll_path : pAll.IsPath := by
        have hq_top : (q.mapLe le_top).IsPath := hq.mapLe le_top
        have hpR_top : pR_W.IsPath := hpR.isPath.map emb.injective
        have hdisj : ∀ x ∈ (q.mapLe le_top).support, x ∉ pR_W.support := by
          intro x hx hxp
          have hxC : x ∈ Cset := (hreach x).mpr (by simpa using hx)
          rw [Walk.support_map] at hxp
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp hxp
          have hycond := (Finset.mem_filter.mp y.2).2
          have hyS : y.1 ∈ S := hS'_sub y.2
          simp only [hyS, ↓reduceDIte] at hycond
          exact hycond hxC
        rw [Walk.isPath_def]
        have hsupp : pAll.support = (q.mapLe le_top).support ++ pR_W.support := by
          simp [pAll, Walk.support_append, Walk.support_cons]
        rw [hsupp, List.nodup_append]
        exact ⟨hq_top.support_nodup, hpR_top.support_nodup, fun x hx y hy hxy ↦
          hdisj x hx (hxy ▸ hy)⟩
      have hpAll_H : pAll.IsHamiltonian := by
        refine hpAll_path.isHamiltonian_of_mem fun x ↦ ?_
        have hsupp : pAll.support = (q.mapLe le_top).support ++ pR_W.support := by
          simp [pAll, Walk.support_append, Walk.support_cons]
        rw [hsupp, List.mem_append]
        by_cases hx : x ∈ Cset
        · exact Or.inl (by simpa using (hreach x).mp hx)
        · right
          rw [Walk.support_map]
          have hxS' : x.1 ∈ S' := Finset.mem_filter.mpr ⟨x.2, by simp [x.2, hx]⟩
          exact List.mem_map.mpr ⟨⟨x.1, hxS'⟩, hpR.mem_support ⟨x.1, hxS'⟩, rfl⟩
      refine ⟨u, emb bR, pAll, hpAll_H, fun e he ↦ ?_⟩
      induction e using Sym2.ind with | h x y =>
        have hxy : F.Adj x y := he
        have hedges : pAll.edges = (q.mapLe le_top).edges ++ s(v, emb aR) :: pR_W.edges := by
          simp [pAll, Walk.edges_append, Walk.edges_cons]
        rw [hedges, List.mem_append]
        by_cases hx : x ∈ Cset
        · left
          have hy : y ∈ Cset := hx.trans hxy.reachable
          have hmem_q : s(x, y) ∈ q.edges := hq_edges s(x, y) he (fun z hz ↦ by
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption)
          simpa using hmem_q
        · right
          have hy : y ∉ Cset := fun hy ↦ hx (hy.trans hxy.symm.reachable)
          have hxS' : x.1 ∈ S' := Finset.mem_filter.mpr ⟨x.2, by simp [x.2, hx]⟩
          have hyS' : y.1 ∈ S' := Finset.mem_filter.mpr ⟨y.2, by simp [y.2, hy]⟩
          have heFR : s((⟨x.1, hxS'⟩ : {z : u_v // z ∈ S'}),
              (⟨y.1, hyS'⟩ : {z : u_v // z ∈ S'})) ∈ FR.edgeSet := hxy
          have hmem_pR := hpR_edges _ heFR
          refine List.mem_cons_of_mem _ ?_
          rw [Walk.edges_map]
          exact List.mem_map.mpr ⟨s(⟨x.1, hxS'⟩, ⟨y.1, hyS'⟩), hmem_pR, rfl⟩

/-- Every finite linear forest `F` on `V` admits a Hamiltonian path in `⊤` containing all edges of
`F`. -/
theorem exists_hamiltonianPath_top_sup_linearForest [Finite V] [DecidableEq V] [Nonempty V]
    {F : SimpleGraph V} (hF : F.IsLinearForest) :
    ∃ (u v : V) (p : (⊤ : SimpleGraph V).Walk u v),
      p.IsHamiltonian ∧ ∀ e ∈ F.edgeSet, e ∈ p.edges := by
  have : Fintype V := Fintype.ofFinite V
  let eEquiv : {x : V // x ∈ (Finset.univ : Finset V)} ≃ V :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let F' : SimpleGraph {x : V // x ∈ (Finset.univ : Finset V)} := F.comap eEquiv
  have hF' : F'.IsLinearForest := hF.of_embedding ⟨eEquiv, Iff.rfl⟩
  obtain ⟨u, v, p, hp, hcover⟩ := exists_hamiltonianPath_top_sup_linearForest_aux
    (Finset.univ : Finset V).card Finset.univ Finset.univ_nonempty rfl F' hF'
  let pV : (⊤ : SimpleGraph V).Walk (eEquiv u) (eEquiv v) :=
    p.map ⟨eEquiv, fun h ↦ eEquiv.injective.ne h⟩
  refine ⟨eEquiv u, eEquiv v, pV, hp.map eEquiv.bijective, fun e he ↦ ?_⟩
  induction e using Sym2.ind with | h a b =>
    have he' : s((⟨a, Finset.mem_univ a⟩ : {x : V // x ∈ (Finset.univ : Finset V)}),
        (⟨b, Finset.mem_univ b⟩ : {x : V // x ∈ (Finset.univ : Finset V)})) ∈ F'.edgeSet := he
    have hmem := hcover _ he'
    rw [Walk.edges_map]
    exact List.mem_map.mpr ⟨_, hmem, rfl⟩

/-- Every spanning linear forest `F ≤ G` yields the upper bound
`δ_H(G) ≤ |V| - 1 - |E(F)|` (for nonempty finite `V`). -/
theorem hamiltonianPathCompleteNumber_le_card_sub_one_sub_linearForest [Fintype V] [DecidableEq V]
    [Nonempty V] {G F : SimpleGraph V} (hFG : F ≤ G) (hF : F.IsLinearForest) :
    hamiltonianPathCompleteNumber G ≤ Fintype.card V - 1 - F.edgeSet.ncard := by
  classical
  obtain ⟨u, v, p, hp, hcover⟩ := exists_hamiltonianPath_top_sup_linearForest hF
  have hbound := hamiltonianPathCompleteNumber_le_of_hamiltonianPath_top (G := G) p hp
  have hlen : p.edges.length = Fintype.card V - 1 := by
    rw [Walk.length_edges, hp.length_eq]
  have hpart := list_length_filter_add_not p.edges (fun e ↦ decide (e ∈ G.edgeSet))
  have hnot_eq : p.edges.filter (fun e ↦ !decide (e ∈ G.edgeSet)) =
      p.edges.filter (fun e ↦ decide (e ∉ G.edgeSet)) := by
    apply List.filter_congr; intro e _; simp
  rw [hnot_eq, hlen] at hpart
  have hsub : F.edgeSet ⊆ (p.edges.filter (fun e ↦ decide (e ∈ G.edgeSet))).toFinset := by
    intro e he
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨hcover e he, edgeSet_mono hFG he⟩
  have hF_le : F.edgeSet.ncard ≤ (p.edges.filter (fun e ↦ decide (e ∈ G.edgeSet))).length := by
    calc F.edgeSet.ncard
        ≤ ((p.edges.filter (fun e ↦ decide (e ∈ G.edgeSet))).toFinset : Set (Sym2 V)).ncard :=
          Set.ncard_le_ncard hsub
      _ = (p.edges.filter (fun e ↦ decide (e ∈ G.edgeSet))).toFinset.card :=
          Set.ncard_coe_finset _
      _ ≤ (p.edges.filter (fun e ↦ decide (e ∈ G.edgeSet))).length :=
          List.toFinset_card_le _
  omega

/-- **Exact Linear-Forest Duality**: for any non-Hamiltonian finite simple graph `G` with
`3 ≤ Fintype.card V`,
$$\lambda_H(G) = |V(G)| - \max \{ |E(F)| \mid F \le G,\; F \text{ linear forest} \}.$$ -/
theorem hamiltonianCompleteNumber_eq_card_sub_maxLinearForestEdges [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) (hnotH : ¬ G.IsHamiltonian) :
    hamiltonianCompleteNumber G = Fintype.card V - maxLinearForestEdges G := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hge := card_sub_maxLinearForestEdges_le_hamiltonianCompleteNumber hcard hnotH
  obtain ⟨F, hFG, hF, hFcard⟩ := exists_linearForest_eq_maxLinearForestEdges G
  have hdelta_le := hamiltonianPathCompleteNumber_le_card_sub_one_sub_linearForest hFG hF
  have hrel := hamiltonianCompleteNumber_eq_path_add_one hcard hnotH
  have hF_le : F.edgeSet.ncard ≤ Fintype.card V - 1 := by
    obtain ⟨u, v, p, hp, hcover⟩ := exists_hamiltonianPath_top_sup_linearForest hF
    have hsub : F.edgeSet ⊆ (p.edges.toFinset : Set (Sym2 V)) := fun e he ↦
      Finset.mem_coe.mpr (List.mem_toFinset.mpr (hcover e he))
    have hle1 : F.edgeSet.ncard ≤ p.edges.length :=
      (Set.ncard_le_ncard hsub).trans ((Set.ncard_coe_finset _).le.trans (List.toFinset_card_le _))
    rw [Walk.length_edges, hp.length_eq] at hle1
    exact hle1
  omega

/-- Linear-forest formula for $\delta_H(G)$ on any non-Hamiltonian graph with `3 ≤ |V|`. -/
theorem hamiltonianPathCompleteNumber_eq_card_sub_one_sub_maxLinearForestEdges [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) (hnotH : ¬ G.IsHamiltonian) :
    hamiltonianPathCompleteNumber G = Fintype.card V - 1 - maxLinearForestEdges G := by
  have h1 := hamiltonianCompleteNumber_eq_card_sub_maxLinearForestEdges hcard hnotH
  have h2 := hamiltonianPathCompleteNumber_eq_sub_one hcard hnotH
  omega

/-- Every acyclic finite graph on at least `3` vertices is non-Hamiltonian. -/
theorem not_isHamiltonian_of_isAcyclic [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (hcard : 3 ≤ Fintype.card V) : ¬ G.IsHamiltonian := by
  intro hH
  obtain ⟨a, c, hc⟩ := hH (by omega)
  exact hG c hc.isCycle

end Papers.arxiv_2209_04204
