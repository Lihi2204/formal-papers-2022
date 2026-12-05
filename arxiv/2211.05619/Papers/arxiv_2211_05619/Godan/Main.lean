module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Wang, Zuozheng Zhang, Yuanqiu Huang,
   "The generalized 3-connectivity of burnt pancake graphs and godan graphs", arXiv:2211.05619
   (arXiv:2211.05619v1), https://arxiv.org/abs/2211.05619. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05619.Godan.AlternatingConnectivity
public import Papers.arxiv_2211_05619.TreeGlue

/-!
# Generalized $3$-Connectivity of Alternating Group Networks and Godan Graphs

This module formalizes the remaining cited property from `\label{lemANn}` (part (3)) and the main
result of Section 4 (`\label{thmEAn}`) of Wang–Zhang–Huang (`arXiv:2211.05619`):

- `anClosedNeighborhood_outCluster_surjective`: for $n \ge 3$, every vertex $y$ in cluster $k$ of
  $AN_{n+1}$ either has its out-neighbor in a prescribed cluster $c \ne k$ or is adjacent inside
  cluster $k$ to a vertex whose out-neighbor lies in cluster $c$;
- `genConnectivity_three_alternatingGroupNet`: $\kappa_3(AN_n) = n - 2$ for $n \ge 3$
  (`\label{lemANn}` part (3));
- `genConnectivity_three_godanGraph`: $\kappa_3(EA_n) = n - 1$ for $n \ge 3$ (`\label{thmEAn}`).

All declarations live in `Papers.«arxiv-2211.05619»` and are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2211_05619

open Equiv SimpleGraph Finset

/-! ## Combinatorial, Walk, and Vertex-Deletion Helpers -/

private lemma injective_snoc {α : Type*} {r : ℕ} {f : Fin r → α} {x : α}
    (hf : Function.Injective f) (hx : ∀ i, f i ≠ x) :
    Function.Injective (Fin.snoc (α := fun _ ↦ α) f x) := by
  intro i j
  refine i.lastCases ?_ (fun i₀ ↦ ?_) <;> refine j.lastCases ?_ (fun j₀ ↦ ?_) <;> intro hij
  · rfl
  · rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
    exact absurd hij.symm (hx j₀)
  · rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
    exact absurd hij (hx i₀)
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
    exact congrArg Fin.castSucc (hf hij)

private lemma injective_cons {α : Type*} {r : ℕ} {x : α} {f : Fin r → α}
    (hf : Function.Injective f) (hx : ∀ i, x ≠ f i) :
    Function.Injective (Fin.cons (α := fun _ ↦ α) x f) := by
  intro i j
  refine Fin.cases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.cases ?_ (fun j₀ ↦ ?_) j <;> intro hij
  · rfl
  · rw [Fin.cons_zero, Fin.cons_succ] at hij
    exact absurd hij (hx j₀)
  · rw [Fin.cons_succ, Fin.cons_zero] at hij
    exact absurd hij.symm (hx i₀)
  · rw [Fin.cons_succ, Fin.cons_succ] at hij
    exact congrArg Fin.succ (hf hij)

private lemma support_append_cons {V : Type*} {G : SimpleGraph V} {x u v y : V}
    (p : G.Walk x u) (hadj : G.Adj u v) (q : G.Walk v y) :
    (p.append (Walk.cons hadj q)).support = p.support ++ q.support := by
  rw [Walk.support_append, Walk.support_cons, List.tail_cons]

private lemma isPath_append_cons_of_disjoint {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hAB : Disjoint A B) {x u v y : V} {p : G.Walk x u} {q : G.Walk v y} (hadj : G.Adj u v)
    (hp : p.IsPath) (hq : q.IsPath)
    (hpA : ∀ w ∈ p.support, w ∈ A) (hqB : ∀ w ∈ q.support, w ∈ B) :
    (p.append (Walk.cons hadj q)).IsPath := by
  rw [Walk.isPath_def, support_append_cons]
  refine List.nodup_append.mpr ⟨hp.support_nodup, hq.support_nodup, ?_⟩
  rintro w hwp _ hwq rfl
  exact hAB.notMem_of_mem_left (hpA w hwp) (hqB w hwq)

private lemma isVertexConnected_induce_sdiff_singleton {V : Type*} [Finite V] {G : SimpleGraph V}
    {A : Set V} (v₀ : V) {k : ℕ} (hA : (G.induce A).IsVertexConnected (k + 1)) :
    (G.induce (A \ {v₀})).IsVertexConnected k := by
  by_cases hv₀ : v₀ ∈ A
  · cases nonempty_fintype V
    classical
    let w₀ : A := ⟨v₀, hv₀⟩
    let H : SimpleGraph A := G.induce A
    have hcardW : k + 1 ≤ ENat.card ↥({w₀}ᶜ : Set A) := by
      have hcardA : (k + 1) + 1 ≤ Fintype.card A := by
        simpa [Nat.card_eq_fintype_card] using hA.add_one_le_natCard
      have hfilter : #(Finset.univ.filter (fun x : A ↦ x ∈ ({w₀}ᶜ : Set A))) =
          Fintype.card A - 1 := by
        have heq : Finset.univ.filter (fun x : A ↦ x ∈ ({w₀}ᶜ : Set A)) =
            Finset.univ.erase w₀ := by ext x; simp
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ]
      rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, Fintype.card_subtype, hfilter]
      exact_mod_cast (show k + 1 ≤ Fintype.card A - 1 by omega)
    have hHcompl : (H.induce ({w₀}ᶜ : Set A)).IsVertexConnected k := by
      rw [SimpleGraph.isVertexConnected_def]
      refine ⟨hcardW, fun u v ↦ SimpleGraph.isVertexReachable_iff_exists_walk.mpr ?_⟩
      intro s hs hu hv
      let s' : Set A := insert w₀ (Subtype.val '' s)
      have hs' : s'.encard < ((k + 1 : ℕ) : ℕ∞) := by
        have h1 : s'.encard ≤ (Subtype.val '' s).encard + 1 := Set.encard_insert_le _ _
        have h2 : (Subtype.val '' s).encard = s.encard := Subtype.val_injective.encard_image s
        rw [h2] at h1
        have hlt : s.encard + 1 < (k : ℕ∞) + 1 := by
          rcases ENat.ne_top_iff_exists.mp (ne_top_of_lt hs) with ⟨m, hm⟩
          rw [← hm] at hs ⊢
          have hm_lt : m < k := Nat.cast_lt.mp hs
          exact_mod_cast Nat.add_lt_add_right hm_lt 1
        exact h1.trans_lt (by simpa using hlt)
      have hu' : u.1 ∉ s' := by
        rintro (h | ⟨z, hz, hzu⟩)
        · exact u.2 h
        · exact hu (Subtype.ext hzu.symm ▸ hz)
      have hv' : v.1 ∉ s' := by
        rintro (h | ⟨z, hz, hzv⟩)
        · exact v.2 h
        · exact hv (Subtype.ext hzv.symm ▸ hz)
      obtain ⟨p, hp⟩ := SimpleGraph.isVertexReachable_iff_exists_walk.mp
        (hA.isVertexReachable u.1 v.1) hs' hu' hv'
      have hp_compl : ∀ x ∈ p.support, x ∈ ({w₀}ᶜ : Set A) := fun x hx hxw ↦
        hp x hx (Set.mem_insert_iff.mpr (Or.inl hxw))
      refine ⟨p.induce ({w₀}ᶜ : Set A) hp_compl, fun z hz hzs ↦ ?_⟩
      rw [Walk.support_induce, List.mem_attachWith] at hz
      exact hp z.1 hz (Set.mem_insert_of_mem w₀ ⟨z, hzs, rfl⟩)
    let e : H.induce ({w₀}ᶜ : Set A) ≃g G.induce (A \ {v₀}) :=
      { toFun := fun u ↦ ⟨u.1.1, u.1.2, fun h ↦
          u.2 (Subtype.ext (Set.mem_singleton_iff.mp h))⟩
        invFun := fun u ↦ ⟨⟨u.1, u.2.1⟩, fun h ↦
          u.2.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val h))⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact e.isVertexConnected_iff.mpr hHcompl
  · have hEq : A \ {v₀} = A := by
      ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
      rintro hx rfl; exact hv₀ hx
    rw [hEq]
    exact hA.anti (Nat.cast_le.mpr (Nat.le_succ k))

/-! ## Unified Three-Cluster Plus Single-Path Subtree Gluing -/

private lemma exists_trees_of_three_clusters_plus_path {V : Type*} {G : SimpleGraph V}
    {C₁ C₂ C₃ : Set V} (hC₁₂ : Disjoint C₁ C₂) (hC₁₃ : Disjoint C₁ C₃) (hC₂₃ : Disjoint C₂ C₃)
    {r : ℕ} {D : Fin r → Set V} (hDdisj : Pairwise fun i j ↦ Disjoint (D i) (D j))
    (hC₁D : ∀ i, Disjoint C₁ (D i)) (hC₂D : ∀ i, Disjoint C₂ (D i))
    (hC₃D : ∀ i, Disjoint C₃ (D i)) (hDconn : ∀ i, (G.induce (D i)).Connected)
    {x y z : V} (hx : x ∈ C₁) (hy : y ∈ C₂) (hz : z ∈ C₃)
    {u v w a b c : Fin r → V} (ha : ∀ i, a i ∈ D i) (hb : ∀ i, b i ∈ D i) (hc : ∀ i, c i ∈ D i)
    (hadj₁ : ∀ i, G.Adj (u i) (a i)) (hadj₂ : ∀ i, G.Adj (v i) (b i))
    (hadj₃ : ∀ i, G.Adj (w i) (c i))
    {P : ∀ i : Fin r, G.Walk x (u i)} {Q : ∀ i : Fin r, G.Walk y (v i)}
    {L : ∀ i : Fin r, G.Walk z (w i)}
    (hPpath : ∀ i, (P i).IsPath) (hQpath : ∀ i, (Q i).IsPath) (hLpath : ∀ i, (L i).IsPath)
    (hPC : ∀ i, ∀ q ∈ (P i).support, q ∈ C₁) (hQC : ∀ i, ∀ q ∈ (Q i).support, q ∈ C₂)
    (hLC : ∀ i, ∀ q ∈ (L i).support, q ∈ C₃)
    (hPdisj : Pairwise fun i j ↦ ∀ q ∈ (P i).support, q ∈ (P j).support → q = x)
    (hQdisj : Pairwise fun i j ↦ ∀ q ∈ (Q i).support, q ∈ (Q j).support → q = y)
    (hLdisj : Pairwise fun i j ↦ ∀ q ∈ (L i).support, q ∈ (L j).support → q = z)
    {u_last a' y_exit b' : V} (hadj₁₂ : G.Adj u_last a') (hadj₂₃ : G.Adj y_exit b')
    {P_last : G.Walk x u_last} {R_last : G.Walk a' y_exit} {L_last : G.Walk z b'}
    (hP_last_path : P_last.IsPath) (hR_last_path : R_last.IsPath) (hL_last_path : L_last.IsPath)
    (hP_last_C : ∀ q ∈ P_last.support, q ∈ C₁) (hR_last_C : ∀ q ∈ R_last.support, q ∈ C₂)
    (hL_last_C : ∀ q ∈ L_last.support, q ∈ C₃) (hy_mem_R : y ∈ R_last.support)
    (hP_last_disj : ∀ i, ∀ q ∈ (P i).support, q ∈ P_last.support → q = x)
    (hR_last_disj : ∀ i, ∀ q ∈ (Q i).support, q ∈ R_last.support → q = y)
    (hL_last_disj : ∀ i, ∀ q ∈ (L i).support, q ∈ L_last.support → q = z) :
    ∃ T : Fin (r + 1) → G.Subgraph, G.InternallyEdgeDisjointTrees {x, y, z} T := by
  choose T₀ hT₀_sub habc_mem hT₀D using fun i ↦
    exists_isSubtree_in_set (hDconn i) (show ({a i, b i, c i} : Set V) ⊆ D i by
      intro q hq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl; exacts [ha i, hb i, hc i])
  choose Text hText_sub hText_verts hText_edges using fun i ↦
    attach_three_paths_isSubtree (hT₀_sub i) (hT₀D i)
      (hC₁D i).symm (hC₂D i).symm (hC₃D i).symm hC₁₂ hC₁₃ hC₂₃
      (hPpath i) (hQpath i) (hLpath i) (hPC i) (hQC i) (hLC i)
      (habc_mem i (by simp)) (habc_mem i (by simp)) (habc_mem i (by simp))
      (hadj₁ i) (hadj₂ i) (hadj₃ i)
  let W₁₂ : G.Walk x y_exit := P_last.append (Walk.cons hadj₁₂ R_last)
  have hW₁₂_supp : W₁₂.support = P_last.support ++ R_last.support :=
    support_append_cons P_last hadj₁₂ R_last
  have hW₁₂_path : W₁₂.IsPath :=
    isPath_append_cons_of_disjoint hC₁₂ hadj₁₂ hP_last_path hR_last_path hP_last_C hR_last_C
  have hW₁₂_C : ∀ q ∈ W₁₂.support, q ∈ C₁ ∪ C₂ := fun q hq ↦ by
    rw [hW₁₂_supp, List.mem_append] at hq
    exact hq.imp (hP_last_C q) (hR_last_C q)
  let W_last : G.Walk x z := W₁₂.append (Walk.cons hadj₂₃ L_last.reverse)
  have hW_last_supp :
      W_last.support = P_last.support ++ R_last.support ++ L_last.reverse.support := by
    rw [support_append_cons W₁₂ hadj₂₃ L_last.reverse, hW₁₂_supp]
  have hW_last_path : W_last.IsPath :=
    isPath_append_cons_of_disjoint (hC₁₃.sup_left hC₂₃) hadj₂₃ hW₁₂_path hL_last_path.reverse
      hW₁₂_C (fun q hq ↦ hL_last_C q (by simpa using hq))
  let Tlast : G.Subgraph := W_last.toSubgraph
  have hTlast_sub : Tlast.IsSubtree := hW_last_path.isSubtree_toSubgraph
  have hTlast_S : ({x, y, z} : Set V) ⊆ Tlast.verts := by
    intro q hq
    rw [Walk.mem_verts_toSubgraph, hW_last_supp, List.mem_append, List.mem_append]
    rcases hq with rfl | rfl | rfl
    · exact Or.inl (Or.inl P_last.start_mem_support)
    · exact Or.inl (Or.inr hy_mem_R)
    · exact Or.inr (by simp)
  have hText_S : ∀ i, ({x, y, z} : Set V) ⊆ (Text i).verts := fun i q hq ↦ by
    rw [hText_verts i]
    rcases hq with rfl | rfl | rfl
    exacts [Or.inl (Or.inl (Or.inr (P i).start_mem_support)),
      Or.inl (Or.inr (Q i).start_mem_support), Or.inr (L i).start_mem_support]
  have hnot_Di_S : ∀ i {q : V}, q ∈ ({x, y, z} : Set V) → q ∉ D i := fun i {q} hq hqD ↦ by
    rcases hq with rfl | rfl | rfl
    exacts [(hC₁D i).notMem_of_mem_left hx hqD, (hC₂D i).notMem_of_mem_left hy hqD,
      (hC₃D i).notMem_of_mem_left hz hqD]
  have hno_edge_in_S : ∀ i {p q : V}, s(p, q) ∈ (Text i).edgeSet →
      p ∈ ({x, y, z} : Set V) → q ∈ ({x, y, z} : Set V) → False := by
    intro i p q he hpS hqS
    have hpq_ne : p ≠ q := ((Text i).adj_sub (Subgraph.mem_edgeSet.mp he)).ne
    have hmemC₁ : ∀ {w : V}, w ∈ ({x, y, z} : Set V) → w ∈ C₁ → w = x := by
      rintro w (rfl | rfl | rfl) hw
      exacts [rfl, absurd hw (hC₁₂.notMem_of_mem_right hy),
        absurd hw (hC₁₃.notMem_of_mem_right hz)]
    have hmemC₂ : ∀ {w : V}, w ∈ ({x, y, z} : Set V) → w ∈ C₂ → w = y := by
      rintro w (rfl | rfl | rfl) hw
      exacts [absurd hw (hC₁₂.notMem_of_mem_left hx), rfl,
        absurd hw (hC₂₃.notMem_of_mem_right hz)]
    have hmemC₃ : ∀ {w : V}, w ∈ ({x, y, z} : Set V) → w ∈ C₃ → w = z := by
      rintro w (rfl | rfl | rfl) hw
      exacts [absurd hw (hC₁₃.notMem_of_mem_left hx),
        absurd hw (hC₂₃.notMem_of_mem_left hy), rfl]
    have hcross : ∀ {x₀ d₀ : V}, d₀ ∈ D i → s(p, q) = s(x₀, d₀) → False := fun hd₀ heq ↦
      (Sym2.eq_iff.mp heq).elim (fun ⟨_, hqd⟩ ↦ hnot_Di_S i hqS (hqd ▸ hd₀))
        (fun ⟨hpd, _⟩ ↦ hnot_Di_S i hpS (hpd ▸ hd₀))
    rcases hText_edges i s(p, q) he with he₀ | heP | heQ | heL | he₁ | he₂ | he₃
    · exact hnot_Di_S i hpS (hT₀D i ((T₀ i).edge_vert (Subgraph.mem_edgeSet.mp he₀)))
    · exact hpq_ne ((hmemC₁ hpS (hPC i p ((P i).fst_mem_support_of_mem_edges heP))).trans
        (hmemC₁ hqS (hPC i q ((P i).snd_mem_support_of_mem_edges heP))).symm)
    · exact hpq_ne ((hmemC₂ hpS (hQC i p ((Q i).fst_mem_support_of_mem_edges heQ))).trans
        (hmemC₂ hqS (hQC i q ((Q i).snd_mem_support_of_mem_edges heQ))).symm)
    · exact hpq_ne ((hmemC₃ hpS (hLC i p ((L i).fst_mem_support_of_mem_edges heL))).trans
        (hmemC₃ hqS (hLC i q ((L i).snd_mem_support_of_mem_edges heL))).symm)
    · exact hcross (ha i) he₁
    · exact hcross (hb i) he₂
    · exact hcross (hc i) he₃
  have hinter_ext : Pairwise fun i j ↦ (Text i).verts ∩ (Text j).verts = {x, y, z} := by
    intro i j hij; ext q
    refine ⟨fun ⟨hqi, hqj⟩ ↦ ?_, fun hq ↦ ⟨hText_S i hq, hText_S j hq⟩⟩
    have hnot_Di : ∀ {k l : Fin r}, k ≠ l → q ∈ D k → q ∉ (Text l).verts := by
      intro k l hkl hqDk hqTl; rw [hText_verts l] at hqTl
      rcases hqTl with ((hq₀ | hqP) | hqQ) | hqL
      exacts [(hDdisj hkl).notMem_of_mem_left hqDk (hT₀D l hq₀),
        (hC₁D k).notMem_of_mem_left (hPC l q hqP) hqDk,
        (hC₂D k).notMem_of_mem_left (hQC l q hqQ) hqDk,
        (hC₃D k).notMem_of_mem_left (hLC l q hqL) hqDk]
    have hv_red : ∀ {k l : Fin r}, k ≠ l → q ∈ (Text k).verts → q ∈ (Text l).verts →
        (q ∈ C₁ ∧ q ∈ (P k).support) ∨ (q ∈ C₂ ∧ q ∈ (Q k).support) ∨
          (q ∈ C₃ ∧ q ∈ (L k).support) := fun {k _} hkl hqk hql ↦ by
      rw [hText_verts k] at hqk; rcases hqk with ((hq₀ | hqP) | hqQ) | hqL
      exacts [absurd hql (hnot_Di hkl (hT₀D k hq₀)), Or.inl ⟨hPC k q hqP, hqP⟩,
        Or.inr (Or.inl ⟨hQC k q hqQ, hqQ⟩), Or.inr (Or.inr ⟨hLC k q hqL, hqL⟩)]
    rcases hv_red hij hqi hqj with ⟨hqC₁, hqPi⟩ | ⟨hqC₂, hqQi⟩ | ⟨hqC₃, hqLi⟩ <;>
      rcases hv_red hij.symm hqj hqi with ⟨hqC₁', hqPj⟩ | ⟨hqC₂', hqQj⟩ | ⟨hqC₃', hqLj⟩
    exacts [by simp [hPdisj hij q hqPi hqPj], absurd hqC₂' (hC₁₂.notMem_of_mem_left hqC₁),
      absurd hqC₃' (hC₁₃.notMem_of_mem_left hqC₁), absurd hqC₂ (hC₁₂.notMem_of_mem_left hqC₁'),
      by simp [hQdisj hij q hqQi hqQj], absurd hqC₃' (hC₂₃.notMem_of_mem_left hqC₂),
      absurd hqC₃ (hC₁₃.notMem_of_mem_left hqC₁'), absurd hqC₃ (hC₂₃.notMem_of_mem_left hqC₂'),
      by simp [hLdisj hij q hqLi hqLj]]
  have hinter_last : ∀ i : Fin r, (Text i).verts ∩ Tlast.verts = {x, y, z} := by
    intro i; ext q
    refine ⟨fun ⟨hqi, hql⟩ ↦ ?_, fun hq ↦ ⟨hText_S i hq, hTlast_S hq⟩⟩
    rw [hText_verts i] at hqi
    rw [Walk.mem_verts_toSubgraph, hW_last_supp, List.mem_append, List.mem_append,
      Walk.support_reverse, List.mem_reverse] at hql
    rcases hql with (hqPl | hqRl) | hqLl
    · have hqC₁ : q ∈ C₁ := hP_last_C q hqPl
      rcases hqi with ((hq₀ | hqPi) | hqQi) | hqLi
      exacts [absurd (hT₀D i hq₀) ((hC₁D i).notMem_of_mem_left hqC₁),
        by simp [hP_last_disj i q hqPi hqPl],
        absurd (hQC i q hqQi) (hC₁₂.notMem_of_mem_left hqC₁),
        absurd (hLC i q hqLi) (hC₁₃.notMem_of_mem_left hqC₁)]
    · have hqC₂ : q ∈ C₂ := hR_last_C q hqRl
      rcases hqi with ((hq₀ | hqPi) | hqQi) | hqLi
      exacts [absurd (hT₀D i hq₀) ((hC₂D i).notMem_of_mem_left hqC₂),
        absurd (hPC i q hqPi) (hC₁₂.notMem_of_mem_right hqC₂),
        by simp [hR_last_disj i q hqQi hqRl],
        absurd (hLC i q hqLi) (hC₂₃.notMem_of_mem_left hqC₂)]
    · have hqC₃ : q ∈ C₃ := hL_last_C q hqLl
      rcases hqi with ((hq₀ | hqPi) | hqQi) | hqLi
      exacts [absurd (hT₀D i hq₀) ((hC₃D i).notMem_of_mem_left hqC₃),
        absurd (hPC i q hqPi) (hC₁₃.notMem_of_mem_right hqC₃),
        absurd (hQC i q hqQi) (hC₂₃.notMem_of_mem_right hqC₃),
        by simp [hL_last_disj i q hqLi hqLl]]
  have hdisj_of_inter : ∀ i (K : G.Subgraph), (Text i).verts ∩ K.verts = {x, y, z} →
      Disjoint (Text i).edgeSet K.edgeSet := by
    intro i K hinter
    rw [Set.disjoint_left]
    intro e hei heK
    induction e using Sym2.ind with
    | _ p q =>
      have hp_i : p ∈ (Text i).verts := (Text i).edge_vert (Subgraph.mem_edgeSet.mp hei)
      have hq_i : q ∈ (Text i).verts := (Text i).edge_vert (Subgraph.mem_edgeSet.mp hei).symm
      have hp_K : p ∈ K.verts := K.edge_vert (Subgraph.mem_edgeSet.mp heK)
      have hq_K : q ∈ K.verts := K.edge_vert (Subgraph.mem_edgeSet.mp heK).symm
      have hpS : p ∈ ({x, y, z} : Set V) := hinter ▸ ⟨hp_i, hp_K⟩
      have hqS : q ∈ ({x, y, z} : Set V) := hinter ▸ ⟨hq_i, hq_K⟩
      exact hno_edge_in_S i hei hpS hqS
  let T : Fin (r + 1) → G.Subgraph := Fin.snoc Text Tlast
  refine ⟨T,
    fun i ↦ i.lastCases (by simpa [T] using hTlast_sub) (fun j ↦ by simpa [T] using hText_sub j),
    fun i ↦ i.lastCases (by simpa [T] using hTlast_S) (fun j ↦ by simpa [T] using hText_S j),
    ?_, ?_⟩
  · intro i j
    refine i.lastCases ?_ (fun i₀ ↦ ?_) <;> refine j.lastCases ?_ (fun j₀ ↦ ?_) <;> intro hij
    · exact absurd rfl hij
    · dsimp only [T]; rw [Fin.snoc_last, Fin.snoc_castSucc, Set.inter_comm]
      exact hinter_last j₀
    · dsimp only [T]; rw [Fin.snoc_castSucc, Fin.snoc_last]
      exact hinter_last i₀
    · dsimp only [T]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hinter_ext (fun h ↦ hij (congrArg Fin.castSucc h))
  · intro i j
    refine i.lastCases ?_ (fun i₀ ↦ ?_) <;> refine j.lastCases ?_ (fun j₀ ↦ ?_) <;> intro hij
    · exact absurd rfl hij
    · dsimp only [T]; rw [Fin.snoc_last, Fin.snoc_castSucc]
      exact (hdisj_of_inter j₀ Tlast (hinter_last j₀)).symm
    · dsimp only [T]; rw [Fin.snoc_castSucc, Fin.snoc_last]
      exact hdisj_of_inter i₀ Tlast (hinter_last i₀)
    · dsimp only [T]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hdisj_of_inter i₀ (Text j₀) (hinter_ext (fun h ↦ hij (congrArg Fin.castSucc h)))

/-! ## Closed-Neighborhood Out-Cluster Surjectivity in `AN_{n+1}` -/

/-- For `3 ≤ n`, every vertex `y` in cluster `k` of `AN_{n+1}` and every distinct cluster `c ≠ k`
satisfy either `anOutNeighbor hn y ∈ anClusterVerts n c` or `y` has an intra-cluster neighbor `y₁`
with `anOutNeighbor hn y₁ ∈ anClusterVerts n c`. -/
theorem anClosedNeighborhood_outCluster_surjective {n : ℕ} (hn : 3 ≤ n) {k c : Fin (n + 1)}
    {y : alternatingGroup (Fin (n + 1))} (hy : y ∈ anClusterVerts n k) (hck : c ≠ k) :
    anOutNeighbor hn y ∈ anClusterVerts n c ∨
      ∃ y₁ ∈ anClusterVerts n k,
        (alternatingGroupNet (n + 1)).Adj y y₁ ∧ anOutNeighbor hn y₁ ∈ anClusterVerts n c := by
  let j : Fin (n + 1) := y.1⁻¹ c
  have hyj : y.1 j = c := by change (y.1 * y.1⁻¹) c = c; simp
  have hy_last : y.1 (Fin.last n) = k := (mem_anClusterVerts_iff k y).mp hy
  have hj_ne_last : j ≠ Fin.last n :=
    fun h ↦ hck (hyj.symm.trans ((congrArg y.1 h).trans hy_last))
  by_cases hj2 : j.val = 2
  · left
    have hj_eq : j = ⟨2, by omega⟩ := Fin.ext hj2
    rw [mem_anClusterVerts_iff, anOutNeighbor_apply_last, ← hj_eq, hyj]
  · right
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      let s : alternatingGroup (Fin (n + 1)) := anGenCycle012 (by omega)
      refine ⟨y * s, ?_, ?_, ?_⟩
      · rw [mem_anClusterVerts_iff, Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_anGenCycle012,
          genCycle012_apply_of_three_le (by omega) (by simp; omega), hy_last]
      · rw [alternatingGroupNet_adj_iff_mul_right]
        exact ⟨s, (mem_anGenSet_iff_of_le (by omega) s).mpr
          ((mem_anGenFinset_iff (by omega) s).mpr (Or.inl rfl)), rfl⟩
      · rw [mem_anClusterVerts_iff, anOutNeighbor_apply_last, Subgroup.coe_mul,
          Equiv.Perm.mul_apply, coe_anGenCycle012, genCycle012_apply_two, ← hj_eq, hyj]
    · by_cases hj1 : j.val = 1
      · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
        let s : alternatingGroup (Fin (n + 1)) := anGenCycle021 (by omega)
        refine ⟨y * s, ?_, ?_, ?_⟩
        · rw [mem_anClusterVerts_iff, Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_anGenCycle021,
            genCycle021_apply_of_three_le (by omega) (by simp; omega), hy_last]
        · rw [alternatingGroupNet_adj_iff_mul_right]
          exact ⟨s, (mem_anGenSet_iff_of_le (by omega) s).mpr
            ((mem_anGenFinset_iff (by omega) s).mpr (Or.inr (Or.inl rfl))), rfl⟩
        · rw [mem_anClusterVerts_iff, anOutNeighbor_apply_last, Subgroup.coe_mul,
            Equiv.Perm.mul_apply, coe_anGenCycle021, genCycle021_apply_two, ← hj_eq, hyj]
      · have hj3 : 3 ≤ j.val := by omega
        let s : alternatingGroup (Fin (n + 1)) := anGenDoubleSwap (by omega) j hj3
        refine ⟨y * s, ?_, ?_, ?_⟩
        · rw [mem_anClusterVerts_iff, Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_anGenDoubleSwap,
            genDoubleSwap_apply_of_ne (by omega) hj3 (by simp; omega) (by simp; omega)
              (by simp; omega) hj_ne_last.symm, hy_last]
        · rw [alternatingGroupNet_adj_iff_mul_right]
          exact ⟨s, (mem_anGenSet_iff_of_le (by omega) s).mpr
            ((mem_anGenFinset_iff (by omega) s).mpr (Or.inr (Or.inr ⟨j, hj3, rfl⟩))), rfl⟩
        · rw [mem_anClusterVerts_iff, anOutNeighbor_apply_last, Subgroup.coe_mul,
            Equiv.Perm.mul_apply, coe_anGenDoubleSwap, genDoubleSwap_apply_two, hyj]

/-! ## Generalized $3$-Connectivity of Alternating Group Networks (`\label{lemANn}`(3)) -/

private lemma exists_cross_cluster_vert {m : ℕ} (hm : 3 ≤ m) {k l : Fin (m + 1)} (hkl : k ≠ l) :
    ∃ σ ∈ anClusterVerts m k, anOutNeighbor hm σ ∈ anClusterVerts m l := by
  have hne : (anCrossClusterVerts m hm k l).Nonempty := by
    rw [← Finset.card_pos, card_anCrossClusterVerts hm hkl]
    have h2 : 2 ≤ (m - 1).factorial :=
      (by decide : 2 = Nat.factorial 2) ▸ Nat.factorial_le (by omega)
    exact Nat.div_pos h2 (by decide)
  obtain ⟨σ, hσ⟩ := hne
  rw [mem_anCrossClusterVerts_iff] at hσ
  refine ⟨σ, (mem_anClusterVerts_iff k σ).mpr hσ.1, ?_⟩
  rw [mem_anClusterVerts_iff, anOutNeighbor_apply_last]
  exact hσ.2

private lemma injective_snoc_anOutNeighbor {m r : ℕ} (hm : 3 ≤ m)
    {u : Fin r → alternatingGroup (Fin (m + 1))} {u_last : alternatingGroup (Fin (m + 1))}
    {c : Fin r → Fin (m + 1)} {c_last : Fin (m + 1)}
    (hu : ∀ i, anOutNeighbor hm (u i) ∈ anClusterVerts m (c i))
    (hu_last : anOutNeighbor hm u_last ∈ anClusterVerts m c_last)
    (hc_inj : Function.Injective c) (hc_ne : ∀ i, c i ≠ c_last) :
    Function.Injective (Fin.snoc (α := fun _ ↦ alternatingGroup (Fin (m + 1))) u u_last) := by
  let U := Fin.snoc (α := fun _ ↦ alternatingGroup (Fin (m + 1))) u u_last
  let C := Fin.snoc (α := fun _ ↦ Fin (m + 1)) c c_last
  have hUC : ∀ k : Fin (r + 1), anOutNeighbor hm (U k) ∈ anClusterVerts m (C k) := fun k ↦
    k.lastCases (by dsimp only [U, C]; rw [Fin.snoc_last, Fin.snoc_last]; exact hu_last)
      (fun i ↦ by dsimp only [U, C]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hu i)
  have hC_inj : Function.Injective C := injective_snoc hc_inj hc_ne
  intro i j hij
  apply hC_inj
  have hi := (mem_anClusterVerts_iff (C i) _).mp (hUC i)
  have hj := (mem_anClusterVerts_iff (C j) _).mp (hUC j)
  exact hi.symm.trans ((congrArg (fun σ ↦ (anOutNeighbor hm σ).1 (Fin.last m)) hij).trans hj)

private lemma exists_snoc_fan_in {V : Type*} [Finite V] {G : SimpleGraph V} {A : Set V} {r : ℕ}
    (hA : (G.induce A).IsVertexConnected (r + 1)) {x : V} (hx : x ∈ A)
    (u : Fin r → V) (u_last : V) (huA : ∀ i, u i ∈ A) (hu_lastA : u_last ∈ A)
    (hinj : Function.Injective (Fin.snoc (α := fun _ ↦ V) u u_last)) :
    ∃ (P : ∀ i : Fin r, G.Walk x (u i)) (P_last : G.Walk x u_last),
      (∀ i, (P i).IsPath) ∧ P_last.IsPath ∧
      (∀ i, ∀ q ∈ (P i).support, q ∈ A) ∧ (∀ q ∈ P_last.support, q ∈ A) ∧
      (Pairwise fun i j ↦ ∀ q ∈ (P i).support, q ∈ (P j).support → q = x) ∧
      (∀ i, ∀ q ∈ (P i).support, q ∈ P_last.support → q = x) := by
  let U : Fin (r + 1) → V := Fin.snoc u u_last
  have hUA : ∀ k : Fin (r + 1), U k ∈ A := fun k ↦
    k.lastCases (by dsimp only [U]; rw [Fin.snoc_last]; exact hu_lastA)
      (fun i ↦ by dsimp only [U]; rw [Fin.snoc_castSucc]; exact huA i)
  obtain ⟨F, hFp, hFA, _, hFd⟩ := exists_fan_indexed_in hA hx U hUA hinj
  refine ⟨fun i ↦ (F i.castSucc).copy rfl (by simp [U]),
    (F (Fin.last r)).copy rfl (by simp [U]),
    fun i ↦ by simpa using hFp i.castSucc, by simpa using hFp (Fin.last r),
    fun i q hq ↦ hFA i.castSucc q (by simpa [Walk.support_copy] using hq),
    fun q hq ↦ hFA (Fin.last r) q (by simpa [Walk.support_copy] using hq),
    fun i j hij q hqi hqj ↦ hFd (Fin.castSucc_injective _ |>.ne hij) q
      (by simpa [Walk.support_copy] using hqi) (by simpa [Walk.support_copy] using hqj),
    fun i q hqi hql ↦ hFd (Fin.castSucc_ne_last i) q
      (by simpa [Walk.support_copy] using hqi) (by simpa [Walk.support_copy] using hql)⟩

private lemma trees_of_induce_genConnectivity_plus_one {V : Type*} {G : SimpleGraph V}
    {A : Set V} {r : ℕ} (hgen : (r : ℕ∞) ≤ (G.induce A).genConnectivity 3)
    (hAc_conn : (G.induce Aᶜ).Connected) {out : V → V} (houtA : ∀ u ∈ A, out u ∉ A)
    (houtAdj : ∀ u ∈ A, G.Adj u (out u))
    {x y z : V} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ T : Fin (r + 1) → G.Subgraph, G.InternallyEdgeDisjointTrees {x, y, z} T := by
  classical
  let SA : Finset A := {⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩}
  have hSA_card : #SA = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact fun h ↦ hyz (congrArg Subtype.val h)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hxy (congrArg Subtype.val h), fun h ↦ hxz (congrArg Subtype.val h)⟩
  have hSA_coe : (SA : Set A) = {⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩} := by simp [SA]
  have hr : (r : ℕ∞) ≤ (G.induce A).localGenConnectivity {⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩} := by
    rw [← hSA_coe]
    exact hgen.trans (SimpleGraph.genConnectivity_le_localGenConnectivity _ hSA_card)
  exact (SimpleGraph.natCast_le_localGenConnectivity_iff G {x, y, z} (r + 1)).mp
    (localGenConnectivity_of_same_cluster_plus_one hx hy hz hxy hxz hyz hr hAc_conn
      (houtA x hx) (houtA y hy) (houtA z hz) (houtAdj x hx) (houtAdj y hy) (houtAdj z hz))

private lemma anStep_same_cluster {m : ℕ} (hm : 3 ≤ m)
    (ih : ((m - 2 : ℕ) : ℕ∞) ≤ (alternatingGroupNet m).genConnectivity 3)
    {k : Fin (m + 1)} {x y z : alternatingGroup (Fin (m + 1))}
    (hx : x ∈ anClusterVerts m k) (hy : y ∈ anClusterVerts m k) (hz : z ∈ anClusterVerts m k)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ T : Fin (m - 1) → (alternatingGroupNet (m + 1)).Subgraph,
      (alternatingGroupNet (m + 1)).InternallyEdgeDisjointTrees {x, y, z} T := by
  have hgen : ((m - 2 : ℕ) : ℕ∞) ≤
      ((alternatingGroupNet (m + 1)).induce (anClusterVerts m k)).genConnectivity 3 := by
    rwa [← (anClusterIso hm k).genConnectivity_eq 3]
  have hstep := trees_of_induce_genConnectivity_plus_one hgen (anComplementCluster_connected hm k)
    (fun _ hu ↦ anOutNeighbor_notMem_same_cluster hm hu) (fun u _ ↦ anOutNeighbor_adj hm u)
    hx hy hz hxy hxz hyz
  rwa [show m - 2 + 1 = m - 1 by omega] at hstep

private lemma anStep_two_clusters {m : ℕ} (hm : 3 ≤ m) {k : Fin (m + 1)}
    {x y z : alternatingGroup (Fin (m + 1))}
    (hx : x ∈ anClusterVerts m k) (hy : y ∈ anClusterVerts m k)
    (hz : z ∉ anClusterVerts m k) (hxy : x ≠ y) :
    ∃ T : Fin (m - 1) → (alternatingGroupNet (m + 1)).Subgraph,
      (alternatingGroupNet (m + 1)).InternallyEdgeDisjointTrees {x, y, z} T :=
  exists_trees_of_two_clusters_of_isVertexConnected
    ((anClusterIso hm k).isVertexConnected_iff.mp (alternatingGroupNet_isVertexConnected hm))
    (anComplementCluster_isVertexConnected hm k) hx hy hz hxy
    (fun _ hv ↦ anOutNeighbor_notMem_same_cluster hm hv)
    (fun v _ ↦ anOutNeighbor_adj hm v)
    (anOutNeighbor_bijective hm).1.injOn

private lemma anStep_three_clusters_subcaseA {d : ℕ}
    {kx ky kz : Fin (d + 4)} (hkxy : kx ≠ ky) (hkxz : kx ≠ kz) (hkyz : ky ≠ kz)
    {x y z : alternatingGroup (Fin (d + 4))}
    (hx : x ∈ anClusterVerts (d + 3) kx) (hy : y ∈ anClusterVerts (d + 3) ky)
    (hz : z ∈ anClusterVerts (d + 3) kz)
    (hout_y : anOutNeighbor (by omega) y ∈ anClusterVerts (d + 3) kz) :
    ∃ T : Fin (d + 2) → (alternatingGroupNet (d + 4)).Subgraph,
      (alternatingGroupNet (d + 4)).InternallyEdgeDisjointTrees {x, y, z} T := by
  classical
  have hm : 3 ≤ d + 3 := by omega
  let S₃ : Finset (Fin (d + 4)) := {kx, ky, kz}
  have hS₃_card : #S₃ = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hkxy, hkxz]), Finset.card_pair hkyz]
  let Rest₃ : Finset (Fin (d + 4)) := Finset.univ \ S₃
  have hRest₃_card : #Rest₃ = d + 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hS₃_card]
    omega
  let l : Fin (d + 1) ≃ Rest₃ :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRest₃_card])).symm
  have hl_not : ∀ i : Fin (d + 1), (l i).1 ∉ S₃ := fun i ↦ (Finset.mem_sdiff.mp (l i).2).2
  have hl_ne_kx : ∀ i, (l i).1 ≠ kx := fun i h ↦ hl_not i (by simp [S₃, h])
  have hl_ne_ky : ∀ i, (l i).1 ≠ ky := fun i h ↦ hl_not i (by simp [S₃, h])
  have hl_ne_kz : ∀ i, (l i).1 ≠ kz := fun i h ↦ hl_not i (by simp [S₃, h])
  have hl_inj : Function.Injective (fun i : Fin (d + 1) ↦ (l i).1) :=
    Subtype.val_injective.comp l.injective
  choose u huC₁ hu_out using fun i : Fin (d + 1) ↦
    exists_cross_cluster_vert hm (hl_ne_kx i).symm
  choose v hvC₂ hv_out using fun i : Fin (d + 1) ↦
    exists_cross_cluster_vert hm (hl_ne_ky i).symm
  choose w hwC₃ hw_out using fun i : Fin (d + 1) ↦
    exists_cross_cluster_vert hm (hl_ne_kz i).symm
  obtain ⟨u_last, hu_last_C₁, ha'_C₂⟩ := exists_cross_cluster_vert hm hkxy
  let a' := anOutNeighbor hm u_last
  let b' := anOutNeighbor hm y
  have ha'_out : anOutNeighbor hm a' ∈ anClusterVerts (d + 3) kx := by
    dsimp only [a']; rw [anOutNeighbor_involutive]; exact hu_last_C₁
  have hb'_out : anOutNeighbor hm b' ∈ anClusterVerts (d + 3) ky := by
    dsimp only [b']; rw [anOutNeighbor_involutive]; exact hy
  have hconnC : ∀ c : Fin (d + 4),
      ((alternatingGroupNet (d + 4)).induce (anClusterVerts (d + 3) c)).IsVertexConnected
        (d + 2) := fun c ↦
    (anClusterIso hm c).isVertexConnected_iff.mp (alternatingGroupNet_isVertexConnected hm)
  obtain ⟨P_ext, P_last, hPp, hPlp, hPC, hPlC, hPd, hPld⟩ :=
    exists_snoc_fan_in (hconnC kx) hx u u_last huC₁ hu_last_C₁
      (injective_snoc_anOutNeighbor hm hu_out ha'_C₂ hl_inj hl_ne_ky)
  obtain ⟨Q_ext, Q_last, hQp, hQlp, hQC, hQlC, hQd, hQld⟩ :=
    exists_snoc_fan_in (hconnC ky) hy v a' hvC₂ ha'_C₂
      (injective_snoc_anOutNeighbor hm hv_out ha'_out hl_inj hl_ne_kx)
  obtain ⟨L_ext, L_last, hLp, hLlp, hLC, hLlC, hLd, hLld⟩ :=
    exists_snoc_fan_in (hconnC kz) hz w b' hwC₃ hout_y
      (injective_snoc_anOutNeighbor hm hw_out hb'_out hl_inj hl_ne_ky)
  exact exists_trees_of_three_clusters_plus_path
    (anClusterVerts_disjoint hkxy) (anClusterVerts_disjoint hkxz) (anClusterVerts_disjoint hkyz)
    (D := fun i ↦ anClusterVerts (d + 3) (l i).1)
    (fun _ _ hij ↦ anClusterVerts_disjoint (hl_inj.ne hij))
    (fun i ↦ anClusterVerts_disjoint (hl_ne_kx i).symm)
    (fun i ↦ anClusterVerts_disjoint (hl_ne_ky i).symm)
    (fun i ↦ anClusterVerts_disjoint (hl_ne_kz i).symm)
    (fun i ↦ (anClusterIso hm (l i).1).connected_iff.mpr (alternatingGroupNet_connected hm))
    hx hy hz hu_out hv_out hw_out
    (fun i ↦ anOutNeighbor_adj hm (u i))
    (fun i ↦ anOutNeighbor_adj hm (v i))
    (fun i ↦ anOutNeighbor_adj hm (w i))
    hPp hQp hLp hPC hQC hLC hPd hQd hLd
    (anOutNeighbor_adj hm u_last) (anOutNeighbor_adj hm y)
    (P_last := P_last) (R_last := Q_last.reverse) (L_last := L_last)
    hPlp hQlp.reverse hLlp hPlC
    (fun q hq ↦ hQlC q (by simpa [Walk.support_reverse] using hq)) hLlC (by simp)
    hPld (fun i q hqi hql ↦ hQld i q hqi (by simpa [Walk.support_reverse] using hql)) hLld

private lemma anStep_three_clusters_subcaseB {d : ℕ}
    {kx ky kz m_out : Fin (d + 4)} (hkxy : kx ≠ ky) (hkxz : kx ≠ kz) (hkyz : ky ≠ kz)
    (hmkx : m_out ≠ kx) (hmky : m_out ≠ ky) (hmkz : m_out ≠ kz)
    {x y z : alternatingGroup (Fin (d + 4))}
    (hx : x ∈ anClusterVerts (d + 3) kx) (hy : y ∈ anClusterVerts (d + 3) ky)
    (hz : z ∈ anClusterVerts (d + 3) kz)
    (hout_y : anOutNeighbor (by omega) y ∈ anClusterVerts (d + 3) m_out) :
    ∃ T : Fin (d + 2) → (alternatingGroupNet (d + 4)).Subgraph,
      (alternatingGroupNet (d + 4)).InternallyEdgeDisjointTrees {x, y, z} T := by
  classical
  have hm : 3 ≤ d + 3 := by omega
  let C₂ := anClusterVerts (d + 3) ky
  obtain ⟨y₁, hy₁C₂, hadj_yy₁, hout_y₁⟩ :
      ∃ y₁ ∈ C₂, (alternatingGroupNet (d + 4)).Adj y y₁ ∧
        anOutNeighbor hm y₁ ∈ anClusterVerts (d + 3) kz := by
    rcases anClosedNeighborhood_outCluster_surjective hm hy hkyz.symm with hdirect | hex
    · exact absurd hdirect ((anClusterVerts_disjoint hmkz).notMem_of_mem_left hout_y)
    · exact hex
  let S₃ : Finset (Fin (d + 4)) := {kx, ky, kz}
  have hS₃_card : #S₃ = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hkxy, hkxz]), Finset.card_pair hkyz]
  have hm_not_S₃ : m_out ∉ S₃ := by simp [S₃, hmkx, hmky, hmkz]
  let S₄ : Finset (Fin (d + 4)) := insert m_out S₃
  have hS₄_card : #S₄ = 4 := by rw [Finset.card_insert_of_notMem hm_not_S₃, hS₃_card]
  let Rest₄ : Finset (Fin (d + 4)) := Finset.univ \ S₄
  have hRest₄_card : #Rest₄ = d := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hS₄_card]
    omega
  let l : Fin d ≃ Rest₄ :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRest₄_card])).symm
  have hl_not : ∀ j : Fin d, (l j).1 ∉ S₄ := fun j ↦ (Finset.mem_sdiff.mp (l j).2).2
  have hl_ne_m : ∀ j, (l j).1 ≠ m_out := fun j h ↦ hl_not j (by simp [S₄, h])
  have hl_ne_kx : ∀ j, (l j).1 ≠ kx := fun j h ↦ hl_not j (by simp [S₄, S₃, h])
  have hl_ne_ky : ∀ j, (l j).1 ≠ ky := fun j h ↦ hl_not j (by simp [S₄, S₃, h])
  have hl_ne_kz : ∀ j, (l j).1 ≠ kz := fun j h ↦ hl_not j (by simp [S₄, S₃, h])
  have hl_inj : Function.Injective (fun j : Fin d ↦ (l j).1) :=
    Subtype.val_injective.comp l.injective
  obtain ⟨u₀, hu₀C₁, hu₀_out⟩ := exists_cross_cluster_vert hm hmkx.symm
  obtain ⟨w₀, hw₀C₃, hw₀_out⟩ := exists_cross_cluster_vert hm hmkz.symm
  choose u_rest hu_restC₁ hu_rest_out using fun j : Fin d ↦
    exists_cross_cluster_vert hm (hl_ne_kx j).symm
  choose v_rest hv_restC₂ hv_rest_out using fun j : Fin d ↦
    exists_cross_cluster_vert hm (hl_ne_ky j).symm
  choose w_rest hw_restC₃ hw_rest_out using fun j : Fin d ↦
    exists_cross_cluster_vert hm (hl_ne_kz j).symm
  obtain ⟨u_last, hu_lastC₁, ha'_C₂⟩ := exists_cross_cluster_vert hm hkxy
  let a' := anOutNeighbor hm u_last
  let b' := anOutNeighbor hm y₁
  have ha'_out : anOutNeighbor hm a' ∈ anClusterVerts (d + 3) kx := by
    dsimp only [a']; rw [anOutNeighbor_involutive]; exact hu_lastC₁
  have hb'_out : anOutNeighbor hm b' ∈ anClusterVerts (d + 3) ky := by
    dsimp only [b']; rw [anOutNeighbor_involutive]; exact hy₁C₂
  let d_idx : Fin (d + 1) → Fin (d + 4) := Fin.cons m_out (fun j ↦ (l j).1)
  have hd_inj : Function.Injective d_idx := injective_cons hl_inj (fun j ↦ (hl_ne_m j).symm)
  have hd_ne_kx : ∀ i, d_idx i ≠ kx := Fin.cases hmkx hl_ne_kx
  have hd_ne_ky : ∀ i, d_idx i ≠ ky := Fin.cases hmky hl_ne_ky
  have hd_ne_kz : ∀ i, d_idx i ≠ kz := Fin.cases hmkz hl_ne_kz
  let u_ext : Fin (d + 1) → alternatingGroup (Fin (d + 4)) := Fin.cons u₀ u_rest
  let v_ext : Fin (d + 1) → alternatingGroup (Fin (d + 4)) := Fin.cons y v_rest
  let w_ext : Fin (d + 1) → alternatingGroup (Fin (d + 4)) := Fin.cons w₀ w_rest
  have hu_ext_C₁ : ∀ i, u_ext i ∈ anClusterVerts (d + 3) kx := Fin.cases hu₀C₁ hu_restC₁
  have hw_ext_C₃ : ∀ i, w_ext i ∈ anClusterVerts (d + 3) kz := Fin.cases hw₀C₃ hw_restC₃
  have hu_ext_out : ∀ i, anOutNeighbor hm (u_ext i) ∈ anClusterVerts (d + 3) (d_idx i) :=
    Fin.cases hu₀_out hu_rest_out
  have hv_ext_out : ∀ i, anOutNeighbor hm (v_ext i) ∈ anClusterVerts (d + 3) (d_idx i) :=
    Fin.cases hout_y hv_rest_out
  have hw_ext_out : ∀ i, anOutNeighbor hm (w_ext i) ∈ anClusterVerts (d + 3) (d_idx i) :=
    Fin.cases hw₀_out hw_rest_out
  have hv_rest_sdiff : ∀ j : Fin d, v_rest j ∈ C₂ \ {y₁} := fun j ↦
    ⟨hv_restC₂ j, Set.mem_singleton_iff.not.mpr fun heq ↦
      (anClusterVerts_disjoint (hl_ne_kz j)).notMem_of_mem_left (hv_rest_out j) (heq ▸ hout_y₁)⟩
  have ha'_sdiff : a' ∈ C₂ \ {y₁} :=
    ⟨ha'_C₂, Set.mem_singleton_iff.not.mpr fun heq ↦
      (anClusterVerts_disjoint hkxz).notMem_of_mem_left ha'_out (heq ▸ hout_y₁)⟩
  have hy_sdiff : y ∈ C₂ \ {y₁} := ⟨hy, Set.mem_singleton_iff.not.mpr hadj_yy₁.ne⟩
  have hconnC : ∀ c : Fin (d + 4),
      ((alternatingGroupNet (d + 4)).induce (anClusterVerts (d + 3) c)).IsVertexConnected
        (d + 2) := fun c ↦
    (anClusterIso hm c).isVertexConnected_iff.mp (alternatingGroupNet_isVertexConnected hm)
  obtain ⟨P_ext, P_last, hPp, hPlp, hPC, hPlC, hPd, hPld⟩ :=
    exists_snoc_fan_in (hconnC kx) hx u_ext u_last hu_ext_C₁ hu_lastC₁
      (injective_snoc_anOutNeighbor hm hu_ext_out ha'_C₂ hd_inj hd_ne_ky)
  obtain ⟨Q_rest, Q_last, hQrp, hQlp, hQrC, hQlC, hQrd, hQrld⟩ :=
    exists_snoc_fan_in (isVertexConnected_induce_sdiff_singleton y₁ (hconnC ky))
      hy_sdiff v_rest a' hv_rest_sdiff ha'_sdiff
      (injective_snoc_anOutNeighbor hm hv_rest_out ha'_out hl_inj hl_ne_kx)
  obtain ⟨L_ext, L_last, hLp, hLlp, hLC, hLlC, hLd, hLld⟩ :=
    exists_snoc_fan_in (hconnC kz) hz w_ext b' hw_ext_C₃ hout_y₁
      (injective_snoc_anOutNeighbor hm hw_ext_out hb'_out hd_inj hd_ne_ky)
  let Q_ext : ∀ i : Fin (d + 1), (alternatingGroupNet (d + 4)).Walk y (v_ext i) :=
    Fin.cases ((Walk.nil : (alternatingGroupNet (d + 4)).Walk y y).copy rfl (by simp [v_ext]))
      (fun j ↦ (Q_rest j).copy rfl (by simp [v_ext]))
  have hQ_ext_zero :
      Q_ext 0 = (Walk.nil : (alternatingGroupNet (d + 4)).Walk y y).copy rfl (by simp [v_ext]) :=
    rfl
  have hQ_ext_succ : ∀ j : Fin d, Q_ext j.succ = (Q_rest j).copy rfl (by simp [v_ext]) :=
    fun _ ↦ rfl
  let R_last : (alternatingGroupNet (d + 4)).Walk a' y₁ :=
    Q_last.reverse.append (Walk.cons hadj_yy₁ Walk.nil)
  have hQ_last_C₂s : ∀ q ∈ Q_last.reverse.support, q ∈ C₂ \ {y₁} := fun q hq ↦
    hQlC q (by simpa [Walk.support_reverse] using hq)
  have hR_last_supp : R_last.support = Q_last.reverse.support ++ [y₁] :=
    support_append_cons Q_last.reverse hadj_yy₁ Walk.nil
  have hR_last_path : R_last.IsPath :=
    isPath_append_cons_of_disjoint Set.disjoint_sdiff_left hadj_yy₁ hQlp.reverse Walk.IsPath.nil
      hQ_last_C₂s (by simp)
  have hR_last_C₂ : ∀ q ∈ R_last.support, q ∈ C₂ := fun q hq ↦ by
    rw [hR_last_supp, List.mem_append, List.mem_singleton] at hq
    exact hq.elim (fun h ↦ (hQ_last_C₂s q h).1) (fun h ↦ h ▸ hy₁C₂)
  have hy_mem_R : y ∈ R_last.support := by
    rw [hR_last_supp, List.mem_append]; exact Or.inl (by simp)
  have hQ_ext_path : ∀ i, (Q_ext i).IsPath :=
    Fin.cases (by rw [hQ_ext_zero]; simp) (fun j ↦ by rw [hQ_ext_succ]; simpa using hQrp j)
  have hQ_ext_C₂ : ∀ i, ∀ q ∈ (Q_ext i).support, q ∈ C₂ :=
    Fin.cases
      (fun q hq ↦ by
        rw [hQ_ext_zero, Walk.support_copy, Walk.support_nil, List.mem_singleton] at hq
        exact hq ▸ hy)
      (fun j q hq ↦ (hQrC j q (by rw [hQ_ext_succ, Walk.support_copy] at hq; exact hq)).1)
  have hQ_ext_disj :
      Pairwise fun i j ↦ ∀ q ∈ (Q_ext i).support, q ∈ (Q_ext j).support → q = y := by
    intro i j
    refine Fin.cases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.cases ?_ (fun j₀ ↦ ?_) j <;>
      intro hij q hqi hqj
    · exact absurd rfl hij
    · rw [hQ_ext_zero, Walk.support_copy] at hqi; simpa using hqi
    · rw [hQ_ext_zero, Walk.support_copy] at hqj; simpa using hqj
    · rw [hQ_ext_succ, Walk.support_copy] at hqi
      rw [hQ_ext_succ, Walk.support_copy] at hqj
      exact hQrd (fun h ↦ hij (congrArg Fin.succ h)) q hqi hqj
  have hR_last_disj : ∀ i, ∀ q ∈ (Q_ext i).support, q ∈ R_last.support → q = y := by
    refine Fin.cases
      (fun q hqi _ ↦ by rw [hQ_ext_zero, Walk.support_copy] at hqi; simpa using hqi)
      (fun j q hqi hqR ↦ ?_)
    rw [hQ_ext_succ, Walk.support_copy] at hqi
    have hq_ne_y₁ : q ≠ y₁ := Set.mem_singleton_iff.not.mp (hQrC j q hqi).2
    rw [hR_last_supp, List.mem_append, List.mem_singleton] at hqR
    exact hQrld j q hqi (by simpa [Walk.support_reverse] using hqR.resolve_right hq_ne_y₁)
  exact exists_trees_of_three_clusters_plus_path
    (anClusterVerts_disjoint hkxy) (anClusterVerts_disjoint hkxz) (anClusterVerts_disjoint hkyz)
    (D := fun i ↦ anClusterVerts (d + 3) (d_idx i))
    (fun _ _ hij ↦ anClusterVerts_disjoint (hd_inj.ne hij))
    (fun i ↦ anClusterVerts_disjoint (hd_ne_kx i).symm)
    (fun i ↦ anClusterVerts_disjoint (hd_ne_ky i).symm)
    (fun i ↦ anClusterVerts_disjoint (hd_ne_kz i).symm)
    (fun i ↦ (anClusterIso hm (d_idx i)).connected_iff.mpr (alternatingGroupNet_connected hm))
    hx hy hz hu_ext_out hv_ext_out hw_ext_out
    (fun i ↦ anOutNeighbor_adj hm (u_ext i))
    (fun i ↦ anOutNeighbor_adj hm (v_ext i))
    (fun i ↦ anOutNeighbor_adj hm (w_ext i))
    hPp hQ_ext_path hLp hPC hQ_ext_C₂ hLC hPd hQ_ext_disj hLd
    (anOutNeighbor_adj hm u_last) (anOutNeighbor_adj hm y₁)
    (P_last := P_last) (R_last := R_last) (L_last := L_last)
    hPlp hR_last_path hLlp hPlC hR_last_C₂ hLlC hy_mem_R
    hPld hR_last_disj hLld

private lemma anStep_three_clusters {m : ℕ} (hm : 3 ≤ m)
    {kx ky kz : Fin (m + 1)} (hkxy : kx ≠ ky) (hkxz : kx ≠ kz) (hkyz : ky ≠ kz)
    {x y z : alternatingGroup (Fin (m + 1))}
    (hx : x ∈ anClusterVerts m kx) (hy : y ∈ anClusterVerts m ky) (hz : z ∈ anClusterVerts m kz) :
    ∃ T : Fin (m - 1) → (alternatingGroupNet (m + 1)).Subgraph,
      (alternatingGroupNet (m + 1)).InternallyEdgeDisjointTrees {x, y, z} T := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = d + 3 := ⟨m - 3, by omega⟩
  let m_out : Fin (d + 4) := (anOutNeighbor hm y).1 (Fin.last (d + 3))
  have hout_y : anOutNeighbor hm y ∈ anClusterVerts (d + 3) m_out :=
    (mem_anClusterVerts_iff m_out _).mpr rfl
  have hmky : m_out ≠ ky := fun h ↦
    anOutNeighbor_notMem_same_cluster hm hy (h ▸ hout_y)
  by_cases hmkz : m_out = kz
  · subst hmkz
    exact anStep_three_clusters_subcaseA hkxy hkxz hkyz hx hy hz hout_y
  · by_cases hmkx : m_out = kx
    · subst hmkx
      have hset : ({z, y, x} : Set (alternatingGroup (Fin (d + 4)))) = {x, y, z} := by
        ext; simp; tauto
      rw [← hset]
      exact anStep_three_clusters_subcaseA hkyz.symm hkxz.symm hkxy.symm hz hy hx hout_y
    · exact anStep_three_clusters_subcaseB hkxy hkxz hkyz hmkx hmky hmkz hx hy hz hout_y

private lemma genConnectivity_three_alternatingGroupNet_ge {n : ℕ} (hn : 3 ≤ n) :
    ((n - 2 : ℕ) : ℕ∞) ≤ (alternatingGroupNet n).genConnectivity 3 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show 3 - 2 = 1 from rfl, SimpleGraph.natCast_le_genConnectivity_iff]
    intro S _
    have hconn : ((alternatingGroupNet 3).induce Set.univ).Connected :=
      (SimpleGraph.induceUnivIso (alternatingGroupNet 3)).connected_iff.mpr
        (alternatingGroupNet_connected (by omega))
    obtain ⟨T₀, hT₀, hST₀, _⟩ := exists_isSubtree_in_set hconn (Set.subset_univ (S : Set _))
    exact ⟨fun _ ↦ T₀, fun _ ↦ hT₀, fun _ ↦ hST₀,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  | succ m hm ih =>
    rw [show m + 1 - 2 = m - 1 by omega, SimpleGraph.natCast_le_genConnectivity_iff]
    intro S hS
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hS
    have hS_coe : (({x, y, z} : Finset (alternatingGroup (Fin (m + 1)))) :
        Set (alternatingGroup (Fin (m + 1)))) = {x, y, z} := by simp
    rw [hS_coe]
    let kx : Fin (m + 1) := x.1 (Fin.last m)
    let ky : Fin (m + 1) := y.1 (Fin.last m)
    let kz : Fin (m + 1) := z.1 (Fin.last m)
    have hx : x ∈ anClusterVerts m kx := (mem_anClusterVerts_iff kx x).mpr rfl
    have hy : y ∈ anClusterVerts m ky := (mem_anClusterVerts_iff ky y).mpr rfl
    have hz : z ∈ anClusterVerts m kz := (mem_anClusterVerts_iff kz z).mpr rfl
    by_cases hkxy : kx = ky
    · by_cases hkxz : kx = kz
      · exact anStep_same_cluster hm ih hx (hkxy ▸ hy) (hkxz ▸ hz) hxy hxz hyz
      · exact anStep_two_clusters hm hx (hkxy ▸ hy)
          (fun h ↦ hkxz ((mem_anClusterVerts_iff kx z).mp h).symm) hxy
    · by_cases hkxz : kx = kz
      · have hset : ({x, z, y} : Set (alternatingGroup (Fin (m + 1)))) = {x, y, z} := by
          ext; simp; tauto
        rw [← hset]
        exact anStep_two_clusters hm hx (hkxz ▸ hz)
          (fun h ↦ hkxy ((mem_anClusterVerts_iff kx y).mp h).symm) hxz
      · by_cases hkyz : ky = kz
        · have hset : ({y, z, x} : Set (alternatingGroup (Fin (m + 1)))) = {x, y, z} := by
            ext; simp; tauto
          rw [← hset]
          exact anStep_two_clusters hm hy (hkyz ▸ hz)
            (fun h ↦ hkxy ((mem_anClusterVerts_iff ky x).mp h)) hyz
        · exact anStep_three_clusters hm hkxy hkxz hkyz hx hy hz

/-- For `3 ≤ n`, the generalized $3$-connectivity of the alternating group network `AN_n` is
`n - 2`. -/
theorem genConnectivity_three_alternatingGroupNet {n : ℕ} (hn : 3 ≤ n) :
    (alternatingGroupNet n).genConnectivity 3 = (n - 2 : ℕ) := by
  refine le_antisymm ?_ (genConnectivity_three_alternatingGroupNet_ge hn)
  have hcard : 3 ≤ Fintype.card (alternatingGroup (Fin n)) := by
    rw [card_alternatingGroup_fin hn]
    have h6 : 6 ≤ n.factorial := (by decide : 6 = Nat.factorial 3) ▸ Nat.factorial_le hn
    omega
  have hub := genConnectivity_three_le_sub_one_of_isRegularOfDegree
    (alternatingGroupNet_isRegularOfDegree hn) (by omega) hcard
  simpa [show n - 1 - 1 = n - 2 by omega] using hub

/-! ## Generalized $3$-Connectivity of Godan Graphs (`\label{thmEAn}`) -/

private lemma godan_same_half {n : ℕ} (hn : 3 ≤ n) {A : Set (Equiv.Perm (Fin n))}
    (hIso : Nonempty ((godanGraph n).induce A ≃g alternatingGroupNet n))
    (hAc_conn : ((godanGraph n).induce Aᶜ).Connected)
    (houtA : ∀ u ∈ A, godanOutNeighbor hn u ∉ A)
    {x y z : Equiv.Perm (Fin n)} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ T : Fin (n - 1) → (godanGraph n).Subgraph,
      (godanGraph n).InternallyEdgeDisjointTrees {x, y, z} T := by
  obtain ⟨e⟩ := hIso
  have hgen : ((n - 2 : ℕ) : ℕ∞) ≤ ((godanGraph n).induce A).genConnectivity 3 := by
    rw [← e.genConnectivity_eq 3, genConnectivity_three_alternatingGroupNet hn]
  have hstep := trees_of_induce_genConnectivity_plus_one hgen hAc_conn houtA
    (fun u _ ↦ godanOutNeighbor_adj hn u) hx hy hz hxy hxz hyz
  rwa [show n - 2 + 1 = n - 1 by omega] at hstep

private lemma godan_two_one_half {n : ℕ} (hn : 3 ≤ n) {A : Set (Equiv.Perm (Fin n))}
    (hA : ((godanGraph n).induce A).IsVertexConnected (n - 1))
    (hAc : ((godanGraph n).induce Aᶜ).IsVertexConnected (n - 1))
    (houtA : ∀ u ∈ A, godanOutNeighbor hn u ∉ A)
    {x y z : Equiv.Perm (Fin n)} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∉ A) (hxy : x ≠ y) :
    ∃ T : Fin (n - 1) → (godanGraph n).Subgraph,
      (godanGraph n).InternallyEdgeDisjointTrees {x, y, z} T :=
  exists_trees_of_two_clusters_of_isVertexConnected hA hAc hx hy hz hxy houtA
    (fun u _ ↦ godanOutNeighbor_adj hn u) (godanOutNeighbor_bijective hn).1.injOn

/-- For `3 ≤ n`, the generalized $3$-connectivity of the $n$-dimensional godan graph `EA_n` is
`n - 1`. -/
theorem genConnectivity_three_godanGraph {n : ℕ} (hn : 3 ≤ n) :
    (godanGraph n).genConnectivity 3 = (n - 1 : ℕ) := by
  refine le_antisymm ?_ ?_
  · have hcard : 3 ≤ Fintype.card (Equiv.Perm (Fin n)) := by
      rw [Fintype.card_perm, Fintype.card_fin]
      have h6 : 6 ≤ n.factorial := (by decide : 6 = Nat.factorial 3) ▸ Nat.factorial_le hn
      omega
    exact genConnectivity_three_le_sub_one_of_isRegularOfDegree
      (godanGraph_isRegularOfDegree hn) (by omega) hcard
  · rw [SimpleGraph.natCast_le_genConnectivity_iff]
    intro S hS
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hS
    have hS_coe : (({x, y, z} : Finset (Equiv.Perm (Fin n))) : Set (Equiv.Perm (Fin n))) =
        {x, y, z} := by simp
    rw [hS_coe]
    let EvenSet : Set (Equiv.Perm (Fin n)) :=
      (alternatingGroup (Fin n) : Set (Equiv.Perm (Fin n)))
    have hout_even : ∀ u ∈ EvenSet, godanOutNeighbor hn u ∉ EvenSet := fun u hu ↦
      (godanOutNeighbor_notMem_alternatingGroup_iff hn u).mpr hu
    have hout_odd : ∀ u ∈ EvenSetᶜ, godanOutNeighbor hn u ∉ EvenSetᶜ := fun u hu ↦
      Set.notMem_compl_iff.mpr ((godanOutNeighbor_mem_alternatingGroup_iff hn u).mpr hu)
    have hOdd_compl_conn : ((godanGraph n).induce EvenSetᶜᶜ).Connected := by
      rw [compl_compl]; exact godanInduceAlternating_connected hn
    have hOdd_compl_vc : ((godanGraph n).induce EvenSetᶜᶜ).IsVertexConnected (n - 1) := by
      rw [compl_compl]; exact godanInduceAlternating_isVertexConnected hn
    by_cases hx : x ∈ EvenSet <;> by_cases hy : y ∈ EvenSet <;> by_cases hz : z ∈ EvenSet
    · exact godan_same_half hn ⟨godanInduceAlternatingIso hn⟩ (godanInduceOdd_connected hn)
        hout_even hx hy hz hxy hxz hyz
    · exact godan_two_one_half hn (godanInduceAlternating_isVertexConnected hn)
        (godanInduceOdd_isVertexConnected hn) hout_even hx hy hz hxy
    · have hset : ({x, z, y} : Set (Equiv.Perm (Fin n))) = {x, y, z} := by ext; simp; tauto
      rw [← hset]
      exact godan_two_one_half hn (godanInduceAlternating_isVertexConnected hn)
        (godanInduceOdd_isVertexConnected hn) hout_even hx hz hy hxz
    · have hset : ({y, z, x} : Set (Equiv.Perm (Fin n))) = {x, y, z} := by ext; simp; tauto
      rw [← hset]
      exact godan_two_one_half hn (godanInduceOdd_isVertexConnected hn) hOdd_compl_vc hout_odd
        hy hz (Set.notMem_compl_iff.mpr hx) hyz
    · have hset : ({y, z, x} : Set (Equiv.Perm (Fin n))) = {x, y, z} := by ext; simp; tauto
      rw [← hset]
      exact godan_two_one_half hn (godanInduceAlternating_isVertexConnected hn)
        (godanInduceOdd_isVertexConnected hn) hout_even hy hz hx hyz
    · have hset : ({x, z, y} : Set (Equiv.Perm (Fin n))) = {x, y, z} := by ext; simp; tauto
      rw [← hset]
      exact godan_two_one_half hn (godanInduceOdd_isVertexConnected hn) hOdd_compl_vc hout_odd
        hx hz (Set.notMem_compl_iff.mpr hy) hxz
    · exact godan_two_one_half hn (godanInduceOdd_isVertexConnected hn) hOdd_compl_vc hout_odd
        hx hy (Set.notMem_compl_iff.mpr hz) hxy
    · exact godan_same_half hn ⟨godanInduceOddIso hn⟩ hOdd_compl_conn hout_odd
        hx hy hz hxy hxz hyz

end Papers.arxiv_2211_05619
