module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakander Hayat, Muhammad Arshad, Kinkar
   Chandra Das, "On the Sombor index of graphs with given connectivity and number of bridges",
   arXiv:2208.09993, https://arxiv.org/abs/2208.09993. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09993.UnicyclicBridgeExtremal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extremal Sombor Index Theorems for Graphs with Fixed Bridge Count

Proves Theorems 3 and 4 and the unified Section 4 Main Theorem of `arXiv:2208.09993`:

- `bridgeClassLowerBound`: piecewise sharp lower bound on $SO(G)$ for $G \in \mathbb{B}_n^k$.
- `somborIndex_ge_of_one_bridge` (**Theorem 3**): for $G \in \mathbb{B}_n^1$
  ($n \ge 4$), $SO(G) \ge 2(n - 3)\sqrt{2} + \sqrt{10} + 2\sqrt{13}$ with equality iff
  $G \cong \mathbb{P}_n^1$.
- `somborIndex_ge_of_bridges` (**Theorem 4**): for $G \in \mathbb{B}_n^k$
  ($2 \le k \le n - 3$), $SO(G) \ge 2(n - 4)\sqrt{2} + \sqrt{5} + 3\sqrt{13}$ with equality iff
  $G \cong \mathbb{P}_n^k$.
- `somborIndex_ge_of_inBridgeClass` (**Section 4 Main Theorem**, `Sombor-index--R0.tex` lines
  555–567): sharp lower bound and lollipop characterization across all valid bridge counts
  $k \in \{0, 1, \dots, n - 3, n - 1\}$.

## Main declarations

- `Papers.arxiv_2208_09993.bridgeClassLowerBound`
- `Papers.arxiv_2208_09993.somborIndex_ge_of_one_bridge`
- `Papers.arxiv_2208_09993.somborIndex_ge_of_bridges`
- `Papers.arxiv_2208_09993.somborIndex_ge_of_inBridgeClass`

## Source correspondence

Compiled source `Sombor-index--R0.tex` (`arXiv:2208.09993`):
- Section 3: `exists_inBridgeClass_lt_of_not_terminal`.
- Section 4, Theorem 3: `somborIndex_ge_of_one_bridge`.
- Section 4, Theorem 4: `somborIndex_ge_of_bridges`.
- Section 4, Main Theorem (lines 555–567): `somborIndex_ge_of_inBridgeClass`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_09993

open SimpleGraph

/-! ### 1. Pendant-Transfer Reduction for Non-Terminal Unicyclic Graphs -/

section UnicyclicReduction

private lemma exists_inBridgeClass_lt_of_not_terminal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (hG : InBridgeClass G n k) (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn3 : k ≤ n - 3)
    {u_init : V} {C_init : G.Walk u_init u_init}
    (hC_init : C_init.IsCycle) (hC_init_len : C_init.length = n - k)
    (hall_eq : ∀ ⦃u v : V⦄ (p₁ : G.Walk u u) (p₂ : G.Walk v v),
      p₁.IsCycle → p₂.IsCycle → p₁.edges.toFinset = p₂.edges.toFinset)
    (hnot_iso : ¬ Nonempty (G ≃g lollipopGraph n k)) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      InBridgeClass G' n k ∧ G'.somborIndex < G.somborIndex := by
  classical
  have hex_outside : ∃ w : V, w ∉ C_init.support := by
    by_contra hall_in
    push Not at hall_in
    have hsub : Finset.univ ⊆ C_init.support.tail.toFinset := by
      intro x _
      have hx := hall_in x
      rcases hC_eq : C_init with _ | @⟨_, c1, _, _, C_r⟩
      · exact absurd hC_eq hC_init.ne_nil
      · rw [hC_eq, Walk.support_cons, List.mem_cons] at hx
        rw [Walk.support_cons, List.tail_cons, List.mem_toFinset]
        rcases hx with rfl | h
        · exact Walk.end_mem_support C_r
        · exact h
    have hcard_le := Finset.card_le_card hsub
    have hlen_tail : C_init.support.tail.length = n - k := by
      have h1 := Walk.length_support C_init
      rw [hC_init_len] at h1
      rcases hC_eq : C_init with _ | @⟨_, c1, _, _, C_r⟩
      · exact absurd hC_eq hC_init.ne_nil
      · simp [hC_eq, Walk.support_cons] at h1 ⊢
        omega
    rw [Finset.card_univ, hG.card_eq, List.toFinset_card_of_nodup hC_init.support_nodup,
      hlen_tail] at hcard_le
    omega
  obtain ⟨w_out, hw_out_notC⟩ := hex_outside
  obtain ⟨p_out⟩ := hG.connected.preconnected u_init w_out
  have hex_root : ∃ u_root ∈ C_init.support, 3 ≤ G.degree u_root := by
    suffices h_step : ∀ {a b : V} (p : G.Walk a b),
        a ∈ C_init.support → b ∉ C_init.support →
        ∃ u_root ∈ C_init.support, ∃ y ∉ C_init.support, G.Adj u_root y by
      obtain ⟨u_root, hu_root, y, hy_notC, hadj_uy⟩ :=
        h_step p_out (Walk.start_mem_support C_init) hw_out_notC
      refine ⟨u_root, hu_root, ?_⟩
      let C_rot : G.Walk u_root u_root :=
        (C_init.dropUntil u_root hu_root).append (C_init.takeUntil u_root hu_root)
      obtain ⟨hC_rot, hC_rot_e⟩ := rotate_isCycle hC_init hu_root
      rcases hC_rot_eq : C_rot with _ | @⟨_, a, _, hadj_a, C_r⟩
      · exact absurd hC_rot_eq hC_rot.ne_nil
      · rcases hC_r_rev : C_r.reverse with _ | @⟨_, b, _, hadj_b, _⟩
        · have hnil : C_r = Walk.nil := by
            have := congrArg Walk.reverse hC_r_rev; simpa using this
          rw [hnil] at hC_rot_eq
          have h3 : 3 ≤ C_rot.length := hC_rot.three_le_length
          rw [hC_rot_eq, Walk.length_cons, Walk.length_nil] at h3
          omega
        · have ha_C : a ∈ C_init.support := by
            apply Walk.snd_mem_support_of_mem_edges C_init
            apply (hC_rot_e s(u_root, a)).mp
            change s(u_root, a) ∈ C_rot.edges
            rw [hC_rot_eq]
            simp
          have hb_C : b ∈ C_init.support := by
            have he_rev : s(u_root, b) ∈ C_r.reverse.edges := by simp [hC_r_rev]
            rw [Walk.edges_reverse, List.mem_reverse] at he_rev
            apply Walk.snd_mem_support_of_mem_edges C_init
            apply (hC_rot_e s(u_root, b)).mp
            change s(u_root, b) ∈ C_rot.edges
            rw [hC_rot_eq]
            simp [he_rev]
          have ha_ne_b : a ≠ b := by
            rintro rfl
            have htr : C_rot.IsTrail := hC_rot.isTrail
            rw [hC_rot_eq, Walk.isTrail_def, Walk.edges_cons, List.nodup_cons] at htr
            apply htr.1
            have he_rev : s(u_root, a) ∈ C_r.reverse.edges := by simp [hC_r_rev]
            rwa [Walk.edges_reverse, List.mem_reverse] at he_rev
          have hcard3 : 2 < (G.neighborFinset u_root).card := by
            rw [Finset.two_lt_card]
            exact ⟨a, (G.mem_neighborFinset u_root a).mpr hadj_a,
              b, (G.mem_neighborFinset u_root b).mpr hadj_b,
              y, (G.mem_neighborFinset u_root y).mpr hadj_uy,
              ha_ne_b, fun h ↦ hy_notC (h ▸ ha_C), fun h ↦ hy_notC (h ▸ hb_C)⟩
          rw [G.card_neighborFinset_eq_degree] at hcard3
          omega
    intro a b p
    induction p with
    | nil => intro ha hb; exact absurd ha hb
    | @cons x y z hxy _ ih =>
      intro hx hz
      by_cases hy : y ∈ C_init.support
      · exact ih hy hz
      · exact ⟨x, hx, y, hy, hxy⟩
  obtain ⟨u₀, hu₀_init, hdeg_u0_ge3⟩ := hex_root
  let C : G.Walk u₀ u₀ := (C_init.dropUntil u₀ hu₀_init).append (C_init.takeUntil u₀ hu₀_init)
  obtain ⟨hC, hC_edges_iff⟩ := rotate_isCycle hC_init hu₀_init
  have hC_len : C.length = n - k := by
    have hperm : C.edges.Perm C_init.edges :=
      (List.perm_ext_iff_of_nodup hC.isTrail.edges_nodup hC_init.isTrail.edges_nodup).mpr
        hC_edges_iff
    rw [← Walk.length_edges, hperm.length_eq, Walk.length_edges, hC_init_len]
  rcases hC_eq : C with _ | @⟨_, c_1, _, hadj_c0, C_rest⟩
  · exact absurd hC_eq hC.ne_nil
  · let e_C : Sym2 V := s(u₀, c_1)
    let T : SimpleGraph V := G.deleteEdges {e_C}
    have hC_cons : (Walk.cons hadj_c0 C_rest).IsCycle := hC_eq ▸ hC
    have hc1_C : c_1 ∈ C.support := by rw [hC_eq]; simp
    have hT : T.IsTree := delete_cycle_edge_isTree hG.connected hC_cons hall_eq
    have hT_deg_out : ∀ y ∉ C.support, T.degree y = G.degree y := by
      intro y hy
      rw [← T.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      congr 1
      ext z
      simp only [T, mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff,
        and_iff_left_iff_imp]
      rintro _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hy (h1 ▸ Walk.start_mem_support C)
      · exact hy (by simp [h1, hC_eq, Walk.support_cons])
    have hC_rest_T : ∀ e ∈ C_rest.edges, e ∈ T.edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        refine deleteEdges_adj.mpr ⟨C_rest.adj_of_mem_edges he, fun heq ↦ ?_⟩
        rw [Set.mem_singleton_iff] at heq
        dsimp only [e_C] at heq
        have htr : C.IsTrail := hC.isTrail
        rw [hC_eq, Walk.isTrail_def, Walk.edges_cons, List.nodup_cons] at htr
        exact htr.1 (heq ▸ he)
    let qC_T : T.Walk c_1 u₀ := C_rest.transfer T fun e he ↦ hC_rest_T e he
    have hqC_path : qC_T.IsPath := by
      have h1 : (Walk.cons hadj_c0 C_rest).IsCycle := hC_eq ▸ hC
      have h2 : C_rest.IsPath := by simpa using Walk.IsCycle.isPath_tail h1
      exact h2.transfer (fun e he ↦ hC_rest_T e he)
    have h_dist_eq_len : ∀ {a b : V} (p : T.Walk a b), p.IsPath → T.dist a b = p.length := by
      intro a b p hp
      obtain ⟨q', hq', hq'_len⟩ := (hT.connected.preconnected a b).exists_path_of_dist
      rw [← hq'_len, (hT.existsUnique_path a b).unique hq' hp]
    by_cases h_out3 : ∃ y ∉ C.support, 3 ≤ G.degree y
    · let S_out3 : Finset V := Finset.univ.filter fun y ↦ y ∉ C.support ∧ 3 ≤ G.degree y
      have hS_ne : S_out3.Nonempty := by
        obtain ⟨y, hy1, hy2⟩ := h_out3
        exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy1, hy2⟩⟩
      obtain ⟨x_s, hxs_mem, hxs_max⟩ :=
        Finset.exists_max_image S_out3 (fun y ↦ T.dist u₀ y) hS_ne
      obtain ⟨_, hxs_notC, hxs_deg3⟩ := Finset.mem_filter.mp hxs_mem
      have hxs_ne_u0 : x_s ≠ u₀ := fun h ↦ hxs_notC (h ▸ Walk.start_mem_support C)
      obtain ⟨p_u0_xs, hp_u0_xs_path, _⟩ := hT.existsUnique_path u₀ x_s
      generalize hp_rev : p_u0_xs.reverse = p_rev
      rcases p_rev with _ | @⟨_, x_prev, _, hadj_xp, p_to_u0⟩
      · exact absurd rfl hxs_ne_u0
      · have h_rev_path : (Walk.cons hadj_xp p_to_u0).IsPath := by
          rw [← hp_rev]; exact hp_u0_xs_path.reverse
        obtain ⟨hp_to_u0_path, hxs_not_p⟩ := (Walk.cons_isPath_iff hadj_xp p_to_u0).mp h_rev_path
        have hxs_T_deg3 : 3 ≤ T.degree x_s := by rw [hT_deg_out x_s hxs_notC]; exact hxs_deg3
        have hex_nb1 : ∃ w_1 ∈ T.neighborFinset x_s, w_1 ≠ x_prev := by
          have hcard2 : 1 < (T.neighborFinset x_s).card := by
            rw [T.card_neighborFinset_eq_degree]; omega
          obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hcard2
          by_cases h1 : a = x_prev
          · exact ⟨b, hb, fun h ↦ hab (h1.trans h.symm)⟩
          · exact ⟨a, ha, h1⟩
        obtain ⟨w_1, hw1_mem, hw1_ne_xp⟩ := hex_nb1
        have hex_nb2 : ∃ v_1 ∈ T.neighborFinset x_s, v_1 ≠ x_prev ∧ v_1 ≠ w_1 := by
          have hcard3 : 2 < (T.neighborFinset x_s).card := by
            rw [T.card_neighborFinset_eq_degree]; omega
          obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hcard3
          by_cases ha_ok : a ≠ x_prev ∧ a ≠ w_1
          · exact ⟨a, ha, ha_ok.1, ha_ok.2⟩
          · by_cases hb_ok : b ≠ x_prev ∧ b ≠ w_1
            · exact ⟨b, hb, hb_ok.1, hb_ok.2⟩
            · refine ⟨c, hc, ?_, ?_⟩ <;> intro h <;> subst h <;> simp_all
        obtain ⟨v_1, hv1_mem, hv1_ne_xp, hv1_ne_w1⟩ := hex_nb2
        rw [T.mem_neighborFinset] at hw1_mem hv1_mem
        have h_child_notC : ∀ z : V, T.Adj x_s z → z ≠ x_prev →
            z ∉ C.support ∧ T.dist u₀ z = T.dist u₀ x_s + 1 := by
          intro z hadj_z hz_ne_xp
          let pz : T.Walk u₀ z := (Walk.cons hadj_z.symm (Walk.cons hadj_xp p_to_u0)).reverse
          have hpz_path : pz.IsPath := by
            refine Walk.IsPath.reverse ((Walk.cons_isPath_iff hadj_z.symm _).mpr
              ⟨h_rev_path, ?_⟩)
            intro hm
            simp only [Walk.support_cons, List.mem_cons] at hm
            rcases hm with h1 | hm
            · exact (T.ne_of_adj hadj_z).symm h1
            · have h1 : (Walk.cons hadj_xp (p_to_u0.takeUntil z hm)).IsPath :=
                (Walk.cons_isPath_iff hadj_xp _).mpr ⟨hp_to_u0_path.takeUntil hm, fun hm2 ↦
                  hxs_not_p (Walk.support_takeUntil_subset_support p_to_u0 hm hm2)⟩
              have h2 : (Walk.cons hadj_z Walk.nil).IsPath := by
                simp [Walk.cons_isPath_iff, T.ne_of_adj hadj_z]
              have heq_p := (hT.existsUnique_path x_s z).unique h2 h1
              have hlen_e := congrArg Walk.length heq_p
              simp only [Walk.length_cons, Walk.length_nil] at hlen_e
              have hlen0 : (p_to_u0.takeUntil z hm).length = 0 := by omega
              rcases htu : p_to_u0.takeUntil z hm with _ | _
              · exact hz_ne_xp rfl
              · rw [htu] at hlen0; simp at hlen0
          have hdist_z : T.dist u₀ z = T.dist u₀ x_s + 1 := by
            rw [h_dist_eq_len pz hpz_path, h_dist_eq_len p_u0_xs hp_u0_xs_path]
            have hlen_rev := congrArg Walk.length hp_rev
            simp only [pz, Walk.length_reverse, Walk.length_cons] at hlen_rev ⊢
            omega
          refine ⟨fun hzC ↦ ?_, hdist_z⟩
          have hz_rest : z ∈ qC_T.support := by
            rw [Walk.support_transfer]
            rw [hC_eq, Walk.support_cons, List.mem_cons] at hzC
            rcases hzC with rfl | h
            · exact Walk.end_mem_support C_rest
            · exact h
          let q_to_z : T.Walk u₀ z := (qC_T.dropUntil z hz_rest).reverse
          have heq_pz := (hT.existsUnique_path u₀ z).unique hpz_path
            (hqC_path.dropUntil hz_rest).reverse
          have hxs_in_pz : x_s ∈ pz.support := by
            simp [pz, Walk.support_cons]
          rw [heq_pz] at hxs_in_pz
          have h1 : x_s ∈ qC_T.support :=
            Walk.support_dropUntil_subset_support qC_T hz_rest
              (by simpa [q_to_z, Walk.support_reverse] using hxs_in_pz)
          rw [Walk.support_transfer] at h1
          exact hxs_notC (by simp [hC_eq, Walk.support_cons, h1])
        obtain ⟨hw1_notC, _⟩ := h_child_notC w_1 hw1_mem hw1_ne_xp
        obtain ⟨hv1_notC, hv1_dist⟩ := h_child_notC v_1 hv1_mem hv1_ne_xp
        have hw1_deg2 : G.degree w_1 ≤ 2 := by
          by_contra hw1_3
          have hle := hxs_max w_1 (Finset.mem_filter.mpr ⟨Finset.mem_univ w_1, hw1_notC, by omega⟩)
          omega
        obtain ⟨v_leaf, v_prev, q_full, hq_path, hv1_in_q, hvl_ne_xs, hvl_T_deg1, hadj_vp,
          hvl_only_T, hvp_cases⟩ := exists_leaf_in_tree_branch hT hv1_mem
        have h_uniq_xs : ∀ {w : V}, T.Adj x_s w → w ∈ q_full.support → w = v_1 := by
          intro w hw_T hw_q
          rcases hq_c : q_full with _ | @⟨_, v1', _, hadj_v1', q_v1'⟩
          · exact absurd rfl hvl_ne_xs
          · have hq_cons_path : (Walk.cons hadj_v1' q_v1').IsPath := hq_c ▸ hq_path
            have h_first : ∀ {y : V}, T.Adj x_s y → y ∈ (Walk.cons hadj_v1' q_v1').support →
                v1' = y := by
              intro y hy_T hy_supp
              rw [Walk.support_cons, List.mem_cons] at hy_supp
              rcases hy_supp with hy_xs | hmem
              · exact absurd hy_xs (T.ne_of_adj hy_T).symm
              · have hcons_p := (Walk.cons_isPath_iff hadj_v1' q_v1').mp hq_cons_path
                have hp1 : (Walk.cons hadj_v1' (q_v1'.takeUntil y hmem)).IsPath :=
                  (Walk.cons_isPath_iff hadj_v1' _).mpr ⟨hcons_p.1.takeUntil hmem, fun hm ↦
                    hcons_p.2 (Walk.support_takeUntil_subset_support q_v1' hmem hm)⟩
                have hp2 : (Walk.cons hy_T Walk.nil).IsPath := by
                  simp [Walk.cons_isPath_iff, T.ne_of_adj hy_T]
                have heq_p := (hT.existsUnique_path x_s y).unique hp1 hp2
                have hlen_e := congrArg Walk.length heq_p
                simp only [Walk.length_cons, Walk.length_nil] at hlen_e
                have hlen0 : (q_v1'.takeUntil y hmem).length = 0 := by omega
                rcases htu : q_v1'.takeUntil y hmem with _ | _
                · rfl
                · rw [htu] at hlen0; simp at hlen0
            exact (h_first hw_T (hq_c ▸ hw_q)).symm.trans (h_first hv1_mem (hq_c ▸ hv1_in_q))
        have hq_all_far : ∀ (z : V) (hz : z ∈ q_full.support), z ≠ x_s →
            z ∉ C.support ∧ T.dist u₀ z = T.dist u₀ x_s + (q_full.takeUntil z hz).length := by
          intro z hz hzne
          have hp_take : (p_u0_xs.append (q_full.takeUntil z hz)).IsPath := by
            refine isPath_append_of_disjoint hp_u0_xs_path (hq_path.takeUntil hz) fun a ha1 ha2 ↦ ?_
            by_cases ha_xs : a = x_s
            · exact ha_xs
            · exfalso
              have heq_ax := (hT.existsUnique_path a x_s).unique (hp_u0_xs_path.dropUntil ha1)
                ((hq_path.takeUntil hz).takeUntil ha2).reverse
              have hv1_not_p : v_1 ∉ p_u0_xs.support := by
                intro hv1p
                have hdist_v1_le : T.dist u₀ v_1 ≤ T.dist u₀ x_s := by
                  rw [h_dist_eq_len (p_u0_xs.takeUntil v_1 hv1p) (hp_u0_xs_path.takeUntil hv1p),
                    h_dist_eq_len p_u0_xs hp_u0_xs_path]
                  exact Walk.length_takeUntil_le_length p_u0_xs hv1p
                omega
              rcases hq_cases : (q_full.takeUntil z hz).takeUntil a ha2 with
                _ | @⟨_, w0, _, hadj_w0, _⟩
              · exact ha_xs rfl
              · have hw0_in_q : w0 ∈ q_full.support :=
                  Walk.support_takeUntil_subset_support q_full hz
                    (Walk.support_takeUntil_subset_support (q_full.takeUntil z hz) ha2
                      (by rw [hq_cases]; simp [Walk.support_cons]))
                have hw0_eq_v1 : w0 = v_1 := h_uniq_xs hadj_w0 hw0_in_q
                subst w0
                have hv1_mem_h2 :
                    v_1 ∈ ((q_full.takeUntil z hz).takeUntil a ha2).reverse.support := by
                  rw [Walk.support_reverse, List.mem_reverse, hq_cases]
                  simp [Walk.support_cons]
                rw [← heq_ax] at hv1_mem_h2
                exact hv1_not_p (Walk.support_dropUntil_subset_support p_u0_xs ha1 hv1_mem_h2)
          have hdist_z : T.dist u₀ z = T.dist u₀ x_s + (q_full.takeUntil z hz).length := by
            rw [h_dist_eq_len _ hp_take, Walk.length_append, h_dist_eq_len p_u0_xs hp_u0_xs_path]
          refine ⟨fun hzC ↦ ?_, hdist_z⟩
          have hz_rest : z ∈ qC_T.support := by
            rw [Walk.support_transfer]
            rw [hC_eq, Walk.support_cons, List.mem_cons] at hzC
            rcases hzC with rfl | h
            · exact Walk.end_mem_support C_rest
            · exact h
          let q_to_z : T.Walk u₀ z := (qC_T.dropUntil z hz_rest).reverse
          have heq_pz := (hT.existsUnique_path u₀ z).unique hp_take
            (hqC_path.dropUntil hz_rest).reverse
          have hxs_in_pz : x_s ∈ (p_u0_xs.append (q_full.takeUntil z hz)).support := by
            rw [Walk.support_append, List.mem_append]
            exact Or.inl (Walk.end_mem_support p_u0_xs)
          rw [heq_pz] at hxs_in_pz
          have h1 : x_s ∈ qC_T.support :=
            Walk.support_dropUntil_subset_support qC_T hz_rest
              (by simpa [q_to_z, Walk.support_reverse] using hxs_in_pz)
          rw [Walk.support_transfer] at h1
          exact hxs_notC (by simp [hC_eq, Walk.support_cons, h1])
        obtain ⟨hvl_notC, _⟩ := hq_all_far v_leaf (Walk.end_mem_support q_full) hvl_ne_xs
        have hw1_not_q : w_1 ∉ q_full.support := by
          intro hw1_q
          rcases hq_cases : q_full with _ | @⟨_, v1', _, hadj_v1', q_v1'⟩
          · exact hvl_ne_xs rfl
          · have hv1'_eq : v1' = v_1 := h_uniq_xs hadj_v1'
              (hq_cases ▸ (by simp [Walk.support_cons] :
                v1' ∈ (Walk.cons hadj_v1' q_v1').support))
            subst v1'
            rw [hq_cases, Walk.support_cons, List.mem_cons] at hw1_q
            rcases hw1_q with h1 | hw1_qv1
            · exact absurd h1 (T.ne_of_adj hw1_mem).symm
            · have hcons_p := (Walk.cons_isPath_iff hadj_v1' q_v1').mp (hq_cases ▸ hq_path)
              have hp1 : (Walk.cons hadj_v1' (q_v1'.takeUntil w_1 hw1_qv1)).IsPath :=
                (Walk.cons_isPath_iff hadj_v1' _).mpr ⟨hcons_p.1.takeUntil hw1_qv1, fun hm ↦
                  hcons_p.2 (Walk.support_takeUntil_subset_support q_v1' hw1_qv1 hm)⟩
              have hp2 : (Walk.cons hw1_mem Walk.nil).IsPath := by
                simp [Walk.cons_isPath_iff, T.ne_of_adj hw1_mem]
              have heq_p := (hT.existsUnique_path x_s w_1).unique hp1 hp2
              have hlen_e := congrArg Walk.length heq_p
              simp only [Walk.length_cons, Walk.length_nil] at hlen_e
              have hlen0 : (q_v1'.takeUntil w_1 hw1_qv1).length = 0 := by omega
              rcases htu : q_v1'.takeUntil w_1 hw1_qv1 with _ | _
              · exact hv1_ne_w1 rfl
              · rw [htu] at hlen0; simp at hlen0
        have hvl_ne_w1 : v_leaf ≠ w_1 := fun h ↦ hw1_not_q (h ▸ Walk.end_mem_support q_full)
        have hnot_vl_w1_G : ¬ G.Adj v_leaf w_1 := by
          intro hadj_G
          have hadj_vw_T : T.Adj v_leaf w_1 := deleteEdges_adj.mpr ⟨hadj_G, fun heq ↦ by
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hvl_notC (by rw [h1]; exact Walk.start_mem_support C)
            · exact hvl_notC (by simp [h1, hC_eq, Walk.support_cons])⟩
          have hvp_eq := hvl_only_T w_1 hadj_vw_T
          subst hvp_eq
          have hp2 : (Walk.cons hw1_mem (Walk.cons hadj_vp Walk.nil)).IsPath := by
            simp [Walk.cons_isPath_iff, T.ne_of_adj hw1_mem, T.ne_of_adj hadj_vp, hvl_ne_xs.symm]
          have heq_p := (hT.existsUnique_path x_s v_leaf).unique hq_path hp2
          have hw1_in : w_1 ∈ (Walk.cons hw1_mem (Walk.cons hadj_vp Walk.nil)).support := by
            simp [Walk.support_cons]
          rw [← heq_p] at hw1_in
          exact hw1_not_q hw1_in
        have hvl_G_deg1 : G.degree v_leaf = 1 := by
          rw [← hT_deg_out v_leaf hvl_notC]; exact hvl_T_deg1
        have hvl_only_G : ∀ z, G.Adj v_leaf z → z = v_prev := by
          intro z hadj_Gz
          apply hvl_only_T
          refine deleteEdges_adj.mpr ⟨hadj_Gz, fun heq ↦ ?_⟩
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hvl_notC (by rw [h1]; exact Walk.start_mem_support C)
          · exact hvl_notC (by simp [h1, hC_eq, Walk.support_cons])
        have hC_cons_len : (Walk.cons hadj_c0 C_rest).length = n - k := by
          rw [← hC_eq]; exact hC_len
        refine ⟨pendantTransferSwitch G x_s v_leaf w_1, inferInstance,
          inBridgeClass_pendantTransferSwitch_of_tree_cut hG hC_cons hC_cons_len hall_eq
            hw1_mem q_full hq_path hw1_not_q hvl_ne_w1 hnot_vl_w1_G
            (hC_eq ▸ hvl_notC) (hC_eq ▸ hw1_notC), ?_⟩
        rcases hvp_cases with rfl | ⟨hvp_ne_xs, hvp_T_deg2⟩
        · exact somborIndex_pendantTransferSwitch_adj_leaf_lt G
            (deleteEdges_adj.mp hw1_mem).1 (deleteEdges_adj.mp hadj_vp).1
            hxs_deg3 hvl_G_deg1 hnot_vl_w1_G hvl_ne_xs.symm (T.ne_of_adj hw1_mem)
            hvl_ne_w1 hvl_only_G
        · have hvp_notC : v_prev ∉ C.support := by
            obtain ⟨p0, hp0, _⟩ := hT.existsUnique_path x_s v_prev
            have hvl_not_p0 : v_leaf ∉ p0.support := by
              intro hvl_p0
              let q_rev : T.Walk v_leaf x_s := (p0.takeUntil v_leaf hvl_p0).reverse
              have hvp_in_tu : v_prev ∈ (p0.takeUntil v_leaf hvl_p0).support := by
                rcases hqr : q_rev with _ | @⟨_, z, _, hadj_z, _⟩
                · exact absurd rfl hvl_ne_xs
                · have hz_eq : z = v_prev := hvl_only_T z hadj_z
                  have hz_in : v_prev ∈ q_rev.support := by
                    rw [hqr, ← hz_eq]; simp [Walk.support_cons]
                  simpa [q_rev, Walk.support_reverse] using hz_in
              have hp0_nodup :
                  ((p0.takeUntil v_leaf hvl_p0).append
                    (p0.dropUntil v_leaf hvl_p0)).support.Nodup := by
                rw [Walk.take_spec]; exact hp0.support_nodup
              rw [Walk.support_append, List.nodup_append] at hp0_nodup
              have hvp_in_tail : v_prev ∈ (p0.dropUntil v_leaf hvl_p0).support.tail := by
                have hend : v_prev ∈ (p0.dropUntil v_leaf hvl_p0).support := Walk.end_mem_support _
                rcases hdp : p0.dropUntil v_leaf hvl_p0 with _ | _
                · exact absurd rfl (T.ne_of_adj hadj_vp)
                · rw [hdp, Walk.support_cons, List.mem_cons] at hend
                  exact hend.resolve_left (T.ne_of_adj hadj_vp)
              exact hp0_nodup.2.2 v_prev hvp_in_tu v_prev hvp_in_tail rfl
            have hp_ext : (p0.append (Walk.cons hadj_vp Walk.nil)).IsPath :=
              isPath_append_of_disjoint hp0
                (by simp [Walk.cons_isPath_iff, T.ne_of_adj hadj_vp]) fun a ha1 ha2 ↦ by
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at ha2
                  rcases ha2 with rfl | rfl
                  · rfl
                  · exact absurd ha1 hvl_not_p0
            have heq_q := (hT.existsUnique_path x_s v_leaf).unique hq_path hp_ext
            have hvp_in_q : v_prev ∈ q_full.support := by rw [heq_q]; simp
            exact (hq_all_far v_prev hvp_in_q hvp_ne_xs).1
          have hvp_G_deg2 : 2 ≤ G.degree v_prev := by
            rw [← hT_deg_out v_prev hvp_notC]; exact hvp_T_deg2
          exact somborIndex_pendantTransferSwitch_of_deg_le_two_lt G
            (deleteEdges_adj.mp hw1_mem).1 (deleteEdges_adj.mp hadj_vp).1
            hxs_deg3 hvl_G_deg1 hvp_G_deg2 hw1_deg2 hnot_vl_w1_G
            hvl_ne_xs.symm (T.ne_of_adj hw1_mem) hvl_ne_w1 hvp_ne_xs hvl_only_G
    · push Not at h_out3
      have h_out_deg2 : ∀ y ∉ C.support, G.degree y ≤ 2 := fun y hy ↦ by
        have := h_out3 y hy; omega
      by_cases hu0_4 : 4 ≤ G.degree u₀
      · obtain ⟨v_1, w_1, hv1_ne_w1, hv1_notC, hw1_notC, hadj_u0_v1, hadj_u0_w1⟩ :=
          exists_two_neighbors_outside_cycle_of_four_le_degree hC hall_eq
            (Walk.start_mem_support C) hu0_4
        have hv1_T : T.Adj u₀ v_1 := deleteEdges_adj.mpr ⟨hadj_u0_v1, fun heq ↦ by
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
          rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hv1_notC (h2 ▸ hc1_C)
          · exact absurd h1 (G.ne_of_adj hadj_c0)⟩
        have hw1_T : T.Adj u₀ w_1 := deleteEdges_adj.mpr ⟨hadj_u0_w1, fun heq ↦ by
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
          rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hw1_notC (h2 ▸ hc1_C)
          · exact absurd h1 (G.ne_of_adj hadj_c0)⟩
        obtain ⟨v_leaf, v_prev, q_full, hq_path, hv1_in_q, hvl_ne_u0, hvl_T_deg1, hadj_vp,
          hvl_only_T, hvp_cases⟩ := exists_leaf_in_tree_branch hT hv1_T
        have h_uniq_step : ∀ {w : V}, T.Adj u₀ w → w ∈ q_full.support → w = v_1 := by
          intro w hw_T hw_q
          rcases hq_c : q_full with _ | @⟨_, v1', _, hadj_v1', q_r⟩
          · exact absurd rfl hvl_ne_u0
          · have hq_cons_path : (Walk.cons hadj_v1' q_r).IsPath := hq_c ▸ hq_path
            have h_first : ∀ {y : V}, T.Adj u₀ y → y ∈ (Walk.cons hadj_v1' q_r).support →
                v1' = y := by
              intro y hy_T hy_supp
              rw [Walk.support_cons, List.mem_cons] at hy_supp
              rcases hy_supp with hy_u0 | hm
              · exact absurd hy_u0 (T.ne_of_adj hy_T).symm
              · have hcons_p := (Walk.cons_isPath_iff hadj_v1' q_r).mp hq_cons_path
                have hp1 : (Walk.cons hadj_v1' (q_r.takeUntil y hm)).IsPath :=
                  (Walk.cons_isPath_iff hadj_v1' _).mpr ⟨hcons_p.1.takeUntil hm, fun hm2 ↦
                    hcons_p.2 (Walk.support_takeUntil_subset_support q_r hm hm2)⟩
                have hp2 : (Walk.cons hy_T Walk.nil).IsPath := by
                  simp [Walk.cons_isPath_iff, T.ne_of_adj hy_T]
                have heq := (hT.existsUnique_path u₀ y).unique hp1 hp2
                have hlen_e := congrArg Walk.length heq
                simp only [Walk.length_cons, Walk.length_nil] at hlen_e
                have hlen0 : (q_r.takeUntil y hm).length = 0 := by omega
                rcases htu2 : q_r.takeUntil y hm with _ | _
                · rfl
                · rw [htu2] at hlen0; simp at hlen0
            exact (h_first hw_T (hq_c ▸ hw_q)).symm.trans (h_first hv1_T (hq_c ▸ hv1_in_q))
        have hq_out_C : ∀ z ∈ q_full.support, z ≠ u₀ → z ∉ C.support := by
          intro z hz hzne hzC
          have hz_rest : z ∈ qC_T.support := by
            rw [Walk.support_transfer]
            rw [hC_eq, Walk.support_cons, List.mem_cons] at hzC
            exact hzC.resolve_left hzne
          let q_to_z : T.Walk u₀ z := (qC_T.dropUntil z hz_rest).reverse
          have heq_q := (hT.existsUnique_path u₀ z).unique
            (hq_path.takeUntil hz) (hqC_path.dropUntil hz_rest).reverse
          rcases htu : q_full.takeUntil z hz with _ | @⟨_, v1', _, hadj_v1', _⟩
          · exact hzne rfl
          · have hv1'_in_q : v1' ∈ q_full.support :=
              Walk.support_takeUntil_subset_support q_full hz
                (by rw [htu]; simp [Walk.support_cons])
            have hv1'_eq : v1' = v_1 := h_uniq_step hadj_v1' hv1'_in_q
            subst v1'
            have hv1_in_qz : v_1 ∈ q_to_z.support := by
              dsimp only [q_to_z]; rw [← heq_q, htu]; simp [Walk.support_cons]
            have h1 : v_1 ∈ qC_T.support :=
              Walk.support_dropUntil_subset_support qC_T hz_rest
                (by simpa [q_to_z, Walk.support_reverse] using hv1_in_qz)
            rw [Walk.support_transfer] at h1
            apply hv1_notC
            change v_1 ∈ C.support
            rw [hC_eq, Walk.support_cons]
            exact List.mem_cons_of_mem _ h1
        have hvl_notC : v_leaf ∉ C.support :=
          hq_out_C v_leaf (Walk.end_mem_support q_full) hvl_ne_u0
        have hw1_not_q : w_1 ∉ q_full.support := by
          intro hw1_q
          by_cases hw1_u0 : w_1 = u₀
          · exact (G.ne_of_adj hadj_u0_w1).symm hw1_u0
          · have heq := (hT.existsUnique_path u₀ w_1).unique (hq_path.takeUntil hw1_q)
              (by simp [Walk.cons_isPath_iff, T.ne_of_adj hw1_T] :
                (Walk.cons hw1_T Walk.nil).IsPath)
            have hlen_e := congrArg Walk.length heq
            simp only [Walk.length_cons, Walk.length_nil] at hlen_e
            have hlen1 : (q_full.takeUntil w_1 hw1_q).length = 1 := by omega
            rcases hq_c : q_full with _ | @⟨_, v1', _, hadj_v1', q_r⟩
            · exact hvl_ne_u0 rfl
            · have hv1'_eq : v1' = v_1 := h_uniq_step hadj_v1'
                (hq_c ▸ (by simp [Walk.support_cons] : v1' ∈ (Walk.cons hadj_v1' q_r).support))
              subst hv1'_eq
              have hw1_qr : w_1 ∈ q_r.support := by
                rw [hq_c, Walk.support_cons, List.mem_cons] at hw1_q
                rcases hw1_q with h1 | hw1_q
                · exact absurd h1 hw1_u0
                · exact hw1_q
              have htu_eq : q_full.takeUntil w_1 hw1_q =
                  Walk.cons hadj_v1' (q_r.takeUntil w_1 hw1_qr) := by
                subst hq_c
                dsimp only [Walk.takeUntil]
                rw [dite_eq_right (Ne.symm hw1_u0)]
              rw [htu_eq, Walk.length_cons] at hlen1
              have hlen0 : (q_r.takeUntil w_1 hw1_qr).length = 0 := by omega
              rcases htu3 : q_r.takeUntil w_1 hw1_qr with _ | _
              · exact hv1_ne_w1 rfl
              · rw [htu3] at hlen0; simp at hlen0
        have hvl_ne_w1 : v_leaf ≠ w_1 := fun h ↦ hw1_not_q (h ▸ Walk.end_mem_support q_full)
        have hnot_vl_w1_G : ¬ G.Adj v_leaf w_1 := by
          intro hadj_vw
          have hadj_vw_T : T.Adj v_leaf w_1 := deleteEdges_adj.mpr ⟨hadj_vw, fun heq ↦ by
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hvl_notC (by rw [h1]; exact Walk.start_mem_support C)
            · exact hvl_notC (by simp [h1, hC_eq, Walk.support_cons])⟩
          have hvp_eq := hvl_only_T w_1 hadj_vw_T
          subst hvp_eq
          have hp2 : (Walk.cons hw1_T (Walk.cons hadj_vp Walk.nil)).IsPath := by
            simp [Walk.cons_isPath_iff, T.ne_of_adj hw1_T, T.ne_of_adj hadj_vp, hvl_ne_u0.symm]
          have heq := (hT.existsUnique_path u₀ v_leaf).unique hq_path hp2
          have hw1_in : w_1 ∈ (Walk.cons hw1_T (Walk.cons hadj_vp Walk.nil)).support := by
            simp [Walk.support_cons]
          rw [← heq] at hw1_in
          exact hw1_not_q hw1_in
        have hvl_G_deg1 : G.degree v_leaf = 1 := by
          rw [← hT_deg_out v_leaf hvl_notC]; exact hvl_T_deg1
        have hvl_only_G : ∀ z, G.Adj v_leaf z → z = v_prev := by
          intro z hadj_Gz
          apply hvl_only_T
          refine deleteEdges_adj.mpr ⟨hadj_Gz, fun heq ↦ ?_⟩
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hvl_notC (by rw [h1]; exact Walk.start_mem_support C)
          · exact hvl_notC (by simp [h1, hC_eq, Walk.support_cons])
        have hC_cons_len : (Walk.cons hadj_c0 C_rest).length = n - k := by
          rw [← hC_eq]; exact hC_len
        refine ⟨pendantTransferSwitch G u₀ v_leaf w_1, inferInstance,
          inBridgeClass_pendantTransferSwitch_of_tree_cut hG hC_cons hC_cons_len hall_eq
            hw1_T q_full hq_path hw1_not_q hvl_ne_w1 hnot_vl_w1_G
            (by rw [← hC_eq]; exact hvl_notC) (by rw [← hC_eq]; exact hw1_notC), ?_⟩
        rcases hvp_cases with rfl | ⟨hvp_ne_u0, hvp_T_deg2⟩
        · exact somborIndex_pendantTransferSwitch_adj_leaf_lt G
            hadj_u0_w1 (deleteEdges_adj.mp hadj_vp).1
            (by omega) hvl_G_deg1 hnot_vl_w1_G hvl_ne_u0.symm (G.ne_of_adj hadj_u0_w1)
            hvl_ne_w1 hvl_only_G
        · have hvp_notC : v_prev ∉ C.support := by
            obtain ⟨p0, hp0, _⟩ := hT.existsUnique_path u₀ v_prev
            have hvl_not_p0 : v_leaf ∉ p0.support := by
              generalize hqr : q_full.reverse = q_rev
              rcases q_rev with _ | @⟨_, w_prev, _, hadj_w, q_rest⟩
              · exact absurd rfl hvl_ne_u0
              · have hw_eq : w_prev = v_prev := hvl_only_T w_prev hadj_w
                subst w_prev
                have h_cons_p : (Walk.cons hadj_w q_rest).IsPath := by
                  rw [← hqr]; exact hq_path.reverse
                obtain ⟨hq_rest_p, hvl_not_qrest⟩ :=
                  (Walk.cons_isPath_iff hadj_w q_rest).mp h_cons_p
                have heq_p0 := (hT.existsUnique_path u₀ v_prev).unique hp0 hq_rest_p.reverse
                rw [heq_p0, Walk.support_reverse, List.mem_reverse]
                exact hvl_not_qrest
            have hp_ext : (p0.append (Walk.cons hadj_vp Walk.nil)).IsPath :=
              isPath_append_of_disjoint hp0
                (by simp [Walk.cons_isPath_iff, T.ne_of_adj hadj_vp]) fun a ha1 ha2 ↦ by
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at ha2
                  rcases ha2 with rfl | rfl
                  · rfl
                  · exact absurd ha1 hvl_not_p0
            have heq_q := (hT.existsUnique_path u₀ v_leaf).unique hq_path hp_ext
            have hvp_in_q : v_prev ∈ q_full.support := by rw [heq_q]; simp
            exact hq_out_C v_prev hvp_in_q hvp_ne_u0
          have hvp_G_deg2 : 2 ≤ G.degree v_prev := by
            rw [← hT_deg_out v_prev hvp_notC]; exact hvp_T_deg2
          exact somborIndex_pendantTransferSwitch_of_deg_le_two_lt G
            hadj_u0_w1 (deleteEdges_adj.mp hadj_vp).1
            (by omega) hvl_G_deg1 hvp_G_deg2 (h_out_deg2 w_1 hw1_notC) hnot_vl_w1_G
            hvl_ne_u0.symm (G.ne_of_adj hadj_u0_w1) hvl_ne_w1 hvp_ne_u0 hvl_only_G
      · have hdeg_u0_eq3 : G.degree u₀ = 3 := by omega
        by_cases h_other_C3 : ∃ x_2 ∈ C.support, x_2 ≠ u₀ ∧ 3 ≤ G.degree x_2
        · obtain ⟨x_2, hx2_C, hx2_ne_u0, hx2_deg3⟩ := h_other_C3
          obtain ⟨v_1, hv1_notC, hadj_u0_v1⟩ :=
            exists_neighbor_outside_cycle_of_three_le_degree hC hall_eq
              (Walk.start_mem_support C) hdeg_u0_ge3
          obtain ⟨w_1, hw1_notC, hadj_x2_w1⟩ :=
            exists_neighbor_outside_cycle_of_three_le_degree hC hall_eq hx2_C hx2_deg3
          have hv1_T : T.Adj u₀ v_1 := deleteEdges_adj.mpr ⟨hadj_u0_v1, fun heq ↦ by
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
            rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hv1_notC (h2 ▸ hc1_C)
            · exact absurd h1 (G.ne_of_adj hadj_c0)⟩
          have hw1_T : T.Adj x_2 w_1 := deleteEdges_adj.mpr ⟨hadj_x2_w1, fun heq ↦ by
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
            rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact hw1_notC (h2 ▸ hc1_C)
            · exact hw1_notC (h2.symm ▸ Walk.start_mem_support C)⟩
          obtain ⟨v_leaf, v_prev, q_u0_vl, hq_u0_path, hv1_in_q, hvl_ne_u0, hvl_T_deg1, hadj_vp,
            hvl_only_T, hvp_cases⟩ := exists_leaf_in_tree_branch hT hv1_T
          have hx2_rest : x_2 ∈ qC_T.support := by
            rw [Walk.support_transfer]
            rw [hC_eq, Walk.support_cons, List.mem_cons] at hx2_C
            exact hx2_C.resolve_left hx2_ne_u0
          let p_x2_u0 : T.Walk x_2 u₀ := qC_T.dropUntil x_2 hx2_rest
          have hpx2_path : p_x2_u0.IsPath := hqC_path.dropUntil hx2_rest
          have hq_u0_out_C : ∀ z ∈ q_u0_vl.support, z ≠ u₀ → z ∉ C.support := by
            intro z hz hzne hzC
            have hz_rest : z ∈ qC_T.support := by
              rw [Walk.support_transfer]
              rw [hC_eq, Walk.support_cons, List.mem_cons] at hzC
              exact hzC.resolve_left hzne
            let q_to_z : T.Walk u₀ z := (qC_T.dropUntil z hz_rest).reverse
            have heq_q := (hT.existsUnique_path u₀ z).unique
              (hq_u0_path.takeUntil hz) (hqC_path.dropUntil hz_rest).reverse
            rcases htu : q_u0_vl.takeUntil z hz with _ | @⟨_, v1', _, hadj_v1', _⟩
            · exact hzne rfl
            · have hv1'_in_q : v1' ∈ q_u0_vl.support :=
                Walk.support_takeUntil_subset_support q_u0_vl hz
                  (by rw [htu]; simp [Walk.support_cons])
              have hv1'_eq : v1' = v_1 := by
                rcases hq_c : q_u0_vl with _ | @⟨_, v1'', _, hadj_v1'', q_r⟩
                · exact absurd rfl hvl_ne_u0
                · have hq_cons_path : (Walk.cons hadj_v1'' q_r).IsPath := hq_c ▸ hq_u0_path
                  have h_first : ∀ {y : V}, T.Adj u₀ y →
                      y ∈ (Walk.cons hadj_v1'' q_r).support → v1'' = y := by
                    intro y hy_T hy_supp
                    rw [Walk.support_cons, List.mem_cons] at hy_supp
                    rcases hy_supp with hy_u0 | hm
                    · exact absurd hy_u0 (T.ne_of_adj hy_T).symm
                    · have hcons_p := (Walk.cons_isPath_iff hadj_v1'' q_r).mp hq_cons_path
                      have hp1 : (Walk.cons hadj_v1'' (q_r.takeUntil y hm)).IsPath :=
                        (Walk.cons_isPath_iff hadj_v1'' _).mpr ⟨hcons_p.1.takeUntil hm,
                          fun hm2 ↦ hcons_p.2 (Walk.support_takeUntil_subset_support q_r hm hm2)⟩
                      have hp2 : (Walk.cons hy_T Walk.nil).IsPath := by
                        simp [Walk.cons_isPath_iff, T.ne_of_adj hy_T]
                      have heq := (hT.existsUnique_path u₀ y).unique hp1 hp2
                      have hlen_e := congrArg Walk.length heq
                      simp only [Walk.length_cons, Walk.length_nil] at hlen_e
                      have hlen0 : (q_r.takeUntil y hm).length = 0 := by omega
                      rcases htu2 : q_r.takeUntil y hm with _ | _
                      · rfl
                      · rw [htu2] at hlen0; simp at hlen0
                  exact (h_first hadj_v1' (hq_c ▸ hv1'_in_q)).symm.trans
                    (h_first hv1_T (hq_c ▸ hv1_in_q))
              subst v1'
              have hv1_in_qz : v_1 ∈ q_to_z.support := by
                dsimp only [q_to_z]; rw [← heq_q, htu]; simp [Walk.support_cons]
              have h1 : v_1 ∈ qC_T.support :=
                Walk.support_dropUntil_subset_support qC_T hz_rest
                  (by simpa [q_to_z, Walk.support_reverse] using hv1_in_qz)
              rw [Walk.support_transfer] at h1
              apply hv1_notC
              change v_1 ∈ C.support
              rw [hC_eq, Walk.support_cons]
              exact List.mem_cons_of_mem _ h1
          have hvl_notC : v_leaf ∉ C.support :=
            hq_u0_out_C v_leaf (Walk.end_mem_support q_u0_vl) hvl_ne_u0
          let q_full : T.Walk x_2 v_leaf := p_x2_u0.append q_u0_vl
          have hq_full_path : q_full.IsPath :=
            isPath_append_of_disjoint hpx2_path hq_u0_path fun a ha1 ha2 ↦ by
              by_contra ha_ne
              have h1 : a ∈ qC_T.support :=
                Walk.support_dropUntil_subset_support qC_T hx2_rest ha1
              rw [Walk.support_transfer] at h1
              exact hq_u0_out_C a ha2 ha_ne (by simp [hC_eq, h1])
          have hw1_not_q : w_1 ∉ q_full.support := by
            intro hw1_q
            rw [Walk.support_append, List.mem_append] at hw1_q
            rcases hw1_q with hw1_p | hw1_u0q_tail
            · have h1 : w_1 ∈ qC_T.support :=
                Walk.support_dropUntil_subset_support qC_T hx2_rest hw1_p
              rw [Walk.support_transfer] at h1
              apply hw1_notC
              change w_1 ∈ C.support
              rw [hC_eq, Walk.support_cons]
              exact List.mem_cons_of_mem _ h1
            · have hw1_u0q : w_1 ∈ q_u0_vl.support := List.mem_of_mem_tail hw1_u0q_tail
              by_cases hw1_u0 : w_1 = u₀
              · exact hw1_notC (by rw [hw1_u0]; exact Walk.start_mem_support C)
              · exfalso
                have hp1 : (p_x2_u0.append (q_u0_vl.takeUntil w_1 hw1_u0q)).IsPath :=
                  isPath_append_of_disjoint hpx2_path (hq_u0_path.takeUntil hw1_u0q)
                    fun a ha1 ha2 ↦ by
                      by_contra ha_ne
                      have h1 : a ∈ qC_T.support :=
                        Walk.support_dropUntil_subset_support qC_T hx2_rest ha1
                      rw [Walk.support_transfer] at h1
                      exact hq_u0_out_C a
                        (Walk.support_takeUntil_subset_support q_u0_vl hw1_u0q ha2) ha_ne
                        (by simp [hC_eq, h1])
                have hp2 : (Walk.cons hw1_T Walk.nil).IsPath := by
                  simp [Walk.cons_isPath_iff, T.ne_of_adj hw1_T]
                have heq := (hT.existsUnique_path x_2 w_1).unique hp1 hp2
                have hlen_e := congrArg Walk.length heq
                rw [Walk.length_append, Walk.length_cons, Walk.length_nil] at hlen_e
                have hpx2_pos : 1 ≤ p_x2_u0.length := by
                  rcases hp_c : p_x2_u0 with _ | _
                  · exact absurd rfl hx2_ne_u0
                  · simp
                have htake_pos : 1 ≤ (q_u0_vl.takeUntil w_1 hw1_u0q).length := by
                  rcases ht_c : q_u0_vl.takeUntil w_1 hw1_u0q with _ | _
                  · exact absurd rfl hw1_u0
                  · simp
                omega
          have hvl_ne_w1 : v_leaf ≠ w_1 := fun h ↦ hw1_not_q (h ▸ Walk.end_mem_support q_full)
          have hnot_vl_w1_G : ¬ G.Adj v_leaf w_1 := by
            intro hadj_vw
            have hadj_vw_T : T.Adj v_leaf w_1 := deleteEdges_adj.mpr ⟨hadj_vw, fun heq ↦ by
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hvl_notC (by rw [h1]; exact Walk.start_mem_support C)
              · exact hvl_notC (by simp [h1, hC_eq])⟩
            have hvp_eq := hvl_only_T w_1 hadj_vw_T
            subst hvp_eq
            have h_adj_path : (Walk.cons hw1_T (Walk.cons hadj_vp Walk.nil)).IsPath := by
              simp [Walk.cons_isPath_iff, T.ne_of_adj hw1_T, T.ne_of_adj hadj_vp,
                show x_2 ≠ v_leaf from fun h ↦ hvl_notC (h ▸ hx2_C)]
            have heq := (hT.existsUnique_path x_2 v_leaf).unique hq_full_path h_adj_path
            have hw1_in : w_1 ∈ (Walk.cons hw1_T (Walk.cons hadj_vp Walk.nil)).support := by
              simp [Walk.support_cons]
            rw [← heq] at hw1_in
            exact hw1_not_q hw1_in
          have hvl_G_deg1 : G.degree v_leaf = 1 := by
            rw [← hT_deg_out v_leaf hvl_notC]; exact hvl_T_deg1
          have hvl_only_G : ∀ z, G.Adj v_leaf z → z = v_prev := by
            intro z hadj_Gz
            apply hvl_only_T
            refine deleteEdges_adj.mpr ⟨hadj_Gz, fun heq ↦ ?_⟩
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hvl_notC (by rw [h1]; exact Walk.start_mem_support C)
            · exact hvl_notC (by simp [h1, hC_eq])
          have hvp_ne_x2 : v_prev ≠ x_2 := by
            intro h
            subst h
            have hp2 : (Walk.cons hadj_vp Walk.nil).IsPath := by
              simp [Walk.cons_isPath_iff, T.ne_of_adj hadj_vp]
            have heq := (hT.existsUnique_path v_prev v_leaf).unique hq_full_path hp2
            have hlen_e := congrArg Walk.length heq
            simp only [q_full, Walk.length_append, Walk.length_cons, Walk.length_nil] at hlen_e
            have hpx2_pos : 1 ≤ p_x2_u0.length := by
              rcases hp_c : p_x2_u0 with _ | _
              · exact absurd rfl hx2_ne_u0
              · simp
            have hqu0_pos : 1 ≤ q_u0_vl.length := by
              rcases hq_c : q_u0_vl with _ | _
              · exact absurd rfl hvl_ne_u0
              · simp
            omega
          have hvp_G_deg2 : 2 ≤ G.degree v_prev := by
            rcases hvp_cases with rfl | ⟨hvp_ne_u0, hvp_T_deg2⟩
            · omega
            · have hvp_notC : v_prev ∉ C.support := by
                obtain ⟨p0, hp0, _⟩ := hT.existsUnique_path u₀ v_prev
                have hvl_not_p0 : v_leaf ∉ p0.support := by
                  generalize hqr : q_u0_vl.reverse = q_rev
                  rcases q_rev with _ | @⟨_, w_prev, _, hadj_w, q_rest⟩
                  · exact absurd rfl hvl_ne_u0
                  · have hw_eq : w_prev = v_prev := hvl_only_T w_prev hadj_w
                    subst w_prev
                    have h_cons_p : (Walk.cons hadj_w q_rest).IsPath := by
                      rw [← hqr]; exact hq_u0_path.reverse
                    obtain ⟨hq_rest_p, hvl_not_qrest⟩ :=
                      (Walk.cons_isPath_iff hadj_w q_rest).mp h_cons_p
                    have heq_p0 := (hT.existsUnique_path u₀ v_prev).unique hp0 hq_rest_p.reverse
                    rw [heq_p0, Walk.support_reverse, List.mem_reverse]
                    exact hvl_not_qrest
                have hp_ext : (p0.append (Walk.cons hadj_vp Walk.nil)).IsPath :=
                  isPath_append_of_disjoint hp0
                    (by simp [Walk.cons_isPath_iff, T.ne_of_adj hadj_vp])
                    fun a ha1 ha2 ↦ by
                      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                        List.not_mem_nil, or_false] at ha2
                      rcases ha2 with rfl | rfl
                      · rfl
                      · exact absurd ha1 hvl_not_p0
                have heq_q := (hT.existsUnique_path u₀ v_leaf).unique hq_u0_path hp_ext
                have hvp_in_q : v_prev ∈ q_u0_vl.support := by rw [heq_q]; simp
                exact hq_u0_out_C v_prev hvp_in_q hvp_ne_u0
              rw [← hT_deg_out v_prev hvp_notC]; exact hvp_T_deg2
          have hC_cons_len : (Walk.cons hadj_c0 C_rest).length = n - k := by
            rw [← hC_eq]; exact hC_len
          refine ⟨pendantTransferSwitch G x_2 v_leaf w_1, inferInstance,
            inBridgeClass_pendantTransferSwitch_of_tree_cut hG hC_cons hC_cons_len hall_eq
              hw1_T q_full hq_full_path hw1_not_q hvl_ne_w1 hnot_vl_w1_G
              (by rw [← hC_eq]; exact hvl_notC) (by rw [← hC_eq]; exact hw1_notC), ?_⟩
          exact somborIndex_pendantTransferSwitch_of_deg_le_two_lt G
            hadj_x2_w1 (deleteEdges_adj.mp hadj_vp).1
            hx2_deg3 hvl_G_deg1 hvp_G_deg2 (h_out_deg2 w_1 hw1_notC) hnot_vl_w1_G
            (fun h ↦ hvl_notC (h ▸ hx2_C)) (G.ne_of_adj hadj_x2_w1) hvl_ne_w1
            hvp_ne_x2 hvl_only_G
        · push Not at h_other_C3
          have hdeg_C_eq2 : ∀ z ∈ C.support, z ≠ u₀ → G.degree z = 2 := by
            intro z hz hzne
            have hle := h_other_C3 z hz hzne
            have hge := two_le_degree_of_mem_cycle hC hz
            omega
          exfalso
          exact hnot_iso (nonempty_iso_lollipopGraph_of_unicyclic_terminal
            hG hn hk1 hkn3 hC hC_len hall_eq hdeg_u0_eq3 hdeg_C_eq2 h_out_deg2)

end UnicyclicReduction

/-! ### 2. Theorems 3 & 4 and Section 4 Main Theorem -/

section BridgeExtremalMainTheorems

/-- Piecewise sharp lower bound on `SO(G)` for $G \in \mathbb{B}_n^k$ (`Sombor-index--R0.tex`
lines 558–565). -/
noncomputable def bridgeClassLowerBound (n k : ℕ) : ℝ :=
  if k = 0 then Real.sqrt 8 * (n : ℝ)
  else if k = 1 then 2 * ((n : ℝ) - 3) * Real.sqrt 2 + Real.sqrt 10 + 2 * Real.sqrt 13
  else if k ≤ n - 3 then 2 * ((n : ℝ) - 4) * Real.sqrt 2 + Real.sqrt 5 + 3 * Real.sqrt 13
  else 2 * ((n : ℝ) - 3) * Real.sqrt 2 + 2 * Real.sqrt 5

private lemma exists_min_inBridgeClass {V : Type*} [Fintype V]
    (G : SimpleGraph V) {n k : ℕ} (hG : InBridgeClass G n k) :
    ∃ (G0 : SimpleGraph V) (_ : DecidableRel G0.Adj),
      InBridgeClass G0 n k ∧
      ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
        InBridgeClass G' n k → G0.somborIndex ≤ G'.somborIndex := by
  classical
  let ClassFin : Finset (SimpleGraph V) := Finset.univ.filter fun H ↦ InBridgeClass H n k
  have hne : ClassFin.Nonempty := ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩⟩
  obtain ⟨G0, hG0_mem, hG0_min⟩ := Finset.exists_min_image ClassFin
    (fun H ↦ @SimpleGraph.somborIndex V _ H (Classical.decRel H.Adj)) hne
  refine ⟨G0, inferInstance, (Finset.mem_filter.mp hG0_mem).2, fun G' _ hG' ↦ ?_⟩
  have hle := hG0_min G' (Finset.mem_filter.mpr ⟨Finset.mem_univ G', hG'⟩)
  convert hle using 2

/-- **Theorem 3**: If $G \in \mathbb{B}_n^1$ ($n \ge 4$), then
$SO(G) \ge 2(n - 3)\sqrt{2} + \sqrt{10} + 2\sqrt{13}$, with equality if and only if
$G \cong \mathbb{P}_n^1$. -/
theorem somborIndex_ge_of_one_bridge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : 4 ≤ n)
    (hG : InBridgeClass G n 1) :
    2 * ((n : ℝ) - 3) * Real.sqrt 2 + Real.sqrt 10 + 2 * Real.sqrt 13 ≤ G.somborIndex ∧
    (G.somborIndex = 2 * ((n : ℝ) - 3) * Real.sqrt 2 + Real.sqrt 10 + 2 * Real.sqrt 13 ↔
      Nonempty (G ≃g lollipopGraph n 1)) := by
  classical
  obtain ⟨G0, inst0, hG0, hG0_min⟩ := exists_min_inBridgeClass G hG
  have hG0_iso : Nonempty (G0 ≃g lollipopGraph n 1) := by
    by_contra hnot_iso
    obtain ⟨_, ⟨u₀, C, hC, hC_len, hall_C⟩, _⟩ :=
      existsUnique_cycle_length_sub_of_min_somborIndex G0 hG0 (by omega) hG0_min
    have hall_eq : ∀ ⦃u v : V⦄ (p₁ : G0.Walk u u) (p₂ : G0.Walk v v),
        p₁.IsCycle → p₂.IsCycle → p₁.edges.toFinset = p₂.edges.toFinset :=
      fun u v p₁ p₂ hp₁ hp₂ ↦ (hall_C p₁ hp₁).trans (hall_C p₂ hp₂).symm
    obtain ⟨G', inst', hG', hlt⟩ := exists_inBridgeClass_lt_of_not_terminal
      hG0 (by omega) (by norm_num) (by omega) hC hC_len hall_eq hnot_iso
    have hge := hG0_min G' hG'
    linarith
  obtain ⟨e0⟩ := hG0_iso
  have hG0_val :
      G0.somborIndex = 2 * ((n : ℝ) - 3) * Real.sqrt 2 + Real.sqrt 10 + 2 * Real.sqrt 13 := by
    rw [e0.somborIndex_eq, somborIndex_lollipopGraph_one hn,
      Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hlb : 2 * ((n : ℝ) - 3) * Real.sqrt 2 + Real.sqrt 10 + 2 * Real.sqrt 13 ≤ G.somborIndex := by
    rw [← hG0_val]
    exact hG0_min G hG
  refine ⟨hlb, ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ ?_⟩⟩
  · by_contra hnot_iso
    have hG_is_min : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
        InBridgeClass G' n 1 → G.somborIndex ≤ G'.somborIndex := by
      intro G' _ hG'
      have h1 := hG0_min G' hG'
      linarith
    obtain ⟨_, ⟨u₀, C, hC, hC_len, hall_C⟩, _⟩ :=
      existsUnique_cycle_length_sub_of_min_somborIndex G hG (by omega) hG_is_min
    have hall_eq : ∀ ⦃u v : V⦄ (p₁ : G.Walk u u) (p₂ : G.Walk v v),
        p₁.IsCycle → p₂.IsCycle → p₁.edges.toFinset = p₂.edges.toFinset :=
      fun u v p₁ p₂ hp₁ hp₂ ↦ (hall_C p₁ hp₁).trans (hall_C p₂ hp₂).symm
    obtain ⟨G', inst', hG', hlt⟩ := exists_inBridgeClass_lt_of_not_terminal
      hG (by omega) (by norm_num) (by omega) hC hC_len hall_eq hnot_iso
    have hge := hG0_min G' hG'
    linarith
  · rw [e.somborIndex_eq, somborIndex_lollipopGraph_one hn, Nat.cast_sub (by omega), Nat.cast_ofNat]

/-- **Theorem 4**: If $G \in \mathbb{B}_n^k$ for $2 \le k \le n - 3$,
then $SO(G) \ge 2(n - 4)\sqrt{2} + \sqrt{5} + 3\sqrt{13}$, with equality if and only if
$G \cong \mathbb{P}_n^k$. -/
theorem somborIndex_ge_of_bridges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn3 : k ≤ n - 3) (hG : InBridgeClass G n k) :
    2 * ((n : ℝ) - 4) * Real.sqrt 2 + Real.sqrt 5 + 3 * Real.sqrt 13 ≤ G.somborIndex ∧
    (G.somborIndex = 2 * ((n : ℝ) - 4) * Real.sqrt 2 + Real.sqrt 5 + 3 * Real.sqrt 13 ↔
      Nonempty (G ≃g lollipopGraph n k)) := by
  classical
  obtain ⟨G0, inst0, hG0, hG0_min⟩ := exists_min_inBridgeClass G hG
  have hG0_iso : Nonempty (G0 ≃g lollipopGraph n k) := by
    by_contra hnot_iso
    obtain ⟨_, ⟨u₀, C, hC, hC_len, hall_C⟩, _⟩ :=
      existsUnique_cycle_length_sub_of_min_somborIndex G0 hG0 (by omega) hG0_min
    have hall_eq : ∀ ⦃u v : V⦄ (p₁ : G0.Walk u u) (p₂ : G0.Walk v v),
        p₁.IsCycle → p₂.IsCycle → p₁.edges.toFinset = p₂.edges.toFinset :=
      fun u v p₁ p₂ hp₁ hp₂ ↦ (hall_C p₁ hp₁).trans (hall_C p₂ hp₂).symm
    obtain ⟨G', inst', hG', hlt⟩ := exists_inBridgeClass_lt_of_not_terminal
      hG0 (by omega) (by omega) hkn3 hC hC_len hall_eq hnot_iso
    have hge := hG0_min G' hG'
    linarith
  obtain ⟨e0⟩ := hG0_iso
  have hG0_val :
      G0.somborIndex = 2 * ((n : ℝ) - 4) * Real.sqrt 2 + Real.sqrt 5 + 3 * Real.sqrt 13 := by
    rw [e0.somborIndex_eq, somborIndex_lollipopGraph_middle hk2 hkn3,
      Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hlb : 2 * ((n : ℝ) - 4) * Real.sqrt 2 + Real.sqrt 5 + 3 * Real.sqrt 13 ≤ G.somborIndex := by
    rw [← hG0_val]
    exact hG0_min G hG
  refine ⟨hlb, ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ ?_⟩⟩
  · by_contra hnot_iso
    have hG_is_min : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
        InBridgeClass G' n k → G.somborIndex ≤ G'.somborIndex := by
      intro G' _ hG'
      have h1 := hG0_min G' hG'
      linarith
    obtain ⟨_, ⟨u₀, C, hC, hC_len, hall_C⟩, _⟩ :=
      existsUnique_cycle_length_sub_of_min_somborIndex G hG (by omega) hG_is_min
    have hall_eq : ∀ ⦃u v : V⦄ (p₁ : G.Walk u u) (p₂ : G.Walk v v),
        p₁.IsCycle → p₂.IsCycle → p₁.edges.toFinset = p₂.edges.toFinset :=
      fun u v p₁ p₂ hp₁ hp₂ ↦ (hall_C p₁ hp₁).trans (hall_C p₂ hp₂).symm
    obtain ⟨G', inst', hG', hlt⟩ := exists_inBridgeClass_lt_of_not_terminal
      hG (by omega) (by omega) hkn3 hC hC_len hall_eq hnot_iso
    have hge := hG0_min G' hG'
    linarith
  · rw [e.somborIndex_eq, somborIndex_lollipopGraph_middle hk2 hkn3,
      Nat.cast_sub (by omega), Nat.cast_ofNat]

/-- **Section 4 Main Theorem** (`Sombor-index--R0.tex`, lines 555–567): For any graph
$G \in \mathbb{B}_n^k$ ($n \ge 3$, and $k = 0$, $k = 1$ with $n \ge 4$, $2 \le k \le n - 3$, or
$k = n - 1$), $SO(G) \ge \mathrm{bridgeClassLowerBound}(n, k)$, with equality if and only if
$G \cong \mathbb{P}_n^k$. -/
theorem somborIndex_ge_of_inBridgeClass {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n k : ℕ} (hn : 3 ≤ n)
    (hk_valid : k = 0 ∨ (k = 1 ∧ 4 ≤ n) ∨ (2 ≤ k ∧ k ≤ n - 3) ∨ k = n - 1)
    (hG : InBridgeClass G n k) :
    bridgeClassLowerBound n k ≤ G.somborIndex ∧
    (G.somborIndex = bridgeClassLowerBound n k ↔ Nonempty (G ≃g lollipopGraph n k)) := by
  rcases hk_valid with rfl | ⟨rfl, hn4⟩ | ⟨hk2, hkn3⟩ | rfl
  · simp only [bridgeClassLowerBound, ↓reduceIte]
    obtain ⟨hlb, heq⟩ := somborIndex_ge_of_bridgeless G hn hG
    refine ⟨hlb, heq.trans ⟨fun ⟨e⟩ ↦ ⟨e.trans (lollipopGraphZeroIsoCycleGraph hn).symm⟩,
      fun ⟨e⟩ ↦ ⟨e.trans (lollipopGraphZeroIsoCycleGraph hn)⟩⟩⟩
  · simp only [bridgeClassLowerBound, one_ne_zero, ↓reduceIte]
    exact somborIndex_ge_of_one_bridge G hn4 hG
  · have hk0 : k ≠ 0 := by omega
    have hk1 : k ≠ 1 := by omega
    simp only [bridgeClassLowerBound, hk0, hk1, hkn3, ↓reduceIte]
    exact somborIndex_ge_of_bridges G hk2 hkn3 hG
  · have hk0 : n - 1 ≠ 0 := by omega
    have hk1 : n - 1 ≠ 1 := by omega
    have hkn3 : ¬ (n - 1 ≤ n - 3) := by omega
    simp only [bridgeClassLowerBound, hk0, hk1, hkn3, ↓reduceIte]
    have hcard_pos : 1 ≤ Fintype.card V := by
      have := hG.card_eq; omega
    have hT : G.IsTree := (isTree_iff_bridgeCount_eq_sub_one G hcard_pos).mpr
      (by rw [hG.bridgeCount_eq, hG.card_eq])
    obtain ⟨hlb, heq⟩ := somborIndex_ge_of_isTree G hT hG.card_eq hn
    rw [lollipopGraph_sub_one_eq_pathGraph n]
    exact ⟨hlb, heq⟩

end BridgeExtremalMainTheorems

end Papers.arxiv_2208_09993
