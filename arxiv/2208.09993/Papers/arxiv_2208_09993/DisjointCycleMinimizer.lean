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

public import Papers.arxiv_2208_09993.UniqueCycleMinimizer

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Edge-Disjoint Cycles and Lemma 1

Completes the proof of Lemma 1 and Claim 1 of
Sakander Hayat, Muhammad Arshad, and Kinkar Chandra Das, *On the Sombor index of graphs with given
connectivity and number of bridges* (`arXiv:2208.09993`):

- `exists_inBridgeClass_lt_of_overlapping_cycles`: any two distinct cycles sharing an edge allow
  a strictly smaller Sombor index in $\mathbb{B}_n^k$ via a chord deletion or an ear
  $\upgamma$-switch.
- `exists_inBridgeClass_lt_of_disjoint_cycles`: any two vertex-disjoint cycles allow a strictly
  smaller Sombor index in $\mathbb{B}_n^k$ via a minimum-distance $\alpha$-switch
  (Lemma 3).
- `existsUnique_cycle_length_sub_of_min_somborIndex`: any graph $\Gamma \in \mathbb{B}_n^k$
  ($k < n - 1$) minimizing the Sombor index in $\mathbb{B}_n^k$ has pairwise edge-disjoint cycles
  (Claim 1), is unicyclic with a unique cycle of length $n - k$, and has $n$ edges (Lemma 1).

## Main declarations

- `Papers.arxiv_2208_09993.exists_inBridgeClass_lt_of_overlapping_cycles`
- `Papers.arxiv_2208_09993.exists_inBridgeClass_lt_of_disjoint_cycles`
- `Papers.arxiv_2208_09993.existsUnique_cycle_length_sub_of_min_somborIndex`

## Source correspondence

Compiled source `Sombor-index--R0.tex` (`arXiv:2208.09993`):
- Section 3:
  `existsUnique_cycle_length_sub_of_min_somborIndex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_09993

open SimpleGraph

/-! ### 1. Overlapping Cycles and Claim 1 -/

section ClaimOne

private lemma walk_length_ne_zero_of_ne {V : Type*} {G : SimpleGraph V} {a b : V}
    (d : G.Walk a b) (hab : a ≠ b) : d.length ≠ 0 := by
  cases d with
  | nil => exact absurd rfl hab
  | cons _ _ => simp

private lemma walk_eq_of_isPath_edges_subset {V : Type*} {G : SimpleGraph V} {a b : V}
    (p q : G.Walk a b) (hp : p.IsPath) (hq : q.IsPath)
    (hsub : ∀ f ∈ p.edges, f ∈ q.edges) : p = q := by
  induction q with
  | nil =>
    cases p with
    | nil => rfl
    | @cons _ w _ hadj p' =>
      exact False.elim (List.not_mem_nil (hsub _ (Walk.edges_cons hadj p' ▸ List.mem_cons_self)))
  | @cons u w v hadj_q q' ih =>
    obtain ⟨hq'_path, hu_not_q'⟩ := (Walk.cons_isPath_iff hadj_q q').mp hq
    cases p with
    | nil => exact absurd (Walk.end_mem_support q') hu_not_q'
    | @cons _ y _ hadj_p p' =>
      obtain ⟨hp'_path, hu_not_p'⟩ := (Walk.cons_isPath_iff hadj_p p').mp hp
      have hy_eq : y = w := by
        have hmem := hsub s(u, y) (by simp [Walk.edges_cons])
        rw [Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at hmem
        rcases hmem with (⟨_, rfl⟩ | ⟨h1, _⟩) | hmem'
        · rfl
        · exact absurd h1 (G.ne_of_adj hadj_q)
        · exact absurd (Walk.fst_mem_support_of_mem_edges q' hmem') hu_not_q'
      subst hy_eq
      congr 1
      refine ih p' hp'_path hq'_path (fun f hf ↦ ?_)
      have hmem := hsub f (List.mem_cons_of_mem _ hf)
      rw [Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact absurd (Walk.fst_mem_support_of_mem_edges p' hf) hu_not_p'
      · exact hmem'

private lemma exists_mem_edges_of_mem_support {V : Type*} {G : SimpleGraph V}
    {a b z : V} (p : G.Walk a b) (hz : z ∈ p.support) (hlen : 1 ≤ p.length) :
    ∃ e ∈ p.edges, z ∈ e := by
  induction p generalizing z with
  | nil => simp at hlen
  | @cons u w v huw p' ih =>
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with hz_eq | hz'
    · rw [hz_eq]
      exact ⟨s(u, w), List.mem_cons_self, Sym2.mem_mk_left _ _⟩
    · rcases p' with _ | @⟨_, w1, _, huw1, p''⟩
      · simp only [Walk.support_nil, List.mem_singleton] at hz'
        rw [hz']
        exact ⟨s(u, w), List.mem_cons_self, Sym2.mem_mk_right _ _⟩
      · obtain ⟨e, he, hze⟩ := ih hz' (by simp)
        exact ⟨e, List.mem_cons_of_mem _ he, hze⟩

private lemma not_isCycle_of_sub_isPath {V : Type*}
    {G : SimpleGraph V} {a b u : V} (q : G.Walk a b) (hq : q.IsPath)
    (C_sub : G.Walk u u) (hsub : ∀ f ∈ C_sub.edges, f ∈ q.edges) :
    ¬ C_sub.IsCycle := by
  classical
  intro hcyc
  induction q generalizing u with
  | nil =>
    rcases C_sub with _ | @⟨_, w0, _, hadj0, q0⟩
    · exact hcyc.ne_nil rfl
    · have := hsub s(u, w0) (by simp [Walk.edges_cons])
      simp at this
  | @cons x y z hxy q' ih =>
    obtain ⟨hq'_path, hx_not_q'⟩ := (Walk.cons_isPath_iff hxy q').mp hq
    by_cases hx_in : x ∈ C_sub.support
    · obtain ⟨hC_rot, hC_rot_e⟩ := rotate_isCycle hcyc hx_in
      let C_rot := (C_sub.dropUntil x hx_in).append (C_sub.takeUntil x hx_in)
      obtain ⟨za, zb, hzab, hza_e, hzb_e⟩ :=
        cycle_exists_two_neighbors hC_rot (Walk.start_mem_support C_rot)
      have hza_q : s(x, za) ∈ (Walk.cons hxy q').edges :=
        hsub _ ((hC_rot_e _).mp hza_e)
      have hzb_q : s(x, zb) ∈ (Walk.cons hxy q').edges :=
        hsub _ ((hC_rot_e _).mp hzb_e)
      have h_eq_y : ∀ w, s(x, w) ∈ (Walk.cons hxy q').edges → w = y := by
        intro w hw
        rw [Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at hw
        rcases hw with (⟨_, rfl⟩ | ⟨h1, _⟩) | hw'
        · rfl
        · exact absurd h1 (G.ne_of_adj hxy)
        · exact absurd (Walk.fst_mem_support_of_mem_edges q' hw') hx_not_q'
      exact hzab ((h_eq_y za hza_q).trans (h_eq_y zb hzb_q).symm)
    · refine ih hq'_path C_sub (fun f hf ↦ ?_) hcyc
      have hf_q := hsub f hf
      rw [Walk.edges_cons, List.mem_cons] at hf_q
      rcases hf_q with rfl | hf'
      · exact absurd (Walk.fst_mem_support_of_mem_edges C_sub hf) hx_in
      · exact hf'

private lemma mem_edges_of_mem_cycle_sub_ne' {V : Type*}
    {G : SimpleGraph V} {u₀ u_1 u_l : V} {C : G.Walk u₀ u₀} (hC : C.IsCycle)
    (hul_C : s(u_1, u_l) ∈ C.edges) (p_av : G.Walk u_l u_1)
    (hp_av_path : p_av.IsPath) (hp_av_sub : ∀ f ∈ p_av.edges, f ∈ C.edges)
    (hp_av_not : s(u_1, u_l) ∉ p_av.edges)
    {e : Sym2 V} (heC : e ∈ C.edges) (hene : e ≠ s(u_1, u_l)) :
    e ∈ p_av.edges := by
  classical
  by_contra he_not
  have hadj_1l : G.Adj u_1 u_l := C.adj_of_mem_edges hul_C
  have hcyc_p : (Walk.cons hadj_1l p_av).IsCycle :=
    isCycle_of_path_cons hp_av_path hadj_1l hp_av_not
  induction e using Sym2.ind with
  | _ ea eb =>
    have hea : ea ∈ C.support := Walk.fst_mem_support_of_mem_edges C heC
    obtain ⟨hC_ea, hC_ea_e⟩ := rotate_isCycle hC hea
    let C_ea := (C.dropUntil ea hea).append (C.takeUntil ea hea)
    change C_ea.IsCycle at hC_ea
    change ∀ f, f ∈ C_ea.edges ↔ f ∈ C.edges at hC_ea_e
    have he_in_ea : s(ea, eb) ∈ C_ea.edges := (hC_ea_e _).mpr heC
    rcases hC_ea_eq : C_ea with _ | @⟨_, w, _, hadj_w, q_ea⟩
    · exact absurd hC_ea_eq hC_ea.ne_nil
    · rw [hC_ea_eq] at hC_ea he_in_ea hC_ea_e
      have hq_ea_path : q_ea.IsPath := by
        rw [Walk.isPath_def]; simpa [Walk.support_cons] using hC_ea.support_nodup
      by_cases hweb : w = eb
      · subst hweb
        refine not_isCycle_of_sub_isPath q_ea hq_ea_path (Walk.cons hadj_1l p_av)
          (fun f hf ↦ ?_) hcyc_p
        have hfC : f ∈ C.edges := by
          rw [Walk.edges_cons, List.mem_cons] at hf
          rcases hf with rfl | hf'
          · exact hul_C
          · exact hp_av_sub f hf'
        have hf_ea : f ∈ (Walk.cons hadj_w q_ea).edges := (hC_ea_e f).mpr hfC
        rw [Walk.edges_cons, List.mem_cons] at hf_ea
        rcases hf_ea with h_eq | hf'
        · exfalso
          rw [Walk.edges_cons, List.mem_cons] at hf
          rcases hf with h1 | h2
          · exact hene (h_eq.symm.trans h1)
          · exact he_not (h_eq ▸ h2)
        · exact hf'
      · rcases hq_rev : q_ea.reverse with _ | @⟨_, v_last, _, hadj_last, q_init_rev⟩
        · have hnil : q_ea = Walk.nil := by
            have := congrArg Walk.reverse hq_rev; simpa using this
          rw [hnil] at he_in_ea
          rw [Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at he_in_ea
          rcases he_in_ea with (⟨_, rfl⟩ | ⟨h1, _⟩) | h2
          · exact hweb rfl
          · exact G.ne_of_adj hadj_w h1
          · simp at h2
        · let q_init := q_init_rev.reverse
          have hq_ea_eq : q_ea = q_init.append (Walk.cons hadj_last.symm Walk.nil) := by
            have := congrArg Walk.reverse hq_rev
            simpa [q_init, Walk.reverse_cons] using this
          have hq_init_path : q_init.IsPath := (hq_ea_eq ▸ hq_ea_path).of_append_left
          have hv_not_init : ea ∉ q_init.support := by
            have hnd := hq_ea_path.support_nodup
            rw [hq_ea_eq, Walk.support_append, Walk.support_cons, Walk.support_nil,
              List.tail_cons, List.nodup_append] at hnd
            exact fun h ↦ hnd.2.2 ea h ea (List.mem_singleton.mpr rfl) rfl
          have hv_eq_eb : v_last = eb := by
            rw [Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at he_in_ea
            rcases he_in_ea with (⟨_, rfl⟩ | ⟨h1, _⟩) | h2
            · exact absurd rfl hweb
            · exact absurd h1 (G.ne_of_adj hadj_w)
            · rw [hq_ea_eq, Walk.edges_append, List.mem_append] at h2
              rcases h2 with h_in_1 | h_in_2
              · exact absurd (Walk.fst_mem_support_of_mem_edges q_init h_in_1) hv_not_init
              · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton,
                  Sym2.eq_iff] at h_in_2
                rcases h_in_2 with ⟨_, h_eb_ea⟩ | ⟨_, rfl⟩
                · subst h_eb_ea
                  exact absurd rfl (G.ne_of_adj (C.adj_of_mem_edges heC))
                · rfl
          subst hv_eq_eb
          let q_full := Walk.cons hadj_w q_init
          have hq_full_path : q_full.IsPath :=
            (Walk.cons_isPath_iff hadj_w q_init).mpr ⟨hq_init_path, hv_not_init⟩
          refine not_isCycle_of_sub_isPath q_full hq_full_path (Walk.cons hadj_1l p_av)
            (fun f hf ↦ ?_) hcyc_p
          have hfC : f ∈ C.edges := by
            rw [Walk.edges_cons, List.mem_cons] at hf
            rcases hf with rfl | hf'
            · exact hul_C
            · exact hp_av_sub f hf'
          have hf_ea : f ∈ (Walk.cons hadj_w q_ea).edges := (hC_ea_e f).mpr hfC
          rw [Walk.edges_cons, List.mem_cons] at hf_ea
          rcases hf_ea with rfl | hf'
          · simp [q_full, Walk.edges_cons]
          · rw [hq_ea_eq, Walk.edges_append, List.mem_append] at hf'
            rcases hf' with h1 | h2
            · simp [q_full, Walk.edges_cons, h1]
            · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at h2
              rw [Sym2.eq_swap] at h2
              exfalso
              rw [Walk.edges_cons, List.mem_cons] at hf
              rcases hf with h1 | h2'
              · exact hene (h2.symm.trans h1)
              · exact he_not (h2 ▸ h2')

private lemma exists_first_hit_on_cycle {V : Type*}
    {G : SimpleGraph V} {u₀ : V} {C : G.Walk u₀ u₀}
    {w b : V} (q : G.Walk w b) (hq : q.IsPath)
    (hw_not : w ∉ C.support) (hb : b ∈ C.support) :
    ∃ (y : V) (p : G.Walk w y),
      p.IsPath ∧ y ∈ C.support ∧ 1 ≤ p.length ∧
      (∀ f ∈ p.edges, f ∈ q.edges) ∧ (∀ f ∈ p.edges, f ∉ C.edges) ∧
      ∀ z ∈ p.support, z ∈ C.support → z = y := by
  classical
  let P_hit : ℕ → Prop := fun k ↦ ∃ (z : V) (p : G.Walk w z),
    p.IsPath ∧ z ∈ C.support ∧ p.length = k ∧ ∀ f ∈ p.edges, f ∈ q.edges
  have hP_ex : ∃ k, P_hit k :=
    ⟨q.length, b, q, hq, hb, rfl, fun _ hf ↦ hf⟩
  let k0 := Nat.find hP_ex
  obtain ⟨y, p_wy, hp_wy_path, hy_C, hp_wy_len, hp_wy_sub⟩ := Nat.find_spec hP_ex
  have hp_wy_pos : 1 ≤ p_wy.length := by
    rcases p_wy with _ | _
    · exact absurd hy_C hw_not
    · simp
  have hp_wy_first : ∀ v ∈ p_wy.support, v ∈ C.support → v = y := by
    intro v hvp hvC
    by_contra hvy
    let p_v := p_wy.takeUntil v hvp
    have hpv_len : p_v.length < k0 := by
      dsimp only [k0]
      rw [← hp_wy_len]
      have hspec := Walk.take_spec p_wy hvp
      have hlen_eq : p_v.length + (p_wy.dropUntil v hvp).length = p_wy.length := by
        rw [← Walk.length_append, hspec]
      have hdrop_ne := walk_length_ne_zero_of_ne (p_wy.dropUntil v hvp) hvy
      omega
    exact Nat.find_min hP_ex hpv_len
      ⟨v, p_v, hp_wy_path.takeUntil hvp, hvC, rfl,
       fun g hg ↦ hp_wy_sub g (edges_takeUntil_subset p_wy hvp g hg)⟩
  have hp_wy_notC : ∀ f ∈ p_wy.edges, f ∉ C.edges := by
    intro f hf hfC
    induction f using Sym2.ind with
    | _ fa fb =>
      by_cases hfa_y : fa = y
      · have hfb_y : fb ≠ y := fun h ↦ G.ne_of_adj (C.adj_of_mem_edges hfC) (hfa_y.trans h.symm)
        exact hfb_y (hp_wy_first fb (Walk.snd_mem_support_of_mem_edges p_wy hf)
          (Walk.snd_mem_support_of_mem_edges C hfC))
      · exact hfa_y (hp_wy_first fa (Walk.fst_mem_support_of_mem_edges p_wy hf)
          (Walk.fst_mem_support_of_mem_edges C hfC))
  exact ⟨y, p_wy, hp_wy_path, hy_C, hp_wy_pos, hp_wy_sub, hp_wy_notC, hp_wy_first⟩

private lemma exists_ear_segment_of_path {V : Type*}
    {G : SimpleGraph V} {u₀ : V} {C : G.Walk u₀ u₀}
    {a b : V} (q : G.Walk a b) (hq : q.IsPath)
    (ha : a ∈ C.support) (hb : b ∈ C.support)
    (hex_out : ∃ e ∈ q.edges, e ∉ C.edges) :
    ∃ (x y : V) (Q : G.Walk x y),
      Q.IsPath ∧ x ∈ C.support ∧ y ∈ C.support ∧ x ≠ y ∧ 1 ≤ Q.length ∧
      ∀ e ∈ Q.edges, e ∉ C.edges := by
  classical
  induction q with
  | nil =>
    rcases hex_out with ⟨_, hmem, _⟩
    simp at hmem
  | @cons u w v huw q' ih =>
    obtain ⟨hq'_path, hu_not_q'⟩ := (Walk.cons_isPath_iff huw q').mp hq
    by_cases huw_C : s(u, w) ∈ C.edges
    · have hw_C : w ∈ C.support := Walk.snd_mem_support_of_mem_edges C huw_C
      have hex_out' : ∃ e ∈ q'.edges, e ∉ C.edges := by
        rcases hex_out with ⟨e, he_mem, he_not⟩
        rw [Walk.edges_cons, List.mem_cons] at he_mem
        rcases he_mem with rfl | he'
        · exact absurd huw_C he_not
        · exact ⟨e, he', he_not⟩
      exact ih hq'_path hw_C hb hex_out'
    · by_cases hw_C : w ∈ C.support
      · refine ⟨u, w, Walk.cons huw Walk.nil, ?_, ha, hw_C, G.ne_of_adj huw, by simp, ?_⟩
        · simp [Walk.cons_isPath_iff, G.ne_of_adj huw]
        · intro e he
          simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
          rwa [he]
      · obtain ⟨y, p_wy, hp_wy_path, hy_C, hp_wy_pos, hp_wy_sub, hp_wy_notC, _⟩ :=
          exists_first_hit_on_cycle q' hq'_path hw_C hb
        have hu_not_pwy : u ∉ p_wy.support := by
          intro hu_mem
          obtain ⟨f, hf_pwy, hu_f⟩ := exists_mem_edges_of_mem_support p_wy hu_mem hp_wy_pos
          have hf_q' : f ∈ q'.edges := hp_wy_sub f hf_pwy
          induction f using Sym2.ind with
          | _ x1 x2 =>
            rw [Sym2.mem_iff] at hu_f
            rcases hu_f with rfl | rfl
            · exact hu_not_q' (Walk.fst_mem_support_of_mem_edges q' hf_q')
            · exact hu_not_q' (Walk.snd_mem_support_of_mem_edges q' hf_q')
        have hu_ne_y : u ≠ y := fun huy ↦ hu_not_pwy (huy ▸ Walk.end_mem_support p_wy)
        refine ⟨u, y, Walk.cons huw p_wy,
          (Walk.cons_isPath_iff huw p_wy).mpr ⟨hp_wy_path, hu_not_pwy⟩,
          ha, hy_C, hu_ne_y, by simp, fun f hf ↦ ?_⟩
        rw [Walk.edges_cons, List.mem_cons] at hf
        rcases hf with rfl | hf'
        · exact huw_C
        · exact hp_wy_notC f hf'

/-- If two distinct cycles `C₁` and `C₂` in `G` share an edge, there is a graph `G'` in the same
bridge class `InBridgeClass G' n k` with `G'.somborIndex < G.somborIndex`. -/
theorem exists_inBridgeClass_lt_of_overlapping_cycles {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ} (hG : InBridgeClass G n k)
    {w₁ w₂ : V} {C₁ : G.Walk w₁ w₁} {C₂ : G.Walk w₂ w₂}
    (hC₁ : C₁.IsCycle) (hC₂ : C₂.IsCycle)
    (hne : C₁.edges.toFinset ≠ C₂.edges.toFinset)
    (hnot_disj : ¬ Disjoint C₁.edges.toFinset C₂.edges.toFinset) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      InBridgeClass G' n k ∧ G'.somborIndex < G.somborIndex := by
  classical
  by_cases hchord : ∃ x ∈ C₁.support, ∃ y ∈ C₁.support, G.Adj x y ∧ s(x, y) ∉ C₁.edges
  · rcases hchord with ⟨x, hx, y, hy, hadj, hnotC⟩
    exact exists_inBridgeClass_lt_of_chord hG hC₁ hx hy hadj hnotC
  · push Not at hchord
    rw [Finset.not_disjoint_iff] at hnot_disj
    obtain ⟨e₀, he₀_C₁, he₀_C₂⟩ := hnot_disj
    rw [List.mem_toFinset] at he₀_C₁ he₀_C₂
    have hex_out : ∃ e ∈ C₂.edges, e ∉ C₁.edges := by
      by_contra hall_in
      push Not at hall_in
      have hsub_fin : C₂.edges.toFinset ⊆ C₁.edges.toFinset := by
        intro e he
        rw [List.mem_toFinset] at he ⊢
        exact hall_in e he
      obtain ⟨e₁, he₁_C₁, he₁_not_C₂⟩ :=
        Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_fin, hne.symm⟩)
      rw [List.mem_toFinset] at he₁_C₁ he₁_not_C₂
      induction e₁ using Sym2.ind with
      | _ a1 b1 =>
        obtain ⟨p_av, hp_av_path, hp_av_sub, hp_av_not⟩ :=
          exists_path_along_cycle_avoiding_edge hC₁ he₁_C₁
        refine not_isCycle_of_sub_isPath p_av.reverse hp_av_path.reverse C₂ (fun f hf ↦ ?_) hC₂
        have hf_C₁ : f ∈ C₁.edges := hall_in f hf
        have hf_ne : f ≠ s(a1, b1) := fun h ↦ he₁_not_C₂ (h ▸ hf)
        exact mem_edges_of_mem_cycle_sub_ne' hC₁ he₁_C₁ p_av.reverse hp_av_path.reverse
          (fun g hg ↦ hp_av_sub g (List.mem_reverse.mp (Walk.edges_reverse p_av ▸ hg)))
          (by rw [Walk.edges_reverse, List.mem_reverse]; exact hp_av_not)
          hf_C₁ hf_ne
    induction e₀ using Sym2.ind with
    | _ ea eb =>
      have hea_C1 : ea ∈ C₁.support := Walk.fst_mem_support_of_mem_edges C₁ he₀_C₁
      have hea_C2 : ea ∈ C₂.support := Walk.fst_mem_support_of_mem_edges C₂ he₀_C₂
      obtain ⟨hC2_rot, hC2_rot_e⟩ := rotate_isCycle hC₂ hea_C2
      let C2_rot := (C₂.dropUntil ea hea_C2).append (C₂.takeUntil ea hea_C2)
      change C2_rot.IsCycle at hC2_rot
      change ∀ f, f ∈ C2_rot.edges ↔ f ∈ C₂.edges at hC2_rot_e
      rcases hC2_eq : C2_rot with _ | @⟨_, w0, _, hadj0, q2⟩
      · exact absurd hC2_eq hC2_rot.ne_nil
      · rw [hC2_eq] at hC2_rot hC2_rot_e
        have hq2_path : q2.IsPath := by
          rw [Walk.isPath_def]; simpa [Walk.support_cons] using hC2_rot.support_nodup
        have hex_ear : ∃ (x y : V) (Q : G.Walk x y),
            Q.IsPath ∧ x ∈ C₁.support ∧ y ∈ C₁.support ∧ x ≠ y ∧ 2 ≤ Q.length ∧
            ∀ e ∈ Q.edges, e ∉ C₁.edges := by
          by_cases hw0_in : w0 ∈ C₁.support
          · have he0_in_C1 : s(ea, w0) ∈ C₁.edges := hchord ea hea_C1 w0 hw0_in hadj0
            have hex_out_q2 : ∃ e ∈ q2.edges, e ∉ C₁.edges := by
              obtain ⟨e_out, he_out_C2, he_out_not⟩ := hex_out
              have he_out_rot := (hC2_rot_e e_out).mpr he_out_C2
              rw [Walk.edges_cons, List.mem_cons] at he_out_rot
              rcases he_out_rot with rfl | he'
              · exact absurd he0_in_C1 he_out_not
              · exact ⟨e_out, he', he_out_not⟩
            obtain ⟨x, y, Q, hQ_path, hx_C1, hy_C1, hxy, _, hQ_notC1⟩ :=
              exists_ear_segment_of_path q2 hq2_path hw0_in hea_C1 hex_out_q2
            have hQ_len2 : 2 ≤ Q.length := by
              rcases hQ_eq : Q with _ | @⟨_, z, _, hadj_xz, Q'⟩
              · exact absurd rfl hxy
              · rcases Q' with _ | _
                · have h_in := hchord x hx_C1 y hy_C1 hadj_xz
                  exact absurd h_in (hQ_notC1 s(x, y) (by rw [hQ_eq]; simp [Walk.edges_cons]))
                · simp
            exact ⟨x, y, Q, hQ_path, hx_C1, hy_C1, hxy, hQ_len2, hQ_notC1⟩
          · obtain ⟨y, p_wy, hp_wy_path, hy_C1, _, hp_wy_sub, hp_wy_notC1, hp_wy_first⟩ :=
              exists_first_hit_on_cycle q2 hq2_path hw0_in hea_C1
            have hea_ne_y : ea ≠ y := by
              intro heay
              subst heay
              have hp_eq_q2 : p_wy = q2 :=
                walk_eq_of_isPath_edges_subset p_wy q2 hp_wy_path hq2_path hp_wy_sub
              have heb_C1 : eb ∈ C₁.support := Walk.snd_mem_support_of_mem_edges C₁ he₀_C₁
              have heb_ne_w0 : eb ≠ w0 := fun h ↦ hw0_in (h ▸ heb_C1)
              have heb_rot : s(ea, eb) ∈ (Walk.cons hadj0 q2).edges :=
                (hC2_rot_e _).mpr he₀_C₂
              rw [Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at heb_rot
              have heb_q2 : s(ea, eb) ∈ q2.edges := by
                have hea_ne_eb : ea ≠ eb := G.ne_of_adj (C₁.adj_of_mem_edges he₀_C₁)
                rcases heb_rot with (⟨_, h1⟩ | ⟨_, h2⟩) | h2
                · exact absurd h1 heb_ne_w0
                · exact absurd h2 hea_ne_eb.symm
                · exact h2
              exact hp_wy_notC1 s(ea, eb) (hp_eq_q2 ▸ heb_q2) he₀_C₁
            have hea_not_pwy : ea ∉ p_wy.support := fun hea_mem ↦
              hea_ne_y (hp_wy_first ea hea_mem hea_C1)
            refine ⟨ea, y, Walk.cons hadj0 p_wy,
              (Walk.cons_isPath_iff hadj0 p_wy).mpr ⟨hp_wy_path, hea_not_pwy⟩,
              hea_C1, hy_C1, hea_ne_y, by simp only [Walk.length_cons]; omega, fun f hf ↦ ?_⟩
            rw [Walk.edges_cons, List.mem_cons] at hf
            rcases hf with rfl | hf'
            · exact fun h ↦ hw0_in (Walk.snd_mem_support_of_mem_edges C₁ h)
            · exact hp_wy_notC1 f hf'
        exact exists_inBridgeClass_lt_of_ear hG hC₁ hchord hex_ear

end ClaimOne

/-! ### 2. Vertex-Disjoint Cycles via Minimum-Distance $\alpha$-Switch (`Lemma 3`) -/

section DisjointCycles

private lemma exists_reachable_sides_in_subgraph {V : Type*} {G H : SimpleGraph V}
    {a b x y : V} {Q : G.Walk a b} (hQ : Q.IsPath) (he : s(x, y) ∈ Q.edges)
    (h_other_H : ∀ f ∈ Q.edges, f ≠ s(x, y) → ∀ u v, f = s(u, v) → H.Adj u v) :
    (H.Reachable x a ∧ H.Reachable y b) ∨ (H.Reachable x b ∧ H.Reachable y a) := by
  induction Q with
  | nil => simp at he
  | @cons u w v hadj Q' ih =>
    have hnd := hQ.isTrail.edges_nodup
    rw [Walk.edges_cons, List.nodup_cons] at hnd
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with he_eq | he'
    · have hQ'_H : H.Reachable w v := by
        refine ⟨Q'.transfer H fun f hf ↦ ?_⟩
        induction f using Sym2.ind with
        | _ p q =>
          rw [mem_edgeSet]
          exact h_other_H s(p, q) (List.mem_cons_of_mem _ hf)
            (fun h ↦ hnd.1 (by rw [← he_eq, ← h]; exact hf)) p q rfl
      rw [Sym2.eq_iff] at he_eq
      rcases he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨Reachable.rfl, hQ'_H⟩
      · exact Or.inr ⟨hQ'_H, Reachable.rfl⟩
    · have hadj_H : H.Adj u w :=
        h_other_H s(u, w) List.mem_cons_self (fun h ↦ hnd.1 (by rw [h]; exact he')) u w rfl
      have h_other_H' : ∀ f ∈ Q'.edges, f ≠ s(x, y) → ∀ p q, f = s(p, q) → H.Adj p q :=
        fun f hf hne p q heq ↦ h_other_H f (List.mem_cons_of_mem _ hf) hne p q heq
      rcases ih hQ.of_cons he' h_other_H' with ⟨hxw, hyv⟩ | ⟨hxv, hyw⟩
      · exact Or.inl ⟨hxw.trans (Adj.reachable hadj_H).symm, hyv⟩
      · exact Or.inr ⟨hxv, hyw.trans (Adj.reachable hadj_H).symm⟩

private lemma not_reachable_cycle_vertex_in_deleted {V : Type*} [DecidableEq V]
    {G : SimpleGraph V}
    (hclaim1 : ∀ ⦃u v : V⦄ (p₁ : G.Walk u u) (p₂ : G.Walk v v),
      p₁.IsCycle → p₂.IsCycle → p₁.edges.toFinset ≠ p₂.edges.toFinset →
      Disjoint p₁.edges.toFinset p₂.edges.toFinset)
    {b₀ v_1 v_2 v_l v_t : V} {CB : G.Walk b₀ b₀} (hCB : CB.IsCycle)
    (hv1_CB : v_1 ∈ CB.support) (hvt_CB : v_t ∈ CB.support) (hv1_ne_vt : v_1 ≠ v_t)
    {q_rot : G.Walk v_l v_1} {p₂ : G.Walk v_2 v_l}
    {hadj_v1l : G.Adj v_1 v_l} {hadj_v12 : G.Adj v_1 v_2}
    (hq_rev_eq : q_rot.reverse = Walk.cons hadj_v12 p₂)
    (hCB_eq_edges : ∀ f, f ∈ (Walk.cons hadj_v1l q_rot).edges ↔ f ∈ CB.edges)
    (hv1_not_p₂ : v_1 ∉ p₂.support)
    {e_cut : Sym2 V} :
    ¬ (G.deleteEdges {e_cut, s(v_1, v_2), s(v_1, v_l)}).Reachable v_1 v_t := by
  classical
  let H := G.deleteEdges {e_cut, s(v_1, v_2), s(v_1, v_l)}
  rintro ⟨q⟩
  let qG0 : G.Walk v_1 v_t := q.transfer G fun f hf ↦ by
    induction f using Sym2.ind with
    | _ fa fb =>
      have hadj_H : H.Adj fa fb := q.adj_of_mem_edges hf
      obtain ⟨hadj_G, _⟩ := deleteEdges_adj.mp hadj_H
      exact hadj_G
  let qG : G.Walk v_1 v_t := qG0.bypass
  have hqG_path : qG.IsPath := Walk.bypass_isPath qG0
  have hqG_not : ∀ f ∈ qG.edges,
      f ≠ e_cut ∧ f ≠ s(v_1, v_2) ∧ f ≠ s(v_1, v_l) := by
    intro f hf
    have hf0 := Walk.edges_bypass_subset_edges qG0 hf
    rw [Walk.edges_transfer] at hf0
    induction f using Sym2.ind with
    | _ fa fb =>
      have hadj_H : H.Adj fa fb := q.adj_of_mem_edges hf0
      simp only [H, deleteEdges_adj, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hadj_H
      exact hadj_H.2
  rcases hqG_eq : qG with _ | @⟨_, wq, _, hadjq, qG'⟩
  · exact absurd rfl hv1_ne_vt
  · have hwq_ne_v1 : wq ≠ v_1 := (G.ne_of_adj hadjq).symm
    have hqG_cons_path : (Walk.cons hadjq qG').IsPath := hqG_eq ▸ hqG_path
    obtain ⟨hqG'_path, hv1_not_qG'⟩ := (Walk.cons_isPath_iff hadjq qG').mp hqG_cons_path
    have h_ear_CB : ∃ (z : V) (Q : G.Walk v_1 z),
        Q.IsPath ∧ z ∈ CB.support ∧ z ≠ v_1 ∧
        ∀ f ∈ Q.edges, f ∉ CB.edges := by
      by_cases hwq_CB : wq ∈ CB.support
      · refine ⟨wq, Walk.cons hadjq Walk.nil,
          by simp [Walk.cons_isPath_iff, hwq_ne_v1.symm],
          hwq_CB, hwq_ne_v1, fun f hf ↦ ?_⟩
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at hf
        subst hf
        intro hfCB
        have hf_rot := (hCB_eq_edges _).mpr hfCB
        rw [Walk.edges_cons, List.mem_cons] at hf_rot
        rcases hf_rot with h1 | h2
        · exact (hqG_not s(v_1, wq)
            (by rw [hqG_eq]; simp [Walk.edges_cons])).2.2 h1
        · rw [← List.mem_reverse, ← Walk.edges_reverse, hq_rev_eq,
            Walk.edges_cons, List.mem_cons] at h2
          rcases h2 with h2a | h2b
          · exact (hqG_not s(v_1, wq)
              (by rw [hqG_eq]; simp [Walk.edges_cons])).2.1 h2a
          · exact hv1_not_p₂ (Walk.fst_mem_support_of_mem_edges p₂ h2b)
      · obtain ⟨z, p_wz, hp_wz_path, hz_CB, hp_wz_pos, hp_wz_sub, hp_wz_notCB, _⟩ :=
          exists_first_hit_on_cycle qG' hqG'_path hwq_CB hvt_CB
        have hv1_not_pwz : v_1 ∉ p_wz.support := by
          intro hv1_mem
          obtain ⟨f, hf_pwz, hv1_f⟩ := exists_mem_edges_of_mem_support p_wz hv1_mem hp_wz_pos
          have hf_qG' : f ∈ qG'.edges := hp_wz_sub f hf_pwz
          induction f using Sym2.ind with
          | _ a b =>
            rw [Sym2.mem_iff] at hv1_f
            rcases hv1_f with rfl | rfl
            · exact hv1_not_qG' (Walk.fst_mem_support_of_mem_edges qG' hf_qG')
            · exact hv1_not_qG' (Walk.snd_mem_support_of_mem_edges qG' hf_qG')
        have hv1_ne_z : v_1 ≠ z := fun h ↦ hv1_not_pwz (h ▸ Walk.end_mem_support p_wz)
        refine ⟨z, Walk.cons hadjq p_wz,
          (Walk.cons_isPath_iff hadjq p_wz).mpr ⟨hp_wz_path, hv1_not_pwz⟩,
          hz_CB, hv1_ne_z.symm, fun f hf ↦ ?_⟩
        rw [Walk.edges_cons, List.mem_cons] at hf
        rcases hf with rfl | hf'
        · exact fun h ↦ hwq_CB (Walk.snd_mem_support_of_mem_edges CB h)
        · exact hp_wz_notCB f hf'
    obtain ⟨z, Q, hQ_path, hz_CB, hz_ne_v1, hQ_notCB⟩ := h_ear_CB
    obtain ⟨p_zv1, hp_zv1_path, hp_zv1_sub⟩ :=
      exists_path_along_cycle_between hCB hz_CB hv1_CB
    rcases hQ_eq : Q with _ | @⟨_, z1, _, hadj_z1, Q'⟩
    · exact absurd rfl hz_ne_v1.symm
    · have hz1_not_CB : ¬ (z1 = v_1) := (G.ne_of_adj hadj_z1).symm
      have hQ_cons_path : (Walk.cons hadj_z1 Q').IsPath := hQ_eq ▸ hQ_path
      obtain ⟨hQ'_path, hv1_not_Q'⟩ := (Walk.cons_isPath_iff hadj_z1 Q').mp hQ_cons_path
      let P_hit_p : ℕ → Prop := fun len ↦ ∃ (w : V) (r : G.Walk z1 w),
        r.IsPath ∧ w ∈ p_zv1.support ∧ r.length = len ∧
        ∀ f ∈ r.edges, f ∈ Q'.edges
      have hP_hit_ex : ∃ len, P_hit_p len :=
        ⟨Q'.length, z, Q', hQ'_path,
          Walk.start_mem_support p_zv1, rfl, fun _ hf ↦ hf⟩
      obtain ⟨w, r_w, hrw_path, hw_pzv1, _, hrw_sub⟩ := Nat.find_spec hP_hit_ex
      let p_wv1 : G.Walk w v_1 := p_zv1.dropUntil w hw_pzv1
      have hpwv1_path : p_wv1.IsPath := hp_zv1_path.dropUntil hw_pzv1
      have hv1_not_rw : v_1 ∉ r_w.support := by
        intro hv1_mem
        rcases hrw_eq : r_w with _ | @⟨_, w1, _, hadj1, r1⟩
        · rw [hrw_eq, Walk.support_nil, List.mem_singleton] at hv1_mem
          exact hz1_not_CB hv1_mem.symm
        · rw [hrw_eq] at hv1_mem
          obtain ⟨f, hf_rw, hv1_f⟩ :=
            exists_mem_edges_of_mem_support (Walk.cons hadj1 r1) hv1_mem (by simp)
          have hf_Q' : f ∈ Q'.edges := hrw_sub f (hrw_eq ▸ hf_rw)
          induction f using Sym2.ind with
          | _ a b =>
            rw [Sym2.mem_iff] at hv1_f
            rcases hv1_f with rfl | rfl
            · exact hv1_not_Q' (Walk.fst_mem_support_of_mem_edges Q' hf_Q')
            · exact hv1_not_Q' (Walk.snd_mem_support_of_mem_edges Q' hf_Q')
      have hdisj_rw_pwv1 : ∀ u ∈ r_w.support, u ∈ p_wv1.support → u = w := by
        intro u hu1 hu2
        by_contra hne_w
        have hu_pzv1 : u ∈ p_zv1.support :=
          Walk.support_dropUntil_subset_support p_zv1 hw_pzv1 hu2
        let r_u := r_w.takeUntil u hu1
        have hru_len : r_u.length < Nat.find hP_hit_ex := by
          have hspec := Walk.take_spec r_w hu1
          have hlen_eq : r_u.length + (r_w.dropUntil u hu1).length = r_w.length := by
            rw [← Walk.length_append, hspec]
          have hdrop_ne := walk_length_ne_zero_of_ne (r_w.dropUntil u hu1) hne_w
          obtain ⟨_, _, _, hfind_eq, _⟩ := Nat.find_spec hP_hit_ex
          omega
        exact Nat.find_min hP_hit_ex hru_len
          ⟨u, r_u, hrw_path.takeUntil hu1, hu_pzv1, rfl,
           fun f hf ↦ hrw_sub f (edges_takeUntil_subset r_w hu1 f hf)⟩
      have hp_full : (r_w.append p_wv1).IsPath :=
        isPath_append_of_disjoint hrw_path hpwv1_path hdisj_rw_pwv1
      let C_alt : G.Walk v_1 v_1 := Walk.cons hadj_z1 (r_w.append p_wv1)
      have hC_alt_cyc : C_alt.IsCycle := by
        refine { edges_nodup := ?_, ne_nil := by simp [C_alt], support_nodup := ?_ }
        · rw [Walk.edges_cons, List.nodup_cons]
          refine ⟨fun hmem ↦ ?_, hp_full.isTrail.edges_nodup⟩
          rw [Walk.edges_append, List.mem_append] at hmem
          rcases hmem with h1 | h2
          · have hnd := (hQ_eq ▸ hQ_path).isTrail.edges_nodup
            rw [Walk.edges_cons, List.nodup_cons] at hnd
            exact hnd.1 (hrw_sub _ h1)
          · have he_CB : s(v_1, z1) ∈ CB.edges :=
              hp_zv1_sub _ (edges_dropUntil_subset p_zv1 hw_pzv1 _ h2)
            exact hQ_notCB s(v_1, z1) (by rw [hQ_eq]; simp [Walk.edges_cons]) he_CB
        · simp only [C_alt, Walk.support_cons, List.tail_cons]
          exact hp_full.support_nodup
      have hC_alt_ne_CB : C_alt.edges.toFinset ≠ CB.edges.toFinset := by
        intro heq
        have hmem_f : s(v_1, z1) ∈ CB.edges.toFinset :=
          heq ▸ List.mem_toFinset.mpr (by simp [C_alt, Walk.edges_cons])
        exact hQ_notCB s(v_1, z1) (by rw [hQ_eq]; simp [Walk.edges_cons])
          (List.mem_toFinset.mp hmem_f)
      have h_not_disj_alt : ¬ Disjoint C_alt.edges.toFinset CB.edges.toFinset := by
        rw [Finset.not_disjoint_iff]
        have hw_ne_v1 : w ≠ v_1 := fun hwv1 ↦ hv1_not_rw (hwv1 ▸ Walk.end_mem_support r_w)
        rcases hpw_eq : p_wv1 with _ | @⟨_, w_next, _, hadj_wn, pw'⟩
        · exact absurd rfl hw_ne_v1
        · refine ⟨s(w, w_next), List.mem_toFinset.mpr ?_, List.mem_toFinset.mpr ?_⟩
          · simp [C_alt, Walk.edges_cons, Walk.edges_append, hpw_eq]
          · refine hp_zv1_sub _ (edges_dropUntil_subset p_zv1 hw_pzv1 _ ?_)
            change s(w, w_next) ∈ p_wv1.edges; rw [hpw_eq]; simp [Walk.edges_cons]
      exact h_not_disj_alt (hclaim1 C_alt CB hC_alt_cyc hCB hC_alt_ne_CB)

private lemma exists_inBridgeClass_lt_of_min_cycle_path {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ} (hG : InBridgeClass G n k)
    (hclaim1 : ∀ ⦃u v : V⦄ (p₁ : G.Walk u u) (p₂ : G.Walk v v),
      p₁.IsCycle → p₂.IsCycle → p₁.edges.toFinset ≠ p₂.edges.toFinset →
      Disjoint p₁.edges.toFinset p₂.edges.toFinset)
    {a₀ b₀ u_1 v_1 : V} {CA : G.Walk a₀ a₀} {CB : G.Walk b₀ b₀} {P : G.Walk u_1 v_1}
    (hCA : CA.IsCycle) (hCB : CB.IsCycle)
    (hdisj_v : ∀ z ∈ CA.support, z ∉ CB.support)
    (hP_path : P.IsPath) (hu1_CA : u_1 ∈ CA.support) (hv1_CB : v_1 ∈ CB.support)
    (hP_len : 1 ≤ P.length)
    (hP_only_ends : ∀ z ∈ P.support, (z ∈ CA.support → z = u_1) ∧ (z ∈ CB.support → z = v_1))
    (hP_bridges : ∀ e ∈ P.edges, G.IsBridge e)
    (h_deg_le : G.degree u_1 ≤ G.degree v_1) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      InBridgeClass G' n k ∧ G'.somborIndex < G.somborIndex := by
  classical
  obtain ⟨u_2, _, _, hu12_CA, _⟩ := cycle_exists_two_neighbors hCA hu1_CA
  have hadj_u12 : G.Adj u_1 u_2 := CA.adj_of_mem_edges hu12_CA
  obtain ⟨p₁, hp₁_path, hp₁_sub, hp₁_not⟩ :=
    exists_path_along_cycle_avoiding_edge hCA hu12_CA
  obtain ⟨hCB_rot, hCB_rot_e⟩ := rotate_isCycle hCB hv1_CB
  let CB_rot := (CB.dropUntil v_1 hv1_CB).append (CB.takeUntil v_1 hv1_CB)
  change CB_rot.IsCycle at hCB_rot
  change ∀ f, f ∈ CB_rot.edges ↔ f ∈ CB.edges at hCB_rot_e
  rcases hCB_eq : CB_rot with _ | @⟨_, v_l, _, hadj_v1l, q_rot⟩
  · exact absurd hCB_eq hCB_rot.ne_nil
  · rw [hCB_eq] at hCB_rot hCB_rot_e
    have hq_rot_path : q_rot.IsPath := by
      rw [Walk.isPath_def]; simpa [Walk.support_cons] using hCB_rot.support_nodup
    rcases hq_rev_eq : q_rot.reverse with _ | @⟨_, v_2, _, hadj_v12, p₂⟩
    · exact absurd rfl (G.ne_of_adj hadj_v1l)
    · have hq_rev_path : (Walk.cons hadj_v12 p₂).IsPath := by
        rw [← hq_rev_eq]; exact hq_rot_path.reverse
      obtain ⟨hp₂_path, hv1_not_p₂⟩ := (Walk.cons_isPath_iff hadj_v12 p₂).mp hq_rev_path
      have hv12_CB : s(v_1, v_2) ∈ CB.edges := by
        refine (hCB_rot_e _).mp ?_
        rw [Walk.edges_cons, List.mem_cons]
        right
        rw [← List.mem_reverse, ← Walk.edges_reverse, hq_rev_eq]
        simp [Walk.edges_cons]
      have hv1l_CB : s(v_1, v_l) ∈ CB.edges :=
        (hCB_rot_e _).mp (by simp [Walk.edges_cons])
      have hp₂_sub : ∀ f ∈ p₂.edges, f ∈ CB.edges := by
        intro f hf
        refine (hCB_rot_e f).mp ?_
        rw [Walk.edges_cons, List.mem_cons]
        right
        rw [← List.mem_reverse, ← Walk.edges_reverse, hq_rev_eq]
        simp [Walk.edges_cons, hf]
      have hv2_ne_vl : v_2 ≠ v_l := by
        intro heq
        subst heq
        have hnd_e := hCB_rot.isTrail.edges_nodup
        rw [Walk.edges_cons, List.nodup_cons] at hnd_e
        apply hnd_e.1
        rw [← List.mem_reverse, ← Walk.edges_reverse, hq_rev_eq, Walk.edges_cons,
          List.mem_cons, Sym2.eq_swap]
        exact Or.inl rfl
      have hu2_CA : u_2 ∈ CA.support := Walk.snd_mem_support_of_mem_edges CA hu12_CA
      have hv2_CB : v_2 ∈ CB.support := Walk.snd_mem_support_of_mem_edges CB hv12_CB
      have hvl_CB : v_l ∈ CB.support := Walk.snd_mem_support_of_mem_edges CB hv1l_CB
      have hu1_ne_u2 : u_1 ≠ u_2 := G.ne_of_adj hadj_u12
      have hv1_ne_v2 : v_1 ≠ v_2 := G.ne_of_adj hadj_v12
      have hv1_ne_vl : v_1 ≠ v_l := G.ne_of_adj hadj_v1l
      have hu1_ne_v1 : u_1 ≠ v_1 := fun h ↦ hdisj_v u_1 hu1_CA (h ▸ hv1_CB)
      have hu1_ne_v2 : u_1 ≠ v_2 := fun h ↦ hdisj_v u_1 hu1_CA (h ▸ hv2_CB)
      have hu1_ne_vl : u_1 ≠ v_l := fun h ↦ hdisj_v u_1 hu1_CA (h ▸ hvl_CB)
      have hu2_ne_v1 : u_2 ≠ v_1 := fun h ↦ hdisj_v u_2 hu2_CA (h ▸ hv1_CB)
      have hu2_ne_v2 : u_2 ≠ v_2 := fun h ↦ hdisj_v u_2 hu2_CA (h ▸ hv2_CB)
      have hu2_ne_vl : u_2 ≠ v_l := fun h ↦ hdisj_v u_2 hu2_CA (h ▸ hvl_CB)
      have hnodup_5 : ([u_1, u_2, v_1, v_2, v_l] : List V).Nodup := by
        simp [hu1_ne_u2, hu1_ne_v1, hu1_ne_v2, hu1_ne_vl,
          hu2_ne_v1, hu2_ne_v2, hu2_ne_vl, hv1_ne_v2, hv1_ne_vl, hv2_ne_vl]
      have hex_eP : ∃ (ep1 ep2 : V), s(ep1, ep2) ∈ P.edges := by
        rcases P with _ | @⟨_, wP, _, hadjP, P'⟩
        · simp at hP_len
        · exact ⟨u_1, wP, by simp [Walk.edges_cons]⟩
      obtain ⟨ep1, ep2, heP_mem⟩ := hex_eP
      have hp1_len_pos : 1 ≤ p₁.length := by
        cases p₁ with
        | nil => exact absurd rfl hu1_ne_u2
        | cons _ _ => simp
      have hp2_len_pos : 1 ≤ p₂.length := by
        cases p₂ with
        | nil => exact absurd rfl hv2_ne_vl
        | cons _ _ => simp
      have h_not_u2v2 : ¬ G.Adj u_2 v_2 := by
        intro hadj_22
        have hdisj_p1_P : ∀ z ∈ p₁.reverse.support, z ∈ P.support → z = u_1 := by
          intro z hzp1 hzP
          rw [Walk.support_reverse, List.mem_reverse] at hzp1
          have hzCA : z ∈ CA.support := by
            rcases exists_mem_edges_of_mem_support p₁ hzp1 hp1_len_pos with
              ⟨f, hf, hzf⟩
            have hfCA := hp₁_sub f hf
            induction f using Sym2.ind with
            | _ a b =>
              rw [Sym2.mem_iff] at hzf
              rcases hzf with rfl | rfl
              · exact Walk.fst_mem_support_of_mem_edges CA hfCA
              · exact Walk.snd_mem_support_of_mem_edges CA hfCA
          exact (hP_only_ends z hzP).1 hzCA
        have hwalk_u2 : (p₁.reverse.append P).IsPath :=
          isPath_append_of_disjoint hp₁_path.reverse hP_path hdisj_p1_P
        have hv2_not_wu2 : v_2 ∉ (p₁.reverse.append P).support := by
          simp only [Walk.support_append, Walk.support_reverse, List.mem_append,
            List.mem_reverse, not_or]
          refine ⟨fun hv2_p1 ↦ ?_, fun hv2_P ↦
            hv1_ne_v2.symm ((hP_only_ends v_2 (List.mem_of_mem_tail hv2_P)).2 hv2_CB)⟩
          rcases exists_mem_edges_of_mem_support p₁ hv2_p1 hp1_len_pos with
            ⟨f, hf, hv2f⟩
          have hfCA := hp₁_sub f hf
          induction f using Sym2.ind with
          | _ a b =>
            rw [Sym2.mem_iff] at hv2f
            rcases hv2f with rfl | rfl
            · exact hdisj_v v_2 (Walk.fst_mem_support_of_mem_edges CA hfCA) hv2_CB
            · exact hdisj_v v_2 (Walk.snd_mem_support_of_mem_edges CA hfCA) hv2_CB
        have hcyc_22 : (Walk.cons hadj_v12
            (Walk.cons hadj_22.symm (p₁.reverse.append P))).IsCycle := by
          refine isCycle_of_path_cons
            ((Walk.cons_isPath_iff hadj_22.symm (p₁.reverse.append P)).mpr ⟨hwalk_u2, hv2_not_wu2⟩)
            hadj_v12 ?_
          simp only [Walk.edges_cons, Walk.edges_append, Walk.edges_reverse, List.mem_cons,
            List.mem_append, List.mem_reverse, not_or]
          refine ⟨?_,
            fun h ↦ hdisj_v v_2 (Walk.snd_mem_support_of_mem_edges CA (hp₁_sub _ h)) hv2_CB,
            fun h ↦ hv1_ne_v2.symm ((hP_only_ends v_2
              (Walk.snd_mem_support_of_mem_edges P h)).2 hv2_CB)⟩
          rw [Sym2.eq_iff]
          rintro (⟨h1, _⟩ | ⟨h1, _⟩)
          · exact hv1_ne_v2 h1
          · exact hu2_ne_v1 h1.symm
        exact (isBridge_iff_not_mem_cycle (P.adj_of_mem_edges heP_mem)).mp
          (hP_bridges s(ep1, ep2) heP_mem)
          (Walk.cons hadj_v12 (Walk.cons hadj_22.symm (p₁.reverse.append P))) hcyc_22
          (by simp [Walk.edges_cons, Walk.edges_append, heP_mem])
      have h_not_u1vl : ¬ G.Adj u_1 v_l := by
        intro hadj_1l
        have hvl_not_P : v_l ∉ P.support := fun hvlP ↦
          hv1_ne_vl.symm ((hP_only_ends v_l hvlP).2 hvl_CB)
        have hcyc_1l : (Walk.cons hadj_v1l (Walk.cons hadj_1l.symm P)).IsCycle := by
          refine isCycle_of_path_cons
            ((Walk.cons_isPath_iff hadj_1l.symm P).mpr ⟨hP_path, hvl_not_P⟩) hadj_v1l ?_
          simp only [Walk.edges_cons, List.mem_cons, not_or]
          refine ⟨?_, fun h ↦ hvl_not_P (Walk.snd_mem_support_of_mem_edges P h)⟩
          rw [Sym2.eq_iff]
          rintro (⟨h1, _⟩ | ⟨h1, _⟩)
          · exact hv1_ne_vl h1
          · exact hu1_ne_v1 h1.symm
        exact (isBridge_iff_not_mem_cycle (P.adj_of_mem_edges heP_mem)).mp
          (hP_bridges s(ep1, ep2) heP_mem) (Walk.cons hadj_v1l (Walk.cons hadj_1l.symm P)) hcyc_1l
          (by simp [Walk.edges_cons, heP_mem])
      let D : Finset (Sym2 V) := {s(u_1, u_2), s(v_1, v_2), s(v_1, v_l)}
      let A : Finset (Sym2 V) := {s(u_2, v_2), s(u_1, v_l)}
      let G' := switchEdges G D A
      have hadj'_iff : ∀ x y, G'.Adj x y ↔ (G.Adj x y ∧ s(x, y) ∉ D) ∨ (s(x, y) ∈ A ∧ x ≠ y) := by
        intro x y; simp [G', switchEdges_adj]
      have hD_not_br : ∀ e ∈ D, ¬ G.IsBridge e := by
        intro e he
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact (isBridge_iff_not_mem_cycle hadj_u12).mp.mt (fun h ↦ h CA hCA hu12_CA)
        · exact (isBridge_iff_not_mem_cycle hadj_v12).mp.mt (fun h ↦ h CB hCB hv12_CB)
        · exact (isBridge_iff_not_mem_cycle hadj_v1l).mp.mt (fun h ↦ h CB hCB hv1l_CB)
      have hP_not_D : ∀ e ∈ P.edges, e ∉ D := fun e he heD ↦
        hD_not_br e heD (hP_bridges e he)
      have hP_G' : ∀ e ∈ P.edges, e ∈ G'.edgeSet := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeSet, hadj'_iff]
          exact Or.inl ⟨P.adj_of_mem_edges he, hP_not_D _ he⟩
      let P' : G'.Walk u_1 v_1 := P.transfer G' fun e he ↦ hP_G' e he
      have hp1_not_D : ∀ e ∈ p₁.edges, e ∉ D := by
        intro e he heD
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at heD
        rcases heD with rfl | rfl | rfl
        · exact hp₁_not he
        · exact hdisj_v v_2 (Walk.snd_mem_support_of_mem_edges CA (hp₁_sub _ he)) hv2_CB
        · exact hdisj_v v_l (Walk.snd_mem_support_of_mem_edges CA (hp₁_sub _ he)) hvl_CB
      have hp2_not_D : ∀ e ∈ p₂.edges, e ∉ D := by
        intro e he heD
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at heD
        rcases heD with rfl | rfl | rfl
        · exact hdisj_v u_1 hu1_CA (Walk.fst_mem_support_of_mem_edges CB (hp₂_sub _ he))
        · exact hv1_not_p₂ (Walk.fst_mem_support_of_mem_edges p₂ he)
        · exact hv1_not_p₂ (Walk.fst_mem_support_of_mem_edges p₂ he)
      have hp1_G' : ∀ e ∈ p₁.edges, e ∈ G'.edgeSet := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeSet, hadj'_iff]
          exact Or.inl ⟨p₁.adj_of_mem_edges he, hp1_not_D _ he⟩
      have hp2_G' : ∀ e ∈ p₂.edges, e ∈ G'.edgeSet := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeSet, hadj'_iff]
          exact Or.inl ⟨p₂.adj_of_mem_edges he, hp2_not_D _ he⟩
      have hadj_u1vl' : G'.Adj u_1 v_l :=
        (hadj'_iff _ _).mpr (Or.inr ⟨by simp [A], hu1_ne_vl⟩)
      have hadj_v2u2' : G'.Adj v_2 u_2 :=
        (hadj'_iff _ _).mpr (Or.inr ⟨by simp [A, Sym2.eq_swap], hu2_ne_v2.symm⟩)
      let p1'_rev : G'.Walk u_2 u_1 :=
        (p₁.transfer G' fun e he ↦ hp1_G' e he).reverse
      let p2'_rev : G'.Walk v_l v_2 :=
        (p₂.transfer G' fun e he ↦ hp2_G' e he).reverse
      let path_C' : G'.Walk u_2 v_2 :=
        p1'_rev.append (Walk.cons hadj_u1vl' p2'_rev)
      have hdisj_p1_p2 : ∀ z ∈ p₁.support, z ∈ (v_l :: p₂.support) → False := by
        intro z hz1 hz2
        have hzCA : z ∈ CA.support := by
          rcases exists_mem_edges_of_mem_support p₁ hz1 hp1_len_pos with
            ⟨f, hf, hzf⟩
          have hfCA := hp₁_sub f hf
          induction f using Sym2.ind with
          | _ a b =>
            rw [Sym2.mem_iff] at hzf
            rcases hzf with rfl | rfl
            · exact Walk.fst_mem_support_of_mem_edges CA hfCA
            · exact Walk.snd_mem_support_of_mem_edges CA hfCA
        simp only [List.mem_cons] at hz2
        have hzCB : z ∈ CB.support := by
          rcases hz2 with rfl | hzp2
          · exact hvl_CB
          · rcases exists_mem_edges_of_mem_support p₂ hzp2 hp2_len_pos with
              ⟨f, hf, hzf⟩
            have hfCB := hp₂_sub f hf
            induction f using Sym2.ind with
            | _ a b =>
              rw [Sym2.mem_iff] at hzf
              rcases hzf with rfl | rfl
              · exact Walk.fst_mem_support_of_mem_edges CB hfCB
              · exact Walk.snd_mem_support_of_mem_edges CB hfCB
        exact hdisj_v z hzCA hzCB
      have hpath_C' : path_C'.IsPath := by
        refine isPath_append_of_disjoint
          (hp₁_path.transfer fun e he ↦ hp1_G' e he).reverse
          ((Walk.cons_isPath_iff hadj_u1vl' p2'_rev).mpr
            ⟨(hp₂_path.transfer fun e he ↦ hp2_G' e he).reverse, fun hu1_mem ↦ ?_⟩)
          (fun z hz1 hz2 ↦ ?_)
        · rw [Walk.support_reverse, Walk.support_transfer, List.mem_reverse] at hu1_mem
          exact False.elim (hdisj_p1_p2 u_1 (Walk.start_mem_support p₁)
            (List.mem_cons_of_mem _ hu1_mem))
        · rw [Walk.support_reverse, Walk.support_transfer, List.mem_reverse] at hz1
          simp only [Walk.support_cons, List.mem_cons] at hz2
          rcases hz2 with hz_eq | hz2'
          · exact hz_eq
          · rw [Walk.support_reverse, Walk.support_transfer, List.mem_reverse] at hz2'
            exact False.elim (hdisj_p1_p2 z hz1 (List.mem_cons_of_mem _ hz2'))
      let C' : G'.Walk v_2 v_2 := Walk.cons hadj_v2u2' path_C'
      have hC'_cyc : C'.IsCycle := by
        refine isCycle_of_path_cons hpath_C' hadj_v2u2' ?_
        simp only [path_C', p1'_rev, p2'_rev, Walk.edges_append, Walk.edges_cons,
          Walk.edges_reverse, Walk.edges_transfer, List.mem_append, List.mem_cons,
          List.mem_reverse, not_or]
        refine ⟨fun h ↦ hdisj_v v_2
            (Walk.fst_mem_support_of_mem_edges CA (hp₁_sub _ h)) hv2_CB,
          ?_,
          fun h ↦ hdisj_v u_2 hu2_CA
            (Walk.snd_mem_support_of_mem_edges CB (hp₂_sub _ h))⟩
        rw [Sym2.eq_iff]
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hu1_ne_v2 h1.symm
        · exact hv2_ne_vl h1
      have hu1_C' : u_1 ∈ C'.support := by
        simp [C', path_C', p1'_rev, Walk.support_cons, Walk.support_append]
      have hu2_C' : u_2 ∈ C'.support := by
        simp [C', path_C', p1'_rev, Walk.support_cons, Walk.support_append]
      have hv2_C' : v_2 ∈ C'.support := by
        simp [C', Walk.support_cons]
      have hvl_C' : v_l ∈ C'.support := by
        simp [C', path_C', p2'_rev, Walk.support_cons, Walk.support_append]
      have hG'_conn : G'.Connected := by
        have hC'_reach : ∀ x ∈ C'.support, ∀ y ∈ C'.support, G'.Reachable x y := by
          intro x hx y hy
          obtain ⟨p, _, _⟩ := exists_path_along_cycle_between hC'_cyc hx hy
          exact p.reachable
        have hreach_G' : ∀ {a b : V} (q : G.Walk a b), G'.Reachable a b := by
          intro a b q
          induction q with
          | nil => rfl
          | @cons x y w hadj _ ih =>
            have hxy : G'.Reachable x y := by
              by_cases hD : s(x, y) ∈ D
              · simp only [D, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hD
                rcases hD with (⟨hx, hy⟩ | ⟨hx, hy⟩) | (⟨hx, hy⟩ | ⟨hx, hy⟩) |
                  (⟨hx, hy⟩ | ⟨hx, hy⟩)
                · rw [hx, hy]; exact hC'_reach u_1 hu1_C' u_2 hu2_C'
                · rw [hx, hy]; exact hC'_reach u_2 hu2_C' u_1 hu1_C'
                · rw [hx, hy]; exact P'.reachable.symm.trans (hC'_reach u_1 hu1_C' v_2 hv2_C')
                · rw [hx, hy]; exact (hC'_reach v_2 hv2_C' u_1 hu1_C').trans P'.reachable
                · rw [hx, hy]; exact P'.reachable.symm.trans (hC'_reach u_1 hu1_C' v_l hvl_C')
                · rw [hx, hy]; exact (hC'_reach v_l hvl_C' u_1 hu1_C').trans P'.reachable
              · exact Adj.reachable ((hadj'_iff _ _).mpr (Or.inl ⟨hadj, hD⟩))
            exact hxy.trans ih
        refine (connected_iff_exists_forall_reachable G').mpr ⟨u_1, fun z ↦ ?_⟩
        obtain ⟨q⟩ := hG.connected.preconnected u_1 z
        exact hreach_G' q
      have hbr_eq : bridgeFinset G' = bridgeFinset G := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [mem_bridgeFinset, mem_edgeSet]
          by_cases heC' : s(x, y) ∈ C'.edges
          · have hadj' : G'.Adj x y := C'.adj_of_mem_edges heC'
            have hnot_br' : ¬ G'.IsBridge s(x, y) :=
              (isBridge_iff_not_mem_cycle hadj').not.mpr (by
                push Not; exact ⟨v_2, C', hC'_cyc, heC'⟩)
            simp only [hadj', hnot_br', true_and, false_iff, not_and]
            intro hadjG hbrG
            have heG_or_A := (hadj'_iff x y).mp hadj'
            rcases heG_or_A with ⟨_, _⟩ | ⟨heA, _⟩
            · simp only [C', path_C', p1'_rev, p2'_rev, Walk.edges_cons, Walk.edges_append,
                Walk.edges_reverse, Walk.edges_transfer, List.mem_cons, List.mem_append,
                List.mem_reverse] at heC'
              rcases heC' with h1 | h2 | h3 | h4
              · exact h_not_u2v2 (by rw [Sym2.eq_iff] at h1; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  <;> [exact hadjG.symm; exact hadjG])
              · exact (isBridge_iff_not_mem_cycle hadjG).mp hbrG CA hCA (hp₁_sub _ h2)
              · exact h_not_u1vl (by rw [Sym2.eq_iff] at h3; rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  <;> [exact hadjG; exact hadjG.symm])
              · exact (isBridge_iff_not_mem_cycle hadjG).mp hbrG CB hCB (hp₂_sub _ h4)
            · simp only [A, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at heA
              rcases heA with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact h_not_u2v2 hadjG
              · exact h_not_u2v2 hadjG.symm
              · exact h_not_u1vl hadjG
              · exact h_not_u1vl hadjG.symm
          · by_cases heD : s(x, y) ∈ D
            · have hnot_adj' : ¬ G'.Adj x y := by
                rw [hadj'_iff]; push Not
                refine ⟨fun _ ↦ heD, fun heA ↦ False.elim (by
                  simp only [A, Finset.mem_insert, Finset.mem_singleton] at heA
                  rcases heA with hA | hA
                  · exact heC' (by rw [hA]; simp [C', Walk.edges_cons, Sym2.eq_swap])
                  · exact heC' (by
                      rw [hA]; simp [C', path_C', Walk.edges_cons, Walk.edges_append]))⟩
              simp only [hnot_adj', false_and, false_iff, not_and]
              intro _ hbrG
              exact hD_not_br s(x, y) heD hbrG
            · have hadj_iff : G'.Adj x y ↔ G.Adj x y := by
                rw [hadj'_iff]
                refine ⟨?_, fun h ↦ Or.inl ⟨h, heD⟩⟩
                rintro (⟨h, _⟩ | ⟨heA, _⟩)
                · exact h
                · exfalso
                  simp only [A, Finset.mem_insert, Finset.mem_singleton] at heA
                  rcases heA with hA | hA
                  · exact heC' (by rw [hA]; simp [C', Walk.edges_cons, Sym2.eq_swap])
                  · exact heC' (by rw [hA]; simp [C', path_C', Walk.edges_cons, Walk.edges_append])
              by_cases hadjG : G.Adj x y
              · have hadj' : G'.Adj x y := hadj_iff.mpr hadjG
                simp only [hadj', hadjG, true_and]
                by_cases heP : s(x, y) ∈ P.edges
                · have hbrG : G.IsBridge s(x, y) := hP_bridges s(x, y) heP
                  simp only [hbrG, iff_true]
                  let H := G.deleteEdges {s(x, y), s(v_1, v_2), s(v_1, v_l)}
                  have h_not_v2 : ¬ H.Reachable v_1 v_2 :=
                    not_reachable_cycle_vertex_in_deleted (q_rot := q_rot) (hadj_v1l := hadj_v1l)
                      hclaim1 hCB hv1_CB hv2_CB hv1_ne_v2 hq_rev_eq hCB_rot_e hv1_not_p₂
                  have h_not_vl : ¬ H.Reachable v_1 v_l :=
                    not_reachable_cycle_vertex_in_deleted (q_rot := q_rot) (hadj_v1l := hadj_v1l)
                      hclaim1 hCB hv1_CB hvl_CB hv1_ne_vl hq_rev_eq hCB_rot_e hv1_not_p₂
                  have h_sides : (H.Reachable x u_1 ∧ H.Reachable y v_1) ∨
                      (H.Reachable x v_1 ∧ H.Reachable y u_1) := by
                    refine exists_reachable_sides_in_subgraph hP_path heP ?_
                    intro f hf hne u v heq
                    rw [deleteEdges_adj]
                    have hadj_uv : G.Adj u v := P.adj_of_mem_edges (heq ▸ hf)
                    refine ⟨hadj_uv, ?_⟩
                    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                    refine ⟨fun h ↦ hne (heq.trans h), fun h ↦ ?_, fun h ↦ ?_⟩
                    · exact hP_not_D f hf (by rw [heq, h]; simp [D])
                    · exact hP_not_D f hf (by rw [heq, h]; simp [D])
                  have h_not_u1 : ¬ H.Reachable v_1 u_1 := by
                    intro h_v1_u1
                    have h_del_u1 : (G.deleteEdges {s(x, y)}).Reachable v_1 u_1 := by
                      refine h_v1_u1.mono (fun a b hab ↦ ?_)
                      rw [deleteEdges_adj] at hab ⊢
                      exact ⟨hab.1, fun h ↦
                        hab.2 (Set.mem_singleton_iff.mp h ▸ Set.mem_insert _ _)⟩
                    have h_sides_del : ((G.deleteEdges {s(x, y)}).Reachable x u_1 ∧
                        (G.deleteEdges {s(x, y)}).Reachable y v_1) ∨
                        ((G.deleteEdges {s(x, y)}).Reachable x v_1 ∧
                        (G.deleteEdges {s(x, y)}).Reachable y u_1) := by
                      refine exists_reachable_sides_in_subgraph hP_path heP ?_
                      intro f hf hne u v heq
                      rw [deleteEdges_adj]
                      exact ⟨P.adj_of_mem_edges (heq ▸ hf),
                        fun h ↦ hne (heq.trans (Set.mem_singleton_iff.mp h))⟩
                    rw [isBridge_iff] at hbrG
                    rcases h_sides_del with ⟨hxa, hyv⟩ | ⟨hxv, hyu⟩
                    · exact hbrG ((hxa.trans h_del_u1.symm).trans hyv.symm)
                    · exact hbrG (hxv.trans (h_del_u1.trans hyu.symm))
                  have h_not_u2 : ¬ H.Reachable v_1 u_2 := by
                    intro h_v1_u2
                    have hadj_H_12 : H.Adj u_1 u_2 := by
                      rw [deleteEdges_adj]
                      refine ⟨hadj_u12, ?_⟩
                      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                      refine ⟨fun h ↦ heD (by rw [← h]; simp [D]),
                        fun h ↦ ?_,
                        fun h ↦ ?_⟩
                      · rw [Sym2.eq_iff] at h
                        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
                        · exact hu1_ne_v1 h1
                        · exact hu1_ne_v2 h1
                      · rw [Sym2.eq_iff] at h
                        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
                        · exact hu1_ne_v1 h1
                        · exact hu1_ne_vl h1
                    exact h_not_u1 (h_v1_u2.trans (Adj.reachable hadj_H_12).symm)
                  have h_inv : ∀ {a b : V}, (G'.deleteEdges {s(x, y)}).Adj a b →
                      (H.Reachable v_1 a ↔ H.Reachable v_1 b) := by
                    intro a b hab
                    rw [deleteEdges_adj, Set.mem_singleton_iff, hadj'_iff] at hab
                    rcases hab with ⟨⟨hadjG_ab, hnotD⟩ | ⟨heA, _⟩, hne_xy⟩
                    · have hadjH_ab : H.Adj a b := by
                        rw [deleteEdges_adj]
                        refine ⟨hadjG_ab, ?_⟩
                        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                        exact ⟨hne_xy,
                          fun h ↦ hnotD (by rw [h]; simp [D]),
                          fun h ↦ hnotD (by rw [h]; simp [D])⟩
                      exact ⟨fun h ↦ h.trans (Adj.reachable hadjH_ab),
                        fun h ↦ h.trans (Adj.reachable hadjH_ab).symm⟩
                    · have ha_not : ¬ H.Reachable v_1 a := by
                        simp only [A, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at heA
                        rcases heA with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩)
                        · exact h_not_u2
                        · exact h_not_v2
                        · exact h_not_u1
                        · exact h_not_vl
                      have hb_not : ¬ H.Reachable v_1 b := by
                        simp only [A, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at heA
                        rcases heA with (⟨_, rfl⟩ | ⟨_, rfl⟩) | (⟨_, rfl⟩ | ⟨_, rfl⟩)
                        · exact h_not_v2
                        · exact h_not_u2
                        · exact h_not_vl
                        · exact h_not_u1
                      exact ⟨fun h ↦ absurd h ha_not, fun h ↦ absurd h hb_not⟩
                  rw [isBridge_iff]
                  rintro ⟨w⟩
                  have h_walk_inv : ∀ {a b : V} (q : (G'.deleteEdges {s(x, y)}).Walk a b),
                      H.Reachable v_1 a ↔ H.Reachable v_1 b := by
                    intro a b q
                    induction q with
                    | nil => rfl
                    | @cons u v z huv _ ih => exact (h_inv huv).trans ih
                  have hxy_iff := h_walk_inv w
                  rcases h_sides with ⟨hxu1, hyv1⟩ | ⟨hxv1, hyu1⟩
                  · have hx_not : ¬ H.Reachable v_1 x := fun h ↦ h_not_u1 (h.trans hxu1)
                    exact hx_not (hxy_iff.mpr hyv1.symm)
                  · have hy_not : ¬ H.Reachable v_1 y := fun h ↦ h_not_u1 (h.trans hyu1)
                    exact hy_not (hxy_iff.mp hxv1.symm)
                · rw [isBridge_iff_forall_walk_mem_edges, isBridge_iff_forall_walk_mem_edges]
                  refine ⟨fun hbr' q ↦ ?_, fun hbrG p ↦ ?_⟩
                  · by_contra hnot_q
                    have hreroute : ∀ {a b : V} (w : G.Walk a b),
                        s(x, y) ∉ w.edges → ∃ r : G'.Walk a b, s(x, y) ∉ r.edges := by
                      intro a b w
                      induction w with
                      | nil => intro _; exact ⟨Walk.nil, by simp⟩
                      | @cons u v z huv w' ih =>
                        intro hnot_w
                        rw [Walk.edges_cons, List.mem_cons, not_or] at hnot_w
                        obtain ⟨r', hr'⟩ := ih hnot_w.2
                        by_cases huv_D : s(u, v) ∈ D
                        · simp only [D, Finset.mem_insert, Finset.mem_singleton,
                            Sym2.eq_iff] at huv_D
                          have hex_uv : ∃ r_uv : G'.Walk u v, s(x, y) ∉ r_uv.edges := by
                            rcases huv_D with
                              (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
                              (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                            · obtain ⟨p_uv, _, hpuv⟩ :=
                                exists_path_along_cycle_between hC'_cyc hu1_C' hu2_C'
                              exact ⟨p_uv, fun h ↦ heC' (hpuv _ h)⟩
                            · obtain ⟨p_uv, _, hpuv⟩ :=
                                exists_path_along_cycle_between hC'_cyc hu2_C' hu1_C'
                              exact ⟨p_uv, fun h ↦ heC' (hpuv _ h)⟩
                            · obtain ⟨p_uv, _, hpuv⟩ :=
                                exists_path_along_cycle_between hC'_cyc hu1_C' hv2_C'
                              refine ⟨P'.reverse.append p_uv, fun h ↦ ?_⟩
                              rw [Walk.edges_append, List.mem_append, Walk.edges_reverse,
                                Walk.edges_transfer, List.mem_reverse] at h
                              rcases h with h1 | h2
                              · exact heP h1
                              · exact heC' (hpuv _ h2)
                            · obtain ⟨p_uv, _, hpuv⟩ :=
                                exists_path_along_cycle_between hC'_cyc hv2_C' hu1_C'
                              refine ⟨p_uv.append P', fun h ↦ ?_⟩
                              rw [Walk.edges_append, List.mem_append, Walk.edges_transfer] at h
                              rcases h with h1 | h2
                              · exact heC' (hpuv _ h1)
                              · exact heP h2
                            · obtain ⟨p_uv, _, hpuv⟩ :=
                                exists_path_along_cycle_between hC'_cyc hu1_C' hvl_C'
                              refine ⟨P'.reverse.append p_uv, fun h ↦ ?_⟩
                              rw [Walk.edges_append, List.mem_append, Walk.edges_reverse,
                                Walk.edges_transfer, List.mem_reverse] at h
                              rcases h with h1 | h2
                              · exact heP h1
                              · exact heC' (hpuv _ h2)
                            · obtain ⟨p_uv, _, hpuv⟩ :=
                                exists_path_along_cycle_between hC'_cyc hvl_C' hu1_C'
                              refine ⟨p_uv.append P', fun h ↦ ?_⟩
                              rw [Walk.edges_append, List.mem_append, Walk.edges_transfer] at h
                              rcases h with h1 | h2
                              · exact heC' (hpuv _ h1)
                              · exact heP h2
                          obtain ⟨r_uv, hruv⟩ := hex_uv
                          refine ⟨r_uv.append r', fun h ↦ ?_⟩
                          rw [Walk.edges_append, List.mem_append] at h
                          rcases h with h1 | h2
                          · exact hruv h1
                          · exact hr' h2
                        · refine ⟨Walk.cons ((hadj'_iff _ _).mpr (Or.inl ⟨huv, huv_D⟩)) r',
                            fun h ↦ ?_⟩
                          rw [Walk.edges_cons, List.mem_cons] at h
                          rcases h with h1 | h2
                          · exact hnot_w.1 h1
                          · exact hr' h2
                    obtain ⟨p, hp⟩ := hreroute q hnot_q
                    exact hp (hbr' p)
                  · by_contra hnot_p
                    have hreroute' : ∀ {a b : V} (w : G'.Walk a b),
                        s(x, y) ∉ w.edges → ∃ r : G.Walk a b, s(x, y) ∉ r.edges := by
                      intro a b w
                      induction w with
                      | nil => intro _; exact ⟨Walk.nil, by simp⟩
                      | @cons u v z huv w' ih =>
                        intro hnot_w
                        rw [Walk.edges_cons, List.mem_cons, not_or] at hnot_w
                        obtain ⟨r', hr'⟩ := ih hnot_w.2
                        by_cases huv_A : s(u, v) ∈ A
                        · simp only [A, Finset.mem_insert, Finset.mem_singleton,
                            Sym2.eq_iff] at huv_A
                          have hex_uv : ∃ r_uv : G.Walk u v, s(x, y) ∉ r_uv.edges := by
                            rcases huv_A with
                              (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                            · refine ⟨Walk.cons hadj_u12.symm
                                  (P.append (Walk.cons hadj_v12 Walk.nil)),
                                fun h ↦ ?_⟩
                              simp only [Walk.edges_cons, Walk.edges_append, Walk.edges_nil,
                                List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
                              rcases h with h1 | hP | h2
                              · exact heD (by rw [h1]; simp [D, Sym2.eq_swap])
                              · exact heP hP
                              · exact heD (by rw [h2]; simp [D])
                            · refine ⟨Walk.cons hadj_v12.symm
                                  (P.reverse.append (Walk.cons hadj_u12 Walk.nil)),
                                fun h ↦ ?_⟩
                              simp only [Walk.edges_cons, Walk.edges_append, Walk.edges_reverse,
                                Walk.edges_nil, List.mem_cons, List.mem_append, List.mem_reverse,
                                List.not_mem_nil, or_false] at h
                              rcases h with h1 | hP | h2
                              · exact heD (by rw [h1]; simp [D, Sym2.eq_swap])
                              · exact heP hP
                              · exact heD (by rw [h2]; simp [D])
                            · refine ⟨P.append (Walk.cons hadj_v1l Walk.nil), fun h ↦ ?_⟩
                              simp only [Walk.edges_append, Walk.edges_cons, Walk.edges_nil,
                                List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
                              rcases h with hP | h2
                              · exact heP hP
                              · exact heD (by rw [h2]; simp [D])
                            · refine ⟨Walk.cons hadj_v1l.symm P.reverse, fun h ↦ ?_⟩
                              simp only [Walk.edges_cons, Walk.edges_reverse, List.mem_cons,
                                List.mem_reverse] at h
                              rcases h with h1 | hP
                              · exact heD (by rw [h1]; simp [D, Sym2.eq_swap])
                              · exact heP hP
                          obtain ⟨r_uv, hruv⟩ := hex_uv
                          refine ⟨r_uv.append r', fun h ↦ ?_⟩
                          rw [Walk.edges_append, List.mem_append] at h
                          rcases h with h1 | h2
                          · exact hruv h1
                          · exact hr' h2
                        · have huv_G : G.Adj u v := by
                            rcases (hadj'_iff _ _).mp huv with ⟨h1, _⟩ | ⟨h2, _⟩
                            · exact h1
                            · exact absurd h2 huv_A
                          refine ⟨Walk.cons huv_G r', fun h ↦ ?_⟩
                          rw [Walk.edges_cons, List.mem_cons] at h
                          rcases h with h1 | h2
                          · exact hnot_w.1 h1
                          · exact hr' h2
                    obtain ⟨q, hq⟩ := hreroute' p hnot_p
                    exact hq (hbrG q)
              · have hnot' : ¬ G'.Adj x y := fun h ↦ hadjG (hadj_iff.mp h)
                simp [hadjG, hnot']
      have hG'_class : InBridgeClass G' n k := ⟨hG.card_eq, hG'_conn, by
        rw [bridgeCount_def, hbr_eq, ← bridgeCount_def, hG.bridgeCount_eq]⟩
      have hlt : G'.somborIndex < G.somborIndex := by
        convert somborIndex_alphaSwitch_general_lt G hadj_u12 hadj_v12 hadj_v1l
          h_not_u2v2 h_not_u1vl hnodup_5 h_deg_le using 2
        ext a b
        simp [G', D, A, alphaSwitch_adj, switchEdges_adj]
      exact ⟨G', inferInstance, hG'_class, hlt⟩

/-- If `G` has pairwise edge-disjoint cycles and two vertex-disjoint cycles `C₁` and `C₂`, there
is a graph `G'` in the same bridge class `InBridgeClass G' n k` with
`G'.somborIndex < G.somborIndex` (Lemma 3). -/
theorem exists_inBridgeClass_lt_of_disjoint_cycles {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ} (hG : InBridgeClass G n k)
    (hclaim1 : ∀ ⦃u v : V⦄ (p₁ : G.Walk u u) (p₂ : G.Walk v v),
      p₁.IsCycle → p₂.IsCycle → p₁.edges.toFinset ≠ p₂.edges.toFinset →
      Disjoint p₁.edges.toFinset p₂.edges.toFinset)
    {w₁ w₂ : V} {C₁ : G.Walk w₁ w₁} {C₂ : G.Walk w₂ w₂}
    (hC₁ : C₁.IsCycle) (hC₂ : C₂.IsCycle)
    (hne : C₁.edges.toFinset ≠ C₂.edges.toFinset)
    (_hdisj_v : ∀ z ∈ C₁.support, z ∉ C₂.support) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      InBridgeClass G' n k ∧ G'.somborIndex < G.somborIndex := by
  classical
  let CyclePairDist : ℕ → Prop := fun d ↦
    ∃ (a₀ b₀ u_1 v_1 : V) (CA : G.Walk a₀ a₀) (CB : G.Walk b₀ b₀) (P : G.Walk u_1 v_1),
      CA.IsCycle ∧ CB.IsCycle ∧ CA.edges.toFinset ≠ CB.edges.toFinset ∧
      P.IsPath ∧ u_1 ∈ CA.support ∧ v_1 ∈ CB.support ∧ P.length = d
  have hex_dist : ∃ d, CyclePairDist d := by
    obtain ⟨P₀, hP₀_path⟩ := hG.connected.exists_isPath w₁ w₂
    exact ⟨P₀.length, w₁, w₂, w₁, w₂, C₁, C₂, P₀, hC₁, hC₂, hne, hP₀_path,
      Walk.start_mem_support C₁, Walk.start_mem_support C₂, rfl⟩
  let d₀ := Nat.find hex_dist
  obtain ⟨a₀, b₀, u_1, v_1, CA, CB, P, hCA, hCB, hne_AB, hP_path, hu1_CA, hv1_CB, hP_len⟩ :=
    Nat.find_spec hex_dist
  rcases Nat.eq_zero_or_pos d₀ with hd0 | hd_pos
  · rcases P with _ | _
    · exact exists_inBridgeClass_lt_of_touching_cycles hG hclaim1 hCA hCB
        (@hclaim1 a₀ b₀ CA CB hCA hCB hne_AB) (u_1 := u_1) hu1_CA hv1_CB
    · simp [d₀, hd0] at hP_len
  · have hP_pos : 1 ≤ P.length := by omega
    have hdisj_AB : ∀ z ∈ CA.support, z ∉ CB.support := by
      intro z hzA hzB
      have h0 : CyclePairDist 0 :=
        ⟨a₀, b₀, z, z, CA, CB, Walk.nil, hCA, hCB, hne_AB, Walk.IsPath.nil, hzA, hzB, rfl⟩
      have hle := Nat.find_min' hex_dist h0
      omega
    have hP_only_ends : ∀ z ∈ P.support,
        (z ∈ CA.support → z = u_1) ∧ (z ∈ CB.support → z = v_1) := by
      intro z hzP
      refine ⟨fun hzA ↦ ?_, fun hzB ↦ ?_⟩
      · by_contra hzne
        let P' := P.dropUntil z hzP
        have hP'_len : P'.length < d₀ := by
          have hspec := Walk.take_spec P hzP
          have hlen_eq : (P.takeUntil z hzP).length + P'.length = P.length := by
            rw [← Walk.length_append, hspec]
          have htake_pos : 0 < (P.takeUntil z hzP).length := by
            rcases htake_eq : P.takeUntil z hzP with _ | _
            · exact absurd rfl hzne
            · simp
          omega
        exact Nat.find_min hex_dist hP'_len
          ⟨a₀, b₀, z, v_1, CA, CB, P', hCA, hCB, hne_AB, hP_path.dropUntil hzP, hzA, hv1_CB, rfl⟩
      · by_contra hzne
        let P' := P.takeUntil z hzP
        have hP'_len : P'.length < d₀ := by
          have hspec := Walk.take_spec P hzP
          have hlen_eq : P'.length + (P.dropUntil z hzP).length = P.length := by
            rw [← Walk.length_append, hspec]
          have hdrop_pos : 0 < (P.dropUntil z hzP).length := by
            rcases hdrop_eq : P.dropUntil z hzP with _ | _
            · exact absurd rfl hzne
            · simp
          omega
        exact Nat.find_min hex_dist hP'_len
          ⟨a₀, b₀, u_1, z, CA, CB, P', hCA, hCB, hne_AB, hP_path.takeUntil hzP, hu1_CA, hzB, rfl⟩
    have hP_bridges : ∀ e ∈ P.edges, G.IsBridge e := by
      intro e he
      induction e using Sym2.ind with
      | _ ex ey =>
        by_contra hnot_br
        have hex_cyc := (isBridge_iff_not_mem_cycle (P.adj_of_mem_edges he)).not.mp hnot_br
        push Not at hex_cyc
        obtain ⟨c₀, CC, hCC, he_CC⟩ := hex_cyc
        have hex_P : ex ∈ P.support := Walk.fst_mem_support_of_mem_edges P he
        have hey_P : ey ∈ P.support := Walk.snd_mem_support_of_mem_edges P he
        have hex_CC : ex ∈ CC.support := Walk.fst_mem_support_of_mem_edges CC he_CC
        have hey_CC : ey ∈ CC.support := Walk.snd_mem_support_of_mem_edges CC he_CC
        have hne_xy : ex ≠ ey := G.ne_of_adj (P.adj_of_mem_edges he)
        have hne_CA_CC : CA.edges.toFinset ≠ CC.edges.toFinset := by
          intro heq
          have he_CA : s(ex, ey) ∈ CA.edges :=
            List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr he_CC)
          have hx_u1 := (hP_only_ends ex hex_P).1 (Walk.fst_mem_support_of_mem_edges CA he_CA)
          have hy_u1 := (hP_only_ends ey hey_P).1 (Walk.snd_mem_support_of_mem_edges CA he_CA)
          exact hne_xy (hx_u1.trans hy_u1.symm)
        have hex_z : ∃ z ∈ P.support, z ∈ CC.support ∧ z ≠ v_1 := by
          by_cases hxv1 : ex = v_1
          · exact ⟨ey, hey_P, hey_CC, fun hyv1 ↦ hne_xy (hxv1.trans hyv1.symm)⟩
          · exact ⟨ex, hex_P, hex_CC, hxv1⟩
        obtain ⟨z, hzP, hzCC, hzne_v1⟩ := hex_z
        let P' := P.takeUntil z hzP
        have hP'_len : P'.length < d₀ := by
          have hspec := Walk.take_spec P hzP
          have hlen_eq : P'.length + (P.dropUntil z hzP).length = P.length := by
            rw [← Walk.length_append, hspec]
          have hdrop_pos : 0 < (P.dropUntil z hzP).length := by
            rcases hdrop_eq : P.dropUntil z hzP with _ | _
            · exact absurd rfl hzne_v1
            · simp
          omega
        exact Nat.find_min hex_dist hP'_len
          ⟨a₀, c₀, u_1, z, CA, CC, P', hCA, hCC, hne_CA_CC,
            hP_path.takeUntil hzP, hu1_CA, hzCC, rfl⟩
    by_cases hdeg : G.degree u_1 ≤ G.degree v_1
    · exact exists_inBridgeClass_lt_of_min_cycle_path hG hclaim1 hCA hCB hdisj_AB
        hP_path hu1_CA hv1_CB hP_pos hP_only_ends hP_bridges hdeg
    · push Not at hdeg
      refine exists_inBridgeClass_lt_of_min_cycle_path hG hclaim1 hCB hCA
        (fun z hzB hzA ↦ hdisj_AB z hzA hzB) hP_path.reverse hv1_CB hu1_CA
        (by simpa using hP_pos) ?_ ?_ (Nat.le_of_lt hdeg)
      · intro z hzP
        rw [Walk.support_reverse, List.mem_reverse] at hzP
        exact ⟨(hP_only_ends z hzP).2, (hP_only_ends z hzP).1⟩
      · intro e he
        rw [Walk.edges_reverse, List.mem_reverse] at he
        exact hP_bridges e he

end DisjointCycles

/-! ### 3. Main Theorem of Section 3 (`Lemma 1`) -/

section LemmaOne

/-- **Lemma 1**: Let $G \in \mathbb{B}_n^k$ with
$k < n - 1$ minimize the Sombor index among all graphs in $\mathbb{B}_n^k$. Then all cycles of
$G$ are pairwise edge-disjoint (Claim 1), $G$ has a unique cycle of length $n - k$, and
$|E(G)| = n$. -/
theorem existsUnique_cycle_length_sub_of_min_somborIndex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n k : ℕ}
    (hG : InBridgeClass G n k) (hk : k < n - 1)
    (hmin : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      InBridgeClass G' n k → G.somborIndex ≤ G'.somborIndex) :
    (∀ ⦃u v : V⦄ (C₁ : G.Walk u u) (C₂ : G.Walk v v),
      C₁.IsCycle → C₂.IsCycle → C₁.edges.toFinset ≠ C₂.edges.toFinset →
      Disjoint C₁.edges.toFinset C₂.edges.toFinset) ∧
    (∃ (u₀ : V) (C : G.Walk u₀ u₀),
      C.IsCycle ∧ C.length = n - k ∧
      (∀ ⦃u : V⦄ (p : G.Walk u u), p.IsCycle → p.edges.toFinset = C.edges.toFinset)) ∧
    G.edgeFinset.card = n := by
  classical
  have hclaim1 : ∀ ⦃u v : V⦄ (C₁ : G.Walk u u) (C₂ : G.Walk v v),
      C₁.IsCycle → C₂.IsCycle → C₁.edges.toFinset ≠ C₂.edges.toFinset →
      Disjoint C₁.edges.toFinset C₂.edges.toFinset := by
    intro u v C₁ C₂ hC₁ hC₂ hne
    by_contra hnot_disj
    obtain ⟨G', inst', hG', hlt⟩ :=
      exists_inBridgeClass_lt_of_overlapping_cycles hG hC₁ hC₂ hne hnot_disj
    have hge := hmin G' hG'
    have hge' : G.somborIndex ≤ @SimpleGraph.somborIndex V _ G' inst' := by convert hge using 2
    linarith
  have hall_eq : ∀ ⦃u v : V⦄ (C₁ : G.Walk u u) (C₂ : G.Walk v v),
      C₁.IsCycle → C₂.IsCycle → C₁.edges.toFinset = C₂.edges.toFinset := by
    intro u v C₁ C₂ hC₁ hC₂
    by_contra hne
    by_cases htouch : ∃ z ∈ C₁.support, z ∈ C₂.support
    · rcases htouch with ⟨z, hz1, hz2⟩
      obtain ⟨G', inst', hG', hlt⟩ :=
        exists_inBridgeClass_lt_of_touching_cycles hG hclaim1 hC₁ hC₂
          (@hclaim1 u v C₁ C₂ hC₁ hC₂ hne) (u_1 := z) hz1 hz2
      have hge := hmin G' hG'
      have hge' : G.somborIndex ≤ @SimpleGraph.somborIndex V _ G' inst' := by convert hge using 2
      linarith
    · push Not at htouch
      obtain ⟨G', inst', hG', hlt⟩ :=
        exists_inBridgeClass_lt_of_disjoint_cycles hG hclaim1 hC₁ hC₂ hne htouch
      have hge := hmin G' hG'
      have hge' : G.somborIndex ≤ @SimpleGraph.somborIndex V _ G' inst' := by convert hge using 2
      linarith
  obtain ⟨T, hTG, hT⟩ := hG.connected.exists_spanning_tree
  have hco_ne_zero : (G.coTree T).edgeFinset.card ≠ 0 := by
    intro hzero
    rw [Finset.card_eq_zero, edgeFinset_coTree, Finset.sdiff_eq_empty_iff_subset] at hzero
    have hG_eq_T : G = T := by
      ext a b
      refine ⟨fun hab ↦ ?_, fun hab ↦ hTG hab⟩
      have hmem : s(a, b) ∈ T.edgeFinset := hzero (G.mem_edgeFinset.mpr hab)
      exact mem_edgeFinset.mp hmem
    have hG_tree : G.IsTree := hG_eq_T ▸ hT
    have hcard_pos : 1 ≤ Fintype.card V := by
      have := hG.card_eq; omega
    have hbr := (isTree_iff_bridgeCount_eq_sub_one G hcard_pos).mp hG_tree
    have hk_eq := hG.bridgeCount_eq
    have hcard_eq := hG.card_eq
    omega
  have hco_le_one : (G.coTree T).edgeFinset.card ≤ 1 := by
    by_contra hgt1
    have hlt1 : 1 < (G.coTree T).edgeFinset.card := by omega
    obtain ⟨e₁, he₁, e₂, he₂, hne12⟩ := Finset.one_lt_card.mp hlt1
    induction e₁ using Sym2.ind with
    | _ a1 b1 =>
      induction e₂ using Sym2.ind with
      | _ a2 b2 =>
        have he₁_co : (G.coTree T).Adj a1 b1 := mem_edgeFinset.mp he₁
        have he₂_co : (G.coTree T).Adj a2 b2 := mem_edgeFinset.mp he₂
        rw [edgeFinset_coTree, Finset.mem_sdiff] at he₁ he₂
        let C₁ := fundamentalCycle hTG hT he₁_co
        let C₂ := fundamentalCycle hTG hT he₂_co
        have hC₁_cyc : C₁.IsCycle := fundamentalCycle_isCycle hTG hT he₁_co
        have hC₂_cyc : C₂.IsCycle := fundamentalCycle_isCycle hTG hT he₂_co
        have he₁_in_C₁ : s(a1, b1) ∈ C₁.edges.toFinset :=
          List.mem_toFinset.mpr ((mem_fundamentalCycle_edges_iff hTG hT he₁_co).mpr (Or.inl rfl))
        have he₁_not_C₂ : s(a1, b1) ∉ C₂.edges.toFinset := by
          rw [List.mem_toFinset, mem_fundamentalCycle_edges_iff hTG hT he₂_co]
          rintro (heq | he₁_up)
          · exact hne12 heq
          · have he₁_T : s(a1, b1) ∈ T.edgeSet :=
              T.mem_edgeSet.mpr ((hT.uniquePath _ _).adj_of_mem_edges he₁_up)
            exact he₁.2 (mem_edgeFinset.mpr he₁_T)
        have hC_eq := hall_eq C₁ C₂ hC₁_cyc hC₂_cyc
        exact he₁_not_C₂ (hC_eq ▸ he₁_in_C₁)
  have hco_one : (G.coTree T).edgeFinset.card = 1 := by omega
  obtain ⟨u₀, C, hC_cyc, hC_len, hC_uniq, hG_edges⟩ :=
    existsUnique_cycle_of_card_coTree_eq_one hTG hT hco_one
  rw [hG.card_eq, hG.bridgeCount_eq] at hC_len
  rw [hG.card_eq] at hG_edges
  exact ⟨hclaim1, ⟨u₀, C, hC_cyc, hC_len, hC_uniq⟩, hG_edges⟩

end LemmaOne

end Papers.arxiv_2208_09993
