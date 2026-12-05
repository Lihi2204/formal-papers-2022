module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Meiburg, "Reduction Rules and ILP Are
   All You Need: Minimal Directed Feedback Vertex Set", arXiv:2208.01119,
   https://arxiv.org/abs/2208.01119. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2208_01119.Defs
public import Papers.arxiv_2208_01119.GraphRules

import Mathlib.Data.Set.Card

/-!
# Minimal (Chordless) Cycle Reduction Rules (Section 3.2, Rules 1–8)

This module formalizes Minimal Cycle Rules 1–8 of Section 3.2 (`main.tex:111-125`) of
Alex Meiburg, *Reduction Rules and ILP Are All You Need: Minimal Directed Feedback Vertex Set*
(`arXiv:2208.01119`). Rule 9 (Brute Force Cycle Enumeration, Appendix B) is formalized in
`Papers.arxiv_2208_01119.CycleEnum`.

## Main results

* `c2_rule_chordless_or_avoids`, `c2_rule_isDFVS_iff`: **Rule 3.2.1** ($C_2$ edge removal).
* `isChordlessCycle_iff_exists_scc`: **Rule 3.2.2** (SCC chordless-cycle decomposition).
* `simpleCycleComponent_isDFVS_iff`, `simpleCycleComponent_dfvsNum`: **Rule 3.2.3** (simple cycle
  component).
* `chorded_path_no_chordlessCycle`, `chorded_path_dfvsNum`: **Rule 3.2.4** (degree-(1,1) path
  bypassed by a chord).
* `unique_inDeg_ge_two_all_cycles_hit`, `unique_inDeg_ge_two_cycle_unique_of_last`,
  `unique_inDeg_ge_two_chordless_iff`, and `unique_outDeg_ge_two_all_cycles_hit`:
  **Rules 3.2.5 & 3.2.6** (unique vertex of in-degree / out-degree ≥ 2).
* `wap_dirCycle_same_component`, `wap_isDFVS_iff`: **Rule 3.2.7** (weak articulation point).
* `edge_cut_pair_chordless_same_component`, `edge_cut_pair_isDFVS_iff`: **Rule 3.2.8**
  (edge cut-pair `(u, v)`).
-/

public section

namespace Papers.arxiv_2208_01119

variable {V : Type*}

private theorem reflTransGen_reverse {r : V → V → Prop} {a b : V}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen (fun x y ↦ r y x) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head hbc ih

/-- **Rule 3.2.2 (SCC splitting for chordless cycles, `main.tex:115`)**: a cycle is chordless in
`G` if and only if it is chordless in some strongly connected component of `G`. -/
theorem isChordlessCycle_iff_exists_scc {G : Digraph V} {c : List V} :
    IsChordlessCycle G c ↔ ∃ q : SCC G, IsChordlessCycle (induceDigraph G (sccClass G q)) c := by
  simp only [isChordlessCycle_induceDigraph_iff]
  constructor
  · intro hc
    obtain ⟨q, hq⟩ := exists_scc_of_isDirCycle hc.isDirCycle
    exact ⟨q, hc, hq⟩
  · rintro ⟨_, hc, _⟩
    exact hc

/-- **Rule 3.2.1 ($C_2$ removal, `main.tex:114`)**: if `(u, v)` and `(v, u)` both belong to `G`
(`u ≠ v`), then every chordless cycle `c` of `G` either has vertex set `{u, v}` or uses neither
arc `(u, v)` nor `(v, u)`. -/
theorem c2_rule_chordless_or_avoids {G : Digraph V} {u v : V} (hne : u ≠ v)
    (huv : G.Adj u v) (hvu : G.Adj v u) {c : List V} (hc : IsChordlessCycle G c) :
    ({x | x ∈ c} : Set V) = {u, v} ∨ IsDirCycle (deleteArcs G {(u, v), (v, u)}) c := by
  by_cases huses : ∃ i : Fin c.length,
      (c[i] = u ∧ c[(⟨(i.val + 1) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ :
        Fin c.length)] = v) ∨
      (c[i] = v ∧ c[(⟨(i.val + 1) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ :
        Fin c.length)] = u)
  · left
    obtain ⟨i, hi⟩ := huses
    let j : Fin c.length := ⟨(i.val + 1) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    have hij_adj : G.Adj c[j] c[i] := by
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hvu
      · rw [h1, h2]; exact huv
    have hj_succ : i.val = (j.val + 1) % c.length := by
      by_contra hneq
      exact hc.not_hasChord (hasChord_iff.mpr ⟨j, i, hij_adj, hneq⟩)
    have hlen_gt1 : 1 < c.length := by
      by_contra hle
      have hlen1 : c.length = 1 := by
        have hpos : 0 < c.length := List.length_pos_iff.mpr hc.isDirCycle.ne_nil
        omega
      have hi0 : i.val = 0 := by omega
      have hj0 : j.val = 0 := by
        have hjlt : j.val < c.length := j.isLt
        omega
      have heq : c[i] = c[j] := by congr 1; exact Fin.ext (hi0.trans hj0.symm)
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (h1.symm.trans (heq.trans h2))
      · exact hne (h2.symm.trans (heq.symm.trans h1))
    have hlen2 : c.length = 2 := by
      have hmod : ((i.val + 1) % c.length + 1) % c.length = (i.val + 2) % c.length := by
        rw [Nat.mod_add_mod, add_assoc]
      change i.val = ((i.val + 1) % c.length + 1) % c.length at hj_succ
      rw [hmod] at hj_succ
      by_contra hne2
      have hge3 : 3 ≤ c.length := by omega
      by_cases hlt : i.val + 2 < c.length
      · rw [Nat.mod_eq_of_lt hlt] at hj_succ
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hj_succ
        omega
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have hj_ne_i : j.val ≠ i.val := by
        intro hji
        have heq : c[i] = c[j] := by congr 1; exact Fin.ext hji.symm
        rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne (h1.symm.trans (heq.trans h2))
        · exact hne (h2.symm.trans (heq.symm.trans h1))
      have hk_cases : k = i.val ∨ k = j.val := by
        have hi_lt : i.val < 2 := hlen2 ▸ i.isLt
        have hj_lt : j.val < 2 := hlen2 ▸ j.isLt
        omega
      rcases hk_cases with hki | hkj
      · have hci : c[k] = c[i] := by simp [hki]
        rw [hci]
        rcases hi with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl h1
        · exact Or.inr h1
      · have hcj : c[k] = c[j] := by simp [hkj]
        rw [hcj]
        rcases hi with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr h2
        · exact Or.inl h2
    · rintro (rfl | rfl)
      · rcases hi with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1 ▸ List.getElem_mem _
        · exact h2 ▸ List.getElem_mem _
      · rcases hi with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2 ▸ List.getElem_mem _
        · exact h1 ▸ List.getElem_mem _
  · right
    push Not at huses
    refine IsDirCycle.mk hc.isDirCycle.ne_nil hc.isDirCycle.nodup ?_
    rw [cycle_chain_iff_forall_idx hc.isDirCycle.ne_nil]
    have hch := (cycle_chain_iff_forall_idx hc.isDirCycle.ne_nil).mp hc.isDirCycle.chain
    intro i
    refine deleteArcs_adj.mpr ⟨hch i, ?_⟩
    rintro (h1 | h2)
    · exact (huses i).1 (Prod.mk.inj h1).1 (Prod.mk.inj h1).2
    · exact (huses i).2 (Prod.mk.inj h2).1 (Prod.mk.inj h2).2

/-- **Rule 3.2.1 ($C_2$ DFVS equivalence, `main.tex:114`)**: removing a 2-cycle pair `{(u, v),
(v, u)}` reduces DFVS to hitting `{u, v}` plus hitting the remaining graph. -/
theorem c2_rule_isDFVS_iff {G : Digraph V} {u v : V} (hne : u ≠ v)
    (huv : G.Adj u v) (hvu : G.Adj v u) {S : Set V} :
    IsDFVS G S ↔ (u ∈ S ∨ v ∈ S) ∧ IsDFVS (deleteArcs G {(u, v), (v, u)}) S := by
  constructor
  · intro hS
    have hc2 : IsDirCycle G [u, v] := by
      refine IsDirCycle.mk (List.cons_ne_nil _ _) (by simp [hne]) ?_
      rw [Cycle.chain_coe_cons]
      simp [huv, hvu]
    obtain ⟨w, hwc, hwS⟩ := isDFVS_iff_hits_cycles.mp hS [u, v] hc2
    have huvS : u ∈ S ∨ v ∈ S := by
      rcases List.mem_cons.mp hwc with rfl | hw'
      · exact Or.inl hwS
      · have : w = v := by simpa using hw'
        exact Or.inr (this ▸ hwS)
    exact ⟨huvS, hS.mono_graph fun _ _ h ↦ (deleteArcs_adj.mp h).1⟩
  · rintro ⟨huvS, hS'⟩
    rw [isDFVS_iff_hits_chordlessCycles]
    intro c hc
    rcases c2_rule_chordless_or_avoids hne huv hvu hc with hset | hc'
    · rcases huvS with huS | hvS
      · have hu : u ∈ c := by
          have : u ∈ ({x | x ∈ c} : Set V) := by rw [hset]; exact Or.inl rfl
          exact this
        exact ⟨u, hu, huS⟩
      · have hv : v ∈ c := by
          have : v ∈ ({x | x ∈ c} : Set V) := by rw [hset]; exact Or.inr rfl
          exact this
        exact ⟨v, hv, hvS⟩
    · exact isDFVS_iff_hits_cycles.mp hS' c hc'

/-- **Rule 3.2.3 (simple cycle component, `main.tex:116`)**: if `G` consists solely of the arcs of
a simple directed cycle `c`, then every directed cycle of `G` visits all vertices of `c`, so
`IsDFVS G S ↔ ∃ v ∈ c, v ∈ S`. -/
theorem simpleCycleComponent_isDFVS_iff {G : Digraph V} {c : List V} (hc : IsDirCycle G c)
    (honly : ∀ x y : V, G.Adj x y →
      ∃ i : Fin c.length,
        c[i] = x ∧
        c[(⟨(i.val + 1) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin c.length)] = y)
    {S : Set V} :
    IsDFVS G S ↔ ∃ v ∈ c, v ∈ S := by
  constructor
  · intro hS
    exact isDFVS_iff_hits_cycles.mp hS c hc
  · rintro ⟨v, hvc, hvS⟩
    rw [isDFVS_iff_hits_cycles]
    intro c' hc'
    obtain ⟨w, hwc'⟩ := List.exists_mem_of_ne_nil c' hc'.ne_nil
    have hch' := (cycle_chain_iff_forall_idx hc'.ne_nil).mp hc'.chain
    have hsucc_mem : ∀ i : Fin c.length, c[i] ∈ c' →
        c[(⟨(i.val + 1) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ :
          Fin c.length)] ∈ c' := by
      intro i hi_mem
      obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hi_mem
      have hadj := hch' ⟨j, hj⟩
      rw [Fin.getElem_fin, heq] at hadj
      obtain ⟨i', hi'1, hi'2⟩ := honly _ _ hadj
      have hii' : i' = i := (List.nodup_iff_injective_getElem.mp hc.nodup) hi'1
      subst hii'
      rw [hi'2]
      exact List.getElem_mem _
    obtain ⟨j₀, hj₀, _⟩ := List.getElem_of_mem hwc'
    have hadj₀ := hch' ⟨j₀, hj₀⟩
    obtain ⟨i₀, hi₀, _⟩ := honly _ _ hadj₀
    have hi₀_mem : c[i₀] ∈ c' := by
      rw [hi₀, Fin.getElem_fin]
      exact List.getElem_mem _
    have hpos : 0 < c.length := List.length_pos_iff.mpr hc.ne_nil
    have hreach : ∀ k : ℕ,
        c[(⟨(i₀.val + k) % c.length, Nat.mod_lt _ hpos⟩ : Fin c.length)] ∈ c' := by
      intro k
      induction k with
      | zero =>
        have hce : c[(⟨(i₀.val + 0) % c.length, Nat.mod_lt _ hpos⟩ : Fin c.length)] = c[i₀] := by
          congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i₀.isLt])
        rwa [hce]
      | succ k ih =>
        have hstep := hsucc_mem ⟨(i₀.val + k) % c.length, Nat.mod_lt _ hpos⟩ ih
        have hmod : ((i₀.val + k) % c.length + 1) % c.length = (i₀.val + (k + 1)) % c.length := by
          rw [Nat.mod_add_mod, add_assoc]
        have hce : c[(⟨((i₀.val + k) % c.length + 1) % c.length,
              Nat.mod_lt _ hpos⟩ : Fin c.length)] =
            c[(⟨(i₀.val + (k + 1)) % c.length, Nat.mod_lt _ hpos⟩ : Fin c.length)] := by
          congr 1; exact Fin.ext hmod
        rwa [← hce]
    obtain ⟨iv, hiv, hcv⟩ := List.getElem_of_mem hvc
    let k := (iv + c.length - i₀.val) % c.length
    have hv_in_c' : v ∈ c' := by
      have hmod : (i₀.val + k) % c.length = iv := by
        change (i₀.val + (iv + c.length - i₀.val) % c.length) % c.length = iv
        rw [Nat.add_mod_mod]
        have : i₀.val + (iv + c.length - i₀.val) = iv + c.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hiv]
      have hmem := hreach k
      have heq : c[(⟨(i₀.val + k) % c.length, Nat.mod_lt _ hpos⟩ : Fin c.length)] = v := by
        rw [Fin.getElem_fin]
        simpa [hmod] using hcv
      rwa [heq] at hmem
    exact ⟨v, hv_in_c', hvS⟩

/-- **Rule 3.2.3 (`main.tex:116`)**: a simple cycle component has `dfvsNum G = 1`. -/
theorem simpleCycleComponent_dfvsNum {G : Digraph V} {c : List V} (hc : IsDirCycle G c)
    (honly : ∀ x y : V, G.Adj x y →
      ∃ i : Fin c.length,
        c[i] = x ∧
        c[(⟨(i.val + 1) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin c.length)] = y) :
    dfvsNum G = 1 := by
  apply le_antisymm
  · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil c hc.ne_nil
    have hS : IsDFVS G {v} := (simpleCycleComponent_isDFVS_iff hc honly).mpr ⟨v, hv, rfl⟩
    simpa using hS.dfvsNum_le
  · obtain ⟨S, hScard, hSdfvs⟩ := dfvsNum_exists G
    rw [← hScard]
    obtain ⟨v, _, hvS⟩ := (simpleCycleComponent_isDFVS_iff hc honly).mp hSdfvs
    exact (Set.encard_singleton v).symm.le.trans
      (Set.encard_le_encard (Set.singleton_subset_iff.mpr hvS))

/-- **Rule 3.2.4 (degree-(1,1) path bypassed by a chord, `main.tex:117`)**: if `m` is a nonempty
path `u → m[0] → … → m[k-1] → v` where each `m[t]` has in-degree 1 and out-degree 1 (with those
exact path neighbors), `v ∉ m`, and `G.Adj u v`, then no chordless cycle contains any vertex of
`m`. -/
theorem chorded_path_no_chordlessCycle {G : Digraph V} {u v : V} {m : List V}
    (hne : m ≠ []) (hv : v ∉ m)
    (hchord : G.Adj u v)
    (hin : ∀ (t : Fin m.length) (x : V), G.Adj x m[t] →
      if t.val = 0 then x = u else x = m[t.val - 1]'(by omega))
    (hout : ∀ (t : Fin m.length) (y : V), G.Adj m[t] y →
      if hlast : t.val + 1 = m.length then y = v else y = m[t.val + 1]'(by omega))
    {c : List V} (hc : IsChordlessCycle G c) :
    ∀ w ∈ m, w ∉ c := by
  intro w hwm hwc
  have hch := (cycle_chain_iff_forall_idx hc.isDirCycle.ne_nil).mp hc.isDirCycle.chain
  have hpos : 0 < c.length := List.length_pos_iff.mpr hc.isDirCycle.ne_nil
  have hpred : ∀ i : Fin c.length,
      G.Adj c[(⟨(i.val + c.length - 1) % c.length, Nat.mod_lt _ hpos⟩ : Fin c.length)] c[i] := by
    intro i
    let p : Fin c.length := ⟨(i.val + c.length - 1) % c.length, Nat.mod_lt _ hpos⟩
    have hadj := hch p
    have hmod : (p.val + 1) % c.length = i.val := by
      change ((i.val + c.length - 1) % c.length + 1) % c.length = i.val
      rw [Nat.mod_add_mod]
      have : i.val + c.length - 1 + 1 = i.val + c.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hce : c[(⟨(p.val + 1) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt p.isLt)⟩ :
        Fin c.length)] = c[i] := by
      congr 1; exact Fin.ext hmod
    rwa [hce] at hadj
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hwm
  have hback : ∀ s (hs : s < m.length), m[s] ∈ c →
      ∃ iu : Fin c.length, c[iu] = u ∧
        c[(⟨(iu.val + 1) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt iu.isLt)⟩ : Fin c.length)] =
          m[0]'(List.length_pos_iff.mpr hne) := by
    intro s
    induction s with
    | zero =>
      intro hs hmem
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
      let p : Fin c.length := ⟨(i + c.length - 1) % c.length, Nat.mod_lt _ hpos⟩
      have hadj : G.Adj c[p] m[0] := by
        have h := hpred ⟨i, hi⟩
        simp only [Fin.getElem_fin] at h
        rw [heq] at h
        exact h
      have hpu : c[p] = u := by simpa using hin ⟨0, hs⟩ c[p] hadj
      have hmod : (p.val + 1) % c.length = i := by
        change ((i + c.length - 1) % c.length + 1) % c.length = i
        rw [Nat.mod_add_mod]
        have : i + c.length - 1 + 1 = i + c.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      refine ⟨p, hpu, ?_⟩
      rw [Fin.getElem_fin]
      simpa [hmod] using heq
    | succ s ih =>
      intro hs hmem
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
      let p : Fin c.length := ⟨(i + c.length - 1) % c.length, Nat.mod_lt _ hpos⟩
      have hadj : G.Adj c[p] m[s + 1] := by
        have h := hpred ⟨i, hi⟩
        simp only [Fin.getElem_fin] at h
        rw [heq] at h
        exact h
      have hps : c[p] = m[s]'(by omega) := by simpa using hin ⟨s + 1, hs⟩ c[p] hadj
      exact ih (by omega) (hps ▸ List.getElem_mem _)
  have hfwd : ∀ r s (hs : s < m.length), m.length - 1 - s = r → m[s] ∈ c → v ∈ c := by
    intro r
    induction r with
    | zero =>
      intro s hs hr hmem
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
      have hadj := hch ⟨i, hi⟩
      rw [Fin.getElem_fin, heq] at hadj
      have hlast : s + 1 = m.length := by omega
      have hnext : c[(⟨(i + 1) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt hi)⟩ : Fin c.length)] =
          v := by
        simpa [hlast] using hout ⟨s, hs⟩ _ hadj
      exact hnext ▸ List.getElem_mem _
    | succ r ih =>
      intro s hs hr hmem
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
      have hadj := hch ⟨i, hi⟩
      rw [Fin.getElem_fin, heq] at hadj
      have hnlast : ¬ s + 1 = m.length := by omega
      have hnext : c[(⟨(i + 1) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt hi)⟩ : Fin c.length)] =
          m[s + 1]'(by omega) := by
        simpa [hnlast] using hout ⟨s, hs⟩ _ hadj
      exact ih (s + 1) (by omega) (by omega) (hnext ▸ List.getElem_mem _)
  obtain ⟨iu, hiu, hiu_next⟩ := hback t ht hwc
  have hv_mem : v ∈ c := hfwd (m.length - 1 - t) t ht rfl hwc
  obtain ⟨iv, hiv, hcv⟩ := List.getElem_of_mem hv_mem
  have hadj_uv : G.Adj c[iu] c[(⟨iv, hiv⟩ : Fin c.length)] := by
    rw [hiu, Fin.getElem_fin, hcv]
    exact hchord
  have hneq : iv ≠ (iu.val + 1) % c.length := by
    intro heq
    have hv_eq_m0 : v = m[0]'(List.length_pos_iff.mpr hne) := by
      rw [← hcv, ← hiu_next, Fin.getElem_fin]
      congr 1
    exact hv (hv_eq_m0 ▸ List.getElem_mem _)
  exact hc.not_hasChord (hasChord_iff.mpr ⟨iu, ⟨iv, hiv⟩, hadj_uv, hneq⟩)

/-- **Rule 3.2.4 (`main.tex:117`, DFVS preservation)**: deleting a chorded degree-(1,1) path
preserves `IsDFVS` and `dfvsNum`. -/
theorem chorded_path_dfvsNum {G : Digraph V} {u v : V} {m : List V}
    (hne : m ≠ []) (hv : v ∉ m)
    (hchord : G.Adj u v)
    (hin : ∀ (t : Fin m.length) (x : V), G.Adj x m[t] →
      if t.val = 0 then x = u else x = m[t.val - 1]'(by omega))
    (hout : ∀ (t : Fin m.length) (y : V), G.Adj m[t] y →
      if hlast : t.val + 1 = m.length then y = v else y = m[t.val + 1]'(by omega)) :
    dfvsNum G = dfvsNum (deleteVerts G {x | x ∈ m}) := by
  refine dfvsNum_congr fun S ↦ ?_
  constructor
  · exact fun hS ↦ hS.mono_graph fun _ _ h ↦ (deleteVerts_adj.mp h).1
  · intro hS
    rw [isDFVS_iff_hits_chordlessCycles]
    intro c hc
    have hdisj : ∀ w ∈ c, w ∉ ({x | x ∈ m} : Set V) := fun w hwc hwm ↦
      chorded_path_no_chordlessCycle hne hv hchord hin hout hc w hwm hwc
    exact isDFVS_iff_hits_cycles.mp hS c (isDirCycle_deleteVerts_iff.mpr ⟨hc.isDirCycle, hdisj⟩)

/-- **Rule 3.2.5 (`main.tex:118`, all cycles pass through `v`)**: if `G` is strongly connected and
every vertex `w ≠ v` has in-degree `1`, then every directed cycle of `G` passes through `v`. -/
theorem unique_inDeg_ge_two_all_cycles_hit {G : Digraph V} {v : V}
    (hstrong : ∀ x y : V, Relation.ReflTransGen G.Adj x y)
    (hin1 : ∀ w : V, w ≠ v → ∃! x : V, G.Adj x w)
    {c : List V} (hc : IsDirCycle G c) :
    v ∈ c := by
  by_contra hv
  have hch := (cycle_chain_iff_forall_idx hc.ne_nil).mp hc.chain
  have hpos : 0 < c.length := List.length_pos_iff.mpr hc.ne_nil
  have hclosed_in : ∀ x y : V, G.Adj x y → y ∈ c → x ∈ c := by
    intro x y hxy hyc
    have hyv : y ≠ v := fun h ↦ hv (h ▸ hyc)
    obtain ⟨_, _, huniq⟩ := hin1 y hyv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hyc
    let p : Fin c.length := ⟨(i + c.length - 1) % c.length, Nat.mod_lt _ hpos⟩
    have hp_adj : G.Adj c[p] c[i] := by
      have hadj := hch p
      have hmod : (p.val + 1) % c.length = i := by
        change ((i + c.length - 1) % c.length + 1) % c.length = i
        rw [Nat.mod_add_mod]
        have : i + c.length - 1 + 1 = i + c.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have hce : c[(⟨(p.val + 1) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt p.isLt)⟩ :
          Fin c.length)] = c[i] := by
        rw [Fin.getElem_fin]; congr 1
      rwa [hce] at hadj
    have hx_eq : x = c[p] := (huniq x hxy).trans (huniq c[p] hp_adj).symm
    exact hx_eq ▸ List.getElem_mem _
  obtain ⟨y, hyc⟩ := List.exists_mem_of_ne_nil c hc.ne_nil
  have hpath : Relation.ReflTransGen G.Adj v y := hstrong v y
  have hv_in : v ∈ c := by
    induction hpath with
    | refl => exact hyc
    | tail _ hstep ih => exact ih (hclosed_in _ _ hstep hyc)
  exact hv hv_in

/-- **Rule 3.2.5 (`main.tex:118`, at most `|V|` cycles)**: when every vertex `w ≠ v` has unique
in-neighbor, any two simple directed cycles starting at `v` (`head? = some v`) that end at the
same vertex (`getLast?`) are equal; hence there are at most `|V|` simple cycles rooted at `v`. -/
theorem unique_inDeg_ge_two_cycle_unique_of_last {G : Digraph V} {v : V}
    (hin1 : ∀ w : V, w ≠ v → ∀ x₁ x₂ : V, G.Adj x₁ w → G.Adj x₂ w → x₁ = x₂)
    {c₁ c₂ : List V} (hc₁ : IsDirCycle G c₁) (hc₂ : IsDirCycle G c₂)
    (hhead₁ : c₁.head? = some v) (hhead₂ : c₂.head? = some v)
    (hlast : c₁.getLast? = c₂.getLast?) :
    c₁ = c₂ := by
  cases c₁ with
  | nil => exact (hc₁.ne_nil rfl).elim
  | cons a₁ t₁ =>
    cases c₂ with
    | nil => exact (hc₂.ne_nil rfl).elim
    | cons a₂ t₂ =>
      simp only [List.head?_cons, Option.some.injEq] at hhead₁ hhead₂
      subst a₁; subst a₂
      have hch₁ : (v :: t₁).IsChain G.Adj := by
        have h := hc₁.chain
        rw [Cycle.chain_coe_cons, ← List.cons_append, List.isChain_append] at h
        exact h.1
      have hch₂ : (v :: t₂).IsChain G.Adj := by
        have h := hc₂.chain
        rw [Cycle.chain_coe_cons, ← List.cons_append, List.isChain_append] at h
        exact h.1
      have hnd₁ : v ∉ t₁ := (List.nodup_cons.mp hc₁.nodup).1
      have hnd₂ : v ∉ t₂ := (List.nodup_cons.mp hc₂.nodup).1
      suffices hgen : ∀ (l₁ l₂ : List V),
          (v :: l₁).IsChain G.Adj → (v :: l₂).IsChain G.Adj →
          v ∉ l₁ → v ∉ l₂ →
          (v :: l₁).getLast (List.cons_ne_nil _ _) = (v :: l₂).getLast (List.cons_ne_nil _ _) →
          v :: l₁ = v :: l₂ by
        apply hgen t₁ t₂ hch₁ hch₂ hnd₁ hnd₂
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _),
          List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hlast
        exact Option.some_injective _ hlast
      intro l₁ l₂
      induction hn : l₁.length + l₂.length using Nat.strong_induction_on generalizing l₁ l₂ with
      | _ m ih =>
        intro hc1 hc2 hv1 hv2 hEq
        cases l₁ using List.reverseRecOn with
        | nil =>
          cases l₂ using List.reverseRecOn with
          | nil => rfl
          | append_singleton r₂ z₂ =>
            simp only [List.getLast_singleton, ← List.cons_append,
              List.getLast_append_singleton] at hEq
            exact (hv2 (hEq ▸ List.mem_append_right _ List.mem_cons_self)).elim
        | append_singleton r₁ z₁ =>
          cases l₂ using List.reverseRecOn with
          | nil =>
            simp only [List.getLast_singleton, ← List.cons_append,
              List.getLast_append_singleton] at hEq
            exact (hv1 (hEq.symm ▸ List.mem_append_right _ List.mem_cons_self)).elim
          | append_singleton r₂ z₂ =>
            simp only [← List.cons_append, List.getLast_append_singleton] at hEq
            subst hEq
            have hz_ne_v : z₁ ≠ v := fun h ↦
              hv1 (h ▸ List.mem_append_right _ List.mem_cons_self)
            rw [← List.cons_append, List.isChain_append] at hc1 hc2
            have hadj1 : G.Adj ((v :: r₁).getLast (List.cons_ne_nil _ _)) z₁ :=
              hc1.2.2 _ (List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)) z₁ (by simp)
            have hadj2 : G.Adj ((v :: r₂).getLast (List.cons_ne_nil _ _)) z₁ :=
              hc2.2.2 _ (List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)) z₁ (by simp)
            have hlast_eq : (v :: r₁).getLast (List.cons_ne_nil _ _) =
                (v :: r₂).getLast (List.cons_ne_nil _ _) :=
              hin1 z₁ hz_ne_v _ _ hadj1 hadj2
            have hv1' : v ∉ r₁ := fun h ↦ hv1 (List.mem_append_left _ h)
            have hv2' : v ∉ r₂ := fun h ↦ hv2 (List.mem_append_left _ h)
            have hrec : v :: r₁ = v :: r₂ :=
              ih (r₁.length + r₂.length) (by simp at hn; omega) r₁ r₂ rfl
                hc1.1 hc2.1 hv1' hv2' hlast_eq
            simp only [← List.cons_append, hrec]

/-- **Rule 3.2.5 (`main.tex:118`, chordless characterization)**: when every `w ≠ v` has a unique
in-neighbor, a simple cycle `c` starting at `v` (`c[0] = v`) is chordless if and only if no
non-last vertex `c[i]` (`i + 1 < c.length`) has an arc to `v`. -/
theorem unique_inDeg_ge_two_chordless_iff {G : Digraph V} {v : V}
    (hin1 : ∀ w : V, w ≠ v → ∀ x₁ x₂ : V, G.Adj x₁ w → G.Adj x₂ w → x₁ = x₂)
    {c : List V} (hc : IsDirCycle G c) (hhead : c.head? = some v) :
    IsChordlessCycle G c ↔
      ∀ i : Fin c.length, i.val + 1 < c.length → ¬ G.Adj c[i] v := by
  have hpos : 0 < c.length := List.length_pos_iff.mpr hc.ne_nil
  have hc0 : c[0] = v := by
    cases c with
    | nil => exact (hc.ne_nil rfl).elim
    | cons a l =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simpa using hhead
  have hch := (cycle_chain_iff_forall_idx hc.ne_nil).mp hc.chain
  constructor
  · intro hcl i hi hadj
    have h0 : G.Adj c[i] c[(⟨0, hpos⟩ : Fin c.length)] := by
      simpa [hc0] using hadj
    have hneq : 0 ≠ (i.val + 1) % c.length := by
      rw [Nat.mod_eq_of_lt hi]
      omega
    exact hcl.not_hasChord (hasChord_iff.mpr ⟨i, ⟨0, hpos⟩, h0, hneq⟩)
  · intro hno
    refine IsChordlessCycle.mk hc fun hchord ↦ ?_
    obtain ⟨i, j, hadj, hneq⟩ := hasChord_iff.mp hchord
    by_cases hj0 : j.val = 0
    · have hcj : c[j] = v := by
        simpa [hj0] using hc0
      rw [hcj] at hadj
      by_cases hlast : i.val + 1 = c.length
      · have hmod : (i.val + 1) % c.length = 0 := by rw [hlast, Nat.mod_self]
        exact hneq (hj0.trans hmod.symm)
      · exact hno i (Nat.lt_of_le_of_ne i.isLt hlast) hadj
    · have hcj_ne_v : c[j] ≠ v := by
        intro heq
        have heq' : c[j] = c[(⟨0, hpos⟩ : Fin c.length)] := by
          rw [heq, Fin.getElem_fin, hc0]
        have hj_eq_0 := (List.nodup_iff_injective_getElem.mp hc.nodup) heq'
        exact hj0 (congrArg Fin.val hj_eq_0)
      let p : Fin c.length := ⟨(j.val + c.length - 1) % c.length, Nat.mod_lt _ hpos⟩
      have hp_mod : (p.val + 1) % c.length = j.val := by
        change ((j.val + c.length - 1) % c.length + 1) % c.length = j.val
        rw [Nat.mod_add_mod]
        have : j.val + c.length - 1 + 1 = j.val + c.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      have hp_adj : G.Adj c[p] c[j] := by
        have hstep := hch p
        have hce : c[(⟨(p.val + 1) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt p.isLt)⟩ :
            Fin c.length)] = c[j] := by
          congr 1; exact Fin.ext hp_mod
        rwa [hce] at hstep
      have hci_cp : c[i] = c[p] := hin1 c[j] hcj_ne_v c[i] c[p] hadj hp_adj
      have hi_eq_p : i = p := (List.nodup_iff_injective_getElem.mp hc.nodup) hci_cp
      exact hneq (by rw [hi_eq_p, hp_mod])

/-- **Rule 3.2.6 (`main.tex:119`, out-degree dual of Rule 3.2.5)**: if `G` is strongly connected
and every `w ≠ v` has out-degree `1`, then every directed cycle of `G` passes through `v`. -/
theorem unique_outDeg_ge_two_all_cycles_hit {G : Digraph V} {v : V}
    (hstrong : ∀ x y : V, Relation.ReflTransGen G.Adj x y)
    (hout1 : ∀ w : V, w ≠ v → ∃! y : V, G.Adj w y)
    {c : List V} (hc : IsDirCycle G c) :
    v ∈ c := by
  have hstrong_rev : ∀ x y : V, Relation.ReflTransGen (reverseDigraph G).Adj x y := by
    intro x y
    have h := reflTransGen_reverse (hstrong y x)
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail (reverseDigraph_adj.mpr hstep)
  have hcrev : IsDirCycle (reverseDigraph G) c.reverse := by
    refine IsDirCycle.mk (List.reverse_ne_nil_iff.mpr hc.ne_nil)
      (List.nodup_reverse.mpr hc.nodup) ?_
    rw [cycle_chain_iff_forall_idx (List.reverse_ne_nil_iff.mpr hc.ne_nil)]
    have hch := (cycle_chain_iff_forall_idx hc.ne_nil).mp hc.chain
    have hlen : c.reverse.length = c.length := List.length_reverse
    have hpos : 0 < c.length := List.length_pos_iff.mpr hc.ne_nil
    intro i
    have hi : i.val < c.length := hlen ▸ i.isLt
    let j : Fin c.length := ⟨c.length - 1 - ((i.val + 1) % c.length), by omega⟩
    have hstep := hch j
    have hsucc : (j.val + 1) % c.length = c.length - 1 - i.val := by
      change (c.length - 1 - (i.val + 1) % c.length + 1) % c.length = c.length - 1 - i.val
      by_cases hlast : i.val + 1 = c.length
      · rw [hlast, Nat.mod_self]
        have : c.length - 1 - 0 + 1 = c.length := by omega
        rw [this, Nat.mod_self]
        omega
      · have hlt : i.val + 1 < c.length := Nat.lt_of_le_of_ne hi hlast
        rw [Nat.mod_eq_of_lt hlt]
        have : c.length - 1 - (i.val + 1) + 1 = c.length - 1 - i.val := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    have hget1 :
        c.reverse[i] = c[(⟨(j.val + 1) % c.length, Nat.mod_lt _ hpos⟩ : Fin c.length)] := by
      rw [Fin.getElem_fin, List.getElem_reverse]
      congr 1
      exact hsucc.symm
    have hget2 : c.reverse[(⟨(i.val + 1) % c.reverse.length,
          Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin c.reverse.length)] = c[j] := by
      rw [Fin.getElem_fin, List.getElem_reverse]
      congr 1
      simp [j, hlen]
    rw [reverseDigraph_adj, hget1, hget2]
    exact hstep
  have hout1_rev : ∀ w : V, w ≠ v → ∃! y : V, (reverseDigraph G).Adj y w := by
    intro w hw
    simpa only [reverseDigraph_adj] using hout1 w hw
  have hv_rev := unique_inDeg_ge_two_all_cycles_hit hstrong_rev hout1_rev hcrev
  exact List.mem_reverse.mp hv_rev

/-! ### Rules 3.2.7 & 3.2.8 — Weak Articulation Point & Edge Cut-Pair (`main.tex:120-121`) -/

private theorem reachable_of_cycle_segment {G : Digraph V} {K : Set V} {c : List V}
    (hc : IsDirCycle G c) {i : Fin c.length} :
    ∀ k : ℕ,
      (∀ t : ℕ, t ≤ k →
        c[(⟨(i.val + t) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ :
          Fin c.length)] ∉ K) →
      (deleteVerts G K).toSimpleGraphInclusive.Reachable
        c[i]
        c[(⟨(i.val + k) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin c.length)] := by
  have hch := (cycle_chain_iff_forall_idx hc.ne_nil).mp hc.chain
  intro k
  induction k with
  | zero =>
    intro _
    have hce : c[(⟨(i.val + 0) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ :
        Fin c.length)] = c[i] := by
      congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
    rw [hce]
  | succ k ih =>
    intro hnotK
    have hprev := ih fun t ht ↦ hnotK t (Nat.le_succ_of_le ht)
    let p : Fin c.length := ⟨(i.val + k) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    let q : Fin c.length := ⟨(i.val + (k + 1)) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    have hmod : (p.val + 1) % c.length = q.val := by
      change ((i.val + k) % c.length + 1) % c.length = (i.val + (k + 1)) % c.length
      rw [Nat.mod_add_mod, add_assoc]
    have hstep : G.Adj c[p] c[q] := by
      have h := hch p
      have hce : c[(⟨(p.val + 1) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt p.isLt)⟩ :
          Fin c.length)] = c[q] := by
        congr 1; exact Fin.ext hmod
      rwa [hce] at h
    have hpK : c[p] ∉ K := hnotK k (Nat.le_succ k)
    have hqK : c[q] ∉ K := hnotK (k + 1) le_rfl
    by_cases hpq : c[p] = c[q]
    · exact hpq ▸ hprev
    · have hadj : (deleteVerts G K).toSimpleGraphInclusive.Adj c[p] c[q] :=
        ⟨hpq, Or.inl (deleteVerts_adj.mpr ⟨hstep, hpK, hqK⟩)⟩
      exact hprev.trans hadj.reachable

private theorem exists_mem_sep_on_cycle_arc {G : Digraph V} {K : Set V} {c : List V}
    (hc : IsDirCycle G c) {i j : Fin c.length}
    (hnot : ¬ (deleteVerts G K).toSimpleGraphInclusive.Reachable c[i] c[j]) :
    ∃ t : ℕ, t ≤ (j.val + c.length - i.val) % c.length ∧
      c[(⟨(i.val + t) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ :
        Fin c.length)] ∈ K := by
  by_contra hno
  push Not at hno
  have hreach := reachable_of_cycle_segment hc ((j.val + c.length - i.val) % c.length) hno
  have hmod : (i.val + (j.val + c.length - i.val) % c.length) % c.length = j.val := by
    rw [Nat.add_mod_mod]
    have : i.val + (j.val + c.length - i.val) = j.val + c.length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hce : c[(⟨(i.val + (j.val + c.length - i.val) % c.length) % c.length,
        Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin c.length)] = c[j] := by
    congr 1; exact Fin.ext hmod
  rw [hce] at hreach
  exact hnot hreach

/-- **Rule 3.2.7 (Weak Articulation Point, `main.tex:120`)**: no simple directed cycle `c` of `G`
can visit vertices in two distinct weak connected components of `deleteVerts G {v}`. -/
theorem wap_dirCycle_same_component {G : Digraph V} {v : V} {c : List V} (hc : IsDirCycle G c)
    {x y : V} (hx : x ∈ c) (hy : y ∈ c) (hxv : x ≠ v) (hyv : y ≠ v) :
    (deleteVerts G {v}).toSimpleGraphInclusive.Reachable x y := by
  by_contra hnot
  obtain ⟨ix, hix, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨iy, hiy, rfl⟩ := List.getElem_of_mem hy
  have hnot' : ¬ (deleteVerts G {v}).toSimpleGraphInclusive.Reachable
      c[(⟨iy, hiy⟩ : Fin c.length)] c[(⟨ix, hix⟩ : Fin c.length)] :=
    fun h ↦ hnot h.symm
  obtain ⟨t₁, ht₁_le, ht₁_eq⟩ :=
    exists_mem_sep_on_cycle_arc hc (i := ⟨ix, hix⟩) (j := ⟨iy, hiy⟩) hnot
  obtain ⟨t₂, ht₂_le, ht₂_eq⟩ :=
    exists_mem_sep_on_cycle_arc hc (i := ⟨iy, hiy⟩) (j := ⟨ix, hix⟩) hnot'
  dsimp only at ht₁_le ht₂_le
  have hpos : 0 < c.length := List.length_pos_iff.mpr hc.ne_nil
  let k₁ : Fin c.length := ⟨(ix + t₁) % c.length, Nat.mod_lt _ hpos⟩
  let k₂ : Fin c.length := ⟨(iy + t₂) % c.length, Nat.mod_lt _ hpos⟩
  have hk₁ : c[k₁] = v := ht₁_eq
  have hk₂ : c[k₂] = v := ht₂_eq
  have hk_eq : k₁ = k₂ := (List.nodup_iff_injective_getElem.mp hc.nodup) (hk₁.trans hk₂.symm)
  have hxy_ne : ix ≠ iy := fun h ↦ hnot (by subst h; rfl)
  have ht₁_pos : 0 < t₁ := by
    by_contra h0
    have ht0 : t₁ = 0 := by omega
    have : c[k₁] = c[ix] := by simp [k₁, ht0, Nat.mod_eq_of_lt hix]
    exact hxv (this.symm.trans hk₁)
  have ht₁_lt : t₁ < (iy + c.length - ix) % c.length := by
    refine lt_of_le_of_ne ht₁_le fun heq ↦ ?_
    have hmod : (ix + t₁) % c.length = iy := by
      rw [heq, Nat.add_mod_mod]
      have : ix + (iy + c.length - ix) = iy + c.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hiy]
    have : c[k₁] = c[iy] := by simp [k₁, hmod]
    exact hyv (this.symm.trans hk₁)
  have ht₂_pos : 0 < t₂ := by
    by_contra h0
    have ht0 : t₂ = 0 := by omega
    have : c[k₂] = c[iy] := by simp [k₂, ht0, Nat.mod_eq_of_lt hiy]
    exact hyv (this.symm.trans hk₂)
  have ht₂_lt : t₂ < (ix + c.length - iy) % c.length := by
    refine lt_of_le_of_ne ht₂_le fun heq ↦ ?_
    have hmod : (iy + t₂) % c.length = ix := by
      rw [heq, Nat.add_mod_mod]
      have : iy + (ix + c.length - iy) = ix + c.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hix]
    have : c[k₂] = c[ix] := by simp [k₂, hmod]
    exact hxv (this.symm.trans hk₂)
  have hmod_eq : (ix + t₁) % c.length = (iy + t₂) % c.length := congrArg Fin.val hk_eq
  by_cases hlt : ix < iy
  · have hd₁ : (iy + c.length - ix) % c.length = iy - ix := by
      have : iy + c.length - ix = (iy - ix) + c.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hd₂ : (ix + c.length - iy) % c.length = ix + c.length - iy := Nat.mod_eq_of_lt (by omega)
    rw [hd₁] at ht₁_lt
    rw [hd₂] at ht₂_lt
    rw [Nat.mod_eq_of_lt (by omega)] at hmod_eq
    by_cases hwrap : iy + t₂ < c.length
    · rw [Nat.mod_eq_of_lt hwrap] at hmod_eq
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq
      omega
  · have hgt : iy < ix := by omega
    have hd₁ : (iy + c.length - ix) % c.length = iy + c.length - ix := Nat.mod_eq_of_lt (by omega)
    have hd₂ : (ix + c.length - iy) % c.length = ix - iy := by
      have : ix + c.length - iy = (ix - iy) + c.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hd₁] at ht₁_lt
    rw [hd₂] at ht₂_lt
    have hmod2 : (iy + t₂) % c.length = iy + t₂ := Nat.mod_eq_of_lt (by omega)
    rw [hmod2] at hmod_eq
    by_cases hwrap : ix + t₁ < c.length
    · rw [Nat.mod_eq_of_lt hwrap] at hmod_eq
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq
      omega

/-- **Rule 3.2.7 (`main.tex:120`, DFVS decomposition at a weak articulation point)**: `S` is a
DFVS of `G` iff `S` is a DFVS of `induceDigraph G (C.supp ∪ {v})` for every weak connected
component `C` of `deleteVerts G {v}`. -/
theorem wap_isDFVS_iff {G : Digraph V} (v : V) {S : Set V} :
    IsDFVS G S ↔
      ∀ C : (deleteVerts G {v}).toSimpleGraphInclusive.ConnectedComponent,
        IsDFVS (induceDigraph G (C.supp ∪ {v})) S := by
  simp only [isDFVS_iff_hits_cycles, isDirCycle_induceDigraph_iff]
  constructor
  · intro h C c ⟨hc, _⟩
    exact h c hc
  · intro h c hc
    by_cases hex : ∃ x ∈ c, x ≠ v
    · obtain ⟨x, hxc, hxv⟩ := hex
      let C := (deleteVerts G {v}).toSimpleGraphInclusive.connectedComponentMk x
      refine h C c ⟨hc, fun y hyc ↦ ?_⟩
      by_cases hyv : y = v
      · exact Or.inr hyv
      · exact Or.inl (SimpleGraph.ConnectedComponent.sound
          (wap_dirCycle_same_component hc hxc hyc hxv hyv)).symm
    · push Not at hex
      let C := (deleteVerts G {v}).toSimpleGraphInclusive.connectedComponentMk v
      exact h C c ⟨hc, fun y hyc ↦ Or.inr (hex y hyc)⟩

/-- **Rule 3.2.8 (Edge Cut-Pair `(u, v)`, `main.tex:121`)**: if `G.Adj u v`, then no *chordless*
directed cycle `c` of `G` can visit vertices in two distinct weak connected components of
`deleteVerts G {u, v}` (otherwise `c` visits both `u` and `v` non-consecutively, making `(u, v)` a
chord). -/
theorem edge_cut_pair_chordless_same_component {G : Digraph V} {u v : V}
    (huv : G.Adj u v) {c : List V} (hc : IsChordlessCycle G c)
    {x y : V} (hx : x ∈ c) (hy : y ∈ c) (hxu : x ≠ u) (hxv : x ≠ v)
    (hyu : y ≠ u) (hyv : y ≠ v) :
    (deleteVerts G {u, v}).toSimpleGraphInclusive.Reachable x y := by
  by_contra hnot
  obtain ⟨ix, hix, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨iy, hiy, rfl⟩ := List.getElem_of_mem hy
  have hnot' : ¬ (deleteVerts G {u, v}).toSimpleGraphInclusive.Reachable
      c[(⟨iy, hiy⟩ : Fin c.length)] c[(⟨ix, hix⟩ : Fin c.length)] :=
    fun h ↦ hnot h.symm
  obtain ⟨t₁, ht₁_le, ht₁_mem⟩ :=
    exists_mem_sep_on_cycle_arc hc.isDirCycle (i := ⟨ix, hix⟩) (j := ⟨iy, hiy⟩) hnot
  obtain ⟨t₂, ht₂_le, ht₂_mem⟩ :=
    exists_mem_sep_on_cycle_arc hc.isDirCycle (i := ⟨iy, hiy⟩) (j := ⟨ix, hix⟩) hnot'
  dsimp only at ht₁_le ht₂_le
  have hpos : 0 < c.length := List.length_pos_iff.mpr hc.isDirCycle.ne_nil
  let k₁ : Fin c.length := ⟨(ix + t₁) % c.length, Nat.mod_lt _ hpos⟩
  let k₂ : Fin c.length := ⟨(iy + t₂) % c.length, Nat.mod_lt _ hpos⟩
  have hxy_ne : ix ≠ iy := fun h ↦ hnot (by subst h; rfl)
  have ht₁_pos : 0 < t₁ := by
    by_contra h0
    have ht0 : t₁ = 0 := by omega
    have : c[k₁] = c[ix] := by simp [k₁, ht0, Nat.mod_eq_of_lt hix]
    rcases ht₁_mem with h1 | h2
    · exact hxu (this.symm.trans h1)
    · exact hxv (this.symm.trans h2)
  have ht₁_lt : t₁ < (iy + c.length - ix) % c.length := by
    refine lt_of_le_of_ne ht₁_le fun heq ↦ ?_
    have hmod : (ix + t₁) % c.length = iy := by
      rw [heq, Nat.add_mod_mod]
      have : ix + (iy + c.length - ix) = iy + c.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hiy]
    have : c[k₁] = c[iy] := by simp [k₁, hmod]
    rcases ht₁_mem with h1 | h2
    · exact hyu (this.symm.trans h1)
    · exact hyv (this.symm.trans h2)
  have ht₂_pos : 0 < t₂ := by
    by_contra h0
    have ht0 : t₂ = 0 := by omega
    have : c[k₂] = c[iy] := by simp [k₂, ht0, Nat.mod_eq_of_lt hiy]
    rcases ht₂_mem with h1 | h2
    · exact hyu (this.symm.trans h1)
    · exact hyv (this.symm.trans h2)
  have ht₂_lt : t₂ < (ix + c.length - iy) % c.length := by
    refine lt_of_le_of_ne ht₂_le fun heq ↦ ?_
    have hmod : (iy + t₂) % c.length = ix := by
      rw [heq, Nat.add_mod_mod]
      have : iy + (ix + c.length - iy) = ix + c.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hix]
    have : c[k₂] = c[ix] := by simp [k₂, hmod]
    rcases ht₂_mem with h1 | h2
    · exact hxu (this.symm.trans h1)
    · exact hxv (this.symm.trans h2)
  have hnonconsec :
      k₁ ≠ k₂ ∧ k₂.val ≠ (k₁.val + 1) % c.length ∧ k₁.val ≠ (k₂.val + 1) % c.length := by
    by_cases hlt : ix < iy
    · have hd₁ : (iy + c.length - ix) % c.length = iy - ix := by
        have : iy + c.length - ix = (iy - ix) + c.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hd₂ : (ix + c.length - iy) % c.length = ix + c.length - iy := Nat.mod_eq_of_lt (by omega)
      rw [hd₁] at ht₁_lt
      rw [hd₂] at ht₂_lt
      have hk1v : k₁.val = ix + t₁ := Nat.mod_eq_of_lt (by omega)
      have hk1_succ : (k₁.val + 1) % c.length = ix + t₁ + 1 := by
        rw [hk1v, Nat.mod_eq_of_lt (by omega)]
      by_cases hwrap : iy + t₂ < c.length
      · have hk2v : k₂.val = iy + t₂ := Nat.mod_eq_of_lt hwrap
        have hk2_succ : (k₂.val + 1) % c.length =
            if iy + t₂ + 1 < c.length then iy + t₂ + 1 else 0 := by
          rw [hk2v]
          split_ifs with h1
          · exact Nat.mod_eq_of_lt h1
          · have : iy + t₂ + 1 = c.length := by omega
            rw [this, Nat.mod_self]
        refine ⟨fun h ↦ by have := congrArg Fin.val h; omega, by omega, ?_⟩
        rw [hk2_succ]; split_ifs <;> omega
      · have hk2v : k₂.val = iy + t₂ - c.length := by
          change (iy + t₂) % c.length = _
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hk2_succ : (k₂.val + 1) % c.length = iy + t₂ - c.length + 1 := by
          rw [hk2v, Nat.mod_eq_of_lt (by omega)]
        refine ⟨fun h ↦ by have := congrArg Fin.val h; omega, by omega, by omega⟩
    · have hgt : iy < ix := by omega
      have hd₁ : (iy + c.length - ix) % c.length = iy + c.length - ix := Nat.mod_eq_of_lt (by omega)
      have hd₂ : (ix + c.length - iy) % c.length = ix - iy := by
        have : ix + c.length - iy = (ix - iy) + c.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hd₁] at ht₁_lt
      rw [hd₂] at ht₂_lt
      have hk2v : k₂.val = iy + t₂ := Nat.mod_eq_of_lt (by omega)
      have hk2_succ : (k₂.val + 1) % c.length = iy + t₂ + 1 := by
        rw [hk2v, Nat.mod_eq_of_lt (by omega)]
      by_cases hwrap : ix + t₁ < c.length
      · have hk1v : k₁.val = ix + t₁ := Nat.mod_eq_of_lt hwrap
        have hk1_succ : (k₁.val + 1) % c.length =
            if ix + t₁ + 1 < c.length then ix + t₁ + 1 else 0 := by
          rw [hk1v]
          split_ifs with h1
          · exact Nat.mod_eq_of_lt h1
          · have : ix + t₁ + 1 = c.length := by omega
            rw [this, Nat.mod_self]
        refine ⟨fun h ↦ by have := congrArg Fin.val h; omega, ?_, by omega⟩
        rw [hk1_succ]; split_ifs <;> omega
      · have hk1v : k₁.val = ix + t₁ - c.length := by
          change (ix + t₁) % c.length = _
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hk1_succ : (k₁.val + 1) % c.length = ix + t₁ - c.length + 1 := by
          rw [hk1v, Nat.mod_eq_of_lt (by omega)]
        refine ⟨fun h ↦ by have := congrArg Fin.val h; omega, by omega, by omega⟩
  rcases ht₁_mem with hk1u | hk1v <;> rcases ht₂_mem with hk2u | hk2v
  · exact hnonconsec.1
      ((List.nodup_iff_injective_getElem.mp hc.isDirCycle.nodup) (hk1u.trans hk2u.symm))
  · exact hc.not_hasChord
      (hasChord_iff.mpr ⟨k₁, k₂, by rw [hk1u, hk2v]; exact huv, hnonconsec.2.1⟩)
  · exact hc.not_hasChord
      (hasChord_iff.mpr ⟨k₂, k₁, by rw [hk2u, hk1v]; exact huv, hnonconsec.2.2⟩)
  · exact hnonconsec.1
      ((List.nodup_iff_injective_getElem.mp hc.isDirCycle.nodup) (hk1v.trans hk2v.symm))

/-- **Rule 3.2.8 (`main.tex:121`, DFVS decomposition at an edge cut-pair `(u, v)`)**: if
`G.Adj u v`, then `S` is a DFVS of `G` iff `S` is a DFVS of `induceDigraph G (C.supp ∪ {u, v})`
for every weak connected component `C` of `deleteVerts G {u, v}`. -/
theorem edge_cut_pair_isDFVS_iff {G : Digraph V} {u v : V} (huv : G.Adj u v)
    {S : Set V} :
    IsDFVS G S ↔
      ∀ C : (deleteVerts G {u, v}).toSimpleGraphInclusive.ConnectedComponent,
        IsDFVS (induceDigraph G (C.supp ∪ {u, v})) S := by
  simp only [isDFVS_iff_hits_chordlessCycles, isChordlessCycle_induceDigraph_iff]
  constructor
  · intro h C c ⟨hc, _⟩
    exact h c hc
  · intro h c hc
    by_cases hex : ∃ x ∈ c, x ≠ u ∧ x ≠ v
    · obtain ⟨x, hxc, hxu, hxv⟩ := hex
      let C := (deleteVerts G {u, v}).toSimpleGraphInclusive.connectedComponentMk x
      refine h C c ⟨hc, fun y hyc ↦ ?_⟩
      by_cases hyu : y = u
      · exact Or.inr (Or.inl hyu)
      · by_cases hyv : y = v
        · exact Or.inr (Or.inr hyv)
        · exact Or.inl (SimpleGraph.ConnectedComponent.sound
            (edge_cut_pair_chordless_same_component huv hc hxc hyc hxu hxv hyu hyv)).symm
    · push Not at hex
      let C := (deleteVerts G {u, v}).toSimpleGraphInclusive.connectedComponentMk u
      refine h C c ⟨hc, fun y hyc ↦ ?_⟩
      by_cases hyu : y = u
      · exact Or.inr (Or.inl hyu)
      · exact Or.inr (Or.inr (hex y hyc hyu))

end Papers.arxiv_2208_01119
