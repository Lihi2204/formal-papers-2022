module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eammon Hart, Joshua A. McGinnis, "Physical
   Zero-knowledge Proofs for Flow Free, Hamiltonian Cycles, and Many-to-many k-disjoint Covering
   Paths", arXiv:2202.04113, https://arxiv.org/abs/2202.04113. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04113.DisjointPathCover

import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Section 4: Perfect Soundness for Many-to-Many `k`-Disjoint Covering Paths

This module proves perfect soundness for both the **unpaired** and **paired** many-to-many
`k`-disjoint covering path protocols of Hart and McGinnis (`arXiv:2202.04113`, Section 4,
`main.tex:352-355`, also powering Lemma 3.2 for Flow Free):

- `unpairedDPC_perfect_soundness` (and contrapositive `unpairedDPC_perfect_soundness_reject`):
  any accepted raw card deployment yields a genuine `UnpairedDPC G inst`.
- `pairedDPC_perfect_soundness` (and contrapositive `pairedDPC_perfect_soundness_reject`):
  any accepted paired raw card deployment yields a genuine `PairedDPC G inst`.

The proof decomposes the active edge subgraph `H ≤ G` (degree 1 at terminals, degree 2 at
non-terminals), traces `k` color-constant vertex-disjoint simple paths from the `k` sources to
the `k` distinct sinks, and rules out any uncovered non-terminal cycle using
`cyclicLabeling_walk_spec` from `Cards.lean` (since a cycle of length `|V| - k` cannot fit inside
the `< |V| - k` uncovered vertices).
-/

public section

namespace Papers.arxiv_2202_04113

open SimpleGraph

private lemma walk_edges_getElem_sound {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ) (hi : i < p.length),
      p.edges[i]'(by rw [Walk.length_edges]; exact hi) = s(p.getVert i, p.getVert (i + 1))
  | _, _, .nil, _, hi => by simp at hi
  | _, _, .cons _ _, 0, _ => by simp
  | _, _, .cons _ q, i + 1, hi => by
    simp only [Walk.edges_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
    exact walk_edges_getElem_sound q i (by simpa using hi)

private lemma walk_getVert_injective_sound {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (a b : ℕ)
    (ha : a ≤ p.length) (hb : b ≤ p.length) (hab : p.getVert a = p.getVert b) : a = b := by
  have hinj := (Walk.isPath_iff_injective_get_support p).mp hp
  have h1 : p.support.get ⟨a, by rw [Walk.length_support]; omega⟩ =
      p.support.get ⟨b, by rw [Walk.length_support]; omega⟩ := by
    rw [← Walk.getVert_comp_val_eq_get_support]
    exact hab
  exact congrArg Fin.val (hinj h1)

/-- Helper: trace a simple path in a finite simple graph `H` starting at a degree-1 vertex `s`
through vertices of degree `≤ 2` until hitting another degree-1 vertex. -/
private lemma trace_path_from_deg_one {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdeg_le : ∀ v : V, H.degree v = 1 ∨ H.degree v = 2)
    (s : V) (hs : H.degree s = 1) :
    ∃ (t : V) (p : H.Walk s t), p.IsPath ∧ t ≠ s ∧ H.degree t = 1 ∧ 0 < p.length := by
  classical
  have hne_s : (H.neighborFinset s).Nonempty := by
    rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree, hs]; omega
  obtain ⟨v₁, hv₁_mem⟩ := hne_s
  have hsv₁ : H.Adj s v₁ := (SimpleGraph.mem_neighborFinset H s v₁).mp hv₁_mem
  suffices ∀ (fuel : ℕ) (u : V) (p : H.Walk s u),
      p.IsPath → 0 < p.length → Fintype.card V - p.support.length ≤ fuel →
      ∃ (t : V) (q : H.Walk s t), q.IsPath ∧ t ≠ s ∧ H.degree t = 1 ∧ 0 < q.length by
    exact this (Fintype.card V) v₁ (Walk.cons hsv₁ Walk.nil)
      (Walk.IsPath.cons Walk.IsPath.nil (by simp [hsv₁.ne])) (by simp) (by omega)
  -- Shared contradiction lemma: a new neighbor `z ≠ p.getVert (p.length - 1)` of a degree-2 end
  -- `u` cannot already belong to `p.support`.
  have hnext_not_mem : ∀ (u : V) (p : H.Walk s u),
      p.IsPath → 0 < p.length → H.degree u = 2 →
      ∀ z : V, z ≠ p.getVert (p.length - 1) → H.Adj u z → z ∉ p.support := by
    intro u p hp hpos _ z hz_ne hz_adj hz_supp
    obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz_supp
    have hm_lt1 : m < p.length - 1 := by
      by_contra hge
      have hcases : m = p.length - 1 ∨ m = p.length := by omega
      rcases hcases with rfl | rfl
      · exact hz_ne hm_eq.symm
      · rw [Walk.getVert_length] at hm_eq
        exact hz_adj.ne hm_eq
    by_cases hm0 : m = 0
    · subst hm0
      rw [Walk.getVert_zero] at hm_eq
      have h1 : H.Adj s (p.getVert 1) := by
        have := Walk.adj_getVert_succ p (i := 0) hpos
        simpa using this
      have hu_adj : H.Adj s u := hm_eq ▸ hz_adj.symm
      have hcard1 : (H.neighborFinset s).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hs]
      have hu_eq : u = p.getVert 1 := by
        have hmem1 : p.getVert 1 ∈ H.neighborFinset s :=
          (SimpleGraph.mem_neighborFinset H s _).mpr h1
        have hmemu : u ∈ H.neighborFinset s :=
          (SimpleGraph.mem_neighborFinset H s _).mpr hu_adj
        by_contra hne
        have := Finset.one_lt_card.mpr ⟨u, hmemu, p.getVert 1, hmem1, hne⟩
        omega
      have h1eq := walk_getVert_injective_sound hp 1 p.length (by omega) (le_refl _)
        (hu_eq.symm.trans (Walk.getVert_length p).symm)
      omega
    · have hsub : ({p.getVert (m - 1), p.getVert (m + 1), u} : Finset V) ⊆
          H.neighborFinset z := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [SimpleGraph.mem_neighborFinset]
        rcases hx with rfl | rfl | rfl
        · have h := Walk.adj_getVert_succ p (i := m - 1) (by omega)
          rw [show m - 1 + 1 = m by omega, hm_eq] at h
          exact h.symm
        · have h := Walk.adj_getVert_succ p (i := m) (by omega)
          rw [hm_eq] at h
          exact h
        · exact hz_adj.symm
      have hne1 : p.getVert (m - 1) ≠ p.getVert (m + 1) := fun h ↦ by
        have := walk_getVert_injective_sound hp (m - 1) (m + 1) (by omega) (by omega) h; omega
      have hne2 : p.getVert (m - 1) ≠ u := fun h ↦ by
        have := walk_getVert_injective_sound hp (m - 1) p.length (by omega) (le_refl _)
          (h.trans (Walk.getVert_length p).symm)
        omega
      have hne3 : p.getVert (m + 1) ≠ u := fun h ↦ by
        have := walk_getVert_injective_sound hp (m + 1) p.length (by omega) (le_refl _)
          (h.trans (Walk.getVert_length p).symm)
        omega
      have h3 : 3 ≤ (H.neighborFinset z).card := by
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
          Finset.card_pair hne3] at hle
        exact hle
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h3
      rcases hdeg_le z with h1 | h2 <;> omega
  intro fuel
  induction fuel with
  | zero =>
    intro u p hp hpos hfuel
    rcases hdeg_le u with hdeg1 | hdeg2
    · exact ⟨u, p, hp, fun hsu ↦ by
        subst hsu
        have hnodup := hp.support_nodup
        cases p with
        | nil => simp at hpos
        | cons _ q =>
          simp only [Walk.support_cons, List.nodup_cons] at hnodup
          exact hnodup.1 (Walk.end_mem_support q), hdeg1, hpos⟩
    · exfalso
      have hpen : p.getVert (p.length - 1) ∈ H.neighborFinset u := by
        rw [SimpleGraph.mem_neighborFinset]
        have h := Walk.adj_getVert_succ p (i := p.length - 1) (by omega)
        rw [show p.length - 1 + 1 = p.length by omega, Walk.getVert_length] at h
        exact h.symm
      have hcard : ((H.neighborFinset u).erase (p.getVert (p.length - 1))).card = 1 := by
        rw [Finset.card_erase_of_mem hpen, SimpleGraph.card_neighborFinset_eq_degree, hdeg2]
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [hcard]; omega)
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz
      have hcard_supp : p.support.toFinset.card = Fintype.card V := by
        have hle := Finset.card_le_univ p.support.toFinset
        rw [List.toFinset_card_of_nodup hp.support_nodup] at hle ⊢
        omega
      have hz_supp : z ∈ p.support := by
        have huniv : p.support.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard_supp
        exact List.mem_toFinset.mp (by rw [huniv]; exact Finset.mem_univ z)
      exact hnext_not_mem u p hp hpos hdeg2 z hz.1 hz.2 hz_supp
  | succ fuel ih =>
    intro u p hp hpos hfuel
    rcases hdeg_le u with hdeg1 | hdeg2
    · exact ⟨u, p, hp, fun hsu ↦ by
        subst hsu
        have hnodup := hp.support_nodup
        cases p with
        | nil => simp at hpos
        | cons _ q =>
          simp only [Walk.support_cons, List.nodup_cons] at hnodup
          exact hnodup.1 (Walk.end_mem_support q), hdeg1, hpos⟩
    · have hpen : p.getVert (p.length - 1) ∈ H.neighborFinset u := by
        rw [SimpleGraph.mem_neighborFinset]
        have h := Walk.adj_getVert_succ p (i := p.length - 1) (by omega)
        rw [show p.length - 1 + 1 = p.length by omega, Walk.getVert_length] at h
        exact h.symm
      have hcard : ((H.neighborFinset u).erase (p.getVert (p.length - 1))).card = 1 := by
        rw [Finset.card_erase_of_mem hpen, SimpleGraph.card_neighborFinset_eq_degree, hdeg2]
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [hcard]; omega)
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz
      have hz_not_mem : z ∉ p.support := hnext_not_mem u p hp hpos hdeg2 z hz.1 hz.2
      let p' : H.Walk s z := p.concat hz.2
      have hp'_path : p'.IsPath := by
        rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
        exact ⟨hp.support_nodup, List.nodup_singleton z, fun a ha b hb hab ↦ by
          rw [List.mem_singleton.mp hb] at hab
          subst hab
          exact hz_not_mem ha⟩
      have hp'_len : p'.support.length = p.support.length + 1 := by
        simp [p', Walk.support_concat]
      have hle_card : p'.support.length ≤ Fintype.card V := by
        rw [← List.toFinset_card_of_nodup hp'_path.support_nodup]
        exact Finset.card_le_univ _
      exact ih z p' hp'_path (by simp [p']) (by omega)

/-- Core soundness extraction: from any accepted unpaired deployment `D`, constructs an
`UnpairedDPC G inst` whose every path `i` uses only edges with Type I stack `E_k(i+1)`. -/
private theorem unpairedDPC_soundness_core {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (inst : TerminalPairs G k) (D : DPCDeployment G k)
    (hacc : unpairedDPCAccepts G inst D) :
    ∃ sol : UnpairedDPC G inst,
      ∀ (i : Fin k) (e : Sym2 V) (he : e ∈ (sol.path i).edges),
        D.type1 ⟨e, Walk.edges_subset_edgeSet (sol.path i) he⟩ = encodeFin k (some i) := by
  classical
  rw [unpairedDPCAccepts_iff] at hacc
  obtain ⟨hsrc, hsnk, hnonterm, hglob⟩ := hacc
  rw [dpcGlobalAccepts_iff, globalStackAccepts_iff] at hglob
  obtain ⟨hglob_val, hglob_cnt⟩ := hglob
  -- Step 1: Every vertex `v` has a unique color `vColor v : Fin k` for all its incident hearts.
  have hv_color_spec : ∀ v : V, ∃ c : Fin k,
      (∀ c' : Fin k, c' ≠ c → ∀ e : G.incidenceSet v, D.type1 ⟨e.1, e.2.1⟩ c' = .spade) ∧
      (if inst.IsTerminal v then
        (Finset.univ.filter fun e : G.incidenceSet v ↦ D.type1 ⟨e.1, e.2.1⟩ c = .heart).card = 1
       else
        (Finset.univ.filter fun e : G.incidenceSet v ↦
          D.type1 ⟨e.1, e.2.1⟩ c = .heart).card = 2) := by
    intro v
    by_cases ht : inst.IsTerminal v
    · simp only [ht, ↓reduceIte]
      rcases (inst.isTerminal_iff v).mp ht with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · have hi := (dpcTerminalFixedAccepts_iff G D (inst.src i) i).mp (hsrc i)
        exact ⟨i, hi.2, hi.1⟩
      · obtain ⟨c, hc⟩ := (dpcTerminalFreeAccepts_iff G D (inst.snk j)).mp (hsnk j)
        rw [dpcTerminalFixedAccepts_iff] at hc
        exact ⟨c, hc.2, hc.1⟩
    · simp only [ht, ↓reduceIte]
      obtain ⟨c, hc1, hc2⟩ := (dpcNonTerminalType1Accepts_iff G D v).mp (hnonterm v ht).1
      exact ⟨c, hc2, hc1⟩
  let vColor : V → Fin k := fun v ↦ Classical.choose (hv_color_spec v)
  have hvColor_spade : ∀ (v : V) (c' : Fin k), c' ≠ vColor v →
      ∀ e : G.incidenceSet v, D.type1 ⟨e.1, e.2.1⟩ c' = .spade :=
    fun v ↦ (Classical.choose_spec (hv_color_spec v)).1
  have hvColor_card : ∀ v : V,
      (Finset.univ.filter fun e : G.incidenceSet v ↦
        D.type1 ⟨e.1, e.2.1⟩ (vColor v) = .heart).card = if inst.IsTerminal v then 1 else 2 := by
    intro v
    have h := (Classical.choose_spec (hv_color_spec v)).2
    dsimp only [vColor]
    split_ifs at h ⊢ <;> exact h
  have hvColor_src : ∀ i : Fin k, vColor (inst.src i) = i := by
    intro i
    by_contra hne
    have h1 := ((dpcTerminalFixedAccepts_iff G D (inst.src i) i).mp (hsrc i)).1
    have hpos : 0 < (Finset.univ.filter fun e : G.incidenceSet (inst.src i) ↦
        D.type1 ⟨e.1, e.2.1⟩ i = .heart).card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    have hheart := (Finset.mem_filter.mp he).2
    have hspade := hvColor_spade (inst.src i) i (Ne.symm hne) e
    rw [hspade] at hheart
    cases hheart
  have hedge_valid : ∀ (u w : V) (h : G.Adj u w),
      (D.type1 ⟨s(u, w), h⟩ (vColor u) = .heart →
        D.type1 ⟨s(u, w), h⟩ = encodeFin k (some (vColor u))) ∧
      (D.type1 ⟨s(u, w), h⟩ (vColor u) ≠ .heart →
        D.type1 ⟨s(u, w), h⟩ = encodeFin k none) := by
    intro u w h
    let e : G.incidenceSet u := ⟨s(u, w), h, by simp⟩
    constructor
    · intro hh
      funext c'
      by_cases hc : c' = vColor u
      · subst hc; simp [hh]
      · rw [hvColor_spade u c' hc e, encodeFin_some_of_ne hc]
    · intro hnh
      funext c'
      rw [encodeFin_none_apply]
      by_cases hc : c' = vColor u
      · subst hc
        cases hs : D.type1 ⟨s(u, w), h⟩ (vColor u)
        · exact (hnh hs).elim
        · rfl
      · exact hvColor_spade u c' hc e
  -- Step 2: Active subgraph `H ≤ G` of edges carrying a heart in Type I.
  let H : SimpleGraph V :=
    { Adj := fun u w ↦ ∃ h : G.Adj u w, ∃ c : Fin k, D.type1 ⟨s(u, w), h⟩ = encodeFin k (some c)
      symm := ⟨fun u w ⟨h, c, hc⟩ ↦ ⟨h.symm, c, by
        have hsym : (⟨s(w, u), h.symm⟩ : G.edgeSet) = ⟨s(u, w), h⟩ := Subtype.ext Sym2.eq_swap
        rwa [hsym]⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ ↦ G.loopless.irrefl u h⟩ }
  have hH_le : H ≤ G := fun _ _ ⟨h, _⟩ ↦ h
  have hH_edge : ∀ {e : Sym2 V}, e ∈ H.edgeSet → e ∈ G.edgeSet :=
    fun he ↦ SimpleGraph.edgeSet_mono hH_le he
  have hH_adj_color : ∀ {u w : V} (h : H.Adj u w),
      D.type1 ⟨s(u, w), h.1⟩ = encodeFin k (some (vColor u)) ∧ vColor u = vColor w := by
    intro u w ⟨hG, c, hc⟩
    have hc_u : c = vColor u := by
      by_contra hne
      have hsp := hvColor_spade u c hne ⟨s(u, w), hG, by simp⟩
      have hht : D.type1 ⟨s(u, w), hG⟩ c = .heart := by rw [hc, encodeFin_some_self]
      rw [hsp] at hht; cases hht
    have hc_w : c = vColor w := by
      by_contra hne
      have hsp := hvColor_spade w c hne ⟨s(u, w), hG, by simp⟩
      have hht : D.type1 ⟨s(u, w), hG⟩ c = .heart := by rw [hc, encodeFin_some_self]
      rw [hsp] at hht; cases hht
    exact ⟨hc_u ▸ hc, hc_u.symm.trans hc_w⟩
  have hH_deg : ∀ v : V, H.degree v = if inst.IsTerminal v then 1 else 2 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hvColor_card v]
    refine Finset.card_bij
      (fun w hw ↦
        let hw' := (SimpleGraph.mem_neighborFinset H v w).mp hw
        ⟨s(v, w), hw'.1, by simp⟩)
      ?_ ?_ ?_
    · intro w hw
      have hw' := (SimpleGraph.mem_neighborFinset H v w).mp hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [(hH_adj_color hw').1, encodeFin_some_self]
    · intro w₁ hw₁ w₂ hw₂ heq
      have hsym : s(v, w₁) = s(v, w₂) := congrArg Subtype.val heq
      have h2 := ((SimpleGraph.mem_neighborFinset H v w₂).mp hw₂).1
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact (h2.ne h).elim
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨w, hw_eq⟩ := Sym2.mem_iff_exists.mp e.2.2
      have hvw : G.Adj v w := by
        have : s(v, w) ∈ G.edgeSet := hw_eq ▸ e.2.1
        exact this
      have he_eq : (⟨s(v, w), hvw⟩ : G.edgeSet) = ⟨e.1, e.2.1⟩ := Subtype.ext hw_eq.symm
      have hht : D.type1 ⟨s(v, w), hvw⟩ (vColor v) = .heart := by rwa [he_eq]
      refine ⟨w, ?_, Subtype.ext hw_eq.symm⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact ⟨hvw, vColor v, (hedge_valid v w hvw).1 hht⟩
  have hH_deg_cases : ∀ v : V, H.degree v = 1 ∨ H.degree v = 2 := by
    intro v; rw [hH_deg v]; split_ifs <;> simp
  have hwalk_color : ∀ {u w : V} (p : H.Walk u w),
      vColor u = vColor w ∧
      (∀ x ∈ p.support, vColor x = vColor u) ∧
      (∀ e ∈ p.edges, ∀ (heG : e ∈ G.edgeSet),
        D.type1 ⟨e, heG⟩ = encodeFin k (some (vColor u))) := by
    intro u w p
    induction p with
    | nil => simp
    | cons hadj q ih =>
      obtain ⟨hcol_e, hcol_v⟩ := hH_adj_color hadj
      refine ⟨hcol_v.trans ih.1, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxq
        · rfl
        · exact (ih.2.1 x hxq).trans hcol_v.symm
      · intro e he heG
        rcases List.mem_cons.mp he with rfl | heq
        · exact hcol_e
        · rw [ih.2.2 e heq heG, hcol_v]
  -- Step 3: Trace a simple `H`-path from each source `inst.src i` to a unique sink `inst.snk j`.
  have hpath_from_src : ∀ i : Fin k,
      ∃ (j : Fin k) (p : H.Walk (inst.src i) (inst.snk j)), p.IsPath ∧ 0 < p.length := by
    intro i
    have hdeg_s : H.degree (inst.src i) = 1 := by
      have ht : inst.IsTerminal (inst.src i) := (inst.isTerminal_iff _).mpr (Or.inl ⟨i, rfl⟩)
      simp [hH_deg, ht]
    obtain ⟨t, p, hp, hts, hdeg_t, hpos⟩ :=
      trace_path_from_deg_one H hH_deg_cases (inst.src i) hdeg_s
    have ht_term : inst.IsTerminal t := by
      by_contra hnt
      have := hH_deg t
      simp [hnt] at this
      omega
    rcases (inst.isTerminal_iff t).mp ht_term with ⟨i', hi'⟩ | ⟨j, hj⟩
    · exfalso
      have hcol : vColor (inst.src i) = vColor t := (hwalk_color p).1
      rw [← hi', hvColor_src, hvColor_src] at hcol
      subst hcol
      exact hts hi'.symm
    · exact ⟨j, p.copy rfl hj.symm, by simpa using hp, by simpa using hpos⟩
  let piFun : Fin k → Fin k := fun i ↦ Classical.choose (hpath_from_src i)
  let pathH : ∀ i : Fin k, H.Walk (inst.src i) (inst.snk (piFun i)) :=
    fun i ↦ Classical.choose (Classical.choose_spec (hpath_from_src i))
  have hpathH_isPath : ∀ i : Fin k, (pathH i).IsPath :=
    fun i ↦ (Classical.choose_spec (Classical.choose_spec (hpath_from_src i))).1
  have hpathH_pos : ∀ i : Fin k, 0 < (pathH i).length :=
    fun i ↦ (Classical.choose_spec (Classical.choose_spec (hpath_from_src i))).2
  have hdisjH : Pairwise fun i j ↦ (pathH i).support.Disjoint (pathH j).support := by
    intro i j hij v hvi hvj
    have hci : vColor v = i := ((hwalk_color (pathH i)).2.1 v hvi).trans (hvColor_src i)
    have hcj : vColor v = j := ((hwalk_color (pathH j)).2.1 v hvj).trans (hvColor_src j)
    exact hij (hci.symm.trans hcj)
  have hpi_inj : Function.Injective piFun := by
    intro i j hij
    by_contra hne
    have h1 : inst.snk (piFun i) ∈ (pathH i).support := Walk.end_mem_support (pathH i)
    have h2 : inst.snk (piFun i) ∈ (pathH j).support := by
      rw [hij]; exact Walk.end_mem_support (pathH j)
    exact hdisjH hne h1 h2
  let perm : Equiv.Perm (Fin k) := Equiv.ofBijective piFun
    ⟨hpi_inj, Finite.injective_iff_surjective.mp hpi_inj⟩
  -- Step 4: Rule out uncovered vertices using `cyclicLabeling_walk_spec`.
  let S : Set V := {v : V | ∀ i : Fin k, v ∉ (pathH i).support}
  have hS_nonterm : ∀ u ∈ S, ¬ inst.IsTerminal u := by
    intro u hu ht
    rcases (inst.isTerminal_iff u).mp ht with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact hu i (Walk.start_mem_support (pathH i))
    · let i := perm.symm j
      have hpi : piFun i = j := perm.apply_symm_apply j
      exact hu i (by rw [← hpi]; exact Walk.end_mem_support (pathH i))
  have hS_deg : ∀ u ∈ S, H.degree u = 2 := by
    intro u hu
    simp [hH_deg u, hS_nonterm u hu]
  have hS_closed : ∀ u ∈ S, ∀ w : V, H.Adj u w → w ∈ S := by
    intro u hu w huw i hwi
    obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hwi
    have hpos := hpathH_pos i
    by_cases hm0 : m = 0
    · subst hm0
      rw [Walk.getVert_zero] at hm_eq
      have hw_term : inst.IsTerminal w := (inst.isTerminal_iff w).mpr (Or.inl ⟨i, hm_eq⟩)
      have hdeg1 : (H.neighborFinset w).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hH_deg w]
        simp only [hw_term, ↓reduceIte]
      have hmem1 : (pathH i).getVert 1 ∈ H.neighborFinset w := by
        rw [SimpleGraph.mem_neighborFinset, ← hm_eq]
        have := Walk.adj_getVert_succ (pathH i) (i := 0) hpos
        simpa using this
      have hmemu : u ∈ H.neighborFinset w :=
        (SimpleGraph.mem_neighborFinset H w u).mpr huw.symm
      have hu_eq : u = (pathH i).getVert 1 := by
        by_contra hne
        have := Finset.one_lt_card.mpr ⟨u, hmemu, (pathH i).getVert 1, hmem1, hne⟩
        omega
      exact hu i (hu_eq ▸ Walk.getVert_mem_support (pathH i) 1)
    · by_cases hmL : m = (pathH i).length
      · subst hmL
        rw [Walk.getVert_length] at hm_eq
        have hw_term : inst.IsTerminal w := (inst.isTerminal_iff w).mpr (Or.inr ⟨piFun i, hm_eq⟩)
        have hdeg1 : (H.neighborFinset w).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hH_deg w]
          simp only [hw_term, ↓reduceIte]
        have hmem1 : (pathH i).getVert ((pathH i).length - 1) ∈ H.neighborFinset w := by
          rw [SimpleGraph.mem_neighborFinset]
          have h := Walk.adj_getVert_succ (pathH i) (i := (pathH i).length - 1) (by omega)
          rw [show (pathH i).length - 1 + 1 = (pathH i).length by omega, Walk.getVert_length] at h
          rw [← hm_eq]
          exact h.symm
        have hmemu : u ∈ H.neighborFinset w :=
          (SimpleGraph.mem_neighborFinset H w u).mpr huw.symm
        have hu_eq : u = (pathH i).getVert ((pathH i).length - 1) := by
          by_contra hne
          have := Finset.one_lt_card.mpr ⟨u, hmemu, _, hmem1, hne⟩
          omega
        exact hu i (hu_eq ▸ Walk.getVert_mem_support (pathH i) ((pathH i).length - 1))
      · have hne_nb : (pathH i).getVert (m - 1) ≠ (pathH i).getVert (m + 1) := fun h ↦ by
          have := walk_getVert_injective_sound (hpathH_isPath i) (m - 1) (m + 1)
            (by omega) (by omega) h
          omega
        have hdeg2 : (H.neighborFinset w).card = 2 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          rcases hH_deg_cases w with h1 | h2
          · exfalso
            have hmem1 : (pathH i).getVert (m - 1) ∈ H.neighborFinset w := by
              rw [SimpleGraph.mem_neighborFinset]
              have h := Walk.adj_getVert_succ (pathH i) (i := m - 1) (by omega)
              rw [show m - 1 + 1 = m by omega, hm_eq] at h
              exact h.symm
            have hmem2 : (pathH i).getVert (m + 1) ∈ H.neighborFinset w := by
              rw [SimpleGraph.mem_neighborFinset]
              have h := Walk.adj_getVert_succ (pathH i) (i := m) (by omega)
              rw [hm_eq] at h
              exact h
            have hcard2 := Finset.one_lt_card.mpr ⟨_, hmem1, _, hmem2, hne_nb⟩
            rw [SimpleGraph.card_neighborFinset_eq_degree, h1] at hcard2
            omega
          · exact h2
        have hsub : ({(pathH i).getVert (m - 1), (pathH i).getVert (m + 1)} : Finset V) ⊆
            H.neighborFinset w := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [SimpleGraph.mem_neighborFinset]
          rcases hx with rfl | rfl
          · have h := Walk.adj_getVert_succ (pathH i) (i := m - 1) (by omega)
            rw [show m - 1 + 1 = m by omega, hm_eq] at h
            exact h.symm
          · have h := Walk.adj_getVert_succ (pathH i) (i := m) (by omega)
            rw [hm_eq] at h
            exact h
        have heq_nb : ({(pathH i).getVert (m - 1), (pathH i).getVert (m + 1)} : Finset V) =
            H.neighborFinset w :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne_nb, hdeg2])
        have hmemu : u ∈ ({(pathH i).getVert (m - 1), (pathH i).getVert (m + 1)} : Finset V) := by
          rw [heq_nb, SimpleGraph.mem_neighborFinset]; exact huw.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmemu
        rcases hmemu with rfl | rfl
        · exact hu i (Walk.getVert_mem_support (pathH i) (m - 1))
        · exact hu i (Walk.getVert_mem_support (pathH i) (m + 1))
  have hcovers : ∀ v : V, ∃ i : Fin k, v ∈ (pathH i).support := by
    intro v₀
    by_contra hnot
    push Not at hnot
    have hv₀S : v₀ ∈ S := hnot
    let N := Fintype.card V - k
    let Sfin : Finset V := Finset.univ.filter fun v ↦ v ∈ S
    have hSfin_lt_N : Sfin.card < N := by
      let Tfin : Finset V :=
        (Finset.univ.image inst.src) ∪ (Finset.univ.image inst.snk)
      have hdisj_ST : Disjoint Sfin Tfin := by
        rw [Finset.disjoint_left]
        intro u huS huT
        have huS' : u ∈ S := (Finset.mem_filter.mp huS).2
        simp only [Tfin, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at huT
        exact hS_nonterm u huS' ((inst.isTerminal_iff u).mpr huT)
      have hdisj_src_snk : Disjoint (Finset.univ.image inst.src) (Finset.univ.image inst.snk) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu1
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hu2
        exact inst.src_ne_snk i j hj.symm
      have hTcard : Tfin.card = 2 * k := by
        rw [Finset.card_union_of_disjoint hdisj_src_snk,
          Finset.card_image_of_injective _ inst.src_injective,
          Finset.card_image_of_injective _ inst.snk_injective, Finset.card_fin]
        omega
      have hle := Finset.card_le_univ (Sfin ∪ Tfin)
      rw [Finset.card_union_of_disjoint hdisj_ST, hTcard] at hle
      have hk1 := inst.hk
      omega
    have hSfin_ge3 : 3 ≤ Sfin.card := by
      have hsub : insert v₀ (H.neighborFinset v₀) ⊆ Sfin := by
        intro u hu
        simp only [Sfin, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Finset.mem_insert.mp hu with rfl | hnb
        · exact hv₀S
        · exact hS_closed v₀ hv₀S u ((SimpleGraph.mem_neighborFinset H v₀ u).mp hnb)
      have hnot_self : v₀ ∉ H.neighborFinset v₀ := by
        rw [SimpleGraph.mem_neighborFinset]
        exact H.loopless.irrefl v₀
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot_self, SimpleGraph.card_neighborFinset_eq_degree,
        hS_deg v₀ hv₀S] at hle
      exact hle
    have hN3 : 3 ≤ N := by omega
    have hstack_code : ∀ e : G.edgeSet, ∃ a : Option (Fin N), D.type2 e = encodeFin N a :=
      fun e ↦ (isValidEncoding_iff (D.type2 e)).mp (hglob_val e)
    have hS_nonzero : ∀ (e : Sym2 V) (heH : e ∈ H.edgeSet),
        (∀ x ∈ e, x ∈ S) → ∃ x : Fin N, D.type2 ⟨e, hH_edge heH⟩ = encodeFin N (some x) := by
      intro e heH heS
      induction e using Sym2.ind with | _ u w =>
      have huS : u ∈ S := heS u (by simp)
      have huwH : H.Adj u w := heH
      have hcard_nb : (H.neighborFinset u).card = 2 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hS_deg u huS]
      have hw_mem : w ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset H u w).mpr huwH
      have hpos : 0 < ((H.neighborFinset u).erase w).card := by
        rw [Finset.card_erase_of_mem hw_mem, hcard_nb]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz
      have hne_wz : z ≠ w := hz.1
      have huzH : H.Adj u z := hz.2
      let e₁ : G.incidenceSet u := ⟨s(u, w), huwH.1, by simp⟩
      let e₂ : G.incidenceSet u := ⟨s(u, z), huzH.1, by simp⟩
      have he₁₂ : e₁ ≠ e₂ := by
        intro h
        have hsym : s(u, w) = s(u, z) := congrArg Subtype.val h
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨_, h⟩ | ⟨h, _⟩
        · exact hne_wz h.symm
        · exact huzH.1.ne h
      have ht1 : D.type1 ⟨e₁.1, e₁.2.1⟩ (vColor u) = .heart := by
        rw [(hH_adj_color huwH).1, encodeFin_some_self]
      have ht2 : D.type1 ⟨e₂.1, e₂.2.1⟩ (vColor u) = .heart := by
        rw [(hH_adj_color huzH).1, encodeFin_some_self]
      have hpass := (dpcNonTerminalType2Accepts_iff G D u).mp
        (hnonterm u (hS_nonterm u huS)).2 (vColor u) e₁ e₂ he₁₂ ht1 ht2
      obtain ⟨a₁, ha₁⟩ := hstack_code ⟨e₁.1, e₁.2.1⟩
      obtain ⟨a₂, ha₂⟩ := hstack_code ⟨e₂.1, e₂.2.1⟩
      rw [ha₁, ha₂, adjacentCheckPasses_encodeFin_iff] at hpass
      rcases hpass with ⟨x, _, rfl, _, _⟩
      exact ⟨x, ha₁⟩
    let lbl : Sym2 V → Fin N := fun e ↦
      if h : e ∈ H.edgeSet ∧ ∀ x ∈ e, x ∈ S then
        Classical.choose (hS_nonzero e h.1 h.2)
      else
        ⟨0, by omega⟩
    have hlbl_spec : ∀ (e : Sym2 V) (heH : e ∈ H.edgeSet) (heS : ∀ x ∈ e, x ∈ S),
        D.type2 ⟨e, hH_edge heH⟩ = encodeFin N (some (lbl e)) := by
      intro e heH heS
      dsimp only [lbl]
      split_ifs with h
      · exact Classical.choose_spec (hS_nonzero e h.1 h.2)
      · exact (h ⟨heH, heS⟩).elim
    have hlbl_inj : ∀ e₁ e₂ : Sym2 V, e₁ ∈ H.edgeSet → e₂ ∈ H.edgeSet →
        (∀ x ∈ e₁, x ∈ S) → (∀ x ∈ e₂, x ∈ S) → lbl e₁ = lbl e₂ → e₁ = e₂ := by
      intro e₁ e₂ h1 h2 hS1 hS2 heq
      let r : Fin N := lbl e₁
      have hs1 : D.type2 ⟨e₁, hH_edge h1⟩ = encodeFin N (some r) := hlbl_spec e₁ h1 hS1
      have hs2 : D.type2 ⟨e₂, hH_edge h2⟩ = encodeFin N (some r) := by
        rw [hlbl_spec e₂ h2 hS2, ← heq]
      have hcnt :
          (Finset.univ.filter fun e : G.edgeSet ↦ D.type2 e = encodeFin N (some r)).card = 1 :=
        hglob_cnt r
      have hm1 : (⟨e₁, hH_edge h1⟩ : G.edgeSet) ∈
          Finset.univ.filter fun e : G.edgeSet ↦ D.type2 e = encodeFin N (some r) := by
        simp [hs1]
      have hm2 : (⟨e₂, hH_edge h2⟩ : G.edgeSet) ∈
          Finset.univ.filter fun e : G.edgeSet ↦ D.type2 e = encodeFin N (some r) := by
        simp [hs2]
      by_contra hne
      have hne' : (⟨e₁, hH_edge h1⟩ : G.edgeSet) ≠ ⟨e₂, hH_edge h2⟩ :=
        fun h ↦ hne (congrArg Subtype.val h)
      have hlt := Finset.one_lt_card.mpr ⟨_, hm1, _, hm2, hne'⟩
      omega
    have hlbl_adj : ∀ u ∈ S, ∀ v w : V, H.Adj u v → H.Adj u w → v ≠ w →
        lbl s(u, v) = shiftDownPerm N (lbl s(u, w)) ∨
          lbl s(u, v) = shiftUpPerm N (lbl s(u, w)) := by
      intro u hu v w huv huw hvw
      have hSv : ∀ x ∈ (s(u, v) : Sym2 V), x ∈ S := by
        intro x hx; rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact hu
        · exact hS_closed u hu x huv
      have hSw : ∀ x ∈ (s(u, w) : Sym2 V), x ∈ S := by
        intro x hx; rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact hu
        · exact hS_closed u hu x huw
      let e₁ : G.incidenceSet u := ⟨s(u, v), huv.1, by simp⟩
      let e₂ : G.incidenceSet u := ⟨s(u, w), huw.1, by simp⟩
      have he₁₂ : e₁ ≠ e₂ := by
        intro h
        have hsym : s(u, v) = s(u, w) := congrArg Subtype.val h
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨_, h⟩ | ⟨h, _⟩
        · exact hvw h
        · exact huw.1.ne h
      have ht1 : D.type1 ⟨e₁.1, e₁.2.1⟩ (vColor u) = .heart := by
        rw [(hH_adj_color huv).1, encodeFin_some_self]
      have ht2 : D.type1 ⟨e₂.1, e₂.2.1⟩ (vColor u) = .heart := by
        rw [(hH_adj_color huw).1, encodeFin_some_self]
      have hpass := (dpcNonTerminalType2Accepts_iff G D u).mp
        (hnonterm u (hS_nonterm u hu)).2 (vColor u) e₁ e₂ he₁₂ ht1 ht2
      have hs1 : D.type2 ⟨e₁.1, e₁.2.1⟩ = encodeFin N (some (lbl s(u, v))) :=
        hlbl_spec s(u, v) huv hSv
      have hs2 : D.type2 ⟨e₂.1, e₂.2.1⟩ = encodeFin N (some (lbl s(u, w))) :=
        hlbl_spec s(u, w) huw hSw
      rw [hs1, hs2, adjacentCheckPasses_encodeFin_iff] at hpass
      rcases hpass with ⟨x, y, hx, hy, hstep⟩
      have hx' : x = lbl s(u, v) := (Option.some.inj hx).symm
      have hy' : y = lbl s(u, w) := (Option.some.inj hy).symm
      subst hx'; subst hy'
      exact hstep
    obtain ⟨pCyc, hpCyc_cyc, hpCyc_len, hpCyc_S⟩ :=
      cyclicLabeling_walk_spec H S hS_closed hS_deg hN3 lbl hlbl_inj hlbl_adj v₀ hv₀S
    have hne_cyc : ¬ pCyc.Nil := by
      rw [← Walk.length_eq_zero_iff, hpCyc_len]; omega
    have hsub : pCyc.tail.support.toFinset ⊆ Sfin := by
      intro u hu
      simp only [Sfin, Finset.mem_filter, Finset.mem_univ, true_and]
      apply hpCyc_S u
      rw [← Walk.cons_support_tail hne_cyc]
      exact List.mem_cons_of_mem _ (List.mem_toFinset.mp hu)
    have hle := Finset.card_le_card hsub
    have htail_nodup : pCyc.tail.support.Nodup := hpCyc_cyc.isPath_tail.support_nodup
    have htail_len : pCyc.tail.support.length = N := by
      rw [Walk.length_support]
      have := Walk.length_tail_add_one hne_cyc
      omega
    rw [List.toFinset_card_of_nodup htail_nodup, htail_len] at hle
    omega
  -- Assemble the `UnpairedDPC G inst` by lifting each `pathH i` along `H ≤ G`.
  let sol : UnpairedDPC G inst :=
    { perm := perm
      path := fun i ↦ (pathH i).mapLe hH_le
      isPath := fun i ↦ (hpathH_isPath i).mapLe hH_le
      pairwiseDisjoint := fun i j hij ↦ by
        simpa only [Walk.support_mapLe_eq_support] using hdisjH hij
      covers := fun v ↦ by
        obtain ⟨i, hi⟩ := hcovers v
        exact ⟨i, by simpa only [Walk.support_mapLe_eq_support] using hi⟩ }
  refine ⟨sol, fun i e he ↦ ?_⟩
  have heH : e ∈ (pathH i).edges := by
    simpa [sol, Walk.edges_mapLe_eq_edges] using he
  have hcol := (hwalk_color (pathH i)).2.2 e heH (Walk.edges_subset_edgeSet (sol.path i) he)
  rwa [hvColor_src i] at hcol

/-- **Perfect Soundness (Unpaired Many-to-Many `k`-DPC, Section 4, `main.tex:354`)**:
If any card deployment `D` is accepted by the unpaired verifier, then the graph admits an
unpaired `k`-disjoint covering path solution. -/
theorem unpairedDPC_perfect_soundness {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (inst : TerminalPairs G k) (D : DPCDeployment G k)
    (hacc : unpairedDPCAccepts G inst D) :
    Nonempty (UnpairedDPC G inst) :=
  let ⟨sol, _⟩ := unpairedDPC_soundness_core G inst D hacc
  ⟨sol⟩

/-- Contrapositive form of unpaired soundness: if no unpaired `k`-disjoint path cover exists,
every deployment is rejected. -/
theorem unpairedDPC_perfect_soundness_reject {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (inst : TerminalPairs G k) (hno : IsEmpty (UnpairedDPC G inst))
    (D : DPCDeployment G k) : ¬ unpairedDPCAccepts G inst D :=
  fun hacc ↦ hno.false (unpairedDPC_perfect_soundness G inst D hacc).some

/-- **Perfect Soundness (Paired Many-to-Many `k`-DPC, Section 4, `main.tex:354`)**:
If any card deployment `D` is accepted by the paired verifier, then the graph admits a paired
`k`-disjoint covering path solution. -/
theorem pairedDPC_perfect_soundness {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (inst : TerminalPairs G k) (D : DPCDeployment G k)
    (hacc : pairedDPCAccepts G inst D) :
    Nonempty (PairedDPC G inst) := by
  obtain ⟨sol, hcol⟩ := unpairedDPC_soundness_core G inst D hacc.toUnpaired
  rw [pairedDPCAccepts_iff] at hacc
  have hperm_id : ∀ i : Fin k, sol.perm i = i := by
    intro i
    have hpos := sol.path_length_pos i
    let L := (sol.path i).length
    let e_last : Sym2 V := (sol.path i).edges[L - 1]'(by rw [Walk.length_edges]; omega)
    have he_mem : e_last ∈ (sol.path i).edges := List.getElem_mem _
    have he_edge : e_last ∈ G.edgeSet := Walk.edges_subset_edgeSet (sol.path i) he_mem
    have he_inc : inst.snk (sol.perm i) ∈ e_last := by
      have hget := walk_edges_getElem_sound (sol.path i) (L - 1) (by omega)
      change inst.snk (sol.perm i) ∈ (sol.path i).edges[L - 1]'(by rw [Walk.length_edges]; omega)
      rw [hget, show L - 1 + 1 = (sol.path i).length by omega, Walk.getVert_length]
      simp
    have hst : D.type1 ⟨e_last, he_edge⟩ = encodeFin k (some i) := hcol i e_last he_mem
    by_contra hne
    have hsp := ((dpcTerminalFixedAccepts_iff G D _ _).mp (hacc.2.1 (sol.perm i))).2 i
      (Ne.symm hne) ⟨e_last, he_edge, he_inc⟩
    have hht : D.type1 ⟨e_last, he_edge⟩ i = .heart := by rw [hst, encodeFin_some_self]
    rw [hsp] at hht
    cases hht
  refine ⟨⟨fun i ↦ (sol.path i).copy rfl (congrArg inst.snk (hperm_id i)),
    fun i ↦ by simpa using sol.isPath i,
    fun i j hij ↦ by simpa using sol.pairwiseDisjoint hij,
    fun v ↦ ?_⟩⟩
  obtain ⟨i, hi⟩ := sol.covers v
  exact ⟨i, by simpa using hi⟩

/-- Contrapositive form of paired soundness: if no paired `k`-disjoint path cover exists, every
deployment is rejected. -/
theorem pairedDPC_perfect_soundness_reject {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (inst : TerminalPairs G k) (hno : IsEmpty (PairedDPC G inst))
    (D : DPCDeployment G k) : ¬ pairedDPCAccepts G inst D :=
  fun hacc ↦ hno.false (pairedDPC_perfect_soundness G inst D hacc).some

end Papers.arxiv_2202_04113
