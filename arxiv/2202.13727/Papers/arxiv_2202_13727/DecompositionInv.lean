module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eiichiro Sato, "Improved Combinatorial
   Approximation Algorithms for MAX CUT in Sparse Graphs", arXiv:2202.13727,
   https://arxiv.org/abs/2202.13727. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13727.DecompositionCore
public import Papers.arxiv_2202_13727.GraphStructure
import Mathlib.Tactic.Linarith

/-!
# Structural Loop Invariants for Lemma 1 (`buildTBD`)

This module establishes the DFS-subtree graph-theoretic lemmas and bottom-up loop invariant
`TBDInv` preserved by `peelIOCChildren` and `processTBDVertex`.

## Main definitions

* `survSub`: surviving DFS subtree rooted at a vertex under a removal vector.
* `CompValidAt` and `TBDInv`: structural invariant maintained during the bottom-up `preorder` pass.

## Main results

* `connected_induce_survSub`, `isAcyclic_induce_of_tree_edges`, and `compValidAt_cons_succ`.
* `processTBDVertex_preserves_tbdInv`: proves that processing one vertex advances `TBDInv`.
-/

public section

namespace Papers.arxiv_2202_13727

open Cslib.Algorithms.Lean

/-- Surviving DFS subtree rooted at `v` under a removal vector `rem`. -/
def survSub {n : ℕ} (st : DFSState n) (rem : Vector Bool n) (v : Fin n) : Set (Fin n) :=
  {x : Fin n | IsAnc st.parent v x ∧ rem[x] = false}

/-- Membership characterization for `survSub`. -/
theorem mem_survSub {n : ℕ} {st : DFSState n} {rem : Vector Bool n} {v x : Fin n} :
    x ∈ survSub st rem v ↔ IsAnc st.parent v x ∧ rem[x] = false :=
  Iff.rfl

private theorem vec_get_set_eq {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) (x : α) :
    (v.set i x)[i] = x := by
  change (v.set i.val x)[i.val] = x
  simp

private theorem vec_get_set_ne {α : Type*} {n : ℕ} (v : Vector α n) {i j : Fin n} (h : j ≠ i)
    (x : α) :
    (v.set i x)[j] = v[j] := by
  change (v.set i.val x)[j.val] = v[j.val]
  have hne : i.val ≠ j.val := fun heq => h (Fin.ext heq.symm)
  simp [hne]

/-- Two vertices in disjoint child subtrees of the same parent are incomparable in `IsAnc`. -/
private theorem not_isAnc_between_distinct_children {n : ℕ} {G : SimpleGraph (Fin n)}
    {A : AdjList G} {st : DFSState n} (hinv : DFSInv G A st [])
    (hall : ∀ v : Fin n, st.visited[v] = true)
    {r c₁ c₂ u₁ u₂ : Fin n}
    (hc1 : c₁ ∈ st.children[r]) (hc2 : c₂ ∈ st.children[r]) (hne : c₁ ≠ c₂)
    (hu1 : IsAnc st.parent c₁ u₁) (hu2 : IsAnc st.parent c₂ u₂) :
    ¬ IsAnc st.parent u₁ u₂ := by
  intro h12
  have hstep : ∀ v : Fin n, v ≠ st.parent[v] → st.depth[v] = st.depth[st.parent[v]] + 1 :=
    fun v h => (hinv.parent_props v (hall v) h).2.2.1
  have hd1 := (hinv.parent_props c₁ (hall c₁) ((hinv.mem_children_iff r c₁).mp hc1).2.1).2.2.1
  have hd2 := (hinv.parent_props c₂ (hall c₂) ((hinv.mem_children_iff r c₂).mp hc2).2.1).2.2.1
  have hp1 := ((hinv.mem_children_iff r c₁).mp hc1).2.2
  have hp2 := ((hinv.mem_children_iff r c₂).mp hc2).2.2
  simp only [hp1] at hd1
  simp only [hp2] at hd2
  exact hne (IsAnc.eq_of_depth_eq hstep (hu1.trans h12) hu2 (by omega))

/-- Every strict descendant of `r` lies in the subtree of some child `c ∈ st.children[r]`. -/
private theorem exists_child_isAnc_of_strict_desc {n : ℕ} {G : SimpleGraph (Fin n)}
    {A : AdjList G} {st : DFSState n} (hinv : DFSInv G A st [])
    (hall : ∀ v : Fin n, st.visited[v] = true) {r u : Fin n}
    (hanc : IsAnc st.parent r u) (hne : u ≠ r) :
    ∃ c ∈ st.children[r], IsAnc st.parent c u := by
  have hstep : ∀ v : Fin n, v ≠ st.parent[v] → st.depth[v] = st.depth[st.parent[v]] + 1 :=
    fun v h => (hinv.parent_props v (hall v) h).2.2.1
  have hgen : ∀ (d : ℕ) (x : Fin n),
      IsAnc st.parent r x → x ≠ r → st.depth[x] - st.depth[r] = d →
      ∃ c ∈ st.children[r], IsAnc st.parent c x := by
    intro d
    induction d with
    | zero =>
      intro x hx hne' hd0
      have hlt := hx.depth_lt_of_ne hstep hne'.symm
      omega
    | succ d ih =>
      intro x hx hne' hd
      obtain ⟨hnp, hx'⟩ := hx.to_parent_of_ne hne'.symm
      have hdx := hstep x hnp
      by_cases hpr : st.parent[x] = r
      · exact ⟨x, (hinv.mem_children_iff r x).mpr ⟨hall x, hnp, hpr⟩, IsAnc.refl _ _⟩
      · have hlt := hx'.depth_lt_of_ne hstep (Ne.symm hpr)
        obtain ⟨c, hc, hcx⟩ := ih st.parent[x] hx' hpr (by omega)
        exact ⟨c, hc, hcx.trans (IsAnc.of_parent hnp)⟩
  exact hgen (st.depth[u] - st.depth[r]) u hanc hne rfl

/-- Tree path inside `G.induce S` from descendant `u` up to ancestor `a` when all vertices on the
tree path lie in `S`. -/
private theorem induce_tree_path {n : ℕ} {G : SimpleGraph (Fin n)} {A : AdjList G}
    {st : DFSState n} (hinv : DFSInv G A st []) (hall : ∀ v : Fin n, st.visited[v] = true)
    {S : Set (Fin n)} :
    ∀ (k : ℕ) (u a : Fin n) (hu : u ∈ S) (ha : a ∈ S),
      IsAnc st.parent a u →
      st.depth[u] = st.depth[a] + k →
      (∀ x : Fin n, IsAnc st.parent a x → IsAnc st.parent x u → x ∈ S) →
      ∃ p : (G.induce S).Walk ⟨u, hu⟩ ⟨a, ha⟩,
        p.IsPath ∧ p.length = k ∧
        (∀ w ∈ p.support, st.depth[w.val] ≤ st.depth[u]) ∧
        (∀ e ∈ p.edges, ∃ x y : Fin n, e.map Subtype.val = s(x, y) ∧
          st.depth[x] = st.depth[y] + 1) := by
  have hstep : ∀ v : Fin n, v ≠ st.parent[v] → st.depth[v] = st.depth[st.parent[v]] + 1 :=
    fun v h => (hinv.parent_props v (hall v) h).2.2.1
  intro k
  induction k with
  | zero =>
    intro u a hu ha hanc hdep _
    have heq : a = u := IsAnc.eq_of_depth_eq hstep hanc (IsAnc.refl _ _) (by omega)
    subst heq
    refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl,
      fun w hw => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
        subst hw; exact le_rfl,
      by simp⟩
  | succ k ih =>
    intro u a hu ha hanc hdep hpath
    have hne : a ≠ u := fun h => by simp only [h] at hdep; omega
    obtain ⟨hnp, hanc'⟩ := hanc.to_parent_of_ne hne
    obtain ⟨_, hadj, hdu, _⟩ := hinv.parent_props u (hall u) hnp
    have hpS : st.parent[u] ∈ S := hpath st.parent[u] hanc' (IsAnc.of_parent hnp)
    obtain ⟨p', hp'_path, hp'_len, hp'_supp, hp'_edges⟩ :=
      ih st.parent[u] a hpS ha hanc' (by omega)
        (fun x hax hxp => hpath x hax (hxp.trans (IsAnc.of_parent hnp)))
    have hu_not : (⟨u, hu⟩ : S) ∉ p'.support := fun hmem => by
      have := hp'_supp ⟨u, hu⟩ hmem
      dsimp only at this
      omega
    have hadj' : (G.induce S).Adj ⟨u, hu⟩ ⟨st.parent[u], hpS⟩ := hadj
    refine ⟨SimpleGraph.Walk.cons hadj' p',
      SimpleGraph.Walk.IsPath.cons hp'_path hu_not,
      by simp [hp'_len],
      fun w hw => ?_,
      fun e he => ?_⟩
    · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact le_rfl
      · have := hp'_supp w hw'; omega
    · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exact ⟨u, st.parent[u], rfl, hdu⟩
      · exact hp'_edges e he'

/-- Under downward-closed `rem`, every unremoved `v` induces a connected subgraph on
`survSub st rem v`. -/
theorem connected_induce_survSub {n : ℕ} {G : SimpleGraph (Fin n)} {A : AdjList G}
    {st : DFSState n} (hinv : DFSInv G A st []) (hall : ∀ v : Fin n, st.visited[v] = true)
    {rem : Vector Bool n} (hdc : DownwardClosed st.parent rem) {v : Fin n}
    (hv : rem[v] = false) :
    (G.induce (survSub st rem v)).Connected := by
  have hstep : ∀ w : Fin n, w ≠ st.parent[w] → st.depth[w] = st.depth[st.parent[w]] + 1 :=
    fun w h => (hinv.parent_props w (hall w) h).2.2.1
  have hv_mem : v ∈ survSub st rem v := ⟨IsAnc.refl _ _, hv⟩
  have hne : Nonempty (survSub st rem v) := ⟨⟨v, hv_mem⟩⟩
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
  have hreach_v : ∀ x (hx : x ∈ survSub st rem v),
      (G.induce (survSub st rem v)).Reachable ⟨x, hx⟩ ⟨v, hv_mem⟩ := by
    intro x hx
    have hle := hx.1.depth_le hstep
    obtain ⟨p, _, _, _, _⟩ := induce_tree_path hinv hall (st.depth[x] - st.depth[v]) x v hx hv_mem
      hx.1 (by omega) (fun z hvz hzx => ⟨hvz, by
        cases hrz : rem[z] with
        | false => rfl
        | true => have := hdc.apply hzx hrz; rw [hx.2] at this; cases this⟩)
    exact ⟨p⟩
  exact (hreach_v a ha).trans (hreach_v b hb).symm

/-- An induced subgraph whose every edge is a DFS tree edge is acyclic. -/
theorem isAcyclic_induce_of_tree_edges {n : ℕ} {G : SimpleGraph (Fin n)} {A : AdjList G}
    {st : DFSState n} (hinv : DFSInv G A st []) (hall : ∀ v : Fin n, st.visited[v] = true)
    {S : Set (Fin n)}
    (htree : ∀ a b : Fin n, a ∈ S → b ∈ S → G.Adj a b → a = st.parent[b] ∨ b = st.parent[a]) :
    (G.induce S).IsAcyclic := by
  classical
  have hstep : ∀ w : Fin n, w ≠ st.parent[w] → st.depth[w] = st.depth[st.parent[w]] + 1 :=
    fun w h => (hinv.parent_props w (hall w) h).2.2.1
  intro u C hC
  obtain ⟨x, hx_mem, hx_max⟩ := Finset.exists_max_image C.support.toFinset
    (fun z : S => st.depth[z.val]) ⟨u, List.mem_toFinset.mpr C.start_mem_support⟩
  have hx_supp : x ∈ C.support := List.mem_toFinset.mp hx_mem
  let C' := C.rotate x hx_supp
  have hC'_cyc : C'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hx_supp).mpr hC
  have hC'_len : 3 ≤ C'.length := hC'_cyc.three_le_length
  cases hC'eq : C' with
  | nil => simp [hC'eq] at hC'_len
  | @cons _ y₁ _ h₁ q =>
    have hq_len : 2 ≤ q.length := by
      have := congrArg SimpleGraph.Walk.length hC'eq
      simp only [SimpleGraph.Walk.length_cons] at this
      omega
    cases hqrev : q.reverse with
    | nil =>
      have := congrArg SimpleGraph.Walk.length hqrev
      simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at this
      omega
    | @cons _ y₂ _ h₂ q' =>
      have hy1_supp : y₁ ∈ C.support := by
        rw [← SimpleGraph.Walk.mem_support_rotate_iff C x hx_supp]
        change y₁ ∈ C'.support
        rw [hC'eq]
        exact List.mem_cons_of_mem _ q.start_mem_support
      have hy2_supp : y₂ ∈ C.support := by
        rw [← SimpleGraph.Walk.mem_support_rotate_iff C x hx_supp]
        change y₂ ∈ C'.support
        rw [hC'eq]
        apply List.mem_cons_of_mem
        have : y₂ ∈ q.reverse.support := by
          rw [hqrev]
          exact List.mem_cons_of_mem _ q'.start_mem_support
        simpa [SimpleGraph.Walk.support_reverse] using this
      have hmax1 : st.depth[y₁.val] ≤ st.depth[x.val] := hx_max y₁ (List.mem_toFinset.mpr hy1_supp)
      have hmax2 : st.depth[y₂.val] ≤ st.depth[x.val] := hx_max y₂ (List.mem_toFinset.mpr hy2_supp)
      have hp1 : y₁.val = st.parent[x.val] := by
        rcases htree x.val y₁.val x.2 y₁.2 h₁ with hxp | hyp
        · exfalso
          have hne : y₁.val ≠ st.parent[y₁.val] := hxp ▸ (G.ne_of_adj h₁).symm
          have hd := hstep y₁.val hne
          simp only [← hxp] at hd
          omega
        · exact hyp
      have hp2 : y₂.val = st.parent[x.val] := by
        rcases htree x.val y₂.val x.2 y₂.2 h₂ with hxp | hyp
        · exfalso
          have hne : y₂.val ≠ st.parent[y₂.val] := hxp ▸ (G.ne_of_adj h₂).symm
          have hd := hstep y₂.val hne
          simp only [← hxp] at hd
          omega
        · exact hyp
      have hy12 : y₁ = y₂ := Subtype.ext (hp1.trans hp2.symm)
      have hnd : C'.edges.Nodup := hC'_cyc.isTrail.edges_nodup
      rw [hC'eq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      have hmem_q : s(x, y₂) ∈ q.edges := by
        have : s(x, y₂) ∈ q.reverse.edges := by
          rw [hqrev, SimpleGraph.Walk.edges_cons]
          exact List.mem_cons_self
        simpa [SimpleGraph.Walk.edges_reverse] using this
      exact hnd.1 (hy12 ▸ hmem_q)

/-- An induced subgraph whose every edge connects opposite DFS depth parities is bipartite. -/
private theorem isBipartite_induce_of_parity_edges {n : ℕ} {G : SimpleGraph (Fin n)}
    {st : DFSState n} {S : Set (Fin n)}
    (hpar : ∀ a b : Fin n, a ∈ S → b ∈ S → G.Adj a b → st.depth[a] % 2 ≠ st.depth[b] % 2) :
    (G.induce S).IsBipartite := by
  refine ⟨⟨fun x => if st.depth[x.val] % 2 = 1 then (1 : Fin 2) else 0, ?_⟩⟩
  intro x y hxy
  have hne := hpar x.val y.val x.2 y.2 hxy
  split_ifs with hx hy
  · omega
  · decide
  · decide
  · omega

/-- A non-tree back-edge `(u, a)` from a strict descendant `u` to ancestor `a` produces a cycle
of length `st.depth[u] - st.depth[a] + 1` in any induced subgraph containing `a` and the tree
path from `u` to `a`. -/
private theorem cycle_in_induce_of_backEdge {n : ℕ} {G : SimpleGraph (Fin n)} {A : AdjList G}
    {st : DFSState n} (hinv : DFSInv G A st []) (hall : ∀ v : Fin n, st.visited[v] = true)
    {S : Set (Fin n)} {u a : Fin n} (hu : u ∈ S) (ha : a ∈ S)
    (hadj : G.Adj u a) (hnp : a ≠ st.parent[u]) (hanc : IsAnc st.parent a u)
    (hpath : ∀ x : Fin n, IsAnc st.parent a x → IsAnc st.parent x u → x ∈ S) :
    ∃ p : (G.induce S).Walk ⟨a, ha⟩ ⟨a, ha⟩,
      p.IsCycle ∧ p.length = st.depth[u] - st.depth[a] + 1 := by
  have hstep : ∀ w : Fin n, w ≠ st.parent[w] → st.depth[w] = st.depth[st.parent[w]] + 1 :=
    fun w h => (hinv.parent_props w (hall w) h).2.2.1
  have hne : a ≠ u := (G.ne_of_adj hadj).symm
  obtain ⟨hnp_u, hanc_p⟩ := hanc.to_parent_of_ne hne
  have hlt_p : st.depth[a] < st.depth[st.parent[u]] :=
    hanc_p.depth_lt_of_ne hstep hnp
  have hdu := hstep u hnp_u
  set k := st.depth[u] - st.depth[a]
  have hk_ge2 : 2 ≤ k := by omega
  obtain ⟨q, hq_path, hq_len, _, hq_edges⟩ :=
    induce_tree_path hinv hall k u a hu ha hanc (by omega) hpath
  have hnot_mem : s((⟨a, ha⟩ : S), (⟨u, hu⟩ : S)) ∉ q.edges := by
    intro hmem
    obtain ⟨x, y, hmap, hdep_xy⟩ := hq_edges _ hmem
    have hmap' : s(a, u) = s(x, y) := hmap
    rw [Sym2.eq_iff] at hmap'
    rcases hmap' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hadj' : (G.induce S).Adj ⟨a, ha⟩ ⟨u, hu⟩ := hadj.symm
  let cyc : (G.induce S).Walk ⟨a, ha⟩ ⟨a, ha⟩ := SimpleGraph.Walk.cons hadj' q
  have hcyc : cyc.IsCycle :=
    ⟨⟨⟨List.nodup_cons.mpr ⟨hnot_mem, hq_path.isTrail.edges_nodup⟩⟩, by simp [cyc]⟩,
      by simpa [cyc] using hq_path.support_nodup⟩
  exact ⟨cyc, hcyc, by simp [cyc, hq_len, k]⟩

/-- Helper characterizing `maxOpt` with respect to an upper bound. -/
private theorem maxOpt_eq_some_iff {a b : Option ℕ} {d : ℕ} :
    maxOpt a b = some d →
      (a = some d ∨ b = some d) ∧
      (∀ x, a = some x → x ≤ d) ∧
      (∀ y, b = some y → y ≤ d) := by
  intro h
  cases a with
  | none =>
    rw [maxOpt_none_left] at h
    subst h
    exact ⟨Or.inr rfl, by simp, fun _ hy => by cases hy; exact le_rfl⟩
  | some x =>
    cases b with
    | none =>
      rw [maxOpt_none_right] at h
      cases h
      exact ⟨Or.inl rfl, fun _ hx => by cases hx; exact le_rfl, by simp⟩
    | some y =>
      rw [maxOpt_some_some] at h
      cases h
      refine ⟨?_, fun _ hx => by cases hx; exact le_max_left x y,
        fun _ hy => by cases hy; exact le_max_right x y⟩
      rcases le_total x y with hle | hle
      · exact Or.inr (by rw [max_eq_right hle])
      · exact Or.inl (by rw [max_eq_left hle])

private theorem maxOpt_ge_left {a b : Option ℕ} {x : ℕ} (ha : a = some x) :
    ∃ d, maxOpt a b = some d ∧ x ≤ d := by
  subst ha
  cases b with
  | none => exact ⟨x, maxOpt_none_right _, le_rfl⟩
  | some y => exact ⟨max x y, maxOpt_some_some _ _, le_max_left x y⟩

private theorem maxOpt_ge_right {a b : Option ℕ} {y : ℕ} (hb : b = some y) :
    ∃ d, maxOpt a b = some d ∧ y ≤ d := by
  subst hb
  cases a with
  | none => exact ⟨y, maxOpt_none_left _, le_rfl⟩
  | some x => exact ⟨max x y, maxOpt_some_some _ _, le_max_right x y⟩

/-- Predicate describing a valid emitted component at reverse-index `idx` in `compsRev`. -/
def CompValidAt {n : ℕ} (G : SimpleGraph (Fin n)) (r₀ : Fin n)
    (compsRev : List (TBDComp n)) (idx : ℕ) (hidx : idx < compsRev.length) : Prop :=
  let c := compsRev[idx]'hidx
  if c.isIOC then
    (G.induce (c.verts.toFinset : Set (Fin n))).IsTree ∧
    ∃ r : Fin n, c.iocRoot = some r ∧
      (∀ k, idx ≤ k → ∀ hk : k < compsRev.length, r ∉ (compsRev[k]'hk).verts) ∧
      HasOddCycle (G.induce (insert r (c.verts.toFinset : Set (Fin n)))) ∧
      ∃ u ∈ c.verts, G.Adj u r
  else
    IsCBGraph (G.induce (c.verts.toFinset : Set (Fin n))) ∧
    (r₀ ∈ c.verts ∨
      ∃ u ∈ c.verts, ∃ w : Fin n, G.Adj u w ∧
        ∀ k, idx ≤ k → ∀ hk : k < compsRev.length, w ∉ (compsRev[k]'hk).verts)

/-- Characterization of `CompValidAt`. -/
theorem compValidAt_iff {n : ℕ} {G : SimpleGraph (Fin n)} {r₀ : Fin n}
    {compsRev : List (TBDComp n)} {idx : ℕ} {hidx : idx < compsRev.length} :
    CompValidAt G r₀ compsRev idx hidx ↔
      let c := compsRev[idx]'hidx
      if c.isIOC then
        (G.induce (c.verts.toFinset : Set (Fin n))).IsTree ∧
        ∃ r : Fin n, c.iocRoot = some r ∧
          (∀ k, idx ≤ k → ∀ hk : k < compsRev.length, r ∉ (compsRev[k]'hk).verts) ∧
          HasOddCycle (G.induce (insert r (c.verts.toFinset : Set (Fin n)))) ∧
          ∃ u ∈ c.verts, G.Adj u r
      else
        IsCBGraph (G.induce (c.verts.toFinset : Set (Fin n))) ∧
        (r₀ ∈ c.verts ∨
          ∃ u ∈ c.verts, ∃ w : Fin n, G.Adj u w ∧
            ∀ k, idx ≤ k → ∀ hk : k < compsRev.length, w ∉ (compsRev[k]'hk).verts) :=
  Iff.rfl

/-- Full structural loop invariant maintained during the bottom-up `preorder` pass of `buildTBD`. -/
structure TBDInv {n : ℕ} (G : SimpleGraph (Fin n)) (A : AdjList G)
    (st : DFSState n) (r₀ : Fin n) (todo : List (Fin n)) (s : TBDState n) : Prop where
  /-- Removed vertices are downward-closed in the DFS tree. -/
  dc : DownwardClosed st.parent s.removed
  /-- Every unprocessed vertex in `todo` is still unremoved. -/
  todo_unrem : ∀ u ∈ todo, s.removed[u] = false
  /-- Every emitted component has a duplicate-free, nonempty vertex list. -/
  comps_nodup : ∀ c ∈ s.compsRev, c.verts.Nodup ∧ c.verts ≠ []
  /-- Distinct emitted components have disjoint vertex sets. -/
  comps_disj : s.compsRev.Pairwise fun c₁ c₂ => Disjoint c₁.verts.toFinset c₂.verts.toFinset
  /-- Removed vertices are precisely those belonging to emitted components. -/
  comps_cover_rem : ∀ v : Fin n, s.removed[v] = true ↔ ∃ c ∈ s.compsRev, v ∈ c.verts
  /-- Every emitted component satisfies `CompValidAt`. -/
  comps_valid : ∀ (idx : ℕ) (hidx : idx < s.compsRev.length), CompValidAt G r₀ s.compsRev idx hidx
  /-- Every surviving processed subtree induces only DFS tree edges. -/
  done_tree_edges : ∀ v : Fin n, v ∉ todo → s.removed[v] = false →
    ∀ a b : Fin n, a ∈ survSub st s.removed v → b ∈ survSub st s.removed v →
      G.Adj a b → a = st.parent[b] ∨ b = st.parent[a]
  /-- Soundness of `maxOdd` on surviving processed vertices. -/
  maxOdd_sound : ∀ v : Fin n, v ∉ todo → s.removed[v] = false → ∀ d : ℕ,
    s.maxOdd[v] = some d →
    d < st.depth[v] ∧
    ∃ u ∈ survSub st s.removed v, ∃ a : Fin n,
      G.Adj u a ∧ a ≠ st.parent[u] ∧ st.depth[a] = d ∧ st.depth[u] % 2 = st.depth[a] % 2
  /-- Completeness of `maxOdd` on surviving processed vertices. -/
  maxOdd_complete : ∀ v : Fin n, v ∉ todo → s.removed[v] = false →
    ∀ u ∈ survSub st s.removed v, ∀ a : Fin n,
      G.Adj u a → a ≠ st.parent[u] → st.depth[a] < st.depth[v] →
      st.depth[u] % 2 = st.depth[a] % 2 →
      ∃ d : ℕ, s.maxOdd[v] = some d ∧ st.depth[a] ≤ d
  /-- Soundness of `maxEven` on surviving processed vertices. -/
  maxEven_sound : ∀ v : Fin n, v ∉ todo → s.removed[v] = false → ∀ d : ℕ,
    s.maxEven[v] = some d →
    d < st.depth[v] ∧
    ∃ u ∈ survSub st s.removed v, ∃ a : Fin n,
      G.Adj u a ∧ a ≠ st.parent[u] ∧ st.depth[a] = d ∧ st.depth[u] % 2 ≠ st.depth[a] % 2
  /-- Completeness of `maxEven` on surviving processed vertices. -/
  maxEven_complete : ∀ v : Fin n, v ∉ todo → s.removed[v] = false →
    ∀ u ∈ survSub st s.removed v, ∀ a : Fin n,
      G.Adj u a → a ≠ st.parent[u] → st.depth[a] < st.depth[v] →
      st.depth[u] % 2 ≠ st.depth[a] % 2 →
      ∃ d : ℕ, s.maxEven[v] = some d ∧ st.depth[a] ≤ d

/-- Prepending a new component preserves `CompValidAt` for all previously emitted components. -/
theorem compValidAt_cons_succ {n : ℕ} {G : SimpleGraph (Fin n)} {r₀ : Fin n}
    {c_new : TBDComp n} {cs : List (TBDComp n)} {idx : ℕ} (hidx : idx < cs.length)
    (h : CompValidAt G r₀ cs idx hidx) :
    CompValidAt G r₀ (c_new :: cs) (idx + 1) (Nat.succ_lt_succ hidx) := by
  unfold CompValidAt at h ⊢
  dsimp only [List.getElem_cons_succ] at h ⊢
  split_ifs at h ⊢ with hio
  · obtain ⟨htree, r, hroot, hnot, hodd, hadj⟩ := h
    refine ⟨htree, r, hroot, fun k hk hkl => ?_, hodd, hadj⟩
    cases k with
    | zero => omega
    | succ k' =>
      simpa using hnot k' (Nat.le_of_succ_le_succ hk) (Nat.lt_of_succ_lt_succ hkl)
  · obtain ⟨hcb, hr0 | ⟨u, hu, w, hadj, hnot⟩⟩ := h
    · exact ⟨hcb, Or.inl hr0⟩
    · refine ⟨hcb, Or.inr ⟨u, hu, w, hadj, fun k hk hkl => ?_⟩⟩
      cases k with
      | zero => omega
      | succ k' =>
        simpa using hnot k' (Nat.le_of_succ_le_succ hk) (Nat.lt_of_succ_lt_succ hkl)

/-- Two ancestors of a common vertex are comparable in `IsAnc`, ordered by depth. -/
private theorem isAnc_of_common_desc {n : ℕ} {G : SimpleGraph (Fin n)} {A : AdjList G}
    {st : DFSState n} (hinv : DFSInv G A st []) (hall : ∀ w : Fin n, st.visited[w] = true)
    {a c x : Fin n} (hax : IsAnc st.parent a x) (hcx : IsAnc st.parent c x)
    (hle : st.depth[c] ≤ st.depth[a]) :
    IsAnc st.parent c a := by
  have hstep : ∀ w : Fin n, w ≠ st.parent[w] → st.depth[w] = st.depth[st.parent[w]] + 1 :=
    fun w h => (hinv.parent_props w (hall w) h).2.2.1
  have hiter : ∀ (d : ℕ) (a b : Fin n), IsAnc st.parent a b →
      st.depth[b] - st.depth[a] = d →
      ∀ c : Fin n, IsAnc st.parent c b → st.depth[c] ≤ st.depth[a] → IsAnc st.parent c a := by
    intro d
    induction d with
    | zero =>
      intro a b hab hd0 c hcb hle'
      have heq : a = b := by
        by_contra hne
        have := hab.depth_lt_of_ne hstep hne
        omega
      exact heq ▸ hcb
    | succ d ih =>
      intro a b hab hd c hcb hle'
      have hne : a ≠ b := fun h => by simp only [h] at hd; omega
      have hlt_ab : st.depth[a] < st.depth[b] := hab.depth_lt_of_ne hstep hne
      obtain ⟨hnp, hab'⟩ := hab.to_parent_of_ne hne
      have hdb := hstep b hnp
      have hne_c : c ≠ b := fun h => by
        simp only [h] at hle'
        omega
      obtain ⟨_, hcb'⟩ := hcb.to_parent_of_ne hne_c
      exact ih a st.parent[b] hab' (by omega) c hcb' hle'
  exact hiter (st.depth[x] - st.depth[a]) a x hax rfl c hcx hle

/-- If `removed` only adds descendants of `root`, and `v` is neither an ancestor of `root` nor
removed after the step, then `survSub st rem' v = survSub st rem v`. -/
private theorem survSub_eq_of_collect {n : ℕ} {G : SimpleGraph (Fin n)} {A : AdjList G}
    {st : DFSState n} (hinv : DFSInv G A st []) (hall : ∀ w : Fin n, st.visited[w] = true)
    {rem rem' : Vector Bool n} {root v : Fin n}
    (hnot : ¬ IsAnc st.parent v root) (hv_unrem : rem'[v] = false)
    (hiff : ∀ x : Fin n, rem'[x] = true ↔
      (IsAnc st.parent root x ∧ rem[x] = false) ∨ rem[x] = true) :
    survSub st rem' v = survSub st rem v := by
  have hv_old : rem[v] = false := by
    cases h0 : rem[v] with
    | false => rfl
    | true => have := (hiff v).mpr (Or.inr h0); rw [hv_unrem] at this; cases this
  have hnot_rv : ¬ IsAnc st.parent root v := fun hrv => by
    have := (hiff v).mpr (Or.inl ⟨hrv, hv_old⟩); rw [hv_unrem] at this; cases this
  ext x
  simp only [mem_survSub, and_congr_right_iff]
  intro hvx
  cases h0 : rem[x] with
  | true =>
    have h1 := (hiff x).mpr (Or.inr h0)
    simp [h1]
  | false =>
    cases h1 : rem'[x] with
    | false => simp
    | true =>
      exfalso
      rcases (hiff x).mp h1 with ⟨hrx, _⟩ | h0'
      · rcases le_total st.depth[v] st.depth[root] with hle | hle
        · exact hnot (isAnc_of_common_desc hinv hall hrx hvx hle)
        · exact hnot_rv (isAnc_of_common_desc hinv hall hvx hrx hle)
      · rw [h0] at h0'; cases h0'

/-- Step A (`peelIOCChildren`) preserves `TBDInv` (with `todo = r :: rs`) and ensures no remaining
unremoved child `c ∈ st.children[r]` has `maxOdd[c] = some st.depth[r]`. -/
private theorem peelIOCChildren_preserves_tbdInv {n : ℕ} {G : SimpleGraph (Fin n)} {A : AdjList G}
    {st : DFSState n} (hinv : DFSInv G A st []) (hall : ∀ v : Fin n, st.visited[v] = true)
    {r₀ r : Fin n} {rs : List (Fin n)} {s : TBDState n}
    (hnd : (r :: rs).Nodup)
    (hord : ∀ u ∈ r :: rs, ∀ v ∈ r :: rs, IsAnc st.parent v u → v ≠ u →
      (r :: rs).idxOf u < (r :: rs).idxOf v)
    (hup : ∀ u v : Fin n, IsAnc st.parent v u → u ∈ r :: rs → v ∈ r :: rs)
    (ht : TBDInv G A st r₀ (r :: rs) s) :
    let s1 := (peelIOCChildren st (3 * n + 1) r st.depth[r] s).ret
    TBDInv G A st r₀ (r :: rs) s1 ∧
    (∀ c ∈ st.children[r], s1.removed[c] = false → s1.maxOdd[c] ≠ some st.depth[r]) := by
  let fuel := 3 * n + 1
  have hstep_d : ∀ v : Fin n, v ≠ st.parent[v] → st.depth[v] = st.depth[st.parent[v]] + 1 :=
    fun v h => (hinv.parent_props v (hall v) h).2.2.1
  have hch_done : ∀ c ∈ st.children[r], c ∉ r :: rs := by
    intro c hc hmem
    obtain ⟨_, hc_np, hc_par⟩ := (hinv.mem_children_iff r c).mp hc
    have hrc : IsAnc st.parent r c := hc_par ▸ IsAnc.of_parent hc_np
    have hne : r ≠ c := fun h => hc_np (h ▸ hc_par.symm)
    have hlt := hord c hmem r List.mem_cons_self hrc hne
    rw [List.idxOf_cons_self] at hlt
    omega
  let stepFn : TBDState n → Fin n → TBDState n := fun cur c =>
    if cur.removed[c] then cur
    else if cur.maxOdd[c] == some st.depth[r] then
      let res := (collectSubtree st.children fuel cur.removed c).ret
      { cur with removed := res.1, compsRev := ⟨res.2, true, some r⟩ :: cur.compsRev }
    else cur
  have hfold_ret : ∀ (L : List (Fin n)) (cur : TBDState n),
      (listFoldM L cur fun st' c => do
        let rc ← vget st'.removed c
        if rc then pure st'
        else
          let mo ← vget st'.maxOdd c
          if mo == some st.depth[r] then
            let (rem', comp) ← collectSubtree st.children fuel st'.removed c
            pure { st' with removed := rem', compsRev := ⟨comp, true, some r⟩ :: st'.compsRev }
          else pure st').ret = L.foldl stepFn cur := by
    intro L cur
    rw [listFoldM_ret]
    congr 1; funext st' c
    simp only [stepFn, vget_bind]
    cases st'.removed[c]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (st'.maxOdd[c] == some st.depth[r]) <;> simp
    · simp
  have hstep_ok : ∀ (cur : TBDState n) (c : Fin n),
      c ∈ st.children[r] →
      TBDInv G A st r₀ (r :: rs) cur →
      TBDInv G A st r₀ (r :: rs) (stepFn cur c) ∧
      (∀ v : Fin n, cur.removed[v] = true → (stepFn cur c).removed[v] = true) ∧
      (stepFn cur c).maxOdd = cur.maxOdd ∧
      ((stepFn cur c).removed[c] = false → (stepFn cur c).maxOdd[c] ≠ some st.depth[r]) := by
    intro cur c hc hcur
    have hc_done : c ∉ r :: rs := hch_done c hc
    obtain ⟨_, hc_np, hc_par⟩ := (hinv.mem_children_iff r c).mp hc
    have hrc_anc : IsAnc st.parent r c := hc_par ▸ IsAnc.of_parent hc_np
    have hcr_adj : G.Adj c r := hc_par ▸ (hinv.parent_props c (hall c) hc_np).2.1
    have hdc_dep : st.depth[c] = st.depth[r] + 1 := by
      have := hstep_d c hc_np; simp only [hc_par] at this; exact this
    cases hrc : cur.removed[c]
    · by_cases hmo : (cur.maxOdd[c] == some st.depth[r]) = true
      · have hmo_eq : cur.maxOdd[c] = some st.depth[r] := by simpa using hmo
        have hst_eq : stepFn cur c =
            let res := (collectSubtree st.children fuel cur.removed c).ret
            { cur with removed := res.1, compsRev := ⟨res.2, true, some r⟩ :: cur.compsRev } := by
          dsimp only [stepFn]; rw [hrc]; simp only [Bool.false_eq_true, ↓reduceIte, hmo]
        rw [hst_eq]; dsimp only
        have hspec := collectSubtree_spec (fuel := fuel) hinv hall hcur.dc hrc
          (by have := remPot_le_three_mul hinv cur.removed; omega)
        obtain ⟨hcomp_nd, hc_in, hacc_iff, hrem_iff, hdc'⟩ := hspec
        set res := (collectSubtree st.children fuel cur.removed c).ret
        have hcomp_set : (res.2.toFinset : Set (Fin n)) = survSub st cur.removed c := by
          ext x; simp [survSub, hacc_iff]
        have hrem_iff' : ∀ x : Fin n, res.1[x] = true ↔
            (IsAnc st.parent c x ∧ cur.removed[x] = false) ∨ cur.removed[x] = true := fun x => by
          rw [hrem_iff, hacc_iff]
        -- `c` is not an ancestor of any `u ∈ r :: rs`.
        have hnot_anc_todo : ∀ u ∈ r :: rs, ¬ IsAnc st.parent c u := fun u hu hcu => by
          have hru : IsAnc st.parent r u := hrc_anc.trans hcu
          by_cases hur : u = r
          · subst hur
            have hd1 := hcu.depth_le hstep_d
            omega
          · have hlt := hord u hu r List.mem_cons_self hru (Ne.symm hur)
            rw [List.idxOf_cons_self] at hlt
            omega
        have htodo' : ∀ u ∈ r :: rs, res.1[u] = false := fun u hu => by
          cases h1 : res.1[u] with
          | false => rfl
          | true =>
            rcases (hrem_iff' u).mp h1 with ⟨hcu, _⟩ | h0
            · exact absurd hcu (hnot_anc_todo u hu)
            · have := hcur.todo_unrem u hu; rw [h0] at this; cases this
        -- `G[res.2]` is a tree (connected + acyclic).
        have hconn_c : (G.induce (res.2.toFinset : Set (Fin n))).Connected := by
          rw [hcomp_set]; exact connected_induce_survSub hinv hall hcur.dc hrc
        have hacyc_c : (G.induce (res.2.toFinset : Set (Fin n))).IsAcyclic := by
          rw [hcomp_set]
          exact isAcyclic_induce_of_tree_edges hinv hall
            (hcur.done_tree_edges c hc_done hrc)
        have htree_c : (G.induce (res.2.toFinset : Set (Fin n))).IsTree := ⟨hconn_c, hacyc_c⟩
        -- `G[insert r res.2]` has an odd cycle via `maxOdd_sound`.
        obtain ⟨_, u, hu_surv, a, hua_adj, hua_np, hda_eq, hpar_eq⟩ :=
          hcur.maxOdd_sound c hc_done hrc st.depth[r] hmo_eq
        have hru_anc : IsAnc st.parent r u := hrc_anc.trans hu_surv.1
        have hdu_gt : st.depth[a] < st.depth[u] := by
          have := hu_surv.1.depth_le hstep_d; omega
        have hau_anc : IsAnc st.parent a u := by
          rcases hinv.no_cross u a (hall u) (hall a) hua_adj with h1 | h2
          · exfalso; have := h1.depth_le hstep_d; omega
          · exact h2
        have ha_eq_r : a = r := IsAnc.eq_of_depth_eq hstep_d hau_anc hru_anc hda_eq
        subst ha_eq_r
        have hodd_c : HasOddCycle (G.induce (insert a (res.2.toFinset : Set (Fin n)))) := by
          rw [hcomp_set, hasOddCycle_iff]
          have hpath : ∀ x : Fin n, IsAnc st.parent a x → IsAnc st.parent x u →
              x ∈ insert a (survSub st cur.removed c) := by
            intro x hax hxu
            by_cases hxa : x = a
            · exact Or.inl hxa
            · right
              have hdx_ge : st.depth[c] ≤ st.depth[x] := by
                have := hax.depth_lt_of_ne hstep_d (Ne.symm hxa); omega
              have hcx : IsAnc st.parent c x :=
                isAnc_of_common_desc hinv hall hxu hu_surv.1 hdx_ge
              refine ⟨hcx, ?_⟩
              cases hrx : cur.removed[x] with
              | false => rfl
              | true =>
                have := hcur.dc.apply hxu hrx
                rw [hu_surv.2] at this; cases this
          obtain ⟨cyc, hcyc, hlen⟩ := cycle_in_induce_of_backEdge hinv hall
            (Or.inr hu_surv) (Or.inl rfl) hua_adj hua_np hru_anc hpath
          refine ⟨⟨a, Or.inl rfl⟩, cyc, hcyc, ?_⟩
          rw [hlen]
          exact ⟨(st.depth[u] - st.depth[a]) / 2, by omega⟩
        -- Disjointness from old components.
        have hdisj_new : ∀ c' ∈ cur.compsRev, Disjoint res.2.toFinset c'.verts.toFinset := by
          intro c' hc'
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [List.mem_toFinset] at hx1 hx2
          have hx_unrem : cur.removed[x] = false := ((hacc_iff x).mp hx1).2
          have hx_rem : cur.removed[x] = true := (hcur.comps_cover_rem x).mpr ⟨c', hc', hx2⟩
          rw [hx_unrem] at hx_rem; cases hx_rem
        -- Cover property.
        have hcover' : ∀ v : Fin n, res.1[v] = true ↔
            ∃ c' ∈ (⟨res.2, true, some a⟩ :: cur.compsRev), v ∈ c'.verts := fun v => by
          rw [hrem_iff, hcur.comps_cover_rem]
          simp
        -- `a` (`r`) is not in any component of `⟨res.2, ...⟩ :: cur.compsRev`.
        have ha_not_any : ∀ k, 0 ≤ k → ∀ hk : k < (⟨res.2, true, some a⟩ :: cur.compsRev).length,
            a ∉ ((⟨res.2, true, some a⟩ :: cur.compsRev)[k]'hk).verts := fun k _ hk hmem => by
          have hrem_a : res.1[a] = true :=
            (hcover' a).mpr ⟨_, List.getElem_mem hk, hmem⟩
          have hfa := htodo' a List.mem_cons_self
          rw [hrem_a] at hfa; cases hfa
        -- For any `v ∉ r :: rs` with `res.1[v] = false`, `survSub` is unchanged.
        have hsurv_eq : ∀ v : Fin n, v ∉ a :: rs → res.1[v] = false →
            survSub st res.1 v = survSub st cur.removed v := by
          intro v hv_done hv_unrem
          have hnot_vc : ¬ IsAnc st.parent v c := fun hvc => by
            by_cases hveqc : v = c
            · subst hveqc
              have ht := (hrem_iff v).mpr (Or.inl hc_in)
              rw [ht] at hv_unrem; cases hv_unrem
            · obtain ⟨_, hva⟩ := hvc.to_parent_of_ne hveqc
              rw [hc_par] at hva
              exact hv_done (hup a v hva List.mem_cons_self)
          exact survSub_eq_of_collect hinv hall hnot_vc hv_unrem hrem_iff'
        have hv_old_of : ∀ v : Fin n, res.1[v] = false → cur.removed[v] = false := fun v hv => by
          cases h0 : cur.removed[v] with
          | false => rfl
          | true => have := (hrem_iff v).mpr (Or.inr h0); rw [hv] at this; cases this
        refine ⟨
          { dc := hdc'
            todo_unrem := htodo'
            comps_nodup := fun comp hcomp => by
              rcases List.mem_cons.mp hcomp with rfl | hcomp'
              · exact ⟨hcomp_nd, List.ne_nil_of_mem hc_in⟩
              · exact hcur.comps_nodup comp hcomp'
            comps_disj := List.pairwise_cons.mpr ⟨hdisj_new, hcur.comps_disj⟩
            comps_cover_rem := hcover'
            comps_valid := fun idx hidx => by
              cases idx with
              | zero =>
                unfold CompValidAt
                simp only [List.getElem_cons_zero, ↓reduceIte]
                exact ⟨htree_c, a, rfl, ha_not_any, hodd_c, c, hc_in, hcr_adj⟩
              | succ idx' =>
                exact compValidAt_cons_succ (Nat.lt_of_succ_lt_succ hidx)
                  (hcur.comps_valid idx' (Nat.lt_of_succ_lt_succ hidx))
            done_tree_edges := fun v hv_done hv_u a₁ b₁ ha₁ hb₁ hadj => by
              rw [hsurv_eq v hv_done hv_u] at ha₁ hb₁
              exact hcur.done_tree_edges v hv_done (hv_old_of v hv_u) a₁ b₁ ha₁ hb₁ hadj
            maxOdd_sound := fun v hv_done hv_u d hd => by
              rw [hsurv_eq v hv_done hv_u]
              exact hcur.maxOdd_sound v hv_done (hv_old_of v hv_u) d hd
            maxOdd_complete := fun v hv_done hv_u x hx => by
              rw [hsurv_eq v hv_done hv_u] at hx
              exact hcur.maxOdd_complete v hv_done (hv_old_of v hv_u) x hx
            maxEven_sound := fun v hv_done hv_u d hd => by
              rw [hsurv_eq v hv_done hv_u]
              exact hcur.maxEven_sound v hv_done (hv_old_of v hv_u) d hd
            maxEven_complete := fun v hv_done hv_u x hx => by
              rw [hsurv_eq v hv_done hv_u] at hx
              exact hcur.maxEven_complete v hv_done (hv_old_of v hv_u) x hx },
          fun v hv => (hrem_iff v).mpr (Or.inr hv), rfl,
          fun hc_f => by
            have := (hrem_iff c).mpr (Or.inl hc_in)
            rw [hc_f] at this; cases this⟩
      · have hst_eq : stepFn cur c = cur := by
          dsimp only [stepFn]; rw [hrc]; simp only [Bool.false_eq_true, ↓reduceIte, hmo]
        rw [hst_eq]
        refine ⟨hcur, fun _ hv => hv, rfl, fun _ heq => hmo (by simp [heq])⟩
    · have hst_eq : stepFn cur c = cur := by
        dsimp only [stepFn]; rw [hrc]; simp only [↓reduceIte]
      rw [hst_eq]
      exact ⟨hcur, fun _ hv => hv, rfl, fun h => by rw [hrc] at h; cases h⟩
  have hfold_ok : ∀ (L : List (Fin n)) (cur : TBDState n),
      (∀ c ∈ L, c ∈ st.children[r]) →
      TBDInv G A st r₀ (r :: rs) cur →
      TBDInv G A st r₀ (r :: rs) (L.foldl stepFn cur) ∧
      (∀ v : Fin n, cur.removed[v] = true → (L.foldl stepFn cur).removed[v] = true) ∧
      (L.foldl stepFn cur).maxOdd = cur.maxOdd ∧
      (∀ c ∈ L, (L.foldl stepFn cur).removed[c] = false →
        (L.foldl stepFn cur).maxOdd[c] ≠ some st.depth[r]) := by
    intro L
    induction L with
    | nil => intro cur _ hcur; exact ⟨hcur, fun _ hv => hv, rfl, by simp⟩
    | cons c cs ih =>
      intro cur hL hcur
      obtain ⟨h1, hmono1, hmo1, hc1⟩ := hstep_ok cur c (hL c List.mem_cons_self) hcur
      obtain ⟨h2, hmono2, hmo2, hcs2⟩ :=
        ih (stepFn cur c) (fun x hx => hL x (List.mem_cons_of_mem c hx)) h1
      rw [List.foldl_cons]
      refine ⟨h2, fun v hv => hmono2 v (hmono1 v hv), hmo2.trans hmo1, fun x hx hxf => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · rw [hmo2]
        have hx1 : (stepFn cur x).removed[x] = false := by
          cases h : (stepFn cur x).removed[x] with
          | false => rfl
          | true => have := hmono2 x h; rw [hxf] at this; cases this
        exact hc1 hx1
      · exact hcs2 x hx' hxf
  have hret_eq : (peelIOCChildren st fuel r st.depth[r] s).ret =
      (st.children[r]).foldl stepFn s :=
    peelIOCChildren_ret st fuel r st.depth[r] s
  obtain ⟨hinv1, _, _, hno_odd⟩ := hfold_ok st.children[r] s (fun _ h => h) ht
  dsimp only
  rw [show (peelIOCChildren st (3 * n + 1) r st.depth[r] s).ret = (st.children[r]).foldl stepFn s
    from hret_eq]
  exact ⟨hinv1, hno_odd⟩

/-- Characterization of `hasEvenBackChild`: returns `true` iff some unremoved child `c` of `r`
has `maxEven[c] = some dr`. -/
private theorem hasEvenBackChild_iff {n : ℕ} (st : DFSState n) (r : Fin n) (dr : ℕ)
    (s : TBDState n) :
    (hasEvenBackChild st r dr s).ret = true ↔
      ∃ c ∈ st.children[r], s.removed[c] = false ∧ s.maxEven[c] = some dr := by
  let step : Bool → Fin n → Bool := fun found c =>
    if s.removed[c] then found else if s.maxEven[c] == some dr then true else found
  have hret : (hasEvenBackChild st r dr s).ret = (st.children[r]).foldl step false :=
    hasEvenBackChild_ret st r dr s
  have hgen : ∀ (L : List (Fin n)) (b : Bool),
      L.foldl step b = true ↔
        b = true ∨ ∃ c ∈ L, s.removed[c] = false ∧ s.maxEven[c] = some dr := by
    intro L
    induction L with
    | nil => intro b; simp
    | cons c cs ih =>
      intro b
      rw [List.foldl_cons, ih]
      dsimp only [step]
      cases hrc : s.removed[c]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hme : s.maxEven[c] = some dr
        · have hb : (s.maxEven[c] == some dr) = true := by simp [hme]
          simp only [hb, ↓reduceIte, true_or, true_iff]
          exact Or.inr ⟨c, List.mem_cons_self, hrc, hme⟩
        · have hb : (s.maxEven[c] == some dr) = false := beq_false_of_ne hme
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          constructor
          · rintro (hb' | ⟨x, hx, hrx, hmx⟩)
            · exact Or.inl hb'
            · exact Or.inr ⟨x, List.mem_cons_of_mem c hx, hrx, hmx⟩
          · rintro (hb' | ⟨x, hx, hrx, hmx⟩)
            · exact Or.inl hb'
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact absurd hmx hme
              · exact Or.inr ⟨x, hx', hrx, hmx⟩
      · simp only [↓reduceIte]
        constructor
        · rintro (hb' | ⟨x, hx, hrx, hmx⟩)
          · exact Or.inl hb'
          · exact Or.inr ⟨x, List.mem_cons_of_mem c hx, hrx, hmx⟩
        · rintro (hb' | ⟨x, hx, hrx, hmx⟩)
          · exact Or.inl hb'
          · rcases List.mem_cons.mp hx with rfl | hx'
            · rw [hrc] at hrx; cases hrx
            · exact Or.inr ⟨x, hx', hrx, hmx⟩
  rw [hret, hgen]
  simp

private def updBackF1 {n : ℕ} (st : DFSState n) (r : Fin n)
    (acc : Option ℕ × Option ℕ) (w : Fin n) : Option ℕ × Option ℕ :=
  if st.depth[w] < st.depth[r] && w ≠ st.parent[r] then
    if st.depth[w] % 2 == st.depth[r] % 2 then
      (maxOpt acc.1 (some st.depth[w]), acc.2)
    else
      (acc.1, maxOpt acc.2 (some st.depth[w]))
  else acc

private def updBackF2 {n : ℕ} (s1 : TBDState n)
    (acc : Option ℕ × Option ℕ) (c : Fin n) : Option ℕ × Option ℕ :=
  if s1.removed[c] then acc
  else (maxOpt acc.1 s1.maxOdd[c], maxOpt acc.2 s1.maxEven[c])

private theorem updBack_p1_spec {n : ℕ} {G : SimpleGraph (Fin n)} {A : AdjList G}
    {st : DFSState n} (r : Fin n) :
    let p1 := A.adj[r].foldl (updBackF1 st r) (none, none)
    (∀ d : ℕ, p1.1 = some d →
      d < st.depth[r] ∧ ∃ a : Fin n, G.Adj r a ∧ a ≠ st.parent[r] ∧
        st.depth[a] = d ∧ st.depth[r] % 2 = st.depth[a] % 2) ∧
    (∀ a : Fin n, G.Adj r a → a ≠ st.parent[r] → st.depth[a] < st.depth[r] →
      st.depth[r] % 2 = st.depth[a] % 2 → ∃ d : ℕ, p1.1 = some d ∧ st.depth[a] ≤ d) ∧
    (∀ d : ℕ, p1.2 = some d →
      d < st.depth[r] ∧ ∃ a : Fin n, G.Adj r a ∧ a ≠ st.parent[r] ∧
        st.depth[a] = d ∧ st.depth[r] % 2 ≠ st.depth[a] % 2) ∧
    (∀ a : Fin n, G.Adj r a → a ≠ st.parent[r] → st.depth[a] < st.depth[r] →
      st.depth[r] % 2 ≠ st.depth[a] % 2 → ∃ d : ℕ, p1.2 = some d ∧ st.depth[a] ≤ d) := by
  let P1 : ℕ → Prop := fun d =>
    d < st.depth[r] ∧ ∃ a : Fin n, G.Adj r a ∧ a ≠ st.parent[r] ∧
      st.depth[a] = d ∧ st.depth[r] % 2 = st.depth[a] % 2
  let P2 : ℕ → Prop := fun d =>
    d < st.depth[r] ∧ ∃ a : Fin n, G.Adj r a ∧ a ≠ st.parent[r] ∧
      st.depth[a] = d ∧ st.depth[r] % 2 ≠ st.depth[a] % 2
  have hstep1 : ∀ (acc : Option ℕ × Option ℕ) (w : Fin n), G.Adj r w →
      (∀ d, acc.1 = some d → P1 d) → (∀ d, acc.2 = some d → P2 d) →
      (∀ d, (updBackF1 st r acc w).1 = some d → P1 d) ∧
      (∀ x, acc.1 = some x → ∃ d, (updBackF1 st r acc w).1 = some d ∧ x ≤ d) ∧
      (w ≠ st.parent[r] → st.depth[w] < st.depth[r] → st.depth[r] % 2 = st.depth[w] % 2 →
        ∃ d, (updBackF1 st r acc w).1 = some d ∧ st.depth[w] ≤ d) ∧
      (∀ d, (updBackF1 st r acc w).2 = some d → P2 d) ∧
      (∀ x, acc.2 = some x → ∃ d, (updBackF1 st r acc w).2 = some d ∧ x ≤ d) ∧
      (w ≠ st.parent[r] → st.depth[w] < st.depth[r] → st.depth[r] % 2 ≠ st.depth[w] % 2 →
        ∃ d, (updBackF1 st r acc w).2 = some d ∧ st.depth[w] ≤ d) := by
    intro acc w hrw h1 h2
    dsimp only [updBackF1]
    by_cases hcond : st.depth[w] < st.depth[r] ∧ w ≠ st.parent[r]
    · have hc : (decide (st.depth[w] < st.depth[r]) && decide (w ≠ st.parent[r])) = true := by
        rw [decide_eq_true hcond.1, decide_eq_true hcond.2]; rfl
      simp only [hc, ↓reduceIte]
      by_cases hpar : st.depth[w] % 2 = st.depth[r] % 2
      · have hp : (st.depth[w] % 2 == st.depth[r] % 2) = true := beq_iff_eq.mpr hpar
        simp only [hp, ↓reduceIte]
        refine ⟨fun d hd => ?_, fun x hx => maxOpt_ge_left hx,
          fun _ _ _ => maxOpt_ge_right rfl, h2, fun x hx => ⟨x, hx, le_rfl⟩,
          fun _ _ hne => absurd hpar.symm hne⟩
        rcases (maxOpt_eq_some_iff hd).1 with ha | hw
        · exact h1 d ha
        · cases hw; exact ⟨hcond.1, w, hrw, hcond.2, rfl, hpar.symm⟩
      · have hp : (st.depth[w] % 2 == st.depth[r] % 2) = false := beq_false_of_ne hpar
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
        refine ⟨h1, fun x hx => ⟨x, hx, le_rfl⟩, fun _ _ heq => absurd heq.symm hpar,
          fun d hd => ?_, fun x hx => maxOpt_ge_left hx,
          fun _ _ _ => maxOpt_ge_right rfl⟩
        rcases (maxOpt_eq_some_iff hd).1 with ha | hw
        · exact h2 d ha
        · cases hw; exact ⟨hcond.1, w, hrw, hcond.2, rfl, Ne.symm hpar⟩
    · have hc : (decide (st.depth[w] < st.depth[r]) && decide (w ≠ st.parent[r])) = false := by
        cases h1' : decide (st.depth[w] < st.depth[r]) <;>
          cases h2' : decide (w ≠ st.parent[r]) <;> simp_all
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨h1, fun x hx => ⟨x, hx, le_rfl⟩, fun h1' h2' _ => absurd ⟨h2', h1'⟩ hcond,
        h2, fun x hx => ⟨x, hx, le_rfl⟩, fun h1' h2' _ => absurd ⟨h2', h1'⟩ hcond⟩
  have hgen : ∀ (L : List (Fin n)) (acc : Option ℕ × Option ℕ),
      (∀ w ∈ L, G.Adj r w) →
      (∀ d, acc.1 = some d → P1 d) → (∀ d, acc.2 = some d → P2 d) →
      let res := L.foldl (updBackF1 st r) acc
      (∀ d, res.1 = some d → P1 d) ∧
      (∀ x, acc.1 = some x → ∃ d, res.1 = some d ∧ x ≤ d) ∧
      (∀ w ∈ L, w ≠ st.parent[r] → st.depth[w] < st.depth[r] →
        st.depth[r] % 2 = st.depth[w] % 2 → ∃ d, res.1 = some d ∧ st.depth[w] ≤ d) ∧
      (∀ d, res.2 = some d → P2 d) ∧
      (∀ x, acc.2 = some x → ∃ d, res.2 = some d ∧ x ≤ d) ∧
      (∀ w ∈ L, w ≠ st.parent[r] → st.depth[w] < st.depth[r] →
        st.depth[r] % 2 ≠ st.depth[w] % 2 → ∃ d, res.2 = some d ∧ st.depth[w] ≤ d) := by
    intro L
    induction L with
    | nil =>
      intro acc _ h1 h2
      exact ⟨h1, fun x hx => ⟨x, hx, le_rfl⟩, by simp, h2, fun x hx => ⟨x, hx, le_rfl⟩, by simp⟩
    | cons w ws ih =>
      intro acc hL h1 h2
      have hst := hstep1 acc w (hL w List.mem_cons_self) h1 h2
      obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6⟩ :=
        ih (updBackF1 st r acc w) (fun x hx => hL x (List.mem_cons_of_mem w hx))
          hst.1 hst.2.2.2.1
      rw [List.foldl_cons]
      refine ⟨ih1, fun x hx => ?_, fun y hy hnp hlt hpar => ?_,
        ih4, fun x hx => ?_, fun y hy hnp hlt hpar => ?_⟩
      · obtain ⟨d1, hd1, hle1⟩ := hst.2.1 x hx
        obtain ⟨d2, hd2, hle2⟩ := ih2 d1 hd1
        exact ⟨d2, hd2, hle1.trans hle2⟩
      · rcases List.mem_cons.mp hy with rfl | hy'
        · obtain ⟨d1, hd1, hle1⟩ := hst.2.2.1 hnp hlt hpar
          obtain ⟨d2, hd2, hle2⟩ := ih2 d1 hd1
          exact ⟨d2, hd2, hle1.trans hle2⟩
        · exact ih3 y hy' hnp hlt hpar
      · obtain ⟨d1, hd1, hle1⟩ := hst.2.2.2.2.1 x hx
        obtain ⟨d2, hd2, hle2⟩ := ih5 d1 hd1
        exact ⟨d2, hd2, hle1.trans hle2⟩
      · rcases List.mem_cons.mp hy with rfl | hy'
        · obtain ⟨d1, hd1, hle1⟩ := hst.2.2.2.2.2 hnp hlt hpar
          obtain ⟨d2, hd2, hle2⟩ := ih5 d1 hd1
          exact ⟨d2, hd2, hle1.trans hle2⟩
        · exact ih6 y hy' hnp hlt hpar
  obtain ⟨g1, _, g3, g4, _, g6⟩ := hgen A.adj[r] (none, none)
    (fun w hw => (A.mem_iff r w).mp hw) (by simp) (by simp)
  exact ⟨g1, fun a ha => g3 a ((A.mem_iff r a).mpr ha),
    g4, fun a ha => g6 a ((A.mem_iff r a).mpr ha)⟩

private theorem updBack_p2_spec {n : ℕ} {G : SimpleGraph (Fin n)} {A : AdjList G}
    {st : DFSState n} (hinv : DFSInv G A st []) (hall : ∀ v : Fin n, st.visited[v] = true)
    {r₀ r : Fin n} {rs : List (Fin n)} {s1 : TBDState n}
    (hs1 : TBDInv G A st r₀ (r :: rs) s1)
    (hch_done : ∀ c ∈ st.children[r], c ∉ r :: rs)
    (hno_odd : ∀ c ∈ st.children[r], s1.removed[c] = false → s1.maxOdd[c] ≠ some st.depth[r])
    (hno_even : ∀ c ∈ st.children[r], s1.removed[c] = false → s1.maxEven[c] ≠ some st.depth[r]) :
    let p1 := A.adj[r].foldl (updBackF1 st r) (none, none)
    let p2 := st.children[r].foldl (updBackF2 s1) p1
    (∀ d : ℕ, p2.1 = some d →
      d < st.depth[r] ∧ ∃ u ∈ survSub st s1.removed r, ∃ a : Fin n,
        G.Adj u a ∧ a ≠ st.parent[u] ∧ st.depth[a] = d ∧ st.depth[u] % 2 = st.depth[a] % 2) ∧
    (∀ u ∈ survSub st s1.removed r, ∀ a : Fin n,
      G.Adj u a → a ≠ st.parent[u] → st.depth[a] < st.depth[r] →
      st.depth[u] % 2 = st.depth[a] % 2 → ∃ d : ℕ, p2.1 = some d ∧ st.depth[a] ≤ d) ∧
    (∀ d : ℕ, p2.2 = some d →
      d < st.depth[r] ∧ ∃ u ∈ survSub st s1.removed r, ∃ a : Fin n,
        G.Adj u a ∧ a ≠ st.parent[u] ∧ st.depth[a] = d ∧ st.depth[u] % 2 ≠ st.depth[a] % 2) ∧
    (∀ u ∈ survSub st s1.removed r, ∀ a : Fin n,
      G.Adj u a → a ≠ st.parent[u] → st.depth[a] < st.depth[r] →
      st.depth[u] % 2 ≠ st.depth[a] % 2 → ∃ d : ℕ, p2.2 = some d ∧ st.depth[a] ≤ d) := by
  have hstep_d : ∀ v : Fin n, v ≠ st.parent[v] → st.depth[v] = st.depth[st.parent[v]] + 1 :=
    fun v h => (hinv.parent_props v (hall v) h).2.2.1
  have hr_unrem : s1.removed[r] = false := hs1.todo_unrem r List.mem_cons_self
  have hp1_spec := updBack_p1_spec (A := A) (st := st) r
  let Q1 : ℕ → Prop := fun d =>
    d < st.depth[r] ∧ ∃ u ∈ survSub st s1.removed r, ∃ a : Fin n,
      G.Adj u a ∧ a ≠ st.parent[u] ∧ st.depth[a] = d ∧ st.depth[u] % 2 = st.depth[a] % 2
  let Q2 : ℕ → Prop := fun d =>
    d < st.depth[r] ∧ ∃ u ∈ survSub st s1.removed r, ∃ a : Fin n,
      G.Adj u a ∧ a ≠ st.parent[u] ∧ st.depth[a] = d ∧ st.depth[u] % 2 ≠ st.depth[a] % 2
  have hgen : ∀ (L : List (Fin n)) (acc : Option ℕ × Option ℕ),
      (∀ c ∈ L, c ∈ st.children[r]) →
      (∀ d, acc.1 = some d → Q1 d) → (∀ d, acc.2 = some d → Q2 d) →
      let res := L.foldl (updBackF2 s1) acc
      (∀ d, res.1 = some d → Q1 d) ∧
      (∀ x, acc.1 = some x → ∃ d, res.1 = some d ∧ x ≤ d) ∧
      (∀ c ∈ L, s1.removed[c] = false → ∀ x, s1.maxOdd[c] = some x →
        ∃ d, res.1 = some d ∧ x ≤ d) ∧
      (∀ d, res.2 = some d → Q2 d) ∧
      (∀ x, acc.2 = some x → ∃ d, res.2 = some d ∧ x ≤ d) ∧
      (∀ c ∈ L, s1.removed[c] = false → ∀ x, s1.maxEven[c] = some x →
        ∃ d, res.2 = some d ∧ x ≤ d) := by
    intro L
    induction L with
    | nil =>
      intro acc _ h1 h2
      exact ⟨h1, fun x hx => ⟨x, hx, le_rfl⟩, by simp, h2, fun x hx => ⟨x, hx, le_rfl⟩, by simp⟩
    | cons c cs ih =>
      intro acc hL h1 h2
      have hc_ch : c ∈ st.children[r] := hL c List.mem_cons_self
      obtain ⟨_, hc_np, hc_par⟩ := (hinv.mem_children_iff r c).mp hc_ch
      have hrc_anc : IsAnc st.parent r c := hc_par ▸ IsAnc.of_parent hc_np
      have hdc : st.depth[c] = st.depth[r] + 1 := by
        have := hstep_d c hc_np; simp only [hc_par] at this; exact this
      have hstep2 :
          (∀ d, (updBackF2 s1 acc c).1 = some d → Q1 d) ∧
          (∀ x, acc.1 = some x → ∃ d, (updBackF2 s1 acc c).1 = some d ∧ x ≤ d) ∧
          (s1.removed[c] = false → ∀ x, s1.maxOdd[c] = some x →
            ∃ d, (updBackF2 s1 acc c).1 = some d ∧ x ≤ d) ∧
          (∀ d, (updBackF2 s1 acc c).2 = some d → Q2 d) ∧
          (∀ x, acc.2 = some x → ∃ d, (updBackF2 s1 acc c).2 = some d ∧ x ≤ d) ∧
          (s1.removed[c] = false → ∀ x, s1.maxEven[c] = some x →
            ∃ d, (updBackF2 s1 acc c).2 = some d ∧ x ≤ d) := by
        dsimp only [updBackF2]
        cases hrc : s1.removed[c]
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun d hd => ?_, fun x hx => maxOpt_ge_left hx,
            fun _ x hx => maxOpt_ge_right hx, fun d hd => ?_, fun x hx => maxOpt_ge_left hx,
            fun _ x hx => maxOpt_ge_right hx⟩
          · rcases (maxOpt_eq_some_iff hd).1 with ha | hmc
            · exact h1 d ha
            · obtain ⟨hlt, u, hu_c, a, hadj, hnp, hda, hpar⟩ :=
                hs1.maxOdd_sound c (hch_done c hc_ch) hrc d hmc
              have hne_dr : d ≠ st.depth[r] := fun h => hno_odd c hc_ch hrc (h ▸ hmc)
              exact ⟨by omega, u, ⟨hrc_anc.trans hu_c.1, hu_c.2⟩, a, hadj, hnp, hda, hpar⟩
          · rcases (maxOpt_eq_some_iff hd).1 with ha | hmc
            · exact h2 d ha
            · obtain ⟨hlt, u, hu_c, a, hadj, hnp, hda, hpar⟩ :=
                hs1.maxEven_sound c (hch_done c hc_ch) hrc d hmc
              have hne_dr : d ≠ st.depth[r] := fun h => hno_even c hc_ch hrc (h ▸ hmc)
              exact ⟨by omega, u, ⟨hrc_anc.trans hu_c.1, hu_c.2⟩, a, hadj, hnp, hda, hpar⟩
        · simp only [↓reduceIte]
          exact ⟨h1, fun x hx => ⟨x, hx, le_rfl⟩, fun hf => Bool.noConfusion hf,
            h2, fun x hx => ⟨x, hx, le_rfl⟩, fun hf => Bool.noConfusion hf⟩
      obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6⟩ :=
        ih (updBackF2 s1 acc c) (fun x hx => hL x (List.mem_cons_of_mem c hx))
          hstep2.1 hstep2.2.2.2.1
      rw [List.foldl_cons]
      refine ⟨ih1, fun x hx => ?_, fun y hy hyr x hx => ?_,
        ih4, fun x hx => ?_, fun y hy hyr x hx => ?_⟩
      · obtain ⟨d1, hd1, hle1⟩ := hstep2.2.1 x hx
        obtain ⟨d2, hd2, hle2⟩ := ih2 d1 hd1
        exact ⟨d2, hd2, hle1.trans hle2⟩
      · rcases List.mem_cons.mp hy with rfl | hy'
        · obtain ⟨d1, hd1, hle1⟩ := hstep2.2.2.1 hyr x hx
          obtain ⟨d2, hd2, hle2⟩ := ih2 d1 hd1
          exact ⟨d2, hd2, hle1.trans hle2⟩
        · exact ih3 y hy' hyr x hx
      · obtain ⟨d1, hd1, hle1⟩ := hstep2.2.2.2.2.1 x hx
        obtain ⟨d2, hd2, hle2⟩ := ih5 d1 hd1
        exact ⟨d2, hd2, hle1.trans hle2⟩
      · rcases List.mem_cons.mp hy with rfl | hy'
        · obtain ⟨d1, hd1, hle1⟩ := hstep2.2.2.2.2.2 hyr x hx
          obtain ⟨d2, hd2, hle2⟩ := ih5 d1 hd1
          exact ⟨d2, hd2, hle1.trans hle2⟩
        · exact ih6 y hy' hyr x hx
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hgen st.children[r] _ (fun _ h => h)
    (fun d hd => by
      obtain ⟨hlt, a, ha⟩ := hp1_spec.1 d hd
      exact ⟨hlt, r, ⟨IsAnc.refl _ _, hr_unrem⟩, a, ha⟩)
    (fun d hd => by
      obtain ⟨hlt, a, ha⟩ := hp1_spec.2.2.1 d hd
      exact ⟨hlt, r, ⟨IsAnc.refl _ _, hr_unrem⟩, a, ha⟩)
  refine ⟨g1, fun u hu a hadj hnp hlt hpar => ?_, g4, fun u hu a hadj hnp hlt hpar => ?_⟩
  · by_cases hur : u = r
    · subst hur
      obtain ⟨d1, hd1, hle1⟩ := hp1_spec.2.1 a hadj hnp hlt hpar
      obtain ⟨d2, hd2, hle2⟩ := g2 d1 hd1
      exact ⟨d2, hd2, hle1.trans hle2⟩
    · obtain ⟨c, hc_ch, hcu⟩ := exists_child_isAnc_of_strict_desc hinv hall hu.1 hur
      have hc_u : s1.removed[c] = false := by
        cases h : s1.removed[c] with
        | false => rfl
        | true => have := hs1.dc.apply hcu h; rw [hu.2] at this; cases this
      have hdc : st.depth[c] = st.depth[r] + 1 := by
        obtain ⟨_, hc_np, hc_par⟩ := (hinv.mem_children_iff r c).mp hc_ch
        have := hstep_d c hc_np; simp only [hc_par] at this; exact this
      obtain ⟨d1, hd1, hle1⟩ := hs1.maxOdd_complete c (hch_done c hc_ch) hc_u u
        ⟨hcu, hu.2⟩ a hadj hnp (by omega) hpar
      obtain ⟨d2, hd2, hle2⟩ := g3 c hc_ch hc_u d1 hd1
      exact ⟨d2, hd2, hle1.trans hle2⟩
  · by_cases hur : u = r
    · subst hur
      obtain ⟨d1, hd1, hle1⟩ := hp1_spec.2.2.2 a hadj hnp hlt hpar
      obtain ⟨d2, hd2, hle2⟩ := g5 d1 hd1
      exact ⟨d2, hd2, hle1.trans hle2⟩
    · obtain ⟨c, hc_ch, hcu⟩ := exists_child_isAnc_of_strict_desc hinv hall hu.1 hur
      have hc_u : s1.removed[c] = false := by
        cases h : s1.removed[c] with
        | false => rfl
        | true => have := hs1.dc.apply hcu h; rw [hu.2] at this; cases this
      have hdc : st.depth[c] = st.depth[r] + 1 := by
        obtain ⟨_, hc_np, hc_par⟩ := (hinv.mem_children_iff r c).mp hc_ch
        have := hstep_d c hc_np; simp only [hc_par] at this; exact this
      obtain ⟨d1, hd1, hle1⟩ := hs1.maxEven_complete c (hch_done c hc_ch) hc_u u
        ⟨hcu, hu.2⟩ a hadj hnp (by omega) hpar
      obtain ⟨d2, hd2, hle2⟩ := g6 c hc_ch hc_u d1 hd1
      exact ⟨d2, hd2, hle1.trans hle2⟩

/-- Step C helper: when `r` has no surviving even-back-edge child, `updateBackDepths` advances
`TBDInv` from `r :: rs` to `rs`. -/
private theorem updateBackDepths_preserves_tbdInv {n : ℕ} {G : SimpleGraph (Fin n)} {A : AdjList G}
    {st : DFSState n} (hinv : DFSInv G A st []) (hall : ∀ v : Fin n, st.visited[v] = true)
    {r₀ r : Fin n} {rs : List (Fin n)} {s1 : TBDState n}
    (hs1 : TBDInv G A st r₀ (r :: rs) s1)
    (hch_done : ∀ c ∈ st.children[r], c ∉ r :: rs)
    (hno_odd : ∀ c ∈ st.children[r], s1.removed[c] = false → s1.maxOdd[c] ≠ some st.depth[r])
    (hno_even : ∀ c ∈ st.children[r], s1.removed[c] = false → s1.maxEven[c] ≠ some st.depth[r])
    (hsurv_r_parity : ∀ a b : Fin n, a ∈ survSub st s1.removed r → b ∈ survSub st s1.removed r →
      G.Adj a b → st.depth[a] % 2 ≠ st.depth[b] % 2) :
    TBDInv G A st r₀ rs (updateBackDepths A.adj st r st.depth[r] s1).ret := by
  have hstep_d : ∀ v : Fin n, v ≠ st.parent[v] → st.depth[v] = st.depth[st.parent[v]] + 1 :=
    fun v h => (hinv.parent_props v (hall v) h).2.2.1
  have hr_tree_edges : ∀ a b : Fin n, a ∈ survSub st s1.removed r → b ∈ survSub st s1.removed r →
      G.Adj a b → a = st.parent[b] ∨ b = st.parent[a] := by
    suffices hdir : ∀ x y : Fin n, x ∈ survSub st s1.removed r → y ∈ survSub st s1.removed r →
        G.Adj x y → IsAnc st.parent x y → x = st.parent[y] by
      intro a b ha hb hab
      rcases hinv.no_cross a b (hall a) (hall b) hab with h1 | h2
      · exact Or.inl (hdir a b ha hb hab h1)
      · exact Or.inr (hdir b a hb ha hab.symm h2)
    intro x y hx hy hxy hanc_xy
    have hne_xy : x ≠ y := G.ne_of_adj hxy
    by_cases hxr : x = r
    · subst hxr
      by_contra hnp
      obtain ⟨c, hc_ch, hcy⟩ := exists_child_isAnc_of_strict_desc hinv hall hy.1 hne_xy.symm
      have hc_unrem : s1.removed[c] = false := by
        cases h : s1.removed[c] with
        | false => rfl
        | true => have := hs1.dc.apply hcy h; rw [hy.2] at this; cases this
      have hdc : st.depth[c] = st.depth[x] + 1 := by
        obtain ⟨_, hc_np, hc_par⟩ := (hinv.mem_children_iff x c).mp hc_ch
        have := hstep_d c hc_np; simp only [hc_par] at this; exact this
      have hne_par := hsurv_r_parity x y hx hy hxy
      obtain ⟨d, hme_d, hle_d⟩ := hs1.maxEven_complete c (hch_done c hc_ch) hc_unrem y
        ⟨hcy, hy.2⟩ x hxy.symm hnp (by omega) hne_par.symm
      have hlt_d := (hs1.maxEven_sound c (hch_done c hc_ch) hc_unrem d hme_d).1
      have hdeq : d = st.depth[x] := by omega
      exact hno_even c hc_ch hc_unrem (hdeq ▸ hme_d)
    · obtain ⟨c, hc_ch, hcx⟩ := exists_child_isAnc_of_strict_desc hinv hall hx.1 hxr
      have hc_unrem : s1.removed[c] = false := by
        cases h : s1.removed[c] with
        | false => rfl
        | true => have := hs1.dc.apply hcx h; rw [hx.2] at this; cases this
      rcases hs1.done_tree_edges c (hch_done c hc_ch) hc_unrem x y ⟨hcx, hx.2⟩
          ⟨hcx.trans hanc_xy, hy.2⟩ hxy with hxp | hyp
      · exact hxp
      · exfalso
        have hlt := hanc_xy.depth_lt_of_ne hstep_d hne_xy
        have hnp : x ≠ st.parent[x] := hyp ▸ hne_xy
        have hd := hstep_d x hnp
        simp only [← hyp] at hd
        omega
  let p1 := A.adj[r].foldl (updBackF1 st r) (none, none)
  let p2 := st.children[r].foldl (updBackF2 s1) p1
  have hupd_ret : (updateBackDepths A.adj st r st.depth[r] s1).ret =
      { s1 with maxOdd := s1.maxOdd.set r p2.1, maxEven := s1.maxEven.set r p2.2 } :=
    updateBackDepths_ret A.adj st r st.depth[r] s1
  have hp2_spec := updBack_p2_spec hinv hall hs1 hch_done hno_odd hno_even
  rw [hupd_ret]
  refine
    { dc := hs1.dc
      todo_unrem := fun u hu => hs1.todo_unrem u (List.mem_cons_of_mem r hu)
      comps_nodup := hs1.comps_nodup
      comps_disj := hs1.comps_disj
      comps_cover_rem := hs1.comps_cover_rem
      comps_valid := hs1.comps_valid
      done_tree_edges := fun v hv_nrs hv_u => by
        by_cases hvr : v = r
        · subst hvr; exact hr_tree_edges
        · exact hs1.done_tree_edges v (by simp [hvr, hv_nrs]) hv_u
      maxOdd_sound := fun v hv_nrs hv_u d hd => by
        by_cases hvr : v = r
        · subst hvr
          rw [vec_get_set_eq] at hd
          exact hp2_spec.1 d hd
        · rw [vec_get_set_ne _ hvr] at hd
          exact hs1.maxOdd_sound v (by simp [hvr, hv_nrs]) hv_u d hd
      maxOdd_complete := fun v hv_nrs hv_u u hu a hadj hnp hlt hpar => by
        by_cases hvr : v = r
        · subst hvr
          rw [vec_get_set_eq]
          exact hp2_spec.2.1 u hu a hadj hnp hlt hpar
        · rw [vec_get_set_ne _ hvr]
          exact hs1.maxOdd_complete v (by simp [hvr, hv_nrs]) hv_u u hu a hadj hnp hlt hpar
      maxEven_sound := fun v hv_nrs hv_u d hd => by
        by_cases hvr : v = r
        · subst hvr
          rw [vec_get_set_eq] at hd
          exact hp2_spec.2.2.1 d hd
        · rw [vec_get_set_ne _ hvr] at hd
          exact hs1.maxEven_sound v (by simp [hvr, hv_nrs]) hv_u d hd
      maxEven_complete := fun v hv_nrs hv_u u hu a hadj hnp hlt hpar => by
        by_cases hvr : v = r
        · subst hvr
          rw [vec_get_set_eq]
          exact hp2_spec.2.2.2 u hu a hadj hnp hlt hpar
        · rw [vec_get_set_ne _ hvr]
          exact hs1.maxEven_complete v (by simp [hvr, hv_nrs]) hv_u u hu a hadj hnp hlt hpar }

/-- Step B + Step C (`processTBDVertex`) advances `TBDInv` from `r :: rs` to `rs`. -/
theorem processTBDVertex_preserves_tbdInv {n : ℕ} {G : SimpleGraph (Fin n)} {A : AdjList G}
    {st : DFSState n} (hinv : DFSInv G A st []) (hall : ∀ v : Fin n, st.visited[v] = true)
    {r₀ r : Fin n} (hroot : ∀ v : Fin n, st.parent[v] = v ↔ v = r₀)
    {rs : List (Fin n)} {s : TBDState n}
    (hnd : (r :: rs).Nodup)
    (hord : ∀ u ∈ r :: rs, ∀ v ∈ r :: rs, IsAnc st.parent v u → v ≠ u →
      (r :: rs).idxOf u < (r :: rs).idxOf v)
    (hup : ∀ u v : Fin n, IsAnc st.parent v u → u ∈ r :: rs → v ∈ r :: rs)
    (ht : TBDInv G A st r₀ (r :: rs) s) :
    TBDInv G A st r₀ rs (processTBDVertex A.adj st (3 * n + 1) s r).ret := by
  let fuel := 3 * n + 1
  have hstep_d : ∀ v : Fin n, v ≠ st.parent[v] → st.depth[v] = st.depth[st.parent[v]] + 1 :=
    fun v h => (hinv.parent_props v (hall v) h).2.2.1
  have hr_not_rs : r ∉ rs := (List.nodup_cons.mp hnd).1
  have hch_done : ∀ c ∈ st.children[r], c ∉ r :: rs := by
    intro c hc hmem
    obtain ⟨_, hc_np, hc_par⟩ := (hinv.mem_children_iff r c).mp hc
    have hrc : IsAnc st.parent r c := hc_par ▸ IsAnc.of_parent hc_np
    have hne : r ≠ c := fun h => hc_np (h ▸ hc_par.symm)
    have hlt := hord c hmem r List.mem_cons_self hrc hne
    rw [List.idxOf_cons_self] at hlt
    omega
  obtain ⟨hs1, hno_odd⟩ := peelIOCChildren_preserves_tbdInv hinv hall hnd hord hup ht
  set s1 := (peelIOCChildren st fuel r st.depth[r] s).ret
  have hr_unrem : s1.removed[r] = false := hs1.todo_unrem r List.mem_cons_self
  -- Every edge inside `survSub st s1.removed r` connects vertices of opposite depth parity!
  have hsurv_r_parity : ∀ a b : Fin n, a ∈ survSub st s1.removed r → b ∈ survSub st s1.removed r →
      G.Adj a b → st.depth[a] % 2 ≠ st.depth[b] % 2 := by
    intro a b ha hb hab
    -- By `no_cross`, WLOG `IsAnc st.parent a b`.
    suffices hdir : ∀ x y : Fin n, x ∈ survSub st s1.removed r → y ∈ survSub st s1.removed r →
        G.Adj x y → IsAnc st.parent x y → st.depth[x] % 2 ≠ st.depth[y] % 2 by
      rcases hinv.no_cross a b (hall a) (hall b) hab with h1 | h2
      · exact hdir a b ha hb hab h1
      · exact (hdir b a hb ha hab.symm h2).symm
    intro x y hx hy hxy hanc_xy
    have hne_xy : x ≠ y := G.ne_of_adj hxy
    by_cases hxr : x = r
    · subst hxr
      obtain ⟨c, hc_ch, hcy⟩ := exists_child_isAnc_of_strict_desc hinv hall hy.1 hne_xy.symm
      have hc_unrem : s1.removed[c] = false := by
        cases h : s1.removed[c] with
        | false => rfl
        | true => have := hs1.dc.apply hcy h; rw [hy.2] at this; cases this
      by_cases hpar_yx : x = st.parent[y]
      · have hnp : y ≠ st.parent[y] := hpar_yx ▸ hne_xy.symm
        have hd := hstep_d y hnp
        simp only [← hpar_yx] at hd
        omega
      · intro hsame
        have hdc : st.depth[c] = st.depth[x] + 1 := by
          obtain ⟨_, hc_np, hc_par⟩ := (hinv.mem_children_iff x c).mp hc_ch
          have := hstep_d c hc_np; simp only [hc_par] at this; exact this
        obtain ⟨d, hmo_d, hle_d⟩ := hs1.maxOdd_complete c (hch_done c hc_ch) hc_unrem y
          ⟨hcy, hy.2⟩ x hxy.symm hpar_yx (by omega) hsame.symm
        have hlt_d := (hs1.maxOdd_sound c (hch_done c hc_ch) hc_unrem d hmo_d).1
        have hdeq : d = st.depth[x] := by omega
        exact hno_odd c hc_ch hc_unrem (hdeq ▸ hmo_d)
    · obtain ⟨c, hc_ch, hcx⟩ := exists_child_isAnc_of_strict_desc hinv hall hx.1 hxr
      have hc_unrem : s1.removed[c] = false := by
        cases h : s1.removed[c] with
        | false => rfl
        | true => have := hs1.dc.apply hcx h; rw [hx.2] at this; cases this
      have htree := hs1.done_tree_edges c (hch_done c hc_ch) hc_unrem x y ⟨hcx, hx.2⟩
        ⟨hcx.trans hanc_xy, hy.2⟩ hxy
      rcases htree with hxp | hyp
      · have hnp : y ≠ st.parent[y] := hxp ▸ hne_xy.symm
        have hd := hstep_d y hnp; simp only [← hxp] at hd; omega
      · have hnp : x ≠ st.parent[x] := hyp ▸ hne_xy
        have hd := hstep_d x hnp; simp only [← hyp] at hd; omega
  have hproc_eq : (processTBDVertex A.adj st fuel s r).ret =
      if (hasEvenBackChild st r st.depth[r] s1).ret then
        let res := (collectSubtree st.children fuel s1.removed r).ret
        { s1 with removed := res.1, compsRev := ⟨res.2, false, none⟩ :: s1.compsRev }
      else (updateBackDepths A.adj st r st.depth[r] s1).ret :=
    processTBDVertex_ret A.adj st fuel s r
  rw [show (processTBDVertex A.adj st (3 * n + 1) s r).ret = _ from hproc_eq]
  by_cases hev : (hasEvenBackChild st r st.depth[r] s1).ret = true
  · -- Step B: CB graph branch!
    simp only [hev, ↓reduceIte]
    obtain ⟨c₀, hc0_ch, hc0_unrem, hc0_me⟩ := (hasEvenBackChild_iff st r st.depth[r] s1).mp hev
    have hspec := collectSubtree_spec (fuel := fuel) hinv hall hs1.dc hr_unrem
      (by have := remPot_le_three_mul hinv s1.removed; omega)
    obtain ⟨hcomp_nd, hr_in, hacc_iff, hrem_iff, hdc'⟩ := hspec
    set res := (collectSubtree st.children fuel s1.removed r).ret
    have hcomp_set : (res.2.toFinset : Set (Fin n)) = survSub st s1.removed r := by
      ext x; simp [survSub, hacc_iff]
    have hrem_iff' : ∀ x : Fin n, res.1[x] = true ↔
        (IsAnc st.parent r x ∧ s1.removed[x] = false) ∨ s1.removed[x] = true := fun x => by
      rw [hrem_iff, hacc_iff]
    have htodo' : ∀ u ∈ rs, res.1[u] = false := fun u hu => by
      cases h1 : res.1[u] with
      | false => rfl
      | true =>
        rcases (hrem_iff' u).mp h1 with ⟨hru, _⟩ | h0
        · have hne : r ≠ u := fun h => hr_not_rs (h ▸ hu)
          have hlt := hord u (List.mem_cons_of_mem r hu) r List.mem_cons_self hru hne
          rw [List.idxOf_cons_self] at hlt; omega
        · have := hs1.todo_unrem u (List.mem_cons_of_mem r hu); rw [h0] at this; cases this
    -- `G[res.2]` is a CB graph!
    have hconn_r : (G.induce (res.2.toFinset : Set (Fin n))).Connected := by
      rw [hcomp_set]; exact connected_induce_survSub hinv hall hs1.dc hr_unrem
    have hbip_r : (G.induce (res.2.toFinset : Set (Fin n))).IsBipartite := by
      rw [hcomp_set]; exact isBipartite_induce_of_parity_edges hsurv_r_parity
    have hcyc_r : HasCycle (G.induce (res.2.toFinset : Set (Fin n))) := by
      rw [hcomp_set, hasCycle_iff]
      obtain ⟨_, u, hu_surv, a, hua_adj, hua_np, hda_eq, _⟩ :=
        hs1.maxEven_sound c₀ (hch_done c₀ hc0_ch) hc0_unrem st.depth[r] hc0_me
      obtain ⟨_, hc0_np, hc0_par⟩ := (hinv.mem_children_iff r c₀).mp hc0_ch
      have hrc0 : IsAnc st.parent r c₀ := hc0_par ▸ IsAnc.of_parent hc0_np
      have hru : IsAnc st.parent r u := hrc0.trans hu_surv.1
      have hdc0 : st.depth[c₀] = st.depth[r] + 1 := by
        have := hstep_d c₀ hc0_np; simp only [hc0_par] at this; exact this
      have hau : IsAnc st.parent a u := by
        rcases hinv.no_cross u a (hall u) (hall a) hua_adj with h1 | h2
        · exfalso; have := h1.depth_le hstep_d; have := hu_surv.1.depth_le hstep_d; omega
        · exact h2
      have ha_eq_r : a = r := IsAnc.eq_of_depth_eq hstep_d hau hru hda_eq
      subst ha_eq_r
      have hpath : ∀ x : Fin n, IsAnc st.parent a x → IsAnc st.parent x u →
          x ∈ survSub st s1.removed a := fun x hax hxu => ⟨hax, by
        cases hrx : s1.removed[x] with
        | false => rfl
        | true => have := hs1.dc.apply hxu hrx; rw [hu_surv.2] at this; cases this⟩
      have hu_in : u ∈ survSub st s1.removed a := ⟨hru, hu_surv.2⟩
      have ha_in : a ∈ survSub st s1.removed a := ⟨IsAnc.refl _ _, hr_unrem⟩
      obtain ⟨cyc, hcyc, _⟩ := cycle_in_induce_of_backEdge hinv hall
        hu_in ha_in hua_adj hua_np hru hpath
      exact ⟨⟨a, ha_in⟩, cyc, hcyc⟩
    have hcb_r : IsCBGraph (G.induce (res.2.toFinset : Set (Fin n))) := by
      rw [isCBGraph_iff]; exact ⟨hconn_r, hbip_r, hcyc_r⟩
    have hdisj_new : ∀ c' ∈ s1.compsRev, Disjoint res.2.toFinset c'.verts.toFinset := by
      intro c' hc'
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [List.mem_toFinset] at hx1 hx2
      have hx_u : s1.removed[x] = false := ((hacc_iff x).mp hx1).2
      have hx_r : s1.removed[x] = true := (hs1.comps_cover_rem x).mpr ⟨c', hc', hx2⟩
      rw [hx_u] at hx_r; cases hx_r
    have hcover' : ∀ v : Fin n, res.1[v] = true ↔
        ∃ c' ∈ (⟨res.2, false, none⟩ :: s1.compsRev), v ∈ c'.verts := fun v => by
      rw [hrem_iff, hs1.comps_cover_rem]; simp
    -- Either `r = r₀` (so `r₀ ∈ res.2`), or `st.parent[r]` is still in `rs` (hence unremoved)!
    have hfwd_r : r₀ ∈ res.2 ∨
        ∃ u ∈ res.2, ∃ w : Fin n, G.Adj u w ∧
          ∀ k, 0 ≤ k → ∀ hk : k < (⟨res.2, false, none⟩ :: s1.compsRev).length,
            w ∉ ((⟨res.2, false, none⟩ :: s1.compsRev)[k]'hk).verts := by
      by_cases hrr0 : r = r₀
      · exact Or.inl (hrr0 ▸ hr_in)
      · right
        have hnp : r ≠ st.parent[r] := fun h => hrr0 ((hroot r).mp h.symm)
        have hpar_rs : st.parent[r] ∈ rs := by
          have hmem := hup r st.parent[r] (IsAnc.of_parent hnp) List.mem_cons_self
          exact (List.mem_cons.mp hmem).resolve_left hnp.symm
        refine ⟨r, hr_in, st.parent[r], (hinv.parent_props r (hall r) hnp).2.1,
          fun k _ hk hmem => ?_⟩
        have hrem_p : res.1[st.parent[r]] = true :=
          (hcover' st.parent[r]).mpr ⟨_, List.getElem_mem hk, hmem⟩
        have hfp := htodo' st.parent[r] hpar_rs
        rw [hrem_p] at hfp; cases hfp
    have hv_old_of : ∀ v : Fin n, res.1[v] = false → s1.removed[v] = false := fun v hv => by
      cases h0 : s1.removed[v] with
      | false => rfl
      | true => have := (hrem_iff v).mpr (Or.inr h0); rw [hv] at this; cases this
    have hv_not_r : ∀ v : Fin n, res.1[v] = false → v ≠ r := fun v hv heq => by
      subst heq
      have := (hrem_iff v).mpr (Or.inl hr_in)
      rw [hv] at this; cases this
    have hsurv_eq : ∀ v : Fin n, v ∉ rs → res.1[v] = false →
        survSub st res.1 v = survSub st s1.removed v := by
      intro v hv_nrs hv_u
      have hv_done : v ∉ r :: rs := fun h =>
        (hv_not_r v hv_u) ((List.mem_cons.mp h).resolve_right hv_nrs)
      have hnot_vr : ¬ IsAnc st.parent v r := fun hvr => hv_done (hup r v hvr List.mem_cons_self)
      exact survSub_eq_of_collect hinv hall hnot_vr hv_u hrem_iff'
    refine
      { dc := hdc'
        todo_unrem := htodo'
        comps_nodup := fun comp hcomp => by
          rcases List.mem_cons.mp hcomp with rfl | hcomp'
          · exact ⟨hcomp_nd, List.ne_nil_of_mem hr_in⟩
          · exact hs1.comps_nodup comp hcomp'
        comps_disj := List.pairwise_cons.mpr ⟨hdisj_new, hs1.comps_disj⟩
        comps_cover_rem := hcover'
        comps_valid := fun idx hidx => by
          cases idx with
          | zero =>
            unfold CompValidAt
            simp only [List.getElem_cons_zero, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hcb_r, hfwd_r⟩
          | succ idx' =>
            exact compValidAt_cons_succ (Nat.lt_of_succ_lt_succ hidx)
              (hs1.comps_valid idx' (Nat.lt_of_succ_lt_succ hidx))
        done_tree_edges := fun v hv_nrs hv_u a₁ b₁ ha₁ hb₁ hadj => by
          have hv_done : v ∉ r :: rs := fun h =>
            (hv_not_r v hv_u) ((List.mem_cons.mp h).resolve_right hv_nrs)
          rw [hsurv_eq v hv_nrs hv_u] at ha₁ hb₁
          exact hs1.done_tree_edges v hv_done (hv_old_of v hv_u) a₁ b₁ ha₁ hb₁ hadj
        maxOdd_sound := fun v hv_nrs hv_u d hd => by
          have hv_done : v ∉ r :: rs := fun h =>
            (hv_not_r v hv_u) ((List.mem_cons.mp h).resolve_right hv_nrs)
          rw [hsurv_eq v hv_nrs hv_u]
          exact hs1.maxOdd_sound v hv_done (hv_old_of v hv_u) d hd
        maxOdd_complete := fun v hv_nrs hv_u x hx => by
          have hv_done : v ∉ r :: rs := fun h =>
            (hv_not_r v hv_u) ((List.mem_cons.mp h).resolve_right hv_nrs)
          rw [hsurv_eq v hv_nrs hv_u] at hx
          exact hs1.maxOdd_complete v hv_done (hv_old_of v hv_u) x hx
        maxEven_sound := fun v hv_nrs hv_u d hd => by
          have hv_done : v ∉ r :: rs := fun h =>
            (hv_not_r v hv_u) ((List.mem_cons.mp h).resolve_right hv_nrs)
          rw [hsurv_eq v hv_nrs hv_u]
          exact hs1.maxEven_sound v hv_done (hv_old_of v hv_u) d hd
        maxEven_complete := fun v hv_nrs hv_u x hx => by
          have hv_done : v ∉ r :: rs := fun h =>
            (hv_not_r v hv_u) ((List.mem_cons.mp h).resolve_right hv_nrs)
          rw [hsurv_eq v hv_nrs hv_u] at hx
          exact hs1.maxEven_complete v hv_done (hv_old_of v hv_u) x hx }
  · -- Step C: `r` survives as root of a tree; `updateBackDepths` sets `maxOdd[r]` and `maxEven[r]`.
    simp only [hev, Bool.false_eq_true, ↓reduceIte]
    have hno_even : ∀ c ∈ st.children[r], s1.removed[c] = false →
        s1.maxEven[c] ≠ some st.depth[r] := by
      intro c hc hrc hme
      exact hev ((hasEvenBackChild_iff st r st.depth[r] s1).mpr ⟨c, hc, hrc, hme⟩)
    exact updateBackDepths_preserves_tbdInv hinv hall hs1 hch_done hno_odd hno_even hsurv_r_parity

end Papers.arxiv_2202_13727
