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

public import Papers.arxiv_2202_13727.GraphStructure
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Tactic.Linarith

/-!
# Structural Theory of Graphs Without Even Cycles

This module establishes the structural characterization of connected graphs without even cycles
used in Lemma 4, Theorem 2, and Theorem 3 of `arXiv:2202.13727`:

* `hasEvenCycle_of_oddCycle_and_ear` (Ear Lemma): attaching an internally disjoint path between
  two distinct vertices of an odd cycle creates an even cycle.
* `hasEvenCycle_of_tree_plus_three_edges`: if an IOC tree `H₁` and a connected graph `H₂` have
  at least `3` edges between them, then `G[H₁ ∪ H₂]` contains an even cycle.
* `not_hasEvenCycle_and_oddCycleCount_union_of_two_edges`: conversely, if `H₁` is a tree, `H₂`
  is even-cycle-free, and there are exactly `2` edges between `H₁` and `H₂`, both incident to a
  single root `r ∈ H₂` forming an odd cycle with `H₁`, then `G[H₁ ∪ H₂]` has no even cycles and
  has exactly one more odd cycle than `G[H₂]`.
* `IsTreeBipartiteDecomp.not_hasEvenCycle_merge_iff`: exact `|E_G(H_{k-1}, H_{≥ k})| = 2`
  criterion for the merge loop in Theorems 2 and 3.
* `IsTreeBipartiteDecomp.maxCut_eq_of_not_hasEvenCycle`: exact cycle counting, edge counting, and
  `mc(G) = m - y = n - 1` for connected even-cycle-free graphs.
-/

public section

namespace Papers.arxiv_2202_13727

section EarLemma

variable {V : Type*}

private theorem isCycle_append_of_internally_disjoint {G : SimpleGraph V} {a b : V}
    (hab : a ≠ b) {p : G.Walk a b} {q : G.Walk b a}
    (hp : p.IsPath) (hq : q.IsPath)
    (hedges : p.edges.Disjoint q.edges)
    (hverts : ∀ x, x ∈ p.support → x ∈ q.support → x = a ∨ x = b) :
    (p.append q).IsCycle := by
  have htrail : (p.append q).IsTrail :=
    (SimpleGraph.Walk.isTrail_append p q).mpr ⟨hp.isTrail, hq.isTrail, hedges⟩
  cases p with
  | nil => exact absurd rfl hab
  | @cons _ p₁ _ hp_adj p' =>
    have hne : (SimpleGraph.Walk.cons hp_adj p').append q ≠ .nil := by simp
    have htail_eq : ((SimpleGraph.Walk.cons hp_adj p').append q).support.tail =
        (SimpleGraph.Walk.cons hp_adj p').support.tail ++ q.support.tail := by
      simp [SimpleGraph.Walk.support_append]
    have hnodup : ((SimpleGraph.Walk.cons hp_adj p').append q).support.tail.Nodup := by
      rw [htail_eq, List.nodup_append]
      refine ⟨hp.support_nodup.tail, hq.support_nodup.tail, fun x hx1 y hy2 hxy => ?_⟩
      subst hxy
      have hxp : x ∈ (SimpleGraph.Walk.cons hp_adj p').support := List.mem_of_mem_tail hx1
      have hxq : x ∈ q.support := List.mem_of_mem_tail hy2
      rcases hverts x hxp hxq with rfl | rfl
      · have hnd := hp.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hx1
        exact hnd.1 hx1
      · cases q with
        | nil => exact hab rfl
        | cons _ _ =>
          have hnd := hq.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hy2
          exact hnd.1 hy2
    exact ⟨⟨htrail, hne⟩, hnodup⟩

private theorem walk_mem_support_append {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) {x : V} :
    x ∈ (p.append q).support ↔ x ∈ p.support ∨ x ∈ q.support := by
  rw [SimpleGraph.Walk.support_append, List.mem_append]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (List.mem_of_mem_tail h)
  · rintro (h | h)
    · exact Or.inl h
    · cases q with
      | nil =>
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at h
        exact Or.inl (h ▸ p.end_mem_support)
      | cons _ _ =>
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h
        rcases h with rfl | ht
        · exact Or.inl p.end_mem_support
        · exact Or.inr (by simpa using ht)

/-- **Ear Lemma**: If `G` contains an odd cycle `C` and a simple path `Q` between two distinct
vertices `a, b ∈ C.support` whose internal vertices lie outside `C.support` and whose edges are
disjoint from `C.edges`, then `G` contains an even simple cycle. -/
theorem hasEvenCycle_of_oddCycle_and_ear {G : SimpleGraph V} {u a b : V}
    {C : G.Walk u u} (hC : C.IsCycle) (hC_odd : Odd C.length)
    (ha : a ∈ C.support) (hb : b ∈ C.support) (hab : a ≠ b)
    {Q : G.Walk a b} (hQ : Q.IsPath)
    (hQ_edges : Q.edges.Disjoint C.edges)
    (hQ_verts : ∀ x, x ∈ Q.support → x ∈ C.support → x = a ∨ x = b) :
    HasEvenCycle G := by
  classical
  let C' : G.Walk a a := C.rotate a ha
  have hC'_cyc : C'.IsCycle := (SimpleGraph.Walk.isCycle_rotate ha).mpr hC
  have hC'_edges_perm : C'.edges.Perm C.edges := (SimpleGraph.Walk.rotate_edges C a ha).perm
  have hC'_len : C'.length = C.length := by
    rw [← C'.length_edges, ← C.length_edges]
    exact hC'_edges_perm.length_eq
  have hC'_supp_iff : ∀ x, x ∈ C'.support ↔ x ∈ C.support := fun x =>
    SimpleGraph.Walk.mem_support_rotate_iff C a ha
  have hb' : b ∈ C'.support := (hC'_supp_iff b).mpr hb
  let P₁ : G.Walk a b := C'.takeUntil b hb'
  let P₂ : G.Walk b a := C'.dropUntil b hb'
  have hC'_eq : P₁.append P₂ = C' := SimpleGraph.Walk.take_spec C' hb'
  have hP₁_ne : ¬ P₁.Nil := fun hnil =>
    hab (SimpleGraph.Walk.eq_of_length_eq_zero (SimpleGraph.Walk.length_eq_zero_iff.mpr hnil))
  have hP₂_ne : ¬ P₂.Nil := fun hnil =>
    hab (SimpleGraph.Walk.eq_of_length_eq_zero (SimpleGraph.Walk.length_eq_zero_iff.mpr hnil)).symm
  have hP₁_path : P₁.IsPath :=
    SimpleGraph.Walk.IsCycle.isPath_of_append_left hP₂_ne (hC'_eq.symm ▸ hC'_cyc)
  have hP₂_path : P₂.IsPath := by
    have hrev_cyc : (P₂.reverse.append P₁.reverse).IsCycle := by
      have : (P₁.append P₂).reverse.IsCycle := (hC'_eq.symm ▸ hC'_cyc).reverse
      simpa [SimpleGraph.Walk.reverse_append] using this
    have hP₁r_ne : ¬ P₁.reverse.Nil := fun h => hP₁_ne (by simpa using h)
    have hP₂r_path : P₂.reverse.IsPath :=
      SimpleGraph.Walk.IsCycle.isPath_of_append_left hP₁r_ne hrev_cyc
    simpa using hP₂r_path.reverse
  have hQ_disj_C' : Q.edges.Disjoint C'.edges := fun e heQ heC' =>
    hQ_edges heQ (hC'_edges_perm.mem_iff.mp heC')
  have hQ_disj_P₁ : Q.edges.Disjoint P₁.edges := fun e heQ heP₁ =>
    hQ_disj_C' heQ (by
      rw [← hC'_eq, SimpleGraph.Walk.edges_append]; exact List.mem_append_left _ heP₁)
  have hQ_disj_P₂ : Q.edges.Disjoint P₂.edges := fun e heQ heP₂ =>
    hQ_disj_C' heQ (by
      rw [← hC'_eq, SimpleGraph.Walk.edges_append]; exact List.mem_append_right _ heP₂)
  have hQ_disj_P₁r : Q.edges.Disjoint P₁.reverse.edges := fun e heQ heP₁r =>
    hQ_disj_P₁ heQ (by simpa [SimpleGraph.Walk.edges_reverse] using heP₁r)
  have hverts_P₂ : ∀ x, x ∈ Q.support → x ∈ P₂.support → x = a ∨ x = b := by
    intro x hxQ hxP₂
    apply hQ_verts x hxQ
    rw [← hC'_supp_iff, ← hC'_eq]
    exact (walk_mem_support_append P₁ P₂).mpr (Or.inr hxP₂)
  have hverts_P₁r : ∀ x, x ∈ Q.support → x ∈ P₁.reverse.support → x = a ∨ x = b := by
    intro x hxQ hxP₁r
    apply hQ_verts x hxQ
    rw [← hC'_supp_iff, ← hC'_eq]
    have hxP₁ : x ∈ P₁.support := by simpa [SimpleGraph.Walk.support_reverse] using hxP₁r
    exact (walk_mem_support_append P₁ P₂).mpr (Or.inl hxP₁)
  have hcyc1 : (Q.append P₂).IsCycle :=
    isCycle_append_of_internally_disjoint hab hQ hP₂_path hQ_disj_P₂ hverts_P₂
  have hcyc2 : (Q.append P₁.reverse).IsCycle :=
    isCycle_append_of_internally_disjoint hab hQ hP₁_path.reverse hQ_disj_P₁r hverts_P₁r
  have hsum : P₁.length + P₂.length = C.length := by
    rw [← SimpleGraph.Walk.length_append, hC'_eq, hC'_len]
  rw [hasEvenCycle_iff]
  rcases Nat.even_or_odd (Q.append P₂).length with hev1 | hodd1
  · exact ⟨a, Q.append P₂, hcyc1, hev1⟩
  · refine ⟨a, Q.append P₁.reverse, hcyc2, ?_⟩
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    rw [SimpleGraph.Walk.length_append] at hodd1
    obtain ⟨k₁, hk₁⟩ := hodd1
    obtain ⟨k₂, hk₂⟩ := hC_odd
    exact ⟨Q.length + k₂ - k₁, by omega⟩

end EarLemma

section InducedWalkHelpers

variable {V : Type*}

/-- Lift a walk in an induced subgraph `G.induce S` to a walk in `G`. -/
def liftInduceWalk {G : SimpleGraph V} {S : Set V} {u v : {x : V // x ∈ S}}
    (p : (G.induce S).Walk u v) : G.Walk u.1 v.1 :=
  p.map (SimpleGraph.Embedding.induce S).toHom

/-- `liftInduceWalk` preserves walk length. -/
theorem liftInduceWalk_length {G : SimpleGraph V} {S : Set V} {u v : {x : V // x ∈ S}}
    (p : (G.induce S).Walk u v) :
    (liftInduceWalk p).length = p.length :=
  SimpleGraph.Walk.length_map _ _

/-- The support of `liftInduceWalk p` is `p.support.map Subtype.val`. -/
theorem liftInduceWalk_support {G : SimpleGraph V} {S : Set V} {u v : {x : V // x ∈ S}}
    (p : (G.induce S).Walk u v) :
    (liftInduceWalk p).support = p.support.map Subtype.val :=
  SimpleGraph.Walk.support_map _ _

/-- The edge list of `liftInduceWalk p` is `p.edges.map (Sym2.map Subtype.val)`. -/
theorem liftInduceWalk_edges {G : SimpleGraph V} {S : Set V} {u v : {x : V // x ∈ S}}
    (p : (G.induce S).Walk u v) :
    (liftInduceWalk p).edges = p.edges.map (Sym2.map Subtype.val) :=
  SimpleGraph.Walk.edges_map _ _

/-- `liftInduceWalk` preserves `IsPath`. -/
theorem liftInduceWalk_isPath {G : SimpleGraph V} {S : Set V} {u v : {x : V // x ∈ S}}
    {p : (G.induce S).Walk u v} (hp : p.IsPath) :
    (liftInduceWalk p).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, liftInduceWalk_support]
  exact hp.support_nodup.map Subtype.val_injective

/-- `liftInduceWalk` preserves `IsCycle`. -/
theorem liftInduceWalk_isCycle {G : SimpleGraph V} {S : Set V} {u : {x : V // x ∈ S}}
    {p : (G.induce S).Walk u u} (hp : p.IsCycle) :
    (liftInduceWalk p).IsCycle := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [SimpleGraph.Walk.isTrail_def, liftInduceWalk_edges]
    exact hp.isTrail.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
  · intro hnil
    cases p with
    | nil => exact hp.ne_nil rfl
    | cons _ _ => cases hnil
  · rw [liftInduceWalk_support, ← List.map_tail]
    exact hp.support_nodup.map Subtype.val_injective

/-- Restrict a walk in `G` whose support lies in `S` to a walk in `G.induce S`. -/
def restrictInduceWalk {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (p : G.Walk u v) (hp : ∀ x ∈ p.support, x ∈ S),
      (G.induce S).Walk ⟨u, hp u p.start_mem_support⟩ ⟨v, hp v p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | u, _, .cons huv p', hp =>
    SimpleGraph.Walk.cons
      (show (G.induce S).Adj ⟨u, hp u (SimpleGraph.Walk.start_mem_support _)⟩
        ⟨_, hp _ (List.mem_cons_of_mem u p'.start_mem_support)⟩ from huv)
      (restrictInduceWalk p' fun x hx => hp x (List.mem_cons_of_mem u hx))

/-- Lifting a restricted walk recovers the original walk. -/
theorem lift_restrictInduceWalk {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (p : G.Walk u v) (hp : ∀ x ∈ p.support, x ∈ S),
      liftInduceWalk (restrictInduceWalk p hp) = p
  | _, _, .nil, _ => rfl
  | _, _, .cons _ p', hp => by
    change SimpleGraph.Walk.cons _ (liftInduceWalk (restrictInduceWalk p' _)) = _
    congr 1
    exact lift_restrictInduceWalk p' _

/-- `restrictInduceWalk` preserves walk length. -/
theorem restrictInduceWalk_length {G : SimpleGraph V} {S : Set V} {u v : V}
    (p : G.Walk u v) (hp : ∀ x ∈ p.support, x ∈ S) :
    (restrictInduceWalk p hp).length = p.length := by
  rw [← liftInduceWalk_length, lift_restrictInduceWalk]

/-- `restrictInduceWalk` preserves `IsCycle`. -/
theorem restrictInduceWalk_isCycle {G : SimpleGraph V} {S : Set V} {u : V}
    {p : G.Walk u u} (hp_cyc : p.IsCycle) (hp : ∀ x ∈ p.support, x ∈ S) :
    (restrictInduceWalk p hp).IsCycle := by
  let q := restrictInduceWalk p hp
  have hlift : liftInduceWalk q = p := lift_restrictInduceWalk p hp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [SimpleGraph.Walk.isTrail_def]
    have hnd : (q.edges.map (Sym2.map Subtype.val)).Nodup := by
      rw [← liftInduceWalk_edges, hlift]; exact hp_cyc.isTrail.edges_nodup
    exact List.Nodup.of_map _ hnd
  · intro hnil
    cases p with
    | nil => exact hp_cyc.ne_nil rfl
    | cons _ _ => cases hnil
  · have hnd : (q.support.tail.map Subtype.val).Nodup := by
      rw [List.map_tail, ← liftInduceWalk_support, hlift]
      exact hp_cyc.support_nodup
    exact List.Nodup.of_map _ hnd

/-- Monotonicity of `HasEvenCycle` under inclusion of induced vertex subsets. -/
theorem hasEvenCycle_induce_mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    (h : HasEvenCycle (G.induce S)) :
    HasEvenCycle (G.induce T) := by
  obtain ⟨u, p, hp_cyc, hp_even⟩ := hasEvenCycle_iff.mp h
  have hlift := liftInduceWalk_isCycle hp_cyc
  have hsub : ∀ x ∈ (liftInduceWalk p).support, x ∈ T := by
    intro x hx
    rw [liftInduceWalk_support, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact hST y.2
  rw [hasEvenCycle_iff]
  exact ⟨⟨u.1, hST u.2⟩, restrictInduceWalk (liftInduceWalk p) hsub,
    restrictInduceWalk_isCycle hlift hsub, by
      rw [restrictInduceWalk_length, liftInduceWalk_length]; exact hp_even⟩

/-- Monotonicity of `HasOddCycle` under inclusion of induced vertex subsets. -/
theorem hasOddCycle_induce_mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    (h : HasOddCycle (G.induce S)) :
    HasOddCycle (G.induce T) := by
  obtain ⟨u, p, hp_cyc, hp_odd⟩ := hasOddCycle_iff.mp h
  have hlift := liftInduceWalk_isCycle hp_cyc
  have hsub : ∀ x ∈ (liftInduceWalk p).support, x ∈ T := by
    intro x hx
    rw [liftInduceWalk_support, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact hST y.2
  rw [hasOddCycle_iff]
  exact ⟨⟨u.1, hST u.2⟩, restrictInduceWalk (liftInduceWalk p) hsub,
    restrictInduceWalk_isCycle hlift hsub, by
      rw [restrictInduceWalk_length, liftInduceWalk_length]; exact hp_odd⟩

/-- Every CB graph contains an even cycle. -/
theorem IsCBGraph.hasEvenCycle {G : SimpleGraph V} (hcb : IsCBGraph G) : HasEvenCycle G := by
  obtain ⟨_, hbip, hcyc⟩ := isCBGraph_iff.mp hcb
  obtain ⟨u, p, hp⟩ := hasCycle_iff.mp hcyc
  rw [hasEvenCycle_iff]
  exact ⟨u, p, hp, SimpleGraph.isBipartite_iff_forall_walk_even_length.mp hbip u p⟩

private theorem exists_prefix_hitting {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : p.IsPath) (S : Finset V) (hv : v ∈ S) :
    ∃ (z : V) (q : G.Walk u z), z ∈ S ∧ q.IsPath ∧
      (∀ x ∈ q.support, x ∈ p.support) ∧
      (∀ x ∈ q.support, x ∈ S → x = z) ∧
      (∀ e ∈ q.edges, e ∈ p.edges) := by
  classical
  induction p with
  | @nil a =>
    exact ⟨a, .nil, hv, SimpleGraph.Walk.IsPath.nil, by simp, by simp, by simp⟩
  | @cons a b d hab p' ih =>
    by_cases ha : a ∈ S
    · exact ⟨a, .nil, ha, SimpleGraph.Walk.IsPath.nil, by simp, by simp, by simp⟩
    · obtain ⟨z, q, hzS, hq_path, hq_supp, hq_first, hq_edges⟩ := ih hp.of_cons hv
      have ha_not_q : a ∉ q.support := fun h =>
        (SimpleGraph.Walk.cons_isPath_iff hab p').mp hp |>.2 (hq_supp a h)
      refine ⟨z, .cons hab q, hzS, hq_path.cons ha_not_q, ?_, ?_, ?_⟩
      · intro x hx
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact SimpleGraph.Walk.start_mem_support _
        · exact List.mem_cons_of_mem a (hq_supp x hx')
      · intro x hx hxS
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact absurd hxS ha
        · exact hq_first x hx' hxS
      · intro e he
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hq_edges e he')

/-- **Tree + Root Odd Cycle Edges**: If `H₁` induces a tree in `G` and `r ∉ H₁` is a vertex such
that `G[insert r H₁]` contains a simple cycle `C`, then `C` visits `r`, has exactly two edges
incident to `r`, and every edge of `C` incident to `r` is one of those two edges. -/
theorem oddCycle_in_insert_tree_two_edges {G : SimpleGraph V}
    {H₁ : Finset V} (hT : (G.induce (H₁ : Set V)).IsTree) {r : V}
    {u : {x : V // x ∈ (insert r (H₁ : Set V))}}
    {C : (G.induce (insert r (H₁ : Set V))).Walk u u} (hC : C.IsCycle) :
    ∃ (e₁ e₂ : Sym2 V) (u₁ u₂ : V),
      u₁ ∈ H₁ ∧ u₂ ∈ H₁ ∧ u₁ ≠ u₂ ∧
      e₁ = s(r, u₁) ∧ e₂ = s(r, u₂) ∧
      e₁ ∈ (liftInduceWalk C).edges ∧ e₂ ∈ (liftInduceWalk C).edges ∧
      G.Adj r u₁ ∧ G.Adj r u₂ ∧
      (∀ e ∈ (liftInduceWalk C).edges, r ∈ e → e = e₁ ∨ e = e₂) := by
  classical
  let W := liftInduceWalk C
  have hW_cyc : W.IsCycle := liftInduceWalk_isCycle hC
  have hW_supp_sub : ∀ x ∈ W.support, x = r ∨ x ∈ H₁ := by
    intro x hx
    rw [liftInduceWalk_support, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    simpa [Finset.mem_coe] using Set.mem_insert_iff.mp y.2
  have hr_mem : r ∈ W.support := by
    by_contra hr_not
    have hsub : ∀ x ∈ W.support, x ∈ (H₁ : Set V) := fun x hx =>
      Finset.mem_coe.mpr ((hW_supp_sub x hx).resolve_left (fun h => hr_not (h ▸ hx)))
    have hcyc_H1 := restrictInduceWalk_isCycle hW_cyc hsub
    exact hT.isAcyclic _ hcyc_H1
  let W' : G.Walk r r := W.rotate r hr_mem
  have hW'_cyc : W'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hr_mem).mpr hW_cyc
  have hW'_perm : W'.edges.Perm W.edges := (SimpleGraph.Walk.rotate_edges W r hr_mem).perm
  cases hW'_eq : W' with
  | nil => exact absurd hW'_eq hW'_cyc.ne_nil
  | @cons _ u₁ _ hru₁ q =>
    cases hqr : q.reverse with
    | nil =>
      have hlen : q.length = 0 := by
        have := congrArg SimpleGraph.Walk.length hqr
        simpa using this
      have h3 := hW'_cyc.three_le_length
      rw [hW'_eq, SimpleGraph.Walk.length_cons] at h3
      omega
    | @cons _ u₂ _ hru₂ q' =>
      have hq_eq : q = q'.reverse.concat hru₂.symm := by
        have h1 : q.reverse.reverse = q := SimpleGraph.Walk.reverse_reverse q
        rw [hqr, SimpleGraph.Walk.reverse_cons] at h1
        exact h1.symm
      have hu₁H : u₁ ∈ H₁ := by
        have hm : u₁ ∈ W.support := by
          rw [← SimpleGraph.Walk.mem_support_rotate_iff W r hr_mem]
          change u₁ ∈ W'.support
          rw [hW'_eq]
          exact List.mem_cons_of_mem r q.start_mem_support
        exact (hW_supp_sub u₁ hm).resolve_left (G.ne_of_adj hru₁).symm
      have hu₂H : u₂ ∈ H₁ := by
        have hm : u₂ ∈ W.support := by
          rw [← SimpleGraph.Walk.mem_support_rotate_iff W r hr_mem]
          change u₂ ∈ W'.support
          rw [hW'_eq, hq_eq]
          exact List.mem_cons_of_mem r (by rw [SimpleGraph.Walk.support_concat]; simp)
        exact (hW_supp_sub u₂ hm).resolve_left (G.ne_of_adj hru₂).symm
      have hne12 : u₁ ≠ u₂ := by
        intro heq
        subst heq
        have htr := hW'_cyc.isTrail
        rw [hW'_eq, hq_eq, SimpleGraph.Walk.isTrail_cons, SimpleGraph.Walk.edges_concat] at htr
        exact htr.2 (by simp [Sym2.eq_swap])
      have he1_mem : s(r, u₁) ∈ W.edges :=
        hW'_perm.mem_iff.mp (by rw [hW'_eq]; exact List.mem_cons_self)
      have he2_mem : s(r, u₂) ∈ W.edges := by
        apply hW'_perm.mem_iff.mp
        rw [hW'_eq, hq_eq, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_concat]
        simp [Sym2.eq_swap]
      refine ⟨s(r, u₁), s(r, u₂), u₁, u₂, hu₁H, hu₂H, hne12, rfl, rfl, he1_mem, he2_mem,
        hru₁, hru₂, ?_⟩
      intro e he hre
      have he' : e ∈ W'.edges := hW'_perm.mem_iff.mpr he
      rw [hW'_eq, hq_eq, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_concat,
        List.concat_eq_append, List.mem_cons, List.mem_append, List.mem_singleton] at he'
      rcases he' with rfl | hmid | rfl
      · exact Or.inl rfl
      · exfalso
        have htail_nd := hW'_cyc.support_nodup
        rw [hW'_eq, hq_eq, SimpleGraph.Walk.support_cons, List.tail_cons,
          SimpleGraph.Walk.support_concat, List.nodup_append] at htail_nd
        have hr_in_q'r : r ∈ q'.reverse.support := by
          have : ∃ x y, e = s(x, y) ∧ x ∈ q'.reverse.support ∧ y ∈ q'.reverse.support := by
            revert hmid
            refine Sym2.ind (fun a b hab => ⟨a, b, rfl,
              SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hab,
              SimpleGraph.Walk.snd_mem_support_of_mem_edges _ hab⟩) e
          obtain ⟨a, b, rfl, ha, hb⟩ := this
          rw [Sym2.mem_iff] at hre
          exact hre.elim (fun h => h ▸ ha) (fun h => h ▸ hb)
        exact htail_nd.2.2 r hr_in_q'r r (List.mem_singleton_self r) rfl
      · exact Or.inr Sym2.eq_swap

end InducedWalkHelpers

section EvenCycleFreeMerge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Unified Merging Criterion (Forward Direction)**: If `H₁` and `H₂` are disjoint, `G[H₁]` is a
tree, `G[H₂]` is connected, `G[insert r H₁]` contains an odd cycle for some `r ∈ H₂`, and there
are at least `3` edges between `H₁` and `H₂`, then `G[H₁ ∪ H₂]` contains an even cycle. -/
theorem hasEvenCycle_of_tree_plus_three_edges {G : SimpleGraph V} [DecidableRel G.Adj]
    {H₁ H₂ : Finset V} (hdisj : Disjoint H₁ H₂)
    (hT : (G.induce (H₁ : Set V)).IsTree)
    (hconn₂ : (G.induce (H₂ : Set V)).Connected)
    {r : V} (hr : r ∈ H₂)
    (hodd : HasOddCycle (G.induce (insert r H₁ : Set V)))
    (hthree : 3 ≤ (edgesBetween G H₁ H₂).card) :
    HasEvenCycle (G.induce ((H₁ ∪ H₂ : Finset V) : Set V)) := by
  have hr_not1 : r ∉ H₁ := Finset.disjoint_right.mp hdisj hr
  obtain ⟨u₀, C, hC_cyc, hC_odd⟩ := hasOddCycle_iff.mp hodd
  obtain ⟨e₁, e₂, u₁, u₂, hu₁H, hu₂H, hne12, rfl, rfl, he1C, he2C, hru₁, hru₂, hC_at_r⟩ :=
    oddCycle_in_insert_tree_two_edges hT hC_cyc
  have hsub12 : ({s(r, u₁), s(r, u₂)} : Finset (Sym2 V)).card ≤ 2 := Finset.card_le_two
  obtain ⟨e₃, he₃_mem, he₃_ne⟩ : ∃ e₃ ∈ edgesBetween G H₁ H₂,
      e₃ ≠ s(r, u₁) ∧ e₃ ≠ s(r, u₂) := by
    have hlt : ({s(r, u₁), s(r, u₂)} : Finset (Sym2 V)).card < (edgesBetween G H₁ H₂).card :=
      by omega
    obtain ⟨e₃, he₃, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨e₃, he₃, by simp_all⟩
  rw [mem_edgesBetween] at he₃_mem
  obtain ⟨he₃G, u₃, hu₃H, w, hwH, rfl⟩ := he₃_mem
  have hu₃w : G.Adj u₃ w := SimpleGraph.mem_edgeFinset.mp he₃G
  let W := liftInduceWalk C
  have hW_cyc : W.IsCycle := liftInduceWalk_isCycle hC_cyc
  have hW_odd : Odd W.length := by simpa [W, liftInduceWalk_length] using hC_odd
  have hW_supp_sub : ∀ x ∈ W.support, x = r ∨ x ∈ H₁ := by
    intro x hx
    rw [liftInduceWalk_support, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    simpa [Finset.mem_coe] using Set.mem_insert_iff.mp y.2
  have hW_supp_union : ∀ x ∈ W.support, x ∈ H₁ ∪ H₂ := fun x hx =>
    (hW_supp_sub x hx).elim (fun h => h ▸ Finset.mem_union_right _ hr) (Finset.mem_union_left _)
  have hu₁_supp : u₁ ∈ W.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges W he1C
  obtain ⟨p1_raw⟩ := hT.1 ⟨u₃, hu₃H⟩ ⟨u₁, hu₁H⟩
  let p1 := liftInduceWalk p1_raw.bypass
  have hp1_path : p1.IsPath := liftInduceWalk_isPath p1_raw.bypass_isPath
  have hp1_in_H1 : ∀ x ∈ p1.support, x ∈ H₁ := by
    intro x hx
    rw [liftInduceWalk_support, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact Finset.mem_coe.mp y.2
  obtain ⟨z, Q₁, hzW, hQ₁_path, hQ₁_supp, hQ₁_first, _⟩ :=
    exists_prefix_hitting p1 hp1_path W.support.toFinset (List.mem_toFinset.mpr hu₁_supp)
  have hzW' : z ∈ W.support := List.mem_toFinset.mp hzW
  have hzH1 : z ∈ H₁ := hp1_in_H1 z (hQ₁_supp z Q₁.end_mem_support)
  have hrz : r ≠ z := fun h => hr_not1 (h ▸ hzH1)
  obtain ⟨p2_raw⟩ := hconn₂ ⟨r, hr⟩ ⟨w, hwH⟩
  let Q₂ := liftInduceWalk p2_raw.bypass
  have hQ₂_path : Q₂.IsPath := liftInduceWalk_isPath p2_raw.bypass_isPath
  have hQ₂_in_H2 : ∀ x ∈ Q₂.support, x ∈ H₂ := by
    intro x hx
    rw [liftInduceWalk_support, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact Finset.mem_coe.mp y.2
  let Q : G.Walk r z := Q₂.append (.cons hu₃w.symm Q₁)
  have hQ₁_in_H1 : ∀ x ∈ Q₁.support, x ∈ H₁ := fun x hx => hp1_in_H1 x (hQ₁_supp x hx)
  have hQ_path : Q.IsPath := by
    rw [SimpleGraph.Walk.isPath_append]
    refine ⟨hQ₂_path, ?_, ?_⟩
    · simpa using hQ₁_path
    · intro x hx2 hx1
      rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hx1
      exact Finset.disjoint_left.mp hdisj (hQ₁_in_H1 x hx1) (hQ₂_in_H2 x hx2)
  have hQ_verts : ∀ x, x ∈ Q.support → x ∈ W.support → x = r ∨ x = z := by
    intro x hxQ hxW
    rcases (walk_mem_support_append Q₂ (.cons hu₃w.symm Q₁)).mp hxQ with hx2 | hx1
    · left
      exact (hW_supp_sub x hxW).resolve_right
        fun hxH1 => Finset.disjoint_left.mp hdisj hxH1 (hQ₂_in_H2 x hx2)
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx1
      rcases hx1 with hxw | hx1'
      · left
        subst hxw
        exact (hW_supp_sub x hxW).resolve_right
          fun hwH1 => Finset.disjoint_left.mp hdisj hwH1 hwH
      · right
        exact hQ₁_first x hx1' (List.mem_toFinset.mpr hxW)
  have hQ_edges : Q.edges.Disjoint W.edges := by
    intro e heQ heW
    rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_cons,
      List.mem_cons] at heQ
    rcases heQ with he2 | rfl | he1
    · revert he2 heW
      refine Sym2.ind (fun a b heW' hab => ?_) e
      have ha2 : a ∈ H₂ := hQ₂_in_H2 a (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hab)
      have hb2 : b ∈ H₂ := hQ₂_in_H2 b (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ hab)
      have haW : a ∈ W.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ heW'
      have hbW : b ∈ W.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges _ heW'
      have har : a = r := (hW_supp_sub a haW).resolve_right
        fun h => Finset.disjoint_left.mp hdisj h ha2
      have hbr : b = r := (hW_supp_sub b hbW).resolve_right
        fun h => Finset.disjoint_left.mp hdisj h hb2
      have hadj := W.adj_of_mem_edges heW'
      subst har; subst hbr; exact G.loopless.irrefl _ hadj
    · have hwW : w ∈ W.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ heW
      have hwr : w = r := (hW_supp_sub w hwW).resolve_right
        fun h => Finset.disjoint_left.mp hdisj h hwH
      subst hwr
      rcases hC_at_r s(w, u₃) heW (Sym2.mem_mk_left w u₃) with h1 | h2
      · exact he₃_ne.1 (Sym2.eq_swap.trans h1)
      · exact he₃_ne.2 (Sym2.eq_swap.trans h2)
    · revert he1 heW
      refine Sym2.ind (fun a b heW' hab => ?_) e
      have ha1 : a ∈ Q₁.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hab
      have hb1 : b ∈ Q₁.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges _ hab
      have haW : a ∈ W.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ heW'
      have hbW : b ∈ W.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges _ heW'
      have haz : a = z := hQ₁_first a ha1 (List.mem_toFinset.mpr haW)
      have hbz : b = z := hQ₁_first b hb1 (List.mem_toFinset.mpr hbW)
      have hadj := W.adj_of_mem_edges heW'
      subst haz; subst hbz; exact G.loopless.irrefl _ hadj
  have hW_in_U : ∀ x ∈ W.support, x ∈ ((H₁ ∪ H₂ : Finset V) : Set V) := fun x hx =>
    Finset.mem_coe.mpr (hW_supp_union x hx)
  have hQ_in_U : ∀ x ∈ Q.support, x ∈ ((H₁ ∪ H₂ : Finset V) : Set V) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_union]
    rcases (walk_mem_support_append Q₂ (.cons hu₃w.symm Q₁)).mp hx with hx2 | hx1
    · exact Or.inr (hQ₂_in_H2 x hx2)
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx1
      exact hx1.elim (fun h => Or.inr (h ▸ hwH)) (fun h => Or.inl (hQ₁_in_H1 x h))
  have hr_W : r ∈ W.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges W he1C
  let W_U := restrictInduceWalk W hW_in_U
  let Q_U := restrictInduceWalk Q hQ_in_U
  have hWU_cyc : W_U.IsCycle := restrictInduceWalk_isCycle hW_cyc hW_in_U
  have hWU_odd : Odd W_U.length := by rw [restrictInduceWalk_length]; exact hW_odd
  have hQU_path : Q_U.IsPath := by
    have hnd : (Q_U.support.map Subtype.val).Nodup := by
      rw [← liftInduceWalk_support, lift_restrictInduceWalk]; exact hQ_path.support_nodup
    exact SimpleGraph.Walk.IsPath.mk' (List.Nodup.of_map _ hnd)
  have hr_WU : (⟨r, hQ_in_U r Q.start_mem_support⟩ :
      {x : V // x ∈ ((H₁ ∪ H₂ : Finset V) : Set V)}) ∈ W_U.support := by
    have hmem : r ∈ (liftInduceWalk W_U).support := by rw [lift_restrictInduceWalk]; exact hr_W
    rw [liftInduceWalk_support, List.mem_map] at hmem
    obtain ⟨y, hy, hyr⟩ := hmem
    convert hy using 1
    exact Subtype.ext hyr.symm
  have hz_WU : (⟨z, hQ_in_U z Q.end_mem_support⟩ :
      {x : V // x ∈ ((H₁ ∪ H₂ : Finset V) : Set V)}) ∈ W_U.support := by
    have hmem : z ∈ (liftInduceWalk W_U).support := by rw [lift_restrictInduceWalk]; exact hzW'
    rw [liftInduceWalk_support, List.mem_map] at hmem
    obtain ⟨y, hy, hyz⟩ := hmem
    convert hy using 1
    exact Subtype.ext hyz.symm
  have hQU_edges : Q_U.edges.Disjoint W_U.edges := by
    intro e heQ heW
    have heQ' : Sym2.map Subtype.val e ∈ Q.edges := by
      rw [← lift_restrictInduceWalk Q hQ_in_U, liftInduceWalk_edges]
      exact List.mem_map_of_mem heQ
    have heW' : Sym2.map Subtype.val e ∈ W.edges := by
      rw [← lift_restrictInduceWalk W hW_in_U, liftInduceWalk_edges]
      exact List.mem_map_of_mem heW
    exact hQ_edges heQ' heW'
  have hQU_verts : ∀ x, x ∈ Q_U.support → x ∈ W_U.support →
      x = ⟨r, hQ_in_U r Q.start_mem_support⟩ ∨ x = ⟨z, hQ_in_U z Q.end_mem_support⟩ := by
    intro x hxQ hxW
    have hxQ' : x.1 ∈ Q.support := by
      rw [← lift_restrictInduceWalk Q hQ_in_U, liftInduceWalk_support]
      exact List.mem_map_of_mem hxQ
    have hxW' : x.1 ∈ W.support := by
      rw [← lift_restrictInduceWalk W hW_in_U, liftInduceWalk_support]
      exact List.mem_map_of_mem hxW
    rcases hQ_verts x.1 hxQ' hxW' with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  exact hasEvenCycle_of_oddCycle_and_ear hWU_cyc hWU_odd hr_WU hz_WU
    (fun h => hrz (congrArg Subtype.val h)) hQU_path hQU_edges hQU_verts

/-- **Cut-Vertex Separation & Unicyclic Uniqueness (Reverse Direction)**:
If `H₁` and `H₂` are disjoint, `G[H₁]` is a tree, `r ∈ H₂`,
`edgesBetween G H₁ H₂ = {s(r, u₁), s(r, u₂)}` (cardinality 2), and `G[insert r H₁]` contains a
cycle `C₀`, then every simple cycle in `G[H₁ ∪ H₂]` either lies wholly in `H₂` or has the exact
same edge set as `liftInduceWalk C₀`. -/
theorem cycle_in_union_of_two_edges_to_root {G : SimpleGraph V} [DecidableRel G.Adj]
    {H₁ H₂ : Finset V} (hdisj : Disjoint H₁ H₂)
    (hT : (G.induce (H₁ : Set V)).IsTree)
    {r u₁ u₂ : V} (hr : r ∈ H₂) (hu₁ : u₁ ∈ H₁) (hu₂ : u₂ ∈ H₁)
    (hedges2 : edgesBetween G H₁ H₂ = {s(r, u₁), s(r, u₂)})
    {u₀ : {x : V // x ∈ (insert r (H₁ : Set V))}}
    {C₀ : (G.induce (insert r (H₁ : Set V))).Walk u₀ u₀} (hC₀ : C₀.IsCycle)
    {w : {x : V // x ∈ ((H₁ ∪ H₂ : Finset V) : Set V)}}
    {p : (G.induce ((H₁ ∪ H₂ : Finset V) : Set V)).Walk w w} (hp : p.IsCycle) :
    (∀ x ∈ (liftInduceWalk p).support, x ∈ H₂) ∨
      (liftInduceWalk p).edges.toFinset = (liftInduceWalk C₀).edges.toFinset := by
  let W := liftInduceWalk p
  have hW_cyc : W.IsCycle := liftInduceWalk_isCycle hp
  have hW_in_U : ∀ x ∈ W.support, x ∈ H₁ ∪ H₂ := by
    intro x hx
    rw [liftInduceWalk_support, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact Finset.mem_coe.mp y.2
  have hcross_r : ∀ a b, G.Adj a b → a ∈ H₁ → b ∈ H₂ → b = r ∧ (a = u₁ ∨ a = u₂) := by
    intro a b hab ha1 hb2
    have hmem : s(a, b) ∈ edgesBetween G H₁ H₂ :=
      mem_edgesBetween.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hab, a, ha1, b, hb2, rfl⟩
    rw [hedges2, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Sym2.eq_iff] at hmem
    have hr_not1 : r ∉ H₁ := Finset.disjoint_right.mp hdisj hr
    rcases hmem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact absurd ha1 hr_not1
    · exact ⟨rfl, Or.inl rfl⟩
    · exact absurd ha1 hr_not1
    · exact ⟨rfl, Or.inr rfl⟩
  by_cases hall2 : ∀ x ∈ W.support, x ∈ H₂
  · exact Or.inl hall2
  · right
    push Not at hall2
    obtain ⟨v₁, hv₁W, hv₁_not2⟩ := hall2
    have hv₁1 : v₁ ∈ H₁ := (Finset.mem_union.mp (hW_in_U v₁ hv₁W)).resolve_right hv₁_not2
    have hW_sub : ∀ x ∈ W.support, x = r ∨ x ∈ H₁ := by
      intro x hxW
      by_contra hx_not
      push Not at hx_not
      obtain ⟨hxr, hx_not1⟩ := hx_not
      have hx2 : x ∈ H₂ := (Finset.mem_union.mp (hW_in_U x hxW)).resolve_left hx_not1
      let W' := W.rotate v₁ hv₁W
      have hW'_cyc : W'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hv₁W).mpr hW_cyc
      have hxW' : x ∈ W'.support := (SimpleGraph.Walk.mem_support_rotate_iff W v₁ hv₁W).mpr hxW
      let P₁ := W'.takeUntil x hxW'
      let P₂ := W'.dropUntil x hxW'
      have hW'_eq : P₁.append P₂ = W' := SimpleGraph.Walk.take_spec W' hxW'
      have hcross_walk : ∀ {a b : V} (q : G.Walk a b),
          (∀ y ∈ q.support, y ∈ H₁ ∪ H₂) → a ∈ H₁ → b ∈ H₂ → r ∈ q.support := by
        intro a b q hq ha1 hb2
        induction q with
        | nil => exact absurd ha1 (Finset.disjoint_right.mp hdisj hb2)
        | @cons y z t hyz q' ih =>
          by_cases hz1 : z ∈ H₁
          · exact List.mem_cons_of_mem y
              (ih (fun c hc => hq c (List.mem_cons_of_mem y hc)) hz1 hb2)
          · have hz2 : z ∈ H₂ :=
              (Finset.mem_union.mp
                (hq z (List.mem_cons_of_mem y q'.start_mem_support))).resolve_left hz1
            have hzr := (hcross_r y z hyz ha1 hz2).1
            exact List.mem_cons_of_mem y (hzr ▸ q'.start_mem_support)
      have hW'_in_U : ∀ y ∈ W'.support, y ∈ H₁ ∪ H₂ := fun y hy =>
        hW_in_U y ((SimpleGraph.Walk.mem_support_rotate_iff W v₁ hv₁W).mp hy)
      have hrP1 : r ∈ P₁.support := hcross_walk P₁
        (fun y hy => hW'_in_U y (hW'_eq ▸ (walk_mem_support_append P₁ P₂).mpr (Or.inl hy)))
        hv₁1 hx2
      have hrP2 : r ∈ P₂.support := by
        have hrP2r : r ∈ P₂.reverse.support := hcross_walk P₂.reverse
          (fun y hy => hW'_in_U y (hW'_eq ▸ (walk_mem_support_append P₁ P₂).mpr (Or.inr
            (by simpa [SimpleGraph.Walk.support_reverse] using hy))))
          hv₁1 hx2
        simpa [SimpleGraph.Walk.support_reverse] using hrP2r
      have hrv1 : r ≠ v₁ := fun h => (Finset.disjoint_right.mp hdisj hr) (h ▸ hv₁1)
      have hxv1 : v₁ ≠ x := fun h => Finset.disjoint_left.mp hdisj hv₁1 (h ▸ hx2)
      have htail_nd := hW'_cyc.support_nodup
      rw [← hW'_eq] at htail_nd
      cases h1 : P₁ with
      | nil => exact hxv1 rfl
      | cons _ _ =>
        cases h2 : P₂ with
        | nil => exact hxv1 rfl
        | cons _ _ =>
          have hrP1_tail : r ∈ P₁.support.tail := by
            rw [h1, SimpleGraph.Walk.support_cons, List.mem_cons] at hrP1
            rw [h1, SimpleGraph.Walk.support_cons, List.tail_cons]
            exact hrP1.resolve_left hrv1
          have hrP2_tail : r ∈ P₂.support.tail := by
            rw [h2, SimpleGraph.Walk.support_cons, List.mem_cons] at hrP2
            rw [h2, SimpleGraph.Walk.support_cons, List.tail_cons]
            exact hrP2.resolve_left hxr.symm
          rw [h1] at htail_nd hrP1_tail
          rw [h2] at htail_nd hrP2_tail
          simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.support_cons,
            List.tail_cons, SimpleGraph.Walk.support_append, List.nodup_append] at htail_nd
          exact htail_nd.2.2 r hrP1_tail r hrP2_tail rfl
    have hedge_set_eq : ∀ {a : V} (q : G.Walk a a), q.IsCycle →
        (∀ x ∈ q.support, x = r ∨ x ∈ H₁) →
        ∃ (tpath : (G.induce (H₁ : Set V)).Walk ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩),
          tpath.IsPath ∧
          q.edges.toFinset =
            insert s(r, u₁) (insert s(r, u₂) (liftInduceWalk tpath).edges.toFinset) := by
      intro a q hq_cyc hq_sub
      have hr_q : r ∈ q.support := by
        by_contra hrn
        have hsub1 : ∀ x ∈ q.support, x ∈ (H₁ : Set V) := fun x hx =>
          Finset.mem_coe.mpr ((hq_sub x hx).resolve_left (fun h => hrn (h ▸ hx)))
        exact hT.isAcyclic _ (restrictInduceWalk_isCycle hq_cyc hsub1)
      let qr := q.rotate r hr_q
      have hqr_cyc : qr.IsCycle := (SimpleGraph.Walk.isCycle_rotate hr_q).mpr hq_cyc
      have hqr_perm : qr.edges.Perm q.edges := (SimpleGraph.Walk.rotate_edges q r hr_q).perm
      have hqr_toFinset : q.edges.toFinset = qr.edges.toFinset := by
        ext e; simp [hqr_perm.mem_iff]
      cases hqr_eq : qr with
      | nil => exact absurd hqr_eq hqr_cyc.ne_nil
      | @cons _ v₁ _ hrv₁ rest =>
        cases hrr : rest.reverse with
        | nil =>
          have hlen : rest.length = 0 := by
            have := congrArg SimpleGraph.Walk.length hrr; simpa using this
          have h3 := hqr_cyc.three_le_length
          rw [hqr_eq, SimpleGraph.Walk.length_cons] at h3
          omega
        | @cons _ v₂ _ hrv₂ midr =>
          let mid := midr.reverse
          have hrest_eq : rest = mid.concat hrv₂.symm := by
            have h1 := SimpleGraph.Walk.reverse_reverse rest
            rw [hrr, SimpleGraph.Walk.reverse_cons] at h1
            exact h1.symm
          have hqr_sub : ∀ x ∈ qr.support, x = r ∨ x ∈ H₁ := fun x hx =>
            hq_sub x ((SimpleGraph.Walk.mem_support_rotate_iff q r hr_q).mp hx)
          have hv₁1 : v₁ ∈ H₁ :=
            (hqr_sub v₁ (by
              rw [hqr_eq]; exact List.mem_cons_of_mem r rest.start_mem_support)).resolve_left
              (G.ne_of_adj hrv₁).symm
          have hv₂1 : v₂ ∈ H₁ :=
            (hqr_sub v₂ (by
              rw [hqr_eq, hrest_eq]
              exact List.mem_cons_of_mem r
                (by rw [SimpleGraph.Walk.support_concat]; simp))).resolve_left
              (G.ne_of_adj hrv₂).symm
          have hv₁_u : v₁ = u₁ ∨ v₁ = u₂ := (hcross_r v₁ r hrv₁.symm hv₁1 hr).2
          have hv₂_u : v₂ = u₁ ∨ v₂ = u₂ := (hcross_r v₂ r hrv₂.symm hv₂1 hr).2
          have hv_ne : v₁ ≠ v₂ := by
            intro h; subst h
            have htr := hqr_cyc.isTrail
            rw [hqr_eq, hrest_eq, SimpleGraph.Walk.isTrail_cons,
              SimpleGraph.Walk.edges_concat] at htr
            exact htr.2 (by simp [Sym2.eq_swap])
          have hmid_nd : mid.support.Nodup := by
            have htd := hqr_cyc.support_nodup
            rw [hqr_eq, hrest_eq, SimpleGraph.Walk.support_cons, List.tail_cons,
              SimpleGraph.Walk.support_concat, List.nodup_append] at htd
            exact htd.1
          have hmid_not_r : r ∉ mid.support := by
            have htd := hqr_cyc.support_nodup
            rw [hqr_eq, hrest_eq, SimpleGraph.Walk.support_cons, List.tail_cons,
              SimpleGraph.Walk.support_concat, List.nodup_append] at htd
            intro hr_mid
            exact htd.2.2 r hr_mid r (List.mem_singleton_self r) rfl
          have hmid_in_H1 : ∀ x ∈ mid.support, x ∈ (H₁ : Set V) := by
            intro x hx
            have hx_qr : x ∈ qr.support := by
              rw [hqr_eq, hrest_eq, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat]
              exact List.mem_cons_of_mem r (List.mem_append_left _ hx)
            exact Finset.mem_coe.mpr ((hqr_sub x hx_qr).resolve_left fun h => hmid_not_r (h ▸ hx))
          let mid_H1 := restrictInduceWalk mid hmid_in_H1
          have hmid_H1_path : mid_H1.IsPath := by
            have hnd : (mid_H1.support.map Subtype.val).Nodup := by
              rw [← liftInduceWalk_support, lift_restrictInduceWalk]; exact hmid_nd
            exact SimpleGraph.Walk.IsPath.mk' (List.Nodup.of_map _ hnd)
          have hqr_edges : qr.edges.toFinset =
              insert s(r, v₁) (insert s(r, v₂) mid.edges.toFinset) := by
            ext e
            rw [hqr_eq, hrest_eq, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_concat]
            simp [Sym2.eq_swap]
          rcases hv₁_u with rfl | rfl <;> rcases hv₂_u with rfl | rfl
          · exact absurd rfl hv_ne
          · refine ⟨mid_H1, hmid_H1_path, ?_⟩
            rw [hqr_toFinset, hqr_edges, lift_restrictInduceWalk]
          · refine ⟨mid_H1.reverse, hmid_H1_path.reverse, ?_⟩
            have hrev_edges : (liftInduceWalk mid_H1.reverse).edges = mid.reverse.edges := by
              rw [liftInduceWalk_edges, SimpleGraph.Walk.edges_reverse, List.map_reverse,
                ← liftInduceWalk_edges, lift_restrictInduceWalk, SimpleGraph.Walk.edges_reverse]
              simp [mid]
            have hmid_rev_tf : mid.reverse.edges.toFinset = mid.edges.toFinset := by
              rw [SimpleGraph.Walk.edges_reverse, List.toFinset_reverse]
            rw [hqr_toFinset, hqr_edges, hrev_edges, hmid_rev_tf, Finset.insert_comm]
          · exact absurd rfl hv_ne
    obtain ⟨tp1, htp1, hset1⟩ := hedge_set_eq W hW_cyc hW_sub
    have hC0_sub : ∀ x ∈ (liftInduceWalk C₀).support, x = r ∨ x ∈ H₁ := by
      intro x hx
      rw [liftInduceWalk_support, List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      simpa [Finset.mem_coe] using Set.mem_insert_iff.mp y.2
    obtain ⟨tp2, htp2, hset2⟩ :=
      hedge_set_eq (liftInduceWalk C₀) (liftInduceWalk_isCycle hC₀) hC0_sub
    have hsub_path : Subsingleton ((G.induce (H₁ : Set V)).Path ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩) :=
      hT.isAcyclic.subsingleton_path _ _
    have htp_eq : tp1 = tp2 :=
      congrArg Subtype.val (hsub_path.allEq ⟨tp1, htp1⟩ ⟨tp2, htp2⟩)
    rw [hset1, hset2, htp_eq]

/-- **Even-Cycle-Free Preservation & Odd-Cycle Count Step**:
Under the two-edge cut-vertex gluing conditions, if `G[H₂]` has no even cycles then `G[H₁ ∪ H₂]`
has no even cycles, and `oddCycleCount G[H₁ ∪ H₂] = oddCycleCount G[H₂] + 1`. -/
theorem not_hasEvenCycle_and_oddCycleCount_union_of_two_edges
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H₁ H₂ : Finset V} (hdisj : Disjoint H₁ H₂)
    (hT : (G.induce (H₁ : Set V)).IsTree)
    (hno2 : ¬ HasEvenCycle (G.induce (H₂ : Set V)))
    {r : V} (hr : r ∈ H₂)
    (hodd : HasOddCycle (G.induce (insert r H₁ : Set V)))
    (hcard2 : (edgesBetween G H₁ H₂).card = 2) :
    ¬ HasEvenCycle (G.induce ((H₁ ∪ H₂ : Finset V) : Set V)) ∧
      oddCycleCount (G.induce ((H₁ ∪ H₂ : Finset V) : Set V)) =
        oddCycleCount (G.induce (H₂ : Set V)) + 1 := by
  obtain ⟨u₀, C₀, hC₀_cyc, hC₀_odd⟩ := hasOddCycle_iff.mp hodd
  obtain ⟨e₁, e₂, u₁, u₂, hu₁H, hu₂H, hne12, rfl, rfl, he1C, he2C, hru₁, hru₂, _⟩ :=
    oddCycle_in_insert_tree_two_edges hT hC₀_cyc
  have he1_mem : s(r, u₁) ∈ edgesBetween G H₁ H₂ :=
    mem_edgesBetween.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hru₁, u₁, hu₁H, r, hr, Sym2.eq_swap⟩
  have he2_mem : s(r, u₂) ∈ edgesBetween G H₁ H₂ :=
    mem_edgesBetween.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hru₂, u₂, hu₂H, r, hr, Sym2.eq_swap⟩
  have he_ne : s(r, u₁) ≠ s(r, u₂) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hne12 h2
    · exact G.loopless.irrefl u₂ (h1 ▸ hru₂)
  have hedges2 : edgesBetween G H₁ H₂ = {s(r, u₁), s(r, u₂)} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      rw [Finset.mem_insert, Finset.mem_singleton] at he
      exact he.elim (fun h => h ▸ he1_mem) (fun h => h ▸ he2_mem)
    · rw [Finset.card_pair he_ne, hcard2]
  constructor
  · intro heven
    obtain ⟨w, p, hp_cyc, hp_even⟩ := hasEvenCycle_iff.mp heven
    rcases cycle_in_union_of_two_edges_to_root hdisj hT hr hu₁H hu₂H hedges2 hC₀_cyc hp_cyc
      with hin2 | heq_edges
    · apply hno2
      rw [hasEvenCycle_iff]
      have hin2' : ∀ x ∈ (liftInduceWalk p).support, x ∈ (H₂ : Set V) := fun x hx =>
        Finset.mem_coe.mpr (hin2 x hx)
      exact ⟨⟨w.1, hin2' w.1 (liftInduceWalk p).start_mem_support⟩,
        restrictInduceWalk (liftInduceWalk p) hin2',
        restrictInduceWalk_isCycle (liftInduceWalk_isCycle hp_cyc) hin2',
        by rw [restrictInduceWalk_length, liftInduceWalk_length]; exact hp_even⟩
    · have hp_len : p.length = (liftInduceWalk p).edges.toFinset.card := by
        rw [List.toFinset_card_of_nodup (liftInduceWalk_isCycle hp_cyc).isTrail.edges_nodup,
          SimpleGraph.Walk.length_edges, liftInduceWalk_length]
      have hC0_len : C₀.length = (liftInduceWalk C₀).edges.toFinset.card := by
        rw [List.toFinset_card_of_nodup (liftInduceWalk_isCycle hC₀_cyc).isTrail.edges_nodup,
          SimpleGraph.Walk.length_edges, liftInduceWalk_length]
      have hlen_eq : p.length = C₀.length := by rw [hp_len, heq_edges, hC0_len]
      exact (Nat.not_even_iff_odd.mpr hC₀_odd) (hlen_eq ▸ hp_even)
  · let U : Finset V := H₁ ∪ H₂
    let mapU : Finset (Sym2 {x : V // x ∈ (U : Set V)}) → Finset (Sym2 V) :=
      Finset.image (Sym2.map Subtype.val)
    let map2 : Finset (Sym2 {x : V // x ∈ (H₂ : Set V)}) → Finset (Sym2 V) :=
      Finset.image (Sym2.map Subtype.val)
    have hmapU_inj : Function.Injective mapU := by
      intro s t hst
      ext e
      have hiff : Sym2.map Subtype.val e ∈ mapU s ↔ Sym2.map Subtype.val e ∈ mapU t := by rw [hst]
      simp only [mapU, Finset.mem_image] at hiff
      constructor
      · intro he
        obtain ⟨e', he', heq⟩ := hiff.mp ⟨e, he, rfl⟩
        exact (Sym2.map.injective Subtype.val_injective heq) ▸ he'
      · intro he
        obtain ⟨e', he', heq⟩ := hiff.mpr ⟨e, he, rfl⟩
        exact (Sym2.map.injective Subtype.val_injective heq) ▸ he'
    have hmap2_inj : Function.Injective map2 := by
      intro s t hst
      ext e
      have hiff : Sym2.map Subtype.val e ∈ map2 s ↔ Sym2.map Subtype.val e ∈ map2 t := by rw [hst]
      simp only [map2, Finset.mem_image] at hiff
      constructor
      · intro he
        obtain ⟨e', he', heq⟩ := hiff.mp ⟨e, he, rfl⟩
        exact (Sym2.map.injective Subtype.val_injective heq) ▸ he'
      · intro he
        obtain ⟨e', he', heq⟩ := hiff.mpr ⟨e, he, rfl⟩
        exact (Sym2.map.injective Subtype.val_injective heq) ▸ he'
    let E₀ : Finset (Sym2 V) := (liftInduceWalk C₀).edges.toFinset
    have hset_eq : mapU '' oddCycleEdgeSets (G.induce (U : Set V)) =
        insert E₀ (map2 '' oddCycleEdgeSets (G.induce (H₂ : Set V))) := by
      ext E
      simp only [Set.mem_image, Set.mem_insert_iff, mem_oddCycleEdgeSets]
      constructor
      · rintro ⟨Es, ⟨w, p, hp_cyc, hp_odd, rfl⟩, rfl⟩
        have hmap_eq : mapU p.edges.toFinset = (liftInduceWalk p).edges.toFinset := by
          ext e
          simp only [mapU, Finset.mem_image, List.mem_toFinset, liftInduceWalk_edges, List.mem_map]
        rw [hmap_eq]
        rcases cycle_in_union_of_two_edges_to_root hdisj hT hr hu₁H hu₂H hedges2 hC₀_cyc hp_cyc
          with hin2 | heq
        · right
          have hin2' : ∀ x ∈ (liftInduceWalk p).support, x ∈ (H₂ : Set V) := fun x hx =>
            Finset.mem_coe.mpr (hin2 x hx)
          let q := restrictInduceWalk (liftInduceWalk p) hin2'
          refine ⟨q.edges.toFinset, ⟨_, q,
            restrictInduceWalk_isCycle (liftInduceWalk_isCycle hp_cyc) hin2',
            by rw [restrictInduceWalk_length, liftInduceWalk_length]; exact hp_odd, rfl⟩, ?_⟩
          ext e
          have hq_edges : q.edges.map (Sym2.map Subtype.val) = (liftInduceWalk p).edges := by
            rw [← liftInduceWalk_edges, lift_restrictInduceWalk]
          simp only [map2, Finset.mem_image, List.mem_toFinset, ← List.mem_map, hq_edges]
        · exact Or.inl heq
      · rintro (rfl | ⟨E2, ⟨w, q, hq_cyc, hq_odd, rfl⟩, rfl⟩)
        · have hsubU : ∀ x ∈ (liftInduceWalk C₀).support, x ∈ (U : Set V) := by
            intro x hx
            rw [liftInduceWalk_support, List.mem_map] at hx
            obtain ⟨y, _, rfl⟩ := hx
            have hy : y.1 = r ∨ y.1 ∈ H₁ := by
              simpa [Finset.mem_coe] using Set.mem_insert_iff.mp y.2
            rcases hy with hyr | hy1
            · rw [hyr]; exact Finset.mem_coe.mpr (Finset.mem_union_right _ hr)
            · exact Finset.mem_coe.mpr (Finset.mem_union_left _ hy1)
          let p₀ := restrictInduceWalk (liftInduceWalk C₀) hsubU
          refine ⟨p₀.edges.toFinset, ⟨_, p₀,
            restrictInduceWalk_isCycle (liftInduceWalk_isCycle hC₀_cyc) hsubU,
            by rw [restrictInduceWalk_length, liftInduceWalk_length]; exact hC₀_odd, rfl⟩, ?_⟩
          ext e
          have hp0_edges : p₀.edges.map (Sym2.map Subtype.val) = (liftInduceWalk C₀).edges := by
            rw [← liftInduceWalk_edges, lift_restrictInduceWalk]
          simp only [mapU, E₀, Finset.mem_image, List.mem_toFinset, ← List.mem_map, hp0_edges]
        · have hsubU : ∀ x ∈ (liftInduceWalk q).support, x ∈ (U : Set V) := by
            intro x hx
            rw [liftInduceWalk_support, List.mem_map] at hx
            obtain ⟨y, _, rfl⟩ := hx
            exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp y.2))
          let p2 := restrictInduceWalk (liftInduceWalk q) hsubU
          refine ⟨p2.edges.toFinset, ⟨_, p2,
            restrictInduceWalk_isCycle (liftInduceWalk_isCycle hq_cyc) hsubU,
            by rw [restrictInduceWalk_length, liftInduceWalk_length]; exact hq_odd, rfl⟩, ?_⟩
          ext e
          have hp2_edges :
              p2.edges.map (Sym2.map Subtype.val) = q.edges.map (Sym2.map Subtype.val) := by
            rw [← liftInduceWalk_edges, lift_restrictInduceWalk, liftInduceWalk_edges]
          simp only [mapU, map2, Finset.mem_image, List.mem_toFinset, ← List.mem_map, hp2_edges]
    have hE0_notMem : E₀ ∉ map2 '' oddCycleEdgeSets (G.induce (H₂ : Set V)) := by
      rintro ⟨E2, hE2, hEq⟩
      obtain ⟨w, q, _, _, rfl⟩ := mem_oddCycleEdgeSets.mp hE2
      have he1_in : s(r, u₁) ∈ E₀ := List.mem_toFinset.mpr he1C
      rw [← hEq] at he1_in
      simp only [map2, Finset.mem_image] at he1_in
      obtain ⟨e', _, he'eq⟩ := he1_in
      refine Sym2.ind (fun a b hab => ?_) e' he'eq
      have ha2 : a.1 ∈ H₂ := Finset.mem_coe.mp a.2
      have hb2 : b.1 ∈ H₂ := Finset.mem_coe.mp b.2
      change s(a.1, b.1) = s(r, u₁) at hab
      rw [Sym2.eq_iff] at hab
      rcases hab with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Finset.disjoint_left.mp hdisj hu₁H (h2 ▸ hb2)
      · exact Finset.disjoint_left.mp hdisj hu₁H (h1 ▸ ha2)
    rw [oddCycleCount_eq_ncard, oddCycleCount_eq_ncard]
    have h1 : (oddCycleEdgeSets (G.induce (U : Set V))).ncard =
        (mapU '' oddCycleEdgeSets (G.induce (U : Set V))).ncard :=
      (Set.ncard_image_of_injective _ hmapU_inj).symm
    have h2 : (oddCycleEdgeSets (G.induce (H₂ : Set V))).ncard =
        (map2 '' oddCycleEdgeSets (G.induce (H₂ : Set V))).ncard :=
      (Set.ncard_image_of_injective _ hmap2_inj).symm
    rw [h1, hset_eq, Set.ncard_insert_of_notMem hE0_notMem (Set.toFinite _), ← h2]

/-- **Exact Merge Criterion for Theorems 2 and 3**:
In a tree-bipartite decomposition `H`, if the suffix `G[H_{≥ k}]` has no even cycle and
`k > 0` with `H[k - 1]` an IOC tree, then `G[H_{≥ k - 1}]` has no even cycle if and only if
`|E_G(H[k - 1], H_{≥ k})| = 2`. -/
theorem IsTreeBipartiteDecomp.not_hasEvenCycle_merge_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : List (Finset V)} (hH : IsTreeBipartiteDecomp G H) {k : ℕ}
    (hk0 : 0 < k) (hk : k < H.length)
    (hno_tail : ¬ HasEvenCycle (G.induce (suffixVerts H k : Set V)))
    (hioc : IsIOCTree G H (k - 1) (by omega)) :
    ¬ HasEvenCycle (G.induce (suffixVerts H (k - 1) : Set V)) ↔
      (edgesBetween G (H[k - 1]'(by omega)) (suffixVerts H k)).card = 2 := by
  have hk1 : k - 1 < H.length := by omega
  have hsucc : (k - 1) + 1 = k := by omega
  have hsuff_eq : suffixVerts H (k - 1) = H[k - 1]'hk1 ∪ suffixVerts H k := by
    rw [suffixVerts_eq_union hk1, strictSuffixVerts_eq, hsucc]
  have hdisj : Disjoint (H[k - 1]'hk1) (suffixVerts H k) := by
    simpa [strictSuffixVerts_eq, hsucc] using hH.disjoint_strictSuffixVerts hk1
  obtain ⟨_, hT, r, hr_str, hodd⟩ := isIOCTree_iff.mp hioc
  have hr : r ∈ suffixVerts H k := by simpa [strictSuffixVerts_eq, hsucc] using hr_str
  have hge2 : 2 ≤ (edgesBetween G (H[k - 1]'hk1) (suffixVerts H k)).card := by
    obtain ⟨u₀, C, hC_cyc, _⟩ := hasOddCycle_iff.mp hodd
    obtain ⟨e₁, e₂, u₁, u₂, hu₁, hu₂, hne12, rfl, rfl, _, _, hru₁, hru₂, _⟩ :=
      oddCycle_in_insert_tree_two_edges hT hC_cyc
    have he1 : s(r, u₁) ∈ edgesBetween G (H[k - 1]'hk1) (suffixVerts H k) :=
      mem_edgesBetween.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hru₁, u₁, hu₁, r, hr, Sym2.eq_swap⟩
    have he2 : s(r, u₂) ∈ edgesBetween G (H[k - 1]'hk1) (suffixVerts H k) :=
      mem_edgesBetween.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hru₂, u₂, hu₂, r, hr, Sym2.eq_swap⟩
    have hne : s(r, u₁) ≠ s(r, u₂) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne12 h2
      · exact G.loopless.irrefl u₂ (h1 ▸ hru₂)
    calc 2 = ({s(r, u₁), s(r, u₂)} : Finset (Sym2 V)).card := (Finset.card_pair hne).symm
      _ ≤ (edgesBetween G (H[k - 1]'hk1) (suffixVerts H k)).card :=
        Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨he1, Finset.singleton_subset_iff.mpr he2⟩)
  rw [hsuff_eq]
  constructor
  · intro hno
    by_contra hne2
    have hthree : 3 ≤ (edgesBetween G (H[k - 1]'hk1) (suffixVerts H k)).card := by omega
    exact hno (hasEvenCycle_of_tree_plus_three_edges hdisj hT (hH.connected_suffix k hk) hr hodd
      hthree)
  · intro hcard2
    exact (not_hasEvenCycle_and_oddCycleCount_union_of_two_edges hdisj hT hno_tail hr hodd
      hcard2).1

/-- Structure of a tree-bipartite decomposition of a suffix `G[H_{≥ k}]` with no even cycles:
every non-final component `i ≥ k` is an IOC tree with exactly `2` edges to `H_{> i}`, the last
component is a tree, `oddCycleCount G[H_{≥ k}] = H.length - 1 - k`, and
`|E(G[H_{≥ k}])| + 1 = |V(G[H_{≥ k}])| + (H.length - 1 - k)`. -/
theorem IsTreeBipartiteDecomp.evenCycleFree_suffix_structure {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : List (Finset V)} (hH : IsTreeBipartiteDecomp G H) :
    ∀ k, (hk : k < H.length) →
      ¬ HasEvenCycle (G.induce (suffixVerts H k : Set V)) →
      (∀ i, k ≤ i → (hi : i + 1 < H.length) →
        IsIOCTree G H i (Nat.lt_of_succ_lt hi) ∧
          (edgesBetween G (H[i]'(Nat.lt_of_succ_lt hi)) (strictSuffixVerts H i)).card = 2) ∧
      (G.induce (H[H.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hH.ne_nil) Nat.one_pos) :
          Set V)).IsTree ∧
      oddCycleCount (G.induce (suffixVerts H k : Set V)) = H.length - 1 - k ∧
      iocCountFrom G H k = H.length - 1 - k ∧
      (G.induce (suffixVerts H k : Set V)).edgeFinset.card + 1 =
        (suffixVerts H k).card + (H.length - 1 - k) := by
  suffices h : ∀ d k, (hk : k < H.length) → H.length - 1 - k = d →
      ¬ HasEvenCycle (G.induce (suffixVerts H k : Set V)) →
      (∀ i, k ≤ i → (hi : i + 1 < H.length) →
        IsIOCTree G H i (Nat.lt_of_succ_lt hi) ∧
          (edgesBetween G (H[i]'(Nat.lt_of_succ_lt hi)) (strictSuffixVerts H i)).card = 2) ∧
      (G.induce (H[H.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hH.ne_nil) Nat.one_pos) :
          Set V)).IsTree ∧
      oddCycleCount (G.induce (suffixVerts H k : Set V)) = d ∧
      iocCountFrom G H k = d ∧
      (G.induce (suffixVerts H k : Set V)).edgeFinset.card + 1 = (suffixVerts H k).card + d by
    intro k hk hno; exact h (H.length - 1 - k) k hk rfl hno
  intro d
  induction d with
  | zero =>
    intro k hk hd hno
    have hk_last : k = H.length - 1 := by omega
    have hsuff : suffixVerts H k = H[k]'hk := by
      rw [suffixVerts_eq_union hk, strictSuffixVerts_eq, suffixVerts_of_length_le (by omega),
        Finset.union_empty]
    have hlast_tree : (G.induce (H[H.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hH.ne_nil)
        Nat.one_pos) : Set V)).IsTree := by
      rcases hH.last_cb_or_tree with hcb | htree
      · exfalso
        have hev := hcb.hasEvenCycle
        have heq : H[H.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hH.ne_nil) Nat.one_pos) =
            suffixVerts H k := by rw [hsuff]; congr 1; omega
        exact hno (heq ▸ hev)
      · exact htree
    have hk_tree : (G.induce (suffixVerts H k : Set V)).IsTree := by
      have heq : suffixVerts H k =
          H[H.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hH.ne_nil) Nat.one_pos) := by
        rw [hsuff]; congr 1
      exact heq ▸ hlast_tree
    refine ⟨fun i hik hi => by omega, hlast_tree, ?_, ?_, ?_⟩
    · rw [oddCycleCount_eq_ncard]
      have hempty : oddCycleEdgeSets (G.induce (suffixVerts H k : Set V)) = ∅ := by
        ext E
        simp only [mem_oddCycleEdgeSets, Set.mem_empty_iff_false, iff_false]
        rintro ⟨u, p, hp_cyc, _, _⟩
        exact hk_tree.isAcyclic p hp_cyc
      rw [hempty, Set.ncard_empty]
    · classical
      rw [iocCountFrom_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ ⟨hkj, hioc⟩
      have := (isIOCTree_iff.mp hioc).1
      omega
    · have hcard := hk_tree.card_edgeFinset
      simpa using hcard
  | succ d ih =>
    intro k hk hd hno
    have hk_lt : k + 1 < H.length := by omega
    have hsub_tail : (suffixVerts H (k + 1) : Set V) ⊆ (suffixVerts H k : Set V) := by
      intro x hx
      rw [Finset.mem_coe, suffixVerts_eq_union hk, strictSuffixVerts_eq]
      exact Finset.mem_union_right _ (Finset.mem_coe.mp hx)
    have hno_tail : ¬ HasEvenCycle (G.induce (suffixVerts H (k + 1) : Set V)) := fun h =>
      hno (hasEvenCycle_induce_mono hsub_tail h)
    obtain ⟨hall_tail, hlast_tree, hodd_tail, hioc_tail, hedge_tail⟩ :=
      ih (k + 1) hk_lt (by omega) hno_tail
    have hioc_k : IsIOCTree G H k hk := by
      rcases hH.init_ioc_or_cb k hk_lt with hioc | hcb
      · exact hioc
      · exfalso
        have hsub_k : (H[k]'hk : Set V) ⊆ (suffixVerts H k : Set V) := by
          intro x hx
          rw [Finset.mem_coe, suffixVerts_eq_union hk]
          exact Finset.mem_union_left _ (Finset.mem_coe.mp hx)
        exact hno (hasEvenCycle_induce_mono hsub_k hcb.hasEvenCycle)
    have hcard2 : (edgesBetween G (H[k]'hk) (strictSuffixVerts H k)).card = 2 := by
      have hm := hH.not_hasEvenCycle_merge_iff (k := k + 1) (Nat.succ_pos k) hk_lt hno_tail
        (by simpa using hioc_k)
      simpa [strictSuffixVerts_eq] using hm.mp (by simpa using hno)
    have hdisj : Disjoint (H[k]'hk) (suffixVerts H (k + 1)) := by
      simpa [strictSuffixVerts_eq] using hH.disjoint_strictSuffixVerts hk
    obtain ⟨_, hTk, r, hr_str, hodd_k⟩ := isIOCTree_iff.mp hioc_k
    have hr : r ∈ suffixVerts H (k + 1) := by simpa [strictSuffixVerts_eq] using hr_str
    have hsuff_eq : suffixVerts H k = H[k]'hk ∪ suffixVerts H (k + 1) := by
      rw [suffixVerts_eq_union hk, strictSuffixVerts_eq]
    have hodd_step := (not_hasEvenCycle_and_oddCycleCount_union_of_two_edges hdisj hTk hno_tail hr
      hodd_k (by simpa [strictSuffixVerts_eq] using hcard2)).2
    refine ⟨?_, hlast_tree, ?_, ?_, ?_⟩
    · intro i hki hi
      rcases eq_or_lt_of_le hki with rfl | hlt
      · exact ⟨hioc_k, hcard2⟩
      · exact hall_tail i (Nat.succ_le_of_lt hlt) hi
    · rw [hsuff_eq, hodd_step, hodd_tail]
    · classical
      rw [iocCountFrom_eq_card_filter] at hioc_tail
      rw [iocCountFrom_eq_card_filter]
      let kFin : Fin H.length := ⟨k, hk⟩
      have hfilt : (Finset.univ.filter fun j : Fin H.length =>
            k ≤ j.val ∧ IsIOCTree G H j.val j.isLt) =
          insert kFin (Finset.univ.filter fun j : Fin H.length =>
            k + 1 ≤ j.val ∧ IsIOCTree G H j.val j.isLt) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, kFin,
          Fin.ext_iff]
        constructor
        · rintro ⟨hkj, hj⟩
          rcases eq_or_lt_of_le hkj with h | h
          · exact Or.inl h.symm
          · exact Or.inr ⟨Nat.succ_le_of_lt h, hj⟩
        · rintro (rfl | ⟨hkj, hj⟩)
          · exact ⟨le_rfl, hioc_k⟩
          · exact ⟨by omega, hj⟩
      have hnotmem : kFin ∉ Finset.univ.filter fun j : Fin H.length =>
          k + 1 ≤ j.val ∧ IsIOCTree G H j.val j.isLt := by
        simp [kFin]
      rw [hfilt, Finset.card_insert_of_notMem hnotmem, hioc_tail]
    · have hTk_edges : (G.induce (H[k]'hk : Set V)).edgeFinset.card + 1 = (H[k]'hk).card := by
        simpa using hTk.card_edgeFinset
      have hcard_union :
          (suffixVerts H k).card = (H[k]'hk).card + (suffixVerts H (k + 1)).card := by
        rw [hsuff_eq, Finset.card_union_of_disjoint hdisj]
      let S := suffixVerts H (k + 1)
      let U := H[k]'hk ∪ S
      let eIn (A : Finset V) : Finset (Sym2 V) :=
        G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ A
      have hcard_ind : ∀ A : Finset V, (G.induce (A : Set V)).edgeFinset.card = (eIn A).card := by
        intro A
        refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
        · intro e he
          refine Sym2.ind (fun a b hab => ?_) e he
          change s(a.1, b.1) ∈ eIn A
          have hab' : G.Adj a.1 b.1 := SimpleGraph.mem_edgeFinset.mp hab
          simp only [eIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
          refine ⟨hab', fun v hv => ?_⟩
          rw [Sym2.mem_iff] at hv
          exact hv.elim (fun h => h ▸ Finset.mem_coe.mp a.2)
            (fun h => h ▸ Finset.mem_coe.mp b.2)
        · intro e₁ _ e₂ _ heq
          exact Sym2.map.injective Subtype.val_injective heq
        · intro e he
          refine Sym2.ind (fun a b hab => ?_) e he
          simp only [eIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hab
          have haA : a ∈ A := hab.2 a (Sym2.mem_mk_left a b)
          have hbA : b ∈ A := hab.2 b (Sym2.mem_mk_right a b)
          refine ⟨s(⟨a, Finset.mem_coe.mpr haA⟩, ⟨b, Finset.mem_coe.mpr hbA⟩), ?_, rfl⟩
          exact SimpleGraph.mem_edgeFinset.mpr hab.1
      have heU_eq : eIn U = eIn (H[k]'hk) ∪ eIn S ∪ edgesBetween G (H[k]'hk) S := by
        ext e
        refine Sym2.ind (fun a b => ?_) e
        simp only [eIn, Finset.mem_union, Finset.mem_filter, mem_edgesBetween,
          SimpleGraph.mem_edgeFinset, U]
        constructor
        · rintro ⟨hab, hmem⟩
          have ha := hmem a (Sym2.mem_mk_left a b)
          have hb := hmem b (Sym2.mem_mk_right a b)
          rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
          · left; left; refine ⟨hab, fun v hv => ?_⟩
            rw [Sym2.mem_iff] at hv; exact hv.elim (· ▸ ha1) (· ▸ hb1)
          · right; exact ⟨hab, a, ha1, b, hb2, rfl⟩
          · right; exact ⟨hab, b, hb1, a, ha2, Sym2.eq_swap⟩
          · left; right; refine ⟨hab, fun v hv => ?_⟩
            rw [Sym2.mem_iff] at hv; exact hv.elim (· ▸ ha2) (· ▸ hb2)
        · rintro ((⟨hab, h1⟩ | ⟨hab, h2⟩) | ⟨hab, x, hx, y, hy, heq⟩)
          · exact ⟨hab, fun v hv => Or.inl (h1 v hv)⟩
          · exact ⟨hab, fun v hv => Or.inr (h2 v hv)⟩
          · refine ⟨hab, fun v hv => ?_⟩
            rw [heq, Sym2.mem_iff] at hv
            exact hv.elim (fun h => Or.inl (h ▸ hx)) (fun h => Or.inr (h ▸ hy))
      have hd12 : Disjoint (eIn (H[k]'hk)) (eIn S) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        refine Sym2.ind (fun a b h1' h2' => ?_) e h1 h2
        exact Finset.disjoint_left.mp hdisj
          ((Finset.mem_filter.mp h1').2 a (Sym2.mem_mk_left a b))
          ((Finset.mem_filter.mp h2').2 a (Sym2.mem_mk_left a b))
      have hd12_3 : Disjoint (eIn (H[k]'hk) ∪ eIn S) (edgesBetween G (H[k]'hk) S) := by
        rw [Finset.disjoint_left]
        intro e h12 h3
        rw [mem_edgesBetween] at h3
        obtain ⟨_, x, hx, y, hy, rfl⟩ := h3
        rw [Finset.mem_union] at h12
        rcases h12 with h1 | h2
        · exact Finset.disjoint_left.mp hdisj
            ((Finset.mem_filter.mp h1).2 y (Sym2.mem_mk_right x y)) hy
        · exact Finset.disjoint_left.mp hdisj hx
            ((Finset.mem_filter.mp h2).2 x (Sym2.mem_mk_left x y))
      have hcard2_S : (edgesBetween G (H[k]'hk) S).card = 2 := by
        simpa [S, strictSuffixVerts_eq] using hcard2
      have hedge_sum : (G.induce (suffixVerts H k : Set V)).edgeFinset.card =
          (G.induce (H[k]'hk : Set V)).edgeFinset.card +
            (G.induce (suffixVerts H (k + 1) : Set V)).edgeFinset.card + 2 := by
        rw [hsuff_eq, hcard_ind U, heU_eq, Finset.card_union_of_disjoint hd12_3,
          Finset.card_union_of_disjoint hd12, ← hcard_ind (H[k]'hk), ← hcard_ind S, hcard2_S]
      omega

/-- Exact edge count, odd-cycle count, and maximum cut size `mc(G) = |E(G)| - y = |V| - 1` for
any connected graph without even cycles that admits a tree-bipartite decomposition `H`. -/
theorem IsTreeBipartiteDecomp.maxCut_eq_of_not_hasEvenCycle {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : List (Finset V)} (hH : IsTreeBipartiteDecomp G H)
    (hconn : G.Connected) (hno : ¬ HasEvenCycle G) :
    oddCycleCount G = H.length - 1 ∧
      iocCount G H = H.length - 1 ∧
      G.edgeFinset.card + 1 = Fintype.card V + oddCycleCount G ∧
      maxCut G = G.edgeFinset.card - oddCycleCount G ∧
      maxCut G = Fintype.card V - 1 := by
  have hpos : 0 < H.length := List.length_pos_of_ne_nil hH.ne_nil
  have hs0 : suffixVerts H 0 = Finset.univ := hH.suffixVerts_zero
  have hno0 : ¬ HasEvenCycle (G.induce (suffixVerts H 0 : Set V)) := by
    intro h
    obtain ⟨u, p, hp_cyc, hp_even⟩ := hasEvenCycle_iff.mp h
    exact hno (hasEvenCycle_iff.mpr ⟨u.1, liftInduceWalk p, liftInduceWalk_isCycle hp_cyc,
      by simpa [liftInduceWalk_length] using hp_even⟩)
  obtain ⟨_, _, hodd0, hioc0, hedge0⟩ := hH.evenCycleFree_suffix_structure 0 hpos hno0
  have hedge_iso : (G.induce (suffixVerts H 0 : Set V)).edgeFinset.card = G.edgeFinset.card := by
    refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      refine Sym2.ind (fun a b hab => ?_) e he
      have hab' : G.Adj a.1 b.1 := SimpleGraph.mem_edgeFinset.mp hab
      exact SimpleGraph.mem_edgeFinset.mpr hab'
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      refine Sym2.ind (fun a b hab => ?_) e he
      have hab' : G.Adj a b := SimpleGraph.mem_edgeFinset.mp hab
      refine ⟨s(⟨a, by simp [hs0]⟩, ⟨b, by simp [hs0]⟩), ?_, rfl⟩
      exact SimpleGraph.mem_edgeFinset.mpr hab'
  have hodd_iso : oddCycleCount (G.induce (suffixVerts H 0 : Set V)) = oddCycleCount G := by
    let map0 : Finset (Sym2 {x : V // x ∈ (suffixVerts H 0 : Set V)}) → Finset (Sym2 V) :=
      Finset.image (Sym2.map Subtype.val)
    have hmap_inj : Function.Injective map0 := by
      intro s t hst
      ext e
      have hiff : Sym2.map Subtype.val e ∈ map0 s ↔ Sym2.map Subtype.val e ∈ map0 t := by rw [hst]
      simp only [map0, Finset.mem_image] at hiff
      constructor
      · intro he
        obtain ⟨e', he', heq⟩ := hiff.mp ⟨e, he, rfl⟩
        exact (Sym2.map.injective Subtype.val_injective heq) ▸ he'
      · intro he
        obtain ⟨e', he', heq⟩ := hiff.mpr ⟨e, he, rfl⟩
        exact (Sym2.map.injective Subtype.val_injective heq) ▸ he'
    have himg : map0 '' oddCycleEdgeSets (G.induce (suffixVerts H 0 : Set V)) =
        oddCycleEdgeSets G := by
      ext E
      simp only [Set.mem_image, mem_oddCycleEdgeSets]
      constructor
      · rintro ⟨E0, ⟨u, p, hp_cyc, hp_odd, rfl⟩, rfl⟩
        refine ⟨u.1, liftInduceWalk p, liftInduceWalk_isCycle hp_cyc,
          by simpa [liftInduceWalk_length] using hp_odd, ?_⟩
        ext e
        simp only [map0, Finset.mem_image, List.mem_toFinset, liftInduceWalk_edges, List.mem_map]
      · rintro ⟨u, p, hp_cyc, hp_odd, rfl⟩
        have hsub : ∀ x ∈ p.support, x ∈ (suffixVerts H 0 : Set V) := fun _ _ => by simp [hs0]
        let q := restrictInduceWalk p hsub
        refine ⟨q.edges.toFinset, ⟨_, q, restrictInduceWalk_isCycle hp_cyc hsub,
          by rw [restrictInduceWalk_length]; exact hp_odd, rfl⟩, ?_⟩
        ext e
        have hq_edges : q.edges.map (Sym2.map Subtype.val) = p.edges := by
          rw [← liftInduceWalk_edges, lift_restrictInduceWalk]
        simp only [map0, Finset.mem_image, List.mem_toFinset, ← List.mem_map, hq_edges]
    rw [oddCycleCount_eq_ncard, oddCycleCount_eq_ncard, ← himg,
      Set.ncard_image_of_injective _ hmap_inj]
  have hodd_eq : oddCycleCount G = H.length - 1 := by rw [← hodd_iso, hodd0]; omega
  have hioc_eq : iocCount G H = H.length - 1 := by
    rw [iocCount_eq_iocCountFrom_zero, hioc0]; omega
  have hedge_eq : G.edgeFinset.card + 1 = Fintype.card V + oddCycleCount G := by
    rw [← hedge_iso, hedge0, hs0, Finset.card_univ, hodd_eq]
    omega
  have hmc_le : maxCut G + iocCount G H ≤ G.edgeFinset.card := hH.maxCut_add_iocCount_le
  have hmc_ge : Fintype.card V - 1 ≤ maxCut G := card_sub_one_le_maxCut_of_connected hconn
  refine ⟨hodd_eq, hioc_eq, hedge_eq, ?_, ?_⟩ <;> omega

end EvenCycleFreeMerge

end Papers.arxiv_2202_13727
