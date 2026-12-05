module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Collin, "How to find all connections
   in the Pantelides algorithm for delay differential-algebraic equations", arXiv:2202.01772,
   https://arxiv.org/abs/2202.01772. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01772.ArborescenceCriteria
public import Papers.arxiv_2202_01772.ShiftingGraph

/-!
# Connections, Connection Graph, and Equivalence Theorem

Formalizes the main structural definitions and theorems of Section 3 of Daniel Collin,
*How to find all connections in the Pantelides algorithm for delay differential-algebraic
equations* (`arXiv:2202.01772`), establishing the bijection between connections for an exposed
equation node $F_j$ with respect to a matching $\mathcal{M}$ and spanning arborescences
rooted at $F_j$ in the connection graph $H = (V_H, E_H)$.

## Main declarations

- `IsConnection`: Definition 3.1 of a connection $\mathcal{C}$ for an exposed
  equation node $F_j$ with respect to a matching $\mathcal{M}$.
- `ConnectionVertex`, `connectionRoot`, `connectionDigraph`: Definition 3.2
  of the connection graph $H = (V_H, E_H)$ on $V_H = C_{F_j} \dot\cup \{F_j\}$.
- `unique_matchedVar_of_edge`, `matchedVarOfEdge`: Remark 3.3 reconstructing
  the unique matched variable node $v_k$ associated with an arc $(F_i, F_\ell) \in E_H$.
- `connectionToArcSet`, `arborescenceToConnection`,
  `isSpanningArborescence_connectionToArcSet`, `isConnection_arborescenceToConnection`,
  `connectionEquivArborescence`: Theorem 3.8 proving the bidirectional
  equivalence between connections $\mathcal{C}$ and spanning arborescences $\mathcal{H} \subseteq H$
  rooted at $F_j$.
- `corollary_connection_cycle_free`: Corollary 3.9 proving that every
  connection is cycle-free.

## Source correspondence

Compiled source `Paper_Daniel_Collin.tex` (`arXiv:2202.01772`):
- : `IsConnection`.
- : `ConnectionVertex`, `connectionRoot`, `connectionDigraph`.
- : `unique_matchedVar_of_edge`, `matchedVarOfEdge`.
- : `connectionToArcSet`, `arborescenceToConnection`,
  `isSpanningArborescence_connectionToArcSet`, `isConnection_arborescenceToConnection`,
  `connectionEquivArborescence`.
- : `corollary_connection_cycle_free`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Graph

namespace Papers.arxiv_2202_01772

section ConnectionGraphAndEquivalence

variable {V_E V_V : Type*}

/-- **Definition 3.1**: A set `C : Set (V_E × V_V × V_E)` of 2-step alternating
paths `(F_i, v_k, F_l)` is a **connection for `F_j` with respect to `M`** in `G` if:
1. every `(F_i, v_k, F_l) ∈ C` is a valid alternating step in `G` with `F_i ∈ C_{F_j} ∪ {F_j}`,
2. for every `F_l ∈ C_{F_j}`, there is a unique `(F_i, v_k)` such that `(F_i, v_k, F_l) ∈ C` (so
   each matching edge `{v_k, F_l} ∈ M` for `F_l ∈ C_{F_j}` occurs exactly once), and
3. every `F_l ∈ C_{F_j}` is reachable from `F_j` along directed steps in `C` (connectivity of the
   alternating steps starting at `F_j`). -/
def IsConnection (G : BipartiteGraph V_E V_V) (M : Set (V_E × V_V)) (F_j : V_E)
    (C : Set (V_E × V_V × V_E)) : Prop :=
  (∀ ⦃F_i F_l : V_E⦄ ⦃v_k : V_V⦄, (F_i, v_k, F_l) ∈ C →
    IsAltStep G M F_i v_k F_l ∧ (F_i ∈ reachableEquations G M F_j ∨ F_i = F_j)) ∧
  (∀ F_l ∈ reachableEquations G M F_j, ∃! p : V_E × V_V, (p.1, p.2, F_l) ∈ C) ∧
  (∀ F_l ∈ reachableEquations G M F_j,
    Relation.TransGen (fun a b ↦ ∃ v : V_V, (a, v, b) ∈ C) F_j F_l)

/-- **Definition 3.2**: The vertex set $V_H = C_{F_j} \dot\cup \{F_j\}$
of the connection graph for `F_j` with respect to `M` in `G`. -/
abbrev ConnectionVertex (G : BipartiteGraph V_E V_V) (M : Set (V_E × V_V)) (F_j : V_E) : Type _ :=
  { F : V_E // F ∈ reachableEquations G M F_j ∨ F = F_j }

/-- The root vertex `⟨F_j, Or.inr rfl⟩` in `ConnectionVertex G M F_j`. -/
def connectionRoot (G : BipartiteGraph V_E V_V) (M : Set (V_E × V_V)) (F_j : V_E) :
    ConnectionVertex G M F_j :=
  ⟨F_j, Or.inr rfl⟩

/-- **Definition 3.2**: The **connection graph** $H = (V_H, E_H)$ for `F_j`
with respect to `M` in `G`, represented as a canonical `Digraph (ConnectionVertex G M F_j)` whose
directed edges `(F_i, F_l)` correspond to alternating steps `(F_i, v_k, F_l)`. -/
def connectionDigraph (G : BipartiteGraph V_E V_V) (M : Set (V_E × V_V)) (F_j : V_E) :
    Digraph (ConnectionVertex G M F_j) where
  Adj u w := ∃ v_k : V_V, IsAltStep G M u.1 v_k w.1

/-- Adjacency characterization in `connectionDigraph`. -/
@[simp, grind =]
theorem connectionDigraph_adj (G : BipartiteGraph V_E V_V) (M : Set (V_E × V_V)) (F_j : V_E)
    (u w : ConnectionVertex G M F_j) :
    (connectionDigraph G M F_j).Adj u w ↔ ∃ v_k : V_V, IsAltStep G M u.1 v_k w.1 := Iff.rfl

/-- **Remark 3.3**: Uniqueness of the variable node $v_k$ associated with any
directed edge `(u, w)` of `connectionDigraph G M F_j` when `M` is a matching. -/
theorem unique_matchedVar_of_edge {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)}
    (hM : G.IsMatching M) {F_j : V_E} {u w : ConnectionVertex G M F_j}
    (hadj : (connectionDigraph G M F_j).Adj u w) :
    ∃! v_k : V_V, IsAltStep G M u.1 v_k w.1 := by
  obtain ⟨v, hv⟩ := hadj
  exact ⟨v, hv, fun v' hv' ↦ hM.eq_of_left hv'.2 hv.2⟩

/-- **Remark 3.3**: Reconstruct the unique matched variable node $v_k$ from a
directed edge `(u, w)` in `connectionDigraph G M F_j`. -/
noncomputable def matchedVarOfEdge {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)}
    (hM : G.IsMatching M) {F_j : V_E} {u w : ConnectionVertex G M F_j}
    (hadj : (connectionDigraph G M F_j).Adj u w) : V_V :=
  (unique_matchedVar_of_edge hM hadj).choose

/-- Specification of `matchedVarOfEdge`: it yields the unique variable forming an alternating
step between `u.1` and `w.1`. -/
theorem matchedVarOfEdge_spec {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)}
    (hM : G.IsMatching M) {F_j : V_E} {u w : ConnectionVertex G M F_j}
    (hadj : (connectionDigraph G M F_j).Adj u w) :
    IsAltStep G M u.1 (matchedVarOfEdge hM hadj) w.1 :=
  (unique_matchedVar_of_edge hM hadj).choose_spec.1

/-- Uniqueness characterization for `matchedVarOfEdge`. -/
theorem matchedVarOfEdge_eq_of_isAltStep {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)}
    (hM : G.IsMatching M) {F_j : V_E} {u w : ConnectionVertex G M F_j}
    (hadj : (connectionDigraph G M F_j).Adj u w) {v : V_V} (hv : IsAltStep G M u.1 v w.1) :
    matchedVarOfEdge hM hadj = v :=
  ((unique_matchedVar_of_edge hM hadj).choose_spec.2 v hv).symm

/-- Map a finite connection `C : Finset (V_E × V_V × V_E)` to its underlying arc set in
`ConnectionVertex G M F_j × ConnectionVertex G M F_j`. -/
noncomputable def connectionToArcSet [DecidableEq V_E] {G : BipartiteGraph V_E V_V}
    {M : Set (V_E × V_V)} (hM : G.IsMatching M) {F_j : V_E} (hexp : IsExposed M F_j)
    (C : Finset (V_E × V_V × V_E)) :
    Finset (ConnectionVertex G M F_j × ConnectionVertex G M F_j) := by
  classical
  exact C.attach.filterMap
    (fun s ↦
      if h : IsAltStep G M s.1.1 s.1.2.1 s.1.2.2 ∧
          (s.1.1 ∈ reachableEquations G M F_j ∨ s.1.1 = F_j) then
        some (⟨s.1.1, h.2⟩,
          ⟨s.1.2.2, Or.inl (mem_reachableEquations_of_step hM hexp h.2 h.1)⟩)
      else none)
    (by
      intro a b x ha hb
      split_ifs at ha hb with ha' hb'
      · simp only [Option.mem_def, Option.some.injEq] at ha hb
        have h1 : a.1.1 = b.1.1 := congrArg (fun p ↦ p.1.1) (ha.trans hb.symm)
        have h2 : a.1.2.2 = b.1.2.2 := congrArg (fun p ↦ p.2.1) (ha.trans hb.symm)
        have hv : a.1.2.1 = b.1.2.1 := hM.eq_of_left ha'.1.2 (h2 ▸ hb'.1.2)
        ext
        · exact h1
        · exact hv
        · exact h2
      all_goals simp at ha hb)

/-- Reconstruct a connection `Finset (V_E × V_V × V_E)` from a subgraph `B` of
`connectionDigraph G M F_j` by inserting the unique matched variable `matchedVarOfEdge` into
each arc `(u, w) ∈ B`. -/
noncomputable def arborescenceToConnection
    {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)} (hM : G.IsMatching M) {F_j : V_E}
    (B : Finset (ConnectionVertex G M F_j × ConnectionVertex G M F_j)) :
    Finset (V_E × V_V × V_E) := by
  classical
  exact B.attach.filterMap
    (fun e ↦
      if h : (connectionDigraph G M F_j).Adj e.1.1 e.1.2 then
        some (e.1.1.1, matchedVarOfEdge hM h, e.1.2.1)
      else none)
    (by
      intro a b x ha hb
      split_ifs at ha hb with ha' hb'
      · simp only [Option.mem_def, Option.some.injEq] at ha hb
        have h1 : a.1.1 = b.1.1 := Subtype.ext (congrArg (fun t ↦ t.1) (ha.trans hb.symm))
        have h2 : a.1.2 = b.1.2 := Subtype.ext (congrArg (fun t ↦ t.2.2) (ha.trans hb.symm))
        ext <;> simp [h1, h2]
      all_goals simp at ha hb)

private theorem mem_connectionToArcSet_iff [DecidableEq V_E] {G : BipartiteGraph V_E V_V}
    {M : Set (V_E × V_V)} (hM : G.IsMatching M) {F_j : V_E} (hexp : IsExposed M F_j)
    (C : Finset (V_E × V_V × V_E)) (u w : ConnectionVertex G M F_j) :
    (u, w) ∈ connectionToArcSet hM hexp C ↔
      ∃ v : V_V, (u.1, v, w.1) ∈ C ∧ IsAltStep G M u.1 v w.1 ∧
        (u.1 ∈ reachableEquations G M F_j ∨ u.1 = F_j) := by
  unfold connectionToArcSet
  simp only [Finset.mem_filterMap, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨⟨a, b, c⟩, habc, hif⟩
    split_ifs at hif with hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at hif
    have hu : a = u.1 := congrArg Subtype.val hif.1
    have hw : c = w.1 := congrArg Subtype.val hif.2
    subst hu; subst hw
    exact ⟨b, habc, hcond.1, hcond.2⟩
  · rintro ⟨v, hvC, hstep, hu⟩
    refine ⟨(u.1, v, w.1), hvC, ?_⟩
    split_ifs with hcond
    · rfl
    · exact (hcond ⟨hstep, hu⟩).elim

/-- Membership characterization for `arborescenceToConnection`. -/
theorem mem_arborescenceToConnection_iff
    {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)} (hM : G.IsMatching M) {F_j : V_E}
    (B : Finset (ConnectionVertex G M F_j × ConnectionVertex G M F_j))
    (a : V_E) (v : V_V) (b : V_E) :
    (a, v, b) ∈ arborescenceToConnection hM B ↔
      ∃ (u w : ConnectionVertex G M F_j) (hadj : (connectionDigraph G M F_j).Adj u w),
        (u, w) ∈ B ∧ u.1 = a ∧ w.1 = b ∧ matchedVarOfEdge hM hadj = v := by
  unfold arborescenceToConnection
  simp only [Finset.mem_filterMap, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨⟨u, w⟩, huwB⟩, hif⟩
    split_ifs at hif with hadj
    simp only [Option.some.injEq, Prod.mk.injEq] at hif
    exact ⟨u, w, hadj, huwB, hif.1, hif.2.2, hif.2.1⟩
  · rintro ⟨u, w, hadj, huwB, rfl, rfl, rfl⟩
    refine ⟨⟨(u, w), huwB⟩, ?_⟩
    split_ifs with hadj'
    · rfl
    · exact (hadj' hadj).elim

/-- **Theorem 3.8 (, Forward Direction)**: If `C : Finset (V_E × V_V × V_E)` is a
connection for exposed `F_j` with respect to matching `M`, then `connectionToArcSet hM hexp C` is
a spanning arborescence of `connectionDigraph G M F_j` rooted at `connectionRoot G M F_j`. -/
theorem isSpanningArborescence_connectionToArcSet [Finite V_E] [DecidableEq V_E]
    {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)} (hM : G.IsMatching M) {F_j : V_E}
    (hexp : IsExposed M F_j) {C : Finset (V_E × V_V × V_E)}
    (hC : IsConnection G M F_j (C : Set (V_E × V_V × V_E))) :
    IsSpanningArborescence (connectionDigraph G M F_j) (connectionRoot G M F_j)
      (connectionToArcSet hM hexp C) := by
  classical
  let _ : Fintype V_E := Fintype.ofFinite V_E
  rw [isSpanningArborescence_iff_inDegree_and_reachable]
  have hmem_arc : ∀ (u w : ConnectionVertex G M F_j),
      (u, w) ∈ connectionToArcSet hM hexp C ↔ ∃ v : V_V, (u.1, v, w.1) ∈ C := by
    intro u w
    rw [mem_connectionToArcSet_iff]
    exact ⟨fun ⟨v, hvC, _⟩ ↦ ⟨v, hvC⟩,
      fun ⟨v, hvC⟩ ↦ ⟨v, hvC, (hC.1 hvC).1, (hC.1 hvC).2⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨v, hvC⟩ := (hmem_arc e.1 e.2).mp he
    exact ⟨v, (hC.1 hvC).1⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he her
    obtain ⟨v, hvC⟩ := (hmem_arc e.1 e.2).mp he
    have he2 : e.2.1 = F_j := congrArg Subtype.val her
    exact hexp v (he2 ▸ (hC.1 hvC).1.2)
  · intro w hwr
    have hw_ne : w.1 ≠ F_j := fun h ↦ hwr (Subtype.ext h)
    have hw_reach : w.1 ∈ reachableEquations G M F_j := w.2.resolve_right hw_ne
    obtain ⟨⟨fi, vk⟩, huniq_mem, huniq_all⟩ := hC.2.1 w.1 hw_reach
    have hfi_vh : fi ∈ reachableEquations G M F_j ∨ fi = F_j := (hC.1 huniq_mem).2
    let u₀ : ConnectionVertex G M F_j := ⟨fi, hfi_vh⟩
    rw [Finset.card_eq_one]
    refine ⟨(u₀, w), ?_⟩
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨heB, hew⟩ ↦ ?_, fun hfe ↦ hfe ▸ ⟨(hmem_arc u₀ w).mpr ⟨vk, huniq_mem⟩, rfl⟩⟩
    obtain ⟨v', hv'C⟩ := (hmem_arc e.1 e.2).mp heB
    have he2 : e.2 = w := hew
    have hv'_mem : (e.1.1, v', w.1) ∈ C := he2 ▸ hv'C
    have hpair : (e.1.1, v') = (fi, vk) := huniq_all (e.1.1, v') hv'_mem
    have he1 : e.1 = u₀ := Subtype.ext (congrArg Prod.fst hpair)
    ext <;> simp [he1, he2]
  · intro w
    by_cases hwr : w = connectionRoot G M F_j
    · subst hwr; exact Relation.ReflTransGen.refl
    · have hw_ne : w.1 ≠ F_j := fun h ↦ hwr (Subtype.ext h)
      have hw_reach : w.1 ∈ reachableEquations G M F_j := w.2.resolve_right hw_ne
      have htr := hC.2.2 w.1 hw_reach
      have haux : ∀ (x y : V_E), Relation.TransGen (fun a b ↦ ∃ v, (a, v, b) ∈ C) x y →
          ∀ (hx : x ∈ reachableEquations G M F_j ∨ x = F_j)
            (hy : y ∈ reachableEquations G M F_j ∨ y = F_j),
          Relation.ReflTransGen (fun u₁ u₂ ↦ (u₁, u₂) ∈ connectionToArcSet hM hexp C)
            ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y hxy
        induction hxy with
        | @single y' hstep =>
          intro hx hy
          obtain ⟨v, hvC⟩ := hstep
          exact Relation.ReflTransGen.single ((hmem_arc ⟨x, hx⟩ ⟨y', hy⟩).mpr ⟨v, hvC⟩)
        | @tail b c _ hstep ih =>
          intro hx hc
          obtain ⟨v, hvC⟩ := hstep
          have hb : b ∈ reachableEquations G M F_j ∨ b = F_j := (hC.1 hvC).2
          exact (ih hx hb).tail ((hmem_arc ⟨b, hb⟩ ⟨c, hc⟩).mpr ⟨v, hvC⟩)
      exact haux F_j w.1 htr (Or.inr rfl) w.2

/-- **Theorem 3.8 (, Backward Direction)**: If `B` is a spanning arborescence of
`connectionDigraph G M F_j` rooted at `connectionRoot G M F_j`, then
`arborescenceToConnection hM B` is a connection for `F_j` with respect to `M`. -/
theorem isConnection_arborescenceToConnection [Finite V_E] [DecidableEq V_E]
    {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)} (hM : G.IsMatching M) {F_j : V_E}
    (hexp : IsExposed M F_j)
    {B : Finset (ConnectionVertex G M F_j × ConnectionVertex G M F_j)}
    (hB : IsSpanningArborescence (connectionDigraph G M F_j) (connectionRoot G M F_j) B) :
    IsConnection G M F_j (arborescenceToConnection hM B : Set (V_E × V_V × V_E)) := by
  classical
  let _ : Fintype V_E := Fintype.ofFinite V_E
  refine ⟨?_, ?_, ?_⟩
  · intro Fi Fl vk hmem
    obtain ⟨u, w, hadj, _, rfl, rfl, rfl⟩ :=
      (mem_arborescenceToConnection_iff hM B Fi vk Fl).mp hmem
    exact ⟨matchedVarOfEdge_spec hM hadj, u.2⟩
  · intro Fl hFl
    let w : ConnectionVertex G M F_j := ⟨Fl, Or.inl hFl⟩
    have hwr : w ≠ connectionRoot G M F_j := by
      intro h
      have hval : Fl = F_j := congrArg Subtype.val h
      exact notMem_reachableEquations_self hexp (hval ▸ hFl)
    have hdeg1 : (B.filter fun e ↦ e.2 = w).card = 1 := by
      rw [← inDegree_arcSetToSigma]
      exact hB.2.inDegree_eq_one_of_ne hwr
    rw [Finset.card_eq_one] at hdeg1
    obtain ⟨⟨u₀, w₀⟩, he₀⟩ := hdeg1
    have hw₀_eq : w₀ = w := by
      have hmem0 : (u₀, w₀) ∈ B.filter fun e ↦ e.2 = w := by simp [he₀]
      exact (Finset.mem_filter.mp hmem0).2
    subst hw₀_eq
    have huwB : (u₀, w) ∈ B := by
      have hmem0 : (u₀, w) ∈ B.filter fun e ↦ e.2 = w := by simp [he₀]
      exact (Finset.mem_filter.mp hmem0).1
    have hadj₀ : (connectionDigraph G M F_j).Adj u₀ w := hB.1 (u₀, w) huwB
    refine ⟨(u₀.1, matchedVarOfEdge hM hadj₀),
      (mem_arborescenceToConnection_iff hM B u₀.1 (matchedVarOfEdge hM hadj₀) Fl).mpr
        ⟨u₀, w, hadj₀, huwB, rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨Fi, vk⟩ hmem
    obtain ⟨u', w', hadj', hu'w'B, hFi, hFl', hvk⟩ :=
      (mem_arborescenceToConnection_iff hM B Fi vk Fl).mp hmem
    have hw'_eq : w' = w := Subtype.ext hFl'
    subst hw'_eq
    have hmem' : (u', w) ∈ B.filter fun e ↦ e.2 = w := Finset.mem_filter.mpr ⟨hu'w'B, rfl⟩
    rw [he₀, Finset.mem_singleton] at hmem'
    have hu'_eq : u' = u₀ := congrArg Prod.fst hmem'
    subst hu'_eq
    ext
    · exact hFi.symm
    · exact hvk.symm
  · intro Fl hFl
    let w : ConnectionVertex G M F_j := ⟨Fl, Or.inl hFl⟩
    have hreach : Relation.ReflTransGen (fun u₁ u₂ ↦ (u₁, u₂) ∈ B)
        (connectionRoot G M F_j) w :=
      directedReachable_arcSetToSigma_iff.mp (hB.2.reachable w)
    have hne : connectionRoot G M F_j ≠ w := by
      intro h
      have hval : F_j = Fl := congrArg Subtype.val h
      exact notMem_reachableEquations_self hexp (hval.symm ▸ hFl)
    have haux : ∀ (u₁ u₂ : ConnectionVertex G M F_j),
        Relation.ReflTransGen (fun a b ↦ (a, b) ∈ B) u₁ u₂ → u₁ ≠ u₂ →
        Relation.TransGen (fun a b ↦ ∃ v, (a, v, b) ∈ arborescenceToConnection hM B) u₁.1 u₂.1 := by
      intro u₁ u₂ hrt
      induction hrt with
      | refl => intro hne'; exact (hne' rfl).elim
      | @tail b c hrb hbc ih =>
        intro _
        have hadj_bc : (connectionDigraph G M F_j).Adj b c := hB.1 (b, c) hbc
        have hstep_bc : ∃ v, (b.1, v, c.1) ∈ arborescenceToConnection hM B :=
          ⟨matchedVarOfEdge hM hadj_bc,
            (mem_arborescenceToConnection_iff hM B b.1 (matchedVarOfEdge hM hadj_bc) c.1).mpr
              ⟨b, c, hadj_bc, hbc, rfl, rfl, rfl⟩⟩
        by_cases hu₁b : u₁ = b
        · subst hu₁b
          exact Relation.TransGen.single hstep_bc
        · exact (ih hu₁b).tail hstep_bc
    exact haux (connectionRoot G M F_j) w hreach hne

/-- Round-trip identity: converting a finite connection `C` to an arborescence and back
yields `C`. -/
theorem arborescenceToConnection_connectionToArcSet [DecidableEq V_E]
    {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)} (hM : G.IsMatching M) {F_j : V_E}
    (hexp : IsExposed M F_j) {C : Finset (V_E × V_V × V_E)}
    (hC : IsConnection G M F_j (C : Set (V_E × V_V × V_E))) :
    arborescenceToConnection hM (connectionToArcSet hM hexp C) = C := by
  classical
  ext ⟨a, v, b⟩
  rw [mem_arborescenceToConnection_iff]
  constructor
  · rintro ⟨u, w, hadj, huw_arc, rfl, rfl, rfl⟩
    obtain ⟨v', hv'C, hstep', _⟩ := (mem_connectionToArcSet_iff hM hexp C u w).mp huw_arc
    have hv_eq : matchedVarOfEdge hM hadj = v' :=
      matchedVarOfEdge_eq_of_isAltStep hM hadj hstep'
    exact hv_eq ▸ hv'C
  · intro habc
    have hcond := hC.1 habc
    let u : ConnectionVertex G M F_j := ⟨a, hcond.2⟩
    let w : ConnectionVertex G M F_j :=
      ⟨b, Or.inl (mem_reachableEquations_of_step hM hexp hcond.2 hcond.1)⟩
    have hadj : (connectionDigraph G M F_j).Adj u w := ⟨v, hcond.1⟩
    refine ⟨u, w, hadj, ?_, rfl, rfl, matchedVarOfEdge_eq_of_isAltStep hM hadj hcond.1⟩
    exact (mem_connectionToArcSet_iff hM hexp C u w).mpr ⟨v, habc, hcond.1, hcond.2⟩

/-- Round-trip identity: converting a subgraph `B` of `connectionDigraph G M F_j` to a connection
and back yields `B`. -/
theorem connectionToArcSet_arborescenceToConnection [DecidableEq V_E]
    {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)} (hM : G.IsMatching M) {F_j : V_E}
    (hexp : IsExposed M F_j)
    {B : Finset (ConnectionVertex G M F_j × ConnectionVertex G M F_j)}
    (hsub : ∀ e ∈ B, (connectionDigraph G M F_j).Adj e.1 e.2) :
    connectionToArcSet hM hexp (arborescenceToConnection hM B) = B := by
  classical
  ext ⟨u, w⟩
  rw [mem_connectionToArcSet_iff]
  constructor
  · rintro ⟨v, hv_conn, _⟩
    obtain ⟨u', w', _, hu'w'B, hu, hw, _⟩ :=
      (mem_arborescenceToConnection_iff hM B u.1 v w.1).mp hv_conn
    have hu_eq : u' = u := Subtype.ext hu
    have hw_eq : w' = w := Subtype.ext hw
    exact hu_eq ▸ hw_eq ▸ hu'w'B
  · intro huw
    have hadj : (connectionDigraph G M F_j).Adj u w := hsub (u, w) huw
    refine ⟨matchedVarOfEdge hM hadj, ?_, matchedVarOfEdge_spec hM hadj, u.2⟩
    exact (mem_arborescenceToConnection_iff hM B u.1 (matchedVarOfEdge hM hadj) w.1).mpr
      ⟨u, w, hadj, huw, rfl, rfl, rfl⟩

/-- **Theorem 3.8 (, Bundled Equivalence)**: For finite `V_E`, matching `M`, and
exposed `F_j`, finite connections `C` for `F_j` with respect to `M` are in explicit bijection
with spanning arborescences of `connectionDigraph G M F_j` rooted at `connectionRoot G M F_j`. -/
noncomputable def connectionEquivArborescence [Finite V_E] [DecidableEq V_E]
    {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)} (hM : G.IsMatching M) {F_j : V_E}
    (hexp : IsExposed M F_j) :
    { C : Finset (V_E × V_V × V_E) // IsConnection G M F_j (C : Set (V_E × V_V × V_E)) } ≃
      { B : Finset (ConnectionVertex G M F_j × ConnectionVertex G M F_j) //
        IsSpanningArborescence (connectionDigraph G M F_j) (connectionRoot G M F_j) B } where
  toFun C := ⟨connectionToArcSet hM hexp C.1, isSpanningArborescence_connectionToArcSet hM hexp C.2⟩
  invFun B := ⟨arborescenceToConnection hM B.1, isConnection_arborescenceToConnection hM hexp B.2⟩
  left_inv C := Subtype.ext (arborescenceToConnection_connectionToArcSet hM hexp C.2)
  right_inv B := Subtype.ext (connectionToArcSet_arborescenceToConnection hM hexp B.2.1)

private theorem branching_no_directed_cycle {V : Type*} [DecidableEq V] {B : Finset (V × V)}
    (hbr : TauCeti.IsBranching (arcSetToSigma B)) {x y : V}
    (hxy : Relation.TransGen (fun a b ↦ (a, b) ∈ B) x y) : x ≠ y := by
  induction hxy with
  | @single b he =>
    exact hbr.ne_endpoints (mem_arcSetToSigma_iff (a := (⟨x, b, ()⟩ : Σ _u _v : V, Unit)).mpr he)
  | @tail y z hreach he _ =>
    intro hxz
    subst hxz
    let A := arcSetToSigma B
    have hwe : (⟨y, x, ()⟩ : Σ _u _v : V, Unit) ∈ A := mem_arcSetToSigma_iff.mpr he
    let B' := A.erase ⟨y, x, ()⟩
    have hreachB' : ∀ w : V,
        Relation.ReflTransGen (fun a b ↦ (a, b) ∈ B) x w → TauCeti.DirectedReachable B' x w := by
      intro w hrt
      induction hrt with
      | refl => exact TauCeti.ReachableWithout.refl _ x
      | @tail a b _ hab ih =>
        by_cases hab_eq : (a, b) = (y, x)
        · rcases Prod.mk.inj hab_eq with ⟨rfl, rfl⟩
          exact TauCeti.ReachableWithout.refl _ b
        · have habB' : (⟨a, b, ()⟩ : Σ _u _v : V, Unit) ∈ B' := by
            refine Finset.mem_erase.mpr ⟨fun h ↦ hab_eq ?_, mem_arcSetToSigma_iff.mpr hab⟩
            injection h with h1 h2
            subst h1
            injection h2 with h2'
            subst h2'
            rfl
          have hstep : (⟨a, b, ()⟩ : Σ _u _v : V, Unit) ∉ (B' : Set _)ᶜ := by
            simpa using habB'
          exact ih.tail () hstep
    have hwalk : (TauCeti.underlyingMultigraph B').Reachable x y :=
      TauCeti.reachable_underlyingMultigraph_of_directedReachable
        (hreachB' y hreach.to_reflTransGen)
    have hdel : (TauCeti.underlyingMultigraph A).deleteEdges {⟨y, x, ()⟩} =
        TauCeti.underlyingMultigraph B' := by
      refine Graph.ext (by simp) fun c p q ↦ ?_
      simp only [Graph.deleteEdges_isLink, Set.mem_singleton_iff,
        TauCeti.underlyingMultigraph_isLink, B', Finset.mem_erase]
      tauto
    have he_edge : (⟨y, x, ()⟩ : Σ _u _v : V, Unit) ∈ E(TauCeti.underlyingMultigraph A) := by
      rw [TauCeti.underlyingMultigraph_edgeSet]
      exact hwe
    have hlink := TauCeti.underlyingMultigraph_isLink_of_mem hwe
    have hbridge := hbr.isForest.isBridge he_edge
    exact (hbridge.not_reachable_deleteEdges hlink.symm) (hdel ▸ hwalk)

/-- **Corollary 3.9**: Every connection `C` for an exposed equation
node `F_j` with respect to a matching `M` is cycle-free: its corresponding subgraph in
`connectionDigraph G M F_j` is a forest (`IsForest`) and has no directed cycles. -/
theorem corollary_connection_cycle_free [Finite V_E] [DecidableEq V_E]
    {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)} (hM : G.IsMatching M) {F_j : V_E}
    (hexp : IsExposed M F_j) {C : Finset (V_E × V_V × V_E)}
    (hC : IsConnection G M F_j (C : Set (V_E × V_V × V_E))) :
    (TauCeti.underlyingMultigraph (arcSetToSigma (connectionToArcSet hM hexp C))).IsForest ∧
      ∀ u : ConnectionVertex G M F_j,
        ¬ Relation.TransGen (fun a b ↦ (a, b) ∈ connectionToArcSet hM hexp C) u u := by
  have harb := isSpanningArborescence_connectionToArcSet hM hexp hC
  have hbr : TauCeti.IsBranching (arcSetToSigma (connectionToArcSet hM hexp C)) :=
    ((TauCeti.isArborescence_iff _).mp
      ((TauCeti.isRootedArborescence_iff_inDegree_eq_zero _ _).mp harb.2).1).1
  exact ⟨hbr.isForest, fun u hcyc ↦ branching_no_directed_cycle hbr hcyc rfl⟩

end ConnectionGraphAndEquivalence

end Papers.arxiv_2202_01772
