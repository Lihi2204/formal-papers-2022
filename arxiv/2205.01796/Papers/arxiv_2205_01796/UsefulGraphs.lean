module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fran Herr, Legrand Jones, "Iterated Jump
   Graphs", arXiv:2205.01796, https://arxiv.org/abs/2205.01796. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01796.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Tactic.FinCases

/-!
# Special Infinite-Dissipation Graphs and Aigner Fixed-Point Corollaries

This module formalizes Section 4.1 and Section 4.2 of Fran Herr and Legrand Jones II,
*"Iterated Jump Graphs"* (`arXiv:2205.01796`), establishing Aigner's fixed-point corollaries,
support-restriction Whitney characterizations for `cycleGraph 5` and `netGraph`, concrete useful
graphs with infinite dissipation number that accumulate `cycleGraph 5`, path/cycle transport, and
reusable snipped-subgraph transport lemmas under standard Lean axioms.

## Main declarations

- **Aigner & Whitney support**: `jumpGraph_iso_self_iff_of_nonempty`, `iteratedJumpCycleFiveIso`,
  `iteratedJumpNetGraphIso`, `iteratedJumpGraph_iso_self_forall_iff`,
  `dissipationNumber_cycleFive`, `dissipationNumber_netGraph`, `accumulates_cycleFive_self`,
  `accumulates_netGraph_self`, `nonempty_jumpGraph_iso_cycleFive_iff`,
  `nonempty_jumpGraph_iso_netGraph_iff`.
- **Concrete graphs**: `bugGraph`, `stickmanGraph`, `pendulumGraph`, `gammaGraph`, `graphIV`,
  `graphVIII`.
- **Snipped/contained witnesses, `d = ⊤`, and accumulation**:
  `isSnippedSubgraph_cycleFive_jumpGraph_k23`, `isSnippedSubgraph_k23_jumpGraph_bugGraph`,
  `isContained_k23_jumpGraph_stickmanGraph`, `isContained_k23_jumpGraph_pendulumGraph`,
  `isContained_cycleFive_gammaGraph`, `isSnippedSubgraph_k23_jumpGraph_graphIV`,
  `isContained_stickmanGraph_jumpGraph_graphVIII`, `isSnippedSubgraph_cycleFive_pathGraph6`,
  `isSnippedSubgraph_cycleFive_pathGraph_of_le`,
  `isSnippedSubgraph_cycleFive_cycleGraph_of_le`, and associated
  `dissipationNumber_*` / `accumulates_*` / `infinite_and_accumulates_of_isSnipped_*`.

## Source correspondence

- `Paper.tex` (`arXiv:2205.01796`, Sections 4.1, 4.2, and 5):
  - Theorem `\ref{Theorem: C5_P_first_jump}` & Corollary (`Paper.tex:694-696`):
    `jumpGraph_iso_self_iff_of_nonempty`, `iteratedJumpCycleFiveIso`, `iteratedJumpNetGraphIso`,
    `iteratedJumpGraph_iso_self_forall_iff`, and support-invariance corollaries.
  - Figures `\ref{fig:K_2,3}`, `\ref{fig:Bug}`, `\ref{fig:Stickman}`, `\ref{fig:Pendulum}`,
    `\ref{fig:G0}` ($\Gamma$), `\ref{fig:diam2_C4}` (iv), and `\ref{fig:diam2_C3}` (viii):
    concrete graphs, snipped/subgraph embeddings, `d = ⊤`, and `cycleGraph 5` accumulation.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_01796

open SimpleGraph Finset
open PaperLib.Combinatorics.IntervalGraph (netGraph)

section ConcreteGraphs

/-- The `6`-vertex Bug Graph (`C_4` `0-1-2-3-0` plus pendant leaves `0-4` and `0-5`). -/
@[expose] public def bugGraph : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(0, 3) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(0, 5)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency instance for `bugGraph`. -/
public instance instDecidableRelBugGraph : DecidableRel bugGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(0, 3) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(0, 5)))

/-- The `7`-vertex Stickman Graph (`0-1`, `1-2`, `1-3`, `1-4`, `4-5`, `4-6`). -/
@[expose] public def stickmanGraph : SimpleGraph (Fin 7) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3) ∨
    s(u, v) = s(1, 4) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(4, 6)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency instance for `stickmanGraph`. -/
public instance instDecidableRelStickmanGraph : DecidableRel stickmanGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨
    s(u, v) = s(1, 3) ∨ s(u, v) = s(1, 4) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(4, 6)))

/-- The `6`-vertex Pendulum Graph (`0-1`, `0-2`, `0-3`, `3-4`, `3-5`, `4-5`). -/
@[expose] public def pendulumGraph : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 3) ∨
    s(u, v) = s(3, 4) ∨ s(u, v) = s(3, 5) ∨ s(u, v) = s(4, 5)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency instance for `pendulumGraph`. -/
public instance instDecidableRelPendulumGraph : DecidableRel pendulumGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨
    s(u, v) = s(0, 3) ∨ s(u, v) = s(3, 4) ∨ s(u, v) = s(3, 5) ∨ s(u, v) = s(4, 5)))

/-- The `5`-vertex graph `Γ` (`cycleGraph 5` with the chord `0-2`). -/
@[expose] public def gammaGraph : SimpleGraph (Fin 5) where
  Adj u v := (cycleGraph 5).Adj u v ∨ s(u, v) = s(0, 2)
  symm := ⟨fun _ _ h ↦ h.elim (fun hc ↦ Or.inl hc.symm)
    (fun hs ↦ Or.inr (by rwa [Sym2.eq_swap]))⟩
  loopless := ⟨fun v h ↦ by
    rcases h with hc | hs
    · exact (cycleGraph 5).loopless.irrefl v hc
    · revert v hs; decide⟩

/-- Decidable adjacency instance for `gammaGraph`. -/
public instance instDecidableRelGammaGraph : DecidableRel gammaGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((cycleGraph 5).Adj u v ∨ s(u, v) = s(0, 2)))

/-- The `5`-vertex graph `(iv)` (`K_4` on `{0, 1, 2, 3}` plus pendant leaf `0-4`). -/
@[expose] public def graphIV : SimpleGraph (Fin 5) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 3) ∨
    s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(0, 4)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency instance for `graphIV`. -/
public instance instDecidableRelGraphIV : DecidableRel graphIV.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 3) ∨
    s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(0, 4)))

/-- The `6`-vertex graph `(viii)` (bowtie on `{0, 1, 2}` and `{0, 3, 4}` plus leaf `0-5`). -/
@[expose] public def graphVIII : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 2) ∨
    s(u, v) = s(0, 3) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(3, 4) ∨ s(u, v) = s(0, 5)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency instance for `graphVIII`. -/
public instance instDecidableRelGraphVIII : DecidableRel graphVIII.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 2) ∨
    s(u, v) = s(0, 3) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(3, 4) ∨ s(u, v) = s(0, 5)))

end ConcreteGraphs

public section

@[simp]
theorem bugGraph_adj {u v : Fin 6} :
    bugGraph.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(0, 3) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(0, 5) := Iff.rfl

@[simp]
theorem stickmanGraph_adj {u v : Fin 7} :
    stickmanGraph.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3) ∨
      s(u, v) = s(1, 4) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(4, 6) := Iff.rfl

@[simp]
theorem pendulumGraph_adj {u v : Fin 6} :
    pendulumGraph.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 3) ∨
      s(u, v) = s(3, 4) ∨ s(u, v) = s(3, 5) ∨ s(u, v) = s(4, 5) := Iff.rfl

@[simp]
theorem gammaGraph_adj {u v : Fin 5} :
    gammaGraph.Adj u v ↔ (cycleGraph 5).Adj u v ∨ s(u, v) = s(0, 2) := Iff.rfl

@[simp]
theorem graphIV_adj {u v : Fin 5} :
    graphIV.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 3) ∨
      s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(0, 4) := Iff.rfl

@[simp]
theorem graphVIII_adj {u v : Fin 6} :
    graphVIII.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 2) ∨
      s(u, v) = s(0, 3) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(3, 4) ∨ s(u, v) = s(0, 5) := Iff.rfl

/-! ### 1. Section 4.1 Aigner Corollaries and Whitney Support Lemmas -/

section AignerAndWhitney

/-- Aigner's fixed-point theorem for finite nonempty simple graphs: `J(G) ≃g G` if and only if
`G` is isomorphic to `cycleGraph 5` or `netGraph`. -/
theorem jumpGraph_iso_self_iff_of_nonempty {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    Nonempty (G.jumpGraph ≃g G) ↔
      Nonempty (G ≃g cycleGraph 5) ∨ Nonempty (G ≃g netGraph) :=
  G.nonempty_jumpGraph_iso_self_iff

/-- Every iterated jump graph `J^k(C_5)` is isomorphic to `C_5`. -/
def iteratedJumpCycleFiveIso : ∀ k : ℕ, iteratedJumpGraph (cycleGraph 5) k ≃g cycleGraph 5
  | 0 => Iso.refl
  | k + 1 => (iteratedJumpCycleFiveIso k).jumpGraph.trans jumpGraphCycleFiveIso

/-- Every iterated jump graph `J^k(N)` is isomorphic to `N`. -/
def iteratedJumpNetGraphIso : ∀ k : ℕ, iteratedJumpGraph netGraph k ≃g netGraph
  | 0 => Iso.refl
  | k + 1 => (iteratedJumpNetGraphIso k).jumpGraph.trans jumpGraphNetGraphIso

/-- For any finite nonempty simple graph `G`, `J^k(G) ≃g G` holds for all `k : ℕ` if and only
if `G` is isomorphic to `cycleGraph 5` or `netGraph`. -/
theorem iteratedJumpGraph_iso_self_forall_iff {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    (∀ k : ℕ, Nonempty (iteratedJumpGraph G k ≃g G)) ↔
      Nonempty (G ≃g cycleGraph 5) ∨ Nonempty (G ≃g netGraph) := by
  refine ⟨fun h ↦ G.nonempty_jumpGraph_iso_self_iff.mp (h 1), ?_⟩
  rintro (h | h)
  · obtain ⟨e⟩ := h
    exact fun k ↦ ⟨(Iso.iteratedJump e k).trans ((iteratedJumpCycleFiveIso k).trans e.symm)⟩
  · obtain ⟨e⟩ := h
    exact fun k ↦ ⟨(Iso.iteratedJump e k).trans ((iteratedJumpNetGraphIso k).trans e.symm)⟩

/-- `cycleGraph 5` has infinite dissipation number (`d(C_5) = ⊤`). -/
theorem dissipationNumber_cycleFive : dissipationNumber (cycleGraph 5) = ⊤ :=
  (dissipationNumber_eq_top_iff _).mpr fun k ↦ ⟨(iteratedJumpCycleFiveIso k).symm 0⟩

/-- `netGraph` has infinite dissipation number (`d(N) = ⊤`). -/
theorem dissipationNumber_netGraph : dissipationNumber netGraph = ⊤ :=
  (dissipationNumber_eq_top_iff _).mpr fun k ↦ ⟨(iteratedJumpNetGraphIso k).symm 0⟩

/-- `cycleGraph 5` accumulates `cycleGraph 5`. -/
theorem accumulates_cycleFive_self : Accumulates (cycleGraph 5) (cycleGraph 5) :=
  Accumulates.of_isContained_self (cycleGraph 5)

/-- `netGraph` accumulates `netGraph`. -/
theorem accumulates_netGraph_self : Accumulates netGraph netGraph :=
  Accumulates.of_isContained_self netGraph

private def isoCompl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : Gᶜ ≃g Hᶜ where
  toEquiv := f.toEquiv
  map_rel_iff' := by intro a b; simp [compl_adj, f.map_adj_iff]

private lemma reachable_of_mem_edge {U : Type*} {K : SimpleGraph U}
    {e : K.edgeSet} {x y : U} (hx : x ∈ (e.1 : Sym2 U)) (hy : y ∈ (e.1 : Sym2 U)) :
    K.Reachable x y := by
  rcases e with ⟨q, hq⟩
  induction q using Sym2.ind with | _ a b =>
  have hab : K.Adj a b := K.mem_edgeSet.mp hq
  simp only [Sym2.mem_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact Reachable.refl _
  · exact hab.reachable
  · exact hab.symm.reachable
  · exact Reachable.refl _

private lemma reachable_of_lineGraph_walk {U : Type*} {K : SimpleGraph U}
    {e₁ e₂ : K.edgeSet} (P : K.lineGraph.Walk e₁ e₂) :
    ∀ {x y : U}, x ∈ (e₁.1 : Sym2 U) → y ∈ (e₂.1 : Sym2 U) → K.Reachable x y := by
  induction P with
  | nil => exact fun hx hy ↦ reachable_of_mem_edge hx hy
  | cons hd _ ih =>
    intro x y hx hy
    obtain ⟨_, z, hz₁, hz₂⟩ := lineGraph_adj_iff_exists.mp hd
    exact (reachable_of_mem_edge hx hz₁).trans (ih hz₂ hy)

private lemma connected_of_lineGraph_connected {U : Type*} {K : SimpleGraph U}
    (hcov : ∀ u : U, ∃ e : K.edgeSet, u ∈ (e.1 : Sym2 U))
    (hL : K.lineGraph.Connected) :
    K.Connected := by
  obtain ⟨⟨q₀, _⟩⟩ := hL.nonempty
  have hne : Nonempty U := by induction q₀ using Sym2.ind with | _ a _ => exact ⟨a⟩
  refine K.connected_iff.mpr ⟨fun x y ↦ ?_, hne⟩
  obtain ⟨e₁, hx₁⟩ := hcov x
  obtain ⟨e₂, hy₂⟩ := hcov y
  obtain ⟨P⟩ := hL e₁ e₂
  exact reachable_of_lineGraph_walk P hx₁ hy₂

private lemma netGraph_connected : netGraph.Connected := by
  refine netGraph.connected_iff.mpr ⟨fun u v ↦ ?_, ⟨0⟩⟩
  have h0 : ∀ x : Fin 6, netGraph.Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide) : netGraph.Reachable 0 1).trans
        (Adj.reachable (by decide))
    · exact (Adj.reachable (by decide) : netGraph.Reachable 0 2).trans
        (Adj.reachable (by decide))
  exact (h0 u).symm.trans (h0 v)

private lemma not_nonempty_lineGraph_iso_cycleThree {W : Type*} [Finite W]
    {H : SimpleGraph W} (hcard : Nat.card W ≠ 3) (hself : H.jumpGraph ≃g H) :
    ¬ Nonempty (H.lineGraph ≃g (cycleGraph 3).lineGraph) := by
  classical
  let _ := Fintype.ofFinite W
  rintro ⟨e⟩
  have h1 : Fintype.card H.edgeSet = Fintype.card W := Fintype.card_congr hself.toEquiv
  have h2 : Fintype.card H.edgeSet = Fintype.card (cycleGraph 3).edgeSet :=
    Fintype.card_congr e.toEquiv
  have h3 : Fintype.card (cycleGraph 3).edgeSet = 3 := by decide
  rw [Nat.card_eq_fintype_card] at hcard
  omega

private lemma nonempty_jumpGraph_iso_selfFixed_iff {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hH_conn : H.Connected) (hH_edge : H.edgeSet.Nonempty)
    (hH_not3 : ¬ Nonempty (H.lineGraph ≃g (cycleGraph 3).lineGraph))
    (hH_self : H.jumpGraph ≃g H) :
    Nonempty (G.jumpGraph ≃g H) ↔ Nonempty (G.induce G.support ≃g H) := by
  let S := G.induce G.support
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨ψ⟩ ↦ ⟨G.jumpGraphSupportIso.symm.trans (ψ.jumpGraph.trans hH_self)⟩⟩
  have hSJ : S.jumpGraph ≃g H := G.jumpGraphSupportIso.trans φ
  have hSL : S.lineGraph ≃g H.lineGraph := by
    rw [← S.jumpGraph_compl_eq_lineGraph, ← H.jumpGraph_compl_eq_lineGraph]
    exact (isoCompl hSJ).trans (isoCompl hH_self).symm
  have hL_H : H.lineGraph.Connected := hH_conn.lineGraph_of_nonempty hH_edge
  have hL_S : S.lineGraph.Connected := hSL.connected_iff.mpr hL_H
  have hcov : ∀ u : G.support, ∃ e : S.edgeSet, u ∈ (e.1 : Sym2 G.support) := by
    rintro ⟨u, hu⟩
    obtain ⟨v, huv⟩ := G.mem_support.mp hu
    have hv : v ∈ G.support := G.mem_support.mpr ⟨u, huv.symm⟩
    exact ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv⟩, Sym2.mem_mk_left _ _⟩
  exact nonempty_iso_of_lineGraph_iso (connected_of_lineGraph_connected hcov hL_S)
    hH_conn hH_not3 ⟨hSL⟩

/-- For any finite simple graph `G`, `J(G) ≃g C_5` if and only if the induced subgraph of `G` on
its non-isolated support `G.support` is isomorphic to `C_5`. -/
theorem nonempty_jumpGraph_iso_cycleFive_iff {V : Type*} [Finite V] (G : SimpleGraph V) :
    Nonempty (G.jumpGraph ≃g cycleGraph 5) ↔ Nonempty (G.induce G.support ≃g cycleGraph 5) :=
  nonempty_jumpGraph_iso_selfFixed_iff G (cycleGraph 5) connected_cycleGraph_add_one
    ⟨s(0, 1), by decide⟩ (not_nonempty_lineGraph_iso_cycleThree (by simp) jumpGraphCycleFiveIso)
    jumpGraphCycleFiveIso

/-- For any finite simple graph `G`, `J(G) ≃g N` if and only if the induced subgraph of `G` on its
non-isolated support `G.support` is isomorphic to `N`. -/
theorem nonempty_jumpGraph_iso_netGraph_iff {V : Type*} [Finite V] (G : SimpleGraph V) :
    Nonempty (G.jumpGraph ≃g netGraph) ↔ Nonempty (G.induce G.support ≃g netGraph) :=
  nonempty_jumpGraph_iso_selfFixed_iff G netGraph netGraph_connected
    ⟨s(0, 1), by decide⟩ (not_nonempty_lineGraph_iso_cycleThree (by simp) jumpGraphNetGraphIso)
    jumpGraphNetGraphIso

end AignerAndWhitney

/-! ### 2. Section 4.2 Useful Graphs (`d = ⊤` and `Accumulates ... C_5`) -/

section UsefulGraphs

private local instance instDecidableRelK23 :
    DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj := fun a b ↦
  inferInstanceAs (Decidable (a.isLeft ∧ b.isRight ∨ a.isRight ∧ b.isLeft))

private lemma pathGraph_isContained_of_le {m n : ℕ} (hmn : m ≤ n) : pathGraph m ⊑ pathGraph n :=
  ⟨⟨⟨Fin.castLE hmn, fun {u v} h ↦ by
    simpa [pathGraph_adj, Fin.val_castLE] using pathGraph_adj.mp h⟩,
    Fin.castLE_injective hmn⟩⟩

/-- `cycleGraph 5` is a snipped subgraph of `pathGraph 6`. -/
theorem isSnippedSubgraph_cycleFive_pathGraph6 :
    IsSnippedSubgraph (cycleGraph 5) (pathGraph 6) := by
  let tag : Fin 6 → Fin 5 := ![0, 1, 2, 3, 4, 0]
  refine isSnippedSubgraph_of_le_tag (pathGraph 6) le_rfl tag ?_ ?_ ?_
  · intro i
    fin_cases i <;> first
      | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩
  · intro u v h
    fin_cases u <;> fin_cases v <;> revert h <;> decide
  · intro i j h
    fin_cases i <;> fin_cases j <;> first
      | (exfalso; revert h; decide)
      | exact ⟨0, 1, by decide, rfl, rfl⟩ | exact ⟨1, 0, by decide, rfl, rfl⟩
      | exact ⟨1, 2, by decide, rfl, rfl⟩ | exact ⟨2, 1, by decide, rfl, rfl⟩
      | exact ⟨2, 3, by decide, rfl, rfl⟩ | exact ⟨3, 2, by decide, rfl, rfl⟩
      | exact ⟨3, 4, by decide, rfl, rfl⟩ | exact ⟨4, 3, by decide, rfl, rfl⟩
      | exact ⟨4, 5, by decide, rfl, rfl⟩ | exact ⟨5, 4, by decide, rfl, rfl⟩

/-- `cycleGraph 5` is a snipped subgraph of `pathGraph n` for every `n ≥ 6`. -/
theorem isSnippedSubgraph_cycleFive_pathGraph_of_le {n : ℕ} (hn : 6 ≤ n) :
    IsSnippedSubgraph (cycleGraph 5) (pathGraph n) :=
  isSnippedSubgraph_cycleFive_pathGraph6.trans_isContained (pathGraph_isContained_of_le hn)

/-- `cycleGraph 5` is a snipped subgraph of `cycleGraph n` for every `n ≥ 5`. -/
theorem isSnippedSubgraph_cycleFive_cycleGraph_of_le {n : ℕ} (hn : 5 ≤ n) :
    IsSnippedSubgraph (cycleGraph 5) (cycleGraph n) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact IsSnippedSubgraph.refl (cycleGraph 5)
  · exact (isSnippedSubgraph_cycleFive_pathGraph_of_le hgt).trans_isContained
      (IsContained.of_le pathGraph_le_cycleGraph)

/-- `d(pathGraph 6) = ⊤`. -/
theorem dissipationNumber_pathGraph6 : dissipationNumber (pathGraph 6) = ⊤ :=
  dissipationNumber_eq_top_of_isSnippedSubgraph isSnippedSubgraph_cycleFive_pathGraph6
    dissipationNumber_cycleFive

/-- `J(pathGraph 6)` accumulates `cycleGraph 5`. -/
theorem accumulates_jumpGraph_pathGraph6 : Accumulates (pathGraph 6).jumpGraph (cycleGraph 5) :=
  (accumulates_iff _ _).mpr
    ⟨0, IsContained.trans (SimpleGraph.Iso.isContained jumpGraphCycleFiveIso.symm)
      (isContained_jumpGraph_of_isSnippedSubgraph isSnippedSubgraph_cycleFive_pathGraph6)⟩

/-- `pathGraph 6` accumulates `cycleGraph 5`. -/
theorem accumulates_pathGraph6_cycleFive : Accumulates (pathGraph 6) (cycleGraph 5) :=
  accumulates_jumpGraph_pathGraph6.of_jumpGraph

/-- `J(cycleGraph 5)` accumulates `cycleGraph 5`. -/
theorem accumulates_jumpGraph_cycleFive : Accumulates (cycleGraph 5).jumpGraph (cycleGraph 5) :=
  (accumulates_iff _ _).mpr ⟨0, SimpleGraph.Iso.isContained jumpGraphCycleFiveIso.symm⟩

/-- `J(netGraph)` accumulates `netGraph`. -/
theorem accumulates_jumpGraph_netGraph : Accumulates netGraph.jumpGraph netGraph :=
  (accumulates_iff _ _).mpr ⟨0, SimpleGraph.Iso.isContained jumpGraphNetGraphIso.symm⟩

private lemma cycleSix_isContained_jumpGraph_k23 :
    cycleGraph 6 ⊑ (completeBipartiteGraph (Fin 2) (Fin 3)).jumpGraph := by
  let f : Fin 6 → (completeBipartiteGraph (Fin 2) (Fin 3)).edgeSet
    | 0 => ⟨s(.inl 0, .inr 0), by simp⟩
    | 1 => ⟨s(.inl 1, .inr 1), by simp⟩
    | 2 => ⟨s(.inl 0, .inr 2), by simp⟩
    | 3 => ⟨s(.inl 1, .inr 0), by simp⟩
    | 4 => ⟨s(.inl 0, .inr 1), by simp⟩
    | 5 => ⟨s(.inl 1, .inr 2), by simp⟩
  exact ⟨⟨⟨f, @fun a b ↦ (by decide : ∀ x y : Fin 6,
    (cycleGraph 6).Adj x y → (completeBipartiteGraph (Fin 2) (Fin 3)).jumpGraph.Adj (f x) (f y))
    a b⟩, (by decide : ∀ x y : Fin 6, f x = f y → x = y)⟩⟩

/-- `cycleGraph 5` is a snipped subgraph of `J(K_{2,3})`. -/
theorem isSnippedSubgraph_cycleFive_jumpGraph_k23 :
    IsSnippedSubgraph (cycleGraph 5) (completeBipartiteGraph (Fin 2) (Fin 3)).jumpGraph :=
  (isSnippedSubgraph_cycleFive_cycleGraph_of_le (n := 6) (by decide)).trans_isContained
    cycleSix_isContained_jumpGraph_k23

/-- `K_{2,3}` has infinite dissipation number (`d(K_{2,3}) = ⊤`). -/
theorem dissipationNumber_k23 : dissipationNumber (completeBipartiteGraph (Fin 2) (Fin 3)) = ⊤ :=
  dissipationNumber_eq_top_of_iteratedJump (k := 1)
    (dissipationNumber_eq_top_of_isSnippedSubgraph isSnippedSubgraph_cycleFive_jumpGraph_k23
      dissipationNumber_cycleFive)

/-- `J(K_{2,3})` accumulates `cycleGraph 5`. -/
theorem accumulates_jumpGraph_k23 :
    Accumulates (completeBipartiteGraph (Fin 2) (Fin 3)).jumpGraph (cycleGraph 5) :=
  (Accumulates.of_isSnippedSubgraph isSnippedSubgraph_cycleFive_jumpGraph_k23
    accumulates_jumpGraph_cycleFive).of_jumpGraph

/-- `K_{2,3}` accumulates `cycleGraph 5`. -/
theorem accumulates_k23_cycleFive :
    Accumulates (completeBipartiteGraph (Fin 2) (Fin 3)) (cycleGraph 5) :=
  accumulates_jumpGraph_k23.of_jumpGraph

private lemma snippedK23IntoJumpByEdges {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (mk : Fin k → G.edgeSet) (hinj : Function.Injective mk) (hsurj : Function.Surjective mk)
    (tag : Fin k → Fin 2 ⊕ Fin 3)
    (htag_surj : ∀ w : Fin 2 ⊕ Fin 3, ∃ i : Fin k, tag i = w)
    (hfwd : ∀ i j : Fin k, G.jumpGraph.Adj (mk i) (mk j) →
      (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (tag i) (tag j))
    (hbwd : ∀ w₁ w₂ : Fin 2 ⊕ Fin 3,
      (completeBipartiteGraph (Fin 2) (Fin 3)).Adj w₁ w₂ →
      ∃ i j : Fin k, G.jumpGraph.Adj (mk i) (mk j) ∧ tag i = w₁ ∧ tag j = w₂) :
    IsSnippedSubgraph (completeBipartiteGraph (Fin 2) (Fin 3)) G.jumpGraph := by
  classical
  let inv : G.edgeSet → Fin k := Function.surjInv hsurj
  have hmk_inv : ∀ e, mk (inv e) = e := Function.surjInv_eq hsurj
  have hinv_mk : ∀ i, inv (mk i) = i := fun i ↦ hinj (hmk_inv (mk i))
  refine isSnippedSubgraph_of_le_tag G.jumpGraph le_rfl (tag ∘ inv) ?_ ?_ ?_
  · intro w
    obtain ⟨i, hi⟩ := htag_surj w
    exact ⟨mk i, by simp [hinv_mk, hi]⟩
  · intro e₁ e₂ hadj
    have hadj' : G.jumpGraph.Adj (mk (inv e₁)) (mk (inv e₂)) := by rwa [hmk_inv, hmk_inv]
    exact hfwd (inv e₁) (inv e₂) hadj'
  · intro w₁ w₂ hadj
    obtain ⟨i, j, hij, hi, hj⟩ := hbwd w₁ w₂ hadj
    exact ⟨mk i, mk j, hij, by simp [hinv_mk, hi], by simp [hinv_mk, hj]⟩

private lemma copyK23ToJump {V : Type*} {G : SimpleGraph V}
    (f : Fin 2 ⊕ Fin 3 → G.edgeSet) (hinj : Function.Injective f)
    (hmap : ∀ a b : Fin 2 ⊕ Fin 3,
      (completeBipartiteGraph (Fin 2) (Fin 3)).Adj a b → G.jumpGraph.Adj (f a) (f b)) :
    completeBipartiteGraph (Fin 2) (Fin 3) ⊑ G.jumpGraph :=
  ⟨⟨⟨f, @hmap⟩, hinj⟩⟩

/-- `K_{2,3}` is a snipped subgraph of `J(bugGraph)`. -/
theorem isSnippedSubgraph_k23_jumpGraph_bugGraph :
    IsSnippedSubgraph (completeBipartiteGraph (Fin 2) (Fin 3)) bugGraph.jumpGraph := by
  let mk : Fin 6 → bugGraph.edgeSet
    | 0 => ⟨s(0, 1), by decide⟩
    | 1 => ⟨s(1, 2), by decide⟩
    | 2 => ⟨s(2, 3), by decide⟩
    | 3 => ⟨s(0, 3), by decide⟩
    | 4 => ⟨s(0, 4), by decide⟩
    | 5 => ⟨s(0, 5), by decide⟩
  let tag : Fin 6 → Fin 2 ⊕ Fin 3
    | 0 => .inr 2
    | 1 => .inl 0
    | 2 => .inl 1
    | 3 => .inr 2
    | 4 => .inr 0
    | 5 => .inr 1
  refine snippedK23IntoJumpByEdges mk (by decide) ?_ tag (by decide) (by decide) ?_
  · rintro ⟨z, hz⟩
    induction z using Sym2.ind with | _ u v =>
    rcases hz with h | h | h | h | h | h
    · exact ⟨0, Subtype.ext h.symm⟩
    · exact ⟨1, Subtype.ext h.symm⟩
    · exact ⟨2, Subtype.ext h.symm⟩
    · exact ⟨3, Subtype.ext h.symm⟩
    · exact ⟨4, Subtype.ext h.symm⟩
    · exact ⟨5, Subtype.ext h.symm⟩
  · intro w₁ w₂ hadj
    rcases w₁ with a | a <;> rcases w₂ with b | b <;> fin_cases a <;> fin_cases b <;>
      first
      | (exfalso; revert hadj; decide)
      | exact ⟨1, 4, by decide, rfl, rfl⟩ | exact ⟨1, 5, by decide, rfl, rfl⟩
      | exact ⟨1, 3, by decide, rfl, rfl⟩ | exact ⟨2, 4, by decide, rfl, rfl⟩
      | exact ⟨2, 5, by decide, rfl, rfl⟩ | exact ⟨2, 0, by decide, rfl, rfl⟩
      | exact ⟨4, 1, by decide, rfl, rfl⟩ | exact ⟨5, 1, by decide, rfl, rfl⟩
      | exact ⟨3, 1, by decide, rfl, rfl⟩ | exact ⟨4, 2, by decide, rfl, rfl⟩
      | exact ⟨5, 2, by decide, rfl, rfl⟩ | exact ⟨0, 2, by decide, rfl, rfl⟩

/-- `bugGraph` has infinite dissipation number (`d(bugGraph) = ⊤`). -/
theorem dissipationNumber_bugGraph : dissipationNumber bugGraph = ⊤ :=
  dissipationNumber_eq_top_of_iteratedJump (k := 1)
    (dissipationNumber_eq_top_of_isSnippedSubgraph isSnippedSubgraph_k23_jumpGraph_bugGraph
      dissipationNumber_k23)

/-- `J(bugGraph)` accumulates `cycleGraph 5`. -/
theorem accumulates_jumpGraph_bugGraph : Accumulates bugGraph.jumpGraph (cycleGraph 5) :=
  (Accumulates.of_isSnippedSubgraph isSnippedSubgraph_k23_jumpGraph_bugGraph
    accumulates_jumpGraph_k23).of_jumpGraph

/-- `bugGraph` accumulates `cycleGraph 5`. -/
theorem accumulates_bugGraph_cycleFive : Accumulates bugGraph (cycleGraph 5) :=
  accumulates_jumpGraph_bugGraph.of_jumpGraph

/-- `K_{2,3}` is contained in `J(stickmanGraph)`. -/
theorem isContained_k23_jumpGraph_stickmanGraph :
    completeBipartiteGraph (Fin 2) (Fin 3) ⊑ stickmanGraph.jumpGraph :=
  copyK23ToJump
    (fun | .inl 0 => ⟨s(4, 5), by decide⟩ | .inl 1 => ⟨s(4, 6), by decide⟩
         | .inr 0 => ⟨s(0, 1), by decide⟩ | .inr 1 => ⟨s(1, 2), by decide⟩
         | .inr 2 => ⟨s(1, 3), by decide⟩)
    (by decide) (by decide)

/-- `stickmanGraph` has infinite dissipation number (`d(stickmanGraph) = ⊤`). -/
theorem dissipationNumber_stickmanGraph : dissipationNumber stickmanGraph = ⊤ :=
  dissipationNumber_eq_top_of_iteratedJump (k := 1)
    (dissipationNumber_eq_top_of_isSnippedSubgraph
      (IsContained.isSnippedSubgraph isContained_k23_jumpGraph_stickmanGraph)
      dissipationNumber_k23)

/-- `J(stickmanGraph)` accumulates `cycleGraph 5`. -/
theorem accumulates_jumpGraph_stickmanGraph :
    Accumulates stickmanGraph.jumpGraph (cycleGraph 5) :=
  (Accumulates.of_isSnippedSubgraph
    (IsContained.isSnippedSubgraph isContained_k23_jumpGraph_stickmanGraph)
    accumulates_jumpGraph_k23).of_jumpGraph

/-- `stickmanGraph` accumulates `cycleGraph 5`. -/
theorem accumulates_stickmanGraph_cycleFive : Accumulates stickmanGraph (cycleGraph 5) :=
  accumulates_jumpGraph_stickmanGraph.of_jumpGraph

/-- `K_{2,3}` is contained in `J(pendulumGraph)`. -/
theorem isContained_k23_jumpGraph_pendulumGraph :
    completeBipartiteGraph (Fin 2) (Fin 3) ⊑ pendulumGraph.jumpGraph :=
  copyK23ToJump
    (fun | .inl 0 => ⟨s(0, 1), by decide⟩ | .inl 1 => ⟨s(0, 2), by decide⟩
         | .inr 0 => ⟨s(3, 4), by decide⟩ | .inr 1 => ⟨s(3, 5), by decide⟩
         | .inr 2 => ⟨s(4, 5), by decide⟩)
    (by decide) (by decide)

/-- `pendulumGraph` has infinite dissipation number (`d(pendulumGraph) = ⊤`). -/
theorem dissipationNumber_pendulumGraph : dissipationNumber pendulumGraph = ⊤ :=
  dissipationNumber_eq_top_of_iteratedJump (k := 1)
    (dissipationNumber_eq_top_of_isSnippedSubgraph
      (IsContained.isSnippedSubgraph isContained_k23_jumpGraph_pendulumGraph)
      dissipationNumber_k23)

/-- `J(pendulumGraph)` accumulates `cycleGraph 5`. -/
theorem accumulates_jumpGraph_pendulumGraph :
    Accumulates pendulumGraph.jumpGraph (cycleGraph 5) :=
  (Accumulates.of_isSnippedSubgraph
    (IsContained.isSnippedSubgraph isContained_k23_jumpGraph_pendulumGraph)
    accumulates_jumpGraph_k23).of_jumpGraph

/-- `pendulumGraph` accumulates `cycleGraph 5`. -/
theorem accumulates_pendulumGraph_cycleFive : Accumulates pendulumGraph (cycleGraph 5) :=
  accumulates_jumpGraph_pendulumGraph.of_jumpGraph

/-- `cycleGraph 5` is a subgraph of `gammaGraph`. -/
theorem isContained_cycleFive_gammaGraph : cycleGraph 5 ⊑ gammaGraph :=
  IsContained.of_le fun _ _ h ↦ Or.inl h

/-- `gammaGraph` has infinite dissipation number (`d(Γ) = ⊤`). -/
theorem dissipationNumber_gammaGraph : dissipationNumber gammaGraph = ⊤ :=
  top_unique (dissipationNumber_cycleFive ▸
    dissipationNumber_le_of_isContained isContained_cycleFive_gammaGraph)

/-- `J(gammaGraph)` accumulates `cycleGraph 5`. -/
theorem accumulates_jumpGraph_gammaGraph : Accumulates gammaGraph.jumpGraph (cycleGraph 5) :=
  Accumulates.of_isSnippedSubgraph
    (IsContained.isSnippedSubgraph isContained_cycleFive_gammaGraph)
    accumulates_jumpGraph_cycleFive

/-- `gammaGraph` accumulates `cycleGraph 5`. -/
theorem accumulates_gammaGraph_cycleFive : Accumulates gammaGraph (cycleGraph 5) :=
  accumulates_jumpGraph_gammaGraph.of_jumpGraph

/-- `K_{2,3}` is a snipped subgraph of `J(graphIV)`. -/
theorem isSnippedSubgraph_k23_jumpGraph_graphIV :
    IsSnippedSubgraph (completeBipartiteGraph (Fin 2) (Fin 3)) graphIV.jumpGraph := by
  let mk : Fin 7 → graphIV.edgeSet
    | 0 => ⟨s(0, 1), by decide⟩
    | 1 => ⟨s(0, 2), by decide⟩
    | 2 => ⟨s(0, 3), by decide⟩
    | 3 => ⟨s(1, 2), by decide⟩
    | 4 => ⟨s(1, 3), by decide⟩
    | 5 => ⟨s(2, 3), by decide⟩
    | 6 => ⟨s(0, 4), by decide⟩
  let tag : Fin 7 → Fin 2 ⊕ Fin 3
    | 0 => .inl 1
    | 1 => .inl 1
    | 2 => .inl 1
    | 3 => .inr 0
    | 4 => .inr 1
    | 5 => .inr 2
    | 6 => .inl 0
  refine snippedK23IntoJumpByEdges mk (by decide) ?_ tag (by decide) (by decide) ?_
  · rintro ⟨z, hz⟩
    induction z using Sym2.ind with | _ u v =>
    rcases hz with h | h | h | h | h | h | h
    · exact ⟨0, Subtype.ext h.symm⟩
    · exact ⟨1, Subtype.ext h.symm⟩
    · exact ⟨2, Subtype.ext h.symm⟩
    · exact ⟨3, Subtype.ext h.symm⟩
    · exact ⟨4, Subtype.ext h.symm⟩
    · exact ⟨5, Subtype.ext h.symm⟩
    · exact ⟨6, Subtype.ext h.symm⟩
  · intro w₁ w₂ hadj
    rcases w₁ with a | a <;> rcases w₂ with b | b <;> fin_cases a <;> fin_cases b <;>
      first
      | (exfalso; revert hadj; decide)
      | exact ⟨6, 3, by decide, rfl, rfl⟩ | exact ⟨6, 4, by decide, rfl, rfl⟩
      | exact ⟨6, 5, by decide, rfl, rfl⟩ | exact ⟨2, 3, by decide, rfl, rfl⟩
      | exact ⟨1, 4, by decide, rfl, rfl⟩ | exact ⟨0, 5, by decide, rfl, rfl⟩
      | exact ⟨3, 6, by decide, rfl, rfl⟩ | exact ⟨4, 6, by decide, rfl, rfl⟩
      | exact ⟨5, 6, by decide, rfl, rfl⟩ | exact ⟨3, 2, by decide, rfl, rfl⟩
      | exact ⟨4, 1, by decide, rfl, rfl⟩ | exact ⟨5, 0, by decide, rfl, rfl⟩

/-- `graphIV` has infinite dissipation number (`d(graphIV) = ⊤`). -/
theorem dissipationNumber_graphIV : dissipationNumber graphIV = ⊤ :=
  dissipationNumber_eq_top_of_iteratedJump (k := 1)
    (dissipationNumber_eq_top_of_isSnippedSubgraph isSnippedSubgraph_k23_jumpGraph_graphIV
      dissipationNumber_k23)

/-- `J(graphIV)` accumulates `cycleGraph 5`. -/
theorem accumulates_jumpGraph_graphIV : Accumulates graphIV.jumpGraph (cycleGraph 5) :=
  (Accumulates.of_isSnippedSubgraph isSnippedSubgraph_k23_jumpGraph_graphIV
    accumulates_jumpGraph_k23).of_jumpGraph

/-- `graphIV` accumulates `cycleGraph 5`. -/
theorem accumulates_graphIV_cycleFive : Accumulates graphIV (cycleGraph 5) :=
  accumulates_jumpGraph_graphIV.of_jumpGraph

/-- `stickmanGraph` is contained in `J(graphVIII)`. -/
theorem isContained_stickmanGraph_jumpGraph_graphVIII :
    stickmanGraph ⊑ graphVIII.jumpGraph := by
  let f : Fin 7 → graphVIII.edgeSet
    | 0 => ⟨s(0, 5), by decide⟩
    | 1 => ⟨s(1, 2), by decide⟩
    | 2 => ⟨s(0, 3), by decide⟩
    | 3 => ⟨s(0, 4), by decide⟩
    | 4 => ⟨s(3, 4), by decide⟩
    | 5 => ⟨s(0, 1), by decide⟩
    | 6 => ⟨s(0, 2), by decide⟩
  exact ⟨⟨⟨f, @fun a b ↦ (by decide : ∀ x y : Fin 7,
    stickmanGraph.Adj x y → graphVIII.jumpGraph.Adj (f x) (f y)) a b⟩,
    (by decide : ∀ x y : Fin 7, f x = f y → x = y)⟩⟩

/-- `graphVIII` has infinite dissipation number (`d(graphVIII) = ⊤`). -/
theorem dissipationNumber_graphVIII : dissipationNumber graphVIII = ⊤ :=
  dissipationNumber_eq_top_of_iteratedJump (k := 1)
    (dissipationNumber_eq_top_of_isSnippedSubgraph
      (IsContained.isSnippedSubgraph isContained_stickmanGraph_jumpGraph_graphVIII)
      dissipationNumber_stickmanGraph)

/-- `J(graphVIII)` accumulates `cycleGraph 5`. -/
theorem accumulates_jumpGraph_graphVIII : Accumulates graphVIII.jumpGraph (cycleGraph 5) :=
  (Accumulates.of_isSnippedSubgraph
    (IsContained.isSnippedSubgraph isContained_stickmanGraph_jumpGraph_graphVIII)
    accumulates_jumpGraph_stickmanGraph).of_jumpGraph

/-- `graphVIII` accumulates `cycleGraph 5`. -/
theorem accumulates_graphVIII_cycleFive : Accumulates graphVIII (cycleGraph 5) :=
  accumulates_jumpGraph_graphVIII.of_jumpGraph

end UsefulGraphs

/-! ### 3. Snipped-Subgraph Transport Bundle -/

section SnippedTransport

private lemma infinite_and_accumulates_aux {V W U : Type*}
    {H : SimpleGraph W} {G : SimpleGraph V} {T : SimpleGraph U}
    (hd : dissipationNumber H = ⊤) (hacc : Accumulates H.jumpGraph T)
    (hHG : IsSnippedSubgraph H G) :
    dissipationNumber G = ⊤ ∧ Accumulates G T :=
  ⟨dissipationNumber_eq_top_of_isSnippedSubgraph hHG hd,
    (Accumulates.of_isSnippedSubgraph hHG hacc).of_jumpGraph⟩

/-- Any graph having `cycleGraph 5` as a snipped subgraph has `d = ⊤` and accumulates `C_5`. -/
theorem infinite_and_accumulates_of_isSnipped_cycleFive {V : Type*} {G : SimpleGraph V}
    (h : IsSnippedSubgraph (cycleGraph 5) G) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) :=
  infinite_and_accumulates_aux dissipationNumber_cycleFive accumulates_jumpGraph_cycleFive h

/-- Any graph having `netGraph` as a snipped subgraph has `d = ⊤` and accumulates `N`. -/
theorem infinite_and_accumulates_of_isSnipped_netGraph {V : Type*} {G : SimpleGraph V}
    (h : IsSnippedSubgraph netGraph G) :
    dissipationNumber G = ⊤ ∧ Accumulates G netGraph :=
  infinite_and_accumulates_aux dissipationNumber_netGraph accumulates_jumpGraph_netGraph h

/-- Any graph having `K_{2,3}` as a snipped subgraph has `d = ⊤` and accumulates `C_5`. -/
theorem infinite_and_accumulates_of_isSnipped_k23 {V : Type*} {G : SimpleGraph V}
    (h : IsSnippedSubgraph (completeBipartiteGraph (Fin 2) (Fin 3)) G) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) :=
  infinite_and_accumulates_aux dissipationNumber_k23 accumulates_jumpGraph_k23 h

/-- Any graph having `bugGraph` as a snipped subgraph has `d = ⊤` and accumulates `C_5`. -/
theorem infinite_and_accumulates_of_isSnipped_bugGraph {V : Type*} {G : SimpleGraph V}
    (h : IsSnippedSubgraph bugGraph G) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) :=
  infinite_and_accumulates_aux dissipationNumber_bugGraph accumulates_jumpGraph_bugGraph h

/-- Any graph having `stickmanGraph` as a snipped subgraph has `d = ⊤` and accumulates `C_5`. -/
theorem infinite_and_accumulates_of_isSnipped_stickmanGraph {V : Type*} {G : SimpleGraph V}
    (h : IsSnippedSubgraph stickmanGraph G) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) :=
  infinite_and_accumulates_aux dissipationNumber_stickmanGraph
    accumulates_jumpGraph_stickmanGraph h

/-- Any graph having `pendulumGraph` as a snipped subgraph has `d = ⊤` and accumulates `C_5`. -/
theorem infinite_and_accumulates_of_isSnipped_pendulumGraph {V : Type*} {G : SimpleGraph V}
    (h : IsSnippedSubgraph pendulumGraph G) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) :=
  infinite_and_accumulates_aux dissipationNumber_pendulumGraph
    accumulates_jumpGraph_pendulumGraph h

/-- Any graph having `gammaGraph` as a snipped subgraph has `d = ⊤` and accumulates `C_5`. -/
theorem infinite_and_accumulates_of_isSnipped_gammaGraph {V : Type*} {G : SimpleGraph V}
    (h : IsSnippedSubgraph gammaGraph G) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) :=
  infinite_and_accumulates_aux dissipationNumber_gammaGraph accumulates_jumpGraph_gammaGraph h

/-- Any graph having `graphIV` as a snipped subgraph has `d = ⊤` and accumulates `C_5`. -/
theorem infinite_and_accumulates_of_isSnipped_graphIV {V : Type*} {G : SimpleGraph V}
    (h : IsSnippedSubgraph graphIV G) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) :=
  infinite_and_accumulates_aux dissipationNumber_graphIV accumulates_jumpGraph_graphIV h

/-- Any graph having `graphVIII` as a snipped subgraph has `d = ⊤` and accumulates `C_5`. -/
theorem infinite_and_accumulates_of_isSnipped_graphVIII {V : Type*} {G : SimpleGraph V}
    (h : IsSnippedSubgraph graphVIII G) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) :=
  infinite_and_accumulates_aux dissipationNumber_graphVIII accumulates_jumpGraph_graphVIII h

/-- Any graph having `pathGraph 6` as a snipped subgraph has `d = ⊤` and accumulates `C_5`. -/
theorem infinite_and_accumulates_of_isSnipped_pathGraph6 {V : Type*} {G : SimpleGraph V}
    (h : IsSnippedSubgraph (pathGraph 6) G) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) :=
  infinite_and_accumulates_aux dissipationNumber_pathGraph6 accumulates_jumpGraph_pathGraph6 h

/-- Any graph having `pathGraph n` (`n ≥ 6`) as a snipped subgraph has `d = ⊤` and accumulates
`C_5`. -/
theorem infinite_and_accumulates_of_isSnipped_pathGraph_of_le {V : Type*} {G : SimpleGraph V}
    {n : ℕ} (hn : 6 ≤ n) (h : IsSnippedSubgraph (pathGraph n) G) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) :=
  infinite_and_accumulates_of_isSnipped_pathGraph6
    (IsContained.trans_isSnippedSubgraph (pathGraph_isContained_of_le hn) h)

/-- Any graph having `cycleGraph n` (`n ≥ 5`) as a snipped subgraph has `d = ⊤` and accumulates
`C_5`. -/
theorem infinite_and_accumulates_of_isSnipped_cycleGraph_of_le {V : Type*} {G : SimpleGraph V}
    {n : ℕ} (hn : 5 ≤ n) (h : IsSnippedSubgraph (cycleGraph n) G) :
    dissipationNumber G = ⊤ ∧ Accumulates G (cycleGraph 5) :=
  infinite_and_accumulates_of_isSnipped_cycleFive
    ((isSnippedSubgraph_cycleFive_cycleGraph_of_le hn).trans h)

end SnippedTransport

end

end Papers.arxiv_2205_01796
