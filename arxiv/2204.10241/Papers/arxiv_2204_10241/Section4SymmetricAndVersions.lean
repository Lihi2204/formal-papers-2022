module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, Mariya Naumova, "On
   Nash-Solvability of Finite Two-Person Tight Vector Game Forms", arXiv:2204.10241 (v1),
   https://arxiv.org/abs/2204.10241. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10241.Section4ShortestPathGames
public import Papers.arxiv_2204_10241.Section1ExamplesAndGraphical

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 4 (Part 2): Symmetric SP Digraphs, Terminal Games, and Two Versions of Bi-SP

This module formalizes Subsections 4.3 and 4.4 of Vladimir Gurvich and Mariya Naumova, *On
Nash-Solvability of Finite Two-Person Tight Vector Game Forms* (`arXiv:2204.10241v1`), under
standard Lean axioms:

- **Subsection 4.3 (Symmetric digraphs, terminal games, and conditions `(C)`, `(C22)`, `(C')`,
  `(C'22)`)**:
  symmetric SP digraphs `IsSymmetricSPDigraph` (all non-terminal moves reversible), terminal local
  costs `IsTerminalCost`, terminal-set reformulation `TerminalSetSPGame` (Remark 5), unconditional
  Nash-solvability of two-person terminal SP games for arbitrary real cyclic costs
  (`isNashSolvable_twoPlayerTerminalSP`) and for `⊤` cyclic costs
  (`isNashSolvable_twoPlayerTerminalSP_top`) proved via Washburn–Gurvich backward induction
  (`isNashSolvable_dggsGameForm`), conditions `(C)` (`ConditionC`), `(C22)` (`ConditionC22`),
  `(C')` (`ConditionCPrime`), and `(C'22)` (`ConditionCPrime22`), and preservation of
  Nash-solvability under merging inner SCC outcomes (`mergeInnerOutcomes_preserves_nashSolvable`).
- **Subsection 4.4 (Theorem 3 global equivalences and Proposition 3 — two versions of Bi-SP)**:
  global Theorem 3 equivalences (`forall_isStrictTightVPlus_spVecForm_iff_weakBiSP`,
  `forall_isNashSolvableVPlus_spVecForm_iff_weakBiSP`), multi-inner-outcome two-person SP outcomes
  `msdggsSPOutcome`, per-game predicates (`GameBiSP`, `GameStrongBiSP`, `GameWeakBiSP`) and the
  strong Bi-SP conjecture `StrongBiShortestPathConjecture` under condition `(C')`, sharp per-game
  equivalences under no common degenerate strategies
  (`isStrictTightVPlus_spVecForm_iff_gameBiSP_of_noCommonDegenerate`,
  `gameBiSP_iff_gameStrongBiSP_of_noCommonDegenerate`,
  `gameStrongBiSP_iff_gameWeakBiSP_of_noCommonDegenerate`), coincidence of the strong and weak
  versions on symmetric SP digraphs (`toSCC_eq_of_isSymmetricSPDigraph`,
  `gameStrongBiSP_iff_gameWeakBiSP_of_isSymmetricSPDigraph`), Case 1 of Proposition 3 when no
  terminal vertex is reachable (`proposition3_case_no_st_path`), and an 8-vertex counterexample
  (`prop3CounterexampleGame`, `exists_degenerate_spVecForm_ne_not_msdggsSPOutcome_ne`,
  `exists_cyclic_msdggsSPOutcome_ne_under_CPrime`) showing that degenerate equilibria can break
  under `(C')` and cyclic equilibria can occur under `(C')` when both players have degenerate
  strategies.

## Main declarations

- `Papers.«arxiv-2204.10241».IsSymmetricSPDigraph`,
  `Papers.«arxiv-2204.10241».IsTerminalCost`, `Papers.«arxiv-2204.10241».TerminalSetSPGame`,
  `Papers.«arxiv-2204.10241».isNashSolvable_twoPlayerTerminalSP`,
  `Papers.«arxiv-2204.10241».isNashSolvable_twoPlayerTerminalSP_top`
- `Papers.«arxiv-2204.10241».ConditionC`, `Papers.«arxiv-2204.10241».ConditionC22`,
  `Papers.«arxiv-2204.10241».ConditionCPrime`, `Papers.«arxiv-2204.10241».ConditionCPrime22`,
  `Papers.«arxiv-2204.10241».mergeInnerOutcomes_preserves_nashSolvable`
- `Papers.«arxiv-2204.10241».forall_isStrictTightVPlus_spVecForm_iff_weakBiSP`,
  `Papers.«arxiv-2204.10241».forall_isNashSolvableVPlus_spVecForm_iff_weakBiSP`,
  `Papers.«arxiv-2204.10241».msdggsSPOutcome`,
  `Papers.«arxiv-2204.10241».GameBiSP`, `Papers.«arxiv-2204.10241».GameWeakBiSP`,
  `Papers.«arxiv-2204.10241».GameStrongBiSP`,
  `Papers.«arxiv-2204.10241».StrongBiShortestPathConjecture`,
  `Papers.«arxiv-2204.10241».StrongBiShortestPathConjecture.toWeak`,
  `Papers.«arxiv-2204.10241».BiShortestPathConjecture.toStrong`,
  `Papers.«arxiv-2204.10241».BiShortestPathConjecture.toWeak`
- `Papers.«arxiv-2204.10241».isStrictTightVPlus_spVecForm_iff_gameBiSP_of_noCommonDegenerate`,
  `Papers.«arxiv-2204.10241».gameBiSP_iff_gameStrongBiSP_of_noCommonDegenerate`,
  `Papers.«arxiv-2204.10241».gameStrongBiSP_iff_gameWeakBiSP_of_noCommonDegenerate`,
  `Papers.«arxiv-2204.10241».toSCC_eq_of_isSymmetricSPDigraph`,
  `Papers.«arxiv-2204.10241».gameStrongBiSP_iff_gameWeakBiSP_of_isSymmetricSPDigraph`,
  `Papers.«arxiv-2204.10241».proposition3_case_no_st_path`,
  `Papers.«arxiv-2204.10241».prop3CounterexampleGame`,
  `Papers.«arxiv-2204.10241».exists_degenerate_spVecForm_ne_not_msdggsSPOutcome_ne`,
  `Papers.«arxiv-2204.10241».exists_cyclic_msdggsSPOutcome_ne_under_CPrime`
-/

@[expose] public section

namespace Papers.arxiv_2204_10241

open Finset Function

/-! ### Subsection 4.3: Symmetric Digraphs, Terminal Games, and Conditions (C)–(C'22) -/

section SymmetricAndTerminal

variable {V : Type*}

/-- A digraph `D` with terminal vertex `t` is **symmetric** if every non-terminal move is
reversible: `D.Adj u w ↔ D.Adj w u` whenever `u ≠ t` and `w ≠ t` (Section 4.3, lines 1522–1525). -/
def IsSymmetricSPDigraph (D : Digraph V) (t : V) : Prop :=
  ∀ u w : V, u ≠ t → w ≠ t → (D.Adj u w ↔ D.Adj w u)

theorem isSymmetricSPDigraph_def (D : Digraph V) (t : V) :
    IsSymmetricSPDigraph D t = ∀ u w : V, u ≠ t → w ≠ t → (D.Adj u w ↔ D.Adj w u) := rfl

@[simp, grind =] theorem isSymmetricSPDigraph_iff {D : Digraph V} {t : V} :
    IsSymmetricSPDigraph D t ↔ ∀ u w : V, u ≠ t → w ≠ t → (D.Adj u w ↔ D.Adj w u) := Iff.rfl

/-- A local cost vector `u : Fin n → G.digraph.arcSet → ℝ` is **terminal** if `u i e = 0` for
every player `i` and every non-terminal move `e = (v, w)` with `w ≠ G.t` (Section 4.3,
lines 1532–1538). -/
def IsTerminalCost {n : ℕ} (G : NPersonSPGame V n) (u : Fin n → G.digraph.arcSet → ℝ) : Prop :=
  ∀ (i : Fin n) (e : G.digraph.arcSet), e.1.2 ≠ G.t → u i e = 0

/-- Terminal-set representation of a terminal SP game (Remark 5, Section 4.3, lines 1540–1546):
splitting the unique terminal `t` into one separate terminal vertex per incoming terminal move
`(u, t)` so that costs are assigned directly to terminal vertices. -/
structure TerminalSetSPGame (V : Type*) (n : ℕ) where
  /-- Underlying `$n$-person` SP game. -/
  base : NPersonSPGame V n
  /-- Cost assigned to each player `i` at each terminal arc `e = (u, base.t)`. -/
  terminalVertexCost : Fin n → {e : base.digraph.arcSet // e.1.2 = base.t} → ℝ

/-- Induced arc cost vector of a `TerminalSetSPGame`, equal to `terminalVertexCost i e` on
terminal arcs `e = (u, base.t)` and `0` on non-terminal arcs (Remark 5, lines 1540–1546). -/
noncomputable def TerminalSetSPGame.toArcCost [DecidableEq V] {n : ℕ}
    (T : TerminalSetSPGame V n) (i : Fin n) (e : T.base.digraph.arcSet) : ℝ := by
  classical
  exact if h : e.1.2 = T.base.t then T.terminalVertexCost i ⟨e, h⟩ else 0

/-- The induced arc cost vector of a `TerminalSetSPGame` is a terminal cost vector
(`IsTerminalCost`) (Remark 5, lines 1540–1546). -/
theorem TerminalSetSPGame.isTerminalCost_toArcCost [DecidableEq V] {n : ℕ}
    (T : TerminalSetSPGame V n) :
    IsTerminalCost T.base T.toArcCost := by
  intro i e hne
  dsimp only [TerminalSetSPGame.toArcCost]
  rw [dite_eq_right (fun h ↦ hne h)]

private lemma unique_terminal_arc_of_path {D : Digraph V} {P : List V} {s t : V}
    (hP : D.IsDirectedPathFromTo P s t) (hst : s ≠ t) :
    ∃ (a : V) (_hadj : D.Adj a t),
      (∀ p ∈ pathArcList P, p.2 = t ↔ p = (a, t)) ∧ (a, t) ∈ pathArcList P := by
  have hlen := two_le_length_of_isDirectedPathFromTo hP hst
  obtain ⟨hP_path, _, hP_last⟩ := hP
  have h_aux : ∀ {L : List V}, 2 ≤ L.length → L.Nodup → L.IsChain D.Adj →
      L.getLast? = some t →
      ∃ (a : V) (_hadj : D.Adj a t),
        (∀ p ∈ pathArcList L, p.2 = t ↔ p = (a, t)) ∧ (a, t) ∈ pathArcList L := by
    intro L; induction L with
    | nil => intro h; simp at h
    | cons x xs ihL =>
      intro hlenL hndL hchL hlastL
      cases xs with
      | nil => simp at hlenL
      | cons y ys =>
        rcases List.isChain_cons_cons.mp hchL with ⟨hxy, hrest⟩
        cases ys with
        | nil =>
          have hy : y = t := by simpa using hlastL
          subst hy
          refine ⟨x, hxy, fun p hp ↦ ?_, List.mem_cons_self⟩
          rw [pathArcList_cons_cons, pathArcList_singleton, List.mem_singleton] at hp
          subst hp; simp
        | cons z zs =>
          have hlast' : (y :: z :: zs).getLast? = some t := by
            simpa [List.getLast?_cons_cons] using hlastL
          obtain ⟨a, hadj, hiff, hmem⟩ := ihL (by simp) hndL.of_cons hrest hlast'
          have hy_ne : y ≠ t := by
            intro hyt
            have ht_mem : t ∈ z :: zs :=
              List.mem_of_getLast? (by simpa [List.getLast?_cons_cons] using hlast')
            rw [← hyt] at ht_mem
            exact (List.nodup_cons.mp hndL.of_cons).1 ht_mem
          refine ⟨a, hadj, fun p hp ↦ ?_, List.mem_cons_of_mem _ hmem⟩
          rw [pathArcList_cons_cons, List.mem_cons] at hp
          rcases hp with rfl | hp'
          · simp [hy_ne]
          · exact hiff p hp'
  exact h_aux hlen hP_path.nodup hP_path.isChain hP_last

/-- **Two-person terminal SP game Nash-solvability** (Section 4.3, lines 1531–1575): every finite
two-person SP game with terminal local costs (arbitrary real costs on terminal moves, `0` on
non-terminal moves) and arbitrary real cyclic costs `(cA, cB)` has a pure stationary Nash
equilibrium, proved via Washburn–Gurvich backward induction (`isNashSolvable_dggsGameForm`). -/
theorem isNashSolvable_twoPlayerTerminalSP [Fintype V] [DecidableEq V]
    (G : TwoPlayerSPGame V) (uA uB : G.digraph.arcSet → ℝ)
    (htermA : ∀ e : G.digraph.arcSet, e.1.2 ≠ G.t → uA e = 0)
    (htermB : ∀ e : G.digraph.arcSet, e.1.2 ≠ G.t → uB e = 0)
    (cA cB : ℝ) :
    ∃ (x : AliceSPStrategy G) (y : BobSPStrategy G),
      let cost : (G.digraph.arcSet → ℝ) → ℝ → Option (List V) → ℝ := fun u c o ↦
        match o with | some P => pathArcCost G.digraph u P | none => c
      (∀ x' : AliceSPStrategy G,
        cost uA cA (spGameForm G x y) ≤ cost uA cA (spGameForm G x' y)) ∧
      (∀ y' : BobSPStrategy G,
        cost uB cB (spGameForm G x y) ≤ cost uB cB (spGameForm G x y')) := by
  classical
  let S' : GraphicalGameStructure (V ⊕ G.digraph.arcSet) := {
    D := {
      Adj := fun p q ↦
        match p, q with
        | .inl u, .inl w => u ≠ G.t ∧ w ≠ G.t ∧ G.digraph.Adj u w
        | .inl u, .inr e => u ≠ G.t ∧ e.1 = (u, G.t)
        | .inr _, _ => False
    }
    V_A := {p | ∃ v : V, p = .inl v ∧ v ≠ G.t ∧ G.isAlice v = true}
    V_B := {p | ∃ v : V, p = .inl v ∧ v ≠ G.t ∧ G.isAlice v = false}
    V_T := {p | (∃ e : G.digraph.arcSet, p = .inr e) ∨ p = .inl G.t}
    disjoint_AB := Set.disjoint_left.mpr fun p ⟨v, hv, _, hA⟩ ⟨w, hw, _, hB⟩ ↦ by
      cases hv.symm.trans hw; simp [hA] at hB
    disjoint_AT := Set.disjoint_left.mpr fun p ⟨v, hv, hvt, _⟩ hT ↦ by
      rcases hT with ⟨e, he⟩ | ht
      · rw [hv] at he; cases he
      · rw [hv] at ht; exact hvt (Sum.inl.inj ht)
    disjoint_BT := Set.disjoint_left.mpr fun p ⟨v, hv, hvt, _⟩ hT ↦ by
      rcases hT with ⟨e, he⟩ | ht
      · rw [hv] at he; cases he
      · rw [hv] at ht; exact hvt (Sum.inl.inj ht)
    union_eq_univ := by
      ext p; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rcases p with v | e
      · by_cases hvt : v = G.t
        · right; right; exact congrArg Sum.inl hvt
        · left; cases hA : G.isAlice v
          · right; exact ⟨v, rfl, hvt, hA⟩
          · left; exact ⟨v, rfl, hvt, hA⟩
      · right; left; exact ⟨e, rfl⟩
    mem_V_T_iff := fun p ↦ by
      rcases p with v | e
      · simp only [Set.mem_ofPred_eq, reduceCtorEq, exists_false, Sum.inl.injEq, false_or]
        constructor
        · rintro rfl; ext q; cases q <;> simp
        · intro hemp; by_contra hvt
          have h0 : ∀ q, q ∉ ({
            Adj := fun p q ↦
              match p, q with
              | .inl u, .inl w => u ≠ G.t ∧ w ≠ G.t ∧ G.digraph.Adj u w
              | .inl u, .inr e => u ≠ G.t ∧ e.1 = (u, G.t)
              | .inr _, _ => False
          } : Digraph (V ⊕ G.digraph.arcSet)).outNeighborSet (Sum.inl v) := by
            intro q hq; rw [hemp] at hq; exact hq
          obtain ⟨w, hw⟩ := G.isSP.out_nonempty v hvt
          by_cases hwt : w = G.t
          · subst hwt; exact h0 (Sum.inr ⟨(v, G.t), hw⟩) ⟨hvt, rfl⟩
          · exact h0 (Sum.inl w) ⟨hvt, hwt, hw⟩
      · simp only [Set.mem_ofPred_eq, Sum.inr.injEq, reduceCtorEq, or_false]
        constructor
        · intro _; ext q; cases q <;> simp
        · intro _; exact ⟨e, rfl⟩
  }
  let rA' : Option (V ⊕ G.digraph.arcSet) → ℝ := fun o ↦
    match o with
    | some (.inr e) => - uA e
    | some (.inl _) => - cA
    | none => - cA
  let rB' : Option (V ⊕ G.digraph.arcSet) → ℝ := fun o ↦
    match o with
    | some (.inr e) => - uB e
    | some (.inl _) => - cB
    | none => - cB
  obtain ⟨xS, yS, hneA, hneB⟩ := isNashSolvable_dggsGameForm S' (.inl G.s) rA' rB'
  let projOut : ∀ (v : V), v ≠ G.t → S'.D.outNeighborSet (.inl v) → G.digraph.outNeighborSet v :=
    fun v _ w ↦
      match w with
      | ⟨.inl u, hu⟩ => ⟨u, hu.2.2⟩
      | ⟨.inr e, he⟩ => ⟨G.t, by have hadj := e.2; rw [he.2] at hadj; exact hadj⟩
  let liftOut : ∀ (v : V), v ≠ G.t → G.digraph.outNeighborSet v → S'.D.outNeighborSet (.inl v) :=
    fun v hvt w ↦
      if hwt : w.1 = G.t then ⟨.inr ⟨(v, G.t), hwt ▸ w.2⟩, hvt, rfl⟩
      else ⟨.inl w.1, hvt, hwt, w.2⟩
  let x : AliceSPStrategy G := fun v ↦
    projOut v.1 v.2.1 (xS ⟨.inl v.1, ⟨v.1, rfl, v.2.1, v.2.2⟩⟩)
  let y : BobSPStrategy G := fun v ↦
    projOut v.1 v.2.1 (yS ⟨.inl v.1, ⟨v.1, rfl, v.2.1, v.2.2⟩⟩)
  let liftX : AliceSPStrategy G → AliceGraphicalStrategy S' := fun x₀ p ↦
    let v := Classical.choose p.2
    let hv := Classical.choose_spec p.2
    let out := liftOut v hv.2.1 (x₀ ⟨v, hv.2.1, hv.2.2⟩)
    ⟨out.1, by rw [hv.1]; exact out.2⟩
  let liftY : BobSPStrategy G → BobGraphicalStrategy S' := fun y₀ p ↦
    let v := Classical.choose p.2
    let hv := Classical.choose_spec p.2
    let out := liftOut v hv.2.1 (y₀ ⟨v, hv.2.1, hv.2.2⟩)
    ⟨out.1, by rw [hv.1]; exact out.2⟩
  have hrel : ∀ (x₀ : AliceSPStrategy G) (y₀ : BobSPStrategy G)
      (xS₀ : AliceGraphicalStrategy S') (yS₀ : BobGraphicalStrategy S'),
      (∀ v : {v : V // v ≠ G.t ∧ G.isAlice v = true},
        projOut v.1 v.2.1 (xS₀ ⟨.inl v.1, ⟨v.1, rfl, v.2.1, v.2.2⟩⟩) = x₀ v) →
      (∀ v : {v : V // v ≠ G.t ∧ G.isAlice v = false},
        projOut v.1 v.2.1 (yS₀ ⟨.inl v.1, ⟨v.1, rfl, v.2.1, v.2.2⟩⟩) = y₀ v) →
      (∀ P : List V, spGameForm G x₀ y₀ = some P →
        ∃ (a : V) (hadj : G.digraph.Adj a G.t),
          pathArcCost G.digraph uA P = uA ⟨(a, G.t), hadj⟩ ∧
          pathArcCost G.digraph uB P = uB ⟨(a, G.t), hadj⟩ ∧
          dggsGameForm S' (.inl G.s) xS₀ yS₀ = some (.inr ⟨(a, G.t), hadj⟩)) ∧
      (spGameForm G x₀ y₀ = none → dggsGameForm S' (.inl G.s) xS₀ yS₀ = none) := by
    intro x₀ y₀ xS₀ yS₀ hx_proj hy_proj
    have hstep_rel : ∀ v : V, v ≠ G.t →
        (graphicalStep S' xS₀ yS₀ (.inl v) = .inl (G.step x₀ y₀ v) ∧ G.step x₀ y₀ v ≠ G.t) ∨
        (∃ (hadj : G.digraph.Adj v G.t),
          graphicalStep S' xS₀ yS₀ (.inl v) = .inr ⟨(v, G.t), hadj⟩ ∧ G.step x₀ y₀ v = G.t) := by
      intro v hvt
      by_cases ha : G.isAlice v = true
      · have hA_mem : (.inl v : V ⊕ G.digraph.arcSet) ∈ S'.V_A := ⟨v, rfl, hvt, ha⟩
        rw [graphicalStep_of_mem_V_A xS₀ yS₀ hA_mem, TwoPlayerSPGame.step_of_isAlice G x₀ y₀ hvt ha]
        have hp := hx_proj ⟨v, hvt, ha⟩
        cases hw : xS₀ ⟨.inl v, hA_mem⟩ with
        | mk q hq =>
          rcases q with u | e
          · left; dsimp only [projOut] at hp; rw [hw] at hp; simp [← hp, hq.2.1]
          · right; dsimp only [projOut] at hp; rw [hw] at hp
            have harc_mem : (v, G.t) ∈ G.digraph.arcSet := by
              have h := e.2; rw [hq.2] at h; exact h
            have he_eq : e = ⟨(v, G.t), harc_mem⟩ := Subtype.ext hq.2
            refine ⟨harc_mem, by rw [← he_eq], ?_⟩
            exact congrArg Subtype.val hp.symm
      · have hb : G.isAlice v = false := Bool.eq_false_iff.mpr ha
        have hB_mem : (.inl v : V ⊕ G.digraph.arcSet) ∈ S'.V_B := ⟨v, rfl, hvt, hb⟩
        rw [graphicalStep_of_mem_V_B xS₀ yS₀ hB_mem,
          TwoPlayerSPGame.step_of_not_isAlice G x₀ y₀ hvt ha]
        have hp := hy_proj ⟨v, hvt, hb⟩
        cases hw : yS₀ ⟨.inl v, hB_mem⟩ with
        | mk q hq =>
          rcases q with u | e
          · left; dsimp only [projOut] at hp; rw [hw] at hp; simp [← hp, hq.2.1]
          · right; dsimp only [projOut] at hp; rw [hw] at hp
            have harc_mem : (v, G.t) ∈ G.digraph.arcSet := by
              have h := e.2; rw [hq.2] at h; exact h
            have he_eq : e = ⟨(v, G.t), harc_mem⟩ := Subtype.ext hq.2
            refine ⟨harc_mem, by rw [← he_eq], ?_⟩
            exact congrArg Subtype.val hp.symm
    have hplay_rel : ∀ k : ℕ, (∀ i ≤ k, G.play x₀ y₀ i ≠ G.t) →
        graphicalPlay S' xS₀ yS₀ (.inl G.s) k = .inl (G.play x₀ y₀ k) := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hnot
        rw [graphicalPlay_succ, ihk (fun i hi ↦ hnot i (Nat.le_succ_of_le hi)),
          TwoPlayerSPGame.play_succ]
        rcases hstep_rel (G.play x₀ y₀ k) (hnot k (Nat.le_succ k)) with ⟨h1, _⟩ | ⟨_, _, h2⟩
        · exact h1
        · exact absurd ((TwoPlayerSPGame.play_succ G x₀ y₀ k).trans h2) (hnot (k + 1) le_rfl)
    constructor
    · intro P hsp
      obtain ⟨hP, _⟩ := (spGameForm_eq_some_iff G x₀ y₀ P).mp hsp
      obtain ⟨a, hadj, hiff, hmem⟩ := unique_terminal_arc_of_path hP G.isSP.s_ne_t
      have hcA : pathArcCost G.digraph uA P = uA ⟨(a, G.t), hadj⟩ := by
        rw [pathArcCost_eq_sum]
        rw [Finset.sum_eq_single ⟨(a, G.t), hadj⟩]
        · simp only [pathSupportVec_apply, mem_pathArcFinset_iff.mpr hmem, ↓reduceIte, mul_one]
        · intro e _ hne
          by_cases he2 : e.1.2 = G.t
          · rw [pathSupportVec_apply]
            split_ifs with hm
            · exact absurd (Subtype.ext ((hiff e.1 (mem_pathArcFinset_iff.mp hm)).mp he2)) hne
            · ring
          · rw [htermA e he2, zero_mul]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hcB : pathArcCost G.digraph uB P = uB ⟨(a, G.t), hadj⟩ := by
        rw [pathArcCost_eq_sum]
        rw [Finset.sum_eq_single ⟨(a, G.t), hadj⟩]
        · simp only [pathSupportVec_apply, mem_pathArcFinset_iff.mpr hmem, ↓reduceIte, mul_one]
        · intro e _ hne
          by_cases he2 : e.1.2 = G.t
          · rw [pathSupportVec_apply]
            split_ifs with hm
            · exact absurd (Subtype.ext ((hiff e.1 (mem_pathArcFinset_iff.mp hm)).mp he2)) hne
            · ring
          · rw [htermB e he2, zero_mul]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      refine ⟨a, hadj, hcA, hcB, ?_⟩
      obtain ⟨m, hm_le_V, hm_t, hm_min, hP_eq⟩ := exists_min_hit_of_spGameForm_eq_some G hsp
      have hm_pos : 0 < m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0] at hm_t; exact G.isSP.s_ne_t hm_t
      have hm_prev : graphicalPlay S' xS₀ yS₀ (.inl G.s) (m - 1) = .inl (G.play x₀ y₀ (m - 1)) :=
        hplay_rel (m - 1) fun i hi ↦ hm_min i (by omega)
      have ha_eq : G.play x₀ y₀ (m - 1) = a := by
        have harc_m : (G.play x₀ y₀ (m - 1), G.t) ∈
            pathArcList ((List.range (m + 1)).map (G.play x₀ y₀)) := by
          have : ∀ k : ℕ, (G.play x₀ y₀ k, G.play x₀ y₀ (k + 1)) ∈
              pathArcList ((List.range (k + 2)).map (G.play x₀ y₀)) := by
            intro k; induction k with
            | zero => simp [List.range_succ_eq_map]
            | succ k ihk =>
              have hsplit : (List.range (k + 3)).map (G.play x₀ y₀) =
                  G.play x₀ y₀ 0 :: ((List.range (k + 2)).map fun j ↦ G.play x₀ y₀ (j + 1)) := by
                rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
              rw [hsplit]
              cases hL : ((List.range (k + 2)).map fun j ↦ G.play x₀ y₀ (j + 1)) with
              | nil => simp [List.range_succ_eq_map] at hL
              | cons u us =>
                rw [pathArcList_cons_cons, List.mem_cons]; right
                rw [← hL]
                have hshift : ((List.range (k + 2)).map fun j ↦ G.play x₀ y₀ (j + 1)) =
                    ((List.range (k + 2)).map (G.play x₀ y₀)).map (G.step x₀ y₀) := by
                  rw [List.map_map]; congr 1; ext j; exact TwoPlayerSPGame.play_succ G x₀ y₀ j
                rw [hshift]
                have hmap : ∀ {L : List V} {p : V × V}, p ∈ pathArcList L →
                    (G.step x₀ y₀ p.1, G.step x₀ y₀ p.2) ∈ pathArcList (L.map (G.step x₀ y₀)) := by
                  intro L; induction L with
                  | nil => intro _ h; simp at h
                  | cons q qs ihL =>
                    intro p h; cases qs with
                    | nil => simp at h
                    | cons r rs =>
                      rw [pathArcList_cons_cons, List.mem_cons] at h
                      rw [List.map_cons, List.map_cons, pathArcList_cons_cons, List.mem_cons]
                      rcases h with rfl | h'
                      · exact Or.inl rfl
                      · exact Or.inr (ihL h')
                simpa [TwoPlayerSPGame.play_succ] using hmap ihk
          have h1 := this (m - 1)
          have hm1 : (m - 1) + 1 = m := by omega
          have hm2 : (m - 1) + 2 = m + 1 := by omega
          rw [hm1, hm_t, hm2] at h1; exact h1
        rw [hP_eq] at harc_m
        exact (Prod.mk.inj ((hiff _ harc_m).mp rfl)).1
      have hstep_m : graphicalPlay S' xS₀ yS₀ (.inl G.s) m = .inr ⟨(a, G.t), hadj⟩ := by
        have hm1 : m = (m - 1) + 1 := by omega
        rw [hm1, graphicalPlay_succ, hm_prev, ha_eq]
        rcases hstep_rel a (ha_eq ▸ hm_min (m - 1) (by omega)) with ⟨_, hne⟩ | ⟨hadj', hstep', _⟩
        · have hstep_t : G.step x₀ y₀ a = G.t := by
            rw [← ha_eq, ← TwoPlayerSPGame.play_succ, ← hm1, hm_t]
          exact absurd hstep_t hne
        · exact hstep'
      have hterm_mem : (.inr ⟨(a, G.t), hadj⟩ : V ⊕ G.digraph.arcSet) ∈ S'.V_T :=
        Or.inl ⟨⟨(a, G.t), hadj⟩, rfl⟩
      have hcard_play : graphicalPlay S' xS₀ yS₀ (.inl G.s) (Fintype.card (V ⊕ G.digraph.arcSet)) =
          .inr ⟨(a, G.t), hadj⟩ := by
        have hle : m ≤ Fintype.card (V ⊕ G.digraph.arcSet) := by simp; omega
        have hdiff : Fintype.card (V ⊕ G.digraph.arcSet) =
            m + (Fintype.card (V ⊕ G.digraph.arcSet) - m) := (Nat.add_sub_cancel' hle).symm
        have hplay_m_T : graphicalPlay S' xS₀ yS₀ (.inl G.s) m ∈ S'.V_T := by
          rw [hstep_m]; exact hterm_mem
        rw [hdiff, graphicalPlay_eq_of_mem_V_T hplay_m_T, hstep_m]
      rw [dggsGameForm_apply, msdggsGameForm_apply, hcard_play,
        sccToOptionTerminal_toSCC_of_mem_V_T S' hterm_mem]
    · intro hsp_none
      have hex := (spGameForm_eq_none_iff G x₀ y₀).mp hsp_none
      push Not at hex
      have hno_t : ∀ k : ℕ, G.play x₀ y₀ k ≠ G.t := by
        intro k hkt
        by_cases hk : k ≤ Fintype.card V
        · exact hex k hk hkt
        · have hcard : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
          obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt
            (fun r : Fin (Fintype.card V + 1) ↦ G.play x₀ y₀ r.1) hcard
          have hper_contra : ∀ a b : Fin (Fintype.card V + 1), a.1 < b.1 →
              G.play x₀ y₀ a.1 = G.play x₀ y₀ b.1 → False := by
            intro a b hlt hab
            have hper : ∀ r : ℕ, G.play x₀ y₀ (a.1 + r * (b.1 - a.1)) = G.play x₀ y₀ a.1 := by
              intro r; induction r with
              | zero => simp
              | succ r ihr =>
                have heq : a.1 + (r + 1) * (b.1 - a.1) =
                    (b.1 - a.1) + (a.1 + r * (b.1 - a.1)) := by ring
                rw [TwoPlayerSPGame.play_def] at ihr ⊢
                rw [heq, Function.iterate_add_apply, ihr, TwoPlayerSPGame.play_def,
                  ← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
                exact hab.symm
            have hfix : ∀ d : ℕ, G.play x₀ y₀ (k + d) = G.t := by
              intro d; induction d with
              | zero => simpa using hkt
              | succ d ihd => rw [← Nat.add_assoc, TwoPlayerSPGame.play_succ, ihd, G.step_terminal]
            let r := (k - a.1) + 1
            have hle : k ≤ a.1 + r * (b.1 - a.1) := by
              have : r ≤ r * (b.1 - a.1) := Nat.le_mul_of_pos_right r (by omega)
              omega
            have hcontra := hfix (a.1 + r * (b.1 - a.1) - k)
            rw [Nat.add_sub_cancel' hle, hper] at hcontra
            exact hex a.1 (Nat.le_of_lt_succ a.2) hcontra
          rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
          · exact hper_contra i j hlt hij
          · exact hne (Fin.ext heq)
          · exact hper_contra j i hgt hij.symm
      have hplay_S : ∀ k : ℕ, graphicalPlay S' xS₀ yS₀ (.inl G.s) k = .inl (G.play x₀ y₀ k) :=
        fun k ↦ hplay_rel k fun i _ ↦ hno_t i
      have hscc_eq : msdggsGameForm S' (.inl G.s) xS₀ yS₀ =
          S'.D.toSCC (.inl (G.play x₀ y₀ (Fintype.card (V ⊕ G.digraph.arcSet)))) := by
        rw [msdggsGameForm_apply, hplay_S]
      rw [dggsGameForm_apply, hscc_eq]
      refine sccToOptionTerminal_eq_none_of_not_exists_V_T S' ?_
      rintro ⟨q, hqC, hqT⟩
      obtain ⟨hrt1, _⟩ := Digraph.toSCC_eq_iff.mp hqC
      have hreach_S : ∀ {p₁ p₂ : V ⊕ G.digraph.arcSet},
          Relation.ReflTransGen S'.D.Adj p₁ p₂ → p₁ ∈ S'.V_T → p₁ = p₂ := by
        intro p₁ p₂ hrt' hp₁
        induction hrt' with
        | refl => rfl
        | @tail y₁ z₁ _ hyz ih =>
          have hy₁ : y₁ ∈ S'.V_T := ih ▸ hp₁
          have hemp := (S'.mem_V_T_iff y₁).mp hy₁
          have hmem : z₁ ∈ S'.D.outNeighborSet y₁ := hyz
          rw [hemp] at hmem; exact False.elim hmem
      have hnotT : (.inl (G.play x₀ y₀ (Fintype.card (V ⊕ G.digraph.arcSet))) :
          V ⊕ G.digraph.arcSet) ∉ S'.V_T := by
        simp [S', hno_t]
      have hq_eq : q = .inl (G.play x₀ y₀ (Fintype.card (V ⊕ G.digraph.arcSet))) :=
        hreach_S hrt1 hqT
      rw [hq_eq] at hqT
      exact hnotT hqT
  -- Combine `hrel` with `(xS, yS)` Nash equilibrium in `(dggsGameForm S', rA', rB')`
  have hproj_liftOut : ∀ (v : V) (hvt : v ≠ G.t) (w : G.digraph.outNeighborSet v),
      projOut v hvt (liftOut v hvt w) = w := by
    intro v hvt w
    dsimp only [liftOut, projOut]
    split_ifs with hwt
    · exact Subtype.ext hwt.symm
    · rfl
  have hproj_liftX : ∀ (x₀ : AliceSPStrategy G)
      (v : {v : V // v ≠ G.t ∧ G.isAlice v = true}),
      projOut v.1 v.2.1 (liftX x₀ ⟨.inl v.1, ⟨v.1, rfl, v.2.1, v.2.2⟩⟩) = x₀ v := by
    intro x₀ v
    have hsub : liftX x₀ ⟨.inl v.1, ⟨v.1, rfl, v.2.1, v.2.2⟩⟩ = liftOut v.1 v.2.1 (x₀ v) := by
      apply Subtype.ext
      dsimp only [liftX]
      generalize_proofs hp1 hp2
      have hchoose : Classical.choose hp1 = v.1 :=
        Sum.inl.inj (Classical.choose_spec hp1).1.symm
      let wSub : {v : V // v ≠ G.t ∧ G.isAlice v = true} :=
        ⟨Classical.choose hp1, (Classical.choose_spec hp1).2⟩
      have hwSub : wSub = v := Subtype.ext hchoose
      exact congrArg (fun u : {v : V // v ≠ G.t ∧ G.isAlice v = true} ↦
        (liftOut u.1 u.2.1 (x₀ u)).1) hwSub
    rw [hsub]
    exact hproj_liftOut v.1 v.2.1 (x₀ v)
  have hproj_liftY : ∀ (y₀ : BobSPStrategy G)
      (v : {v : V // v ≠ G.t ∧ G.isAlice v = false}),
      projOut v.1 v.2.1 (liftY y₀ ⟨.inl v.1, ⟨v.1, rfl, v.2.1, v.2.2⟩⟩) = y₀ v := by
    intro y₀ v
    have hsub : liftY y₀ ⟨.inl v.1, ⟨v.1, rfl, v.2.1, v.2.2⟩⟩ = liftOut v.1 v.2.1 (y₀ v) := by
      apply Subtype.ext
      dsimp only [liftY]
      generalize_proofs hp1 hp2
      have hchoose : Classical.choose hp1 = v.1 :=
        Sum.inl.inj (Classical.choose_spec hp1).1.symm
      let wSub : {v : V // v ≠ G.t ∧ G.isAlice v = false} :=
        ⟨Classical.choose hp1, (Classical.choose_spec hp1).2⟩
      have hwSub : wSub = v := Subtype.ext hchoose
      exact congrArg (fun u : {v : V // v ≠ G.t ∧ G.isAlice v = false} ↦
        (liftOut u.1 u.2.1 (y₀ u)).1) hwSub
    rw [hsub]
    exact hproj_liftOut v.1 v.2.1 (y₀ v)
  refine ⟨x, y, fun x' ↦ ?_, fun y' ↦ ?_⟩
  · have hA := hneA (liftX x')
    obtain ⟨hrel_some, hrel_none⟩ := hrel x y xS yS (fun _ ↦ rfl) (fun _ ↦ rfl)
    obtain ⟨hrel'_some, hrel'_none⟩ := hrel x' y (liftX x') yS (hproj_liftX x') (fun _ ↦ rfl)
    cases hsp : spGameForm G x y with
    | none =>
      rw [hrel_none hsp] at hA
      cases hsp' : spGameForm G x' y with
      | none => exact le_rfl
      | some P' =>
        obtain ⟨a', hadj', hcA', _, hd'⟩ := hrel'_some P' hsp'
        rw [hd'] at hA; dsimp only [rA'] at hA; dsimp only; rw [hcA']; linarith
    | some P =>
      obtain ⟨a, hadj, hcA, _, hd⟩ := hrel_some P hsp
      rw [hd] at hA
      cases hsp' : spGameForm G x' y with
      | none =>
        rw [hrel'_none hsp'] at hA; dsimp only [rA'] at hA; dsimp only; rw [hcA]; linarith
      | some P' =>
        obtain ⟨a', hadj', hcA', _, hd'⟩ := hrel'_some P' hsp'
        rw [hd'] at hA; dsimp only [rA'] at hA; dsimp only; rw [hcA, hcA']; linarith
  · have hB := hneB (liftY y')
    obtain ⟨hrel_some, hrel_none⟩ := hrel x y xS yS (fun _ ↦ rfl) (fun _ ↦ rfl)
    obtain ⟨hrel'_some, hrel'_none⟩ := hrel x y' xS (liftY y') (fun _ ↦ rfl) (hproj_liftY y')
    cases hsp : spGameForm G x y with
    | none =>
      rw [hrel_none hsp] at hB
      cases hsp' : spGameForm G x y' with
      | none => exact le_rfl
      | some P' =>
        obtain ⟨a', hadj', _, hcB', hd'⟩ := hrel'_some P' hsp'
        rw [hd'] at hB; dsimp only [rB'] at hB; dsimp only; rw [hcB']; linarith
    | some P =>
      obtain ⟨a, hadj, _, hcB, hd⟩ := hrel_some P hsp
      rw [hd] at hB
      cases hsp' : spGameForm G x y' with
      | none =>
        rw [hrel'_none hsp'] at hB; dsimp only [rB'] at hB; dsimp only; rw [hcB]; linarith
      | some P' =>
        obtain ⟨a', hadj', _, hcB', hd'⟩ := hrel'_some P' hsp'
        rw [hd'] at hB; dsimp only [rB'] at hB; dsimp only; rw [hcB, hcB']; linarith

/-- **Two-person terminal SP game Nash-solvability (condition `(C)` / `⊤` cyclic cost)**
(Section 4.3, lines 1548–1562): corollary of `isNashSolvable_twoPlayerTerminalSP` assigning cyclic
plays cost `⊤` (`+∞`). -/
theorem isNashSolvable_twoPlayerTerminalSP_top [Fintype V] [DecidableEq V]
    (G : TwoPlayerSPGame V) (uA uB : G.digraph.arcSet → ℝ)
    (htermA : ∀ e : G.digraph.arcSet, e.1.2 ≠ G.t → uA e = 0)
    (htermB : ∀ e : G.digraph.arcSet, e.1.2 ≠ G.t → uB e = 0) :
    ∃ (x : AliceSPStrategy G) (y : BobSPStrategy G),
      let cost : (G.digraph.arcSet → ℝ) → Option (List V) → WithTop ℝ := fun u o ↦
        match o with | some P => ↑(pathArcCost G.digraph u P) | none => ⊤
      (∀ x' : AliceSPStrategy G,
        cost uA (spGameForm G x y) ≤ cost uA (spGameForm G x' y)) ∧
      (∀ y' : BobSPStrategy G,
        cost uB (spGameForm G x y) ≤ cost uB (spGameForm G x y')) := by
  classical
  let _ : Fintype ↥G.digraph.arcSet := Subtype.fintype _
  let M : ℝ := 1 + ∑ e : G.digraph.arcSet, (|uA e| + |uB e|)
  have hM : ∀ (P : List V), pathArcCost G.digraph uA P < M ∧ pathArcCost G.digraph uB P < M := by
    intro P
    have hle : ∀ (u : G.digraph.arcSet → ℝ),
        pathArcCost G.digraph u P ≤ ∑ e : G.digraph.arcSet, |u e| := fun u ↦ by
      rw [pathArcCost_eq_sum]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      rw [pathSupportVec_apply]
      split_ifs
      · simpa using le_abs_self (u e)
      · simp [abs_nonneg]
    have hA := hle uA; have hB := hle uB
    have hsplit : ∑ e : G.digraph.arcSet, (|uA e| + |uB e|) =
        (∑ e : G.digraph.arcSet, |uA e|) + ∑ e : G.digraph.arcSet, |uB e| := Finset.sum_add_distrib
    have hnonA : 0 ≤ ∑ e : G.digraph.arcSet, |uA e| := Finset.sum_nonneg fun e _ ↦ abs_nonneg _
    have hnonB : 0 ≤ ∑ e : G.digraph.arcSet, |uB e| := Finset.sum_nonneg fun e _ ↦ abs_nonneg _
    constructor <;> dsimp only [M] <;> linarith
  obtain ⟨x, y, hA, hB⟩ := isNashSolvable_twoPlayerTerminalSP G uA uB htermA htermB M M
  refine ⟨x, y, fun x' ↦ ?_, fun y' ↦ ?_⟩
  · have h := hA x'
    cases hsp : spGameForm G x y with
    | none =>
      cases hsp' : spGameForm G x' y with
      | none => exact le_rfl
      | some P' =>
        simp only [hsp, hsp'] at h; linarith [(hM P').1]
    | some P =>
      cases hsp' : spGameForm G x' y with
      | none => exact le_top
      | some P' =>
        simp only [hsp, hsp'] at h; exact WithTop.coe_le_coe.mpr h
  · have h := hB y'
    cases hsp : spGameForm G x y with
    | none =>
      cases hsp' : spGameForm G x y' with
      | none => exact le_rfl
      | some P' =>
        simp only [hsp, hsp'] at h; linarith [(hM P').2]
    | some P =>
      cases hsp' : spGameForm G x y' with
      | none => exact le_top
      | some P' =>
        simp only [hsp, hsp'] at h; exact WithTop.coe_le_coe.mpr h

/-- **Condition `(C)`** (Section 4.3, lines 1561–1562): every terminal outcome `o ∈ tSet` has
strictly lower cost than the cycle outcome `c` for every player `i ∈ I`. -/
def ConditionC (I O : Type*) (tSet : Set O) (c : O) (cost : I → O → ℝ) : Prop :=
  ∀ (i : I) (o : O), o ∈ tSet → cost i o < cost i c

/-- **Condition `(C22)` (Catch 22)** (Section 4.3, lines 1571–1574): at least `2` players each
have at least `2` terminal outcomes with strictly higher cost (worse) than `c`. -/
def ConditionC22 (I O : Type*) [Fintype I] (tSet : Finset O) (c : O)
    (cost : I → O → ℝ) : Prop :=
  2 ≤ (Finset.univ.filter fun i : I ↦ 2 ≤ (tSet.filter fun o ↦ cost i c < cost i o).card).card

/-- **Condition `(C')`** (Section 4.3, lines 1607–1608): every terminal outcome `oT ∈ tSet` has
strictly lower cost than every inner outcome `oIn ∈ innerSet` for every player `i ∈ I`. -/
def ConditionCPrime (I O : Type*) (tSet innerSet : Set O) (cost : I → O → ℝ) : Prop :=
  ∀ (i : I) (oT oIn : O), oT ∈ tSet → oIn ∈ innerSet → cost i oT < cost i oIn

/-- **Condition `(C'22)`** (Section 4.3, lines 1612–1615): at least `2` players each have at least
`2` terminal outcomes with strictly higher cost (worse) than some inner outcome. -/
def ConditionCPrime22 (I O : Type*) [Fintype I] (tSet innerSet : Finset O)
    (cost : I → O → ℝ) : Prop :=
  2 ≤ (Finset.univ.filter fun i : I ↦
    2 ≤ (tSet.filter fun oT ↦ ∃ oIn ∈ innerSet, cost i oIn < cost i oT).card).card

/-- **Outcome merging preserves `$n$-person` Nash-solvability** (Section 4.3, lines 1592–1598):
if an `$n$-person` game form `g : (∀ i, Z i) → O` has a pure Nash equilibrium for every cost
assignment `cost : I → O → ℝ`, then merging all inner outcomes `innerSet` into a single outcome `c`
(`mergeInner z = if g z ∈ innerSet then c else g z`) preserves Nash-solvability. -/
theorem mergeInnerOutcomes_preserves_nashSolvable {I O : Type*} [DecidableEq I]
    {Z : I → Type*} (g : (∀ i, Z i) → O) (innerSet : Set O) (c : O)
    (hns : ∀ cost : I → O → ℝ, ∃ z : ∀ i, Z i, ∀ (i : I) (zi' : Z i),
      cost i (g z) ≤ cost i (g (Function.update z i zi'))) :
    ∀ cost' : I → O → ℝ, ∃ z : ∀ i, Z i, ∀ (i : I) (zi' : Z i),
      let g' : (∀ i, Z i) → O := fun w ↦ by classical exact if g w ∈ innerSet then c else g w
      cost' i (g' z) ≤ cost' i (g' (Function.update z i zi')) := by
  classical
  intro cost'
  let cost : I → O → ℝ := fun i o ↦ if o ∈ innerSet then cost' i c else cost' i o
  obtain ⟨z, hz⟩ := hns cost
  refine ⟨z, fun i zi' ↦ ?_⟩
  have h := hz i zi'
  dsimp only [cost] at h ⊢
  split_ifs at h ⊢ <;> exact h

end SymmetricAndTerminal

/-! ### Subsection 4.4: Theorem 3 Global Equivalences and Two Versions of Bi-SP (Proposition 3) -/

section TwoVersionsBiSP

variable {V : Type*}

/-- **Theorem 3 (Global tightness equivalence)** (Section 4.2, lines 1492–1496): every finite
two-person SP $v^+$-form is tight (`IsStrictTightVPlus`) if and only if the weak (`c`-augmented)
Bi-Shortest Path conjecture holds. -/
theorem forall_isStrictTightVPlus_spVecForm_iff_weakBiSP :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
        [Fintype ↥G.digraph.arcSet],
      IsStrictTightVPlus (spVecForm G)) ↔ WeakBiShortestPathConjecture := by
  classical
  constructor
  · intro h V _ _ G uA uB huA huB
    let _ : Fintype ↥G.digraph.arcSet := Subtype.fintype _
    exact (isStrictTightVPlus_spVecForm_iff_weakBiSP G).mp (h V G) uA uB huA huB
  · intro hw V _ _ G _
    exact (isStrictTightVPlus_spVecForm_iff_weakBiSP G).mpr (hw V G)

/-- **Theorem 3 (Global Nash-solvability equivalence)** (Section 4.2, lines 1492–1499): every
finite two-person SP $v^+$-form is Nash-solvable (`IsNashSolvableVPlus`) if and only if the weak
(`c`-augmented) Bi-Shortest Path conjecture holds. -/
theorem forall_isNashSolvableVPlus_spVecForm_iff_weakBiSP :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
        [Fintype ↥G.digraph.arcSet],
      IsNashSolvableVPlus (spVecForm G)) ↔ WeakBiShortestPathConjecture := by
  classical
  constructor
  · intro h V _ _ G uA uB huA huB
    let _ : Fintype ↥G.digraph.arcSet := Subtype.fintype _
    exact (isNashSolvableVPlus_spVecForm_iff_weakBiSP G).mp (h V G) uA uB huA huB
  · intro hw V _ _ G _
    exact (isNashSolvableVPlus_spVecForm_iff_weakBiSP G).mpr (hw V G)

/-- Multi-inner-outcome SP game form `g_{SCC} : X × Y → List V ⊕ G.digraph.SCC`, mapping
terminal plays to `Sum.inl P` (the realized `(s, t)`-path) and cyclic plays to `Sum.inr C`
(the eventual non-terminal SCC `C` of the lasso; Section 4.4, lines 1624–1630). -/
noncomputable def msdggsSPOutcome [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
    (x : AliceSPStrategy G) (y : BobSPStrategy G) : List V ⊕ G.digraph.SCC :=
  match spGameForm G x y with
  | some P => .inl P
  | none => .inr (G.digraph.toSCC (G.play x y (Fintype.card V)))

/-- Per-game standard Bi-SP property for a fixed two-person SP game `G` (Section 4.1,
lines 1324–1326). -/
def GameBiSP [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V) : Prop :=
  ∀ (uA uB : G.digraph.arcSet → ℝ), (∀ e, 0 < uA e) → (∀ e, 0 < uB e) →
    (AliceSPBestPaths G uB ∩ BobSPBestPaths G uA).Nonempty

/-- Per-game weak (`c`-augmented) Bi-SP property for a fixed two-person SP game `G` (Section 4.1,
lines 1342–1346). -/
def GameWeakBiSP [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V) : Prop :=
  ∀ (uA uB : G.digraph.arcSet → ℝ), (∀ e, 0 < uA e) → (∀ e, 0 < uB e) →
    (AliceSPBestOutcomes G uB ∩ BobSPBestOutcomes G uA).Nonempty

/-- Per-game strong (multi-inner-outcome under condition `(C')`) Bi-SP property for a fixed
two-person SP game `G` (Section 4.4, lines 1624–1630). -/
def GameStrongBiSP [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V) : Prop :=
  ∀ (uA uB : G.digraph.arcSet → ℝ), (∀ e, 0 < uA e) → (∀ e, 0 < uB e) →
  ∀ (innerCostA innerCostB : G.digraph.SCC → ℝ),
    (∀ (P : List V) (C : G.digraph.SCC), G.digraph.IsDirectedPathFromTo P G.s G.t →
      pathArcCost G.digraph uA P < innerCostA C ∧ pathArcCost G.digraph uB P < innerCostB C) →
    let costA : List V ⊕ G.digraph.SCC → ℝ := fun o ↦
      match o with | .inl P => pathArcCost G.digraph uA P | .inr C => innerCostA C
    let costB : List V ⊕ G.digraph.SCC → ℝ := fun o ↦
      match o with | .inl P => pathArcCost G.digraph uB P | .inr C => innerCostB C
    ∃ (x : AliceSPStrategy G) (y : BobSPStrategy G),
      (∀ x' : AliceSPStrategy G,
        costA (msdggsSPOutcome G x y) ≤ costA (msdggsSPOutcome G x' y)) ∧
      (∀ y' : BobSPStrategy G,
        costB (msdggsSPOutcome G x y) ≤ costB (msdggsSPOutcome G x y'))

/-- **Strong Bi-Shortest Path Conjecture** (Section 4.4, lines 1624–1630): for every finite
two-person SP game `G`, strictly positive edge costs `(uA, uB)`, and inner-SCC costs
`innerCostA, innerCostB : G.digraph.SCC → ℝ` satisfying condition `(C')` (every terminal
`(s, t)`-path has strictly lower cost than every inner SCC outcome for both players), the
multi-inner-outcome game has a pure stationary Nash equilibrium. -/
def StrongBiShortestPathConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V), GameStrongBiSP G

/-- Per-game Proposition 3 (Strong $\implies$ Weak): `GameStrongBiSP G` implies `GameWeakBiSP G`
(Section 4.4, lines 1632–1637). -/
theorem GameStrongBiSP.toWeak [Fintype V] [DecidableEq V] {G : TwoPlayerSPGame V}
    (hstrong : GameStrongBiSP G) : GameWeakBiSP G := by
  classical
  let _ : Fintype ↥G.digraph.arcSet := Subtype.fintype _
  suffices hns : IsNashSolvableVPlus (spVecForm G) by
    exact (isNashSolvableVPlus_spVecForm_iff_weakBiSP G).mp hns
  intro uA' uB' huA' huB'
  let eqv := Fintype.equivFin ↥G.digraph.arcSet
  let uA₀ : G.digraph.arcSet → ℝ := fun e ↦ uA' (eqv e)
  let uB₀ : G.digraph.arcSet → ℝ := fun e ↦ uB' (eqv e)
  let MA : ℝ := 1 + ∑ e : G.digraph.arcSet, uA₀ e
  let MB : ℝ := 1 + ∑ e : G.digraph.arcSet, uB₀ e
  have hC' : ∀ (P : List V) (C : G.digraph.SCC), G.digraph.IsDirectedPathFromTo P G.s G.t →
      pathArcCost G.digraph uA₀ P < MA ∧ pathArcCost G.digraph uB₀ P < MB := by
    intro P _ _
    have hbd : ∀ (u' : Fin (Fintype.card ↥G.digraph.arcSet) → ℝ), IsPosCostVec u' →
        pathArcCost G.digraph (fun e ↦ u' (eqv e)) P ≤ ∑ e : G.digraph.arcSet, u' (eqv e) := by
      intro u' hu'; rw [pathArcCost_eq_sum]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      rw [pathSupportVec_apply]; split_ifs
      · simp
      · simp only [mul_zero]; exact (hu' (eqv e)).le
    exact ⟨by linarith [hbd uA' huA'], by linarith [hbd uB' huB']⟩
  obtain ⟨x, y, hA, hB⟩ :=
    hstrong uA₀ uB₀ (fun e ↦ huA' _) (fun e ↦ huB' _) (fun _ ↦ MA) (fun _ ↦ MB) hC'
  have hcost_rel : ∀ (u' : Fin (Fintype.card ↥G.digraph.arcSet) → ℝ)
      (x₀ : AliceSPStrategy G) (y₀ : BobSPStrategy G),
      vPlusCost u' (spVecForm G x₀ y₀) =
        match spGameForm G x₀ y₀ with
        | some P => ↑(pathArcCost G.digraph (fun e ↦ u' (eqv e)) P)
        | none => ⊤ := by
    intro u' x₀ y₀; rw [spVecForm_apply]
    cases hsp : spGameForm G x₀ y₀ with
    | none => rfl
    | some P =>
      rw [vPlusCost_coe]; congr 1; rw [pathArcCost_eq_sum]; simp only [Function.comp_apply]
      exact Fintype.sum_equiv eqv.symm _ _ fun i ↦ by simp [eqv]
  refine ⟨x, y, fun x' ↦ ?_, fun y' ↦ ?_⟩
  · have h := hA x'; dsimp only [msdggsSPOutcome] at h
    rw [hcost_rel uA' x y, hcost_rel uA' x' y]
    cases hsp : spGameForm G x y <;> cases hsp' : spGameForm G x' y <;> simp only [hsp, hsp'] at h ⊢
    · exact le_rfl
    · have hP' := ((spGameForm_eq_some_iff G x' y _).mp hsp').1
      linarith [(hC' _ (G.digraph.toSCC (G.play x y (Fintype.card V))) hP').1]
    · exact le_top
    · exact WithTop.coe_le_coe.mpr h
  · have h := hB y'; dsimp only [msdggsSPOutcome] at h
    rw [hcost_rel uB' x y, hcost_rel uB' x y']
    cases hsp : spGameForm G x y <;> cases hsp' : spGameForm G x y' <;> simp only [hsp, hsp'] at h ⊢
    · exact le_rfl
    · have hP' := ((spGameForm_eq_some_iff G x y' _).mp hsp').1
      linarith [(hC' _ (G.digraph.toSCC (G.play x y (Fintype.card V))) hP').2]
    · exact le_top
    · exact WithTop.coe_le_coe.mpr h

/-- Per-game Proposition 3 (Standard $\implies$ Strong): `GameBiSP G` implies `GameStrongBiSP G`
(Section 4.4, lines 1650–1659). -/
theorem GameBiSP.toStrong [Fintype V] [DecidableEq V] {G : TwoPlayerSPGame V}
    (hbisp : GameBiSP G) : GameStrongBiSP G := by
  intro uA uB huA huB innerCostA innerCostB hC'
  obtain ⟨P, ⟨x, hPA_res, hminB⟩, ⟨y, hPB_res, hminA⟩⟩ := hbisp uA uB huA huB
  have hP_G : G.digraph.IsDirectedPathFromTo P G.s G.t :=
    hPA_res.mono fun u v hadj ↦ by
      rw [TwoPlayerSPGame.restrictAlice_adj_iff] at hadj
      split_ifs at hadj with h1 h2
      · subst hadj; exact (x ⟨u, h1, h2⟩).2
      · exact hadj
  have hsp_xy : spGameForm G x y = some P := by
    refine (spGameForm_eq_some_iff G x y P).mpr ⟨hP_G, fun p hp ↦ ?_⟩
    have hA_adj := mem_pathArcList_adj hPA_res.1 hp
    have hB_adj := mem_pathArcList_adj hPB_res.1 hp
    rw [TwoPlayerSPGame.restrictAlice_adj_iff] at hA_adj
    rw [TwoPlayerSPGame.restrictBob_adj_iff] at hB_adj
    split_ifs at hA_adj hB_adj with h1 h2
    · rw [TwoPlayerSPGame.step_of_isAlice G x y h1 h2]; exact hA_adj
    · rw [TwoPlayerSPGame.step_of_not_isAlice G x y h1 h2]; exact hB_adj
  refine ⟨x, y, fun x' ↦ ?_, fun y' ↦ ?_⟩
  · dsimp only [msdggsSPOutcome]; rw [hsp_xy]
    cases hsp' : spGameForm G x' y with
    | none => exact (hC' P (G.digraph.toSCC (G.play x' y (Fintype.card V))) hP_G).1.le
    | some P' => exact hminA P' (restrictBob_of_spGameForm G x' y hsp')
  · dsimp only [msdggsSPOutcome]; rw [hsp_xy]
    cases hsp' : spGameForm G x y' with
    | none => exact (hC' P (G.digraph.toSCC (G.play x y' (Fintype.card V))) hP_G).2.le
    | some P' => exact hminB P' (restrictAlice_of_spGameForm G x y' hsp')

/-- **Proposition 3 (Strong $\implies$ Weak)** (Section 4.4, lines 1632–1637): the strong
(multi-inner-outcome) version of the Bi-SP conjecture implies the weak (`c`-augmented) version. -/
theorem StrongBiShortestPathConjecture.toWeak (hstrong : StrongBiShortestPathConjecture) :
    WeakBiShortestPathConjecture :=
  fun V _ _ G ↦ (hstrong V G).toWeak

/-- **Proposition 3 (Standard $\implies$ Strong)** (Section 4.4, lines 1650–1659): the standard
Bi-Shortest Path conjecture implies the strong (multi-inner-outcome) version under condition
`(C')`. -/
theorem BiShortestPathConjecture.toStrong (hbisp : BiShortestPathConjecture) :
    StrongBiShortestPathConjecture :=
  fun V _ _ G ↦ GameBiSP.toStrong (hbisp V G)

/-- **Proposition 3 (Standard $\implies$ Weak)** (Section 4.4, lines 1632–1660): the standard
Bi-Shortest Path conjecture implies both the strong and weak versions. -/
theorem BiShortestPathConjecture.toWeak (hbisp : BiShortestPathConjecture) :
    WeakBiShortestPathConjecture :=
  hbisp.toStrong.toWeak

private lemma gameBiSP_of_isStrictTightVPlus_of_noCommonDegenerate
    [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V) [Fintype ↥G.digraph.arcSet]
    (hnd : (∀ x : AliceSPStrategy G, ¬ IsDegenerateRow (spVecForm G) x) ∨
      (∀ y : BobSPStrategy G, ¬ IsDegenerateCol (spVecForm G) y))
    (htight : IsStrictTightVPlus (spVecForm G)) : GameBiSP G := by
  have : Nonempty (AliceSPStrategy G) :=
    ⟨fun v ↦ Classical.choice (G.isSP.out_nonempty v.1 v.2.1).to_subtype⟩
  have : Nonempty (BobSPStrategy G) :=
    ⟨fun v ↦ Classical.choice (G.isSP.out_nonempty v.1 v.2.1).to_subtype⟩
  have : Finite (AliceSPStrategy G) := Pi.finite
  have : Finite (BobSPStrategy G) := Pi.finite
  intro uA uB huA huB
  let eqv := Fintype.equivFin ↥G.digraph.arcSet
  let uA' : Fin (Fintype.card ↥G.digraph.arcSet) → ℝ := uA ∘ eqv.symm
  let uB' : Fin (Fintype.card ↥G.digraph.arcSet) → ℝ := uB ∘ eqv.symm
  obtain ⟨x, y, hnotdeg, hneA, hneB⟩ :=
    htight.exists_nondegenerate_isVPlusNashEquilibrium (isWeaklyRectangularVPlus_spVecForm G)
      hnd uA' uB' (fun i ↦ huA _) (fun i ↦ huB _)
  have hcost : ∀ (u : G.digraph.arcSet → ℝ) {x₀ y₀ P}, spGameForm G x₀ y₀ = some P →
      vPlusCost (u ∘ eqv.symm) (spVecForm G x₀ y₀) = ↑(pathArcCost G.digraph u P) := by
    intro u x₀ y₀ P hsp; rw [spVecForm_apply, hsp, vPlusCost_coe]; congr 1
    rw [pathArcCost_eq_sum]
    exact Fintype.sum_equiv eqv.symm _ _ fun _ ↦ rfl
  cases hsp : spGameForm G x y with
  | none =>
    exfalso; apply hnotdeg; rw [isDegenerateSituation_iff, spVecForm_apply, hsp]
  | some P =>
    refine ⟨P, ⟨x, restrictAlice_of_spGameForm G x y hsp, fun Q hQ ↦ ?_⟩,
      ⟨y, restrictBob_of_spGameForm G x y hsp, fun Q hQ ↦ ?_⟩⟩
    · obtain ⟨y', hy'⟩ := exists_bobStrategy_of_restrictAlice G x hQ
      have h := hneB y'
      rwa [hcost uB hsp, hcost uB hy', WithTop.coe_le_coe] at h
    · obtain ⟨x', hx'⟩ := exists_aliceStrategy_of_restrictBob G y hQ
      have h := hneA x'
      rwa [hcost uA hsp, hcost uA hx', WithTop.coe_le_coe] at h

/-- **Sharp Theorem 3 (under no common degenerate strategies)** (Section 4.2, lines 1492–1499;
Theorem 2, Part 2): when at least one player has no degenerate strategy in `spVecForm G`, strict
tightness of `spVecForm G` is equivalent to the standard (non-`c`-augmented) per-game Bi-SP
property `GameBiSP G`. -/
theorem isStrictTightVPlus_spVecForm_iff_gameBiSP_of_noCommonDegenerate
    [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V) [Fintype ↥G.digraph.arcSet]
    (hnd : (∀ x : AliceSPStrategy G, ¬ IsDegenerateRow (spVecForm G) x) ∨
      (∀ y : BobSPStrategy G, ¬ IsDegenerateCol (spVecForm G) y)) :
    IsStrictTightVPlus (spVecForm G) ↔ GameBiSP G :=
  ⟨gameBiSP_of_isStrictTightVPlus_of_noCommonDegenerate G hnd,
    fun h ↦ (isStrictTightVPlus_spVecForm_iff_weakBiSP G).mpr h.toStrong.toWeak⟩

/-- **Sharp Proposition 3 (Standard $\iff$ Strong under no common degenerate strategies)**
(Section 4.4, lines 1632–1660; Theorem 2, Part 2): when at least one player has no degenerate
strategy in `spVecForm G`, the standard and strong per-game Bi-SP properties are equivalent. -/
theorem gameBiSP_iff_gameStrongBiSP_of_noCommonDegenerate
    [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V) [Fintype ↥G.digraph.arcSet]
    (hnd : (∀ x : AliceSPStrategy G, ¬ IsDegenerateRow (spVecForm G) x) ∨
      (∀ y : BobSPStrategy G, ¬ IsDegenerateCol (spVecForm G) y)) :
    GameBiSP G ↔ GameStrongBiSP G :=
  ⟨GameBiSP.toStrong, fun h ↦
    gameBiSP_of_isStrictTightVPlus_of_noCommonDegenerate G hnd
      ((isStrictTightVPlus_spVecForm_iff_weakBiSP G).mpr h.toWeak)⟩

/-- **Sharp Proposition 3 (Strong $\iff$ Weak under no common degenerate strategies)**
(Section 4.4, lines 1632–1660; Theorem 2, Part 2): when at least one player has no degenerate
strategy in `spVecForm G`, the strong and weak per-game Bi-SP properties are equivalent. -/
theorem gameStrongBiSP_iff_gameWeakBiSP_of_noCommonDegenerate
    [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V) [Fintype ↥G.digraph.arcSet]
    (hnd : (∀ x : AliceSPStrategy G, ¬ IsDegenerateRow (spVecForm G) x) ∨
      (∀ y : BobSPStrategy G, ¬ IsDegenerateCol (spVecForm G) y)) :
    GameStrongBiSP G ↔ GameWeakBiSP G :=
  ⟨GameStrongBiSP.toWeak, fun h ↦
    (gameBiSP_of_isStrictTightVPlus_of_noCommonDegenerate G hnd
      ((isStrictTightVPlus_spVecForm_iff_weakBiSP G).mpr h)).toStrong⟩

/-- **Unique inner SCC on symmetric SP digraphs** (Section 4.4, lines 1663–1665): on a symmetric
SP digraph `D` with initial vertex `s` and terminal `t`, any two non-terminal vertices `u ≠ t`
and `w ≠ t` lie in the same strongly connected component (`D.toSCC u = D.toSCC w`), so there is
a unique inner outcome. -/
theorem toSCC_eq_of_isSymmetricSPDigraph {D : Digraph V} {s t u w : V}
    (hsp : IsSPDigraph D s t) (hsym : IsSymmetricSPDigraph D t) (hu : u ≠ t) (hw : w ≠ t) :
    D.toSCC u = D.toSCC w := by
  have hP_no_early_t : ∀ {Q : List V} {s₀ : V},
      s₀ ≠ t → D.IsDirectedPathFromTo Q s₀ t →
      ∀ z ∈ Q, z ≠ t → Relation.ReflTransGen D.Adj s₀ z ∧ Relation.ReflTransGen D.Adj z s₀ := by
    intro Q; induction Q with
    | nil => intro _ _ hQ; exact absurd rfl hQ.1.ne_nil
    | cons a as ihQ =>
      intro s₀ hs₀ hQ z hz hzt
      have ha : a = s₀ := by simpa using hQ.2.1
      subst ha
      rw [List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact ⟨.refl, .refl⟩
      · cases as with
        | nil => simp at hz'
        | cons b bs =>
          rcases List.isChain_cons_cons.mp hQ.1.isChain with ⟨hab, hrest⟩
          have hbt : b ≠ t := by
            intro hbt_eq
            have hlast_t : (b :: bs).getLast? = some t := by
              simpa [List.getLast?_cons_cons] using hQ.2.2
            have hlast_b : (b :: bs).getLast? = some b := hbt_eq ▸ hlast_t
            cases bs with
            | nil => simp at hz'; exact hzt (hz'.trans hbt_eq)
            | cons c cs =>
              have hlast_c : (c :: cs).getLast? = some b := by
                simpa [List.getLast?_cons_cons] using hlast_b
              exact (List.nodup_cons.mp hQ.1.nodup.of_cons).1 (List.mem_of_getLast? hlast_c)
          have hQ' : D.IsDirectedPathFromTo (b :: bs) b t :=
            ⟨⟨List.cons_ne_nil _ _, hQ.1.nodup.of_cons, hrest⟩, rfl,
              by simpa [List.getLast?_cons_cons] using hQ.2.2⟩
          obtain ⟨h1, h2⟩ := ihQ hbt hQ' z hz' hzt
          have hba : D.Adj b a := (hsym a b hs₀ hbt).mp hab
          exact ⟨(Relation.ReflTransGen.single hab).trans h1,
            h2.trans (Relation.ReflTransGen.single hba)⟩
  have hreach_from_s : ∀ v : V, v ≠ t →
      Relation.ReflTransGen D.Adj s v ∧ Relation.ReflTransGen D.Adj v s := by
    intro v hvt
    obtain ⟨v', hv'⟩ := hsp.out_nonempty v hvt
    obtain ⟨P, hP, harc⟩ := hsp.arc_on_st_path v v' hv'
    exact hP_no_early_t hsp.s_ne_t hP v (mem_of_mem_pathArcList harc).1 hvt
  obtain ⟨hsu, hus⟩ := hreach_from_s u hu
  obtain ⟨hsw, hws⟩ := hreach_from_s w hw
  exact Digraph.toSCC_eq_iff.mpr ⟨hus.trans hsw, hws.trans hsu⟩

/-- **Coincidence of strong and weak Bi-SP on symmetric SP digraphs** (Section 4.4,
lines 1663–1665): when `G.digraph` is symmetric on non-terminal vertices, all non-terminal
vertices share one unique inner SCC (`toSCC_eq_of_isSymmetricSPDigraph`), so `GameStrongBiSP G`
and `GameWeakBiSP G` coincide. -/
theorem gameStrongBiSP_iff_gameWeakBiSP_of_isSymmetricSPDigraph
    [Fintype V] [DecidableEq V] (G : TwoPlayerSPGame V)
    (hsym : IsSymmetricSPDigraph G.digraph G.t) :
    GameStrongBiSP G ↔ GameWeakBiSP G := by
  refine ⟨GameStrongBiSP.toWeak, fun hweak uA uB huA huB innerCostA innerCostB hC' ↦ ?_⟩
  classical
  let _ : Fintype ↥G.digraph.arcSet := Subtype.fintype _
  let eqv := Fintype.equivFin ↥G.digraph.arcSet
  have hns : IsNashSolvableVPlus (spVecForm G) :=
    (isNashSolvableVPlus_spVecForm_iff_weakBiSP G).mpr hweak
  obtain ⟨x, y, hneA, hneB⟩ := hns (uA ∘ eqv.symm) (uB ∘ eqv.symm) (fun _ ↦ huA _) (fun _ ↦ huB _)
  have hcost : ∀ (u : G.digraph.arcSet → ℝ) {x₀ y₀ P}, spGameForm G x₀ y₀ = some P →
      vPlusCost (u ∘ eqv.symm) (spVecForm G x₀ y₀) = ↑(pathArcCost G.digraph u P) := by
    intro u x₀ y₀ P hsp; rw [spVecForm_apply, hsp, vPlusCost_coe]; congr 1
    rw [pathArcCost_eq_sum]; exact Fintype.sum_equiv eqv.symm _ _ fun _ ↦ rfl
  have hnotT : ∀ {x₀ y₀}, spGameForm G x₀ y₀ = none → G.play x₀ y₀ (Fintype.card V) ≠ G.t :=
    fun hnone ht ↦ (spGameForm_eq_none_iff G _ _).mp hnone ⟨Fintype.card V, le_rfl, ht⟩
  refine ⟨x, y, fun x' ↦ ?_, fun y' ↦ ?_⟩
  · dsimp only [msdggsSPOutcome]
    cases hsp : spGameForm G x y with
    | some P =>
      have hP := ((spGameForm_eq_some_iff G x y P).mp hsp).1
      cases hsp' : spGameForm G x' y with
      | none => exact (hC' P _ hP).1.le
      | some P' =>
        have h := hneA x'; rwa [hcost uA hsp, hcost uA hsp', WithTop.coe_le_coe] at h
    | none =>
      cases hsp' : spGameForm G x' y with
      | some P' =>
        have h := hneA x'
        rw [spVecForm_apply, hsp, vPlusCost_top, hcost uA hsp'] at h
        exact absurd h (not_le_of_gt (WithTop.coe_lt_top _))
      | none =>
        rw [toSCC_eq_of_isSymmetricSPDigraph G.isSP hsym (hnotT hsp) (hnotT hsp')]
  · dsimp only [msdggsSPOutcome]
    cases hsp : spGameForm G x y with
    | some P =>
      have hP := ((spGameForm_eq_some_iff G x y P).mp hsp).1
      cases hsp' : spGameForm G x y' with
      | none => exact (hC' P _ hP).2.le
      | some P' =>
        have h := hneB y'; rwa [hcost uB hsp, hcost uB hsp', WithTop.coe_le_coe] at h
    | none =>
      cases hsp' : spGameForm G x y' with
      | some P' =>
        have h := hneB y'
        rw [spVecForm_apply, hsp, vPlusCost_top, hcost uB hsp'] at h
        exact absurd h (not_le_of_gt (WithTop.coe_lt_top _))
      | none =>
        rw [toSCC_eq_of_isSymmetricSPDigraph G.isSP hsym (hnotT hsp) (hnotT hsp')]

private lemma exists_isDirectedPathFromTo_of_reflTransGen {D : Digraph V}
    {s t : V} (h : Relation.ReflTransGen D.Adj s t) :
    ∃ P : List V, D.IsDirectedPathFromTo P s t := by
  classical
  refine Relation.ReflTransGen.head_induction_on h ⟨[t], D.isDirectedPath_singleton t, rfl, rfl⟩ ?_
  intro a b hab _ ⟨P, hP⟩
  by_cases ha : a ∈ P
  · set idx := P.idxOf a
    have hidx : idx < P.length := List.idxOf_lt_length_of_mem ha
    have hget : P[idx] = a := List.getElem_idxOf hidx
    refine ⟨P.drop idx, hP.1.drop hidx, ?_, ?_⟩
    · rw [List.head?_drop, List.getElem?_eq_getElem hidx, hget]
    · have hne : P.drop idx ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        simp at this; omega
      have hlast : (P.drop idx).getLast hne = P.getLast hP.1.ne_nil :=
        List.getLast_drop hne
      rw [List.getLast?_eq_some_getLast hne, hlast, ← List.getLast?_eq_some_getLast hP.1.ne_nil,
        hP.2.2]
  · refine ⟨a :: P, ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨ha, hP.1.nodup⟩, ?_⟩, rfl, ?_⟩
    · cases P with
      | nil => exact absurd rfl hP.1.ne_nil
      | cons c cs =>
        have hc : c = b := by simpa using hP.2.1
        subst hc; exact List.isChain_cons_cons.mpr ⟨hab, hP.1.isChain⟩
    · cases P with
      | nil => exact absurd rfl hP.1.ne_nil
      | cons c cs => simpa [List.getLast?_cons_cons] using hP.2.2

/-- **Proposition 3, Case 1 (No terminal path from `s`)** (Section 4.4, lines 1643–1646): for
any finite graphical game structure `S` and start position `s` from which no terminal vertex in
`S.V_T` is reachable by a directed path, the weak DGGS game form `dggsGameForm S s` is constantly
`none` (hence trivially Nash-solvable), and the strong multi-inner-outcome game form
`msdggsGameForm S s` is Nash-solvable (by Washburn–Gurvich backward induction). -/
theorem proposition3_case_no_st_path [Fintype V] (S : GraphicalGameStructure V) (s : V)
    (hno : ∀ t ∈ S.V_T, ∀ P : List V, ¬ S.D.IsDirectedPathFromTo P s t) :
    (∀ x y, dggsGameForm S s x y = none) ∧
      IsNashSolvable (dggsGameForm S s) ∧
      IsNashSolvable (msdggsGameForm S s) := by
  classical
  have hconst : ∀ x y, dggsGameForm S s x y = none := by
    intro x y
    rcases (graphicalPlay_terminal_or_lasso S x y s).2 with
      ⟨t, htT, ⟨k, hk⟩, _, _⟩ | ⟨_, hdisj, _⟩
    · have hrt : Relation.ReflTransGen S.D.Adj s t := hk ▸ reflTransGen_graphicalPlay S x y s k
      obtain ⟨P, hP⟩ := exists_isDirectedPathFromTo_of_reflTransGen hrt
      exact (hno t htT P hP).elim
    · rw [dggsGameForm_apply, msdggsGameForm_apply]
      refine sccToOptionTerminal_eq_none_of_not_exists_V_T S fun ⟨q, hqC, hqT⟩ ↦ ?_
      have hmem : q ∈ (S.D.toSCC (graphicalPlay S x y s (Fintype.card V))).carrier ∩ S.V_T :=
        ⟨hqC, hqT⟩
      rw [hdisj] at hmem; exact hmem
  refine ⟨hconst, fun rA rB ↦ ?_, isNashSolvable_msdggsGameForm S s⟩
  refine ⟨Classical.arbitrary _, Classical.arbitrary _, fun x' ↦ ?_, fun y' ↦ ?_⟩
  · rw [hconst, hconst]
  · rw [hconst, hconst]

/-! #### Concrete 8-Vertex Counterexample for Proposition 3 (Two Inner SCCs) -/

/-- Concrete valid finite two-person SP game on `Fin 8` (`s = 0`, `t = 7`, `V_A = {0, 1, 3, 5}`,
`V_B = {2, 4, 6}`) with two distinct non-terminal SCCs `C₁ = {1, 2}` and `C₂ = {3, 4, 5, 6}` and
degenerate strategies for both players. Serves as a counterexample to the intermediate claim in
Proposition 3 (Section 4.4, lines 1650–1659) that every Nash equilibrium of `spVecForm G` is
terminal or remains a Nash equilibrium after distinguishing inner SCCs under `(C')`. -/
def prop3CounterexampleGame : TwoPlayerSPGame (Fin 8) where
  digraph := ⟨fun u v ↦
    (match u.1, v.1 with
    | 0, 1 | 0, 2 => true
    | 1, 2 | 1, 3 | 1, 4 => true
    | 2, 1 | 2, 3 => true
    | 3, 4 | 3, 6 => true
    | 4, 3 | 4, 5 => true
    | 5, 3 | 5, 7 => true
    | 6, 4 | 6, 7 => true
    | _, _ => false) = true⟩
  s := 0
  t := 7
  isSP := {
    s_ne_t := by decide
    out_nonempty := fun v hv ↦ by
      fin_cases v
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨7, rfl⟩
      · exact ⟨7, rfl⟩
      · exact absurd rfl hv
    out_terminal_empty := by
      ext w; fin_cases w <;> simp
    exists_st_path := ⟨[0, 1, 3, 4, 5, 7], by
      simp [Digraph.isDirectedPathFromTo_iff]⟩
    arc_on_st_path := fun u v huv ↦ by
      fin_cases u <;> fin_cases v <;> simp at huv
      · exact ⟨[0, 1, 3, 4, 5, 7], by simp [Digraph.isDirectedPathFromTo_iff]⟩
      · exact ⟨[0, 2, 3, 4, 5, 7], by simp [Digraph.isDirectedPathFromTo_iff]⟩
      · exact ⟨[0, 1, 2, 3, 4, 5, 7], by simp [Digraph.isDirectedPathFromTo_iff]⟩
      · exact ⟨[0, 1, 3, 4, 5, 7], by simp [Digraph.isDirectedPathFromTo_iff]⟩
      · exact ⟨[0, 1, 4, 5, 7], by simp [Digraph.isDirectedPathFromTo_iff]⟩
      · exact ⟨[0, 2, 1, 3, 4, 5, 7], by simp [Digraph.isDirectedPathFromTo_iff]⟩
      · exact ⟨[0, 2, 3, 4, 5, 7], by simp [Digraph.isDirectedPathFromTo_iff]⟩
      · exact ⟨[0, 1, 3, 4, 5, 7], by simp [Digraph.isDirectedPathFromTo_iff]⟩
      · exact ⟨[0, 1, 3, 6, 7], by simp [Digraph.isDirectedPathFromTo_iff]⟩
      · exact ⟨[0, 1, 4, 3, 6, 7], by simp [Digraph.isDirectedPathFromTo_iff]⟩
      · exact ⟨[0, 1, 3, 4, 5, 7], by simp [Digraph.isDirectedPathFromTo_iff]⟩
      · exact ⟨[0, 1, 4, 5, 3, 6, 7], by simp [Digraph.isDirectedPathFromTo_iff]⟩
      · exact ⟨[0, 1, 3, 4, 5, 7], by simp [Digraph.isDirectedPathFromTo_iff]⟩
      · exact ⟨[0, 1, 3, 6, 4, 5, 7], by simp [Digraph.isDirectedPathFromTo_iff]⟩
      · exact ⟨[0, 1, 3, 6, 7], by simp [Digraph.isDirectedPathFromTo_iff]⟩
  }
  isAlice := fun v ↦ match v.1 with | 0 | 1 | 3 | 5 => true | _ => false
  nonempty_A := ⟨0, by decide, by decide⟩
  nonempty_B := ⟨2, by decide, by decide⟩

private def prop3AliceX0 : AliceSPStrategy prop3CounterexampleGame
  | ⟨0, _⟩ => ⟨1, rfl⟩
  | ⟨1, _⟩ => ⟨2, rfl⟩
  | ⟨3, _⟩ => ⟨4, rfl⟩
  | ⟨5, _⟩ => ⟨3, rfl⟩
  | ⟨2, h⟩ => absurd h.2 (by decide)
  | ⟨4, h⟩ => absurd h.2 (by decide)
  | ⟨6, h⟩ => absurd h.2 (by decide)
  | ⟨7, h⟩ => absurd h.2 (by decide)

private def prop3AliceX1 : AliceSPStrategy prop3CounterexampleGame
  | ⟨0, _⟩ => ⟨1, rfl⟩
  | ⟨1, _⟩ => ⟨3, rfl⟩
  | ⟨3, _⟩ => ⟨4, rfl⟩
  | ⟨5, _⟩ => ⟨3, rfl⟩
  | ⟨2, h⟩ => absurd h.2 (by decide)
  | ⟨4, h⟩ => absurd h.2 (by decide)
  | ⟨6, h⟩ => absurd h.2 (by decide)
  | ⟨7, h⟩ => absurd h.2 (by decide)

private def prop3BobY0 : BobSPStrategy prop3CounterexampleGame
  | ⟨2, _⟩ => ⟨1, rfl⟩
  | ⟨4, _⟩ => ⟨3, rfl⟩
  | ⟨6, _⟩ => ⟨4, rfl⟩
  | ⟨0, h⟩ => absurd h.2 (by decide)
  | ⟨1, h⟩ => absurd h.2 (by decide)
  | ⟨3, h⟩ => absurd h.2 (by decide)
  | ⟨5, h⟩ => absurd h.2 (by decide)
  | ⟨7, h⟩ => absurd rfl h.1

private lemma prop3_spGameForm_eq_none_right (x' : AliceSPStrategy prop3CounterexampleGame) :
    spGameForm prop3CounterexampleGame x' prop3BobY0 = none := by
  rw [spGameForm_eq_none_iff]
  have hinv : ∀ k : ℕ, prop3CounterexampleGame.play x' prop3BobY0 k ≠ 5 ∧
      prop3CounterexampleGame.play x' prop3BobY0 k ≠ 7 := by
    intro k; induction k with
    | zero => rw [TwoPlayerSPGame.play_zero]; exact ⟨by decide, by decide⟩
    | succ k ih =>
      rw [TwoPlayerSPGame.play_succ]
      generalize hv : prop3CounterexampleGame.play x' prop3BobY0 k = v
      rw [hv] at ih
      have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by
        fin_cases v <;> simp
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [TwoPlayerSPGame.step_of_isAlice _ _ _ (by decide) (by decide)]
        have hw := (x' ⟨0, by decide, by decide⟩).2
        generalize hweq : (x' ⟨0, by decide, by decide⟩).1 = w
        rw [hweq] at hw; fin_cases w <;> simp [prop3CounterexampleGame] at hw ⊢
      · rw [TwoPlayerSPGame.step_of_isAlice _ _ _ (by decide) (by decide)]
        have hw := (x' ⟨1, by decide, by decide⟩).2
        generalize hweq : (x' ⟨1, by decide, by decide⟩).1 = w
        rw [hweq] at hw; fin_cases w <;> simp [prop3CounterexampleGame] at hw ⊢
      · rw [TwoPlayerSPGame.step_of_not_isAlice _ _ _ (by decide) (by decide)]
        exact ⟨by decide, by decide⟩
      · rw [TwoPlayerSPGame.step_of_isAlice _ _ _ (by decide) (by decide)]
        have hw := (x' ⟨3, by decide, by decide⟩).2
        generalize hweq : (x' ⟨3, by decide, by decide⟩).1 = w
        rw [hweq] at hw; fin_cases w <;> simp [prop3CounterexampleGame] at hw ⊢
      · rw [TwoPlayerSPGame.step_of_not_isAlice _ _ _ (by decide) (by decide)]
        exact ⟨by decide, by decide⟩
      · exact (ih.1 rfl).elim
      · rw [TwoPlayerSPGame.step_of_not_isAlice _ _ _ (by decide) (by decide)]
        exact ⟨by decide, by decide⟩
      · exact (ih.2 rfl).elim
  rintro ⟨k, _, hk⟩; exact (hinv k).2 hk

private lemma prop3_spGameForm_eq_none_left (y' : BobSPStrategy prop3CounterexampleGame) :
    spGameForm prop3CounterexampleGame prop3AliceX0 y' = none := by
  rw [spGameForm_eq_none_iff]
  have hinv : ∀ k : ℕ, prop3CounterexampleGame.play prop3AliceX0 y' k ≠ 6 ∧
      prop3CounterexampleGame.play prop3AliceX0 y' k ≠ 7 := by
    intro k; induction k with
    | zero => rw [TwoPlayerSPGame.play_zero]; exact ⟨by decide, by decide⟩
    | succ k ih =>
      rw [TwoPlayerSPGame.play_succ]
      generalize hv : prop3CounterexampleGame.play prop3AliceX0 y' k = v
      rw [hv] at ih
      have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by
        fin_cases v <;> simp
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [TwoPlayerSPGame.step_of_isAlice _ _ _ (by decide) (by decide)]
        exact ⟨by decide, by decide⟩
      · rw [TwoPlayerSPGame.step_of_isAlice _ _ _ (by decide) (by decide)]
        exact ⟨by decide, by decide⟩
      · rw [TwoPlayerSPGame.step_of_not_isAlice _ _ _ (by decide) (by decide)]
        have hw := (y' ⟨2, by decide, by decide⟩).2
        generalize hweq : (y' ⟨2, by decide, by decide⟩).1 = w
        rw [hweq] at hw; fin_cases w <;> simp [prop3CounterexampleGame] at hw ⊢
      · rw [TwoPlayerSPGame.step_of_isAlice _ _ _ (by decide) (by decide)]
        exact ⟨by decide, by decide⟩
      · rw [TwoPlayerSPGame.step_of_not_isAlice _ _ _ (by decide) (by decide)]
        have hw := (y' ⟨4, by decide, by decide⟩).2
        generalize hweq : (y' ⟨4, by decide, by decide⟩).1 = w
        rw [hweq] at hw; fin_cases w <;> simp [prop3CounterexampleGame] at hw ⊢
      · rw [TwoPlayerSPGame.step_of_isAlice _ _ _ (by decide) (by decide)]
        exact ⟨by decide, by decide⟩
      · exact (ih.1 rfl).elim
      · exact (ih.2 rfl).elim
  rintro ⟨k, _, hk⟩; exact (hinv k).2 hk

private lemma prop3_toSCC_one_ne_three :
    prop3CounterexampleGame.digraph.toSCC 1 ≠ prop3CounterexampleGame.digraph.toSCC 3 := by
  have hclosed : ∀ u v : Fin 8, Relation.ReflTransGen prop3CounterexampleGame.digraph.Adj u v →
      3 ≤ u.1 → 3 ≤ v.1 := by
    intro u v h
    induction h with
    | refl => intro hu; exact hu
    | @tail a b _ hab ih =>
      intro hu; have ha := ih hu
      fin_cases a <;> fin_cases b <;> simp [prop3CounterexampleGame] at hab ha ⊢
  intro heq
  have h31 := (Digraph.toSCC_eq_iff.mp heq).2
  have := hclosed 3 1 h31 (by decide)
  omega

private lemma prop3_toSCC_two_eq_one :
    prop3CounterexampleGame.digraph.toSCC 2 = prop3CounterexampleGame.digraph.toSCC 1 :=
  Digraph.toSCC_eq_iff.mpr ⟨Relation.ReflTransGen.single rfl, Relation.ReflTransGen.single rfl⟩

private lemma prop3_play_x0_y0 :
    prop3CounterexampleGame.play prop3AliceX0 prop3BobY0 (Fintype.card (Fin 8)) = 2 := by
  rw [Fintype.card_fin]; rfl

private lemma prop3_play_x1_y0 :
    prop3CounterexampleGame.play prop3AliceX1 prop3BobY0 (Fintype.card (Fin 8)) = 3 := by
  rw [Fintype.card_fin]; rfl

private lemma prop3_unit_pathArcCost_lt_100 (P : List (Fin 8)) :
    pathArcCost prop3CounterexampleGame.digraph (fun _ ↦ (1 : ℝ)) P < 100 := by
  classical
  let _ : Fintype ↥prop3CounterexampleGame.digraph.arcSet := Subtype.fintype _
  rw [pathArcCost_eq_sum]
  have hle : ∑ e : prop3CounterexampleGame.digraph.arcSet,
      (1 : ℝ) * pathSupportVec prop3CounterexampleGame.digraph P e ≤
      (Fintype.card ↥prop3CounterexampleGame.digraph.arcSet : ℝ) := by
    calc ∑ e : prop3CounterexampleGame.digraph.arcSet,
          (1 : ℝ) * pathSupportVec prop3CounterexampleGame.digraph P e
        ≤ ∑ _e : prop3CounterexampleGame.digraph.arcSet, (1 : ℝ) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          rw [one_mul, pathSupportVec_apply]; split_ifs <;> norm_num
      _ = (Fintype.card ↥prop3CounterexampleGame.digraph.arcSet : ℝ) := by simp
  have hcard : Fintype.card ↥prop3CounterexampleGame.digraph.arcSet ≤ 64 :=
    (Fintype.card_subtype_le _).trans (by decide)
  have hcardR : (Fintype.card ↥prop3CounterexampleGame.digraph.arcSet : ℝ) ≤ 64 := by
    exact_mod_cast hcard
  linarith

/-- **Proposition 3 Counterexample 1 (Degenerate `spVecForm` NE breaking under `(C')`)**
(Section 4.4, lines 1650–1659): there exist a valid two-person SP game `G` on `Fin 8`, strictly
positive arc costs `(uA, uB)`, inner-SCC costs `(innerCostA, innerCostB)` satisfying condition
`(C')`, and a strategy profile `(x₀, y₀)` that is a degenerate Nash equilibrium of `spVecForm G`
yet is **not** a Nash equilibrium of the multi-inner-outcome game `msdggsSPOutcome G`. -/
theorem exists_degenerate_spVecForm_ne_not_msdggsSPOutcome_ne :
    ∃ (G : TwoPlayerSPGame (Fin 8)) (_ : Fintype ↥G.digraph.arcSet)
      (uA uB : G.digraph.arcSet → ℝ), (∀ e, 0 < uA e) ∧ (∀ e, 0 < uB e) ∧
      ∃ (innerCostA innerCostB : G.digraph.SCC → ℝ),
        (∀ (P : List (Fin 8)) (C : G.digraph.SCC), G.digraph.IsDirectedPathFromTo P G.s G.t →
          pathArcCost G.digraph uA P < innerCostA C ∧ pathArcCost G.digraph uB P < innerCostB C) ∧
        ∃ (x : AliceSPStrategy G) (y : BobSPStrategy G),
          spGameForm G x y = none ∧
          IsVPlusNashEquilibrium (spVecForm G)
            (uA ∘ (Fintype.equivFin ↥G.digraph.arcSet).symm)
            (uB ∘ (Fintype.equivFin ↥G.digraph.arcSet).symm) x y ∧
          let costA : List (Fin 8) ⊕ G.digraph.SCC → ℝ := fun o ↦
            match o with | .inl P => pathArcCost G.digraph uA P | .inr C => innerCostA C
          ∃ x' : AliceSPStrategy G,
            costA (msdggsSPOutcome G x' y) < costA (msdggsSPOutcome G x y) := by
  classical
  let G := prop3CounterexampleGame
  let _ : Fintype ↥G.digraph.arcSet := Subtype.fintype _
  let innerCostA : G.digraph.SCC → ℝ := fun C ↦ if C = G.digraph.toSCC 1 then 200 else 100
  let innerCostB : G.digraph.SCC → ℝ := fun _ ↦ 200
  refine ⟨G, inferInstance, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    innerCostA, innerCostB, ?_, prop3AliceX0, prop3BobY0,
    prop3_spGameForm_eq_none_left prop3BobY0, ?_, ?_⟩
  · intro P C _
    have hlt := prop3_unit_pathArcCost_lt_100 P
    refine ⟨?_, by dsimp only [innerCostB]; linarith⟩
    dsimp only [innerCostA]; split_ifs <;> linarith
  · refine ⟨fun x' ↦ ?_, fun y' ↦ ?_⟩
    · dsimp only [G]
      rw [spVecForm_apply, spVecForm_apply, prop3_spGameForm_eq_none_right prop3AliceX0,
        prop3_spGameForm_eq_none_right x']
    · dsimp only [G]
      rw [spVecForm_apply, spVecForm_apply, prop3_spGameForm_eq_none_left prop3BobY0,
        prop3_spGameForm_eq_none_left y']
  · refine ⟨prop3AliceX1, ?_⟩
    dsimp only [msdggsSPOutcome, innerCostA, G]
    rw [prop3_spGameForm_eq_none_right prop3AliceX1, prop3_spGameForm_eq_none_right prop3AliceX0,
      prop3_play_x1_y0, prop3_play_x0_y0, prop3_toSCC_two_eq_one]
    dsimp only
    simp only [↓reduceIte, prop3_toSCC_one_ne_three.symm]
    norm_num

/-- **Proposition 3 Counterexample 2 (Cyclic `msdggsSPOutcome` NE under `(C')`)**
(Section 4.4, lines 1650–1659): there exist a valid two-person SP game `G` on `Fin 8`, strictly
positive arc costs `(uA, uB)`, inner-SCC costs `(innerCostA, innerCostB)` satisfying condition
`(C')`, and a strategy profile `(x₀, y₀)` that IS a pure stationary Nash equilibrium of
`msdggsSPOutcome G` yet produces a cyclic (non-terminal) play `spGameForm G x₀ y₀ = none`. -/
theorem exists_cyclic_msdggsSPOutcome_ne_under_CPrime :
    ∃ (G : TwoPlayerSPGame (Fin 8)) (uA uB : G.digraph.arcSet → ℝ),
      (∀ e, 0 < uA e) ∧ (∀ e, 0 < uB e) ∧
      ∃ (innerCostA innerCostB : G.digraph.SCC → ℝ),
        (∀ (P : List (Fin 8)) (C : G.digraph.SCC), G.digraph.IsDirectedPathFromTo P G.s G.t →
          pathArcCost G.digraph uA P < innerCostA C ∧ pathArcCost G.digraph uB P < innerCostB C) ∧
        let costA : List (Fin 8) ⊕ G.digraph.SCC → ℝ := fun o ↦
          match o with | .inl P => pathArcCost G.digraph uA P | .inr C => innerCostA C
        let costB : List (Fin 8) ⊕ G.digraph.SCC → ℝ := fun o ↦
          match o with | .inl P => pathArcCost G.digraph uB P | .inr C => innerCostB C
        ∃ (x : AliceSPStrategy G) (y : BobSPStrategy G),
          spGameForm G x y = none ∧
          (∀ x' : AliceSPStrategy G,
            costA (msdggsSPOutcome G x y) ≤ costA (msdggsSPOutcome G x' y)) ∧
          (∀ y' : BobSPStrategy G,
            costB (msdggsSPOutcome G x y) ≤ costB (msdggsSPOutcome G x y')) := by
  classical
  let G := prop3CounterexampleGame
  let innerCost : G.digraph.SCC → ℝ := fun C ↦ if C = G.digraph.toSCC 1 then 100 else 200
  refine ⟨G, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    innerCost, innerCost, ?_, prop3AliceX0, prop3BobY0,
    prop3_spGameForm_eq_none_left prop3BobY0, ?_, ?_⟩
  · intro P C _
    have hlt := prop3_unit_pathArcCost_lt_100 P
    constructor <;> (dsimp only [innerCost]; split_ifs <;> linarith)
  · intro x'
    dsimp only [msdggsSPOutcome, innerCost, G]
    rw [prop3_spGameForm_eq_none_right prop3AliceX0, prop3_spGameForm_eq_none_right x',
      prop3_play_x0_y0, prop3_toSCC_two_eq_one]
    dsimp only; simp only [↓reduceIte]; split_ifs <;> norm_num
  · intro y'
    dsimp only [msdggsSPOutcome, innerCost, G]
    rw [prop3_spGameForm_eq_none_left prop3BobY0, prop3_spGameForm_eq_none_left y',
      prop3_play_x0_y0, prop3_toSCC_two_eq_one]
    dsimp only; simp only [↓reduceIte]; split_ifs <;> norm_num

end TwoVersionsBiSP

end Papers.arxiv_2204_10241
