module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "Infinite
   Separation between General and Chromatic Memory", arXiv:2208.02691,
   https://arxiv.org/abs/2208.02691. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02691.Indistinguishability
public import Papers.arxiv_2208_02691.Transport
public import Papers.arxiv_2208_02691.UpperBound

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Proposition 2 and Theorem 1: Infinite Separation (`arXiv:2208.02691`, Sections 1 and 5)

Constructs the gadget arenas over the 5-color alphabet `fiveColorSet` (`main.tex:608-685`), proves
Proposition 2 (`main.tex:531-533`) that `chrMem (restrictCondition ropeLadder fiveColorSet) = ⊤`,
and derives Theorem 1 (, `main.tex:156-159`): there exists a finite
color set `C` (of size `5`) and a winning condition `W ⊆ C^ω` (a countable union of safety
conditions) with `genMem W = 2` and `chrMem W = ⊤`.

Also provides concrete non-vacuity witnesses for `IsMuller`, `HasGeneralMemory 2`, and `Arena`.

## Main definitions

- `GadgetVertex`, `gadgetArena`: the lower-bound gadget arena for length-`t` `Q`-indistinguishable
  words (`main.tex:609-668`).
- `IsSafetyCondition`: winning conditions defined by a set of prohibited finite prefixes
  (`main.tex:168`).

## Main results

- `chrMem_fiveColorSet_eq_top`: `chrMem (restrictCondition ropeLadder fiveColorSet) = ⊤`.
- `exists_finite_subset_chrMem_eq_top`: Proposition 2 (`main.tex:531-533`).
- `genMem_fiveColorSet_eq_two`: `genMem (restrictCondition ropeLadder fiveColorSet) = 2`.
- `uniform_separation`: Theorem 1 (, `main.tex:156-159`).
- `uniform_separation_five_colors`: Theorem 1 with explicit color cardinality `5` (`main.tex:162`).
- `ropeLadder_eq_iUnion_safety`: `RL` is a countable union of safety conditions
  (`main.tex:161, 168`).
- `witness_isMuller_buchi`, `witness_two_state_optimal`: concrete non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2208_02691

/-! ### The Five Colors as Subtype Elements -/

private noncomputable def colorF0 : fiveColorSet :=
  ⟨trapFun false, trapFun_mem_fiveColorSet false⟩

private noncomputable def colorF1 : fiveColorSet :=
  ⟨trapFun true, trapFun_mem_fiveColorSet true⟩

private noncomputable def colorH : fiveColorSet :=
  ⟨dropFun, dropFun_mem_fiveColorSet⟩

private noncomputable def colorP (b : Bool) : fiveColorSet :=
  ⟨stepFun seqI₀ seqI₁ b, stepFun_mem_fiveColorSet b⟩

/-! ### Lower-Bound Gadget Arena (`main.tex:608-668`) -/

/-- Vertices of the gadget arena for words of length `t ≥ 1` (`main.tex:609-668`):
- `start`: Antagonist start node `u`;
- `top i`, `bot i` (`i : Fin (t - 1)`): intermediate Antagonist nodes along the `x`- and
  `y`-branches;
- `tail j` (`j : Fin t`): nodes along the `t - 1` `h`-edges from `v = tail 0` to
  `w = tail (t - 1)` (the unique Protagonist node). -/
inductive GadgetVertex (t : ℕ) where
  /-- Start vertex `u` (Antagonist). -/
  | start : GadgetVertex t
  /-- Intermediate vertex on the upper (`x`) branch (Antagonist). -/
  | top : Fin (t - 1) → GadgetVertex t
  /-- Intermediate vertex on the lower (`y`) branch (Antagonist). -/
  | bot : Fin (t - 1) → GadgetVertex t
  /-- Vertex along the `h`-chain from `v = tail 0` to `w = tail (t - 1)` (Protagonist). -/
  | tail : Fin t → GadgetVertex t
deriving DecidableEq

namespace GadgetVertex

/-- Equivalence between `GadgetVertex t` and a finite sum of `Unit` and `Fin` types. -/
def equivSum (t : ℕ) :
    GadgetVertex t ≃ Unit ⊕ Fin (t - 1) ⊕ Fin (t - 1) ⊕ Fin t where
  toFun
    | .start => Sum.inl ()
    | .top i => Sum.inr (Sum.inl i)
    | .bot i => Sum.inr (Sum.inr (Sum.inl i))
    | .tail j => Sum.inr (Sum.inr (Sum.inr j))
  invFun
    | Sum.inl () => .start
    | Sum.inr (Sum.inl i) => .top i
    | Sum.inr (Sum.inr (Sum.inl i)) => .bot i
    | Sum.inr (Sum.inr (Sum.inr j)) => .tail j
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | i | i | j <;> rfl

/-- `Fintype` instance on `GadgetVertex t`. -/
instance instFintype (t : ℕ) : Fintype (GadgetVertex t) :=
  Fintype.ofEquiv _ (equivSum t).symm

/-- Node `v` (`tail 0`) where the two branches merge (`main.tex:627`). -/
def vNode {t : ℕ} (ht : 1 ≤ t) : GadgetVertex t :=
  .tail ⟨0, ht⟩

/-- Node `w` (`tail (t - 1)`), the unique Protagonist node (`main.tex:632`). -/
def wNode {t : ℕ} (ht : 1 ≤ t) : GadgetVertex t :=
  .tail ⟨t - 1, by omega⟩

/-- The `i`-th vertex (`0 ≤ i ≤ t`) along the upper (`x`) branch from `u` to `v`. -/
def topNode {t : ℕ} (ht : 1 ≤ t) (i : ℕ) : GadgetVertex t :=
  if h0 : i = 0 then .start
  else if hlt : i < t then .top ⟨i - 1, by omega⟩
  else vNode ht

/-- The `i`-th vertex (`0 ≤ i ≤ t`) along the lower (`y`) branch from `u` to `v`. -/
def botNode {t : ℕ} (ht : 1 ≤ t) (i : ℕ) : GadgetVertex t :=
  if h0 : i = 0 then .start
  else if hlt : i < t then .bot ⟨i - 1, by omega⟩
  else vNode ht

/-- `topNode ht 0 = .start`. -/
theorem topNode_zero {t : ℕ} (ht : 1 ≤ t) : topNode ht 0 = .start := by
  simp [topNode]

/-- `botNode ht 0 = .start`. -/
theorem botNode_zero {t : ℕ} (ht : 1 ≤ t) : botNode ht 0 = .start := by
  simp [botNode]

/-- `topNode ht t = vNode ht`. -/
theorem topNode_end {t : ℕ} (ht : 1 ≤ t) : topNode ht t = vNode ht := by
  have h0 : t ≠ 0 := by omega
  simp [topNode, h0]

/-- `botNode ht t = vNode ht`. -/
theorem botNode_end {t : ℕ} (ht : 1 ≤ t) : botNode ht t = vNode ht := by
  have h0 : t ≠ 0 := by omega
  simp [botNode, h0]

/-- No vertex strictly before the end of the upper branch equals `wNode ht`. -/
theorem topNode_ne_wNode {t : ℕ} (ht : 1 ≤ t) (i : ℕ) (hi : i < t) :
    topNode ht i ≠ wNode ht := by
  unfold topNode wNode
  split_ifs <;> simp

/-- No vertex strictly before the end of the lower branch equals `wNode ht`. -/
theorem botNode_ne_wNode {t : ℕ} (ht : 1 ≤ t) (i : ℕ) (hi : i < t) :
    botNode ht i ≠ wNode ht := by
  unfold botNode wNode
  split_ifs <;> simp

end GadgetVertex

section GadgetArena

private noncomputable def topArenaEdge {t : ℕ} (ht : 1 ≤ t) (x : List Bool) (hx : x.length = t)
    (i : Fin t) : ArenaEdge fiveColorSet (GadgetVertex t) :=
  ⟨GadgetVertex.topNode ht i.1,
    colorP (x[i.1]'(hx.symm ▸ i.2)),
    GadgetVertex.topNode ht (i.1 + 1)⟩

private noncomputable def botArenaEdge {t : ℕ} (ht : 1 ≤ t) (y : List Bool) (hy : y.length = t)
    (i : Fin t) : ArenaEdge fiveColorSet (GadgetVertex t) :=
  ⟨GadgetVertex.botNode ht i.1,
    colorP (y[i.1]'(hy.symm ▸ i.2)),
    GadgetVertex.botNode ht (i.1 + 1)⟩

private noncomputable def tailArenaEdge {t : ℕ} (j : Fin (t - 1)) :
    ArenaEdge fiveColorSet (GadgetVertex t) :=
  ⟨.tail ⟨j.1, by omega⟩, colorH, .tail ⟨j.1 + 1, by omega⟩⟩

private noncomputable def loopF0ArenaEdge {t : ℕ} (ht : 1 ≤ t) :
    ArenaEdge fiveColorSet (GadgetVertex t) :=
  ⟨GadgetVertex.wNode ht, colorF0, GadgetVertex.wNode ht⟩

private noncomputable def loopF1ArenaEdge {t : ℕ} (ht : 1 ≤ t) :
    ArenaEdge fiveColorSet (GadgetVertex t) :=
  ⟨GadgetVertex.wNode ht, colorF1, GadgetVertex.wNode ht⟩

private noncomputable def gadgetEdgeSet {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) :
    Set (ArenaEdge fiveColorSet (GadgetVertex t)) :=
  Set.range (topArenaEdge ht x hx) ∪
    Set.range (botArenaEdge ht y hy) ∪
    Set.range (tailArenaEdge (t := t)) ∪
    { loopF0ArenaEdge ht, loopF1ArenaEdge ht }

/-- The finite gadget arena over `fiveColorSet` associated with words `x, y` of length `t ≥ 1`
(`main.tex:608-668`). -/
noncomputable def gadgetArena {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) : Arena fiveColorSet (GadgetVertex t) where
  finiteV := inferInstance
  nonemptyV := ⟨.start⟩
  protagonist := {GadgetVertex.wNode ht}
  edges := gadgetEdgeSet ht x y hx hy
  finite_edges := by
    refine (((Set.finite_range _).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.Finite.insert _ (Set.finite_singleton _))
  total := by
    intro s
    cases s with
    | start =>
      refine ⟨colorP (x[0]'(hx.symm ▸ ht)), GadgetVertex.topNode ht 1, ?_⟩
      left; left; left
      refine ⟨⟨0, ht⟩, ?_⟩
      simp [topArenaEdge, GadgetVertex.topNode_zero]
    | top i =>
      have hi : i.1 + 1 < t := by omega
      refine ⟨colorP (x[i.1 + 1]'(hx.symm ▸ hi)), GadgetVertex.topNode ht (i.1 + 2), ?_⟩
      left; left; left
      refine ⟨⟨i.1 + 1, hi⟩, ?_⟩
      have hnode : GadgetVertex.topNode ht (i.1 + 1) = .top i := by
        simp [GadgetVertex.topNode, hi]
      simp [topArenaEdge, hnode]
    | bot i =>
      have hi : i.1 + 1 < t := by omega
      refine ⟨colorP (y[i.1 + 1]'(hy.symm ▸ hi)), GadgetVertex.botNode ht (i.1 + 2), ?_⟩
      left; left; right
      refine ⟨⟨i.1 + 1, hi⟩, ?_⟩
      have hnode : GadgetVertex.botNode ht (i.1 + 1) = .bot i := by
        simp [GadgetVertex.botNode, hi]
      simp [botArenaEdge, hnode]
    | tail j =>
      by_cases hlt : j.1 < t - 1
      · refine ⟨colorH, .tail ⟨j.1 + 1, by omega⟩, ?_⟩
        left; right
        exact ⟨⟨j.1, hlt⟩, rfl⟩
      · have hjval : j.1 = t - 1 := by omega
        have hj : j = ⟨t - 1, by omega⟩ := Fin.ext hjval
        refine ⟨colorF0, GadgetVertex.wNode ht, ?_⟩
        rw [hj]
        right; left; rfl

private noncomputable def gTopEdge {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) (i : Fin t) :
    (gadgetArena ht x y hx hy).Edge :=
  ⟨GadgetVertex.topNode ht i.1,
    colorP (x[i.1]'(hx.symm ▸ i.2)),
    GadgetVertex.topNode ht (i.1 + 1),
    Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))⟩

private noncomputable def gBotEdge {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) (i : Fin t) :
    (gadgetArena ht x y hx hy).Edge :=
  ⟨GadgetVertex.botNode ht i.1,
    colorP (y[i.1]'(hy.symm ▸ i.2)),
    GadgetVertex.botNode ht (i.1 + 1),
    Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))⟩

private noncomputable def gTailEdge {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) (j : Fin (t - 1)) :
    (gadgetArena ht x y hx hy).Edge :=
  ⟨.tail ⟨j.1, by omega⟩, colorH, .tail ⟨j.1 + 1, by omega⟩, Or.inl (Or.inr ⟨j, rfl⟩)⟩

private noncomputable def gLoopF0 {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) : (gadgetArena ht x y hx hy).Edge :=
  ⟨GadgetVertex.wNode ht, colorF0, GadgetVertex.wNode ht, Or.inr (Or.inl rfl)⟩

private noncomputable def gLoopF1 {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) : (gadgetArena ht x y hx hy).Edge :=
  ⟨GadgetVertex.wNode ht, colorF1, GadgetVertex.wNode ht, Or.inr (Or.inr rfl)⟩

private theorem gadget_edge_cases {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) (e : (gadgetArena ht x y hx hy).Edge) :
    (∃ i : Fin t, e = gTopEdge ht x y hx hy i) ∨
    (∃ i : Fin t, e = gBotEdge ht x y hx hy i) ∨
    (∃ j : Fin (t - 1), e = gTailEdge ht x y hx hy j) ∨
    e = gLoopF0 ht x y hx hy ∨ e = gLoopF1 ht x y hx hy := by
  rcases e with ⟨s, c, tgt, hmem⟩
  rcases hmem with ((⟨i, hi⟩ | ⟨i, hi⟩) | ⟨j, hj⟩) | (h0 | h1)
  · left; refine ⟨i, ?_⟩
    cases hi; rfl
  · right; left; refine ⟨i, ?_⟩
    cases hi; rfl
  · right; right; left; refine ⟨j, ?_⟩
    cases hj; rfl
  · right; right; right; left
    cases h0; rfl
  · right; right; right; right
    cases h1; rfl

private theorem gadget_edge_from_start {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) (e : (gadgetArena ht x y hx hy).Edge)
    (hs : e.source = .start) :
    e = gTopEdge ht x y hx hy ⟨0, ht⟩ ∨ e = gBotEdge ht x y hx hy ⟨0, ht⟩ := by
  rcases gadget_edge_cases ht x y hx hy e with
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
  · left
    have hi0 : i.1 = 0 := by
      change GadgetVertex.topNode ht i.1 = .start at hs
      unfold GadgetVertex.topNode at hs
      split_ifs at hs with h0 hlt
      · exact h0
      · cases hs
    have hi : i = ⟨0, ht⟩ := Fin.ext hi0
    subst hi; rfl
  · right
    have hi0 : i.1 = 0 := by
      change GadgetVertex.botNode ht i.1 = .start at hs
      unfold GadgetVertex.botNode at hs
      split_ifs at hs with h0 hlt
      · exact h0
      · cases hs
    have hi : i = ⟨0, ht⟩ := Fin.ext hi0
    subst hi; rfl
  · cases hs
  · cases hs
  · cases hs

private theorem gadget_edge_from_top {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) (e : (gadgetArena ht x y hx hy).Edge)
    (k : Fin (t - 1)) (hs : e.source = .top k) :
    e = gTopEdge ht x y hx hy ⟨k.1 + 1, by omega⟩ := by
  rcases gadget_edge_cases ht x y hx hy e with
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
  · have hi : i = ⟨k.1 + 1, by omega⟩ := by
      change GadgetVertex.topNode ht i.1 = .top k at hs
      have hlt : i.1 < t := i.2
      by_cases h0 : i.1 = 0
      · simp [GadgetVertex.topNode, h0] at hs
      · simp only [GadgetVertex.topNode, h0, hlt, ↓reduceDIte] at hs
        have hval := congrArg Fin.val (GadgetVertex.top.inj hs)
        dsimp only at hval
        exact Fin.ext (by dsimp only; omega)
    subst hi; rfl
  · change GadgetVertex.botNode ht i.1 = .top k at hs
    have hlt : i.1 < t := i.2
    by_cases h0 : i.1 = 0 <;> simp [GadgetVertex.botNode, h0, hlt] at hs
  · cases hs
  · cases hs
  · cases hs

private theorem gadget_edge_from_bot {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) (e : (gadgetArena ht x y hx hy).Edge)
    (k : Fin (t - 1)) (hs : e.source = .bot k) :
    e = gBotEdge ht x y hx hy ⟨k.1 + 1, by omega⟩ := by
  rcases gadget_edge_cases ht x y hx hy e with
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
  · change GadgetVertex.topNode ht i.1 = .bot k at hs
    have hlt : i.1 < t := i.2
    by_cases h0 : i.1 = 0 <;> simp [GadgetVertex.topNode, h0, hlt] at hs
  · have hi : i = ⟨k.1 + 1, by omega⟩ := by
      change GadgetVertex.botNode ht i.1 = .bot k at hs
      have hlt : i.1 < t := i.2
      by_cases h0 : i.1 = 0
      · simp [GadgetVertex.botNode, h0] at hs
      · simp only [GadgetVertex.botNode, h0, hlt, ↓reduceDIte] at hs
        have hval := congrArg Fin.val (GadgetVertex.bot.inj hs)
        dsimp only at hval
        exact Fin.ext (by dsimp only; omega)
    subst hi; rfl
  · cases hs
  · cases hs
  · cases hs

private theorem gadget_edge_from_tail_lt {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) (e : (gadgetArena ht x y hx hy).Edge)
    (j : Fin (t - 1)) (hs : e.source = .tail ⟨j.1, by omega⟩) :
    e = gTailEdge ht x y hx hy j := by
  rcases gadget_edge_cases ht x y hx hy e with
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j', rfl⟩ | rfl | rfl
  · exfalso
    change GadgetVertex.topNode ht i.1 = .tail ⟨j.1, by omega⟩ at hs
    have hlt : i.1 < t := i.2
    by_cases h0 : i.1 = 0 <;> simp [GadgetVertex.topNode, h0, hlt] at hs
  · exfalso
    change GadgetVertex.botNode ht i.1 = .tail ⟨j.1, by omega⟩ at hs
    have hlt : i.1 < t := i.2
    by_cases h0 : i.1 = 0 <;> simp [GadgetVertex.botNode, h0, hlt] at hs
  · have hval := congrArg Fin.val (GadgetVertex.tail.inj hs)
    dsimp only at hval
    have hj : j' = j := Fin.ext hval
    subst hj; rfl
  · exfalso
    have hval := congrArg Fin.val (GadgetVertex.tail.inj hs)
    dsimp only at hval
    omega
  · exfalso
    have hval := congrArg Fin.val (GadgetVertex.tail.inj hs)
    dsimp only at hval
    omega

private theorem gadget_edge_from_wNode {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) (e : (gadgetArena ht x y hx hy).Edge)
    (hs : e.source = GadgetVertex.wNode ht) :
    e = gLoopF0 ht x y hx hy ∨ e = gLoopF1 ht x y hx hy := by
  rcases gadget_edge_cases ht x y hx hy e with
    ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
  · exact absurd hs (GadgetVertex.topNode_ne_wNode ht i.1 i.2)
  · exact absurd hs (GadgetVertex.botNode_ne_wNode ht i.1 i.2)
  · exfalso
    have hval := congrArg Fin.val (GadgetVertex.tail.inj hs)
    dsimp only at hval
    omega
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem gadget_build_valid_chain {t : ℕ} {A : Arena fiveColorSet (GadgetVertex t)}
    (m : ℕ) (node : ℕ → GadgetVertex t)
    (edge : Fin m → A.Edge)
    (hsrc : ∀ i : Fin m, (edge i).source = node i.1)
    (htgt : ∀ i : Fin m, (edge i).target = node (i.1 + 1)) :
    IsValidEdgeList (node 0) (List.ofFn edge) ∧
      listTarget (node 0) (List.ofFn edge) = node m := by
  suffices ∀ (k : ℕ) (hk : k ≤ m),
      IsValidEdgeList (node (m - k))
        (List.ofFn fun i : Fin k ↦ edge ⟨m - k + i.1, by omega⟩) ∧
      listTarget (node (m - k))
        (List.ofFn fun i : Fin k ↦ edge ⟨m - k + i.1, by omega⟩) = node m by
    have h := this m le_rfl
    have hlist : (List.ofFn fun i : Fin m ↦ edge ⟨m - m + i.1, by omega⟩) = List.ofFn edge := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_ofFn]
      congr 1
      exact Fin.ext (by simp)
    rw [hlist, Nat.sub_self] at h
    exact h
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.sub_zero, List.ofFn_zero, isValidEdgeList_nil, listTarget_nil, and_self]
  | succ k ih =>
    intro hk
    have hprev := ih (Nat.le_of_succ_le hk)
    rw [List.ofFn_succ, isValidEdgeList_cons_iff, listTarget_cons]
    simp only [Fin.val_zero]
    have hhead_src : (edge ⟨m - (k + 1) + 0, by omega⟩).source = node (m - (k + 1)) := by
      simpa using hsrc ⟨m - (k + 1) + 0, by omega⟩
    have hhead_tgt : (edge ⟨m - (k + 1) + 0, by omega⟩).target = node (m - k) := by
      have h1 := htgt ⟨m - (k + 1) + 0, by omega⟩
      have hidx : m - (k + 1) + 0 + 1 = m - k := by omega
      simpa [hidx] using h1
    have htail_eq :
        (List.ofFn fun i : Fin k ↦ edge ⟨m - (k + 1) + i.succ.1, by omega⟩) =
        (List.ofFn fun i : Fin k ↦ edge ⟨m - k + i.1, by omega⟩) := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_ofFn]
      congr 1
      exact Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [hhead_tgt, htail_eq]
    exact ⟨⟨hhead_src, hprev.1⟩, hprev.2⟩

private def tailNode {t : ℕ} (ht : 1 ≤ t) (j : ℕ) : GadgetVertex t :=
  if hj : j < t then .tail ⟨j, hj⟩ else GadgetVertex.wNode ht

private theorem tailNode_of_lt {t : ℕ} (ht : 1 ≤ t) {j : ℕ} (hj : j < t) :
    tailNode ht j = .tail ⟨j, hj⟩ := by
  simp [tailNode, hj]

private noncomputable def gadgetPathX {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) : FinPath (gadgetArena ht x y hx hy) :=
  let topList := List.ofFn (gTopEdge ht x y hx hy)
  let tailList := List.ofFn (gTailEdge ht x y hx hy)
  have htop := gadget_build_valid_chain t (GadgetVertex.topNode ht)
    (gTopEdge ht x y hx hy) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have htail := gadget_build_valid_chain (t - 1) (tailNode ht)
    (gTailEdge ht x y hx hy)
    (fun j ↦ (tailNode_of_lt ht (by omega)).symm)
    (fun j ↦ (tailNode_of_lt ht (by omega)).symm)
  { start := .start
    edges := topList ++ tailList
    valid := by
      rw [isValidEdgeList_append]
      have h1 : IsValidEdgeList (A := gadgetArena ht x y hx hy) .start topList := by
        simpa [GadgetVertex.topNode_zero] using htop.1
      have h2 : listTarget (A := gadgetArena ht x y hx hy) .start topList =
          tailNode ht 0 := by
        rw [tailNode_of_lt ht ht]
        have := htop.2
        simpa [GadgetVertex.topNode_zero, GadgetVertex.topNode_end, GadgetVertex.vNode] using this
      refine ⟨h1, ?_⟩
      rw [h2]
      exact htail.1 }

private noncomputable def gadgetPathY {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) : FinPath (gadgetArena ht x y hx hy) :=
  let botList := List.ofFn (gBotEdge ht x y hx hy)
  let tailList := List.ofFn (gTailEdge ht x y hx hy)
  have hbot := gadget_build_valid_chain t (GadgetVertex.botNode ht)
    (gBotEdge ht x y hx hy) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have htail := gadget_build_valid_chain (t - 1) (tailNode ht)
    (gTailEdge ht x y hx hy)
    (fun j ↦ (tailNode_of_lt ht (by omega)).symm)
    (fun j ↦ (tailNode_of_lt ht (by omega)).symm)
  { start := .start
    edges := botList ++ tailList
    valid := by
      rw [isValidEdgeList_append]
      have h1 : IsValidEdgeList (A := gadgetArena ht x y hx hy) .start botList := by
        simpa [GadgetVertex.botNode_zero] using hbot.1
      have h2 : listTarget (A := gadgetArena ht x y hx hy) .start botList =
          tailNode ht 0 := by
        rw [tailNode_of_lt ht ht]
        have := hbot.2
        simpa [GadgetVertex.botNode_zero, GadgetVertex.botNode_end, GadgetVertex.vNode] using this
      refine ⟨h1, ?_⟩
      rw [h2]
      exact htail.1 }

private theorem gadgetPathX_target {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) :
    (gadgetPathX ht x y hx hy).target = GadgetVertex.wNode ht := by
  have htop := gadget_build_valid_chain t (GadgetVertex.topNode ht)
    (gTopEdge ht x y hx hy) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have htail := gadget_build_valid_chain (t - 1) (tailNode ht)
    (gTailEdge ht x y hx hy)
    (fun j ↦ (tailNode_of_lt ht (by omega)).symm)
    (fun j ↦ (tailNode_of_lt ht (by omega)).symm)
  rw [FinPath.target_eq]
  change listTarget .start (List.ofFn (gTopEdge ht x y hx hy) ++
    List.ofFn (gTailEdge ht x y hx hy)) = GadgetVertex.wNode ht
  rw [listTarget_append]
  have h1 : listTarget .start (List.ofFn (gTopEdge ht x y hx hy)) = tailNode ht 0 := by
    rw [tailNode_of_lt ht ht]
    simpa [GadgetVertex.topNode_zero, GadgetVertex.topNode_end, GadgetVertex.vNode] using htop.2
  rw [h1, htail.2, tailNode_of_lt ht (by omega)]
  rfl

private theorem gadgetPathY_target {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) :
    (gadgetPathY ht x y hx hy).target = GadgetVertex.wNode ht := by
  have hbot := gadget_build_valid_chain t (GadgetVertex.botNode ht)
    (gBotEdge ht x y hx hy) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have htail := gadget_build_valid_chain (t - 1) (tailNode ht)
    (gTailEdge ht x y hx hy)
    (fun j ↦ (tailNode_of_lt ht (by omega)).symm)
    (fun j ↦ (tailNode_of_lt ht (by omega)).symm)
  rw [FinPath.target_eq]
  change listTarget .start (List.ofFn (gBotEdge ht x y hx hy) ++
    List.ofFn (gTailEdge ht x y hx hy)) = GadgetVertex.wNode ht
  rw [listTarget_append]
  have h1 : listTarget .start (List.ofFn (gBotEdge ht x y hx hy)) = tailNode ht 0 := by
    rw [tailNode_of_lt ht ht]
    simpa [GadgetVertex.botNode_zero, GadgetVertex.botNode_end, GadgetVertex.vNode] using hbot.2
  rw [h1, htail.2, tailNode_of_lt ht (by omega)]
  rfl

private theorem gadgetPathX_colors {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) :
    (gadgetPathX ht x y hx hy).colors = x.map colorP ++ List.replicate (t - 1) colorH := by
  rw [FinPath.colors_eq]
  change (List.ofFn (gTopEdge ht x y hx hy) ++ List.ofFn (gTailEdge ht x y hx hy)).map
    Arena.Edge.color = x.map colorP ++ List.replicate (t - 1) colorH
  rw [List.map_append]
  congr 1
  · refine List.ext_getElem (by simp [hx]) fun i hi₁ hi₂ ↦ ?_
    simp [gTopEdge]
  · refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp [gTailEdge]

private theorem gadgetPathY_colors {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) :
    (gadgetPathY ht x y hx hy).colors = y.map colorP ++ List.replicate (t - 1) colorH := by
  rw [FinPath.colors_eq]
  change (List.ofFn (gBotEdge ht x y hx hy) ++ List.ofFn (gTailEdge ht x y hx hy)).map
    Arena.Edge.color = y.map colorP ++ List.replicate (t - 1) colorH
  rw [List.map_append]
  congr 1
  · refine List.ext_getElem (by simp [hy]) fun i hi₁ hi₂ ↦ ?_
    simp [gBotEdge]
  · refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp [gTailEdge]

private theorem gadgetPathX_antPos {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) :
    antPos ((gadgetPathX ht x y hx hy).colors.map Subtype.val) =
      ⟨1, xorPrefix seqI₀ seqI₁ x⟩ := by
  rw [gadgetPathX_colors, List.map_append, List.map_map, List.map_replicate]
  have h1 : (List.map (Subtype.val ∘ colorP) x) = x.map (stepFun seqI₀ seqI₁) := rfl
  have h2 : (colorH.val : MonotoneMap) = dropFun := rfl
  rw [h1, h2, antPos_append, antPos_map_stepFun, hx]
  have hsum : 1 + (t - 1) = t := by omega
  simpa [hsum] using foldl_dropFun_replicate (t - 1) 1 le_rfl (xorPrefix seqI₀ seqI₁ x)

private theorem gadgetPathY_antPos {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) :
    antPos ((gadgetPathY ht x y hx hy).colors.map Subtype.val) =
      ⟨1, xorPrefix seqI₀ seqI₁ y⟩ := by
  rw [gadgetPathY_colors, List.map_append, List.map_map, List.map_replicate]
  have h1 : (List.map (Subtype.val ∘ colorP) y) = y.map (stepFun seqI₀ seqI₁) := rfl
  have h2 : (colorH.val : MonotoneMap) = dropFun := rfl
  rw [h1, h2, antPos_append, antPos_map_stepFun, hy]
  have hsum : 1 + (t - 1) = t := by omega
  simpa [hsum] using foldl_dropFun_replicate (t - 1) 1 le_rfl (xorPrefix seqI₀ seqI₁ y)

private theorem gadgetPathX_consistent {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) (S : Strategy (gadgetArena ht x y hx hy)) :
    S.IsConsistentFin (gadgetPathX ht x y hx hy) := by
  rw [Strategy.isConsistentFin_iff]
  intro i hi hp
  exfalso
  have hsrc : ((gadgetPathX ht x y hx hy).edges[i]'hi).source =
      ((gadgetPathX ht x y hx hy).take i).target :=
    FinPath.target_take_eq_source _ hi
  have hprot : ((gadgetPathX ht x y hx hy).take i).target = GadgetVertex.wNode ht := hp
  rw [hprot] at hsrc
  have hlen : (gadgetPathX ht x y hx hy).edges.length = t + (t - 1) := by
    change (List.ofFn (gTopEdge ht x y hx hy) ++ List.ofFn (gTailEdge ht x y hx hy)).length = _
    simp
  have hi' :
      i < (List.ofFn (gTopEdge ht x y hx hy) ++ List.ofFn (gTailEdge ht x y hx hy)).length := hi
  by_cases hlt : i < t
  · have hlt' : i < (List.ofFn (gTopEdge ht x y hx hy)).length := by simpa using hlt
    have hedge : (gadgetPathX ht x y hx hy).edges[i]'hi = gTopEdge ht x y hx hy ⟨i, hlt⟩ := by
      change (List.ofFn (gTopEdge ht x y hx hy) ++ List.ofFn (gTailEdge ht x y hx hy))[i]'hi' = _
      rw [List.getElem_append_left hlt']
      simp
    rw [hedge] at hsrc
    exact GadgetVertex.topNode_ne_wNode ht i hlt hsrc
  · have hj : i - t < t - 1 := by omega
    have hle' : (List.ofFn (gTopEdge ht x y hx hy)).length ≤ i := by
      simpa using Nat.le_of_not_lt hlt
    have hedge : (gadgetPathX ht x y hx hy).edges[i]'hi =
        gTailEdge ht x y hx hy ⟨i - t, hj⟩ := by
      change (List.ofFn (gTopEdge ht x y hx hy) ++ List.ofFn (gTailEdge ht x y hx hy))[i]'hi' = _
      rw [List.getElem_append_right hle']
      simp
    rw [hedge] at hsrc
    have hval := congrArg Fin.val (GadgetVertex.tail.inj hsrc)
    dsimp only at hval
    omega

private theorem gadgetPathY_consistent {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) (S : Strategy (gadgetArena ht x y hx hy)) :
    S.IsConsistentFin (gadgetPathY ht x y hx hy) := by
  rw [Strategy.isConsistentFin_iff]
  intro i hi hp
  exfalso
  have hsrc : ((gadgetPathY ht x y hx hy).edges[i]'hi).source =
      ((gadgetPathY ht x y hx hy).take i).target :=
    FinPath.target_take_eq_source _ hi
  have hprot : ((gadgetPathY ht x y hx hy).take i).target = GadgetVertex.wNode ht := hp
  rw [hprot] at hsrc
  have hlen : (gadgetPathY ht x y hx hy).edges.length = t + (t - 1) := by
    change (List.ofFn (gBotEdge ht x y hx hy) ++ List.ofFn (gTailEdge ht x y hx hy)).length = _
    simp
  have hi' :
      i < (List.ofFn (gBotEdge ht x y hx hy) ++ List.ofFn (gTailEdge ht x y hx hy)).length := hi
  by_cases hlt : i < t
  · have hlt' : i < (List.ofFn (gBotEdge ht x y hx hy)).length := by simpa using hlt
    have hedge : (gadgetPathY ht x y hx hy).edges[i]'hi = gBotEdge ht x y hx hy ⟨i, hlt⟩ := by
      change (List.ofFn (gBotEdge ht x y hx hy) ++ List.ofFn (gTailEdge ht x y hx hy))[i]'hi' = _
      rw [List.getElem_append_left hlt']
      simp
    rw [hedge] at hsrc
    exact GadgetVertex.botNode_ne_wNode ht i hlt hsrc
  · have hj : i - t < t - 1 := by omega
    have hle' : (List.ofFn (gBotEdge ht x y hx hy)).length ≤ i := by
      simpa using Nat.le_of_not_lt hlt
    have hedge : (gadgetPathY ht x y hx hy).edges[i]'hi =
        gTailEdge ht x y hx hy ⟨i - t, hj⟩ := by
      change (List.ofFn (gBotEdge ht x y hx hy) ++ List.ofFn (gTailEdge ht x y hx hy))[i]'hi' = _
      rw [List.getElem_append_right hle']
      simp
    rw [hedge] at hsrc
    have hval := congrArg Fin.val (GadgetVertex.tail.inj hsrc)
    dsimp only at hval
    omega

/-- Any infinite play in `gadgetArena` starting at `u = start` follows either `gadgetPathX` or
`gadgetPathY` for its first `2 * t - 1` steps (`main.tex:669`). -/
private theorem gadget_infPath_prefix_eq {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) (P : InfPath (gadgetArena ht x y hx hy))
    (hsrc : P.source = .start) :
    P.take (t + (t - 1)) = gadgetPathX ht x y hx hy ∨
      P.take (t + (t - 1)) = gadgetPathY ht x y hx hy := by
  have h0_src : (P.edges 0).source = .start := (InfPath.source_eq P).symm.trans hsrc
  have htail_trace : (P.take t).target = GadgetVertex.vNode ht →
      ∀ j : ℕ, (hj : j < t - 1) →
        P.edges (t + j) = gTailEdge ht x y hx hy ⟨j, hj⟩ := by
    intro hv j
    induction j with
    | zero =>
      intro hj
      have hs : (P.edges t).source = .tail ⟨0, ht⟩ := (P.target_take t).symm.trans hv
      exact gadget_edge_from_tail_lt ht x y hx hy (P.edges t) ⟨0, hj⟩ hs
    | succ j ih =>
      intro hj
      have hprev := ih (Nat.lt_of_succ_lt hj)
      have hs : (P.edges (t + (j + 1))).source = .tail ⟨j + 1, by omega⟩ := by
        rw [show t + (j + 1) = (t + j) + 1 by omega, ← P.valid (t + j), hprev]
        rfl
      exact gadget_edge_from_tail_lt ht x y hx hy (P.edges (t + (j + 1))) ⟨j + 1, hj⟩ hs
  rcases gadget_edge_from_start ht x y hx hy (P.edges 0) h0_src with htop0 | hbot0
  · left
    have htop_trace : ∀ i : ℕ, (hi : i < t) →
        P.edges i = gTopEdge ht x y hx hy ⟨i, hi⟩ := by
      intro i
      induction i with
      | zero => intro _; exact htop0
      | succ i ih =>
        intro hi
        have hprev := ih (Nat.lt_of_succ_lt hi)
        have hs : (P.edges (i + 1)).source = .top ⟨i, by omega⟩ := by
          rw [← P.valid i, hprev]
          change GadgetVertex.topNode ht (i + 1) = .top ⟨i, by omega⟩
          simp [GadgetVertex.topNode, hi]
        exact gadget_edge_from_top ht x y hx hy (P.edges (i + 1)) ⟨i, by omega⟩ hs
    have hv : (P.take t).target = GadgetVertex.vNode ht := by
      have ht_eq : (P.take t).edges = List.ofFn (gTopEdge ht x y hx hy) := by
        rw [InfPath.edges_take]
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
        simp only [List.getElem_ofFn]
        exact htop_trace i (by simpa using hi₁)
      have htop_c := gadget_build_valid_chain t (GadgetVertex.topNode ht)
        (gTopEdge ht x y hx hy) (fun _ ↦ rfl) (fun _ ↦ rfl)
      rw [FinPath.target_eq, InfPath.start_take, hsrc, ht_eq]
      simpa [GadgetVertex.topNode_zero, GadgetVertex.topNode_end] using htop_c.2
    refine FinPath.ext (by simp [hsrc, gadgetPathX]) ?_
    rw [InfPath.edges_take]
    change List.ofFn (fun i : Fin (t + (t - 1)) ↦ P.edges i.1) =
      List.ofFn (gTopEdge ht x y hx hy) ++ List.ofFn (gTailEdge ht x y hx hy)
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_ofFn]
    by_cases hlt : i < t
    · rw [List.getElem_append_left (by simpa using hlt)]
      simp only [List.getElem_ofFn]
      exact htop_trace i hlt
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hlt)]
      simp only [List.length_ofFn, List.getElem_ofFn]
      have hj : i - t < t - 1 := by simp at hi₁; omega
      have hidx : t + (i - t) = i := by omega
      simpa [hidx] using htail_trace hv (i - t) hj
  · right
    have hbot_trace : ∀ i : ℕ, (hi : i < t) →
        P.edges i = gBotEdge ht x y hx hy ⟨i, hi⟩ := by
      intro i
      induction i with
      | zero => intro _; exact hbot0
      | succ i ih =>
        intro hi
        have hprev := ih (Nat.lt_of_succ_lt hi)
        have hs : (P.edges (i + 1)).source = .bot ⟨i, by omega⟩ := by
          rw [← P.valid i, hprev]
          change GadgetVertex.botNode ht (i + 1) = .bot ⟨i, by omega⟩
          simp [GadgetVertex.botNode, hi]
        exact gadget_edge_from_bot ht x y hx hy (P.edges (i + 1)) ⟨i, by omega⟩ hs
    have hv : (P.take t).target = GadgetVertex.vNode ht := by
      have ht_eq : (P.take t).edges = List.ofFn (gBotEdge ht x y hx hy) := by
        rw [InfPath.edges_take]
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
        simp only [List.getElem_ofFn]
        exact hbot_trace i (by simpa using hi₁)
      have hbot_c := gadget_build_valid_chain t (GadgetVertex.botNode ht)
        (gBotEdge ht x y hx hy) (fun _ ↦ rfl) (fun _ ↦ rfl)
      rw [FinPath.target_eq, InfPath.start_take, hsrc, ht_eq]
      simpa [GadgetVertex.botNode_zero, GadgetVertex.botNode_end] using hbot_c.2
    refine FinPath.ext (by simp [hsrc, gadgetPathY]) ?_
    rw [InfPath.edges_take]
    change List.ofFn (fun i : Fin (t + (t - 1)) ↦ P.edges i.1) =
      List.ofFn (gBotEdge ht x y hx hy) ++ List.ofFn (gTailEdge ht x y hx hy)
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_ofFn]
    by_cases hlt : i < t
    · rw [List.getElem_append_left (by simpa using hlt)]
      simp only [List.getElem_ofFn]
      exact hbot_trace i hlt
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hlt)]
      simp only [List.length_ofFn, List.getElem_ofFn]
      have hj : i - t < t - 1 := by simp at hi₁; omega
      have hidx : t + (i - t) = i := by omega
      simpa [hidx] using htail_trace hv (i - t) hj

/-- Protagonist has a winning strategy from `u = start` in `gadgetArena` w.r.t.
`RL ∩ fiveColorSet^ω` (`main.tex:669`). -/
theorem exists_winning_gadgetArena {t : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) :
    ∃ S : Strategy (gadgetArena ht x y hx hy),
      S.IsWinningFrom (restrictCondition ropeLadder fiveColorSet) .start := by
  let S : Strategy (gadgetArena ht x y hx hy) :=
    { move := fun p _ ↦
        if (antPos (p.colors.map Subtype.val)).side then
          gLoopF1 ht x y hx hy
        else
          gLoopF0 ht x y hx hy
      source_move := fun p hp ↦ by
        have htgt : p.target = GadgetVertex.wNode ht := hp
        rw [htgt]
        split_ifs <;> rfl }
  refine ⟨S, ?_⟩
  rw [Strategy.isWinningFrom_iff]
  intro P hsrc hcons
  rw [Strategy.isConsistentInf_iff] at hcons
  rw [mem_comapCondition, mem_ropeLadder_iff_layer_bdd]
  let L := t + (t - 1)
  have hprefix := gadget_infPath_prefix_eq ht x y hx hy P hsrc
  have hbase : (P.take L).target = GadgetVertex.wNode ht ∧
      ∃ b : Bool, antPos ((P.take L).colors.map Subtype.val) = ⟨1, b⟩ := by
    rcases hprefix with hX | hY
    · rw [hX]
      exact ⟨gadgetPathX_target ht x y hx hy, xorPrefix seqI₀ seqI₁ x,
        gadgetPathX_antPos ht x y hx hy⟩
    · rw [hY]
      exact ⟨gadgetPathY_target ht x y hx hy, xorPrefix seqI₀ seqI₁ y,
        gadgetPathY_antPos ht x y hx hy⟩
  obtain ⟨hb_tgt, b, hb_ant⟩ := hbase
  have hstay : ∀ m : ℕ, (P.take (L + m)).target = GadgetVertex.wNode ht ∧
      antPos ((P.take (L + m)).colors.map Subtype.val) = ⟨1, b⟩ := by
    intro m
    induction m with
    | zero => simpa using And.intro hb_tgt hb_ant
    | succ m ih =>
      have hprot : (P.take (L + m)).target ∈ (gadgetArena ht x y hx hy).protagonist := ih.1
      have hstep := hcons (L + m) hprot
      rw [show L + (m + 1) = (L + m) + 1 by omega, InfPath.take_succ, FinPath.target_snoc,
        FinPath.colors_snoc, List.map_append, List.map_singleton, antPos_snoc, hstep]
      simp only [S, ih.2]
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, trapFun_layer_one_self false⟩
      | true =>
        simp only [↓reduceIte]
        exact ⟨rfl, trapFun_layer_one_self true⟩
  let N := max 1 ((Finset.range L).sup fun n ↦ (antPos ((P.take n).colors.map Subtype.val)).layer)
  refine ⟨N, fun n ↦ ?_⟩
  have hcol_take : (P.colors.map Subtype.val).take n = (P.take n).colors.map Subtype.val := by
    rw [InfPath.colors_take_eq_ωTake]
    have h : ∀ k (s : Cslib.ωSequence fiveColorSet),
        (s.map Subtype.val).take k = (s.take k).map Subtype.val := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro s
        exact congrArg (List.cons (s 0).val) (ih s.tail)
    exact h n P.colors
  rw [hcol_take]
  by_cases hlt : n < L
  · exact le_trans (Finset.le_sup (f := fun m ↦ (antPos ((P.take m).colors.map Subtype.val)).layer)
      (Finset.mem_range.mpr hlt)) (le_max_right _ _)
  · have hge : L ≤ n := Nat.le_of_not_lt hlt
    have heq : n = L + (n - L) := by omega
    rw [heq, (hstay (n - L)).2]
    exact le_max_left 1 _

/-- No Protagonist strategy with at most `Q` states of chromatic memory wins from `u = start`
in `gadgetArena` whenever `x` and `y` are `Q`-indistinguishable and have unequal XORs
(`main.tex:671-685`). -/
theorem not_exists_chromatic_winning_gadgetArena {t Q k : ℕ} (ht : 1 ≤ t) (x y : List Bool)
    (hx : x.length = t) (hy : y.length = t) (hk : k ≤ Q)
    (hind : Indistinguishable Q x y) (hxor : xorPrefix seqI₀ seqI₁ x ≠ xorPrefix seqI₀ seqI₁ y) :
    ¬ ∃ S : Strategy (gadgetArena ht x y hx hy),
        S.HasChromaticMemory k ∧
          S.IsWinningFrom (restrictCondition ropeLadder fiveColorSet) .start := by
  rintro ⟨S, hmem, hwin⟩
  rw [Strategy.hasChromaticMemory_iff] at hmem
  rcases hmem with ⟨M, hFin, 𝓜, hcard, hchr, hbuilt⟩
  rw [Strategy.isBuiltOn_iff] at hbuilt
  rw [Strategy.isWinningFrom_iff] at hwin
  obtain ⟨σ, hσ_start, hσ_tr⟩ := (MemoryStructure.isChromatic_iff_exists_colorDA 𝓜).mp hchr
  let σBin : Cslib.Automata.DA M Bool :=
    { tr := fun m b ↦ σ.tr m (colorP b)
      start := σ.start }
  have hσ_map : ∀ (m : M) (bs : List Bool), σ.mtr m (bs.map colorP) = σBin.mtr m bs := by
    intro m bs
    induction bs generalizing m with
    | nil => rfl
    | cons b bs ih => exact ih (σ.tr m (colorP b))
  have hind_xy : σBin.mtr σBin.start x = σBin.mtr σBin.start y :=
    hind.mtr_eq σBin (hcard.le.trans hk)
  -- `𝓜` reaches the same memory state after `gadgetPathX` and `gadgetPathY`.
  have hstate_eq : 𝓜.stateAfter (gadgetPathX ht x y hx hy) =
      𝓜.stateAfter (gadgetPathY ht x y hx hy) := by
    rw [MemoryStructure.stateAfter_eq_colorDA 𝓜 σ hσ_start hσ_tr,
      MemoryStructure.stateAfter_eq_colorDA 𝓜 σ hσ_start hσ_tr,
      gadgetPathX_colors, gadgetPathY_colors,
      Cslib.FLTS.mtr_append_eq, Cslib.FLTS.mtr_append_eq,
      hσ_map, hσ_map]
    change σ.mtr (σBin.mtr σBin.start x) (List.replicate (t - 1) colorH) =
      σ.mtr (σBin.mtr σBin.start y) (List.replicate (t - 1) colorH)
    rw [hind_xy]
  have hX_prot : (gadgetPathX ht x y hx hy).target ∈ (gadgetArena ht x y hx hy).protagonist :=
    gadgetPathX_target ht x y hx hy
  have hY_prot : (gadgetPathY ht x y hx hy).target ∈ (gadgetArena ht x y hx hy).protagonist :=
    gadgetPathY_target ht x y hx hy
  have hmove_eq : S.move (gadgetPathX ht x y hx hy) hX_prot =
      S.move (gadgetPathY ht x y hx hy) hY_prot :=
    hbuilt _ _ hX_prot hY_prot (hX_prot.trans hY_prot.symm) hstate_eq
  have hmove_src : (S.move (gadgetPathX ht x y hx hy) hX_prot).source = GadgetVertex.wNode ht :=
    (S.source_move _ hX_prot).trans hX_prot
  -- Common refutation helper: once `S` plays `loopF_b` on a path `q` reaching `(1, !b)`, the
  -- ant climbs to layer `2` and then diverges to infinity (`main.tex:684`).
  have hrefute : ∀ (b : Bool) (q : FinPath (gadgetArena ht x y hx hy))
      (hq_start : q.start = .start) (hq_prot : q.target ∈ (gadgetArena ht x y hx hy).protagonist)
      (hq_cons : S.IsConsistentFin q),
      antPos (q.colors.map Subtype.val) = ⟨1, !b⟩ →
      S.move q hq_prot = (if b then gLoopF1 ht x y hx hy else gLoopF0 ht x y hx hy) →
      False := by
    intro b q hq_start hq_prot hq_cons hq_ant hq_move
    obtain ⟨P, hPtake, hPcons⟩ := S.exists_infPath_consistent_extending q hq_cons
    have hPsrc : P.source = .start :=
      (InfPath.start_take P q.length).symm.trans ((congrArg FinPath.start hPtake).trans hq_start)
    have hPwin := hwin P hPsrc hPcons
    rw [Strategy.isConsistentInf_iff] at hPcons
    rw [mem_comapCondition, mem_ropeLadder_iff_layer_bdd] at hPwin
    obtain ⟨N, hN⟩ := hPwin
    have hcol_take : ∀ n,
        (P.colors.map Subtype.val).take n = (P.take n).colors.map Subtype.val := by
      intro n
      rw [InfPath.colors_take_eq_ωTake]
      have h : ∀ m (s : Cslib.ωSequence fiveColorSet),
          (s.map Subtype.val).take m = (s.take m).map Subtype.val := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro s
          exact congrArg (List.cons (s 0).val) (ih s.tail)
      exact h n P.colors
    have hw_stay : ∀ m : ℕ, (P.take (q.length + m)).target = GadgetVertex.wNode ht := by
      intro m
      induction m with
      | zero =>
        have hq_w : q.target = GadgetVertex.wNode ht := hq_prot
        simpa [hPtake] using hq_w
      | succ m ih =>
        rw [show q.length + (m + 1) = (q.length + m) + 1 by omega, InfPath.take_succ,
          FinPath.target_snoc]
        have hsrc_e : (P.edges (q.length + m)).source = GadgetVertex.wNode ht :=
          (P.target_take (q.length + m)).symm.trans ih
        rcases gadget_edge_from_wNode ht x y hx hy (P.edges (q.length + m)) hsrc_e with h0 | h1
        · rw [h0]; rfl
        · rw [h1]; rfl
    have hclimb : ∀ m : ℕ,
        2 + m ≤ (antPos ((P.take (q.length + 1 + m)).colors.map Subtype.val)).layer := by
      intro m
      induction m with
      | zero =>
        rw [Nat.add_zero, InfPath.take_succ, FinPath.colors_snoc, List.map_append,
          List.map_singleton, antPos_snoc, hPtake]
        have hprot0 : (P.take q.length).target ∈ (gadgetArena ht x y hx hy).protagonist := by
          rw [hPtake]; exact hq_prot
        have hedge0 : P.edges q.length = S.move q hq_prot :=
          (hPcons q.length hprot0).trans (S.move_congr hPtake hprot0 hq_prot)
        rw [hedge0, hq_move, hq_ant]
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          change 2 ≤ (trapFun false ⟨1, true⟩).layer
          rw [show (⟨1, true⟩ : Omega) = ⟨1, !false⟩ from rfl, trapFun_layer_one_not false]
        | true =>
          simp only [↓reduceIte]
          change 2 ≤ (trapFun true ⟨1, false⟩).layer
          rw [show (⟨1, false⟩ : Omega) = ⟨1, !true⟩ from rfl, trapFun_layer_one_not true]
      | succ m ih =>
        rw [show q.length + 1 + (m + 1) = (q.length + 1 + m) + 1 by omega, InfPath.take_succ,
          FinPath.colors_snoc, List.map_append, List.map_singleton, antPos_snoc]
        have hsrc_e : (P.edges (q.length + 1 + m)).source = GadgetVertex.wNode ht := by
          rw [show q.length + 1 + m = q.length + (1 + m) by omega]
          exact (P.target_take _).symm.trans (hw_stay (1 + m))
        have hge2 : 2 ≤ (antPos ((P.take (q.length + 1 + m)).colors.map Subtype.val)).layer :=
          le_trans (Nat.le_add_right 2 m) ih
        rcases gadget_edge_from_wNode ht x y hx hy (P.edges (q.length + 1 + m)) hsrc_e with h0 | h1
        · rw [h0]
          change 2 + (m + 1) ≤ (trapFun false _).layer
          rw [trapFun_of_two_le false hge2]
          dsimp only
          omega
        · rw [h1]
          change 2 + (m + 1) ≤ (trapFun true _).layer
          rw [trapFun_of_two_le true hge2]
          dsimp only
          omega
    have h1 := hN (q.length + 1 + N)
    rw [hcol_take] at h1
    have h2 := hclimb N
    omega
  -- Dispatch on `S`'s choice at `w` (`loopF0` vs `loopF1`) and pick the losing branch.
  rcases gadget_edge_from_wNode ht x y hx hy
      (S.move (gadgetPathX ht x y hx hy) hX_prot) hmove_src with
    hF0 | hF1
  · cases hbx : xorPrefix seqI₀ seqI₁ x with
    | true =>
      exact hrefute false (gadgetPathX ht x y hx hy) rfl hX_prot
        (gadgetPathX_consistent ht x y hx hy S)
        (by rw [gadgetPathX_antPos, hbx]; rfl) (by simpa using hF0)
    | false =>
      have hby : xorPrefix seqI₀ seqI₁ y = true := by
        cases hyb : xorPrefix seqI₀ seqI₁ y
        · exact absurd (hbx.trans hyb.symm) hxor
        · rfl
      exact hrefute false (gadgetPathY ht x y hx hy) rfl hY_prot
        (gadgetPathY_consistent ht x y hx hy S)
        (by rw [gadgetPathY_antPos, hby]; rfl) (by simpa using hmove_eq.symm.trans hF0)
  · cases hbx : xorPrefix seqI₀ seqI₁ x with
    | false =>
      exact hrefute true (gadgetPathX ht x y hx hy) rfl hX_prot
        (gadgetPathX_consistent ht x y hx hy S)
        (by rw [gadgetPathX_antPos, hbx]; rfl) (by simpa using hF1)
    | true =>
      have hby : xorPrefix seqI₀ seqI₁ y = false := by
        cases hyb : xorPrefix seqI₀ seqI₁ y
        · rfl
        · exact absurd (hbx.trans hyb.symm) hxor
      exact hrefute true (gadgetPathY ht x y hx hy) rfl hY_prot
        (gadgetPathY_consistent ht x y hx hy S)
        (by rw [gadgetPathY_antPos, hby]; rfl) (by simpa using hmove_eq.symm.trans hF1)

end GadgetArena

/-! ### Proposition 2 and Theorem 1 (`main.tex:156-162, 531-533`) -/

/-- The Rope Ladder condition restricted to `fiveColorSet` has infinite chromatic memory
complexity (`main.tex:531-533`). -/
theorem chrMem_fiveColorSet_eq_top :
    chrMem (restrictCondition ropeLadder fiveColorSet) = ⊤ := by
  refine chrMem_eq_top_of_forall_not_bound fun Q hbound ↦ ?_
  rw [hasChromaticMemoryBound_iff] at hbound
  obtain ⟨t, x, y, hx, hy, hind, hxor⟩ := seqI_spec Q
  have ht : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    have hx0 : x = [] := List.eq_nil_of_length_eq_zero (hx.trans ht0)
    have hy0 : y = [] := List.eq_nil_of_length_eq_zero (hy.trans ht0)
    rw [hx0, hy0] at hxor
    exact hxor rfl
  obtain ⟨S, hmem, hopt⟩ := hbound.2 (GadgetVertex t) (gadgetArena ht x y hx hy)
  rw [Strategy.isOptimal_iff] at hopt
  exact not_exists_chromatic_winning_gadgetArena ht x y hx hy le_rfl hind hxor
    ⟨S, hmem, hopt .start (exists_winning_gadgetArena ht x y hx hy)⟩

/-- Proposition 2 (`main.tex:531-533`): there exists a finite set `C ⊆ 𝕄` such that
`ChrMem(RL ∩ C^ω) = +∞`. -/
theorem exists_finite_subset_chrMem_eq_top :
    ∃ C : Set MonotoneMap, C.Finite ∧ chrMem (restrictCondition ropeLadder C) = ⊤ :=
  ⟨fiveColorSet, finite_fiveColorSet, chrMem_fiveColorSet_eq_top⟩

/-- The Rope Ladder condition restricted to `fiveColorSet` has general memory complexity `2`. -/
theorem genMem_fiveColorSet_eq_two :
    genMem (restrictCondition ropeLadder fiveColorSet) = 2 := by
  have hle : genMem (restrictCondition ropeLadder fiveColorSet) ≤ 2 := by
    calc genMem (restrictCondition ropeLadder fiveColorSet)
        ≤ genMem ropeLadder := genMem_comap_le Subtype.val_injective ropeLadder
      _ = 2 := genMem_ropeLadder_eq_two
  have hne1 : genMem (restrictCondition ropeLadder fiveColorSet) ≠ 1 := by
    intro h1
    have hchr1 := (genMem_eq_one_iff_chrMem_eq_one _).mp h1
    rw [chrMem_fiveColorSet_eq_top] at hchr1
    exact absurd hchr1 (by decide)
  have hge1 : 1 ≤ genMem (restrictCondition ropeLadder fiveColorSet) := one_le_genMem _
  have hgt1 : (1 : ℕ∞) < genMem (restrictCondition ropeLadder fiveColorSet) :=
    lt_of_le_of_ne hge1 hne1.symm
  have hge2 : (2 : ℕ∞) ≤ genMem (restrictCondition ropeLadder fiveColorSet) :=
    Order.add_one_le_of_lt hgt1
  exact le_antisymm hle hge2

/-- Theorem 1 (, `main.tex:156-159`): there exists a finite set of
colors `C` and a winning condition `W ⊆ C^ω` such that `GenMem(W) = 2` and `ChrMem(W) = +∞`. -/
theorem uniform_separation :
    ∃ (C : Type) (_ : Fintype C) (W : Cslib.ωLanguage C),
      genMem W = 2 ∧ chrMem W = ⊤ :=
  ⟨fiveColorSet, instFintypeFiveColorSet, restrictCondition ropeLadder fiveColorSet,
    genMem_fiveColorSet_eq_two, chrMem_fiveColorSet_eq_top⟩

/-- Sharper form of Theorem 1 recording the explicit color count `|C| = 5` (`main.tex:162`). -/
theorem uniform_separation_five_colors :
    ∃ (C : Type) (_ : Fintype C) (W : Cslib.ωLanguage C),
      Fintype.card C = 5 ∧ genMem W = 2 ∧ chrMem W = ⊤ :=
  ⟨fiveColorSet, instFintypeFiveColorSet, restrictCondition ropeLadder fiveColorSet,
    card_fiveColorSet, genMem_fiveColorSet_eq_two, chrMem_fiveColorSet_eq_top⟩

/-! ### Safety-Union Structure (`main.tex:161, 168`) and Non-Vacuity Witnesses -/

/-- A winning condition `W` over `C` is a safety condition (`main.tex:168`) if it is specified
by a set of prohibited finite prefixes. -/
def IsSafetyCondition {C : Type*} (W : Cslib.ωLanguage C) : Prop :=
  ∃ bad : Set (List C), ∀ α : Cslib.ωSequence C, α ∈ W ↔ ∀ n : ℕ, α.take n ∉ bad

/-- Characterization of `IsSafetyCondition`. -/
theorem isSafetyCondition_iff {C : Type*} (W : Cslib.ωLanguage C) :
    IsSafetyCondition W ↔
      ∃ bad : Set (List C), ∀ α : Cslib.ωSequence C, α ∈ W ↔ ∀ n : ℕ, α.take n ∉ bad := by rfl

/-- The Rope Ladder condition `RL` is a countable union of safety conditions (`main.tex:168`,
placing it in `Σ_2^0`, `main.tex:161`). -/
theorem ropeLadder_eq_iUnion_safety :
    ∃ S : ℕ → Cslib.ωLanguage MonotoneMap,
      (∀ N : ℕ, IsSafetyCondition (S N)) ∧ ropeLadder = ⨆ N : ℕ, S N := by
  let S : ℕ → Cslib.ωLanguage MonotoneMap := fun N ↦
    Cslib.ωLanguage.ofSet { α | ∀ n : ℕ, (antPos (α.take n)).layer ≤ N }
  refine ⟨S, fun N ↦ ?_, ?_⟩
  · refine ⟨{ w : List MonotoneMap | N < (antPos w).layer }, fun α ↦ ?_⟩
    change (∀ n : ℕ, (antPos (α.take n)).layer ≤ N) ↔
      ∀ n : ℕ, ¬ (N < (antPos (α.take n)).layer)
    simp only [not_lt]
  · ext α
    change α ∈ ropeLadder ↔ α ∈ ⨆ N : ℕ, S N
    rw [mem_ropeLadder_iff_layer_bdd, Cslib.ωLanguage.iSup_def]
    change (∃ N, ∀ n, (antPos (α.take n)).layer ≤ N) ↔ α ∈ ⋃ N : ℕ, (S N).toSet
    simp [S]

/-- The five-color witness `W = RL ∩ C^ω` of Theorem 1 is itself a countable union of safety
conditions (`main.tex:161, 168`). -/
theorem fiveColorSet_eq_iUnion_safety :
    ∃ S : ℕ → Cslib.ωLanguage fiveColorSet,
      (∀ N : ℕ, IsSafetyCondition (S N)) ∧
        restrictCondition ropeLadder fiveColorSet = ⨆ N : ℕ, S N := by
  obtain ⟨S, hS, hRL⟩ := ropeLadder_eq_iUnion_safety
  refine ⟨fun N ↦ comapCondition Subtype.val (S N), fun N ↦ ?_, ?_⟩
  · obtain ⟨bad, hbad⟩ := hS N
    refine ⟨{ w : List fiveColorSet | w.map Subtype.val ∈ bad }, fun α ↦ ?_⟩
    rw [mem_comapCondition, hbad]
    have htake : ∀ n, (α.map Subtype.val).take n = (α.take n).map Subtype.val := by
      intro n
      have h : ∀ m (s : Cslib.ωSequence fiveColorSet),
          (s.map Subtype.val).take m = (s.take m).map Subtype.val := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih => intro s; exact congrArg (List.cons (s 0).val) (ih s.tail)
      exact h n α
    simp [htake]
  · ext α
    change α ∈ restrictCondition ropeLadder fiveColorSet ↔
      α ∈ ⨆ N : ℕ, comapCondition Subtype.val (S N)
    rw [mem_comapCondition, hRL, Cslib.ωLanguage.iSup_def, Cslib.ωLanguage.iSup_def]
    change α.map Subtype.val ∈ ⋃ N : ℕ, (S N).toSet ↔
      α ∈ ⋃ N : ℕ, (comapCondition Subtype.val (S N)).toSet
    simp only [Set.mem_iUnion]
    exact exists_congr fun N ↦ (mem_comapCondition Subtype.val (S N) α).symm

/-- Concrete non-vacuity witness for `IsMuller`: the Büchi condition on `Bool` ("`true` occurs
infinitely often") is a nontrivial Muller winning condition. -/
theorem witness_isMuller_buchi :
    let W : Cslib.ωLanguage Bool := Cslib.ωLanguage.ofSet { α | true ∈ α.infOcc }
    IsMuller W ∧ Cslib.ωSequence.const true ∈ W ∧ Cslib.ωSequence.const false ∉ W := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isMuller_iff]
    refine ⟨inferInstance, fun α β h ↦ ?_⟩
    change (true ∈ α.infOcc) ↔ (true ∈ β.infOcc)
    rw [h]
  · change Filter.Frequently (fun k ↦ Cslib.ωSequence.const true k = true) Filter.atTop
    exact Filter.Frequently.of_forall fun _ ↦ rfl
  · change ¬ Filter.Frequently (fun k ↦ Cslib.ωSequence.const false k = true) Filter.atTop
    rw [Filter.not_frequently]
    exact Filter.Eventually.of_forall fun _ ↦ Bool.false_ne_true

/-- Concrete non-vacuity witness for `HasGeneralMemory 2` and `IsOptimal`: the 2-vertex arena
`notPositionalArena` admits an optimal 2-state general memory strategy for `RL`, while admitting
no optimal 1-state strategy. -/
theorem witness_two_state_optimal :
    (∃ S : Strategy notPositionalArena, S.HasGeneralMemory 2 ∧ S.IsOptimal ropeLadder) ∧
    (¬ ∃ S : Strategy notPositionalArena, S.HasGeneralMemory 1 ∧ S.IsOptimal ropeLadder) := by
  constructor
  · exact (hasGeneralMemoryBound_iff ropeLadder 2).mp hasGeneralMemoryBound_ropeLadder_two |>.2
      Bool notPositionalArena
  · rintro ⟨S, hmem, hopt⟩
    rw [Strategy.isOptimal_iff] at hopt
    exact not_exists_one_state_winning_notPositionalArena
      ⟨S, hmem, hopt false exists_winning_notPositionalArena⟩

end Papers.arxiv_2208_02691
