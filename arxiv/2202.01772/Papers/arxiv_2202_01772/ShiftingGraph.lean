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

public import PaperLib.Combinatorics.InfiniteMatching.CantorBernstein

import Mathlib.Data.List.Nodup
import Mathlib.Logic.Relation

/-!
# DDAE Graph, Shifting Graph, Matchings, and Alternating Paths

Formalizes the structural bipartite graph representations and alternating-path reachability
concepts from Sections 1 and 2 of Daniel Collin, *How to find all connections in the Pantelides
algorithm for delay differential-algebraic equations* (`arXiv:2202.01772`).

Given a structural variable-occurrence relation `Occurs : V_E → K → ℤ → ℕ → Prop` recording when
the shifted derivative $\Delta_{p\tau} x_k^{(q)}$ (`-1 ≤ p`) appears in equation $F_i$:
1. `ddaeGraph Occurs : BipartiteGraph V_E (ShiftedDiffVar K)` is the **graph of the DDAE**,
2. `shiftingGraph Occurs : BipartiteGraph V_E (K × ℤ)` is the **shifting graph** whose variable
   nodes collapse differentiation orders $q \in \mathbb{N}_0$ into equivalence classes
   $[\Delta_{p\tau} x_k]$,
3. `IsExposed M F_j` and `IsHighestShiftMatching Occurs M` capture exposed equations and
   highest-shift matchings $\mathcal{M}$,
4. `IsAltStep G M`, `AltPath G M F_j F_k`, `reachableEquations G M F_j` ($C_{F_j}$),
   `IsExplicitConnection`, and `IsImplicitConnection` capture alternating-path reachability and
   explicit vs. implicit connections.

## Main declarations

- `ShiftEquivClass`, `ddaeGraph`, `shiftingGraph`, `shiftClassOfVar`: structural graphs of a DDAE.
- `IsExposed`, `IsHighestShiftMatching`: exposed equation nodes and highest-shift matchings.
- `IsAltStep`, `AltPath`, `ExistsAltPath`, `reachableEquations`: alternating paths and the set
  $C_{F_j}$ of equation nodes reachable from an exposed node $F_j$ via alternating paths.
- `notMem_reachableEquations_self`, `mem_reachableEquations_of_step`,
  `reachableEquations_iff_transGen`: disjointness $F_j \notin C_{F_j}$, step closure, and
  equivalence between simple alternating paths and chains of alternating steps.
- `IsExplicitConnection`, `IsImplicitConnection`: distinction between connections realized directly
  in the DDAE graph $G$ and implicit connections requiring differentiation.

## Source correspondence

Compiled source `Paper_Daniel_Collin.tex` (`arXiv:2202.01772`):
- , : `ShiftEquivClass`, `ddaeGraph`, `shiftingGraph`,
  `IsExposed`, `IsHighestShiftMatching`, `IsAltStep`, `AltPath`, `ExistsAltPath`,
  `reachableEquations`, `IsExplicitConnection`, `IsImplicitConnection`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_01772

section DDAEGraphs

variable {V_E K : Type*}

/-- A shifted and differentiated variable $\Delta_{p\tau} x_k^{(q)}$ in a DDAE, represented by its
variable index `k : K`, shift order `p : ℤ` (`-1 ≤ p`), and differentiation order `q : ℕ`. -/
@[nolint defsWithUnderscore]
abbrev ShiftedDiffVar (K : Type*) := Σ (_k : K) (_p : ℤ), ℕ

/-- The equivalence class $[\Delta_{p\tau} x_k] = \{\Delta_{p\tau} x_k^{(q)} \mid q \ge 0\}$
of all differentiation orders of variable `k` at shift `p` (`-1 ≤ p`). -/
@[nolint defsWithUnderscore]
def ShiftEquivClass (k : K) (p : ℤ) : Set (ShiftedDiffVar K) :=
  { v | v.1 = k ∧ v.2.1 = p }

/-- Unfolding of `ShiftEquivClass`. -/
lemma shiftEquivClass_def (k : K) (p : ℤ) :
    ShiftEquivClass k p = { v : ShiftedDiffVar K | v.1 = k ∧ v.2.1 = p } := by rfl

/-- Membership characterization for `ShiftEquivClass`. -/
@[simp, grind =]
theorem mem_shiftEquivClass_iff (k : K) (p : ℤ) (v : ShiftedDiffVar K) :
    v ∈ ShiftEquivClass k p ↔ v.1 = k ∧ v.2.1 = p := by exact Iff.rfl

/-- Canonical projection mapping a differentiated variable $\Delta_{p\tau} x_k^{(q)}$ to its
equivalence-class representative `(k, p)`. -/
@[nolint defsWithUnderscore]
def shiftClassOfVar (v : ShiftedDiffVar K) : K × ℤ := (v.1, v.2.1)

/-- Evaluation of `shiftClassOfVar` on `⟨k, p, q⟩`. -/
@[simp, grind =]
theorem shiftClassOfVar_mk (k : K) (p : ℤ) (q : ℕ) :
    shiftClassOfVar (⟨k, p, q⟩ : ShiftedDiffVar K) = (k, p) := by rfl

/-- The **graph of the DDAE** $G = (V_E \dot\cup V_V, E)$ induced by a structural occurrence
relation `Occurs : V_E → K → ℤ → ℕ → Prop` (requiring `-1 ≤ p` for valid DDAE shifts). -/
@[nolint defsWithUnderscore]
def ddaeGraph (Occurs : V_E → K → ℤ → ℕ → Prop) : BipartiteGraph V_E (ShiftedDiffVar K) :=
  BipartiteGraph.ofAdj fun i v ↦ -1 ≤ v.2.1 ∧ Occurs i v.1 v.2.1 v.2.2

/-- Adjacency characterization in `ddaeGraph`. -/
@[simp, grind =]
theorem ddaeGraph_adj (Occurs : V_E → K → ℤ → ℕ → Prop) (i : V_E) (v : ShiftedDiffVar K) :
    (ddaeGraph Occurs).Adj i v ↔ -1 ≤ v.2.1 ∧ Occurs i v.1 v.2.1 v.2.2 := by exact Iff.rfl

/-- The **shifting graph** $G^S = (V^S_E \dot\cup V^S_V, E^S)$ induced by `Occurs`, connecting
equation node `i` to equivalence class `(k, p)` iff `-1 ≤ p` and some differentiation order `q`
of $\Delta_{p\tau} x_k$ occurs in equation `i`. -/
@[nolint defsWithUnderscore]
def shiftingGraph (Occurs : V_E → K → ℤ → ℕ → Prop) : BipartiteGraph V_E (K × ℤ) :=
  BipartiteGraph.ofAdj fun i kp ↦ -1 ≤ kp.2 ∧ ∃ q : ℕ, Occurs i kp.1 kp.2 q

/-- Adjacency characterization in `shiftingGraph`. -/
@[simp, grind =]
theorem shiftingGraph_adj (Occurs : V_E → K → ℤ → ℕ → Prop) (i : V_E) (kp : K × ℤ) :
    (shiftingGraph Occurs).Adj i kp ↔ -1 ≤ kp.2 ∧ ∃ q : ℕ, Occurs i kp.1 kp.2 q := by
  exact Iff.rfl

/-- An edge in `ddaeGraph Occurs` projects under `shiftClassOfVar` to an edge in
`shiftingGraph Occurs`. -/
theorem shiftingGraph_adj_of_ddaeGraph_adj {Occurs : V_E → K → ℤ → ℕ → Prop} {i : V_E}
    {v : ShiftedDiffVar K} (h : (ddaeGraph Occurs).Adj i v) :
    (shiftingGraph Occurs).Adj i (shiftClassOfVar v) := by
  exact ⟨h.1, v.2.2, h.2⟩

/-- Adjacency in `shiftingGraph Occurs` is equivalent to the existence of a witness in
`ddaeGraph Occurs` within the corresponding shift equivalence class. -/
theorem shiftingGraph_adj_iff_exists_ddaeGraph_adj (Occurs : V_E → K → ℤ → ℕ → Prop)
    (i : V_E) (kp : K × ℤ) :
    (shiftingGraph Occurs).Adj i kp ↔
      ∃ v ∈ ShiftEquivClass kp.1 kp.2, (ddaeGraph Occurs).Adj i v := by
  constructor
  · rintro ⟨hp, q, hq⟩
    exact ⟨⟨kp.1, kp.2, q⟩, ⟨rfl, rfl⟩, hp, hq⟩
  · rintro ⟨⟨k, p, q⟩, ⟨rfl, rfl⟩, hp, hq⟩
    exact ⟨hp, q, hq⟩

/-- A matching `M` in `shiftingGraph Occurs` is a **highest-shift matching** in the sense of the
Pantelides algorithm if it is a bipartite matching, never matches negative-shift classes (`p = -1`),
and only matches variables `(k, p)` of maximal occurring shift order `p` for index `k`. -/
@[nolint defsWithUnderscore]
def IsHighestShiftMatching (Occurs : V_E → K → ℤ → ℕ → Prop) (M : Set (V_E × (K × ℤ))) : Prop :=
  (shiftingGraph Occurs).IsMatching M ∧
    ∀ ⦃i : V_E⦄ ⦃k : K⦄ ⦃p : ℤ⦄, (i, (k, p)) ∈ M →
      0 ≤ p ∧ ∀ ⦃i' : V_E⦄ ⦃p' : ℤ⦄ ⦃q' : ℕ⦄, Occurs i' k p' q' → p' ≤ p

/-- Characterization of `IsHighestShiftMatching`. -/
theorem isHighestShiftMatching_iff (Occurs : V_E → K → ℤ → ℕ → Prop)
    (M : Set (V_E × (K × ℤ))) :
    IsHighestShiftMatching Occurs M ↔
      (shiftingGraph Occurs).IsMatching M ∧
        ∀ ⦃i : V_E⦄ ⦃k : K⦄ ⦃p : ℤ⦄, (i, (k, p)) ∈ M →
          0 ≤ p ∧ ∀ ⦃i' : V_E⦄ ⦃p' : ℤ⦄ ⦃q' : ℕ⦄, Occurs i' k p' q' → p' ≤ p := by
  exact Iff.rfl

/-- Every highest-shift matching is a bipartite matching in `shiftingGraph Occurs`. -/
theorem IsHighestShiftMatching.isMatching {Occurs : V_E → K → ℤ → ℕ → Prop}
    {M : Set (V_E × (K × ℤ))} (hM : IsHighestShiftMatching Occurs M) :
    (shiftingGraph Occurs).IsMatching M := by
  exact ((isHighestShiftMatching_iff Occurs M).mp hM).1

end DDAEGraphs

section AlternatingPaths

variable {V_E V_V : Type*}

/-- An equation node `F_j : V_E` is **exposed** with respect to a matching `M : Set (V_E × V_V)` if
no edge of `M` is incident to `F_j`. -/
@[nolint defsWithUnderscore]
def IsExposed (M : Set (V_E × V_V)) (F_j : V_E) : Prop :=
  ∀ v : V_V, (F_j, v) ∉ M

/-- Unfolding of `IsExposed`. -/
lemma isExposed_def (M : Set (V_E × V_V)) (F_j : V_E) :
    IsExposed M F_j = ∀ v : V_V, (F_j, v) ∉ M := by rfl

/-- Characterization of `IsExposed`. -/
@[simp, grind =]
theorem isExposed_iff (M : Set (V_E × V_V)) (F_j : V_E) :
    IsExposed M F_j ↔ ∀ v : V_V, (F_j, v) ∉ M := by exact Iff.rfl

/-- An elementary 2-edge alternating step `(F_i, v_k, F_ℓ)` with respect to `M` in `G`:
`(F_i, v_k) ∈ E(G) \ M` is a non-matching edge and `(F_ℓ, v_k) ∈ M` is a matching edge. -/
@[nolint defsWithUnderscore]
def IsAltStep (G : BipartiteGraph V_E V_V) (M : Set (V_E × V_V))
    (F_i : V_E) (v_k : V_V) (F_l : V_E) : Prop :=
  (F_i, v_k) ∈ G.edgeSet \ M ∧ (F_l, v_k) ∈ M

/-- Unfolding of `IsAltStep`. -/
lemma isAltStep_def (G : BipartiteGraph V_E V_V) (M : Set (V_E × V_V))
    (F_i : V_E) (v_k : V_V) (F_l : V_E) :
    IsAltStep G M F_i v_k F_l = ((F_i, v_k) ∈ G.edgeSet \ M ∧ (F_l, v_k) ∈ M) := by rfl

/-- Characterization of `IsAltStep`. -/
@[simp, grind =]
theorem isAltStep_iff (G : BipartiteGraph V_E V_V) (M : Set (V_E × V_V))
    (F_i : V_E) (v_k : V_V) (F_l : V_E) :
    IsAltStep G M F_i v_k F_l ↔ (F_i, v_k) ∈ G.edgeSet \ M ∧ (F_l, v_k) ∈ M := by exact Iff.rfl

/-- A nonempty simple **alternating path** with respect to `M` in `G` from `F_start` to `F_end`,
represented by its list of 2-step segments `steps : List (V_E × V_V × V_E)` with pairwise distinct
equation nodes and pairwise distinct variable nodes. -/
structure AltPath (G : BipartiteGraph V_E V_V) (M : Set (V_E × V_V))
    (F_start F_end : V_E) : Type _ where
  /-- Ordered list of alternating 2-steps `(F_i, v_k, F_ℓ)`. -/
  steps : List (V_E × V_V × V_E)
  /-- An alternating path between `F_start` and `F_end` has at least one step. -/
  nonempty : steps ≠ []
  /-- Each step is a valid alternating step in `G` with respect to `M`. -/
  valid_step : ∀ s ∈ steps, IsAltStep G M s.1 s.2.1 s.2.2
  /-- Adjacent steps share their intermediate equation node (`steps.IsChain ...`). -/
  chain : steps.IsChain (fun s₁ s₂ ↦ s₁.2.2 = s₂.1)
  /-- The path starts at `F_start`. -/
  head_eq : ∀ s ∈ steps.head?, s.1 = F_start
  /-- The path ends at `F_end`. -/
  last_eq : ∀ s ∈ steps.getLast?, s.2.2 = F_end
  /-- All equation nodes visited along the path are pairwise distinct. -/
  nodup_eqs : (F_start :: steps.map fun s ↦ s.2.2).Nodup
  /-- All variable nodes traversed along the path are pairwise distinct. -/
  nodup_vars : (steps.map fun s ↦ s.2.1).Nodup

attribute [nolint defsWithUnderscore] AltPath.steps

/-- Existence of a simple alternating path from `F_start` to `F_end` with respect to `M` in `G`. -/
@[nolint defsWithUnderscore]
def ExistsAltPath (G : BipartiteGraph V_E V_V) (M : Set (V_E × V_V))
    (F_start F_end : V_E) : Prop :=
  Nonempty (AltPath G M F_start F_end)

/-- The set $C_{F_j}$ of equation nodes reachable from an exposed node `F_j` via alternating
paths with respect to `M` in `G`. -/
@[nolint defsWithUnderscore]
def reachableEquations (G : BipartiteGraph V_E V_V) (M : Set (V_E × V_V))
    (F_j : V_E) : Set V_E :=
  { F_k : V_E | ExistsAltPath G M F_j F_k }

/-- Membership characterization for `reachableEquations`. -/
@[simp, grind =]
theorem mem_reachableEquations_iff (G : BipartiteGraph V_E V_V) (M : Set (V_E × V_V))
    (F_j F_k : V_E) :
    F_k ∈ reachableEquations G M F_j ↔ ExistsAltPath G M F_j F_k := by exact Iff.rfl

/-- Every equation node in `reachableEquations G M F_j` is incident to a matching edge in `M`. -/
theorem exists_matched_of_mem_reachableEquations {G : BipartiteGraph V_E V_V}
    {M : Set (V_E × V_V)} {F_j F_k : V_E} (hk : F_k ∈ reachableEquations G M F_j) :
    ∃ v : V_V, (F_k, v) ∈ M := by
  obtain ⟨P⟩ := hk
  have hne : P.steps ≠ [] := P.nonempty
  obtain ⟨s, hs⟩ : ∃ s, s ∈ P.steps.getLast? := by
    cases h : P.steps with
    | nil => exact (hne h).elim
    | cons a l =>
      exact ⟨(a :: l).getLast (by simp), List.getLast_mem_getLast? (by simp)⟩
  have hmem : s ∈ P.steps := List.mem_of_getLast? hs
  have hend : s.2.2 = F_k := P.last_eq s hs
  exact ⟨s.2.1, hend ▸ (P.valid_step s hmem).2⟩

/-- An exposed equation node `F_j` never belongs to `reachableEquations G M F_j`. -/
theorem notMem_reachableEquations_self {G : BipartiteGraph V_E V_V}
    {M : Set (V_E × V_V)} {F_j : V_E} (hexp : IsExposed M F_j) :
    F_j ∉ reachableEquations G M F_j := by
  intro hk
  obtain ⟨v, hv⟩ := exists_matched_of_mem_reachableEquations hk
  exact hexp v hv

/-- Single-step alternating reachability from `F_j`: `AltStepRel G M F_i F_l` holds iff there is
some variable node `v` forming an alternating step `(F_i, v, F_l)`. -/
@[nolint defsWithUnderscore]
def AltStepRel (G : BipartiteGraph V_E V_V) (M : Set (V_E × V_V)) (F_i F_l : V_E) : Prop :=
  ∃ v : V_V, IsAltStep G M F_i v F_l

/-- If `F_l` is reachable from `F_j` via a simple alternating path `P`, then `F_l` is reachable from
`F_j` via `Relation.TransGen (AltStepRel G M)`. -/
theorem transGen_altStepRel_of_altPath {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)}
    {F_j F_l : V_E} (P : AltPath G M F_j F_l) :
    Relation.TransGen (AltStepRel G M) F_j F_l := by
  have haux : ∀ (l : List (V_E × V_V × V_E)) (a : V_E),
      l ≠ [] →
      (∀ s ∈ l, IsAltStep G M s.1 s.2.1 s.2.2) →
      l.IsChain (fun s₁ s₂ ↦ s₁.2.2 = s₂.1) →
      (∀ s ∈ l.head?, s.1 = a) →
      ∀ b, (∀ s ∈ l.getLast?, s.2.2 = b) →
      Relation.TransGen (AltStepRel G M) a b := by
    intro l
    induction l with
    | nil => intro _ hne; exact (hne rfl).elim
    | cons s tl ih =>
      intro a _ hval hchain hhead b hlast
      have hsa : s.1 = a := hhead s (by simp)
      have hsstep : AltStepRel G M a s.2.2 := ⟨s.2.1, hsa ▸ hval s (by simp)⟩
      cases tl with
      | nil =>
        have hsb : s.2.2 = b := hlast s (by simp)
        exact hsb ▸ Relation.TransGen.single hsstep
      | cons s₂ tl₂ =>
        have hchain' := List.isChain_cons.mp hchain
        have hhead₂ : ∀ t ∈ (s₂ :: tl₂).head?, t.1 = s.2.2 := by
          intro t ht; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ht
          subst ht; exact (hchain'.1 s₂ (by simp)).symm
        have hlast₂ : ∀ t ∈ (s₂ :: tl₂).getLast?, t.2.2 = b := by
          intro t ht; exact hlast t (by simpa using ht)
        have hrec := ih s.2.2 (by simp) (fun t ht ↦ hval t (List.mem_cons_of_mem _ ht))
          hchain'.2 hhead₂ b hlast₂
        exact Relation.TransGen.head hsstep hrec
  exact haux P.steps F_j P.nonempty P.valid_step P.chain P.head_eq F_l P.last_eq

private theorem nodup_vars_of_nodup_eqs {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)}
    (hM : G.IsMatching M) (steps : List (V_E × V_V × V_E))
    (hval : ∀ s ∈ steps, IsAltStep G M s.1 s.2.1 s.2.2)
    (huniq_eq : (steps.map fun s ↦ s.2.2).Nodup) :
    (steps.map fun s ↦ s.2.1).Nodup := by
  induction steps with
  | nil => simp
  | cons s tl ih =>
    simp only [List.map_cons, List.nodup_cons] at huniq_eq ⊢
    refine ⟨?_, ih (fun t ht ↦ hval t (List.mem_cons_of_mem _ ht)) huniq_eq.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨t, htl, htv⟩ := hmem
    have hsM : (s.2.2, s.2.1) ∈ M := (hval s (by simp)).2
    have htM : (t.2.2, t.2.1) ∈ M := (hval t (List.mem_cons_of_mem _ htl)).2
    have heq : s.2.2 = t.2.2 := hM.eq_of_right hsM (htv ▸ htM)
    exact huniq_eq.1 (List.mem_map.mpr ⟨t, htl, heq.symm⟩)

private theorem isChain_append_singleton {α : Type*} {R : α → α → Prop}
    {l : List α} {x : α} (hl : l.IsChain R)
    (hlast : ∀ a ∈ l.getLast?, R a x) :
    (l ++ [x]).IsChain R := by
  induction l with
  | nil => exact List.isChain_singleton x
  | cons a tl ih =>
    cases tl with
    | nil =>
      change [a, x].IsChain R
      rw [List.isChain_cons_cons]
      exact ⟨hlast a (by simp), List.isChain_singleton x⟩
    | cons b tl₂ =>
      have hl' := List.isChain_cons_cons.mp hl
      change (a :: b :: (tl₂ ++ [x])).IsChain R
      rw [List.isChain_cons_cons]
      exact ⟨hl'.1, ih hl'.2 (fun c hc ↦ hlast c (by simpa using hc))⟩

private theorem takePrefixToTarget {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)}
    {F_l : V_E} (l : List (V_E × V_V × V_E)) (a : V_E)
    (hval : ∀ s ∈ l, IsAltStep G M s.1 s.2.1 s.2.2)
    (hchain : l.IsChain (fun s₁ s₂ ↦ s₁.2.2 = s₂.1))
    (hhead : ∀ s ∈ l.head?, s.1 = a)
    (hnodup : (a :: l.map fun s ↦ s.2.2).Nodup)
    (hm : F_l ∈ l.map (fun s ↦ s.2.2)) :
    ∃ l' : List (V_E × V_V × V_E),
      l' ⊆ l ∧
      l' ≠ [] ∧
      (∀ s ∈ l', IsAltStep G M s.1 s.2.1 s.2.2) ∧
      l'.IsChain (fun s₁ s₂ ↦ s₁.2.2 = s₂.1) ∧
      (∀ s ∈ l'.head?, s.1 = a) ∧
      (∀ s ∈ l'.getLast?, s.2.2 = F_l) ∧
      (a :: l'.map fun s ↦ s.2.2).Nodup := by
  induction l generalizing a with
  | nil => simp at hm
  | cons s tl ih =>
    have hsa : s.1 = a := hhead s (by simp)
    by_cases hsl : s.2.2 = F_l
    · refine ⟨[s], by simp, by simp,
        fun t ht ↦ hval t (by simp only [List.mem_singleton] at ht; subst ht; simp),
        List.isChain_singleton _, ?_, ?_, ?_⟩
      · intro t ht; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ht
        subst ht; exact hsa
      · intro t ht; simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ht
        subst ht; exact hsl
      · simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or,
          not_exists, not_and] at hnodup
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.nodup_nil,
          and_true]
        exact ⟨hnodup.1.1, by simp⟩
    · simp only [List.map_cons, List.mem_cons] at hm
      have htl_mem : F_l ∈ tl.map (fun s ↦ s.2.2) := hm.resolve_left (fun h ↦ hsl h.symm)
      cases tl with
      | nil => simp at htl_mem
      | cons s₂ tl₂ =>
        have hchain' := List.isChain_cons.mp hchain
        have hnodup_cons := List.nodup_cons.mp hnodup
        have hhead₂ : ∀ t ∈ (s₂ :: tl₂).head?, t.1 = s.2.2 := by
          intro t ht; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ht
          subst ht; exact (hchain'.1 s₂ (by simp)).symm
        obtain ⟨l', hl'_sub, hl'_ne, hl'_val, hl'_chain, hl'_head, hl'_last, hl'_nodup⟩ :=
          ih s.2.2 (fun t ht ↦ hval t (List.mem_cons_of_mem _ ht)) hchain'.2 hhead₂
            hnodup_cons.2 htl_mem
        refine ⟨s :: l', ?_, by simp, ?_, ?_, ?_, ?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hul'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hl'_sub hul')
        · intro u hu
          rcases List.mem_cons.mp hu with heq | hul'
          · exact heq ▸ hval s (by simp)
          · exact hl'_val u hul'
        · rw [List.isChain_cons]
          refine ⟨?_, hl'_chain⟩
          intro u hu
          have hu_eq : u.1 = s.2.2 := hl'_head u hu
          exact hu_eq.symm
        · intro u hu; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hu
          subst hu; exact hsa
        · intro u hu
          have hlast_eq : (s :: l').getLast? = l'.getLast? := by
            cases h_l' : l' with
            | nil => exact (hl'_ne h_l').elim
            | cons v rest => rfl
          rw [hlast_eq] at hu
          exact hl'_last u hu
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hl'_nodup⟩
          simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and] at hnodup_cons ⊢
          refine ⟨fun h ↦ hnodup_cons.1 s (Or.inl rfl) h.symm, fun u hul' hua ↦ ?_⟩
          exact hnodup_cons.1 u (Or.inr (List.mem_cons.mp (hl'_sub hul'))) hua

/-- A single alternating step from exposed `F_j` forms a 1-step `AltPath`. -/
theorem existsAltPath_single {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)}
    {F_j F_l : V_E} (hexp : IsExposed M F_j) {v : V_V} (hstep : IsAltStep G M F_j v F_l) :
    ExistsAltPath G M F_j F_l := by
  have hne : F_l ≠ F_j := fun h ↦ hexp v (h ▸ hstep.2)
  refine ⟨{
    steps := [(F_j, v, F_l)]
    nonempty := by simp
    valid_step := fun s hs ↦ by
      simp only [List.mem_singleton] at hs; subst hs; exact hstep
    chain := List.isChain_singleton _
    head_eq := fun s hs ↦ by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hs; subst hs; rfl
    last_eq := fun s hs ↦ by
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hs; subst hs; rfl
    nodup_eqs := by
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.nodup_nil,
        and_true]
      exact ⟨Ne.symm hne, by simp⟩
    nodup_vars := by simp
  }⟩

/-- Extending a simple alternating path `P` from exposed `F_j` to `F_i` by a valid alternating
step `(F_i, v, F_l)` yields a simple alternating path from `F_j` to `F_l` (short-circuiting if
`F_l` already appeared on `P`). -/
theorem existsAltPath_append_step {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)}
    (hM : G.IsMatching M) {F_j F_i F_l : V_E} (hexp : IsExposed M F_j)
    (P : AltPath G M F_j F_i) {v : V_V} (hstep : IsAltStep G M F_i v F_l) :
    ExistsAltPath G M F_j F_l := by
  classical
  have hFl_ne_Fj : F_l ≠ F_j := fun h ↦ hexp v (h ▸ hstep.2)
  by_cases hmem : F_l ∈ P.steps.map (fun s ↦ s.2.2)
  · obtain ⟨l', _, hl'_ne, hl'_val, hl'_chain, hl'_head, hl'_last, hl'_nodup⟩ :=
      takePrefixToTarget P.steps F_j P.valid_step P.chain P.head_eq P.nodup_eqs hmem
    refine ⟨{
      steps := l'
      nonempty := hl'_ne
      valid_step := hl'_val
      chain := hl'_chain
      head_eq := hl'_head
      last_eq := hl'_last
      nodup_eqs := hl'_nodup
      nodup_vars := nodup_vars_of_nodup_eqs hM l' hl'_val (List.nodup_cons.mp hl'_nodup).2
    }⟩
  · let steps' := P.steps ++ [(F_i, v, F_l)]
    have hval' : ∀ s ∈ steps', IsAltStep G M s.1 s.2.1 s.2.2 := by
      intro s hs
      rcases List.mem_append.mp hs with hsP | hs1
      · exact P.valid_step s hsP
      · simp only [List.mem_singleton] at hs1; subst hs1; exact hstep
    have hnodup_eqs' : (F_j :: steps'.map fun s ↦ s.2.2).Nodup := by
      have hmap : steps'.map (fun s ↦ s.2.2) = (P.steps.map fun s ↦ s.2.2) ++ [F_l] := by
        simp [steps']
      rw [hmap, ← List.cons_append, List.nodup_append]
      refine ⟨P.nodup_eqs, List.nodup_singleton F_l, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy; subst hy
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxP
      · exact Ne.symm hFl_ne_Fj
      · exact fun h ↦ hmem (h ▸ hxP)
    refine ⟨{
      steps := steps'
      nonempty := by simp [steps']
      valid_step := hval'
      chain := isChain_append_singleton P.chain (fun a ha ↦ P.last_eq a ha)
      head_eq := fun s hs ↦ by
        have hhd : steps'.head? = P.steps.head? := List.head?_append_of_ne_nil _ P.nonempty
        rw [hhd] at hs
        exact P.head_eq s hs
      last_eq := fun s hs ↦ by
        have hgl : steps'.getLast? = some (F_i, v, F_l) := by simp [steps']
        rw [hgl] at hs
        simp only [Option.mem_def, Option.some.injEq] at hs
        subst hs; rfl
      nodup_eqs := hnodup_eqs'
      nodup_vars := nodup_vars_of_nodup_eqs hM steps' hval' (List.nodup_cons.mp hnodup_eqs').2
    }⟩

/-- Step closure of $C_{F_j} \cup \{F_j\}$: if $F_i \in C_{F_j} \cup \{F_j\}$ and $(F_i, v, F_\ell)$
is an alternating step with respect to matching `M`, then $F_\ell \in C_{F_j}$. -/
theorem mem_reachableEquations_of_step {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)}
    (hM : G.IsMatching M) {F_j F_i F_l : V_E} (hexp : IsExposed M F_j)
    (hi : F_i ∈ reachableEquations G M F_j ∨ F_i = F_j) {v : V_V}
    (hstep : IsAltStep G M F_i v F_l) :
    F_l ∈ reachableEquations G M F_j := by
  rcases hi with ⟨⟨P⟩⟩ | rfl
  · exact existsAltPath_append_step hM hexp P hstep
  · exact existsAltPath_single hexp hstep

/-- An equation node $F_k$ lies in $C_{F_j}$ (for exposed $F_j$ and matching $M$) if and only if
$F_k$ is reachable from $F_j$ by a nonempty sequence of alternating steps (`Relation.TransGen`). -/
theorem reachableEquations_iff_transGen {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)}
    (hM : G.IsMatching M) {F_j : V_E} (hexp : IsExposed M F_j) (F_k : V_E) :
    F_k ∈ reachableEquations G M F_j ↔ Relation.TransGen (AltStepRel G M) F_j F_k := by
  constructor
  · rintro ⟨P⟩
    exact transGen_altStepRel_of_altPath P
  · intro htr
    induction htr with
    | single hstep =>
      obtain ⟨v, hv⟩ := hstep
      exact existsAltPath_single hexp hv
    | tail _ hstep ih =>
      obtain ⟨v, hv⟩ := hstep
      exact mem_reachableEquations_of_step hM hexp (Or.inl ih) hv

end AlternatingPaths

section ExplicitImplicit

variable {V_E K : Type*}

/-- A connection `C : Set (V_E × (K × ℤ) × V_E)` in the shifting graph `shiftingGraph Occurs` is
**explicit** in the graph of the DDAE `ddaeGraph Occurs` if every alternating step
`(F_i, (k, p), F_l) ∈ C` is connected in `ddaeGraph Occurs` through a common differentiation order
`q : ℕ` (so the path already exists in $G$ without differentiating equations). -/
@[nolint defsWithUnderscore]
def IsExplicitConnection (Occurs : V_E → K → ℤ → ℕ → Prop)
    (C : Set (V_E × (K × ℤ) × V_E)) : Prop :=
  ∀ ⦃F_i F_l : V_E⦄ ⦃k : K⦄ ⦃p : ℤ⦄, (F_i, (k, p), F_l) ∈ C →
    ∃ q : ℕ, (ddaeGraph Occurs).Adj F_i ⟨k, p, q⟩ ∧ (ddaeGraph Occurs).Adj F_l ⟨k, p, q⟩

/-- Characterization of `IsExplicitConnection`. -/
theorem isExplicitConnection_iff (Occurs : V_E → K → ℤ → ℕ → Prop)
    (C : Set (V_E × (K × ℤ) × V_E)) :
    IsExplicitConnection Occurs C ↔
      ∀ ⦃F_i F_l : V_E⦄ ⦃k : K⦄ ⦃p : ℤ⦄, (F_i, (k, p), F_l) ∈ C →
        ∃ q : ℕ, (ddaeGraph Occurs).Adj F_i ⟨k, p, q⟩ ∧ (ddaeGraph Occurs).Adj F_l ⟨k, p, q⟩ := by
  exact Iff.rfl

/-- A connection `C : Set (V_E × (K × ℤ) × V_E)` in `shiftingGraph Occurs` is **implicit** if it is
not explicit in `ddaeGraph Occurs` (requiring differentiation of equations whose variable
occurrences in equivalence class $[\Delta_{p\tau} x_k]$ have lower differentiation order). -/
@[nolint defsWithUnderscore]
def IsImplicitConnection (Occurs : V_E → K → ℤ → ℕ → Prop)
    (C : Set (V_E × (K × ℤ) × V_E)) : Prop :=
  ¬ IsExplicitConnection Occurs C

/-- Characterization of `IsImplicitConnection`. -/
theorem isImplicitConnection_iff (Occurs : V_E → K → ℤ → ℕ → Prop)
    (C : Set (V_E × (K × ℤ) × V_E)) :
    IsImplicitConnection Occurs C ↔ ¬ IsExplicitConnection Occurs C := by
  exact Iff.rfl

end ExplicitImplicit

end Papers.arxiv_2202_01772
