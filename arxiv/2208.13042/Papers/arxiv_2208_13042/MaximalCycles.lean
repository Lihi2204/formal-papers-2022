module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Pinzauti, Daniela Bubboloni, "Power
   Graphs of Finite Groups", arXiv:2208.13042, https://arxiv.org/abs/2208.13042. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13042.Equivalence
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.Tournament
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Maximal Paths, Hamiltonicity of `P(C_n)`, and Maximal Directed Cycles

This module formalizes the first half of Chapter 6 (`\label{MaximalCycles}`, building on the
Chapter 1.2 path/cycle definitions `\label{DefPath}` and `\label{DefCycle}`) of
Pinzauti–Bubboloni, *Power Graphs of Finite Groups* (`arXiv:2208.13042`, dated `2022-08-27`;
version tag `vN` unstated in staged `SOURCE_LICENSE.txt`):

1. **Paths, cycles, maximality, and Hamiltonian bridges**: `IsSimplePath`, `IsSimpleCycle`
   (requiring `3 ≤ C.length`, matching `\label{DefCycle}`), `IsDirectedCycle3`, `IsMaximalPath`,
   `IsMaximalCycle`, `IsMaximalDirectedPath`, `IsMaximalDirectedCycle`, and exact bridges to
   `SimpleGraph.Walk.IsPath`, `SimpleGraph.Walk.IsCycle`, `SimpleGraph.IsHamiltonian`, and
   `Digraph.HasDirectedHamiltonCycle`.
2. **Rédei's theorem and `C_{p^k}`**: `tournament_has_hamiltonian_directedPath`
   and `cyclic_primePow_directedPowerGraph_has_hamiltonian_directedPath`.
3. **Hamiltonicity of `P(C_n)`**: `cyclic_powerGraph_isHamiltonian` for
   finite cyclic groups of order `≥ 3`, proved directly by lifting a divisor-chain snake along
   `◇`-classes (`exists_divisors_snake`, avoiding the prime-order `|P(C_p)/◇| = 2` gap of the
   secondary citation).
4. **Maximal directed cycles**: `isMaximalDirectedCycle_iff`,
   characterizing maximal directed cycles of `directedPowerGraph G` as `◇`-classes of size `≥ 3`.
-/

@[expose] public section

namespace Papers.arxiv_2208_13042

private lemma list_getLast_ne_head {α : Type*} {L : List α} (hnd : L.Nodup)
    (hlen : 2 ≤ L.length) (hne : L ≠ []) : L.getLast hne ≠ L.head hne := by
  rcases L with _ | ⟨_, _ | ⟨b, t⟩⟩
  · exact (hne rfl).elim
  · simp at hlen
  · intro hEq; rw [List.getLast_cons (List.cons_ne_nil b t), List.head_cons] at hEq
    exact (List.nodup_cons.mp hnd).1 (hEq ▸ List.getLast_mem _)

private lemma list_length_eq_natCard {α : Type*} [Finite α] {L : List α}
    (hnd : L.Nodup) (hall : ∀ x : α, x ∈ L) : L.length = Nat.card α := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [← List.toFinset_card_of_nodup hnd, show L.toFinset = Finset.univ by ext x; simp [hall x],
    Finset.card_univ, Nat.card_eq_fintype_card]

private lemma list_length_eq_natCard_set {α : Type*} {L : List α} {S : Set α}
    (hnd : L.Nodup) (hmem : ∀ x, x ∈ L ↔ x ∈ S) : L.length = Nat.card S := by
  classical
  rw [← List.toFinset_card_of_nodup hnd, ← Set.ncard_coe_finset,
    show (L.toFinset : Set α) = S from Set.ext fun x ↦ by simp [hmem x], Nat.card_coe_set_eq]

/-! ### 1. Paths, Cycles, Maximality, and Bridges to Mathlib/PaperLib -/

section PathsAndCycles

variable {V : Type*}

/-- **Definition (`\label{DefPath}`, Ch 1.2 & Ch 6)**: a nonempty duplicate-free vertex list
chained by `Γ.Adj`, representing a simple path subgraph of `Γ`. -/
def IsSimplePath (Γ : SimpleGraph V) (W : List V) : Prop := W ≠ [] ∧ W.Nodup ∧ W.IsChain Γ.Adj

/-- Definitional expansion of `IsSimplePath`. -/
lemma isSimplePath_def (Γ : SimpleGraph V) (W : List V) :
    IsSimplePath Γ W = (W ≠ [] ∧ W.Nodup ∧ W.IsChain Γ.Adj) := rfl

/-- Characterization of `IsSimplePath`. -/
@[simp] theorem isSimplePath_iff {Γ : SimpleGraph V} {W : List V} :
    IsSimplePath Γ W ↔ W ≠ [] ∧ W.Nodup ∧ W.IsChain Γ.Adj := .rfl

/-- **Definition (`\label{DefCycle}`, Ch 1.2 & Ch 6)**: a duplicate-free vertex list of length at
least `3` chained by `Γ.Adj` with a closing edge from its last vertex to its head. -/
def IsSimpleCycle (Γ : SimpleGraph V) (C : List V) : Prop :=
  ∃ h : C ≠ [], C.Nodup ∧ 3 ≤ C.length ∧ C.IsChain Γ.Adj ∧ Γ.Adj (C.getLast h) (C.head h)

/-- Definitional expansion of `IsSimpleCycle`. -/
lemma isSimpleCycle_def (Γ : SimpleGraph V) (C : List V) :
    IsSimpleCycle Γ C = (∃ h : C ≠ [],
      C.Nodup ∧ 3 ≤ C.length ∧ C.IsChain Γ.Adj ∧ Γ.Adj (C.getLast h) (C.head h)) := rfl

/-- Characterization of `IsSimpleCycle`. -/
@[simp] theorem isSimpleCycle_iff {Γ : SimpleGraph V} {C : List V} :
    IsSimpleCycle Γ C ↔ ∃ h : C ≠ [],
      C.Nodup ∧ 3 ≤ C.length ∧ C.IsChain Γ.Adj ∧ Γ.Adj (C.getLast h) (C.head h) := .rfl

/-- **Definition (`\label{DefCycle}`, directed)**: a directed cycle on three or more vertices in a
digraph `D`, combining `Digraph.IsDirectedCycle D C` with `3 ≤ C.length`. -/
def IsDirectedCycle3 (D : Digraph V) (C : List V) : Prop := D.IsDirectedCycle C ∧ 3 ≤ C.length

/-- Definitional expansion of `IsDirectedCycle3`. -/
lemma isDirectedCycle3_def (D : Digraph V) (C : List V) :
    IsDirectedCycle3 D C = (D.IsDirectedCycle C ∧ 3 ≤ C.length) := rfl

/-- Characterization of `IsDirectedCycle3`. -/
@[simp] theorem isDirectedCycle3_iff {D : Digraph V} {C : List V} :
    IsDirectedCycle3 D C ↔ D.IsDirectedCycle C ∧ 3 ≤ C.length := .rfl

/-- **Definition (Ch 6)**: `W` is a *maximal path* of `Γ`. -/
def IsMaximalPath (Γ : SimpleGraph V) (W : List V) : Prop :=
  IsSimplePath Γ W ∧
    ∀ W' : List V, IsSimplePath Γ W' → ¬ ({v : V | v ∈ W} ⊂ {v : V | v ∈ W'})

/-- **Definition (Ch 6)**: `C` is a *maximal cycle* of `Γ`. -/
def IsMaximalCycle (Γ : SimpleGraph V) (C : List V) : Prop :=
  IsSimpleCycle Γ C ∧
    ∀ C' : List V, IsSimpleCycle Γ C' → ¬ ({v : V | v ∈ C} ⊂ {v : V | v ∈ C'})

/-- **Definition (Ch 6)**: `W` is a *maximal directed path* of `D`. -/
def IsMaximalDirectedPath (D : Digraph V) (W : List V) : Prop :=
  D.IsDirectedPath W ∧
    ∀ W' : List V, D.IsDirectedPath W' → ¬ ({v : V | v ∈ W} ⊂ {v : V | v ∈ W'})

/-- **Definition (Ch 6)**: `C` is a *maximal directed cycle* of `D`. -/
def IsMaximalDirectedCycle (D : Digraph V) (C : List V) : Prop :=
  IsDirectedCycle3 D C ∧
    ∀ C' : List V, IsDirectedCycle3 D C' → ¬ ({v : V | v ∈ C} ⊂ {v : V | v ∈ C'})

/-- **Definition (Ch 6)**: `W` is a *Hamiltonian path* of `Γ`. -/
def IsHamiltonianPathList (Γ : SimpleGraph V) (W : List V) : Prop :=
  IsSimplePath Γ W ∧ ∀ v : V, v ∈ W

/-- **Definition (Ch 6)**: `C` is a *Hamiltonian cycle* of `Γ`. -/
def IsHamiltonianCycleList (Γ : SimpleGraph V) (C : List V) : Prop :=
  IsSimpleCycle Γ C ∧ ∀ v : V, v ∈ C

/-- **Definition (Ch 6)**: `W` is a *Hamiltonian directed path* of `D`. -/
def IsHamiltonianDirectedPath (D : Digraph V) (W : List V) : Prop :=
  D.IsDirectedPath W ∧ ∀ v : V, v ∈ W

/-- **Definition (Ch 6)**: `C` is a *Hamiltonian directed cycle* of `D`. -/
def IsHamiltonianDirectedCycle (D : Digraph V) (C : List V) : Prop :=
  IsDirectedCycle3 D C ∧ ∀ v : V, v ∈ C

/-- Every Hamiltonian path is a maximal path (Ch 6 Remark). -/
theorem IsHamiltonianPathList.isMaximalPath {Γ : SimpleGraph V} {W : List V}
    (hW : IsHamiltonianPathList Γ W) : IsMaximalPath Γ W :=
  ⟨hW.1, fun _ _ hsub ↦ hsub.2 (fun x _ ↦ hW.2 x)⟩

/-- Every Hamiltonian cycle is a maximal cycle (Ch 6 Remark). -/
theorem IsHamiltonianCycleList.isMaximalCycle {Γ : SimpleGraph V} {C : List V}
    (hC : IsHamiltonianCycleList Γ C) : IsMaximalCycle Γ C :=
  ⟨hC.1, fun _ _ hsub ↦ hsub.2 (fun x _ ↦ hC.2 x)⟩

/-- Every Hamiltonian directed path is a maximal directed path (Ch 6 Remark). -/
theorem IsHamiltonianDirectedPath.isMaximalDirectedPath {D : Digraph V} {W : List V}
    (hW : IsHamiltonianDirectedPath D W) : IsMaximalDirectedPath D W :=
  ⟨hW.1, fun _ _ hsub ↦ hsub.2 (fun x _ ↦ hW.2 x)⟩

/-- Every Hamiltonian directed cycle is a maximal directed cycle (Ch 6 Remark). -/
theorem IsHamiltonianDirectedCycle.isMaximalDirectedCycle {D : Digraph V} {C : List V}
    (hC : IsHamiltonianDirectedCycle D C) : IsMaximalDirectedCycle D C :=
  ⟨hC.1, fun _ _ hsub ↦ hsub.2 (fun x _ ↦ hC.2 x)⟩

private lemma isSimpleCycle_rotate_one {Γ : SimpleGraph V} {C : List V}
    (hC : IsSimpleCycle Γ C) : IsSimpleCycle Γ (C.rotate 1) := by
  obtain ⟨hne, hnd, hlen, hch, hclose⟩ := hC
  rcases C with _ | ⟨a, _ | ⟨b, t'⟩⟩
  · exact (hne rfl).elim
  · simp at hlen
  · have hrot : (a :: b :: t').rotate 1 = (b :: t') ++ [a] := by simp [List.rotate_cons_succ]
    obtain ⟨hab, hbt⟩ := List.isChain_cons_cons.mp hch
    rw [hrot]; refine ⟨by simp, hrot ▸ List.nodup_rotate.mpr hnd, by simpa using hlen,
      List.isChain_append.mpr ⟨hbt, .singleton a, fun x hx y hy ↦ ?_⟩,
      by rw [List.getLast_append_singleton (b :: t')]; exact hab⟩
    have hx' : (b :: t').getLast (List.cons_ne_nil b t') = x := by
      simpa [List.getLast?_eq_some_getLast (List.cons_ne_nil b t')] using hx
    have hy' : a = y := by simpa using hy
    rw [← hx', ← hy']; simpa [List.getLast_cons (List.cons_ne_nil b t')] using hclose

/-- Cyclic rotation preserves `IsSimpleCycle`. -/
theorem IsSimpleCycle.rotate {Γ : SimpleGraph V} {C : List V} (hC : IsSimpleCycle Γ C) (k : ℕ) :
    IsSimpleCycle Γ (C.rotate k) := by
  induction k with
  | zero => simpa using hC
  | succ _ ih => rw [← List.rotate_rotate]; exact isSimpleCycle_rotate_one ih

private lemma exists_rotate_head_eq {α : Type*} {L : List α} {v : α} (hv : v ∈ L) :
    ∃ (k : ℕ) (xs : List α), L.rotate k = v :: xs := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hv
  exact ⟨A.length, B ++ A, by rw [List.rotate_eq_drop_append_take (by simp)]; simp⟩

/-- Every vertex of a simple cycle has at least two distinct neighbors in `Γ`. -/
theorem IsSimpleCycle.two_distinct_neighbors {Γ : SimpleGraph V} {C : List V}
    (hC : IsSimpleCycle Γ C) {v : V} (hv : v ∈ C) :
    ∃ u w : V, u ≠ w ∧ Γ.Adj v u ∧ Γ.Adj v w := by
  obtain ⟨k, xs, hrot⟩ := exists_rotate_head_eq hv
  obtain ⟨_, hnd, hlen, hch, hclose⟩ := hrot ▸ hC.rotate k
  rcases xs with _ | ⟨u, _ | ⟨c, t'⟩⟩
  · simp at hlen
  · simp at hlen
  · exact ⟨u, _, fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (h ▸ List.getLast_mem _),
      (List.isChain_cons_cons.mp hch).1,
      (by simpa [List.getLast_cons (List.cons_ne_nil c t')] using hclose :
        Γ.Adj ((c :: t').getLast (List.cons_ne_nil c t')) v).symm⟩

private def lastCons {α : Type*} (a : α) : List α → α
  | [] => a
  | b :: t => lastCons b t

private lemma getLast_cons_eq_lastCons {α : Type*} (a : α) :
    ∀ t : List α, (a :: t).getLast (List.cons_ne_nil a t) = lastCons a t
  | [] => rfl
  | b :: t => by
    rw [List.getLast_cons (List.cons_ne_nil b t)]
    exact getLast_cons_eq_lastCons b t

private noncomputable def walkOfChainCons (Γ : SimpleGraph V) (a : V) :
    ∀ (t : List V), (a :: t).IsChain Γ.Adj → Γ.Walk a (lastCons a t)
  | [], _ => .nil
  | b :: t, hch => .cons (List.isChain_cons_cons.mp hch).1
      (walkOfChainCons Γ b t (List.isChain_cons_cons.mp hch).2)

private lemma walkOfChainCons_support (Γ : SimpleGraph V) :
    ∀ (t : List V) (a : V) (hch : (a :: t).IsChain Γ.Adj),
      (walkOfChainCons Γ a t hch).support = a :: t
  | [], _, _ => rfl
  | b :: t, a, hch => by
    change a :: (walkOfChainCons Γ b t (List.isChain_cons_cons.mp hch).2).support = a :: b :: t
    rw [walkOfChainCons_support Γ t b]

/-- Bridge between `IsSimplePath` on vertex lists and `SimpleGraph.Walk.IsPath`. -/
theorem isSimplePath_iff_exists_walk_isPath {Γ : SimpleGraph V} {W : List V} :
    IsSimplePath Γ W ↔ ∃ (u v : V) (p : Γ.Walk u v), p.IsPath ∧ p.support = W := by
  refine ⟨fun ⟨hne, hnd, hch⟩ ↦ ?_, fun ⟨_, _, p, hp, hsup⟩ ↦ ?_⟩
  · rcases W with _ | ⟨a, t⟩
    · exact (hne rfl).elim
    · refine ⟨a, lastCons a t, walkOfChainCons Γ a t hch,
        SimpleGraph.Walk.IsPath.mk' ?_, walkOfChainCons_support Γ t a hch⟩
      rwa [walkOfChainCons_support]
  · subst hsup; exact ⟨p.support_ne_nil, hp.support_nodup, p.isChain_adj_support⟩

/-- Bridge between `IsSimpleCycle` on vertex lists and `SimpleGraph.Walk.IsCycle`. -/
theorem isSimpleCycle_iff_exists_walk_isCycle {Γ : SimpleGraph V} {C : List V} :
    IsSimpleCycle Γ C ↔ ∃ (u : V) (p : Γ.Walk u u), p.IsCycle ∧ p.support.dropLast = C := by
  refine ⟨fun ⟨hne, hnd, hlen, hch, hclose⟩ ↦ ?_, fun ⟨u, p, hp, hdl⟩ ↦ ?_⟩
  · rcases C with _ | ⟨a, t⟩
    · exact (hne rfl).elim
    · let q := walkOfChainCons Γ a t hch
      have hq_sup : q.support = a :: t := walkOfChainCons_support Γ t a hch
      have hql : q.length + 1 = (a :: t).length := by rw [← q.length_support, hq_sup]
      have hclose' : Γ.Adj (lastCons a t) a := by
        simpa [getLast_cons_eq_lastCons] using hclose
      exact ⟨a, q.concat hclose', SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr
        ⟨by rw [SimpleGraph.Walk.dropLast_concat, SimpleGraph.Walk.isPath_copy]
            exact SimpleGraph.Walk.IsPath.mk' (hq_sup.symm ▸ hnd),
          by rw [SimpleGraph.Walk.length_concat]; omega⟩,
        by rw [SimpleGraph.Walk.support_concat, hq_sup, List.dropLast_concat]⟩
  · subst hdl; have := hp.three_le_length
    have hsup_dl := p.support_dropLast hp.not_nil
    have hne : p.support.dropLast ≠ [] := hsup_dl ▸ p.dropLast.support_ne_nil
    refine ⟨hne, hp.nodup_dropLast_support, by rw [List.length_dropLast, p.length_support]; omega,
      hsup_dl ▸ p.dropLast.isChain_adj_support, ?_⟩
    have hlast : p.support.dropLast.getLast hne = p.penultimate :=
      (List.getLast_eq_iff_getLast?_eq_some hne).mpr <| by
        rw [← hsup_dl, List.getLast?_eq_some_getLast p.dropLast.support_ne_nil,
          p.dropLast.getLast_support]
    have hhead : p.support.dropLast.head hne = u :=
      (List.head_eq_iff_head?_eq_some hne).mpr <| by
        rw [← hsup_dl, List.head?_eq_some_head p.dropLast.support_ne_nil, p.dropLast.head_support]
    rw [hlast, hhead]; exact p.adj_penultimate hp.not_nil

/-- For `[Fintype V]` with `3 ≤ Fintype.card V`, `Γ.IsHamiltonian` is equivalent to
`∃ C, IsHamiltonianCycleList Γ C`. -/
theorem isHamiltonian_iff_exists_isHamiltonianCycleList [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) :
    Γ.IsHamiltonian ↔ ∃ C : List V, IsHamiltonianCycleList Γ C := by
  refine ⟨fun hHam ↦ ?_, fun ⟨C, hC, hmem⟩ _ ↦ ?_⟩
  · obtain ⟨a, p, hp⟩ := hHam (by omega)
    refine ⟨p.support.dropLast,
      isSimpleCycle_iff_exists_walk_isCycle.mpr ⟨a, p, hp.isCycle, rfl⟩, fun v ↦ ?_⟩
    rcases List.mem_append.mp ((p.support_dropLast_concat hp.isCycle.not_nil).symm ▸
        hp.mem_support v) with hv | hvas
    · rwa [← p.support_dropLast hp.isCycle.not_nil]
    · rw [List.mem_singleton.mp hvas, ← p.support_dropLast hp.isCycle.not_nil]
      exact p.dropLast.start_mem_support
  · obtain ⟨u, p, hp, hdl⟩ := isSimpleCycle_iff_exists_walk_isCycle.mp hC
    exact ⟨u, p, SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hp,
      fun v ↦ p.support_dropLast_concat hp.not_nil ▸
        List.mem_append_left _ (p.support_dropLast hp.not_nil ▸ hdl ▸ hmem v)⟩⟩

/-- Any `IsHamiltonianDirectedCycle` on a finite digraph yields `D.HasDirectedHamiltonCycle`. -/
theorem IsHamiltonianDirectedCycle.hasDirectedHamiltonCycle [Fintype V] {D : Digraph V}
    {C : List V} (hC : IsHamiltonianDirectedCycle D C) : D.HasDirectedHamiltonCycle :=
  hC.1.1.hasDirectedHamiltonCycle_of_length_eq_card
    ((list_length_eq_natCard hC.1.1.nodup hC.2).trans Nat.card_eq_fintype_card)

end PathsAndCycles

/-! ### 2. Rédei's Theorem and Directed Power Graphs of `C_{p^k}` -/

section RedeiTheorem

/-- **Theorem (`\label{Redei}`, Rédei)**: every orientation of the complete simple graph on a
finite nonempty vertex set has a Hamiltonian directed path. -/
theorem tournament_has_hamiltonian_directedPath {V : Type*} [Finite V] [Nonempty V]
    {D : Digraph V} (hD : D.IsOrientationOf ⊤) :
    ∃ W : List V, IsHamiltonianDirectedPath D W := by
  cases nonempty_fintype V
  obtain ⟨W, hnd, hmem, hlen, hch⟩ := (Digraph.isTournament_iff.mpr hD).exists_hamiltonian_chain
  have hne : W ≠ [] := fun h ↦ by
    rw [h, List.length_nil] at hlen; exact Fintype.card_ne_zero hlen.symm
  exact ⟨W, ⟨hne, hnd, hch⟩, hmem⟩

/-- **Corollary (Ch 6, prime-power cyclic group)**: for a finite cyclic group `G` of prime-power
order, `directedPowerGraph G` admits a Hamiltonian directed path. -/
theorem cyclic_primePow_directedPowerGraph_has_hamiltonian_directedPath
    {G : Type*} [Group G] [Finite G] [IsCyclic G] (hpp : IsPrimePow (Nat.card G)) :
    ∃ W : List G, IsHamiltonianDirectedPath (directedPowerGraph G) W := by
  have htop : Group.powerGraph G = ⊤ := powerGraph_eq_top_iff_of_isCyclic.mpr (.inr hpp)
  let D : Digraph G :=
    { Adj := fun u v ↦
        u ≠ v ∧ (directedPowerGraph G).Adj u v ∧
          (¬ (directedPowerGraph G).Adj v u ∨ WellOrderingRel u v) }
  have hD_orient : D.IsOrientationOf ⊤ := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext u v; rw [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false]
      rintro ⟨⟨_, huv, h1⟩, ⟨_, hvu, h2⟩⟩
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      exacts [h1 hvu, h1 hvu, h2 huv, asymm h1 h2]
    · ext u v
      simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj,
        SimpleGraph.top_adj, D]
      refine ⟨fun h ↦ h.elim (·.1) (·.1.symm), fun hne ↦ ?_⟩
      have hadj := powerGraph_adj_iff_directedPowerGraph_adj.mp (by rw [htop]; exact hne)
      rcases trichotomous_of WellOrderingRel u v with hlt | rfl | hgt
      · exact (em ((directedPowerGraph G).Adj u v)).elim (fun huv ↦ .inl ⟨hne, huv, .inr hlt⟩)
          fun hnuv ↦ .inr ⟨hne.symm, hadj.resolve_left hnuv, .inl hnuv⟩
      · exact (hne rfl).elim
      · exact (em ((directedPowerGraph G).Adj v u)).elim (fun hvu ↦ .inr ⟨hne.symm, hvu, .inr hgt⟩)
          fun hnvu ↦ .inl ⟨hne, hadj.resolve_right hnvu, .inl hnvu⟩
  obtain ⟨W, hW_path, hW_mem⟩ := tournament_has_hamiltonian_directedPath hD_orient
  exact ⟨W, ⟨hW_path.1, hW_path.2.1, hW_path.2.2.imp fun _ _ h ↦ h.2.1⟩, hW_mem⟩

/-- Explicit `p ^ k` form of `cyclic_primePow_directedPowerGraph_has_hamiltonian_directedPath`. -/
theorem cyclic_primePow_directedPowerGraph_has_hamiltonian_directedPath'
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {p k : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) (hcard : Nat.card G = p ^ k) :
    ∃ W : List G, IsHamiltonianDirectedPath (directedPowerGraph G) W :=
  cyclic_primePow_directedPowerGraph_has_hamiltonian_directedPath
    (hcard ▸ hp.isPrimePow.pow (by omega))

end RedeiTheorem

/-! ### 3. Hamiltonicity of `P(C_n)` -/

section CyclicHamiltonian

private lemma isChain_reverse_of_symm {α : Type*} {R : α → α → Prop}
    (hsymm : ∀ ⦃x y : α⦄, R x y → R y x) :
    ∀ {L : List α}, L.IsChain R → L.reverse.IsChain R
  | [], _ | [_], _ => by simp
  | a :: b :: t, hL => by
    obtain ⟨hab, hbt⟩ := List.isChain_cons_cons.mp hL
    rw [List.reverse_cons, List.isChain_append]
    refine ⟨isChain_reverse_of_symm hsymm hbt, List.isChain_singleton a, fun x hx y hy ↦ ?_⟩
    rw [List.getLast?_eq_some_getLast (by simp), List.getLast_reverse] at hx
    rw [← (by simpa using hx : b = x), ← (by simpa using hy : a = y)]; exact hsymm hab

private lemma isChain_flatMap_of_isChain {α β : Type*} {R : α → α → Prop} {f : β → List α} :
    ∀ {L : List β},
      (∀ b ∈ L, f b ≠ [] ∧ (f b).IsChain R) →
      L.IsChain (fun b₁ b₂ ↦ ∀ x ∈ (f b₁).getLast?, ∀ y ∈ (f b₂).head?, R x y) →
      (L.flatMap f).IsChain R
  | [], _, _ => List.isChain_nil
  | [b], hf, _ => by simpa using (hf b List.mem_cons_self).2
  | b₁ :: b₂ :: _, hf, hL => by
    rw [List.flatMap_cons, List.isChain_append]
    obtain ⟨hb12, hrest⟩ := List.isChain_cons_cons.mp hL
    refine ⟨(hf b₁ List.mem_cons_self).2,
      isChain_flatMap_of_isChain (fun b hb ↦ hf b (List.mem_cons_of_mem b₁ hb)) hrest,
      fun x hx y hy ↦ hb12 x hx y (by
        rwa [List.flatMap_cons, List.head?_append_of_ne_nil _
          (hf b₂ (List.mem_cons_of_mem b₁ List.mem_cons_self)).1] at hy)⟩

private lemma isChain_imp_of_mem {α : Type*} {R S : α → α → Prop} :
    ∀ {L : List α}, L.IsChain R → (∀ ⦃a b : α⦄, a ∈ L → b ∈ L → R a b → S a b) → L.IsChain S
  | [], _, _ => List.isChain_nil
  | [a], _, _ => List.isChain_singleton a
  | a :: b :: t, hL, h =>
    let ⟨hab, hbt⟩ := List.isChain_cons_cons.mp hL
    List.isChain_cons_cons.mpr ⟨h List.mem_cons_self (by simp) hab,
      isChain_imp_of_mem hbt fun _ _ hx hy ↦
        h (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy)⟩

private lemma isChain_and_ne_of_nodup {α : Type*} {R : α → α → Prop} :
    ∀ {L : List α}, L.Nodup → L.IsChain R → L.IsChain (fun a b ↦ a ≠ b ∧ R a b)
  | [], _, _ => List.isChain_nil
  | [_], _, _ => List.isChain_singleton _
  | _ :: _ :: _, hnd, hch =>
    let ⟨hab, hbt⟩ := List.isChain_cons_cons.mp hch
    List.isChain_cons_cons.mpr ⟨⟨fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self), hab⟩,
      isChain_and_ne_of_nodup hnd.of_cons hbt⟩

/-- **Divisor-chain snake**: for every `n ≥ 1`, the divisors of `n` can be arranged into a
duplicate-free list starting at `1` whose consecutive entries satisfy `a ∣ b ∨ b ∣ a`. -/
theorem exists_divisors_snake :
    ∀ (n : ℕ), 0 < n → ∃ L : List ℕ, L.Nodup ∧ (∀ d : ℕ, d ∈ L ↔ d ∣ n) ∧
      L.head? = some 1 ∧ L.IsChain (fun a b ↦ a ∣ b ∨ b ∣ a) := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn; by_cases hn1 : n = 1
    · subst hn1; exact ⟨[1], List.nodup_singleton 1, fun _ ↦ by simp, rfl, List.isChain_singleton 1⟩
    · let p := n.minFac; have hp : p.Prime := Nat.minFac_prime hn1
      let a := n.factorization p
      have ha_pos : 1 ≤ a := hp.factorization_pos_of_dvd hn.ne' (Nat.minFac_dvd n)
      let m := n / p ^ a
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn (Nat.ordProj_dvd n p)) (pow_pos hp.pos a)
      have hnm : n = p ^ a * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
      have hp_ndvd_m : ¬ p ∣ m := fun ⟨k, hk⟩ ↦ Nat.pow_succ_factorization_not_dvd hn.ne' hp
        ⟨k, by calc n = p ^ a * m := hnm
          _ = p ^ (a + 1) * k := by rw [hk, pow_succ']; ring⟩
      obtain ⟨Lm, hLm_nd, hLm_mem, hLm_head, hLm_ch⟩ :=
        ih m (Nat.div_lt_self hn (one_lt_pow₀ hp.one_lt (by omega))) hm_pos
      have hLm_ne : Lm ≠ [] := fun h ↦ by simp [h] at hLm_head
      let layer : ℕ → List ℕ := fun i ↦ (if Even i then Lm else Lm.reverse).map (p ^ i * ·)
      let L : List ℕ := (List.range (a + 1)).flatMap layer
      have hmem_if : ∀ (i u : ℕ), u ∈ (if Even i then Lm else Lm.reverse) ↔ u ∈ Lm :=
        fun i u ↦ by by_cases h : Even i <;> simp [h]
      have hlayer_ne : ∀ i, layer i ≠ [] := fun i ↦ by dsimp [layer]; split_ifs <;> simp [hLm_ne]
      have hL_nd : L.Nodup := List.nodup_flatMap.mpr ⟨fun i _ ↦ (by
          by_cases h : Even i <;> simp [h, hLm_nd] :
            (if Even i then Lm else Lm.reverse).Nodup).map
          (mul_right_injective₀ (pow_ne_zero i hp.ne_zero)), by
        have hdisj : ∀ {i j u v : ℕ}, i < j → u ∣ m → v ∣ m → p ^ i * u = p ^ j * v → False :=
            fun {i j u v} hlt hu _ hEq ↦ by
          rw [show p ^ j = p ^ i * p ^ (j - i) by rw [← pow_add, Nat.add_sub_cancel' hlt.le],
            mul_assoc] at hEq
          exact hp_ndvd_m ((mul_left_cancel₀ (pow_ne_zero i hp.ne_zero) hEq ▸
            dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) v).trans hu)
        refine List.nodup_range.imp_of_mem fun {i j} _ _ hij d hdi hdj ↦ ?_
        simp only [layer, List.mem_map, hmem_if] at hdi hdj
        obtain ⟨u, hu, rfl⟩ := hdi; obtain ⟨v, hv, hEq⟩ := hdj
        rcases lt_or_gt_of_ne hij with hlt | hlt
        exacts [hdisj hlt ((hLm_mem u).mp hu) ((hLm_mem v).mp hv) hEq.symm,
          hdisj hlt ((hLm_mem v).mp hv) ((hLm_mem u).mp hu) hEq]⟩
      have hL_mem : ∀ d : ℕ, d ∈ L ↔ d ∣ n := fun d ↦ by
        simp only [L, List.mem_flatMap, List.mem_range, layer, List.mem_map, hmem_if]
        refine ⟨fun ⟨i, _, u, hu, hEq⟩ ↦
          hEq ▸ hnm ▸ mul_dvd_mul (Nat.pow_dvd_pow p (by omega)) ((hLm_mem u).mp hu), fun hd ↦ ?_⟩
        obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp (hnm ▸ hd)
        obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd₁
        exact ⟨i, by omega, d₂, (hLm_mem d₂).mpr hd₂, rfl⟩
      have hL_head : L.head? = some 1 := by
        rw [show L = (List.range (a + 1)).flatMap layer from rfl, List.range_succ_eq_map,
          List.flatMap_cons, List.head?_append_of_ne_nil _ (hlayer_ne 0)]; simp [layer, hLm_head]
      have hL_ch : L.IsChain (fun x y ↦ x ∣ y ∨ y ∣ x) := by
        refine isChain_flatMap_of_isChain (fun i _ ↦ ⟨hlayer_ne i, ?_⟩) ?_
        · rw [show layer i = (if Even i then Lm else Lm.reverse).map (p ^ i * ·) from rfl,
            List.isChain_map]
          refine (by split_ifs; exacts [hLm_ch,
              isChain_reverse_of_symm (fun _ _ h ↦ h.symm) hLm_ch] :
            (if Even i then Lm else Lm.reverse).IsChain _).imp fun _ _ (h : _ ∣ _ ∨ _ ∣ _) ↦
            h.imp (mul_dvd_mul_left _) (mul_dvd_mul_left _)
        · have hr : (List.range (a + 1)).IsChain (fun i j ↦ j = i + 1) := by
            rw [List.isChain_iff_getElem]; intro i hi; simp at hi; simp
          refine hr.imp fun i j hij x hx y hy ↦ ?_; subst hij
          have hu := List.getLast?_eq_some_getLast hLm_ne
          by_cases hev : Even i
          · have hodd : ¬ Even (i + 1) := Nat.not_even_iff_odd.mpr hev.add_one
            simp only [layer, hev, ↓reduceIte, hodd, List.getLast?_map, List.head?_map,
              List.head?_reverse, hu, Option.map_some, Option.mem_def, Option.some.injEq] at hx hy
            exact .inl ⟨p, by rw [← hx, ← hy, pow_succ]; ring⟩
          · have hev' : Even (i + 1) := (Nat.not_even_iff_odd.mp hev).add_one
            simp only [layer, hev, ↓reduceIte, hev', List.getLast?_map, List.getLast?_reverse,
              List.head?_map, hLm_head, Option.map_some, Option.mem_def, Option.some.injEq] at hx hy
            exact .inl ⟨p, by rw [← hx, ← hy, pow_succ]; ring⟩
      exact ⟨L, hL_nd, hL_mem, hL_head, hL_ch⟩

private lemma zpowers_le_of_orderOf_dvd_of_isCyclic {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {u v : G} (hdvd : orderOf u ∣ orderOf v) :
    Subgroup.zpowers u ≤ Subgroup.zpowers v := by
  classical
  let H := Subgroup.zpowers v
  obtain ⟨w', hw'⟩ := exists_orderOf_eq_of_isCyclic (G := H) ((Nat.card_zpowers v).symm ▸ hdvd)
  have hwo : orderOf w'.1 = orderOf u := by simpa [Subgroup.orderOf_coe] using hw'
  let _ : Fintype G := Fintype.ofFinite G
  let W := (Set.toFinite (Subgroup.zpowers w'.1 : Set G)).toFinset
  have hsub : W ⊆ Finset.univ.filter (fun z : G ↦ z ^ orderOf u = 1) := fun z hz ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ z, orderOf_dvd_iff_pow_eq_one.mp
      (hwo ▸ orderOf_dvd_of_mem_zpowers (by simpa [W] using hz))⟩
  have hcard : W.card = orderOf u := by
    rw [← Set.ncard_coe_finset]; simp only [W, Set.Finite.coe_toFinset]
    rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, Nat.card_zpowers, hwo]
  have hW_eq : W = Finset.univ.filter (fun z : G ↦ z ^ orderOf u = 1) :=
    Finset.eq_of_subset_of_card_le hsub
      ((IsCyclic.card_pow_eq_one_le (orderOf_pos u)).trans_eq hcard.symm)
  have hu : u ∈ Subgroup.zpowers w'.1 := by
    have huW : u ∈ W := hW_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, pow_orderOf_eq_one u⟩
    simpa [W] using huW
  exact (Subgroup.zpowers_le.mpr hu).trans (Subgroup.zpowers_le.mpr w'.2)

private lemma powerGraph_adj_of_orderOf_dvd_of_isCyclic {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {u v : G} (hne : u ≠ v)
    (hdvd : orderOf u ∣ orderOf v ∨ orderOf v ∣ orderOf u) : (Group.powerGraph G).Adj u v :=
  ⟨hne, hdvd.elim (fun h ↦ .inl (zpowers_le_of_orderOf_dvd_of_isCyclic h (Subgroup.mem_zpowers u)))
    (fun h ↦ .inr (zpowers_le_of_orderOf_dvd_of_isCyclic h (Subgroup.mem_zpowers v)))⟩

/-- **Proposition (`\label{C_nHamilton}`, explicit cycle form)**: for any finite cyclic group `G`
of order `≥ 3`, `Group.powerGraph G` has a Hamiltonian cycle list. -/
theorem cyclic_powerGraph_has_hamiltonianCycle {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (hcard : 3 ≤ Nat.card G) : ∃ C : List G, IsHamiltonianCycleList (Group.powerGraph G) C := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨L, hL_nd, hL_mem, hL_head, hL_ch⟩ := exists_divisors_snake (Nat.card G) Nat.card_pos
  let bucket : ℕ → List G := fun d ↦ (Finset.univ.filter (fun g : G ↦ orderOf g = d)).toList
  have hbm : ∀ d g, g ∈ bucket d ↔ orderOf g = d := fun d g ↦ by simp [bucket]
  let C : List G := L.flatMap bucket
  have hC_nd : C.Nodup := List.nodup_flatMap.mpr ⟨fun _ _ ↦ Finset.nodup_toList _,
    hL_nd.imp_of_mem fun _ _ hne _ hg₁ hg₂ ↦
      hne (((hbm _ _).mp hg₁).symm.trans ((hbm _ _).mp hg₂))⟩
  have hC_all : ∀ g : G, g ∈ C := fun g ↦
    List.mem_flatMap.mpr ⟨orderOf g, (hL_mem _).mpr (orderOf_dvd_natCard g), (hbm _ _).mpr rfl⟩
  have hC_len : C.length = Nat.card G := list_length_eq_natCard hC_nd hC_all
  have hC_ne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hC_ch : C.IsChain (Group.powerGraph G).Adj := by
    refine isChain_flatMap_of_isChain (fun d hd ↦ ?_) ?_
    · obtain ⟨g, hg⟩ := exists_orderOf_eq_of_isCyclic ((hL_mem d).mp hd)
      exact ⟨List.ne_nil_of_mem ((hbm d g).mpr hg), ((Finset.nodup_toList _ :
        (bucket d).Nodup).imp_of_mem fun ha hb hne ↦ powerGraph_adj_of_orderOf_dvd_of_isCyclic hne
          (.inl (by rw [(hbm d _).mp ha, (hbm d _).mp hb]))).isChain⟩
    · refine (isChain_and_ne_of_nodup hL_nd hL_ch).imp fun _ _ ⟨hne_d, hdvd⟩ _ hx _ hy ↦ ?_
      have hx' := (hbm _ _).mp (List.mem_of_getLast? hx)
      have hy' := (hbm _ _).mp (List.mem_of_head? hy)
      exact powerGraph_adj_of_orderOf_dvd_of_isCyclic
        (fun h ↦ hne_d (hx'.symm.trans (h ▸ hy'))) (by rw [hx', hy']; exact hdvd)
  have hC_head : C.head hC_ne = 1 := by
    rcases L with _ | ⟨d₀, tail⟩
    · simp at hL_head
    · obtain rfl : d₀ = 1 := by simpa using hL_head
      have h1_mem : (1 : G) ∈ bucket 1 := (hbm 1 1).mpr orderOf_one
      have hbucket1 : bucket 1 = [1] := by
        rcases hb : bucket 1 with _ | ⟨x, t⟩
        · exact absurd (hb ▸ h1_mem) (by simp)
        · have hx : x = 1 := orderOf_eq_one_iff.mp ((hbm 1 x).mp (hb ▸ List.mem_cons_self))
          subst hx
          cases t with
          | nil => rfl
          | cons y _ =>
            have hy : y = 1 := orderOf_eq_one_iff.mp
              ((hbm 1 y).mp (hb ▸ List.mem_cons_of_mem _ List.mem_cons_self))
            subst hy
            have hnd : (bucket 1).Nodup := Finset.nodup_toList _
            rw [hb] at hnd
            exact absurd List.mem_cons_self (List.nodup_cons.mp hnd).1
      simp only [C, List.flatMap_cons, hbucket1, List.cons_append, List.nil_append, List.head_cons]
  exact ⟨C, ⟨hC_ne, hC_nd, hC_len ▸ hcard, hC_ch,
    hC_head ▸ Group.powerGraph_adj_one_right.mpr
      (hC_head ▸ list_getLast_ne_head hC_nd (by omega) hC_ne)⟩, hC_all⟩

/-- **Proposition**: for any finite cyclic group `G` of order `≥ 3`,
`Group.powerGraph G` is Hamiltonian (`SimpleGraph.IsHamiltonian`). -/
theorem cyclic_powerGraph_isHamiltonian {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    [IsCyclic G] (hcard : 3 ≤ Fintype.card G) : (Group.powerGraph G).IsHamiltonian :=
  (isHamiltonian_iff_exists_isHamiltonianCycleList hcard).mpr
    (cyclic_powerGraph_has_hamiltonianCycle (by rwa [Nat.card_eq_fintype_card]))

end CyclicHamiltonian

/-! ### 4. Maximal Directed Cycles -/

section MaximalDirectedCycles

private lemma directedPowerGraph_adj_of_isDirectedPath {G : Type*} [Group G] :
    ∀ {W : List G} {u v : G}, (directedPowerGraph G).IsDirectedPath W →
      W.head? = some u → W.getLast? = some v → u ≠ v → (directedPowerGraph G).Adj u v
  | [], _, _, hW, _, _, _ => (hW.ne_nil rfl).elim
  | [_], _, _, _, hu, hv, huv => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hu hv
    exact (huv (hu.symm.trans hv)).elim
  | a :: b :: t, u, v, hW, hu, hv, huv => by
    have ha : a = u := by simpa using hu
    subst ha; have hab := (List.isChain_cons_cons.mp hW.isChain).1
    cases t with
    | nil => exact (by simpa using hv : b = v) ▸ hab
    | cons c t' =>
      have hv' : (b :: c :: t').getLast? = some v := by simpa [List.getLast?_cons_cons] using hv
      exact directedPowerGraph_adj_trans_of_ne huv hab (directedPowerGraph_adj_of_isDirectedPath
        ⟨List.cons_ne_nil _ _, hW.nodup.of_cons, (List.isChain_cons_cons.mp hW.isChain).2⟩ rfl hv'
        fun hEq ↦ (List.nodup_cons.mp hW.nodup.of_cons).1 (hEq ▸ List.mem_of_getLast? hv'))

/-- Every vertex of a directed cycle in `directedPowerGraph G` lies in the `◇`-class of any
vertex of the cycle. -/
theorem directedCycle_subset_diamondClass {G : Type*} [Group G] {C : List G}
    (hC : (directedPowerGraph G).IsDirectedCycle C) {x y : G} (hx : x ∈ C) (hy : y ∈ C) :
    y ∈ diamondClass x := by
  by_cases hxy : x = y
  · rw [← hxy]; exact diamondRel_refl x
  · obtain ⟨k, xs, hrot⟩ := exists_rotate_head_eq hx
    have hC₁ : (directedPowerGraph G).IsDirectedCycle (x :: xs) := hrot ▸ hC.rotate k
    obtain ⟨A, B, rfl⟩ := List.append_of_mem
      ((List.mem_cons.mp (hrot ▸ List.mem_rotate.mpr hy)).resolve_left (Ne.symm hxy))
    have hP₁ : (directedPowerGraph G).IsDirectedPath ((x :: A) ++ [y]) := by
      rw [← show (x :: (A ++ y :: B)).take (A.length + 2) = (x :: A) ++ [y] by
        simp [List.take_append]]
      exact hC₁.isDirectedPath.take (by omega)
    have hP₂ : (directedPowerGraph G).IsDirectedPath ((y :: B) ++ [x]) := by
      have hnd₂ : ((y :: B) ++ [x]).Nodup := List.nodup_append.mpr
        ⟨(List.nodup_append.mp hC₁.nodup.of_cons).2.1, List.nodup_singleton x, fun _ hz _ hw hzw ↦
          (List.nodup_cons.mp hC₁.nodup).1
            (List.mem_append_right A ((hzw.trans (List.mem_singleton.mp hw)) ▸ hz))⟩
      have hlast_eq : (y :: B).getLast (List.cons_ne_nil y B) =
          (x :: A ++ y :: B).getLast hC₁.ne_nil := Option.some.inj <| by
        rw [← List.getLast?_eq_some_getLast, ← List.getLast?_eq_some_getLast,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y B)]
      refine ⟨by simp, hnd₂, List.isChain_append.mpr
        ⟨by simpa [List.drop_append] using hC₁.isChain.drop (A.length + 1), .singleton x,
          fun u hx' v hy' ↦ ?_⟩⟩
      have hu : (y :: B).getLast (List.cons_ne_nil y B) = u := by
        simpa [List.getLast?_eq_some_getLast (List.cons_ne_nil y B)] using hx'
      have hv : x = v := by simpa using hy'
      rw [← hu, ← hv, hlast_eq]; exact hC₁.adj_getLast_head
    exact Or.inr ⟨directedPowerGraph_adj_of_isDirectedPath hP₁ rfl List.getLast?_concat hxy,
      directedPowerGraph_adj_of_isDirectedPath hP₂ rfl List.getLast?_concat (Ne.symm hxy)⟩

/-- **Chapter 6 Remark**: the identity `1 : G` never belongs to a directed cycle of
`directedPowerGraph G`. -/
theorem one_not_mem_of_isDirectedCycle {G : Type*} [Group G] {C : List G}
    (hC : (directedPowerGraph G).IsDirectedCycle C) : (1 : G) ∉ C := by
  intro h1; obtain ⟨k, xs, hrot⟩ := exists_rotate_head_eq h1
  have hC₁ : (directedPowerGraph G).IsDirectedCycle (1 :: xs) := hrot ▸ hC.rotate k
  rcases xs with _ | ⟨u, _⟩
  · exact hC₁.adj_getLast_head.1 rfl
  · have hadj : (directedPowerGraph G).Adj 1 u := (List.isChain_cons_cons.mp hC₁.isChain).1
    exact hadj.1 (by simpa using hadj.2 : u = 1).symm

/-- **Chapter 6 Remark**: if `1 : G` lies in a directed path `W` of `directedPowerGraph G`, then
`1` can only be the end vertex `W.getLast`. -/
theorem eq_getLast_of_one_mem_isDirectedPath {G : Type*} [Group G] {W : List G}
    (hW : (directedPowerGraph G).IsDirectedPath W) (h1 : (1 : G) ∈ W) :
    (1 : G) = W.getLast hW.ne_nil := by
  obtain ⟨A, B, hW_eq⟩ := List.append_of_mem h1
  cases B with
  | nil => simp [hW_eq]
  | cons u _ =>
    have hadj : (directedPowerGraph G).Adj 1 u :=
      (List.isChain_cons_cons.mp (List.isChain_append.mp (hW_eq ▸ hW.isChain)).2.1).1
    exact absurd (by simpa using hadj.2 : u = 1).symm hadj.1

/-- **Proposition**: a 3-or-more-vertex directed cycle `C` in
`directedPowerGraph G` is maximal if and only if its vertex set equals `[x]_◇` for some `x : G`
with `3 ≤ Nat.card (diamondClass x)`. -/
theorem isMaximalDirectedCycle_iff {G : Type*} [Group G] {C : List G}
    (hC : IsDirectedCycle3 (directedPowerGraph G) C) :
    IsMaximalDirectedCycle (directedPowerGraph G) C ↔
      ∃ x : G, 3 ≤ Nat.card (diamondClass x) ∧ {v : G | v ∈ C} = diamondClass x := by
  refine ⟨fun ⟨_, hmax⟩ ↦ ?_, fun ⟨x, _, heq⟩ ↦ ⟨hC, fun C' hC' hsub ↦ ?_⟩⟩
  · let x := C.head hC.1.ne_nil; have hxC : x ∈ C := List.head_mem hC.1.ne_nil
    have hsub : {v : G | v ∈ C} ⊆ diamondClass x :=
      fun _ ↦ directedCycle_subset_diamondClass hC.1 hxC
    have hsup : diamondClass x ⊆ {v : G | v ∈ C} := fun y hy ↦ by
      by_contra hyC
      have hC'_nd : (C ++ [y]).Nodup := List.nodup_append.mpr ⟨hC.1.nodup, List.nodup_singleton y,
        fun _ ha _ hb hab ↦ hyC ((hab.trans (List.mem_singleton.mp hb)) ▸ ha)⟩
      have hC'_ch : (C ++ [y]).IsChain (directedPowerGraph G).Adj :=
        List.isChain_append.mpr ⟨hC.1.isChain, .singleton y, fun u ha v hb ↦ by
          have hu : C.getLast hC.1.ne_nil = u := by
            simpa [List.getLast?_eq_some_getLast hC.1.ne_nil] using ha
          have hv : y = v := by simpa using hb
          rw [← hu, ← hv]
          exact directedPowerGraph_diamondClass_complete (hsub (List.getLast_mem hC.1.ne_nil)) hy
            fun h ↦ hyC (h ▸ List.getLast_mem hC.1.ne_nil)⟩
      exact hmax (C ++ [y]) ⟨⟨by simp, hC'_nd, hC'_ch, by
        rw [List.getLast_append_singleton, List.head_append_of_ne_nil hC.1.ne_nil]
        exact directedPowerGraph_diamondClass_complete hy (diamondRel_refl x)
          fun h ↦ hyC (h ▸ hxC)⟩, by simp; have := hC.2; omega⟩
        ⟨fun _ hz ↦ List.mem_append_left [y] hz, fun hrev ↦ hyC (hrev (by simp))⟩
    have heq : {v : G | v ∈ C} = diamondClass x := Set.Subset.antisymm hsub hsup
    classical
    refine ⟨x, ?_, heq⟩
    rw [← heq, Nat.card_coe_set_eq, show ({v : G | v ∈ C} : Set G) = (C.toFinset : Set G) by
      ext; simp, Set.ncard_coe_finset, List.toFinset_card_of_nodup hC.1.nodup]; exact hC.2
  · obtain ⟨hsub_le, _, hyC', hyC⟩ := Set.ssubset_iff_exists.mp hsub
    exact hyC (heq.symm ▸ directedCycle_subset_diamondClass hC'.1
      (hsub_le (heq ▸ diamondRel_refl x : x ∈ {v : G | v ∈ C})) hyC')

/-- **Chapter 6 Remark**: in a finite group `G`, any directed cycle containing `x` has length at
most `Nat.totient (orderOf x)`. -/
theorem directedCycle_length_le_totient_of_mem {G : Type*} [Group G] [Finite G] {C : List G}
    (hC : IsDirectedCycle3 (directedPowerGraph G) C) {x : G} (hx : x ∈ C) :
    C.length ≤ Nat.totient (orderOf x) := by
  classical
  have hle := Set.ncard_le_ncard (fun y hy ↦ directedCycle_subset_diamondClass hC.1 hx
    (List.mem_toFinset.mp hy) : (C.toFinset : Set G) ⊆ diamondClass x) (Set.toFinite _)
  rwa [Set.ncard_coe_finset, List.toFinset_card_of_nodup hC.1.nodup, ← Nat.card_coe_set_eq,
    card_diamondClass_eq_totient] at hle

/-- Every `x : G` with `3 ≤ Nat.totient (orderOf x)` supports a maximal directed cycle of length
`Nat.totient (orderOf x)` in `directedPowerGraph G`. -/
theorem exists_maximalDirectedCycle_of_three_le_totient {G : Type*} [Group G] [Finite G]
    {x : G} (hx : 3 ≤ Nat.totient (orderOf x)) :
    ∃ C : List G, IsMaximalDirectedCycle (directedPowerGraph G) C ∧
      C.length = Nat.totient (orderOf x) := by
  classical
  let C : List G := ((Set.toFinite (diamondClass x)).toFinset).toList
  have hC_mem : ∀ y, y ∈ C ↔ y ∈ diamondClass x := fun y ↦ by simp [C]
  have hC_nd : C.Nodup := Finset.nodup_toList _
  have hC_len : C.length = Nat.totient (orderOf x) :=
    (list_length_eq_natCard_set hC_nd hC_mem).trans (card_diamondClass_eq_totient x)
  have hC_ne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hC_cyc : IsDirectedCycle3 (directedPowerGraph G) C :=
    ⟨⟨hC_ne, hC_nd, (hC_nd.imp_of_mem fun ha hb hne ↦ directedPowerGraph_diamondClass_complete
        ((hC_mem _).mp ha) ((hC_mem _).mp hb) hne).isChain,
      directedPowerGraph_diamondClass_complete ((hC_mem _).mp (List.getLast_mem hC_ne))
        ((hC_mem _).mp (List.head_mem hC_ne)) (list_getLast_ne_head hC_nd (by omega) hC_ne)⟩,
      hC_len ▸ hx⟩
  exact ⟨C, (isMaximalDirectedCycle_iff hC_cyc).mpr
    ⟨x, by rw [card_diamondClass_eq_totient]; exact hx, Set.ext hC_mem⟩, hC_len⟩

end MaximalDirectedCycles

end Papers.arxiv_2208_13042
