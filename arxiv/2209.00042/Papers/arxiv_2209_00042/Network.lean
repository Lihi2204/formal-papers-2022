module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fernando H. C. Dias, Lucia Williams, Brendan Mumey, and Alexandru I. Tomescu, "Minimum Flow
Decomposition in Graphs with Cycles using Integer Linear Programming", arXiv:2209.00042 (v1),
https://arxiv.org/abs/2209.00042. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Optimization.BigM.IntervalIndicator
public import TauCeti.Combinatorics.Network.Decomposition

/-!
# Flow Networks, Flow Decompositions, and Big-$M$ Product Linearization

Foundational definitions and structural theorems for Minimum Flow Decomposition (MFD) in directed
graphs with cycles, corresponding to Section 2 of Dias, Williams, Mumey, and Tomescu
(`arXiv:2209.00042v1`):

1. **Flow networks (`FlowNetwork`)**: finite weakly connected directed graphs `D : Digraph V` with
   unique source `s`, unique sink `t`, positive integer edge flows `f e > 0`, and flow conservation
   at every internal vertex `v ∉ {s, t}`, bridged to `TauCeti.Flow`.
2. **Walk, trail, path, and cycle decompositions (`FlowDecomposition`, `HasFDPC`, `HasFDT`,
   `HasFDW`, `HasExactFDPC`, `HasExactFDT`, `HasExactFDW`, `minFDPC`, `minFDT`, `minFDW`)**:
   positive integer weighted decompositions into `s`–`t` paths or cycles (`k`-FDPC),
   `s`–`t` trails (`k`-FDT), and `s`–`t` walks (`k`-FDW), exact-`k` variants, monotonicity in
   `k`, minimum decomposition sizes, and the doubling-search interval bound.
3. **Path–cycle decomposition bound (`exists_fdpc_le_card_edges`)**: universal existence of
   `k`-FDPC with `k ≤ |E|` via `TauCeti.exists_pathCycleDecomposition`.
4. **Big-$M$ product linearization (`SatisfiesProdLin`)**: exact equivalence for binary
   `x ∈ {0, 1}` when `w_i ≤ M` (`M = maxEdgeFlow N`).

## Main declarations

- `FlowNetwork`, `FlowNetwork.toFlow`, `FlowNetwork.maxEdgeFlow`, `FlowNetwork.totalEdgeFlow`
- `IsTrail`, `FlowDecomposition`, `HasFDPC`, `HasFDT`, `HasFDW`
- `HasExactFDPC`, `HasExactFDT`, `HasExactFDW`, `minFDPC`, `minFDT`, `minFDW`
- `exists_fdpc_le_card_edges`, `doubling_search_interval`
- `SatisfiesProdLin`, `satisfiesProdLin_iff_eq_mul`, `exists_satisfiesProdLin_iff`

## Source correspondence

- `main.tex` (`arXiv:2209.00042v1`): Section 2.
-/

@[expose] public section

open Finset Relation TauCeti

namespace Papers.arxiv_2209_00042

section FlowNetworkDef

/-- A flow network `G = (V, E, f)`: a finite weakly connected directed graph with a unique source
`s`, a unique sink `t`, positive integer edge flow values, and flow conservation at all
non-terminal vertices. -/
@[ext]
structure FlowNetwork (V : Type*) [Fintype V] where
  /-- Underlying directed graph. -/
  digraph : Digraph V
  /-- Decidability of adjacency. -/
  [decAdj : DecidableRel digraph.Adj]
  /-- Designated source vertex. -/
  source : V
  /-- Designated sink vertex. -/
  sink : V
  /-- Weak connectivity of the underlying graph. -/
  weaklyConnected : digraph.toSimpleGraphInclusive.Preconnected
  /-- `source` is the unique vertex with no incoming edges. -/
  source_unique : ∀ v : V, digraph.IsSource v ↔ v = source
  /-- `sink` is the unique vertex with no outgoing edges. -/
  sink_unique : ∀ v : V, digraph.IsSink v ↔ v = sink
  /-- Positive integer flow value on each directed edge. -/
  flow : Assignment digraph.AdjHom ℕ
  /-- Positivity of every edge flow value. -/
  flow_pos : ∀ ⦃u v : V⦄ (e : digraph.AdjHom u v), 0 < flow e
  /-- Conservation of flow at every non-terminal vertex. -/
  conserve : ∀ v : V, v ≠ source → v ≠ sink →
    excessAt (fun ⦃u v : V⦄ (e : digraph.AdjHom u v) ↦ (flow e : ℤ)) v = 0

/-- Decidable adjacency instance for the underlying digraph of a `FlowNetwork`. -/
instance instDecidableRelDigraphAdj {V : Type*} [Fintype V] (N : FlowNetwork V) :
    DecidableRel N.digraph.Adj :=
  N.decAdj

namespace FlowNetwork

variable {V : Type*} [Fintype V]

/-- Integer-valued edge assignment of a flow network. -/
def intFlow (N : FlowNetwork V) : Assignment N.digraph.AdjHom ℤ :=
  fun ⦃_ _⦄ e ↦ (N.flow e : ℤ)

theorem intFlow_def (N : FlowNetwork V) :
    N.intFlow = fun ⦃_ _⦄ (e : N.digraph.AdjHom _ _) ↦ (N.flow e : ℤ) := rfl

@[simp, grind =]
theorem intFlow_apply (N : FlowNetwork V) {u v : V} (e : N.digraph.AdjHom u v) :
    N.intFlow e = (N.flow e : ℤ) := rfl

theorem intFlow_nonneg (N : FlowNetwork V) : 0 ≤ N.intFlow :=
  fun _ _ _ ↦ Int.natCast_nonneg _

theorem intFlow_pos (N : FlowNetwork V) {u v : V} (e : N.digraph.AdjHom u v) : 0 < N.intFlow e :=
  Int.natCast_pos.mpr (N.flow_pos e)

/-- The designated source has no incoming edges. -/
theorem isSource_source (N : FlowNetwork V) : N.digraph.IsSource N.source :=
  (N.source_unique N.source).mpr rfl

/-- The designated sink has no outgoing edges. -/
theorem isSink_sink (N : FlowNetwork V) : N.digraph.IsSink N.sink :=
  (N.sink_unique N.sink).mpr rfl

/-- In a flow network with at least one edge, the source and sink are distinct. -/
theorem source_ne_sink_of_nonempty_edge (N : FlowNetwork V)
    (hedge : Nonempty (Σ u v : V, N.digraph.AdjHom u v)) : N.source ≠ N.sink := by
  rintro hst
  obtain ⟨u, v, e⟩ := hedge
  have hclosed : ∀ x : V, ReflTransGen N.digraph.Adj N.source x →
      ∀ y : V, N.digraph.Adj x y → y = N.source := by
    intro x hx y hxy
    have hsy : ReflTransGen N.digraph.Adj N.source y := hx.tail hxy
    rw [hst] at hsy
    exact (N.isSink_sink.eq_of_reflTransGen hsy).trans hst.symm
  have hwalk : ∀ a b : V, N.digraph.toSimpleGraphInclusive.Walk a b →
      a = N.source → b = N.source := by
    intro a b w
    induction w with
    | nil => exact fun h ↦ h
    | @cons a b _ hadj _ ih =>
      intro hx
      subst hx
      rcases hadj.2 with hxy | hyx
      · exact ih (hclosed N.source .refl b hxy)
      · exact absurd hyx (N.isSource_source b)
  obtain ⟨p⟩ := N.weaklyConnected N.source u
  have hu : u = N.source := hwalk N.source u p rfl
  rw [hu] at e
  have hv : v = N.source := hclosed N.source .refl v e.down
  exact N.isSource_source N.source (hv ▸ e.down)

/-- Every flow network induces a canonical `TauCeti.Flow`. -/
def toFlow (N : FlowNetwork V) : Flow N.intFlow N.source N.sink where
  toFun := N.intFlow
  mem_Icc := ⟨N.intFlow_nonneg, le_rfl⟩
  conserve := N.conserve
  excessAt_sink_nonneg := by
    by_cases hst : N.source = N.sink
    · have hsum_eq :
          (∑ v : V, excessAt (fun ⦃u w : V⦄ (e : N.digraph.AdjHom u w) ↦ (N.flow e : ℤ)) v) =
            0 :=
        sum_excessAt N.intFlow
      rw [Fintype.sum_eq_single N.sink (fun v hv ↦ N.conserve v (hst ▸ hv) hv)] at hsum_eq
      exact hsum_eq.ge
    · have hsrc : excessAt N.intFlow N.source = -excessAt N.intFlow N.sink :=
        excessAt_source_eq_neg_sink N.intFlow N.conserve
      have hin : ∀ w (e : N.digraph.AdjHom w N.source), N.intFlow e = 0 :=
        fun w e ↦ absurd e.down (N.isSource_source w)
      have hnonpos : excessAt N.intFlow N.source ≤ 0 :=
        excessAt_nonpos_of_nonneg_of_forall_in_eq_zero N.intFlow_nonneg hin
      omega

@[simp]
theorem toFlow_toFun (N : FlowNetwork V) : N.toFlow.toFun = N.intFlow := rfl

/-- Maximum edge flow value `\overline{w} = \max_{(u,v) \in E} f_{uv}` (0 if `E` is empty). -/
def maxEdgeFlow (N : FlowNetwork V) : ℕ :=
  Finset.univ.sup fun a : Σ u v : V, N.digraph.AdjHom u v ↦ N.flow a.2.2

theorem maxEdgeFlow_def (N : FlowNetwork V) :
    N.maxEdgeFlow =
      Finset.univ.sup (fun a : Σ u v : V, N.digraph.AdjHom u v ↦ N.flow a.2.2) := rfl

theorem le_maxEdgeFlow (N : FlowNetwork V) {u v : V} (e : N.digraph.AdjHom u v) :
    N.flow e ≤ N.maxEdgeFlow :=
  Finset.le_sup (f := fun a : Σ u v : V, N.digraph.AdjHom u v ↦ N.flow a.2.2)
    (Finset.mem_univ ⟨u, v, e⟩)

theorem maxEdgeFlow_pos_of_nonempty (N : FlowNetwork V)
    (hedge : Nonempty (Σ u v : V, N.digraph.AdjHom u v)) : 0 < N.maxEdgeFlow := by
  obtain ⟨u, v, e⟩ := hedge
  exact lt_of_lt_of_le (N.flow_pos e) (N.le_maxEdgeFlow e)

/-- Total edge flow `\sum_{(u,v) \in E} f_{uv}`. -/
def totalEdgeFlow (N : FlowNetwork V) : ℕ :=
  ∑ a : Σ u v : V, N.digraph.AdjHom u v, N.flow a.2.2

theorem totalEdgeFlow_def (N : FlowNetwork V) :
    N.totalEdgeFlow = ∑ a : Σ u v : V, N.digraph.AdjHom u v, N.flow a.2.2 := rfl

theorem le_totalEdgeFlow (N : FlowNetwork V) {u v : V} (e : N.digraph.AdjHom u v) :
    N.flow e ≤ N.totalEdgeFlow :=
  Finset.single_le_sum (f := fun a : Σ u v : V, N.digraph.AdjHom u v ↦ N.flow a.2.2)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨u, v, e⟩)

/-- In any flow network, every vertex is reachable from the source along directed edges. -/
theorem reachable_from_source (N : FlowNetwork V) (v : V) :
    ReflTransGen N.digraph.Adj N.source v := by
  classical
  let R : Finset V := Finset.univ.filter fun x ↦ ReflTransGen N.digraph.Adj N.source x
  suffices hR : R = Finset.univ by
    have hv : v ∈ R := hR ▸ Finset.mem_univ v
    exact (Finset.mem_filter.mp hv).2
  by_contra hne
  obtain ⟨z, _, hz_not⟩ := Finset.exists_of_ssubset (ssubset_univ_iff.mpr hne)
  have hsR : N.source ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
  have hno_out : ∀ ⦃x y : V⦄, N.digraph.AdjHom x y → x ∈ R → y ∈ R := by
    intro x y e hx
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.tail e.down⟩
  have hsum_out : arrowSum N.intFlow R Rᶜ = 0 :=
    arrowSum_compl_eq_zero_of_forall_mem N.intFlow hno_out
  have hsum_exc : ∑ x ∈ Rᶜ, excessAt N.intFlow x =
      arrowSum N.intFlow R Rᶜ - arrowSum N.intFlow Rᶜ R := by
    simpa only [compl_compl] using sum_excessAt_eq_arrowSum_sub N.intFlow Rᶜ
  have hnonneg : 0 ≤ ∑ x ∈ Rᶜ, excessAt N.intFlow x := by
    refine Finset.sum_nonneg fun x hx ↦ ?_
    have hxs : x ≠ N.source := fun h ↦ (Finset.mem_compl.mp hx) (h ▸ hsR)
    by_cases hxt : x = N.sink
    · subst hxt; exact N.toFlow.excessAt_sink_nonneg
    · exact (N.conserve x hxs hxt).ge
  have hin_zero : arrowSum N.intFlow Rᶜ R = 0 := by
    have hnonneg' : 0 ≤ arrowSum N.intFlow Rᶜ R :=
      arrowSum_nonneg N.intFlow_nonneg Rᶜ R
    omega
  have hno_in : ∀ ⦃x y : V⦄, N.digraph.AdjHom x y → x ∉ R → y ∉ R := by
    intro x y e hx hy
    have hle : N.intFlow e ≤ arrowSum N.intFlow Rᶜ R :=
      apply_le_arrowSum N.intFlow_nonneg (Finset.mem_compl.mpr hx) hy e
    have hpos := N.intFlow_pos e
    omega
  obtain ⟨w⟩ := N.weaklyConnected N.source z
  have hw : ∀ a b : V, N.digraph.toSimpleGraphInclusive.Walk a b → a ∈ R → b ∈ R := by
    intro a b w'
    induction w' with
    | nil => exact fun h ↦ h
    | @cons a b _ hadj _ ih =>
      intro ha
      rcases hadj.2 with hab' | hba'
      · exact ih (hno_out ⟨hab'⟩ ha)
      · exact ih (by_contra fun hbR ↦ hno_in ⟨hba'⟩ hbR ha)
  exact hz_not (hw N.source z w hsR)

end FlowNetwork

end FlowNetworkDef

section DecompositionDefs

/-- A directed walk is a *trail* if it traverses no directed edge more than once. -/
def IsTrail {V : Type*} {D : Digraph V} {a b : V} (p : ArrowWalk D.AdjHom a b) : Prop :=
  p.arrows.Nodup

theorem isTrail_def {V : Type*} {D : Digraph V} {a b : V} (p : ArrowWalk D.AdjHom a b) :
    IsTrail p = p.arrows.Nodup := rfl

@[simp, grind =]
theorem isTrail_iff {V : Type*} {D : Digraph V} {a b : V} (p : ArrowWalk D.AdjHom a b) :
    IsTrail p ↔ p.arrows.Nodup := Iff.rfl

theorem isTrail_of_isPath {V : Type*} {D : Digraph V} {a b : V} {p : ArrowWalk D.AdjHom a b}
    (hp : p.IsPath) : IsTrail p := hp.nodup_arrows

theorem isTrail_of_isCycle {V : Type*} {D : Digraph V} {a : V} {c : ArrowWalk D.AdjHom a a}
    (hc : c.IsCycle) : IsTrail c := hc.nodup_arrows

variable {V : Type*} [Fintype V]

/-- A `k`-flow decomposition `(W, w)` of a flow network `N`: `k` walks `W_1, ..., W_k` with
positive integer weights
`w_1, ..., w_k` fitting every edge's flow. -/
structure FlowDecomposition (N : FlowNetwork V) (k : ℕ) where
  /-- Component walks, each carrying its start vertex, end vertex, and `ArrowWalk`. -/
  walks : Fin k → Σ a b : V, ArrowWalk N.digraph.AdjHom a b
  /-- Positive integer weights associated with the walks. -/
  weights : Fin k → ℕ
  /-- Positivity of every component weight. -/
  weights_pos : ∀ i : Fin k, 0 < weights i
  /-- Flow conservation fit `\sum_i w_i W_i(u,v) = f_{uv}` on every directed edge. -/
  sum_eq : (∑ i : Fin k, walkAssignment (walks i).2.2 (weights i : ℤ)) = N.intFlow

/-- `k`-Flow Decomposition into Paths or Cycles (`k`-FDPC, ):
`N` admits a flow decomposition of size `m ≤ k` where every element is either an `s`–`t` path or
a cycle. -/
def HasFDPC (N : FlowNetwork V) (k : ℕ) : Prop :=
  ∃ m ≤ k, ∃ D : FlowDecomposition N m, ∀ i : Fin m,
    match D.walks i with
    | ⟨a, b, w⟩ =>
      (a = N.source ∧ b = N.sink ∧ w.IsPath) ∨
      (∃ h : a = b, (h ▸ w).IsCycle)

/-- `k`-Flow Decomposition into Trails (`k`-FDT, ):
`N` admits a flow decomposition of size `m ≤ k` where every element is an `s`–`t` trail. -/
def HasFDT (N : FlowNetwork V) (k : ℕ) : Prop :=
  ∃ m ≤ k, ∃ D : FlowDecomposition N m, ∀ i : Fin m,
    (D.walks i).1 = N.source ∧ (D.walks i).2.1 = N.sink ∧ IsTrail (D.walks i).2.2

/-- `k`-Flow Decomposition into Walks (`k`-FDW, ):
`N` admits a flow decomposition of size `m ≤ k` where every element is an `s`–`t` walk. -/
def HasFDW (N : FlowNetwork V) (k : ℕ) : Prop :=
  ∃ m ≤ k, ∃ D : FlowDecomposition N m, ∀ i : Fin m,
    (D.walks i).1 = N.source ∧ (D.walks i).2.1 = N.sink

theorem hasFDPC_iff (N : FlowNetwork V) (k : ℕ) :
    HasFDPC N k ↔ ∃ m ≤ k, ∃ D : FlowDecomposition N m, ∀ i : Fin m,
      match D.walks i with
      | ⟨a, b, w⟩ =>
        (a = N.source ∧ b = N.sink ∧ w.IsPath) ∨
        (∃ h : a = b, (h ▸ w).IsCycle) := Iff.rfl

theorem hasFDT_iff (N : FlowNetwork V) (k : ℕ) :
    HasFDT N k ↔ ∃ m ≤ k, ∃ D : FlowDecomposition N m, ∀ i : Fin m,
      (D.walks i).1 = N.source ∧ (D.walks i).2.1 = N.sink ∧ IsTrail (D.walks i).2.2 := Iff.rfl

theorem hasFDW_iff (N : FlowNetwork V) (k : ℕ) :
    HasFDW N k ↔ ∃ m ≤ k, ∃ D : FlowDecomposition N m, ∀ i : Fin m,
      (D.walks i).1 = N.source ∧ (D.walks i).2.1 = N.sink := Iff.rfl

/-- Exact-`k` flow decomposition into paths or cycles:
`N` admits a flow decomposition of size exactly `k` into `s`–`t` paths or directed cycles. -/
def HasExactFDPC (N : FlowNetwork V) (k : ℕ) : Prop :=
  ∃ D : FlowDecomposition N k, ∀ i : Fin k,
    match D.walks i with
    | ⟨a, b, w⟩ =>
      (a = N.source ∧ b = N.sink ∧ w.IsPath) ∨
      (∃ h : a = b, (h ▸ w).IsCycle)

theorem hasExactFDPC_def (N : FlowNetwork V) (k : ℕ) :
    HasExactFDPC N k =
      (∃ D : FlowDecomposition N k, ∀ i : Fin k,
        match D.walks i with
        | ⟨a, b, w⟩ =>
          (a = N.source ∧ b = N.sink ∧ w.IsPath) ∨
          (∃ h : a = b, (h ▸ w).IsCycle)) := rfl

theorem hasExactFDPC_iff (N : FlowNetwork V) (k : ℕ) :
    HasExactFDPC N k ↔
      ∃ D : FlowDecomposition N k, ∀ i : Fin k,
        match D.walks i with
        | ⟨a, b, w⟩ =>
          (a = N.source ∧ b = N.sink ∧ w.IsPath) ∨
          (∃ h : a = b, (h ▸ w).IsCycle) := Iff.rfl

/-- Exact-`k` flow decomposition into `s`–`t` trails. -/
def HasExactFDT (N : FlowNetwork V) (k : ℕ) : Prop :=
  ∃ D : FlowDecomposition N k, ∀ i : Fin k,
    (D.walks i).1 = N.source ∧ (D.walks i).2.1 = N.sink ∧ IsTrail (D.walks i).2.2

theorem hasExactFDT_def (N : FlowNetwork V) (k : ℕ) :
    HasExactFDT N k =
      (∃ D : FlowDecomposition N k, ∀ i : Fin k,
        (D.walks i).1 = N.source ∧ (D.walks i).2.1 = N.sink ∧ IsTrail (D.walks i).2.2) := rfl

theorem hasExactFDT_iff (N : FlowNetwork V) (k : ℕ) :
    HasExactFDT N k ↔
      ∃ D : FlowDecomposition N k, ∀ i : Fin k,
        (D.walks i).1 = N.source ∧ (D.walks i).2.1 = N.sink ∧ IsTrail (D.walks i).2.2 := Iff.rfl

/-- Exact-`k` flow decomposition into `s`–`t` walks. -/
def HasExactFDW (N : FlowNetwork V) (k : ℕ) : Prop :=
  ∃ D : FlowDecomposition N k, ∀ i : Fin k,
    (D.walks i).1 = N.source ∧ (D.walks i).2.1 = N.sink

theorem hasExactFDW_def (N : FlowNetwork V) (k : ℕ) :
    HasExactFDW N k =
      (∃ D : FlowDecomposition N k, ∀ i : Fin k,
        (D.walks i).1 = N.source ∧ (D.walks i).2.1 = N.sink) := rfl

theorem hasExactFDW_iff (N : FlowNetwork V) (k : ℕ) :
    HasExactFDW N k ↔
      ∃ D : FlowDecomposition N k, ∀ i : Fin k,
        (D.walks i).1 = N.source ∧ (D.walks i).2.1 = N.sink := Iff.rfl

theorem HasFDPC.mono {N : FlowNetwork V} {k k' : ℕ} (hkk' : k ≤ k') (h : HasFDPC N k) :
    HasFDPC N k' :=
  let ⟨m, hm, D, hD⟩ := h
  ⟨m, hm.trans hkk', D, hD⟩

theorem HasFDT.mono {N : FlowNetwork V} {k k' : ℕ} (hkk' : k ≤ k') (h : HasFDT N k) :
    HasFDT N k' :=
  let ⟨m, hm, D, hD⟩ := h
  ⟨m, hm.trans hkk', D, hD⟩

theorem HasFDW.mono {N : FlowNetwork V} {k k' : ℕ} (hkk' : k ≤ k') (h : HasFDW N k) :
    HasFDW N k' :=
  let ⟨m, hm, D, hD⟩ := h
  ⟨m, hm.trans hkk', D, hD⟩

/-- Every `k`-FDT is a `k`-FDW. -/
theorem hasFDW_of_hasFDT {N : FlowNetwork V} {k : ℕ} (h : HasFDT N k) : HasFDW N k :=
  let ⟨m, hm, D, hD⟩ := h
  ⟨m, hm, D, fun i ↦ ⟨(hD i).1, (hD i).2.1⟩⟩

/-- Doubling / exponential search invariant (Section 2.2): if a monotone decomposition predicate `P`
is infeasible at `k` and feasible at `2 * k`, then any minimum feasible size `k*` lies in
`(k, 2 * k]`. -/
theorem doubling_search_interval (P : ℕ → Prop) (hmono : ∀ {a b}, a ≤ b → P a → P b)
    {k kStar : ℕ} (hnot : ¬ P k) (hmin : P kStar)
    (hle : ∀ m, P m → kStar ≤ m) (h2k : P (2 * k)) :
    k < kStar ∧ kStar ≤ 2 * k := by
  refine ⟨?_, hle (2 * k) h2k⟩
  by_contra hle_k
  exact hnot (hmono (not_lt.mp hle_k) hmin)

/-- Minimum size of a flow decomposition into `s`–`t` paths or cycles (`\min k`-FDPC,
Definition 4, ; `0` if infeasible, though always feasible). -/
noncomputable def minFDPC (N : FlowNetwork V) : ℕ :=
  sInf {k : ℕ | HasFDPC N k}

theorem minFDPC_def (N : FlowNetwork V) : minFDPC N = sInf {k : ℕ | HasFDPC N k} := rfl

/-- Minimum size of a flow decomposition into `s`–`t` trails (`\min k`-FDT, Definition 4,
; `0` if no trail decomposition exists). -/
noncomputable def minFDT (N : FlowNetwork V) : ℕ :=
  sInf {k : ℕ | HasFDT N k}

theorem minFDT_def (N : FlowNetwork V) : minFDT N = sInf {k : ℕ | HasFDT N k} := rfl

/-- Minimum size of a flow decomposition into `s`–`t` walks (`\min k`-FDW, Definition 4,
; `0` if infeasible, though always feasible). -/
noncomputable def minFDW (N : FlowNetwork V) : ℕ :=
  sInf {k : ℕ | HasFDW N k}

theorem minFDW_def (N : FlowNetwork V) : minFDW N = sInf {k : ℕ | HasFDW N k} := rfl

theorem minFDPC_le {N : FlowNetwork V} {k : ℕ} (hk : HasFDPC N k) : minFDPC N ≤ k :=
  Nat.sInf_le hk

theorem hasFDPC_minFDPC {N : FlowNetwork V} (h : ∃ k, HasFDPC N k) : HasFDPC N (minFDPC N) :=
  Nat.sInf_mem (s := {k : ℕ | HasFDPC N k}) h

theorem minFDT_le {N : FlowNetwork V} {k : ℕ} (hk : HasFDT N k) : minFDT N ≤ k :=
  Nat.sInf_le hk

theorem hasFDT_minFDT {N : FlowNetwork V} (h : ∃ k, HasFDT N k) : HasFDT N (minFDT N) :=
  Nat.sInf_mem (s := {k : ℕ | HasFDT N k}) h

theorem minFDW_le {N : FlowNetwork V} {k : ℕ} (hk : HasFDW N k) : minFDW N ≤ k :=
  Nat.sInf_le hk

theorem hasFDW_minFDW {N : FlowNetwork V} (h : ∃ k, HasFDW N k) : HasFDW N (minFDW N) :=
  Nat.sInf_mem (s := {k : ℕ | HasFDW N k}) h

/-- Whenever a trail decomposition exists, `\min k`-FDW is at most `\min k`-FDT. -/
theorem minFDW_le_minFDT {N : FlowNetwork V} (h : ∃ k, HasFDT N k) : minFDW N ≤ minFDT N :=
  minFDW_le (hasFDW_of_hasFDT (hasFDT_minFDT h))

end DecompositionDefs

section PathCycleBoundAndWalkHelpers

lemma list_sum_map_eq_sum_fin {α M : Type*} [AddCommMonoid M] (L : List α) (f : α → M) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i.1] := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]

theorem walkAssignment_eq_count {V : Type*} [DecidableEq V] {D : Digraph V} {u v : V}
    (p : ArrowWalk D.AdjHom u v) (w : ℤ) {a b : V} (e : D.AdjHom a b) :
    walkAssignment p w e = w * ((p.arrows.count ⟨a, b, e⟩ : ℕ) : ℤ) := by
  classical
  rw [walkAssignment_apply, nsmul_eq_mul, mul_comm]
  convert rfl

theorem mem_vertices_of_mem_arrows {V : Type*} {D : Digraph V} {u v : V}
    (p : ArrowWalk D.AdjHom u v) {a b : V} {e : D.AdjHom a b}
    (h : (⟨a, b, e⟩ : Σ x y : V, D.AdjHom x y) ∈ p.arrows) :
    a ∈ p.vertices ∧ b ∈ p.vertices := by
  induction p with
  | nil => simp at h
  | @cons y z q e₀ ih =>
    change ArrowWalk D.AdjHom u y at q
    change D.AdjHom y z at e₀
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at h
    rw [ArrowWalk.vertices_cons, List.concat_eq_append]
    rcases h with h | h
    · obtain ⟨ha, hb⟩ := ih h
      exact ⟨List.mem_append_left _ ha, List.mem_append_left _ hb⟩
    · rcases h with ⟨rfl, rfl, _⟩
      exact ⟨List.mem_append_left _ (by simp), List.mem_append_right _ (by simp)⟩

/-- Every flow network `N` admits a flow decomposition into at most `|E|` `s`–`t` paths or
cycles. -/
theorem exists_fdpc_le_card_edges {V : Type*} [Fintype V] (N : FlowNetwork V) :
    HasFDPC N (Fintype.card (Σ u v : V, N.digraph.AdjHom u v)) := by
  classical
  obtain ⟨D, _, _, hlen⟩ :=
    exists_pathCycleDecomposition (f := N.intFlow) ⊤ N.intFlow_nonneg
      fun _ _ _ ↦ AddSubgroup.mem_top _
  let LP : List ((Σ a b : V, ArrowWalk N.digraph.AdjHom a b) × ℕ) :=
    D.paths.map fun p ↦ (⟨p.source, p.target, p.walk⟩, p.weight.toNat)
  let LC : List ((Σ a b : V, ArrowWalk N.digraph.AdjHom a b) × ℕ) :=
    D.cycles.map fun c ↦ (⟨c.base, c.base, c.walk⟩, c.weight.toNat)
  let L := LP ++ LC
  have hm : L.length ≤ Fintype.card (Σ u v : V, N.digraph.AdjHom u v) := by
    simp only [L, LP, LC, List.length_append, List.length_map]
    exact hlen.trans (Finset.card_filter_le _ _)
  let walks : Fin L.length → Σ a b : V, ArrowWalk N.digraph.AdjHom a b := fun i ↦ L[i.1].1
  let weights : Fin L.length → ℕ := fun i ↦ L[i.1].2
  have hw_pos : ∀ i : Fin L.length, 0 < weights i := by
    intro i
    have hmem : L[i.1] ∈ L := List.getElem_mem i.isLt
    rcases List.mem_append.mp hmem with hP | hC
    · obtain ⟨p, hp, hp_eq⟩ := List.mem_map.mp hP
      have hpos := D.weight_pos_of_mem_paths p hp
      dsimp only [weights]
      rw [← hp_eq]
      omega
    · obtain ⟨c, hc, hc_eq⟩ := List.mem_map.mp hC
      have hpos := D.weight_pos_of_mem_cycles c hc
      dsimp only [weights]
      rw [← hc_eq]
      omega
  have hsum : (∑ i : Fin L.length, walkAssignment (walks i).2.2 (weights i : ℤ)) = N.intFlow := by
    rw [← list_sum_map_eq_sum_fin L (fun x ↦ walkAssignment x.1.2.2 (x.2 : ℤ))]
    rw [List.map_append, List.sum_append]
    have hp_sum : (LP.map fun x ↦ walkAssignment x.1.2.2 (x.2 : ℤ)).sum = D.pathAssignment := by
      rw [PathCycleDecomposition.pathAssignment_def]
      simp only [LP, List.map_map]
      congr 1
      refine List.map_congr_left fun p hp ↦ ?_
      have hw_nonneg : (0 : ℤ) ≤ p.weight := (D.weight_pos_of_mem_paths p hp).le
      rw [Function.comp_apply, Int.toNat_of_nonneg hw_nonneg, WeightedWalk.assignment_def]
    have hc_sum : (LC.map fun x ↦ walkAssignment x.1.2.2 (x.2 : ℤ)).sum = D.cycleAssignment := by
      rw [PathCycleDecomposition.cycleAssignment_def]
      simp only [LC, List.map_map]
      congr 1
      refine List.map_congr_left fun c hc ↦ ?_
      have hw_nonneg : (0 : ℤ) ≤ c.weight := (D.weight_pos_of_mem_cycles c hc).le
      rw [Function.comp_apply, Int.toNat_of_nonneg hw_nonneg, WeightedClosedWalk.assignment_def]
    rw [hp_sum, hc_sum, D.pathAssignment_add_cycleAssignment]
  refine ⟨L.length, hm, ⟨walks, weights, hw_pos, hsum⟩, fun i ↦ ?_⟩
  have hmem : L[i.1] ∈ L := List.getElem_mem i.isLt
  rcases List.mem_append.mp hmem with hP | hC
  · obtain ⟨p, hp, hp_eq⟩ := List.mem_map.mp hP
    left
    rw [← hp_eq]
    exact ⟨D.source_eq_of_mem_paths (f := N.toFlow) hp,
      D.target_eq_of_mem_paths (f := N.toFlow) hp, D.isPath_walk p hp⟩
  · obtain ⟨c, hc, hc_eq⟩ := List.mem_map.mp hC
    right
    rw [← hc_eq]
    exact ⟨rfl, D.isCycle_walk c hc⟩

end PathCycleBoundAndWalkHelpers

section BigMProductLinearization

/-- Big-`M` linearization constraints `\eqref{eq:flow_lin_b}`–`\eqref{eq:flow_lin_d}` for the
product `π = x * w` of a binary variable `x ∈ {0, 1}` and an integer weight `w`. -/
def SatisfiesProdLin (M x w π : ℤ) : Prop :=
  Optimization.IsBinary (x : ℝ) ∧
  π ≤ M * x ∧
  π ≤ w ∧
  π ≥ w - (1 - x) * M

theorem satisfiesProdLin_def (M x w π : ℤ) :
    SatisfiesProdLin M x w π =
      (Optimization.IsBinary (x : ℝ) ∧ π ≤ M * x ∧ π ≤ w ∧ π ≥ w - (1 - x) * M) := rfl

@[simp, grind =]
theorem satisfiesProdLin_iff (M x w π : ℤ) :
    SatisfiesProdLin M x w π ↔
      Optimization.IsBinary (x : ℝ) ∧ π ≤ M * x ∧ π ≤ w ∧ π ≥ w - (1 - x) * M := Iff.rfl

/-- Under `0 ≤ π` and `0 ≤ w ≤ M` with binary `x`, `SatisfiesProdLin M x w π` holds if and only
if `x ∈ {0, 1}` and `π = x * w` (Remark 1, ). -/
theorem satisfiesProdLin_iff_eq_mul {M x w π : ℤ} (hpi : 0 ≤ π) (hw0 : 0 ≤ w) (hwM : w ≤ M) :
    SatisfiesProdLin M x w π ↔ Optimization.IsBinary (x : ℝ) ∧ π = x * w := by
  rw [satisfiesProdLin_iff]
  constructor
  · rintro ⟨hx, h1, h2, h3⟩
    refine ⟨hx, ?_⟩
    rcases hx with hx0 | hx1
    · have hx' : x = 0 := Int.cast_eq_zero.mp hx0
      subst hx'; omega
    · have hx' : x = 1 := by exact_mod_cast hx1
      subst hx'; omega
  · rintro ⟨hx, rfl⟩
    refine ⟨hx, ?_, ?_, ?_⟩
    · rcases hx with hx0 | hx1
      · have hx' : x = 0 := Int.cast_eq_zero.mp hx0
        subst hx'; simp
      · have hx' : x = 1 := by exact_mod_cast hx1
        subst hx'; simpa using hwM
    · rcases hx with hx0 | hx1
      · have hx' : x = 0 := Int.cast_eq_zero.mp hx0
        subst hx'; simpa using hw0
      · have hx' : x = 1 := by exact_mod_cast hx1
        subst hx'; simp
    · rcases hx with hx0 | hx1
      · have hx' : x = 0 := Int.cast_eq_zero.mp hx0
        subst hx'; omega
      · have hx' : x = 1 := by exact_mod_cast hx1
        subst hx'; simp

/-- Existential linearization equivalence for `\eqref{int_lin2}`: for any `M` with
`∀ i, w i ≤ M`, there exist `π ≥ 0` satisfying `\eqref{eq:flow_lin_b}`–`\eqref{eq:flow_lin_d}` if
and only if `π u v e i = x u v e i * w i` (Remark 1, ). -/
theorem exists_satisfiesProdLin_iff {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ) (M : ℤ)
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (hx_bin : ∀ i u v (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x i e : ℤ) : ℝ))
    (hw_pos : ∀ i, 0 < w i) (hw_le : ∀ i, w i ≤ M) :
    ∃ π : Fin k → Assignment N.digraph.AdjHom ℤ,
      (∀ i u v (e : N.digraph.AdjHom u v), 0 ≤ π i e) ∧
      (∀ i u v (e : N.digraph.AdjHom u v), SatisfiesProdLin M (x i e) (w i) (π i e)) ∧
      (∀ i u v (e : N.digraph.AdjHom u v), π i e = x i e * w i) := by
  refine ⟨fun i ⦃u v⦄ e ↦ x i e * w i, fun i u v e ↦ ?_, fun i u v e ↦ ?_, fun _ _ _ _ ↦ rfl⟩
  · rcases hx_bin i u v e with hx0 | hx1
    · have hx' : x i e = 0 := Int.cast_eq_zero.mp hx0
      simp [hx']
    · have hx' : x i e = 1 := by exact_mod_cast hx1
      simp only [hx', one_mul]
      exact (hw_pos i).le
  · refine (satisfiesProdLin_iff_eq_mul ?_ (hw_pos i).le (hw_le i)).mpr ⟨hx_bin i u v e, rfl⟩
    rcases hx_bin i u v e with hx0 | hx1
    · have hx' : x i e = 0 := Int.cast_eq_zero.mp hx0
      simp [hx']
    · have hx' : x i e = 1 := by exact_mod_cast hx1
      simp only [hx', one_mul]
      exact (hw_pos i).le

end BigMProductLinearization

end Papers.arxiv_2209_00042
