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

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2202_04113.Cards

import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Section 4: Many-to-Many `k`-Disjoint Covering Paths (Definitions, Completeness, Card Complexity)

This module formalizes the general graph problem, physical card deployments, deterministic
verifier predicates, perfect completeness, and card complexity of Section 4 (`main.tex:352-357`)
of Hart and McGinnis (`arXiv:2202.04113`), which also directly instantiates to Flow Free
(Section 3):

- `TerminalPairs G k`: `k ≥ 1` pairs of distinct source and sink vertices (`2k` distinct terminals).
- `PairedDPC G inst` and `UnpairedDPC G inst`: vertex-disjoint covering path systems.
- `pairedDPC_one_iff_isHamiltonian` and `unpairedDPC_one_iff_isHamiltonian`: equivalence of the
  `k = 1` case with `SimpleGraph.Walk.IsHamiltonian` (`main.tex:354`).
- `DPCDeployment G k`: raw physical Type I (`CardStack k`) and Type II (`CardStack (|V| - k)`)
  deployments on every edge, plus honest prover deployments (`honestUnpairedDeployment`,
  `honestPairedDeployment`).
- Deterministic verifier predicates for paired (`pairedDPCAccepts`) and unpaired
  (`unpairedDPCAccepts`) protocols, plus the literal row-only global check
  (`dpcLiteralRowGlobalAccepts`, `main.tex:303`) for the Flow Free formalization note.
- **Perfect Completeness**: `unpairedDPC_perfect_completeness`, `pairedDPC_perfect_completeness`.
- **Card Complexity (`main.tex:356`)**: exact edge-deployed card identity
  `dpcEncodingCards_eq` (`(|E|) * |V|`, where `k + (|V| - k) = |V|`) and `Θ(|E||V|)` bounds.

Perfect soundness lives in `Papers.arxiv_2202_04113.DisjointPathCoverSoundness`, and the
probabilistic transcripts, simulators, and zero-knowledge proofs live in
`Papers.arxiv_2202_04113.DisjointPathCoverZK`.
-/

public section

namespace Papers.arxiv_2202_04113

open SimpleGraph

/-! ### Problem Instances and Solutions -/

/-- A many-to-many `k`-disjoint covering path instance on a simple graph `G`:
`k ≥ 1` source vertices `src : Fin k → V` and `k` sink vertices `snk : Fin k → V` that are
collectively pairwise distinct (`2k` distinct terminal vertices). -/
@[ext]
structure TerminalPairs {V : Type*} (G : SimpleGraph V) (k : ℕ) : Type _ where
  /-- At least one terminal pair. -/
  hk : 1 ≤ k
  /-- Source (first terminal) of each pair. -/
  src : Fin k → V
  /-- Sink (second terminal) of each pair. -/
  snk : Fin k → V
  /-- Sources are pairwise distinct. -/
  src_injective : Function.Injective src
  /-- Sinks are pairwise distinct. -/
  snk_injective : Function.Injective snk
  /-- Sources and sinks are disjoint. -/
  src_ne_snk : ∀ i j : Fin k, src i ≠ snk j

/-- Predicate that a vertex `v` is one of the `2k` terminal vertices. -/
def TerminalPairs.IsTerminal {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (inst : TerminalPairs G k) (v : V) : Prop :=
  (∃ i : Fin k, inst.src i = v) ∨ (∃ j : Fin k, inst.snk j = v)

/-- Characterization of `TerminalPairs.IsTerminal`. -/
theorem TerminalPairs.isTerminal_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (inst : TerminalPairs G k) (v : V) :
    inst.IsTerminal v ↔ (∃ i : Fin k, inst.src i = v) ∨ (∃ j : Fin k, inst.snk j = v) := by
  rfl

instance {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (inst : TerminalPairs G k) (v : V) : Decidable (inst.IsTerminal v) :=
  decidable_of_iff _ (inst.isTerminal_iff v).symm

/-- Any instance of `TerminalPairs G k` on a finite type `V` satisfies `2 * k ≤ Fintype.card V`. -/
theorem TerminalPairs.two_mul_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (inst : TerminalPairs G k) : 2 * k ≤ Fintype.card V := by
  let f : Fin k ⊕ Fin k → V := Sum.elim inst.src inst.snk
  have hf : Function.Injective f := by
    intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (inst.src_injective hab)
      | inr j => exact (inst.src_ne_snk i j hab).elim
    | inr i =>
      cases b with
      | inl j => exact (inst.src_ne_snk j i hab.symm).elim
      | inr j => exact congrArg Sum.inr (inst.snk_injective hab)
  have hle := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_sum, Fintype.card_fin] at hle
  omega

/-- A solution to the **unpaired** many-to-many `k`-disjoint covering path problem:
a bijection `perm : Equiv.Perm (Fin k)` and `k` vertex-disjoint simple paths connecting
`src i` to `snk (perm i)` that collectively cover every vertex of `V`. -/
structure UnpairedDPC {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (inst : TerminalPairs G k) : Type _ where
  /-- Bijection matching sources to sinks. -/
  perm : Equiv.Perm (Fin k)
  /-- Walk connecting `src i` to `snk (perm i)`. -/
  path : ∀ i : Fin k, G.Walk (inst.src i) (inst.snk (perm i))
  /-- Every walk is a simple path. -/
  isPath : ∀ i : Fin k, (path i).IsPath
  /-- Distinct paths are vertex-disjoint. -/
  pairwiseDisjoint : Pairwise fun i j ↦ (path i).support.Disjoint (path j).support
  /-- Every vertex of `V` lies on some path. -/
  covers : ∀ v : V, ∃ i : Fin k, v ∈ (path i).support

/-- A solution to the **paired** many-to-many `k`-disjoint covering path problem:
`k` vertex-disjoint simple paths connecting each `src i` to its designated `snk i` that
collectively cover every vertex of `V`. -/
structure PairedDPC {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (inst : TerminalPairs G k) : Type _ where
  /-- Walk connecting `src i` to `snk i`. -/
  path : ∀ i : Fin k, G.Walk (inst.src i) (inst.snk i)
  /-- Every walk is a simple path. -/
  isPath : ∀ i : Fin k, (path i).IsPath
  /-- Distinct paths are vertex-disjoint. -/
  pairwiseDisjoint : Pairwise fun i j ↦ (path i).support.Disjoint (path j).support
  /-- Every vertex of `V` lies on some path. -/
  covers : ∀ v : V, ∃ i : Fin k, v ∈ (path i).support

/-- Every paired `k`-disjoint path cover is an unpaired `k`-disjoint path cover with identity
matching `perm = 1`. -/
def PairedDPC.toUnpairedDPC {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {inst : TerminalPairs G k} (sol : PairedDPC G inst) : UnpairedDPC G inst where
  perm := Equiv.refl (Fin k)
  path := sol.path
  isPath := sol.isPath
  pairwiseDisjoint := sol.pairwiseDisjoint
  covers := sol.covers

/-- The source-to-sink permutation induced by a paired solution is the identity. -/
theorem PairedDPC.toUnpairedDPC_perm {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {inst : TerminalPairs G k} (sol : PairedDPC G inst) :
    sol.toUnpairedDPC.perm = Equiv.refl (Fin k) := by
  rfl

/-- Section 4 (`main.tex:354`): when `k = 1`, a paired 1-disjoint path cover is equivalent to a
Hamiltonian path (`SimpleGraph.Walk.IsHamiltonian`) between `src 0` and `snk 0`. -/
theorem pairedDPC_one_iff_isHamiltonian {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (inst : TerminalPairs G 1) :
    Nonempty (PairedDPC G inst) ↔
      ∃ p : G.Walk (inst.src 0) (inst.snk 0), p.IsHamiltonian := by
  constructor
  · rintro ⟨sol⟩
    refine ⟨sol.path 0, (sol.isPath 0).isHamiltonian_of_mem fun v ↦ ?_⟩
    obtain ⟨i, hi⟩ := sol.covers v
    have hi0 : i = 0 := Subsingleton.elim i 0
    rwa [hi0] at hi
  · rintro ⟨p, hp⟩
    refine ⟨⟨fun i ↦ p.copy (congrArg inst.src (Subsingleton.elim 0 i))
      (congrArg inst.snk (Subsingleton.elim 0 i)), fun i ↦ ?_, fun i j hij ↦ ?_, fun v ↦ ?_⟩⟩
    · simpa using hp.isPath
    · exact (hij (Subsingleton.elim i j)).elim
    · refine ⟨0, ?_⟩
      simpa using hp.mem_support v

/-- Section 4 (`main.tex:354`): when `k = 1`, an unpaired 1-disjoint path cover is also
equivalent to a Hamiltonian path between `src 0` and `snk 0`. -/
theorem unpairedDPC_one_iff_isHamiltonian {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (inst : TerminalPairs G 1) :
    Nonempty (UnpairedDPC G inst) ↔
      ∃ p : G.Walk (inst.src 0) (inst.snk 0), p.IsHamiltonian := by
  constructor
  · rintro ⟨sol⟩
    have h0 : sol.perm 0 = 0 := Subsingleton.elim _ _
    refine ⟨(sol.path 0).copy rfl (congrArg inst.snk h0), ?_⟩
    rw [Walk.isHamiltonian_copy]
    refine (sol.isPath 0).isHamiltonian_of_mem fun v ↦ ?_
    obtain ⟨i, hi⟩ := sol.covers v
    have hi0 : i = 0 := Subsingleton.elim i 0
    rwa [hi0] at hi
  · intro h
    obtain ⟨sol⟩ := (pairedDPC_one_iff_isHamiltonian G inst).mpr h
    exact ⟨sol.toUnpairedDPC⟩

/-! ### Physical Card Deployments and Deterministic Acceptance -/

/-- A raw physical card deployment for the many-to-many `k`-disjoint covering path (and Flow Free)
protocol on `G`: every edge carries a Type I stack of `k` cards (encoding path index `E_k(j)`) and
a Type II stack of `|V| - k` cards (encoding sequential wall number `E_{|V|-k}(i)`). -/
@[ext]
structure DPCDeployment {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Type _ where
  /-- Type I stack of `k` cards placed on each edge. -/
  type1 : G.edgeSet → CardStack k
  /-- Type II stack of `|V| - k` cards placed on each edge. -/
  type2 : G.edgeSet → CardStack (Fintype.card V - k)

/-- Terminal cell check with fixed path color `c : Fin k` (Section 3 Terminal Check Step 3,
`main.tex:262`, used for all terminals in paired `k`-DPC / Flow Free and for all sources in
unpaired `k`-DPC): exactly 1 heart in column `c` among incident edges, and 0 hearts in all other
columns. -/
def dpcTerminalFixedAccepts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (D : DPCDeployment G k) (v : V) (c : Fin k) : Prop :=
  (Finset.univ.filter fun e : G.incidenceSet v ↦ D.type1 ⟨e.1, e.2.1⟩ c = .heart).card = 1 ∧
    ∀ c' : Fin k, c' ≠ c → ∀ e : G.incidenceSet v, D.type1 ⟨e.1, e.2.1⟩ c' = .spade

/-- Terminal cell check with column scramble (Section 4, `main.tex:354`, used for sinks in
unpaired `k`-DPC): there exists a column `c : Fin k` with exactly 1 heart among incident edges,
and 0 hearts in all other columns. -/
def dpcTerminalFreeAccepts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (D : DPCDeployment G k) (v : V) : Prop :=
  ∃ c : Fin k, dpcTerminalFixedAccepts G D v c

/-- Non-terminal cell Type I check (Section 3 Non-Terminal Step 3, `main.tex:275`):
there exists a column `c : Fin k` containing exactly 2 hearts among incident edges, and 0 hearts
in all other columns. -/
def dpcNonTerminalType1Accepts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (D : DPCDeployment G k) (v : V) : Prop :=
  ∃ c : Fin k,
    (Finset.univ.filter fun e : G.incidenceSet v ↦ D.type1 ⟨e.1, e.2.1⟩ c = .heart).card = 2 ∧
      ∀ c' : Fin k, c' ≠ c → ∀ e : G.incidenceSet v, D.type1 ⟨e.1, e.2.1⟩ c' = .spade

/-- Non-terminal cell Type II check (Section 3 Non-Terminal Steps 4–5, `main.tex:277-279`):
any two distinct incident edges that both have a heart in some column `c : Fin k` pass the
Steps 6–8 adjacent-number check on their Type II stacks. -/
def dpcNonTerminalType2Accepts {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (D : DPCDeployment G k) (v : V) : Prop :=
  ∀ (c : Fin k) (e₁ e₂ : G.incidenceSet v), e₁ ≠ e₂ →
    D.type1 ⟨e₁.1, e₁.2.1⟩ c = .heart → D.type1 ⟨e₂.1, e₂.2.1⟩ c = .heart →
      adjacentCheckPasses (D.type2 ⟨e₁.1, e₁.2.1⟩) (D.type2 ⟨e₂.1, e₂.2.1⟩)

/-- Well-formed global check (Section 3 Global Check Steps 1–2, `main.tex:301-303`, `316`, `330`):
every edge's Type II stack is a valid `E_{|V|-k}` encoding (at most 1 heart) and every row
`r : Fin (|V| - k)` has exactly 1 heart across all edges. -/
def dpcGlobalAccepts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (D : DPCDeployment G k) : Prop :=
  globalStackAccepts D.type2

/-- Literal row-only global check (`main.tex:303`) without checking stack well-formedness on
columns (used for the Flow Free formalization-note counterexample). -/
def dpcLiteralRowGlobalAccepts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (D : DPCDeployment G k) : Prop :=
  ∀ r : Fin (Fintype.card V - k),
    (Finset.univ.filter fun e : G.edgeSet ↦ D.type2 e r = .heart).card = 1

/-- Full deterministic verifier acceptance for the **paired** many-to-many `k`-disjoint covering
path protocol (and Flow Free). -/
def pairedDPCAccepts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (inst : TerminalPairs G k) (D : DPCDeployment G k) : Prop :=
  (∀ i : Fin k, dpcTerminalFixedAccepts G D (inst.src i) i) ∧
  (∀ i : Fin k, dpcTerminalFixedAccepts G D (inst.snk i) i) ∧
  (∀ v : V, ¬ inst.IsTerminal v →
    dpcNonTerminalType1Accepts G D v ∧ dpcNonTerminalType2Accepts G D v) ∧
  dpcGlobalAccepts G D

/-- Full deterministic verifier acceptance for the **unpaired** many-to-many `k`-disjoint covering
path protocol (Section 4, `main.tex:354`, using column scramble on sink vertices). -/
def unpairedDPCAccepts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (inst : TerminalPairs G k) (D : DPCDeployment G k) : Prop :=
  (∀ i : Fin k, dpcTerminalFixedAccepts G D (inst.src i) i) ∧
  (∀ j : Fin k, dpcTerminalFreeAccepts G D (inst.snk j)) ∧
  (∀ v : V, ¬ inst.IsTerminal v →
    dpcNonTerminalType1Accepts G D v ∧ dpcNonTerminalType2Accepts G D v) ∧
  dpcGlobalAccepts G D

/-- Every deployment accepted by the paired protocol is also accepted by the unpaired protocol. -/
theorem pairedDPCAccepts.toUnpaired {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {inst : TerminalPairs G k} {D : DPCDeployment G k}
    (h : pairedDPCAccepts G inst D) : unpairedDPCAccepts G inst D :=
  ⟨h.1, fun j ↦ ⟨j, h.2.1 j⟩, h.2.2.1, h.2.2.2⟩

/-- Definitional characterization of `dpcTerminalFixedAccepts`. -/
theorem dpcTerminalFixedAccepts_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (D : DPCDeployment G k) (v : V) (c : Fin k) :
    dpcTerminalFixedAccepts G D v c ↔
      (Finset.univ.filter fun e : G.incidenceSet v ↦ D.type1 ⟨e.1, e.2.1⟩ c = .heart).card = 1 ∧
        ∀ c' : Fin k, c' ≠ c → ∀ e : G.incidenceSet v, D.type1 ⟨e.1, e.2.1⟩ c' = .spade := by
  rfl

/-- Definitional characterization of `dpcTerminalFreeAccepts`. -/
theorem dpcTerminalFreeAccepts_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (D : DPCDeployment G k) (v : V) :
    dpcTerminalFreeAccepts G D v ↔ ∃ c : Fin k, dpcTerminalFixedAccepts G D v c := by
  rfl

/-- Definitional characterization of `dpcNonTerminalType1Accepts`. -/
theorem dpcNonTerminalType1Accepts_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (D : DPCDeployment G k) (v : V) :
    dpcNonTerminalType1Accepts G D v ↔
      ∃ c : Fin k,
        (Finset.univ.filter fun e : G.incidenceSet v ↦ D.type1 ⟨e.1, e.2.1⟩ c = .heart).card = 2 ∧
          ∀ c' : Fin k, c' ≠ c → ∀ e : G.incidenceSet v, D.type1 ⟨e.1, e.2.1⟩ c' = .spade := by
  rfl

/-- Definitional characterization of `dpcNonTerminalType2Accepts`. -/
theorem dpcNonTerminalType2Accepts_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (D : DPCDeployment G k) (v : V) :
    dpcNonTerminalType2Accepts G D v ↔
      ∀ (c : Fin k) (e₁ e₂ : G.incidenceSet v), e₁ ≠ e₂ →
        D.type1 ⟨e₁.1, e₁.2.1⟩ c = .heart → D.type1 ⟨e₂.1, e₂.2.1⟩ c = .heart →
          adjacentCheckPasses (D.type2 ⟨e₁.1, e₁.2.1⟩) (D.type2 ⟨e₂.1, e₂.2.1⟩) := by
  rfl

/-- Definitional characterization of `dpcGlobalAccepts`. -/
theorem dpcGlobalAccepts_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (D : DPCDeployment G k) :
    dpcGlobalAccepts G D ↔ globalStackAccepts D.type2 := by
  rfl

/-- Definitional characterization of `dpcLiteralRowGlobalAccepts`. -/
theorem dpcLiteralRowGlobalAccepts_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (D : DPCDeployment G k) :
    dpcLiteralRowGlobalAccepts G D ↔
      ∀ r : Fin (Fintype.card V - k),
        (Finset.univ.filter fun e : G.edgeSet ↦ D.type2 e r = .heart).card = 1 := by
  rfl

/-- Definitional characterization of `pairedDPCAccepts`. -/
theorem pairedDPCAccepts_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (inst : TerminalPairs G k) (D : DPCDeployment G k) :
    pairedDPCAccepts G inst D ↔
      (∀ i : Fin k, dpcTerminalFixedAccepts G D (inst.src i) i) ∧
      (∀ i : Fin k, dpcTerminalFixedAccepts G D (inst.snk i) i) ∧
      (∀ v : V, ¬ inst.IsTerminal v →
        dpcNonTerminalType1Accepts G D v ∧ dpcNonTerminalType2Accepts G D v) ∧
      dpcGlobalAccepts G D := by
  rfl

/-- Definitional characterization of `unpairedDPCAccepts`. -/
theorem unpairedDPCAccepts_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (inst : TerminalPairs G k) (D : DPCDeployment G k) :
    unpairedDPCAccepts G inst D ↔
      (∀ i : Fin k, dpcTerminalFixedAccepts G D (inst.src i) i) ∧
      (∀ j : Fin k, dpcTerminalFreeAccepts G D (inst.snk j)) ∧
      (∀ v : V, ¬ inst.IsTerminal v →
        dpcNonTerminalType1Accepts G D v ∧ dpcNonTerminalType2Accepts G D v) ∧
      dpcGlobalAccepts G D := by
  rfl

/-! ### Honest Prover Card Deployment and Combinatorial Path Lemmas -/

private lemma walk_edges_getElem_dpc {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ) (hi : i < p.length),
      p.edges[i]'(by rw [Walk.length_edges]; exact hi) = s(p.getVert i, p.getVert (i + 1))
  | _, _, .nil, _, hi => by simp at hi
  | _, _, .cons _ _, 0, _ => by simp
  | _, _, .cons _ q, i + 1, hi => by
    simp only [Walk.edges_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
    exact walk_edges_getElem_dpc q i (by simpa using hi)

private lemma walk_getVert_injective {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (a b : ℕ)
    (ha : a ≤ p.length) (hb : b ≤ p.length) (hab : p.getVert a = p.getVert b) : a = b := by
  have hinj := (Walk.isPath_iff_injective_get_support p).mp hp
  have h1 : p.support.get ⟨a, by rw [Walk.length_support]; omega⟩ =
      p.support.get ⟨b, by rw [Walk.length_support]; omega⟩ := by
    rw [← Walk.getVert_comp_val_eq_get_support]
    exact hab
  exact congrArg Fin.val (hinj h1)

/-- Concatenated list of all edges along the `k` paths of `sol` in order `0, 1, ..., k - 1`. -/
def UnpairedDPC.allEdges {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {inst : TerminalPairs G k} (sol : UnpairedDPC G inst) : List (Sym2 V) :=
  (List.finRange k).flatMap fun i ↦ (sol.path i).edges

/-- Every path in an `UnpairedDPC` has positive length (since its endpoints are distinct). -/
theorem UnpairedDPC.path_length_pos {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {inst : TerminalPairs G k} (sol : UnpairedDPC G inst) (i : Fin k) :
    0 < (sol.path i).length := by
  by_contra h0
  have hlen : (sol.path i).length = 0 := by omega
  have hnil : (sol.path i).Nil := (Walk.length_eq_zero_iff).mp hlen
  exact inst.src_ne_snk i (sol.perm i) (Walk.Nil.eq hnil)

private lemma mem_support_of_mem_edges {V : Type*} {G : SimpleGraph V}
    {u v x : V} {p : G.Walk u v} {e : Sym2 V} (he : e ∈ p.edges) (hx : x ∈ e) :
    x ∈ p.support := by
  induction e using Sym2.ind with | _ a b =>
  have := Walk.fst_mem_support_of_mem_edges p he
  have := Walk.snd_mem_support_of_mem_edges p he
  rw [Sym2.mem_iff] at hx
  rcases hx with rfl | rfl <;> assumption

/-- Distinct paths of an `UnpairedDPC` have disjoint edge lists. -/
theorem UnpairedDPC.edges_disjoint {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {inst : TerminalPairs G k} (sol : UnpairedDPC G inst) {i j : Fin k} (hij : i ≠ j) :
    (sol.path i).edges.Disjoint (sol.path j).edges := by
  intro e hei hej
  induction e using Sym2.ind with | _ a b =>
  exact sol.pairwiseDisjoint hij
    (mem_support_of_mem_edges hei (x := a) (by simp))
    (mem_support_of_mem_edges hej (x := a) (by simp))

/-- The concatenated edge list `sol.allEdges` has no duplicate edges. -/
theorem UnpairedDPC.allEdges_nodup {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {inst : TerminalPairs G k} (sol : UnpairedDPC G inst) :
    sol.allEdges.Nodup := by
  unfold UnpairedDPC.allEdges
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ (sol.isPath i).isTrail.edges_nodup, ?_⟩
  exact (List.nodup_finRange k).imp fun {i j} hij ↦ sol.edges_disjoint hij

/-- The total number of edges across all `k` covering paths is exactly `|V| - k`. -/
theorem UnpairedDPC.allEdges_length {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {inst : TerminalPairs G k} (sol : UnpairedDPC G inst) :
    sol.allEdges.length = Fintype.card V - k := by
  classical
  unfold UnpairedDPC.allEdges
  rw [List.length_flatMap]
  have hsum_list : ((List.finRange k).map fun i ↦ (sol.path i).edges.length).sum =
      ∑ i : Fin k, (sol.path i).length := by
    have h1 : (fun i : Fin k ↦ (sol.path i).edges.length) = fun i ↦ (sol.path i).length :=
      funext fun i ↦ Walk.length_edges _
    rw [h1, ← Fin.sum_univ_def]
  rw [hsum_list]
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin k)) : Set (Fin k))
      (fun i ↦ (sol.path i).support.toFinset) := by
    intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hvi hvj
    exact sol.pairwiseDisjoint hij (List.mem_toFinset.mp hvi) (List.mem_toFinset.mp hvj)
  have hbiUnion : (Finset.univ : Finset (Fin k)).biUnion
      (fun i ↦ (sol.path i).support.toFinset) = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, List.mem_toFinset, true_and, iff_true]
    exact sol.covers v
  have hcardV : Fintype.card V = ∑ i : Fin k, ((sol.path i).length + 1) := by
    rw [← Finset.card_univ, ← hbiUnion, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [List.toFinset_card_of_nodup (sol.isPath i).support_nodup, Walk.length_support]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hcardV
  omega

/-- Honest prover card deployment for an unpaired `k`-disjoint path cover `sol`:
every edge on path `i` receives Type I stack `E_k(i+1)` and Type II stack encoding its 1-indexed
position in `sol.allEdges`; unused edges receive `E_k(0)` and `E_{|V|-k}(0)`. -/
noncomputable def honestUnpairedDeployment {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} {inst : TerminalPairs G k} (sol : UnpairedDPC G inst) :
    DPCDeployment G k where
  type1 e :=
    if h : ∃ i : Fin k, e.1 ∈ (sol.path i).edges then
      encodeFin k (some (Classical.choose h))
    else
      encodeFin k none
  type2 e :=
    if h : e.1 ∈ sol.allEdges then
      encodeFin (Fintype.card V - k)
        (some ⟨sol.allEdges.idxOf e.1, by
          rw [← sol.allEdges_length]
          exact List.idxOf_lt_length_of_mem h⟩)
    else
      encodeFin (Fintype.card V - k) none

/-- Honest prover card deployment for a paired `k`-disjoint path cover (and Flow Free). -/
noncomputable def honestPairedDeployment {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} {inst : TerminalPairs G k} (sol : PairedDPC G inst) :
    DPCDeployment G k :=
  honestUnpairedDeployment G sol.toUnpairedDPC

/-- Relating `honestPairedDeployment` to `honestUnpairedDeployment`. -/
theorem honestPairedDeployment_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} {inst : TerminalPairs G k} (sol : PairedDPC G inst) :
    honestPairedDeployment G sol = honestUnpairedDeployment G sol.toUnpairedDPC := by
  rfl

/-! ### Exact Local Characterization of `honestUnpairedDeployment` -/

private lemma idxOf_flatMap_consecutive {α β : Type*} [DecidableEq β]
    {L : List α} (hL : L.Nodup) (f : α → List β)
    (hf_nodup : ∀ a ∈ L, (f a).Nodup)
    (hf_disj : L.Pairwise fun a b ↦ (f a).Disjoint (f b))
    {a : α} (ha : a ∈ L) {m : ℕ} (hm : m + 1 < (f a).length) :
    (L.flatMap f).idxOf ((f a)[m + 1]'hm) =
      (L.flatMap f).idxOf ((f a)[m]'(by omega)) + 1 := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hL
    rw [List.pairwise_cons] at hf_disj
    simp only [List.flatMap_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · have h1 : (f a)[m]'(by omega) ∈ f a := List.getElem_mem _
      have h2 : (f a)[m + 1]'hm ∈ f a := List.getElem_mem _
      rw [List.idxOf_append_of_mem h1, List.idxOf_append_of_mem h2,
        List.Nodup.idxOf_getElem (hf_nodup a (by simp)),
        List.Nodup.idxOf_getElem (hf_nodup a (by simp))]
    · have hnot1 : (f a)[m]'(by omega) ∉ f x := fun hm' ↦
        hf_disj.1 a hmem hm' (List.getElem_mem _)
      have hnot2 : (f a)[m + 1]'hm ∉ f x := fun hm' ↦
        hf_disj.1 a hmem hm' (List.getElem_mem _)
      rw [List.idxOf_append_of_notMem hnot1, List.idxOf_append_of_notMem hnot2,
        ih hL.2 (fun y hy ↦ hf_nodup y (by simp [hy])) hf_disj.2 hmem]
      omega

/-- Exact Type I characterization of `honestUnpairedDeployment` on any edge `e`. -/
theorem honestUnpairedDeployment_type1_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} {inst : TerminalPairs G k} (sol : UnpairedDPC G inst)
    (e : G.edgeSet) :
    (∀ i : Fin k, e.1 ∈ (sol.path i).edges →
      (honestUnpairedDeployment G sol).type1 e = encodeFin k (some i)) ∧
    ((∀ i : Fin k, e.1 ∉ (sol.path i).edges) →
      (honestUnpairedDeployment G sol).type1 e = encodeFin k none) := by
  constructor
  · intro i hi
    have hex : ∃ j : Fin k, e.1 ∈ (sol.path j).edges := ⟨i, hi⟩
    simp only [honestUnpairedDeployment, hex, ↓reduceDIte]
    have hchoose : Classical.choose hex = i := by
      by_contra hne
      exact sol.edges_disjoint hne (Classical.choose_spec hex) hi
    rw [hchoose]
  · intro hnone
    have hnex : ¬ ∃ j : Fin k, e.1 ∈ (sol.path j).edges := fun ⟨j, hj⟩ ↦ hnone j hj
    simp only [honestUnpairedDeployment, hnex, ↓reduceDIte]

/-- Exact local edge characterization of `honestUnpairedDeployment` at any source `inst.src i`. -/
theorem honestUnpairedDeployment_src_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} {inst : TerminalPairs G k} (sol : UnpairedDPC G inst)
    (i : Fin k) :
    ∃ e₀ : G.incidenceSet (inst.src i),
      (honestUnpairedDeployment G sol).type1 ⟨e₀.1, e₀.2.1⟩ = encodeFin k (some i) ∧
      ∀ e : G.incidenceSet (inst.src i), e ≠ e₀ →
        (honestUnpairedDeployment G sol).type1 ⟨e.1, e.2.1⟩ = encodeFin k none := by
  have hpos := sol.path_length_pos i
  let e0_sym : Sym2 V := (sol.path i).edges[0]'(by rw [Walk.length_edges]; exact hpos)
  have he0_mem : e0_sym ∈ (sol.path i).edges := List.getElem_mem _
  have he0_edge : e0_sym ∈ G.edgeSet := Walk.edges_subset_edgeSet (sol.path i) he0_mem
  have he0_inc : inst.src i ∈ e0_sym := by
    have hget := walk_edges_getElem_dpc (sol.path i) 0 hpos
    change inst.src i ∈ (sol.path i).edges[0]'(by rw [Walk.length_edges]; exact hpos)
    rw [hget, Walk.getVert_zero]
    simp
  let e₀ : G.incidenceSet (inst.src i) := ⟨e0_sym, he0_edge, he0_inc⟩
  refine ⟨e₀, (honestUnpairedDeployment_type1_eq G sol ⟨e₀.1, e₀.2.1⟩).1 i he0_mem, fun e hne ↦ ?_⟩
  apply (honestUnpairedDeployment_type1_eq G sol ⟨e.1, e.2.1⟩).2
  intro j hej
  have hij : j = i := by
    by_contra hne_ij
    exact sol.pairwiseDisjoint hne_ij
      (mem_support_of_mem_edges hej e.2.2) (Walk.start_mem_support (sol.path i))
  subst hij
  obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_iff_getElem.mp hej
  rw [Walk.length_edges] at hm_lt
  have hget := walk_edges_getElem_dpc (sol.path j) m hm_lt
  have hv_mem : inst.src j ∈ s((sol.path j).getVert m, (sol.path j).getVert (m + 1)) := by
    have := e.2.2
    rw [← hm_eq, hget] at this
    exact this
  rw [Sym2.mem_iff] at hv_mem
  have hm0 : m = 0 := by
    rcases hv_mem with h1 | h2
    · exact (walk_getVert_injective (sol.isPath j) 0 m (Nat.zero_le _) (by omega)
        (by simpa using h1)).symm
    · have := walk_getVert_injective (sol.isPath j) 0 (m + 1) (Nat.zero_le _) (by omega)
        (by simpa using h2)
      omega
  subst hm0
  exact hne (Subtype.ext hm_eq.symm)

/-- Exact local edge characterization of `honestUnpairedDeployment` at any sink `inst.snk j`. -/
theorem honestUnpairedDeployment_snk_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} {inst : TerminalPairs G k} (sol : UnpairedDPC G inst)
    (j : Fin k) :
    ∃ e₀ : G.incidenceSet (inst.snk j),
      (honestUnpairedDeployment G sol).type1 ⟨e₀.1, e₀.2.1⟩ =
        encodeFin k (some (sol.perm.symm j)) ∧
      ∀ e : G.incidenceSet (inst.snk j), e ≠ e₀ →
        (honestUnpairedDeployment G sol).type1 ⟨e.1, e.2.1⟩ = encodeFin k none := by
  let i : Fin k := sol.perm.symm j
  have hpi : sol.perm i = j := sol.perm.apply_symm_apply j
  have hpos := sol.path_length_pos i
  let L := (sol.path i).length
  let e0_sym : Sym2 V := (sol.path i).edges[L - 1]'(by rw [Walk.length_edges]; omega)
  have he0_mem : e0_sym ∈ (sol.path i).edges := List.getElem_mem _
  have he0_edge : e0_sym ∈ G.edgeSet := Walk.edges_subset_edgeSet (sol.path i) he0_mem
  have he0_inc : inst.snk j ∈ e0_sym := by
    have hget := walk_edges_getElem_dpc (sol.path i) (L - 1) (by omega)
    change inst.snk j ∈ (sol.path i).edges[L - 1]'(by rw [Walk.length_edges]; omega)
    rw [hget]
    have hL1 : L - 1 + 1 = (sol.path i).length := by omega
    rw [hL1, Walk.getVert_length, Sym2.mem_iff]
    exact Or.inr (congrArg inst.snk hpi.symm)
  let e₀ : G.incidenceSet (inst.snk j) := ⟨e0_sym, he0_edge, he0_inc⟩
  refine ⟨e₀, (honestUnpairedDeployment_type1_eq G sol ⟨e₀.1, e₀.2.1⟩).1 i he0_mem, fun e hne ↦ ?_⟩
  apply (honestUnpairedDeployment_type1_eq G sol ⟨e.1, e.2.1⟩).2
  intro i' hei'
  have hii' : i' = i := by
    by_contra hne_ii'
    have hend : inst.snk j ∈ (sol.path i).support := by
      rw [← hpi]; exact Walk.end_mem_support (sol.path i)
    exact sol.pairwiseDisjoint hne_ii' (mem_support_of_mem_edges hei' e.2.2) hend
  rw [hii'] at hei'
  obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_iff_getElem.mp hei'
  rw [Walk.length_edges] at hm_lt
  have hget := walk_edges_getElem_dpc (sol.path i) m hm_lt
  have hv_mem : inst.snk j ∈ s((sol.path i).getVert m, (sol.path i).getVert (m + 1)) := by
    have := e.2.2
    rw [← hm_eq, hget] at this
    exact this
  rw [Sym2.mem_iff] at hv_mem
  have hm_eqL : m = L - 1 := by
    have hsnk_end : (sol.path i).getVert L = inst.snk j := by
      rw [Walk.getVert_length]; exact congrArg inst.snk hpi
    rcases hv_mem with h1 | h2
    · have := walk_getVert_injective (sol.isPath i) m L (by omega) (le_refl _)
        (h1.symm.trans hsnk_end.symm)
      omega
    · have := walk_getVert_injective (sol.isPath i) (m + 1) L (by omega) (le_refl _)
        (h2.symm.trans hsnk_end.symm)
      omega
  subst hm_eqL
  exact hne (Subtype.ext hm_eq.symm)

/-- Exact local edge characterization of `honestUnpairedDeployment` at any non-terminal vertex `v`:
there exist a unique color `c : Fin k`, two distinct incident edges `e₁ ≠ e₂`, and a Type II
index `a : Fin (|V| - k)` such that `e₁, e₂` have Type I stack `E_k(c+1)`, all other incident
edges have `E_k(0)`, and `e₁, e₂` have consecutive Type II stacks `E_N(a)` and `E_N(a+1)`. -/
theorem honestUnpairedDeployment_nonTerminal_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} {inst : TerminalPairs G k} (sol : UnpairedDPC G inst)
    {v : V} (hv : ¬ inst.IsTerminal v) :
    ∃ (c : Fin k) (e₁ e₂ : G.incidenceSet v) (a : Fin (Fintype.card V - k)),
      e₁ ≠ e₂ ∧
      (honestUnpairedDeployment G sol).type1 ⟨e₁.1, e₁.2.1⟩ = encodeFin k (some c) ∧
      (honestUnpairedDeployment G sol).type1 ⟨e₂.1, e₂.2.1⟩ = encodeFin k (some c) ∧
      (∀ e : G.incidenceSet v, e ≠ e₁ → e ≠ e₂ →
        (honestUnpairedDeployment G sol).type1 ⟨e.1, e.2.1⟩ = encodeFin k none) ∧
      (honestUnpairedDeployment G sol).type2 ⟨e₁.1, e₁.2.1⟩ =
        encodeFin (Fintype.card V - k) (some a) ∧
      (honestUnpairedDeployment G sol).type2 ⟨e₂.1, e₂.2.1⟩ =
        encodeFin (Fintype.card V - k) (some (shiftDownPerm (Fintype.card V - k) a)) := by
  obtain ⟨c, hvc⟩ := sol.covers v
  obtain ⟨m, hget_m, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hvc
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    rw [Walk.getVert_zero] at hget_m
    exact hv (Or.inl ⟨c, hget_m⟩)
  have hm_lt : m < (sol.path c).length := by
    by_contra hge
    have hmL : m = (sol.path c).length := by omega
    subst hmL
    rw [Walk.getVert_length] at hget_m
    exact hv (Or.inr ⟨sol.perm c, hget_m⟩)
  let e1_sym : Sym2 V := (sol.path c).edges[m - 1]'(by rw [Walk.length_edges]; omega)
  let e2_sym : Sym2 V := (sol.path c).edges[m]'(by rw [Walk.length_edges]; omega)
  have he1_mem : e1_sym ∈ (sol.path c).edges := List.getElem_mem _
  have he2_mem : e2_sym ∈ (sol.path c).edges := List.getElem_mem _
  have he1_inc : v ∈ e1_sym := by
    have hget := walk_edges_getElem_dpc (sol.path c) (m - 1) (by omega)
    change v ∈ (sol.path c).edges[m - 1]'(by rw [Walk.length_edges]; omega)
    rw [hget, show m - 1 + 1 = m by omega, hget_m]
    simp
  have he2_inc : v ∈ e2_sym := by
    have hget := walk_edges_getElem_dpc (sol.path c) m hm_lt
    change v ∈ (sol.path c).edges[m]'(by rw [Walk.length_edges]; omega)
    rw [hget, hget_m]
    simp
  let e₁ : G.incidenceSet v := ⟨e1_sym, Walk.edges_subset_edgeSet _ he1_mem, he1_inc⟩
  let e₂ : G.incidenceSet v := ⟨e2_sym, Walk.edges_subset_edgeSet _ he2_mem, he2_inc⟩
  have he₁₂ : e₁ ≠ e₂ := by
    intro h
    have hval : e1_sym = e2_sym := congrArg Subtype.val h
    have hidx := (List.Nodup.getElem_inj_iff (sol.isPath c).isTrail.edges_nodup).mp hval
    omega
  have he1_all : e₁.1 ∈ sol.allEdges :=
    List.mem_flatMap.mpr ⟨c, List.mem_finRange c, he1_mem⟩
  have he2_all : e₂.1 ∈ sol.allEdges :=
    List.mem_flatMap.mpr ⟨c, List.mem_finRange c, he2_mem⟩
  let N := Fintype.card V - k
  have hlen_all : sol.allEdges.length = N := sol.allEdges_length
  let idx1 : ℕ := sol.allEdges.idxOf e₁.1
  let idx2 : ℕ := sol.allEdges.idxOf e₂.1
  have hidx1_lt : idx1 < N := hlen_all ▸ List.idxOf_lt_length_of_mem he1_all
  have hidx2_lt : idx2 < N := hlen_all ▸ List.idxOf_lt_length_of_mem he2_all
  have hidx_succ : idx2 = idx1 + 1 := by
    have hcons := idxOf_flatMap_consecutive (List.nodup_finRange k)
      (fun i ↦ (sol.path i).edges)
      (fun i _ ↦ (sol.isPath i).isTrail.edges_nodup)
      ((List.nodup_finRange k).imp fun {i j} hij ↦ sol.edges_disjoint hij)
      (List.mem_finRange c) (m := m - 1) (by rw [Walk.length_edges]; omega)
    simpa only [idx1, idx2, e₁, e₂, e1_sym, e2_sym, UnpairedDPC.allEdges,
      show m - 1 + 1 = m by omega] using hcons
  let a : Fin N := ⟨idx1, hidx1_lt⟩
  have hshift : shiftDownPerm N a = ⟨idx2, hidx2_lt⟩ := by
    ext
    rw [shiftDownPerm_val, ← hidx_succ, Nat.mod_eq_of_lt hidx2_lt]
  refine ⟨c, e₁, e₂, a, he₁₂,
    (honestUnpairedDeployment_type1_eq G sol ⟨e₁.1, e₁.2.1⟩).1 c he1_mem,
    (honestUnpairedDeployment_type1_eq G sol ⟨e₂.1, e₂.2.1⟩).1 c he2_mem, ?_, ?_, ?_⟩
  · intro e hne1 hne2
    apply (honestUnpairedDeployment_type1_eq G sol ⟨e.1, e.2.1⟩).2
    intro j hej
    have hjc : j = c := by
      by_contra hne_jc
      exact sol.pairwiseDisjoint hne_jc (mem_support_of_mem_edges hej e.2.2) hvc
    subst hjc
    obtain ⟨t, ht_lt, ht_eq⟩ := List.mem_iff_getElem.mp hej
    rw [Walk.length_edges] at ht_lt
    have hget := walk_edges_getElem_dpc (sol.path j) t ht_lt
    have hv_mem : v ∈ s((sol.path j).getVert t, (sol.path j).getVert (t + 1)) := by
      have := e.2.2
      rw [← ht_eq, hget] at this
      exact this
    rw [Sym2.mem_iff] at hv_mem
    rcases hv_mem with h1 | h2
    · have ht_m : t = m := walk_getVert_injective (sol.isPath j) t m (by omega) hm_le
        (h1.symm.trans hget_m.symm)
      subst ht_m
      exact hne2 (Subtype.ext ht_eq.symm)
    · have ht_m : t + 1 = m := walk_getVert_injective (sol.isPath j) (t + 1) m (by omega) hm_le
        (h2.symm.trans hget_m.symm)
      have ht_m1 : t = m - 1 := by omega
      subst ht_m1
      exact hne1 (Subtype.ext ht_eq.symm)
  · simp only [honestUnpairedDeployment, he1_all, ↓reduceDIte]
    rfl
  · simp only [honestUnpairedDeployment, he2_all, ↓reduceDIte]
    rw [hshift]

/-! ### Perfect Completeness for Paired and Unpaired Many-to-Many `k`-DPC -/

/-- Global check acceptance for `honestUnpairedDeployment`. -/
theorem honestUnpairedDeployment_globalAccepts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {inst : TerminalPairs G k}
    (sol : UnpairedDPC G inst) :
    dpcGlobalAccepts G (honestUnpairedDeployment G sol) := by
  let N := Fintype.card V - k
  have hlen := sol.allEdges_length
  have hnodup := sol.allEdges_nodup
  rw [dpcGlobalAccepts, globalStackAccepts_iff]
  refine ⟨fun e ↦ ?_, fun r ↦ ?_⟩
  · simp only [honestUnpairedDeployment]
    split_ifs <;> exact isValidEncoding_encodeFin _ _
  · have hr_lt : r.val < sol.allEdges.length := by omega
    have hmem_all : sol.allEdges[r.val]'hr_lt ∈ sol.allEdges := List.getElem_mem _
    have hmem_G : sol.allEdges[r.val]'hr_lt ∈ G.edgeSet := by
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hmem_all
      exact Walk.edges_subset_edgeSet (sol.path j) hj
    let er : G.edgeSet := ⟨sol.allEdges[r.val]'hr_lt, hmem_G⟩
    have her : (honestUnpairedDeployment G sol).type2 er = encodeFin N (some r) := by
      simp only [honestUnpairedDeployment, er, hmem_all, ↓reduceDIte]
      apply congrArg (encodeFin N)
      apply congrArg some
      apply Fin.ext
      exact List.Nodup.idxOf_getElem hnodup r.val hr_lt
    have hfilt : (Finset.univ.filter fun e : G.edgeSet ↦
        (honestUnpairedDeployment G sol).type2 e = encodeFin N (some r)) = {er} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro he
        simp only [honestUnpairedDeployment] at he
        split_ifs at he with hmem
        · have hidx := Option.some.inj (encodeFin_injective N he)
          have hidx_val : sol.allEdges.idxOf e.1 = r.val := congrArg Fin.val hidx
          apply Subtype.ext
          have hget := List.getElem_idxOf (xs := sol.allEdges) (x := e.1)
            (List.idxOf_lt_length_of_mem hmem)
          simpa [er, hidx_val] using hget.symm
        · cases encodeFin_injective N he
      · rintro rfl
        exact her
    rw [hfilt, Finset.card_singleton]

/-- **Perfect Completeness (Unpaired Many-to-Many `k`-DPC, Section 4, `main.tex:354`)**:
If the prover holds an unpaired `k`-disjoint covering path solution `sol`, the honest deployment
`honestUnpairedDeployment G sol` is always accepted by the verifier. -/
theorem unpairedDPC_perfect_completeness {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (inst : TerminalPairs G k) (sol : UnpairedDPC G inst) :
    unpairedDPCAccepts G inst (honestUnpairedDeployment G sol) := by
  let D := honestUnpairedDeployment G sol
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun v hv ↦ ?_, honestUnpairedDeployment_globalAccepts G sol⟩
  · obtain ⟨e₀, he0, hother⟩ := honestUnpairedDeployment_src_spec G sol i
    refine ⟨?_, fun c' hc' e ↦ ?_⟩
    · have hfilt : (Finset.univ.filter fun e : G.incidenceSet (inst.src i) ↦
          D.type1 ⟨e.1, e.2.1⟩ i = .heart) = {e₀} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases he : e = e₀
        · subst he; simp [D, he0]
        · simp [D, hother e he, he]
      rw [hfilt, Finset.card_singleton]
    · by_cases he : e = e₀
      · subst he; rw [he0, encodeFin_some_of_ne hc']
      · rw [hother e he, encodeFin_none_apply]
  · obtain ⟨e₀, he0, hother⟩ := honestUnpairedDeployment_snk_spec G sol j
    refine ⟨sol.perm.symm j, ?_, fun c' hc' e ↦ ?_⟩
    · have hfilt : (Finset.univ.filter fun e : G.incidenceSet (inst.snk j) ↦
          D.type1 ⟨e.1, e.2.1⟩ (sol.perm.symm j) = .heart) = {e₀} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases he : e = e₀
        · subst he; simp [D, he0]
        · simp [D, hother e he, he]
      rw [hfilt, Finset.card_singleton]
    · by_cases he : e = e₀
      · subst he; rw [he0, encodeFin_some_of_ne hc']
      · rw [hother e he, encodeFin_none_apply]
  · obtain ⟨c, e₁, e₂, a, he₁₂, ht1₁, ht1₂, hother, ht2₁, ht2₂⟩ :=
      honestUnpairedDeployment_nonTerminal_spec G sol hv
    refine ⟨⟨c, ?_, fun c' hc' e ↦ ?_⟩, fun c' a₁ a₂ hne ha₁ ha₂ ↦ ?_⟩
    · have hfilt : (Finset.univ.filter fun e : G.incidenceSet v ↦
          D.type1 ⟨e.1, e.2.1⟩ c = .heart) = {e₁, e₂} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases h1 : e = e₁
        · subst h1; simp [D, ht1₁]
        · by_cases h2 : e = e₂
          · subst h2; simp [D, ht1₂]
          · simp [D, hother e h1 h2, h1, h2]
      rw [hfilt, Finset.card_pair he₁₂]
    · by_cases h1 : e = e₁
      · subst h1; rw [ht1₁, encodeFin_some_of_ne hc']
      · by_cases h2 : e = e₂
        · subst h2; rw [ht1₂, encodeFin_some_of_ne hc']
        · rw [hother e h1 h2, encodeFin_none_apply]
    · have hmem : ∀ a' : G.incidenceSet v, D.type1 ⟨a'.1, a'.2.1⟩ c' = .heart →
          a' = e₁ ∨ a' = e₂ := by
        intro a' ha'
        by_contra hnot
        push Not at hnot
        rw [hother a' hnot.1 hnot.2, encodeFin_none_apply] at ha'
        cases ha'
      rcases hmem a₁ ha₁ with rfl | rfl <;> rcases hmem a₂ ha₂ with rfl | rfl
      · exact (hne rfl).elim
      · rw [ht2₁, ht2₂, adjacentCheckPasses_encodeFin_iff]
        exact ⟨a, shiftDownPerm _ a, rfl, rfl, Or.inr (shiftUpPerm_shiftDownPerm a).symm⟩
      · rw [ht2₂, ht2₁, adjacentCheckPasses_encodeFin_iff]
        exact ⟨shiftDownPerm _ a, a, rfl, rfl, Or.inl rfl⟩
      · exact (hne rfl).elim

/-- **Perfect Completeness (Paired Many-to-Many `k`-DPC, Section 4, `main.tex:354`)**:
If the prover holds a paired `k`-disjoint covering path solution `sol`, the honest deployment
`honestPairedDeployment G sol` is always accepted by the verifier. -/
theorem pairedDPC_perfect_completeness {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (inst : TerminalPairs G k) (sol : PairedDPC G inst) :
    pairedDPCAccepts G inst (honestPairedDeployment G sol) := by
  have hunp := unpairedDPC_perfect_completeness G inst sol.toUnpairedDPC
  refine ⟨hunp.1, fun i ↦ ?_, hunp.2.2.1, hunp.2.2.2⟩
  obtain ⟨e₀, he0, hother⟩ := honestUnpairedDeployment_snk_spec G sol.toUnpairedDPC i
  have he0' : (honestPairedDeployment G sol).type1 ⟨e₀.1, e₀.2.1⟩ = encodeFin k (some i) := by
    simpa [honestPairedDeployment, PairedDPC.toUnpairedDPC] using he0
  refine ⟨?_, fun c' hc' e ↦ ?_⟩
  · have hfilt : (Finset.univ.filter fun e : G.incidenceSet (inst.snk i) ↦
        (honestPairedDeployment G sol).type1 ⟨e.1, e.2.1⟩ i = .heart) = {e₀} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases he : e = e₀
      · subst he; simp [he0']
      · simp [honestPairedDeployment, hother e he, he]
    rw [hfilt, Finset.card_singleton]
  · by_cases he : e = e₀
    · subst he; rw [he0', encodeFin_some_of_ne hc']
    · rw [honestPairedDeployment, hother e he, encodeFin_none_apply]

/-! ### Card Complexity Bounds (Section 4, `main.tex:356`) -/

/-- Exact number of edge-deployed encoding cards used by the many-to-many `k`-disjoint covering
path protocol: each edge receives a Type I stack of `k` cards and a Type II stack of `|V| - k`
cards. -/
def dpcEncodingCards {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  G.edgeFinset.card * (k + (Fintype.card V - k))

/-- Section 4 cancellation (`main.tex:356`): whenever `k ≤ |V|`, the parameter `k` cancels out
completely and the number of edge-deployed encoding cards is identically `|E| * |V|`. -/
theorem dpcEncodingCards_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ Fintype.card V) :
    dpcEncodingCards G k = G.edgeFinset.card * Fintype.card V := by
  unfold dpcEncodingCards
  rw [Nat.add_sub_cancel' hk]

/-- Total physical cards including reusable indexing cards (`maxDegree` row indices for Matrix 1,
`k` column indices for Matrix 1, and `|V| - k` row indices for Matrix 2). -/
def dpcTotalCards {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  dpcEncodingCards G k + G.maxDegree + k + (Fintype.card V - k)

/-- Section 4 card complexity (`main.tex:356`): for any finite simple graph `G` with `k ≤ |V|`
and `|E| ≥ 1`, the many-to-many `k`-disjoint covering path protocol uses `Θ(|E| |V|)` cards
(explicitly, `|E| * |V| ≤ dpcTotalCards G k ≤ 3 * |E| * |V|`). -/
theorem dpcTotalCards_theta_bounds {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : k ≤ Fintype.card V) (hE : 1 ≤ G.edgeFinset.card) :
    G.edgeFinset.card * Fintype.card V ≤ dpcTotalCards G k ∧
      dpcTotalCards G k ≤ 3 * (G.edgeFinset.card * Fintype.card V) := by
  have hmax : G.maxDegree ≤ Fintype.card V := by
    rw [SimpleGraph.maxDegree]
    cases h : (Finset.univ.image fun v ↦ G.degree v).max with
    | bot => simp
    | coe m =>
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.mem_of_max h)
      simp only [WithBot.unbotD_coe]
      have hlt := G.degree_lt_card_verts v
      omega
  unfold dpcTotalCards
  rw [dpcEncodingCards_eq G hk]
  have h2 : Fintype.card V ≤ G.edgeFinset.card * Fintype.card V :=
    Nat.le_mul_of_pos_left _ hE
  constructor
  · omega
  · omega

end Papers.arxiv_2202_04113
