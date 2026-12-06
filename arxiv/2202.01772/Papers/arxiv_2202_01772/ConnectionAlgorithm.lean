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

public import Papers.arxiv_2202_01772.ConnectionGraph
public import Papers.arxiv_2202_01772.GabowEnumeration
public import Papers.arxiv_2202_01772.GabowCorrectness

/-!
# Algorithm 3: Finding All Connections in the Shifting Graph

Formalizes Section 5 (Algorithm 3, ) of Daniel Collin, *How to find all
connections in the Pantelides algorithm for delay differential-algebraic equations*
(`arXiv:2202.01772`).

Given a shifting graph $G^S = (V_E^S \dot\cup V_V^S, E^S)$, an exposed equation node
$F_j \in V_E^S$, and a matching $\mathcal{M}$ (encoded either relationally as `M : Set (V_E × V_V)`
or via an assignment map `assign : V_E → Option V_V`), Algorithm 3 constructs the connection
digraph $H = (V_H, E_H)$ (`connectionDigraph G M F_j`), enumerates all spanning arborescences
rooted at $F_j$ via Algorithm 2 (`enumSpanningTrees` / `enumSpanningTreesOfList`), and replaces
each directed arc $(F_i, F_\ell)$ with the alternating step $(F_i, v_k, F_\ell)$ where
$(v_k, F_\ell) \in \mathcal{M}$.

## Main declarations

- `arborescenceToConnectionOfAssign`, `arborescenceToConnectionOfAssign_eq`: Computable
  reconstruction of a connection from a spanning arborescence using `assign : V_E → Option V_V`
  (lines 6–11 of ) and agreement with `arborescenceToConnection`.
- `findAllConnectionsOfList`, `findAllConnectionsOfList_spec`, `findAllConnectionsOfList_nodup`:
  Computable list-parameterized Algorithm 3 with exactness and
  duplicate-freeness proofs.
- `findAllConnections`, `findAllConnections_spec`, `findAllConnections_nodup`,
  `length_findAllConnections`: Canonical Algorithm 3, proving that it
  enumerates every finite connection for `F_j` with respect to `M` exactly once.
- `findImplicitConnections`, `findImplicitConnections_spec`, `findImplicitConnections_nodup`:
  Extraction of all implicit connections (`IsImplicitConnection`) from `findAllConnections`.

## Source correspondence

Compiled source `Paper_Daniel_Collin.tex` (`arXiv:2202.01772`):
- Section 5, Algorithm 3: `arborescenceToConnectionOfAssign`,
  `findAllConnectionsOfList`, `findAllConnections`, `findAllConnections_spec`,
  `findAllConnections_nodup`.
- Section 2, Equation `(4)`–`(5)`: `findImplicitConnections`,
  `findImplicitConnections_spec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_01772

section ConnectionAlgorithm

variable {V_E V_V : Type*}

/-- Computes the connection `Finset (V_E × V_V × V_E)` corresponding to an arc set `B` in
`connectionDigraph G M F_j` using the matching lookup `assign : V_E → Option V_V`
(Algorithm 3, lines 6–11, ). -/
@[nolint defsWithUnderscore]
def arborescenceToConnectionOfAssign
    {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)} {F_j : V_E}
    (assign : V_E → Option V_V)
    (B : Finset (ConnectionVertex G M F_j × ConnectionVertex G M F_j)) :
    Finset (V_E × V_V × V_E) :=
  B.attach.filterMap
    (fun e ↦ (assign e.1.2.1).map fun v ↦ (e.1.1.1, v, e.1.2.1))
    (by
      intro a b x ha hb
      simp only [Option.mem_def, Option.map_eq_some_iff] at ha hb
      obtain ⟨va, _, rfl⟩ := ha
      obtain ⟨vb, _, heq⟩ := hb
      simp only [Prod.mk.injEq] at heq
      have h1 : a.1.1 = b.1.1 := Subtype.ext heq.1.symm
      have h2 : a.1.2 = b.1.2 := Subtype.ext heq.2.2.symm
      ext <;> simp [h1, h2])

/-- Whenever `assign` represents the matching `M` (`assign f = some v ↔ (f, v) ∈ M`),
`arborescenceToConnectionOfAssign assign B` agrees with `arborescenceToConnection hM B` on every
subgraph `B` of `connectionDigraph G M F_j`. -/
theorem arborescenceToConnectionOfAssign_eq
    {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)} (hM : G.IsMatching M) {F_j : V_E}
    {assign : V_E → Option V_V} (hassign : ∀ (f : V_E) (v : V_V), assign f = some v ↔ (f, v) ∈ M)
    {B : Finset (ConnectionVertex G M F_j × ConnectionVertex G M F_j)}
    (hsub : ∀ e ∈ B, (connectionDigraph G M F_j).Adj e.1 e.2) :
    arborescenceToConnectionOfAssign assign B = arborescenceToConnection hM B := by
  ext ⟨a, v, b⟩
  rw [mem_arborescenceToConnection_iff]
  unfold arborescenceToConnectionOfAssign
  simp only [Finset.mem_filterMap, Finset.mem_attach, true_and, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨⟨u, w⟩, huwB⟩, v', hv', heq⟩
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    have hadj : (connectionDigraph G M F_j).Adj u w := hsub (u, w) huwB
    have hm1 : (w.1, v') ∈ M := (hassign w.1 v').mp hv'
    have hm2 : (w.1, matchedVarOfEdge hM hadj) ∈ M :=
      ((isAltStep_iff ..).mp (matchedVarOfEdge_spec hM hadj)).2
    exact ⟨u, w, hadj, huwB, rfl, rfl, hM.eq_of_left hm2 hm1⟩
  · rintro ⟨u, w, hadj, huwB, rfl, rfl, rfl⟩
    refine ⟨⟨(u, w), huwB⟩, matchedVarOfEdge hM hadj, ?_, rfl⟩
    exact (hassign w.1 (matchedVarOfEdge hM hadj)).mpr
      ((isAltStep_iff ..).mp (matchedVarOfEdge_spec hM hadj)).2

/-- **Algorithm 3 (, computable list-parameterized version)**: Constructs
`connectionDigraph G M F_j`, enumerates all spanning arborescences rooted at
`connectionRoot G M F_j` via `enumSpanningTreesOfList`, and reconstructs each connection via
`arborescenceToConnectionOfAssign assign`. -/
@[nolint defsWithUnderscore]
def findAllConnectionsOfList [DecidableEq V_E]
    {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)} (F_j : V_E)
    [Fintype (ConnectionVertex G M F_j)] [DecidableRel (connectionDigraph G M F_j).Adj]
    (assign : V_E → Option V_V)
    (edgeList : List (ConnectionVertex G M F_j × ConnectionVertex G M F_j)) :
    List (Finset (V_E × V_V × V_E)) :=
  (enumSpanningTreesOfList (connectionDigraph G M F_j) edgeList (connectionRoot G M F_j)).map
    (arborescenceToConnectionOfAssign assign)

/-- **Exactness of Algorithm 3 (, computable variant)**: For finite `V_E`,
matching `M` represented by `assign`, exposed equation `F_j`, and duplicate-free `edgeList`
covering all arcs of `connectionDigraph G M F_j`, `findAllConnectionsOfList` contains a finite
set `C` if and only if `C` is a connection for `F_j` with respect to `M`. -/
theorem findAllConnectionsOfList_spec [Finite V_E] [DecidableEq V_E]
    {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)} (hM : G.IsMatching M) {F_j : V_E}
    [Fintype (ConnectionVertex G M F_j)] [DecidableRel (connectionDigraph G M F_j).Adj]
    {assign : V_E → Option V_V} (hassign : ∀ (f : V_E) (v : V_V), assign f = some v ↔ (f, v) ∈ M)
    {edgeList : List (ConnectionVertex G M F_j × ConnectionVertex G M F_j)}
    (hnodup : edgeList.Nodup)
    (hcomplete : ∀ e, (connectionDigraph G M F_j).Adj e.1 e.2 → e ∈ edgeList)
    (hexp : IsExposed M F_j) (C : Finset (V_E × V_V × V_E)) :
    C ∈ findAllConnectionsOfList F_j assign edgeList ↔
      IsConnection G M F_j (C : Set (V_E × V_V × V_E)) := by
  unfold findAllConnectionsOfList
  simp only [List.mem_map, enumSpanningTreesOfList_spec _ hnodup hcomplete]
  constructor
  · rintro ⟨B, hB, rfl⟩
    rw [arborescenceToConnectionOfAssign_eq hM hassign ((isSpanningArborescence_def ..).mp hB).1]
    exact isConnection_arborescenceToConnection hM hexp hB
  · intro hC
    refine ⟨connectionToArcSet hM hexp C, isSpanningArborescence_connectionToArcSet hM hexp hC, ?_⟩
    rw [arborescenceToConnectionOfAssign_eq hM hassign
      ((isSpanningArborescence_def ..).mp (isSpanningArborescence_connectionToArcSet hM hexp hC)).1]
    exact arborescenceToConnection_connectionToArcSet hM hexp hC

/-- **Duplicate-freeness of Algorithm 3 (, computable variant)**:
`findAllConnectionsOfList` emits each connection at most once (`Nodup`). -/
theorem findAllConnectionsOfList_nodup [DecidableEq V_E]
    {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)} (hM : G.IsMatching M) {F_j : V_E}
    [Fintype (ConnectionVertex G M F_j)] [DecidableRel (connectionDigraph G M F_j).Adj]
    {assign : V_E → Option V_V} (hassign : ∀ (f : V_E) (v : V_V), assign f = some v ↔ (f, v) ∈ M)
    {edgeList : List (ConnectionVertex G M F_j × ConnectionVertex G M F_j)}
    (hnodup : edgeList.Nodup)
    (hcomplete : ∀ e, (connectionDigraph G M F_j).Adj e.1 e.2 → e ∈ edgeList)
    (hexp : IsExposed M F_j) :
    (findAllConnectionsOfList F_j assign edgeList).Nodup := by
  unfold findAllConnectionsOfList
  refine (enumSpanningTreesOfList_nodup _ hnodup hcomplete _).map_on ?_
  intro B₁ hB₁ B₂ hB₂ heq
  have hB₁_arb :=
    ((isSpanningArborescence_def ..).mp
      ((enumSpanningTreesOfList_spec _ hnodup hcomplete _ B₁).mp hB₁)).1
  have hB₂_arb :=
    ((isSpanningArborescence_def ..).mp
      ((enumSpanningTreesOfList_spec _ hnodup hcomplete _ B₂).mp hB₂)).1
  rw [arborescenceToConnectionOfAssign_eq hM hassign hB₁_arb,
    arborescenceToConnectionOfAssign_eq hM hassign hB₂_arb] at heq
  have hinv := congrArg (connectionToArcSet hM hexp) heq
  rwa [connectionToArcSet_arborescenceToConnection hM hexp hB₁_arb,
    connectionToArcSet_arborescenceToConnection hM hexp hB₂_arb] at hinv

/-- **Algorithm 3**: Given a bipartite shifting graph `G`, a matching `M`,
and an exposed equation node `F_j`, constructs `connectionDigraph G M F_j`, enumerates all
spanning arborescences rooted at `connectionRoot G M F_j` via `enumSpanningTrees`, and converts
each spanning arborescence to its corresponding connection via `arborescenceToConnection hM`. -/
@[nolint defsWithUnderscore]
noncomputable def findAllConnections [Finite V_E] [DecidableEq V_E]
    {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)} (hM : G.IsMatching M) (F_j : V_E) :
    List (Finset (V_E × V_V × V_E)) := by
  classical
  let _ : Fintype V_E := Fintype.ofFinite V_E
  exact (enumSpanningTrees (connectionDigraph G M F_j) (connectionRoot G M F_j)).map
    (arborescenceToConnection hM)

/-- **Exactness of Algorithm 3**: For finite `V_E`, matching `M`, and exposed
equation node `F_j`, `findAllConnections hM F_j` contains a finite set `C` if and only if `C`
is a connection for `F_j` with respect to `M`. -/
theorem findAllConnections_spec [Finite V_E] [DecidableEq V_E]
    {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)} (hM : G.IsMatching M) {F_j : V_E}
    (hexp : IsExposed M F_j) (C : Finset (V_E × V_V × V_E)) :
    C ∈ findAllConnections hM F_j ↔ IsConnection G M F_j (C : Set (V_E × V_V × V_E)) := by
  classical
  let _ : Fintype V_E := Fintype.ofFinite V_E
  unfold findAllConnections
  simp only [List.mem_map, enumSpanningTrees_spec]
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact isConnection_arborescenceToConnection hM hexp hB
  · intro hC
    exact ⟨connectionToArcSet hM hexp C, isSpanningArborescence_connectionToArcSet hM hexp hC,
      arborescenceToConnection_connectionToArcSet hM hexp hC⟩

/-- **Duplicate-freeness of Algorithm 3**: `findAllConnections hM F_j`
contains no duplicate connections (`Nodup`). -/
theorem findAllConnections_nodup [Finite V_E] [DecidableEq V_E]
    {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)} (hM : G.IsMatching M) {F_j : V_E}
    (hexp : IsExposed M F_j) :
    (findAllConnections hM F_j).Nodup := by
  classical
  let _ : Fintype V_E := Fintype.ofFinite V_E
  unfold findAllConnections
  refine (enumSpanningTrees_nodup _ _).map_on ?_
  intro B₁ hB₁ B₂ hB₂ heq
  have hB₁_arb := ((isSpanningArborescence_def ..).mp ((enumSpanningTrees_spec _ _ B₁).mp hB₁)).1
  have hB₂_arb := ((isSpanningArborescence_def ..).mp ((enumSpanningTrees_spec _ _ B₂).mp hB₂)).1
  have hinv := congrArg (connectionToArcSet hM hexp) heq
  rwa [connectionToArcSet_arborescenceToConnection hM hexp hB₁_arb,
    connectionToArcSet_arborescenceToConnection hM hexp hB₂_arb] at hinv

/-- The number of connections returned by Algorithm 3 (`findAllConnections hM F_j`) equals the
number of spanning arborescences returned by Algorithm 2 (`enumSpanningTrees`) on the connection
digraph. -/
theorem length_findAllConnections [Finite V_E] [DecidableEq V_E]
    {G : BipartiteGraph V_E V_V} {M : Set (V_E × V_V)} (hM : G.IsMatching M) (F_j : V_E) :
    (findAllConnections hM F_j).length =
      (by
        classical
        let _ : Fintype V_E := Fintype.ofFinite V_E
        exact (enumSpanningTrees (connectionDigraph G M F_j) (connectionRoot G M F_j)).length) := by
  classical
  unfold findAllConnections
  simp

/-- Filtering the output of Algorithm 3 (`findAllConnections`) on `shiftingGraph Occurs` to
connections that are not explicit in `ddaeGraph Occurs` (`IsImplicitConnection`). -/
@[nolint defsWithUnderscore]
noncomputable def findImplicitConnections {K : Type*} [Finite V_E] [DecidableEq V_E]
    (Occurs : V_E → K → ℤ → ℕ → Prop)
    {M : Set (V_E × (K × ℤ))} (hM : (shiftingGraph Occurs).IsMatching M) (F_j : V_E) :
    List (Finset (V_E × (K × ℤ) × V_E)) := by
  classical
  exact (findAllConnections hM F_j).filter fun C ↦
    decide (IsImplicitConnection Occurs (C : Set (V_E × (K × ℤ) × V_E)))

/-- Exactness and duplicate-freeness of `findImplicitConnections`: `C` belongs to
`findImplicitConnections Occurs hM F_j` if and only if `C` is both a connection for exposed `F_j`
with respect to `M` and an implicit connection (`IsImplicitConnection Occurs C`). -/
theorem findImplicitConnections_spec {K : Type*} [Finite V_E] [DecidableEq V_E]
    (Occurs : V_E → K → ℤ → ℕ → Prop)
    {M : Set (V_E × (K × ℤ))} (hM : (shiftingGraph Occurs).IsMatching M) {F_j : V_E}
    (hexp : IsExposed M F_j) (C : Finset (V_E × (K × ℤ) × V_E)) :
    C ∈ findImplicitConnections Occurs hM F_j ↔
      IsConnection (shiftingGraph Occurs) M F_j (C : Set (V_E × (K × ℤ) × V_E)) ∧
        IsImplicitConnection Occurs (C : Set (V_E × (K × ℤ) × V_E)) := by
  classical
  unfold findImplicitConnections
  simp only [List.mem_filter, decide_eq_true_eq, findAllConnections_spec hM hexp]

/-- `findImplicitConnections` emits no duplicate implicit connections (`Nodup`). -/
theorem findImplicitConnections_nodup {K : Type*} [Finite V_E] [DecidableEq V_E]
    (Occurs : V_E → K → ℤ → ℕ → Prop)
    {M : Set (V_E × (K × ℤ))} (hM : (shiftingGraph Occurs).IsMatching M) {F_j : V_E}
    (hexp : IsExposed M F_j) :
    (findImplicitConnections Occurs hM F_j).Nodup := by
  classical
  unfold findImplicitConnections
  exact (findAllConnections_nodup hM hexp).filter _

end ConnectionAlgorithm

end Papers.arxiv_2202_01772
