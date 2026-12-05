module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Shakiba, "Online Correlation Clustering
   for Dynamic Complete Signed Graphs", arXiv:2211.07000, https://arxiv.org/abs/2211.07000.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Online Correlation Clustering on Dynamic Complete Signed Graphs

This module formalizes the foundational definitions of Ali Shakiba,
"Online Correlation Clustering for Dynamic Complete Signed Graphs" (`arXiv:2211.07000`,
Sections 2 and 3):

- Complete undirected signed graphs `CompleteSignedGraph` represented by their positive
  subgraph $G^+ = G[E^+]$ (`SimpleGraph V`), together with the min-disagree correlation
  clustering objective `correlationClusteringCost` (Eq. (1)).
- Single-edge sign flip `flipEdge` on $G^+$ (transforming $G^+$ into $H^+$).
- $\varepsilon$-non-agreement `nonAgreement` and $\varepsilon$-agreement `IsEpsAgreement`
  (Definition 1, Eq. (2)).
- Agreement count `agreeCount`, $\varepsilon$-lightness `IsEpsLight`, and $\varepsilon$-heaviness
  `IsEpsHeavy` (Definition 2, Eq. (3)).
- The sparsified graph `sparsifiedGraph` ($\widetilde{G^+}$) and the offline
  `CorrelationClustering` output `offlineClustering` (Algorithm 1).
- The local affected vertex set `affectedSet` ($S = N_{G^+}(u) \cup N_{G^+}(v) \cup \{u, v\}$)
  and $\varepsilon$-critical edges/vertices `IsEpsCriticalEdge`, `IsEpsCriticalVertex`
  (Definition 3).

## Main definitions

- `CompleteSignedGraph`: a complete undirected signed graph on `V` specified by `posGraph`.
- `correlationClusteringCost`: the min-disagree correlation clustering cost (Eq. (1)).
- `flipEdge`: flips the sign of a single edge `{u, v}` in $G^+$.
- `nonAgreement`, `IsEpsAgreement`: $\varepsilon$-agreement between vertices (Definition 1).
- `agreeFinset`, `agreeCount`, `IsEpsLight`, `IsEpsHeavy`: $\varepsilon$-lightness (Definition 2).
- `sparsifiedGraph`, `offlineClustering`: the sparsified graph $\widetilde{G^+}$ and offline
  clustering $\mathcal{C}$ of Algorithm 1.
- `affectedSet`: the local affected neighborhood $S = N_{G^+}(u) \cup N_{G^+}(v) \cup \{u, v\}$.
- `IsEpsCriticalEdge`, `IsEpsCriticalVertex`: $\varepsilon$-critical edges and vertices
  (Definition 3).

## Main results

- `flipEdge_involutive`, `flipEdge_symm`, `flipEdge_neighborFinset_of_ne`,
  `flipEdge_neighborFinset_left_of_not_adj`, `flipEdge_neighborFinset_left_of_adj`.
- `isEpsLight_iff_div_lt`, `isEpsLight_iff_pos_deg_and_div_lt`, `agreeCount_le_degree`.
- `affectedSet_flipEdge`: invariance of $S$ under flipping `{u, v}`.
- `mem_offlineClustering_iff`: characterization of clusters as reachability classes of
  $\widetilde{G^+}$.

## References

- Ali Shakiba, "Online Correlation Clustering for Dynamic Complete Signed Graphs",
  `arXiv:2211.07000` (2022).
- Vincent Cohen-Addad, Silvio Lattanzi, Slobodan Mitrović, Ashkan Norouzi-Fard,
  Nikos Parotsidis, Jakub Tarnawski, "Correlation Clustering in Constant Many Parallel Rounds",
  ICML 2021.
-/

public section

namespace Papers.arxiv_2211_07000

section SignedGraph

variable {V : Type*}

/-- A complete undirected signed graph $G = (V, E^+, E^-)$, canonically represented by its
positive subgraph $G^+ = (V, E^+)$; every unordered pair of distinct vertices not in $E^+$
belongs to $E^-$. -/
@[ext]
public structure CompleteSignedGraph (V : Type*) where
  /-- The positive subgraph $G^+ = G[E^+]$. -/
  posGraph : SimpleGraph V

/-- The negative subgraph $G^- = (V, E^-)$ of a complete signed graph is the complement of
its positive subgraph $G^+$. -/
@[expose]
public def CompleteSignedGraph.negGraph (G : CompleteSignedGraph V) : SimpleGraph V :=
  G.posGraphᶜ

@[simp]
public theorem CompleteSignedGraph.negGraph_adj (G : CompleteSignedGraph V) {u v : V} :
    G.negGraph.Adj u v ↔ u ≠ v ∧ ¬ G.posGraph.Adj u v :=
  SimpleGraph.compl_adj G.posGraph u v

/-- Predicate testing whether the two endpoints of an unordered pair lie in the same cluster
under cluster labeling `c : V → ι`. -/
@[expose]
public def sameClusterSym2 {ι : Type*} (c : V → ι) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v => c u = c v, fun _ _ => propext eq_comm⟩

@[simp]
public theorem sameClusterSym2_mk {ι : Type*} (c : V → ι) (u v : V) :
    sameClusterSym2 c s(u, v) ↔ c u = c v :=
  Iff.rfl

public instance instDecidablePredSameClusterSym2 {ι : Type*} [DecidableEq ι] (c : V → ι) :
    DecidablePred (sameClusterSym2 c) :=
  fun e => e.rec (fun u v => inferInstanceAs (Decidable (c u = c v)))
    (fun _ _ _ _ _ => Subsingleton.elim _ _)

/-- Min-disagree correlation clustering cost (Eq. (1)): the number of positive edges whose
endpoints lie in distinct clusters plus the number of negative edges whose endpoints lie in
the same cluster. -/
public noncomputable def correlationClusteringCost [Fintype V]
    (G : CompleteSignedGraph V) {ι : Type*} (c : V → ι) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e : Sym2 V =>
      e ∈ G.posGraph.edgeSet ∧ ¬ sameClusterSym2 c e)).card +
    (Finset.univ.filter (fun e : Sym2 V =>
      e ∈ G.negGraph.edgeSet ∧ sameClusterSym2 c e)).card

public theorem correlationClusteringCost_eq_edgeFinset_sum [Fintype V]
    (G : CompleteSignedGraph V) [Fintype G.posGraph.edgeSet] [Fintype G.negGraph.edgeSet]
    {ι : Type*} [DecidableEq ι] (c : V → ι) :
    correlationClusteringCost G c =
      (G.posGraph.edgeFinset.filter (fun e => ¬ sameClusterSym2 c e)).card +
      (G.negGraph.edgeFinset.filter (fun e => sameClusterSym2 c e)).card := by
  classical
  unfold correlationClusteringCost
  congr 1 <;>
  · apply congrArg Finset.card
    ext e
    simp [SimpleGraph.mem_edgeFinset]

/-- Flipping the sign of a single unordered pair `{u, v}` in $G^+$: if `u ≠ v`, toggles
adjacency between `u` and `v` while leaving all other pairs unchanged. -/
@[expose]
public def flipEdge [DecidableEq V] (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj a b := if s(a, b) = s(u, v) then a ≠ b ∧ ¬ G.Adj a b else G.Adj a b
  symm := ⟨fun a b h => by
    rw [Sym2.eq_swap] at h
    split_ifs at h ⊢ with heq
    · exact ⟨h.1.symm, fun hba => h.2 hba.symm⟩
    · exact h.symm⟩
  loopless := ⟨fun a h => by
    split_ifs at h with heq
    · exact h.1 rfl
    · exact G.loopless.irrefl a h⟩

public theorem flipEdge_adj [DecidableEq V] (G : SimpleGraph V) (u v a b : V) :
    (flipEdge G u v).Adj a b ↔
      if s(a, b) = s(u, v) then a ≠ b ∧ ¬ G.Adj a b else G.Adj a b :=
  Iff.rfl

public theorem flipEdge_adj_of_ne [DecidableEq V] (G : SimpleGraph V) {u v a b : V}
    (hne : s(a, b) ≠ s(u, v)) :
    (flipEdge G u v).Adj a b ↔ G.Adj a b := by
  simp [flipEdge_adj, hne]

public theorem flipEdge_adj_endpoints [DecidableEq V] (G : SimpleGraph V) {u v : V}
    (huv : u ≠ v) :
    (flipEdge G u v).Adj u v ↔ ¬ G.Adj u v := by
  simp [flipEdge_adj, huv]

public theorem flipEdge_symm [DecidableEq V] (G : SimpleGraph V) (u v : V) :
    flipEdge G u v = flipEdge G v u := by
  ext a b
  simp only [flipEdge_adj, Sym2.eq_swap (a := u) (b := v)]

public theorem flipEdge_involutive [DecidableEq V] (G : SimpleGraph V) (u v : V) :
    flipEdge (flipEdge G u v) u v = G := by
  ext a b
  by_cases h : s(a, b) = s(u, v)
  · simp only [flipEdge_adj, h, ↓reduceIte, not_and, not_not]
    constructor
    · intro ⟨hab, himp⟩
      exact himp hab
    · intro hadj
      exact ⟨hadj.ne, fun _ => hadj⟩
  · simp [flipEdge_adj, h]

/-- Flipping the sign of `{u, v}` on a `CompleteSignedGraph`. -/
@[expose]
public def CompleteSignedGraph.flipSign [DecidableEq V]
    (G : CompleteSignedGraph V) (u v : V) : CompleteSignedGraph V :=
  ⟨flipEdge G.posGraph u v⟩

public instance instDecidableRelFlipEdgeAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : DecidableRel (flipEdge G u v).Adj := by
  intro a b
  change Decidable (if s(a, b) = s(u, v) then a ≠ b ∧ ¬ G.Adj a b else G.Adj a b)
  infer_instance

end SignedGraph

section AgreementAndLightness

variable {V : Type*} [Fintype V]

public theorem max_degree_pos_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (h : G.Adj u v) : 0 < max (G.degree u) (G.degree v) := by
  have hu : 0 < G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, by simp [h]⟩
  exact lt_of_lt_of_le hu (le_max_left _ _)

variable [DecidableEq V]

/-- Flipping `{u, v}` does not change the neighborhood of any vertex `w ∉ {u, v}`. -/
public theorem flipEdge_neighborFinset_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    (flipEdge G u v).neighborFinset w = G.neighborFinset w := by
  ext x
  simp only [SimpleGraph.mem_neighborFinset]
  apply flipEdge_adj_of_ne
  intro heq
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hwu rfl
  · exact hwv rfl

/-- Flipping `{u, v}` from `-` to `+` inserts `v` into $N_{G^+}(u)$. -/
public theorem flipEdge_neighborFinset_left_of_not_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v) :
    (flipEdge G u v).neighborFinset u = insert v (G.neighborFinset u) := by
  ext x
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert]
  by_cases hxv : x = v
  · subst hxv
    simp [flipEdge_adj, huv, hnot]
  · have hne : s(u, x) ≠ s(u, v) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxv rfl
      · exact huv rfl
    simp [flipEdge_adj_of_ne G hne, hxv]

/-- Flipping `{u, v}` from `-` to `+` inserts `u` into $N_{G^+}(v)$. -/
public theorem flipEdge_neighborFinset_right_of_not_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v) :
    (flipEdge G u v).neighborFinset v = insert u (G.neighborFinset v) := by
  ext x
  have hmem : (flipEdge G u v).Adj v x ↔ (flipEdge G v u).Adj v x := by
    rw [flipEdge_symm]
  rw [SimpleGraph.mem_neighborFinset, hmem, ← SimpleGraph.mem_neighborFinset,
    flipEdge_neighborFinset_left_of_not_adj G huv.symm (fun h => hnot h.symm)]

/-- Flipping `{u, v}` from `+` to `-` erases `v` from $N_{G^+}(u)$. -/
public theorem flipEdge_neighborFinset_left_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hadj : G.Adj u v) :
    (flipEdge G u v).neighborFinset u = (G.neighborFinset u).erase v := by
  ext x
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
  by_cases hxv : x = v
  · subst hxv
    simp [flipEdge_adj, hadj]
  · have hne : s(u, x) ≠ s(u, v) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxv rfl
      · exact hadj.ne rfl
    simp [flipEdge_adj_of_ne G hne, hxv]

/-- Flipping `{u, v}` from `+` to `-` erases `u` from $N_{G^+}(v)$. -/
public theorem flipEdge_neighborFinset_right_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hadj : G.Adj u v) :
    (flipEdge G u v).neighborFinset v = (G.neighborFinset v).erase u := by
  ext x
  have hmem : (flipEdge G u v).Adj v x ↔ (flipEdge G v u).Adj v x := by
    rw [flipEdge_symm]
  rw [SimpleGraph.mem_neighborFinset, hmem, ← SimpleGraph.mem_neighborFinset,
    flipEdge_neighborFinset_left_of_adj G hadj.symm]

/-- Degree invariance for vertices outside `{u, v}` under `flipEdge`. -/
public theorem flipEdge_degree_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    (flipEdge G u v).degree w = G.degree w := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree,
    flipEdge_neighborFinset_of_ne G hwu hwv]

/-- Degree of `u` increases by 1 when flipping `{u, v}` from `-` to `+`. -/
public theorem flipEdge_degree_left_of_not_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v) :
    (flipEdge G u v).degree u = G.degree u + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    flipEdge_neighborFinset_left_of_not_adj G huv hnot,
    Finset.card_insert_of_notMem (by simp [hnot]),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- Degree of `v` increases by 1 when flipping `{u, v}` from `-` to `+`. -/
public theorem flipEdge_degree_right_of_not_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v) :
    (flipEdge G u v).degree v = G.degree v + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    flipEdge_neighborFinset_right_of_not_adj G huv hnot,
    Finset.card_insert_of_notMem (by
      rw [SimpleGraph.mem_neighborFinset]
      exact fun h => hnot h.symm),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- Degree of `u` decreases by 1 when flipping `{u, v}` from `+` to `-`. -/
public theorem flipEdge_degree_left_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hadj : G.Adj u v) :
    (flipEdge G u v).degree u = G.degree u - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    flipEdge_neighborFinset_left_of_adj G hadj,
    Finset.card_erase_of_mem (by simp [hadj]),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- Degree of `v` decreases by 1 when flipping `{u, v}` from `+` to `-`. -/
public theorem flipEdge_degree_right_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hadj : G.Adj u v) :
    (flipEdge G u v).degree v = G.degree v - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    flipEdge_neighborFinset_right_of_adj G hadj,
    Finset.card_erase_of_mem (by simp [hadj.symm]),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- The $\varepsilon$-non-agreement ratio of vertices `u` and `v` in $G^+$ (Definition 1,
Eq. (2)):
$$\textsc{NonAgreement}_{G^+}(u, v) =
  \frac{|N_{G^+}(u) \Delta N_{G^+}(v)|}{\max\{|N_{G^+}(u)|, |N_{G^+}(v)|\}}.$$ -/
public noncomputable def nonAgreement (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : ℝ :=
  ((symmDiff (G.neighborFinset u) (G.neighborFinset v)).card : ℝ) /
    ((max (G.degree u) (G.degree v) : ℕ) : ℝ)

public theorem nonAgreement_eq (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    nonAgreement G u v =
      ((symmDiff (G.neighborFinset u) (G.neighborFinset v)).card : ℝ) /
        ((max (G.degree u) (G.degree v) : ℕ) : ℝ) := by
  rfl

public theorem nonAgreement_symm (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    nonAgreement G u v = nonAgreement G v u := by
  unfold nonAgreement
  rw [symmDiff_comm, max_comm]

public theorem nonAgreement_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    0 ≤ nonAgreement G u v := by
  unfold nonAgreement
  positivity

/-- Definition 1 ($\varepsilon$-agreement, `def:eps:agree`, Eq. (2)): vertices `u` and `v`
are in $\varepsilon$-agreement in $G^+$ iff they are adjacent in $G^+$ and
$\textsc{NonAgreement}_{G^+}(u, v) < \varepsilon$. -/
public def IsEpsAgreement (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (u v : V) : Prop :=
  G.Adj u v ∧ nonAgreement G u v < ε

public theorem isEpsAgreement_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (u v : V) :
    IsEpsAgreement G ε u v ↔ G.Adj u v ∧ nonAgreement G u v < ε :=
  Iff.rfl

public theorem isEpsAgreement_nonAgreement {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε : ℝ} {u v : V} (h : IsEpsAgreement G ε u v) : nonAgreement G u v < ε :=
  h.2

public theorem isEpsAgreement_symm {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε : ℝ} {u v : V} (h : IsEpsAgreement G ε u v) : IsEpsAgreement G ε v u :=
  ⟨h.1.symm, by rw [nonAgreement_symm]; exact h.2⟩

public theorem isEpsAgreement_comm (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (u v : V) : IsEpsAgreement G ε u v ↔ IsEpsAgreement G ε v u :=
  ⟨isEpsAgreement_symm, isEpsAgreement_symm⟩

public theorem isEpsAgreement_irrefl (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (u : V) : ¬ IsEpsAgreement G ε u u :=
  fun h => G.loopless.irrefl u h.1

public theorem isEpsAgreement_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε : ℝ} {u v : V} (h : IsEpsAgreement G ε u v) : G.Adj u v :=
  h.1

/-- The set of vertices in $\varepsilon$-agreement with `u` in $G^+$. -/
public noncomputable def agreeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => IsEpsAgreement G ε u w)

public theorem mem_agreeFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε : ℝ} {u w : V} : w ∈ agreeFinset G ε u ↔ IsEpsAgreement G ε u w := by
  classical
  simp [agreeFinset]

public theorem agreeFinset_subset_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (u : V) : agreeFinset G ε u ⊆ G.neighborFinset u := by
  intro w hw
  rw [SimpleGraph.mem_neighborFinset]
  exact (mem_agreeFinset.mp hw).1

/-- The number of vertices in $\varepsilon$-agreement with `u` in $G^+$ (Definition 2). -/
public noncomputable def agreeCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (u : V) : ℕ :=
  (agreeFinset G ε u).card

public theorem agreeCount_eq_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (u : V) : agreeCount G ε u = (agreeFinset G ε u).card := by
  rfl

public theorem agreeCount_le_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (u : V) : agreeCount G ε u ≤ G.degree u := by
  rw [agreeCount, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card (agreeFinset_subset_neighborFinset G ε u)

/-- Definition 2 ($\varepsilon$-lightness, `eq:lightness`, Eq. (3)): vertex `u` is
$\varepsilon$-light in $G^+$ iff $\agreecnt_{G^+}(u) < \varepsilon \cdot |N_{G^+}(u)|$
(division-free cross-multiplication of Eq. (3), avoiding the totalized `0 / 0 = 0` artifact
at isolated vertices; equivalent to $\agreecnt_{G^+}(u) / |N_{G^+}(u)| < \varepsilon$ for
every vertex of positive degree via `isEpsLight_iff_div_lt`). -/
public def IsEpsLight (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (u : V) : Prop :=
  (agreeCount G ε u : ℝ) < ε * (G.degree u : ℝ)

public theorem isEpsLight_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (u : V) :
    IsEpsLight G ε u ↔ (agreeCount G ε u : ℝ) < ε * (G.degree u : ℝ) :=
  Iff.rfl

/-- A vertex is $\varepsilon$-heavy iff it is not $\varepsilon$-light (Definition 2). -/
public def IsEpsHeavy (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (u : V) : Prop :=
  ¬ IsEpsLight G ε u

public theorem isEpsHeavy_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (u : V) : IsEpsHeavy G ε u ↔ ¬ IsEpsLight G ε u :=
  Iff.rfl

public theorem isEpsLight_iff_div_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε : ℝ} {u : V} (hdeg : 0 < G.degree u) :
    IsEpsLight G ε u ↔ (agreeCount G ε u : ℝ) / (G.degree u : ℝ) < ε := by
  have hpos : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr hdeg
  unfold IsEpsLight
  exact (div_lt_iff₀ hpos).symm

public theorem isEpsLight_iff_pos_deg_and_div_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε : ℝ} {u : V} :
    IsEpsLight G ε u ↔ 0 < G.degree u ∧ (agreeCount G ε u : ℝ) / (G.degree u : ℝ) < ε := by
  constructor
  · intro h
    by_cases hd : 0 < G.degree u
    · exact ⟨hd, (isEpsLight_iff_div_lt hd).mp h⟩
    · exfalso
      have hd0 : G.degree u = 0 := Nat.eq_zero_of_not_pos hd
      have ha0 : agreeCount G ε u = 0 := Nat.eq_zero_of_le_zero (hd0 ▸ agreeCount_le_degree G ε u)
      unfold IsEpsLight at h
      simp [hd0, ha0] at h
  · rintro ⟨hd, hdiv⟩
    exact (isEpsLight_iff_div_lt hd).mpr hdiv

public theorem not_isEpsLight_of_degree_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε : ℝ} {u : V} (hdeg : G.degree u = 0) : ¬ IsEpsLight G ε u := by
  intro h
  exact absurd ((isEpsLight_iff_pos_deg_and_div_lt.mp h).1) (by omega)

/-- Algorithm 1 (Lines 3–5): the sparsified positive graph $\widetilde{G^+}$, retaining all
edges of $G^+$ whose endpoints are in $\varepsilon$-agreement and not both $\varepsilon$-light. -/
public def sparsifiedGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) : SimpleGraph V where
  Adj u v := IsEpsAgreement G ε u v ∧ ¬ (IsEpsLight G ε u ∧ IsEpsLight G ε v)
  symm := ⟨fun _ _ h => ⟨isEpsAgreement_symm h.1, fun ⟨hv, hu⟩ => h.2 ⟨hu, hv⟩⟩⟩
  loopless := ⟨fun u h => isEpsAgreement_irrefl G ε u h.1⟩

public theorem sparsifiedGraph_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (u v : V) :
    (sparsifiedGraph G ε).Adj u v ↔
      IsEpsAgreement G ε u v ∧ ¬ (IsEpsLight G ε u ∧ IsEpsLight G ε v) :=
  Iff.rfl

public theorem sparsifiedGraph_le (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) :
    sparsifiedGraph G ε ≤ G :=
  fun _ _ h => h.1.1

/-- Algorithm 1 (`alg:correlation:clustering`, Line 6): the offline clustering $\mathcal{C}$
returned by $\textsc{CorrelationClustering}(G, \varepsilon)$, namely the set of vertex
supports of connected components of $\widetilde{G^+}$. -/
public def offlineClustering (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) : Set (Set V) :=
  Set.range (fun c : (sparsifiedGraph G ε).ConnectedComponent => c.supp)

public theorem mem_offlineClustering_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (C : Set V) :
    C ∈ offlineClustering G ε ↔
      ∃ v : V, C = {w : V | (sparsifiedGraph G ε).Reachable v w} := by
  unfold offlineClustering
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨v, hv⟩ := c.exists_rep
    refine ⟨v, ?_⟩
    rw [← hv]
    ext w
    change w ∈ ((sparsifiedGraph G ε).connectedComponentMk v).supp ↔
      (sparsifiedGraph G ε).Reachable v w
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  · rintro ⟨v, rfl⟩
    refine ⟨(sparsifiedGraph G ε).connectedComponentMk v, ?_⟩
    ext w
    change w ∈ ((sparsifiedGraph G ε).connectedComponentMk v).supp ↔
      (sparsifiedGraph G ε).Reachable v w
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩

public theorem singleton_mem_offlineClustering_of_isolated (G : SimpleGraph V)
    [DecidableRel G.Adj] (ε : ℝ) {v : V}
    (hiso : ∀ w : V, ¬ (sparsifiedGraph G ε).Adj v w) :
    ({v} : Set V) ∈ offlineClustering G ε := by
  rw [mem_offlineClustering_iff]
  refine ⟨v, ?_⟩
  ext w
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro rfl
    exact SimpleGraph.Reachable.refl w
  · rintro ⟨p⟩
    cases p with
    | nil => rfl
    | cons hadj _ => exact absurd hadj (hiso _)

/-- The local affected vertex set $S = N_{G^+}(u) \cup N_{G^+}(v) \cup \{u, v\}$ for a
single edge-sign flip on `{u, v}`. -/
public def affectedSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : Finset V :=
  G.neighborFinset u ∪ G.neighborFinset v ∪ {u, v}

public theorem mem_affectedSet (G : SimpleGraph V) [DecidableRel G.Adj] (u v w : V) :
    w ∈ affectedSet G u v ↔ G.Adj u w ∨ G.Adj v w ∨ w = u ∨ w = v := by
  simp only [affectedSet, Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

public theorem affectedSet_symm (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    affectedSet G u v = affectedSet G v u := by
  ext w
  simp only [mem_affectedSet]
  tauto

public theorem left_mem_affectedSet (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    u ∈ affectedSet G u v := by
  simp [mem_affectedSet]

public theorem right_mem_affectedSet (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    v ∈ affectedSet G u v := by
  simp [mem_affectedSet]

public theorem card_affectedSet_le (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (affectedSet G u v).card ≤ G.degree u + G.degree v + 2 := by
  unfold affectedSet
  calc
    (G.neighborFinset u ∪ G.neighborFinset v ∪ {u, v}).card
        ≤ (G.neighborFinset u ∪ G.neighborFinset v).card + ({u, v} : Finset V).card :=
          Finset.card_union_le _ _
    _ ≤ (G.neighborFinset u).card + (G.neighborFinset v).card + 2 := by
          gcongr
          · exact Finset.card_union_le _ _
          · exact Finset.card_le_two
    _ = G.degree u + G.degree v + 2 := by
          simp [SimpleGraph.card_neighborFinset_eq_degree]

/-- Flipping `{u, v}` preserves the local affected vertex set $S$. -/
public theorem affectedSet_flipEdge (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    affectedSet (flipEdge G u v) u v = affectedSet G u v := by
  ext w
  simp only [mem_affectedSet]
  by_cases hwu : w = u
  · simp [hwu]
  · by_cases hwv : w = v
    · simp [hwv]
    · have hu : s(u, w) ≠ s(u, v) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · exact hwv rfl
        · exact hwu rfl
      have hv : s(v, w) ≠ s(u, v) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
        · exact hwv rfl
        · exact hwu rfl
      simp [flipEdge_adj_of_ne G hu, flipEdge_adj_of_ne G hv, hwu, hwv]

/-- Definition 3 ($\varepsilon$-critical edge, `def:eps:critical`): a positive edge $e$ of
$G^+$ whose removal modifies the connected components of the sparsified graph
$\widetilde{G^+}$. -/
public def IsEpsCriticalEdge (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ offlineClustering (G.deleteEdges {e}) ε ≠ offlineClustering G ε

public theorem isEpsCriticalEdge_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (e : Sym2 V) :
    IsEpsCriticalEdge G ε e ↔
      e ∈ G.edgeSet ∧ offlineClustering (G.deleteEdges {e}) ε ≠ offlineClustering G ε :=
  Iff.rfl

/-- Definition 3 ($\varepsilon$-critical vertex, `def:eps:critical`): a vertex $v$ whose
removal modifies the connected components among the remaining vertices in the sparsified
graph $\widetilde{G^+}$. -/
public def IsEpsCriticalVertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (v : V) : Prop :=
  ∃ x y : {w : V // w ≠ v},
    ¬ ((sparsifiedGraph (G.induce {w : V | w ≠ v}) ε).Reachable x y ↔
       (sparsifiedGraph G ε).Reachable x.1 y.1)

public theorem isEpsCriticalVertex_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (v : V) :
    IsEpsCriticalVertex G ε v ↔
      ∃ x y : {w : V // w ≠ v},
        ¬ ((sparsifiedGraph (G.induce {w : V | w ≠ v}) ε).Reachable x y ↔
           (sparsifiedGraph G ε).Reachable x.1 y.1) :=
  Iff.rfl

end AgreementAndLightness

end Papers.arxiv_2211_07000
