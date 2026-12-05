module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rey Anaya, Alvaro Belmonte, Nathan Shank,
   Elise Sinani, Bryan Walker, "Generalized Bondage Number: The $k$-synchronous bondage number
   of a graph", arXiv:2208.07484, https://arxiv.org/abs/2208.07484. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07484.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Bondage and $k$-Synchronous Bondage Numbers of Path and Cycle Graphs

Formalizes the bondage and $k$-synchronous bondage numbers of path graphs $P_n$
(`SimpleGraph.pathGraph n`) and cycle graphs $C_n$ (`SimpleGraph.cycleGraph n`) from Anaya,
Belmonte, Shank, Sinani, and Walker, *Generalized Bondage Number: The $k$-synchronous bondage
number of a graph* (`arXiv:2208.07484`).

## Main declarations

- **Domination numbers of paths and cycles**:
  `dominationNumber_pathGraph` ($\gamma(P_n) = \lceil n / 3 \rceil = (n + 2) / 3$),
  `dominationNumber_cycleGraph` ($\gamma(C_n) = \lceil n / 3 \rceil = (n + 2) / 3$).
- **Domination number of edge-deleted path graphs**:
  `dominationNumber_pathGraph_deleteEdges_le`
  ($\gamma(P_n - E) \le (n + 2 |E| + 2) / 3$),
  `leftmostPathEdges`, `dominationNumber_pathGraph_deleteLeftmost`
  ($\gamma(P_n - E_y) = (n + 2y + 2) / 3$).
- **Path bondage numbers**:
  `syncBondageNumber_pathGraph`, `nat_ceil_three_mul_sub_one_div_two`, `bondageNumber_pathGraph`,
  `IsPendantEdge`, `exists_isMinBondageSet_mem_of_isPendantEdge_pathGraph`,
  `syncBondageNumber_two_pathGraph`.
- **Cycle edge deletion and cycle bondage numbers**:
  `cycleGraph_deleteEdges_singleton_iso_pathGraph`, `syncBondageNumber_cycleGraph_eq_add_one`,
  `syncBondageNumber_cycleGraph`.

## Source correspondence

- `KSynchronousBondage.tex`, Theorem 3.2 (`\label{pathbondage}`, lines 153–161; Fink et al. 1990):
  `bondageNumber_pathGraph`.
- `KSynchronousBondage.tex`, Lemma 3.3 (`\label{leftmost}`, lines 165–177):
  `IsPendantEdge`, `exists_isMinBondageSet_mem_of_isPendantEdge_pathGraph`.
- `KSynchronousBondage.tex`, Theorem 3.4 (`\label{paths}`, lines 181–196):
  `syncBondageNumber_two_pathGraph`.
- `KSynchronousBondage.tex`, Theorem 4.6 (`\label{\Sb{k}Paths}`, lines 276–309):
  `syncBondageNumber_pathGraph`, `nat_ceil_three_mul_sub_one_div_two`.
- `KSynchronousBondage.tex`, Theorem 4.7 (`\label{\Sb{k}Cycles}`, lines 314–321):
  `cycleGraph_deleteEdges_singleton_iso_pathGraph`, `syncBondageNumber_cycleGraph_eq_add_one`,
  `syncBondageNumber_cycleGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_07484

open SimpleGraph

variable {V : Type*}

/-! ### 1. Closed-Neighborhood Cardinality Bounds for Path and Cycle Graphs -/

/-- If every vertex in a finite graph $G$ has closed neighborhood of cardinality at most $3$,
then every dominating finset $S$ satisfies $|V| \le 3 |S|$. -/
theorem card_le_three_mul_card_of_isDominatingSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hdeg : ∀ v : V, (G.closedNeighborFinset v).card ≤ 3)
    {S : Finset V} (hS : G.IsDominatingSet (S : Set V)) :
    Fintype.card V ≤ 3 * S.card := by
  have huniv := (G.isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ S).mp hS
  rw [G.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset] at huniv
  calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ = (S.biUnion G.closedNeighborFinset).card := by rw [huniv]
    _ ≤ ∑ v ∈ S, (G.closedNeighborFinset v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ S, 3 := Finset.sum_le_sum fun v _ ↦ hdeg v
    _ = 3 * S.card := by simp [mul_comm]

/-- If every vertex in a finite graph $G$ has closed neighborhood of cardinality at most $3$,
then $\lceil |V| / 3 \rceil = (|V| + 2) / 3 \le \gamma(G)$. -/
theorem div_three_le_dominationNumber_of_card_closedNeighborFinset_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hdeg : ∀ v : V, (G.closedNeighborFinset v).card ≤ 3) :
    (Fintype.card V + 2) / 3 ≤ G.dominationNumber := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  have hle := card_le_three_mul_card_of_isDominatingSet hdeg hS
  omega

/-- Every vertex in `pathGraph n` has closed neighborhood of cardinality at most $3$. -/
theorem card_closedNeighborFinset_pathGraph_le (n : ℕ) (v : Fin n) :
    ((pathGraph n).closedNeighborFinset v).card ≤ 3 := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  have hsub : ((pathGraph n).closedNeighborFinset v).image Fin.val ⊆
      ({v.val - 1, v.val, v.val + 1} : Finset ℕ) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
    rw [mem_closedNeighborFinset, pathGraph_adj, Fin.ext_iff] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact (Finset.card_insert_le _ _).trans (by simp)

/-- In any spanning subgraph $G \le \mathrm{pathGraph}\,n$, every vertex has closed neighborhood
of cardinality at most $3$. -/
theorem card_closedNeighborFinset_le_three_of_le_pathGraph {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ≤ pathGraph n) (v : Fin n) :
    (G.closedNeighborFinset v).card ≤ 3 := by
  have hsub : G.closedNeighborFinset v ⊆ (pathGraph n).closedNeighborFinset v := by
    intro w hw
    rw [mem_closedNeighborFinset] at hw ⊢
    exact hw.imp id fun hadj ↦ hG hadj
  exact (Finset.card_le_card hsub).trans (card_closedNeighborFinset_pathGraph_le n v)

/-- Every vertex in `cycleGraph n` has closed neighborhood of cardinality at most $3$. -/
theorem card_closedNeighborFinset_cycleGraph_le (n : ℕ) (v : Fin n) :
    ((cycleGraph n).closedNeighborFinset v).card ≤ 3 := by
  match n with
  | 0 => exact v.elim0
  | 1 => exact (Finset.card_le_univ _).trans (by simp)
  | m + 2 =>
    rw [closedNeighborFinset_def, cycleGraph_neighborFinset]
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact (Finset.card_insert_le _ _).trans (by simp)

/-! ### 2. Domination Number of Edge-Deleted Path Graphs and $\gamma(P_n) = \lceil n / 3 \rceil$ -/

/-- Order-preserving shift embedding `Fin (n - d) ↪ Fin n` sending `i` to `i + d`. -/
def shiftFinEmbedding (n d : ℕ) : Fin (n - d) ↪ Fin n where
  toFun i := ⟨i.val + d, by omega⟩
  inj' i j hij := by
    ext
    have := congrArg Fin.val hij
    dsimp at this
    omega

@[simp]
lemma shiftFinEmbedding_val (n d : ℕ) (i : Fin (n - d)) :
    (shiftFinEmbedding n d i).val = i.val + d := by
  rfl

/-- Pullback of an edge finset $E \subseteq \mathrm{Sym2}(\mathrm{Fin}\,n)$ along
`shiftFinEmbedding n d` to `Fin (n - d)`. -/
def pullbackPathEdges (n d : ℕ) (E : Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin (n - d))) :=
  Finset.univ.filter fun z ↦ Sym2.map (shiftFinEmbedding n d) z ∈ E

@[simp]
lemma mem_pullbackPathEdges {n d : ℕ} {E : Finset (Sym2 (Fin n))} {z : Sym2 (Fin (n - d))} :
    z ∈ pullbackPathEdges n d E ↔ Sym2.map (shiftFinEmbedding n d) z ∈ E := by
  simp [pullbackPathEdges]

lemma card_pullbackPathEdges_le (n d : ℕ) (E : Finset (Sym2 (Fin n))) :
    (pullbackPathEdges n d E).card ≤ E.card := by
  rw [← Finset.card_image_of_injective _ (Sym2.map.injective (shiftFinEmbedding n d).injective)]
  refine Finset.card_le_card ?_
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
  exact mem_pullbackPathEdges.mp hw

lemma card_pullbackPathEdges_add_one_le {n d : ℕ} {E : Finset (Sym2 (Fin n))}
    {a b : Fin n} (he : s(a, b) ∈ E) (ha : a.val < d) :
    (pullbackPathEdges n d E).card + 1 ≤ E.card := by
  have hsub : (pullbackPathEdges n d E).image (Sym2.map (shiftFinEmbedding n d)) ⊆
      E.erase s(a, b) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    rw [mem_pullbackPathEdges] at hw
    rw [Finset.mem_erase]
    refine ⟨?_, hw⟩
    intro hEq
    have hmem : a ∈ Sym2.map (shiftFinEmbedding n d) w := by
      rw [hEq]
      exact Sym2.mem_mk_left a b
    rcases Sym2.mem_map.mp hmem with ⟨u, _, hu⟩
    have hval := congrArg Fin.val hu
    rw [shiftFinEmbedding_val] at hval
    omega
  have hcard : (pullbackPathEdges n d E).card ≤ (E.erase s(a, b)).card := by
    rw [← Finset.card_image_of_injective _ (Sym2.map.injective (shiftFinEmbedding n d).injective)]
    exact Finset.card_le_card hsub
  have herase : (E.erase s(a, b)).card + 1 = E.card := Finset.card_erase_add_one he
  omega

private lemma pathGraph_deleteEdges_adj_shiftFinEmbedding {n d : ℕ} (E : Finset (Sym2 (Fin n)))
    (u v : Fin (n - d)) :
    ((pathGraph (n - d)).deleteEdges
      (pullbackPathEdges n d E : Set (Sym2 (Fin (n - d))))).Adj u v ↔
      ((pathGraph n).deleteEdges (E : Set (Sym2 (Fin n)))).Adj
        (shiftFinEmbedding n d u) (shiftFinEmbedding n d v) := by
  simp only [deleteEdges_adj, pathGraph_adj, shiftFinEmbedding_val, Finset.mem_coe,
    mem_pullbackPathEdges, Sym2.map_mk]
  refine and_congr_left' ?_
  omega

/-- Inductive step for dominating an edge-deleted path graph: if a vertex $r$ dominates the first
$d$ vertices $\{0, \dots, d - 1\}$ in $\mathrm{pathGraph}\,n - E$, then
$\gamma(\mathrm{pathGraph}\,n - E) \le 1 + \gamma(\mathrm{pathGraph}\,(n - d) - E')$. -/
private lemma dominationNumber_pathGraph_deleteEdges_step {n d : ℕ} (E : Finset (Sym2 (Fin n)))
    (r : Fin n)
    (hr : ∀ x : Fin n, x.val < d →
      x = r ∨ ((pathGraph n).deleteEdges (E : Set (Sym2 (Fin n)))).Adj x r) :
    ((pathGraph n).deleteEdges (E : Set (Sym2 (Fin n)))).dominationNumber ≤
      1 + ((pathGraph (n - d)).deleteEdges
        (pullbackPathEdges n d E : Set (Sym2 (Fin (n - d))))).dominationNumber := by
  obtain ⟨S', hS', hcard'⟩ :=
    ((pathGraph (n - d)).deleteEdges
      (pullbackPathEdges n d E :
        Set (Sym2 (Fin (n - d))))).exists_isDominatingSet_card_eq_dominationNumber
  set S : Finset (Fin n) := insert r (S'.map (shiftFinEmbedding n d))
  have hdom : ((pathGraph n).deleteEdges (E : Set (Sym2 (Fin n)))).IsDominatingSet
      (S : Set (Fin n)) := by
    intro u hu
    have hu' : u ≠ r ∧ u ∉ S'.map (shiftFinEmbedding n d) := by
      simpa [S] using hu
    by_cases hud : u.val < d
    · rcases hr u hud with rfl | hadj
      · exact (hu'.1 rfl).elim
      · exact ⟨r, by simp [S], hadj⟩
    · let u₀ : Fin (n - d) := ⟨u.val - d, by omega⟩
      have hu₀_eq : shiftFinEmbedding n d u₀ = u := by
        ext
        simp [u₀]
        omega
      have hu₀_notMem : u₀ ∉ S' := by
        intro hmem
        apply hu'.2
        rw [← hu₀_eq]
        exact Finset.mem_map_of_mem _ hmem
      obtain ⟨v₀, hv₀, hadj₀⟩ := hS' u₀ hu₀_notMem
      refine ⟨shiftFinEmbedding n d v₀, ?_, ?_⟩
      · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hv₀))
      · rw [← hu₀_eq]
        exact (pathGraph_deleteEdges_adj_shiftFinEmbedding E u₀ v₀).mp hadj₀
  have hle :=
    ((pathGraph n).deleteEdges (E : Set (Sym2 (Fin n)))).dominationNumber_le_of_isDominatingSet hdom
  have hScard : S.card ≤ 1 + S'.card := by
    calc S.card ≤ (S'.map (shiftFinEmbedding n d)).card + 1 := Finset.card_insert_le _ _
      _ = 1 + S'.card := by rw [Finset.card_map, add_comm]
  rw [hcard'] at hScard
  exact hle.trans hScard

/-- For every $n \in \mathbb{N}$ and every edge subset $E$, deleting $E$ from $P_n$ yields a
graph with domination number at most $\lfloor (n + 2 |E| + 2) / 3 \rfloor$. -/
theorem dominationNumber_pathGraph_deleteEdges_le (n : ℕ) (E : Finset (Sym2 (Fin n))) :
    ((pathGraph n).deleteEdges (E : Set (Sym2 (Fin n)))).dominationNumber ≤
      (n + 2 * E.card + 2) / 3 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · rcases n with _ | _ | n
      · simp
      · refine (((pathGraph 1).deleteEdges
            (E : Set (Sym2 (Fin 1)))).dominationNumber_le_card).trans ?_
        simp; omega
      · omega
    · let v₀ : Fin n := ⟨0, by omega⟩
      let v₁ : Fin n := ⟨1, by omega⟩
      by_cases he₀ : s(v₀, v₁) ∈ E
      · have hstep := dominationNumber_pathGraph_deleteEdges_step (d := 1) E v₀ (by
          intro x hx; left; ext; dsimp [v₀]; omega)
        have hih := ih (n - 1) (by omega) (pullbackPathEdges n 1 E)
        have hcard := card_pullbackPathEdges_add_one_le (d := 1) he₀ (by dsimp [v₀]; omega)
        omega
      · rcases eq_or_lt_of_le hn2 with rfl | hn3
        · have hstep := dominationNumber_pathGraph_deleteEdges_step (d := 2) E v₀ (by
            intro x hx
            rcases Nat.eq_zero_or_pos x.val with hx0 | hx1
            · left; ext; dsimp [v₀]; omega
            · right
              have hxv₁ : x = v₁ := by ext; dsimp [v₁]; omega
              rw [hxv₁, deleteEdges_adj, pathGraph_adj, Finset.mem_coe, Sym2.eq_swap]
              exact ⟨by dsimp [v₀, v₁]; omega, he₀⟩)
          have hzero : ((pathGraph (2 - 2)).deleteEdges
              (pullbackPathEdges 2 2 E : Set (Sym2 (Fin (2 - 2))))).dominationNumber = 0 := by
            simp
          omega
        · let v₂ : Fin n := ⟨2, by omega⟩
          by_cases he₁ : s(v₁, v₂) ∈ E
          · have hstep := dominationNumber_pathGraph_deleteEdges_step (d := 2) E v₀ (by
              intro x hx
              rcases Nat.eq_zero_or_pos x.val with hx0 | hx1
              · left; ext; dsimp [v₀]; omega
              · right
                have hxv₁ : x = v₁ := by ext; dsimp [v₁]; omega
                rw [hxv₁, deleteEdges_adj, pathGraph_adj, Finset.mem_coe, Sym2.eq_swap]
                exact ⟨by dsimp [v₀, v₁]; omega, he₀⟩)
            have hih := ih (n - 2) (by omega) (pullbackPathEdges n 2 E)
            have hcard := card_pullbackPathEdges_add_one_le (d := 2) he₁ (by dsimp [v₁]; omega)
            omega
          · have hstep := dominationNumber_pathGraph_deleteEdges_step (d := 3) E v₁ (by
              intro x hx
              rcases Decidable.lt_or_eq_of_le (by omega : x.val ≤ 2) with hx2 | hx2
              · rcases Nat.eq_zero_or_pos x.val with hx0 | hx1
                · right
                  have hxv₀ : x = v₀ := by ext; dsimp [v₀]; omega
                  rw [hxv₀, deleteEdges_adj, pathGraph_adj, Finset.mem_coe]
                  exact ⟨by dsimp [v₀, v₁]; omega, he₀⟩
                · left; ext; dsimp [v₁]; omega
              · right
                have hxv₂ : x = v₂ := by ext; dsimp [v₂]; omega
                rw [hxv₂, deleteEdges_adj, pathGraph_adj, Finset.mem_coe, Sym2.eq_swap]
                exact ⟨by dsimp [v₁, v₂]; omega, he₁⟩)
            have hih := ih (n - 3) (by omega) (pullbackPathEdges n 3 E)
            have hcard := card_pullbackPathEdges_le n 3 E
            omega

/-- The domination number of the path graph $P_n$ on $n$ vertices is
$\gamma(P_n) = \lceil n / 3 \rceil = (n + 2) / 3$. -/
theorem dominationNumber_pathGraph (n : ℕ) :
    (pathGraph n).dominationNumber = (n + 2) / 3 := by
  refine le_antisymm ?_ ?_
  · simpa using dominationNumber_pathGraph_deleteEdges_le n ∅
  · simpa using div_three_le_dominationNumber_of_card_closedNeighborFinset_le
      (card_closedNeighborFinset_pathGraph_le n)

/-- The domination number of the cycle graph $C_n$ on $n$ vertices is
$\gamma(C_n) = \lceil n / 3 \rceil = (n + 2) / 3$. -/
theorem dominationNumber_cycleGraph (n : ℕ) :
    (cycleGraph n).dominationNumber = (n + 2) / 3 := by
  refine le_antisymm ?_ ?_
  · exact (dominationNumber_anti pathGraph_le_cycleGraph).trans_eq (dominationNumber_pathGraph n)
  · simpa using div_three_le_dominationNumber_of_card_closedNeighborFinset_le
      (card_closedNeighborFinset_cycleGraph_le n)

/-! ### 3. Deleting the Leftmost $y$ Edges of $P_n$ -/

/-- The $i$-th leftmost edge $s(i, i + 1)$ of `pathGraph n` for $i < y < n$. -/
def leftmostPathEdge (n y : ℕ) (hy : y < n) (i : Fin y) : Sym2 (Fin n) :=
  s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)

@[simp]
lemma leftmostPathEdge_apply (n y : ℕ) (hy : y < n) (i : Fin y) :
    leftmostPathEdge n y hy i = s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩) := by
  rfl

lemma leftmostPathEdge_injective (n y : ℕ) (hy : y < n) :
    Function.Injective (leftmostPathEdge n y hy) := by
  intro i j hij
  simp only [leftmostPathEdge_apply, Sym2.eq_iff] at hij
  ext
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.mk.inj_iff.mp h1
  · have h1' : i.val = j.val + 1 := Fin.mk.inj_iff.mp h1
    have h2' : i.val + 1 = j.val := Fin.mk.inj_iff.mp h2
    omega

/-- The finset of the leftmost $y$ edges $\{s(0, 1), s(1, 2), \dots, s(y - 1, y)\}$ of
`pathGraph n` for $y < n$. -/
def leftmostPathEdges (n y : ℕ) (hy : y < n) : Finset (Sym2 (Fin n)) :=
  (Finset.univ : Finset (Fin y)).map ⟨leftmostPathEdge n y hy, leftmostPathEdge_injective n y hy⟩

@[simp]
theorem mem_leftmostPathEdges {n y : ℕ} (hy : y < n) {e : Sym2 (Fin n)} :
    e ∈ leftmostPathEdges n y hy ↔ ∃ i : Fin y, leftmostPathEdge n y hy i = e := by
  simp [leftmostPathEdges]

@[simp]
theorem card_leftmostPathEdges (n y : ℕ) (hy : y < n) :
    (leftmostPathEdges n y hy).card = y := by
  simp [leftmostPathEdges]

theorem leftmostPathEdges_subset_edgeSet (n y : ℕ) (hy : y < n) :
    ((leftmostPathEdges n y hy : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) ⊆
      (pathGraph n).edgeSet := by
  rintro e he
  rw [Finset.mem_coe, mem_leftmostPathEdges] at he
  rcases he with ⟨i, rfl⟩
  rw [leftmostPathEdge_apply, mem_edgeSet, pathGraph_adj]
  left
  rfl

/-- In `pathGraph n` with `leftmostPathEdges n y hy` deleted, every vertex $u < y$ is isolated. -/
theorem not_adj_deleteEdges_leftmostPathEdges_of_lt {n y : ℕ} (hy : y < n)
    {u v : Fin n} (hu : u.val < y) :
    ¬ ((pathGraph n).deleteEdges
      (leftmostPathEdges n y hy : Set (Sym2 (Fin n)))).Adj u v := by
  rw [deleteEdges_adj, pathGraph_adj, Finset.mem_coe, not_and]
  intro hadj
  rw [not_not, mem_leftmostPathEdges]
  rcases hadj with huv | hvu
  · refine ⟨⟨u.val, hu⟩, ?_⟩
    rw [leftmostPathEdge_apply, Sym2.eq_iff]
    left
    exact ⟨by ext; rfl, by ext; dsimp; omega⟩
  · refine ⟨⟨v.val, by omega⟩, ?_⟩
    rw [leftmostPathEdge_apply, Sym2.eq_iff]
    right
    exact ⟨by ext; rfl, by ext; dsimp; omega⟩

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_filter]
    intro _ _ h1 h2
    exact h2 h1

/-- Deleting the leftmost $y < n$ edges of $P_n$ produces $y$ isolated vertices and a path
component of order $n - y$, hence has exact domination number
$\gamma(P_n - E_y) = y + \lceil (n - y) / 3 \rceil = (n + 2y + 2) / 3$. -/
theorem dominationNumber_pathGraph_deleteLeftmost (n y : ℕ) (hy : y < n) :
    ((pathGraph n).deleteEdges
      (leftmostPathEdges n y hy : Set (Sym2 (Fin n)))).dominationNumber =
      (n + 2 * y + 2) / 3 := by
  set H := (pathGraph n).deleteEdges (leftmostPathEdges n y hy : Set (Sym2 (Fin n)))
  refine le_antisymm ?_ ?_
  · simpa [H, card_leftmostPathEdges] using
      dominationNumber_pathGraph_deleteEdges_le n (leftmostPathEdges n y hy)
  · obtain ⟨S, hS, hScard⟩ := H.exists_isDominatingSet_card_eq_dominationNumber
    let p : Fin n → Prop := fun u ↦ u.val < y
    let S₁ := S.filter p
    let S₂ := S.filter (fun u ↦ ¬ p u)
    let U₁ := (Finset.univ : Finset (Fin n)).filter p
    let U₂ := (Finset.univ : Finset (Fin n)).filter (fun u ↦ ¬ p u)
    have hS_split : S₁.card + S₂.card = S.card :=
      card_filter_add_card_filter_not S p
    have hU_split : U₁.card + U₂.card = n := by
      simpa using card_filter_add_card_filter_not (Finset.univ : Finset (Fin n)) p
    have hS₁_eq : S₁ = U₁ := by
      ext u
      simp only [S₁, U₁, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hu
      by_contra huS
      obtain ⟨v, _, hadj⟩ := hS u huS
      exact not_adj_deleteEdges_leftmostPathEdges_of_lt hy hu hadj
    have hU₁_card : U₁.card = y := by
      let emb : Fin y ↪ Fin n :=
        ⟨fun i : Fin y ↦ ⟨i.val, by omega⟩, fun i j hij ↦ by
          ext
          exact Fin.mk.inj_iff.mp hij⟩
      have himg : U₁ = (Finset.univ : Finset (Fin y)).map emb := by
        ext u
        simp only [U₁, p, emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hu ↦ ⟨⟨u.val, hu⟩, rfl⟩,
          fun ⟨i, hi⟩ ↦ by
            have hval : i.val = u.val := Fin.mk.inj_iff.mp hi
            omega⟩
      rw [himg, Finset.card_map, Finset.card_fin]
    have hU₂_sub : U₂ ⊆ S₂.biUnion H.closedNeighborFinset := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rw [Finset.mem_biUnion]
      by_cases huS : u ∈ S
      · exact ⟨u, Finset.mem_filter.mpr ⟨huS, hu.2⟩, H.self_mem_closedNeighborFinset u⟩
      · obtain ⟨v, hvS, hadj⟩ := hS u huS
        have hv_not_lt : ¬ p v := fun hv_lt ↦
          not_adj_deleteEdges_leftmostPathEdges_of_lt hy hv_lt hadj.symm
        exact ⟨v, Finset.mem_filter.mpr ⟨hvS, hv_not_lt⟩,
          (H.mem_closedNeighborFinset v u).mpr (Or.inr hadj.symm)⟩
    have hU₂_card : U₂.card ≤ 3 * S₂.card := by
      calc U₂.card ≤ (S₂.biUnion H.closedNeighborFinset).card := Finset.card_le_card hU₂_sub
        _ ≤ ∑ v ∈ S₂, (H.closedNeighborFinset v).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ S₂, 3 := Finset.sum_le_sum fun v _ ↦
            card_closedNeighborFinset_le_three_of_le_pathGraph
              ((pathGraph n).deleteEdges_le _) v
        _ = 3 * S₂.card := by simp [mul_comm]
    have hS₁_card : S₁.card = y := hS₁_eq.symm ▸ hU₁_card
    omega

/-! ### 4. Bondage Numbers and Pendant Edges of Path Graphs -/

/-- For every positive integer $k \ge 1$,
$\lceil (3k - 1) / 2 \rceil = \lfloor 3k / 2 \rfloor$ in $\mathbb{N}$. -/
theorem nat_ceil_three_mul_sub_one_div_two {k : ℕ} (hk : 1 ≤ k) :
    ⌈(3 * (k : ℚ) - 1) / 2⌉₊ = (3 * k) / 2 := by
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le]
    have h2 : 3 * k ≤ 2 * ((3 * k) / 2) + 1 := by omega
    have h2_q : (3 : ℚ) * (k : ℚ) ≤ (2 : ℚ) * (((3 * k) / 2 : ℕ) : ℚ) + 1 := by
      exact_mod_cast h2
    linarith
  · have h1 : 2 * ((3 * k) / 2 - 1) + 2 < 3 * k + 1 := by omega
    have h1_q : (2 : ℚ) * (((3 * k) / 2 - 1 : ℕ) : ℚ) + 2 < (3 : ℚ) * (k : ℚ) + 1 := by
      exact_mod_cast h1
    have hlt : (3 * k) / 2 - 1 < ⌈(3 * (k : ℚ) - 1) / 2⌉₊ := by
      rw [Nat.lt_ceil]
      linarith
    omega

/-- For the target cardinality $y$ determined by $k$ and $n \bmod 3$, the leftmost $y$ edges of
$P_n$ form a minimum $k$-synchronous bondage set of $P_n$. -/
theorem isMinKSyncBondageSet_leftmostPathEdges {n k : ℕ} (hk : 1 ≤ k)
    (hdom : (pathGraph n).dominationNumber + k ≤ n) :
    let y := if n % 3 = 0 then (3 * k - 1) / 2
      else if n % 3 = 1 then (3 * k + 1) / 2
      else (3 * k) / 2
    ∃ hy : y < n, IsMinKSyncBondageSet (pathGraph n) k (leftmostPathEdges n y hy) := by
  rw [dominationNumber_pathGraph] at hdom
  dsimp only
  have hy :
      (if n % 3 = 0 then (3 * k - 1) / 2
        else if n % 3 = 1 then (3 * k + 1) / 2
        else (3 * k) / 2) < n := by
    split_ifs <;> omega
  refine ⟨hy, ?_⟩
  rw [isMinKSyncBondageSet_iff, isKSyncBondageSet_iff]
  refine ⟨⟨leftmostPathEdges_subset_edgeSet n _ hy, ?_⟩, fun E' _ hlt ↦ ?_⟩
  · rw [dominationNumber_pathGraph_deleteLeftmost, dominationNumber_pathGraph]
    split_ifs <;> omega
  · rw [card_leftmostPathEdges] at hlt
    have hle := dominationNumber_pathGraph_deleteEdges_le n E'
    rw [dominationNumber_pathGraph]
    split_ifs at hlt <;> omega

/-- For a path graph $P_n$ and $k \ge 1$ satisfying $\gamma(P_n) + k \le n$,
$$\mathrm{Sb}_k(P_n) = \begin{cases}
  \lfloor (3k - 1)/2 \rfloor, & n \equiv 0 \pmod 3, \\
  \lfloor (3k + 1)/2 \rfloor, & n \equiv 1 \pmod 3, \\
  \lceil (3k - 1)/2 \rceil = \lfloor 3k / 2 \rfloor, & n \equiv 2 \pmod 3.
\end{cases}$$ -/
theorem syncBondageNumber_pathGraph {n k : ℕ} (hk : 1 ≤ k)
    (hdom : (pathGraph n).dominationNumber + k ≤ n) :
    syncBondageNumber (pathGraph n) k =
      if n % 3 = 0 then (3 * k - 1) / 2
      else if n % 3 = 1 then (3 * k + 1) / 2
      else (3 * k) / 2 := by
  obtain ⟨hy, hmin⟩ := isMinKSyncBondageSet_leftmostPathEdges hk hdom
  rw [← hmin.card_eq_syncBondageNumber, card_leftmostPathEdges]

/-- For any path graph $P_n$ of order $n \ge 2$,
$$b(P_n) = \begin{cases}
  2, & \text{if } n \equiv 1 \pmod 3, \\
  1, & \text{otherwise.}
\end{cases}$$ -/
theorem bondageNumber_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    bondageNumber (pathGraph n) = if n % 3 = 1 then 2 else 1 := by
  rw [bondageNumber_eq_syncBondageNumber_one, syncBondageNumber_pathGraph (by omega)]
  · split_ifs <;> omega
  · rw [dominationNumber_pathGraph]
    omega

/-- An edge $e$ of a finite simple graph $G$ is a **pendant edge** if $e = s(u, v)$ for adjacent
vertices $u, v$ with $\mathrm{deg}(u) = 1$. -/
def IsPendantEdge [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) : Prop :=
  ∃ u v : V, e = s(u, v) ∧ G.Adj u v ∧ G.degree u = 1

lemma isPendantEdge_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) :
    IsPendantEdge G e = (∃ u v : V, e = s(u, v) ∧ G.Adj u v ∧ G.degree u = 1) := by
  rfl

@[simp]
lemma isPendantEdge_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) :
    IsPendantEdge G e ↔ ∃ u v : V, e = s(u, v) ∧ G.Adj u v ∧ G.degree u = 1 := by
  rfl

/-- Order-reversing automorphism of `pathGraph n` sending vertex $i$ to $n - 1 - i$. -/
def pathGraphRevIso (n : ℕ) : pathGraph n ≃g pathGraph n where
  toEquiv := Fin.revPerm
  map_rel_iff' := by
    intro a b
    simp only [Fin.revPerm_apply, pathGraph_adj, Fin.val_rev]
    have ha := a.isLt
    have hb := b.isLt
    omega

/-- An edge of `pathGraph n` ($n \ge 2$) is a pendant edge if and only if it is the leftmost edge
$s(0, 1)$ or the rightmost edge $s(n - 2, n - 1)$. -/
theorem isPendantEdge_pathGraph_iff {n : ℕ} (hn : 2 ≤ n) {e : Sym2 (Fin n)} :
    IsPendantEdge (pathGraph n) e ↔
      e = s(⟨0, by omega⟩, ⟨1, by omega⟩) ∨
        e = s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) := by
  constructor
  · intro he
    rw [isPendantEdge_iff] at he
    rcases he with ⟨u, v, rfl, hadj, hdeg⟩
    have hu : u.val = 0 ∨ u.val = n - 1 := by
      by_contra! hmid
      let w₁ : Fin n := ⟨u.val - 1, by omega⟩
      let w₂ : Fin n := ⟨u.val + 1, by omega⟩
      have hw₁ : w₁ ∈ (pathGraph n).neighborFinset u := by
        rw [mem_neighborFinset, pathGraph_adj]; right; dsimp [w₁]; omega
      have hw₂ : w₂ ∈ (pathGraph n).neighborFinset u := by
        rw [mem_neighborFinset, pathGraph_adj]; left; rfl
      have hne : w₁ ≠ w₂ := fun hEq ↦ by
        have := congrArg Fin.val hEq; dsimp [w₁, w₂] at this; omega
      have hsub : ({w₁, w₂} : Finset (Fin n)) ⊆ (pathGraph n).neighborFinset u := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hw₁
        · rw [Finset.mem_singleton.mp hx]; exact hw₂
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hcard
      change 2 ≤ (pathGraph n).degree u at hcard
      omega
    rw [pathGraph_adj] at hadj
    rcases hu with hu0 | hun
    · left; rw [Sym2.eq_iff]; left; exact ⟨by ext; dsimp; omega, by ext; dsimp; omega⟩
    · right; rw [Sym2.eq_iff]; right; exact ⟨by ext; dsimp; omega, by ext; dsimp; omega⟩
  · rintro (rfl | rfl)
    · rw [isPendantEdge_iff]
      refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, rfl, by simp [pathGraph_adj], ?_⟩
      have hnb : (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
        ext x
        simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
    · rw [isPendantEdge_iff]
      refine ⟨⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩, Sym2.eq_swap,
        by simp [pathGraph_adj]; omega, ?_⟩
      have hnb : (pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
        ext x
        simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
        have hx := x.isLt
        omega
      rw [← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

/-- For any path graph $P_n$ of order $n \ge 2$ with pendant edge $e$, there exists a minimum
bondage set of $P_n$ which contains $e$. -/
theorem exists_isMinBondageSet_mem_of_isPendantEdge_pathGraph {n : ℕ} (hn : 2 ≤ n)
    {e : Sym2 (Fin n)} (he : IsPendantEdge (pathGraph n) e) :
    ∃ E : Finset (Sym2 (Fin n)), IsMinBondageSet (pathGraph n) E ∧ e ∈ E := by
  have hdom : (pathGraph n).dominationNumber + 1 ≤ n := by
    rw [dominationNumber_pathGraph]; omega
  obtain ⟨hy, hmin⟩ := isMinKSyncBondageSet_leftmostPathEdges (n := n) (k := 1) (by omega) hdom
  let y := if n % 3 = 0 then (3 * 1 - 1) / 2
    else if n % 3 = 1 then (3 * 1 + 1) / 2
    else (3 * 1) / 2
  have hy_pos : 0 < y := by dsimp only [y]; split_ifs <;> omega
  have he₀_mem : s(⟨0, by omega⟩, ⟨1, by omega⟩) ∈ leftmostPathEdges n y hy :=
    (mem_leftmostPathEdges hy).mpr ⟨⟨0, hy_pos⟩, rfl⟩
  rcases (isPendantEdge_pathGraph_iff hn).mp he with rfl | rfl
  · exact ⟨leftmostPathEdges n y hy,
      (isMinBondageSet_iff_isMinKSyncBondageSet_one _ _).mpr hmin, he₀_mem⟩
  · let E_right :=
      (leftmostPathEdges n y hy).map (sym2MapEmbedding (pathGraphRevIso n).toEquiv)
    have hK_left : IsKSyncBondageSet (pathGraph n) 1 (leftmostPathEdges n y hy) :=
      ((isMinKSyncBondageSet_iff _ _ _).mp hmin).1
    refine ⟨E_right, ?_, ?_⟩
    · rw [isMinBondageSet_iff_isMinKSyncBondageSet_one,
        isMinKSyncBondageSet_iff_card_eq_syncBondageNumber]
      refine ⟨(isKSyncBondageSet_map_iff_of_iso (pathGraphRevIso n) 1 _).mpr hK_left, ?_⟩
      rw [Finset.card_map, hmin.card_eq_syncBondageNumber]
    · rw [Finset.mem_map]
      refine ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), he₀_mem, ?_⟩
      rw [sym2MapEmbedding_apply, Sym2.map_mk, Sym2.eq_iff]
      right
      refine ⟨?_, ?_⟩ <;> ext <;> simp [pathGraphRevIso]

/-- For a path graph $P_n$ of order $n \ge 3$,
$$\mathrm{Sb}_2(P_n) = \begin{cases}
  2, & n \equiv 0 \pmod 3, \\
  3, & \text{otherwise.}
\end{cases}$$ -/
theorem syncBondageNumber_two_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    syncBondageNumber (pathGraph n) 2 = if n % 3 = 0 then 2 else 3 := by
  have hdom : (pathGraph n).dominationNumber + 2 ≤ n := by
    rw [dominationNumber_pathGraph]; omega
  rw [syncBondageNumber_pathGraph (by omega) hdom]
  split_ifs <;> omega

/-! ### 5. Edge Deletion and Synchronous Bondage Numbers of Cycle Graphs -/

/-- Rotation automorphism of `cycleGraph (m + 3)` given by left addition by `c : Fin (m + 3)`. -/
def cycleGraphAddLeftIso (m : ℕ) (c : Fin (m + 3)) :
    cycleGraph (m + 3) ≃g cycleGraph (m + 3) where
  toEquiv := Equiv.addLeft c
  map_rel_iff' := by
    intro u v
    simp only [cycleGraph_adj, Equiv.coe_addLeft, add_sub_add_left_eq_sub]

/-- Deleting the wrap-around edge $s(\mathrm{last}, 0)$ from `cycleGraph (m + 3)` yields
`pathGraph (m + 3)`. -/
theorem cycleGraph_deleteEdges_last_zero (m : ℕ) :
    (cycleGraph (m + 3)).deleteEdges {s(Fin.last (m + 2), 0)} = pathGraph (m + 3) := by
  ext u v
  simp only [deleteEdges_adj, cycleGraph_adj', Set.mem_singleton_iff, Sym2.eq_iff, pathGraph_adj,
    Fin.ext_iff, Fin.val_last, Fin.val_zero, Fin.sub_def]
  have hu := u.isLt
  have hv := v.isLt
  constructor
  · rintro ⟨h1 | h2, hne⟩
    · right
      by_cases hle : v.val ≤ u.val
      · have heq : m + 3 - v.val + u.val = (u.val - v.val) + (m + 3) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h1; exfalso; apply hne; right; omega
    · left
      by_cases hle : u.val ≤ v.val
      · have heq : m + 3 - u.val + v.val = (v.val - u.val) + (m + 3) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h2; exfalso; apply hne; left; omega
  · rintro (h1 | h2)
    · refine ⟨Or.inr ?_, by omega⟩
      have heq : m + 3 - u.val + v.val = 1 + (m + 3) := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · refine ⟨Or.inl ?_, by omega⟩
      have heq : m + 3 - v.val + u.val = 1 + (m + 3) := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Removing any single edge $e \in E(C_n)$ ($n \ge 3$) from `cycleGraph n` yields a graph
isomorphic to `pathGraph n`. -/
theorem cycleGraph_deleteEdges_singleton_iso_pathGraph {n : ℕ} (hn : 3 ≤ n)
    {e : Sym2 (Fin n)} (he : e ∈ (cycleGraph n).edgeSet) :
    Nonempty ((cycleGraph n).deleteEdges {e} ≃g pathGraph n) := by
  match n, hn, e, he with
  | m + 3, _, e, he =>
    induction e with | h u v =>
    have hadj : (cycleGraph (m + 3)).Adj u v := he
    rw [cycleGraph_adj] at hadj
    have hex : ∃ a : Fin (m + 3), s(u, v) = s(a, a + 1) := by
      rcases hadj with huv | hvu
      · exact ⟨v, by rw [show u = v + 1 by rw [← huv]; abel, Sym2.eq_swap]⟩
      · exact ⟨u, by rw [show v = u + 1 by rw [← hvu]; abel]⟩
    rcases hex with ⟨a, hEq⟩
    rw [hEq]
    have hiso :=
      isoDeleteEdgesMap (cycleGraphAddLeftIso m (a + 1)) ({s(Fin.last (m + 2), 0)} : Finset _)
    have hlast : (a + 1) + Fin.last (m + 2) = a := by
      have hzero : (Fin.last (m + 2) : Fin (m + 3)) + 1 = 0 := by
        ext; simp [Fin.add_def, Fin.val_last]
      calc (a + 1) + Fin.last (m + 2) = a + (Fin.last (m + 2) + 1) := by abel
        _ = a + 0 := by rw [hzero]
        _ = a := add_zero a
    have hmap :
        (({s(Fin.last (m + 2), 0)} : Finset (Sym2 (Fin (m + 3)))).map
          (sym2MapEmbedding (cycleGraphAddLeftIso m (a + 1)).toEquiv) :
          Set (Sym2 (Fin (m + 3)))) = {s(a, a + 1)} := by
      simp [cycleGraphAddLeftIso, hlast]
    have hpath :
        (cycleGraph (m + 3)).deleteEdges
          (({s(Fin.last (m + 2), 0)} : Finset (Sym2 (Fin (m + 3)))) : Set _) =
          pathGraph (m + 3) := by
      simpa using cycleGraph_deleteEdges_last_zero m
    rw [hmap, hpath] at hiso
    exact ⟨hiso.symm⟩

/-- Since removing any single edge from $C_n$ ($n \ge 3$) yields $P_n$ without changing the
domination number, $\mathrm{Sb}_k(C_n) = \mathrm{Sb}_k(P_n) + 1$ for every $k \ge 1$ with
$\gamma(C_n) + k \le n$. -/
theorem syncBondageNumber_cycleGraph_eq_add_one {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hdom : (cycleGraph n).dominationNumber + k ≤ n) :
    syncBondageNumber (cycleGraph n) k = syncBondageNumber (pathGraph n) k + 1 := by
  classical
  have hdom_path : (pathGraph n).dominationNumber + k ≤ Fintype.card (Fin n) := by
    simpa [dominationNumber_pathGraph, dominationNumber_cycleGraph] using hdom
  have hdom_cyc : (cycleGraph n).dominationNumber + k ≤ Fintype.card (Fin n) := by
    simpa using hdom
  refine le_antisymm ?_ ?_
  · let e₀ : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨1, by omega⟩)
    have he₀ : e₀ ∈ (cycleGraph n).edgeSet :=
      pathGraph_le_cycleGraph ((pathGraph_adj (u := ⟨0, by omega⟩) (v := ⟨1, by omega⟩)).mpr
        (Or.inl rfl))
    obtain ⟨iso⟩ := cycleGraph_deleteEdges_singleton_iso_pathGraph hn he₀
    let G₁ := (cycleGraph n).deleteEdges ({e₀} : Set (Sym2 (Fin n)))
    have hG₁_dom : G₁.dominationNumber = (cycleGraph n).dominationNumber := by
      rw [iso.dominationNumber_eq, dominationNumber_pathGraph, dominationNumber_cycleGraph]
    have hG₁_k : G₁.dominationNumber + k ≤ Fintype.card (Fin n) := hG₁_dom ▸ hdom_cyc
    obtain ⟨E₁, hE₁min, hE₁card⟩ := exists_isMinKSyncBondageSet G₁ hG₁_k
    rcases (isMinKSyncBondageSet_iff _ _ _).mp hE₁min with ⟨hE₁K, _⟩
    rcases (isKSyncBondageSet_iff _ _ _).mp hE₁K with ⟨hE₁sub, hE₁eq⟩
    have he₀_notMem : e₀ ∉ E₁ := fun hmem ↦ by
      have hedge := hE₁sub (Finset.mem_coe.mpr hmem)
      rw [mem_edgeSet] at hedge; induction e₀ with | h u v =>
      rw [deleteEdges_adj] at hedge; exact hedge.2 (Set.mem_singleton _)
    have hsub : ((insert e₀ E₁ : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) ⊆
        (cycleGraph n).edgeSet := fun z hz ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hz
      · exact he₀
      · exact edgeSet_mono ((cycleGraph n).deleteEdges_le _) (hE₁sub (Finset.mem_coe.mpr hz))
    have hdel : (cycleGraph n).deleteEdges
        ((insert e₀ E₁ : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) =
        G₁.deleteEdges (E₁ : Set (Sym2 (Fin n))) := by
      rw [Finset.coe_insert, Set.insert_eq, ← deleteEdges_deleteEdges]
    have hK : IsKSyncBondageSet (cycleGraph n) k (insert e₀ E₁) :=
      (isKSyncBondageSet_iff _ _ _).mpr ⟨hsub, by rw [hdel, hE₁eq, hG₁_dom]⟩
    have hle := syncBondageNumber_le_of_isKSyncBondageSet hK
    rw [Finset.card_insert_of_notMem he₀_notMem, hE₁card, syncBondageNumber_eq_of_iso iso k] at hle
    exact hle
  · obtain ⟨E, hEmin, hEcard⟩ := exists_isMinKSyncBondageSet (cycleGraph n) hdom_cyc
    rcases (isMinKSyncBondageSet_iff _ _ _).mp hEmin with ⟨hEK, _⟩
    rcases (isKSyncBondageSet_iff _ _ _).mp hEK with ⟨hEsub, hEeq⟩
    have hne : E.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
      simp only [Finset.coe_empty, deleteEdges_empty] at hEeq; omega
    obtain ⟨e, he⟩ := hne
    have he_edge : e ∈ (cycleGraph n).edgeSet := hEsub (Finset.mem_coe.mpr he)
    obtain ⟨iso⟩ := cycleGraph_deleteEdges_singleton_iso_pathGraph hn he_edge
    set G₁ := (cycleGraph n).deleteEdges ({e} : Set (Sym2 (Fin n)))
    have hG₁_dom : G₁.dominationNumber = (cycleGraph n).dominationNumber := by
      rw [iso.dominationNumber_eq, dominationNumber_pathGraph, dominationNumber_cycleGraph]
    have hdel : (cycleGraph n).deleteEdges (E : Set (Sym2 (Fin n))) =
        G₁.deleteEdges ((E.erase e : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) := by
      rw [deleteEdges_deleteEdges, ← Set.insert_eq, ← Finset.coe_insert, Finset.insert_erase he]
    have hsub₁ : ((E.erase e : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) ⊆ G₁.edgeSet := by
      intro z hz; rw [Finset.mem_coe, Finset.mem_erase] at hz; induction z with | h u v =>
      rw [mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨hEsub (Finset.mem_coe.mpr hz.2), hz.1⟩
    have hK₁ : IsKSyncBondageSet G₁ k (E.erase e) :=
      (isKSyncBondageSet_iff _ _ _).mpr ⟨hsub₁, by rw [← hdel, hEeq, hG₁_dom]⟩
    have hle := syncBondageNumber_le_of_isKSyncBondageSet hK₁
    rw [syncBondageNumber_eq_of_iso iso k] at hle
    have herase : (E.erase e).card + 1 = E.card := Finset.card_erase_add_one he
    omega

/-- For a cycle graph $C_n$ ($n \ge 3$) and $k \ge 1$ satisfying $\gamma(C_n) + k \le n$,
$$\mathrm{Sb}_k(C_n) = \begin{cases}
  \lfloor (3k + 1)/2 \rfloor + 1, & n \equiv 1 \pmod 3, \\
  \lceil (3k - 1)/2 \rceil + 1 = \lfloor 3k / 2 \rfloor + 1, & n \equiv 2 \pmod 3, \\
  \lfloor (3k - 1)/2 \rfloor + 1, & n \equiv 0 \pmod 3.
\end{cases}$$ -/
theorem syncBondageNumber_cycleGraph {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hdom : (cycleGraph n).dominationNumber + k ≤ n) :
    syncBondageNumber (cycleGraph n) k =
      if n % 3 = 1 then (3 * k + 1) / 2 + 1
      else if n % 3 = 2 then (3 * k) / 2 + 1
      else (3 * k - 1) / 2 + 1 := by
  have hdom_path : (pathGraph n).dominationNumber + k ≤ n := by
    simpa [dominationNumber_pathGraph, dominationNumber_cycleGraph] using hdom
  rw [syncBondageNumber_cycleGraph_eq_add_one hn hk hdom,
    syncBondageNumber_pathGraph hk hdom_path]
  split_ifs <;> omega

end Papers.arxiv_2208_07484
