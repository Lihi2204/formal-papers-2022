module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kavya. R. Nair, M. S. Sunitha, "Operations
   on Fuzzy Incidence Graphs and Strong Incidence Domination", arXiv:2210.14092v1,
   https://arxiv.org/abs/2210.14092v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import Papers.arxiv_2210_14092.Defs

/-!
# Strong Incidence Neighbors and Strong Incidence Domination

Formalization of strong incidence neighbors (`SIN`), strong incidence neighborhoods $N_{IS}(x)$,
strong incidence dominating sets (`SIDS`), isolated vertices, strong-pair weights $W(D)$, the
strong incidence domination number $\gamma_{IS}$ (`sidn`), and minimum-cardinality / minimum-weight
`SIDS` existence on canonical `SimpleGraph` domination primitives.

## Main declarations

- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.IsSIN`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.strongNeighborGraph`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.strongNeighborSet`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.IsSIDS`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.IsIsolatedSIN`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.vertexStrongWeight`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.sidsWeight`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.sidn`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.minSIDSCard`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.IsMinWeightSIDS`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.IsMinCardSIDS`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.14092v1`), Section 2
(Preliminaries): strong incidence neighbors, strong incidence neighborhood $N_{IS}(x)$,
isolated vertices, strong incidence dominating sets (`SIDS`), weight $W(D)$, and strong incidence
domination number $\gamma_{IS}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_14092

open SimpleGraph

namespace FuzzyIncidenceGraph

section Domination

variable {V : Type*} (X : FuzzyIncidenceGraph V)

/-- Two vertices `x` and `y` are **strong incidence neighbors** (`SIN`) if they are adjacent in
`X.graph` and both directed pairs `(x, xy)` and `(y, xy)` lie in `X.etaStar` and are strong. -/
def IsSIN (x y : V) : Prop :=
  ∃ h : X.graph.Adj x y,
    (⟨(x, y), h⟩ : X.graph.Dart) ∈ X.etaStar ∧
    (⟨(y, x), h.symm⟩ : X.graph.Dart) ∈ X.etaStar ∧
    X.IsStrongPair ⟨(x, y), h⟩ ∧ X.IsStrongPair ⟨(y, x), h.symm⟩

lemma isSIN_iff (x y : V) :
    X.IsSIN x y ↔
      ∃ h : X.graph.Adj x y,
        (⟨(x, y), h⟩ : X.graph.Dart) ∈ X.etaStar ∧
        (⟨(y, x), h.symm⟩ : X.graph.Dart) ∈ X.etaStar ∧
        X.IsStrongPair ⟨(x, y), h⟩ ∧ X.IsStrongPair ⟨(y, x), h.symm⟩ := Iff.rfl

lemma IsSIN.symm {X : FuzzyIncidenceGraph V} {x y : V} (h : X.IsSIN x y) : X.IsSIN y x :=
  let ⟨hadj, h1, h2, s1, s2⟩ := h
  ⟨hadj.symm, h2, h1, s2, s1⟩

lemma isSIN_comm (x y : V) : X.IsSIN x y ↔ X.IsSIN y x := ⟨IsSIN.symm, IsSIN.symm⟩

lemma IsSIN.ne {X : FuzzyIncidenceGraph V} {x y : V} (h : X.IsSIN x y) : x ≠ y :=
  let ⟨hadj, _, _, _, _⟩ := h
  hadj.ne

/-- The strong incidence neighbor simple graph on `V` whose adjacency is `X.IsSIN`. -/
def strongNeighborGraph : SimpleGraph V where
  Adj := X.IsSIN
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := h.ne rfl

@[simp, grind =]
lemma strongNeighborGraph_adj (x y : V) : X.strongNeighborGraph.Adj x y ↔ X.IsSIN x y := Iff.rfl

lemma strongNeighborGraph_le_activeGraph : X.strongNeighborGraph ≤ X.activeGraph :=
  fun _ _ ⟨hadj, h1, h2, _, _⟩ ↦ ⟨hadj, h1, h2⟩

lemma IsSFIG.strongNeighborGraph_eq_activeGraph {X : FuzzyIncidenceGraph V} (hX : X.IsSFIG) :
    X.strongNeighborGraph = X.activeGraph := by
  ext x y
  refine ⟨fun h ↦ X.strongNeighborGraph_le_activeGraph h, fun h ↦ ?_⟩
  obtain ⟨hadj, h1, h2⟩ := (X.activeGraph_adj_def x y).mp h
  exact ⟨hadj, h1, h2, hX _ h1, hX _ h2⟩

/-- The strong incidence neighborhood $N_{IS}(x)$ of a vertex `x`. -/
def strongNeighborSet (x : V) : Set V := X.strongNeighborGraph.neighborSet x

lemma strongNeighborSet_def (x : V) :
    X.strongNeighborSet x = X.strongNeighborGraph.neighborSet x := rfl

@[simp, grind =]
lemma mem_strongNeighborSet (x y : V) : y ∈ X.strongNeighborSet x ↔ X.IsSIN x y := Iff.rfl

/-- A set `D` of vertices is a **strong incidence dominating set** (`SIDS`) if every vertex
outside `D` has a strong incidence neighbor in `D`. -/
def IsSIDS (D : Set V) : Prop := X.strongNeighborGraph.IsDominatingSet D

lemma isSIDS_iff (D : Set V) : X.IsSIDS D ↔ ∀ u, u ∉ D → ∃ v ∈ D, X.IsSIN u v :=
  X.strongNeighborGraph.isDominatingSet_iff D

@[simp]
lemma isSIDS_univ : X.IsSIDS Set.univ := X.strongNeighborGraph.isDominatingSet_univ

lemma IsSIDS.mono {X : FuzzyIncidenceGraph V} {D D' : Set V} (hD : X.IsSIDS D) (hsub : D ⊆ D') :
    X.IsSIDS D' :=
  IsDominatingSet.mono hD hsub

lemma IsSIDS.isDominatingSet_activeGraph {X : FuzzyIncidenceGraph V} {D : Set V}
    (hD : X.IsSIDS D) : X.activeGraph.IsDominatingSet D :=
  IsDominatingSet.of_le hD X.strongNeighborGraph_le_activeGraph

/-- In a strong fuzzy incidence graph, every dominating set of the active graph is an `SIDS`. -/
lemma isSIDS_of_isDominatingSet_activeGraph (hX : X.IsSFIG) {D : Set V}
    (hD : X.activeGraph.IsDominatingSet D) : X.IsSIDS D := by
  rw [IsSIDS, hX.strongNeighborGraph_eq_activeGraph]
  exact hD

/-- A vertex `x` is **SIN-isolated** if it has no strong incidence neighbors. -/
def IsIsolatedSIN (x : V) : Prop := X.strongNeighborGraph.IsIsolated x

lemma isIsolatedSIN_iff (x : V) : X.IsIsolatedSIN x ↔ ∀ y, ¬ X.IsSIN x y := Iff.rfl

lemma isIsolatedSIN_iff_strongNeighborSet_eq_empty (x : V) :
    X.IsIsolatedSIN x ↔ X.strongNeighborSet x = ∅ :=
  X.strongNeighborGraph.neighborSet_eq_empty.symm

lemma mem_of_isSIDS_of_isIsolatedSIN {X : FuzzyIncidenceGraph V} {D : Set V} {x : V}
    (hD : X.IsSIDS D) (hx : X.IsIsolatedSIN x) : x ∈ D := by
  by_contra hnot
  obtain ⟨y, _, hy⟩ := (X.isSIDS_iff D).mp hD x hnot
  exact hx y hy

/-- The strong pair weight contributed by vertex `x`: the infimum of $\eta(x, xy)$ over strong
incidence neighbors $y \in N_{IS}(x)$, or `0` if `x` is SIN-isolated. -/
noncomputable def vertexStrongWeight (x : V) : ℝ := by
  classical
  exact if h : (X.strongNeighborSet x).Nonempty then
    sInf {r | ∃ y ∈ X.strongNeighborSet x, ∃ hxy : X.graph.Adj x y, r = X.eta ⟨(x, y), hxy⟩}
  else 0

private lemma vertexStrongWeightSet_nonempty {x : V} (h : (X.strongNeighborSet x).Nonempty) :
    {r | ∃ y ∈ X.strongNeighborSet x,
      ∃ hxy : X.graph.Adj x y, r = X.eta ⟨(x, y), hxy⟩}.Nonempty := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨hxy, _, _, _, _⟩ := (X.mem_strongNeighborSet x y).mp hy
  exact ⟨X.eta ⟨(x, y), hxy⟩, y, hy, hxy, rfl⟩

private lemma vertexStrongWeightSet_bddBelow (x : V) :
    BddBelow
      {r | ∃ y ∈ X.strongNeighborSet x, ∃ hxy : X.graph.Adj x y, r = X.eta ⟨(x, y), hxy⟩} := by
  refine ⟨0, fun r hr ↦ ?_⟩
  obtain ⟨y, _, hxy, rfl⟩ := hr
  exact X.eta_nonneg _

lemma vertexStrongWeight_nonneg (x : V) : 0 ≤ X.vertexStrongWeight x := by
  classical
  dsimp [vertexStrongWeight]
  split_ifs with h
  · exact le_csInf (X.vertexStrongWeightSet_nonempty h) fun r ⟨_, _, _, hr⟩ ↦
      hr ▸ X.eta_nonneg _
  · exact le_rfl

lemma vertexStrongWeight_le_one (x : V) : X.vertexStrongWeight x ≤ 1 := by
  classical
  dsimp [vertexStrongWeight]
  split_ifs with h
  · obtain ⟨y, hy⟩ := h
    obtain ⟨hxy, _, _, _, _⟩ := (X.mem_strongNeighborSet x y).mp hy
    exact (csInf_le (X.vertexStrongWeightSet_bddBelow x) ⟨y, hy, hxy, rfl⟩).trans
      (X.eta_le_one _)
  · norm_num

lemma vertexStrongWeight_le_eta_of_isSIN {x y : V} (hy : X.IsSIN x y) (hxy : X.graph.Adj x y) :
    X.vertexStrongWeight x ≤ X.eta ⟨(x, y), hxy⟩ := by
  classical
  have hne : (X.strongNeighborSet x).Nonempty := ⟨y, (X.mem_strongNeighborSet x y).mpr hy⟩
  dsimp [vertexStrongWeight]
  split_ifs
  exact csInf_le (X.vertexStrongWeightSet_bddBelow x)
    ⟨y, (X.mem_strongNeighborSet x y).mpr hy, hxy, rfl⟩

lemma le_vertexStrongWeight_iff {x : V} (hne : (X.strongNeighborSet x).Nonempty) (r : ℝ) :
    r ≤ X.vertexStrongWeight x ↔
      ∀ y ∈ X.strongNeighborSet x, ∀ hxy : X.graph.Adj x y, r ≤ X.eta ⟨(x, y), hxy⟩ := by
  classical
  dsimp [vertexStrongWeight]
  split_ifs
  rw [le_csInf_iff (X.vertexStrongWeightSet_bddBelow x) (X.vertexStrongWeightSet_nonempty hne)]
  exact ⟨fun h y hy hxy ↦ h _ ⟨y, hy, hxy, rfl⟩,
    fun h _ ⟨y, hy, hxy, hs⟩ ↦ hs ▸ h y hy hxy⟩

lemma vertexStrongWeight_eq_zero_of_isIsolated {x : V} (hx : X.IsIsolatedSIN x) :
    X.vertexStrongWeight x = 0 := by
  classical
  have hnot : ¬ (X.strongNeighborSet x).Nonempty := by
    rw [Set.not_nonempty_iff_eq_empty]
    exact (X.isIsolatedSIN_iff_strongNeighborSet_eq_empty x).mp hx
  dsimp [vertexStrongWeight]
  split_ifs
  rfl

lemma exists_isSIN_vertexStrongWeight_eq [Finite V] {x : V}
    (hne : (X.strongNeighborSet x).Nonempty) :
    ∃ y ∈ X.strongNeighborSet x, ∃ hxy : X.graph.Adj x y,
      X.vertexStrongWeight x = X.eta ⟨(x, y), hxy⟩ := by
  classical
  let S := {r | ∃ y ∈ X.strongNeighborSet x, ∃ hxy : X.graph.Adj x y, r = X.eta ⟨(x, y), hxy⟩}
  have hdart : Finite X.graph.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hfin : S.Finite :=
    (@Set.finite_range _ _ X.eta hdart).subset fun r ⟨y, _, hxy, hr⟩ ↦ ⟨⟨(x, y), hxy⟩, hr.symm⟩
  obtain ⟨y, hy, hxy, hr⟩ := (X.vertexStrongWeightSet_nonempty hne).csInf_mem hfin
  refine ⟨y, hy, hxy, ?_⟩
  dsimp [vertexStrongWeight]
  split_ifs
  exact hr

lemma vertexStrongWeight_pos_of_nonempty [Finite V] {x : V}
    (hne : (X.strongNeighborSet x).Nonempty) : 0 < X.vertexStrongWeight x := by
  obtain ⟨y, hy, hxy, heq⟩ := X.exists_isSIN_vertexStrongWeight_eq hne
  obtain ⟨_, h1, _, _, _⟩ := (X.mem_strongNeighborSet x y).mp hy
  rw [heq]
  exact (X.mem_etaStar _).mp h1

/-- Weight $W(D) = \sum_{x \in D} \mathrm{vertexStrongWeight}(x)$ of a strong incidence dominating
set `D`. -/
noncomputable def sidsWeight (D : Finset V) : ℝ := ∑ x ∈ D, X.vertexStrongWeight x

lemma sidsWeight_def (D : Finset V) : X.sidsWeight D = ∑ x ∈ D, X.vertexStrongWeight x := rfl

lemma sidsWeight_nonneg (D : Finset V) : 0 ≤ X.sidsWeight D :=
  Finset.sum_nonneg fun x _ ↦ X.vertexStrongWeight_nonneg x

@[simp]
lemma sidsWeight_empty : X.sidsWeight ∅ = 0 := by simp [sidsWeight_def]

@[simp]
lemma sidsWeight_singleton (x : V) : X.sidsWeight {x} = X.vertexStrongWeight x := by
  simp [sidsWeight_def]

lemma sidsWeight_mono {D₁ D₂ : Finset V} (h : D₁ ⊆ D₂) : X.sidsWeight D₁ ≤ X.sidsWeight D₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ ↦ X.vertexStrongWeight_nonneg x

/-- Strong incidence domination number (`SIDN`) $\gamma_{IS}(X)$ of a fuzzy incidence graph,
defined as the infimum of weights of finite strong incidence dominating sets (`SIDS`). -/
noncomputable def sidn : ℝ :=
  sInf {w | ∃ D : Finset V, X.IsSIDS (D : Set V) ∧ w = X.sidsWeight D}

private lemma sidnSet_bddBelow :
    BddBelow {w | ∃ D : Finset V, X.IsSIDS (D : Set V) ∧ w = X.sidsWeight D} :=
  ⟨0, fun _ ⟨D, _, hw⟩ ↦ hw ▸ X.sidsWeight_nonneg D⟩

lemma sidn_nonneg : 0 ≤ X.sidn := by
  by_cases hne : {w | ∃ D : Finset V, X.IsSIDS (D : Set V) ∧ w = X.sidsWeight D}.Nonempty
  · exact le_csInf hne fun _ ⟨D, _, hw⟩ ↦ hw ▸ X.sidsWeight_nonneg D
  · rw [sidn, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

lemma sidn_le_sidsWeight {D : Finset V} (hD : X.IsSIDS (D : Set V)) :
    X.sidn ≤ X.sidsWeight D :=
  csInf_le X.sidnSet_bddBelow ⟨D, hD, rfl⟩

/-- Every finite fuzzy incidence graph admits an `SIDS` whose weight attains `X.sidn`. -/
theorem exists_isSIDS_sidsWeight_eq_sidn [Finite V] :
    ∃ D : Finset V, X.IsSIDS (D : Set V) ∧ X.sidsWeight D = X.sidn := by
  let _ := Fintype.ofFinite V
  have hne : {w | ∃ D : Finset V, X.IsSIDS (D : Set V) ∧ w = X.sidsWeight D}.Nonempty :=
    ⟨X.sidsWeight Finset.univ, Finset.univ, by simp, rfl⟩
  have hfin : {w | ∃ D : Finset V, X.IsSIDS (D : Set V) ∧ w = X.sidsWeight D}.Finite :=
    (Set.finite_range X.sidsWeight).subset fun _ ⟨D, _, hw⟩ ↦ ⟨D, hw.symm⟩
  obtain ⟨D, hD, hw⟩ := hne.csInf_mem hfin
  exact ⟨D, hD, hw.symm⟩

/-- Minimum cardinality of a strong incidence dominating set of a finite fuzzy incidence graph. -/
noncomputable def minSIDSCard [Fintype V] : ℕ := X.strongNeighborGraph.dominationNumber

lemma minSIDSCard_def [Fintype V] : X.minSIDSCard = X.strongNeighborGraph.dominationNumber := rfl

lemma minSIDSCard_le_card_of_isSIDS [Fintype V] {D : Finset V} (hD : X.IsSIDS (D : Set V)) :
    X.minSIDSCard ≤ D.card :=
  X.strongNeighborGraph.dominationNumber_le_of_isDominatingSet hD

/-- Every finite fuzzy incidence graph admits an `SIDS` of cardinality `X.minSIDSCard`. -/
theorem exists_isSIDS_card_eq_minSIDSCard [Fintype V] :
    ∃ D : Finset V, X.IsSIDS (D : Set V) ∧ D.card = X.minSIDSCard :=
  X.strongNeighborGraph.exists_isDominatingSet_card_eq_dominationNumber

/-- Predicate asserting that `D` is a minimum-weight `SIDS` of `X`. -/
def IsMinWeightSIDS (D : Finset V) : Prop :=
  X.IsSIDS (D : Set V) ∧ X.sidsWeight D = X.sidn

lemma isMinWeightSIDS_iff (D : Finset V) :
    X.IsMinWeightSIDS D ↔ X.IsSIDS (D : Set V) ∧ X.sidsWeight D = X.sidn := Iff.rfl

/-- Every finite fuzzy incidence graph admits a minimum-weight `SIDS`. -/
theorem exists_isMinWeightSIDS [Finite V] : ∃ D : Finset V, X.IsMinWeightSIDS D :=
  X.exists_isSIDS_sidsWeight_eq_sidn

/-- Predicate asserting that `D` is a minimum-cardinality `SIDS` of `X`. -/
def IsMinCardSIDS [Fintype V] (D : Finset V) : Prop :=
  X.IsSIDS (D : Set V) ∧ D.card = X.minSIDSCard

lemma isMinCardSIDS_iff [Fintype V] (D : Finset V) :
    X.IsMinCardSIDS D ↔ X.IsSIDS (D : Set V) ∧ D.card = X.minSIDSCard := Iff.rfl

/-- Every finite fuzzy incidence graph admits a minimum-cardinality `SIDS`. -/
theorem exists_isMinCardSIDS [Fintype V] : ∃ D : Finset V, X.IsMinCardSIDS D :=
  X.exists_isSIDS_card_eq_minSIDSCard

end Domination

end FuzzyIncidenceGraph

end Papers.arxiv_2210_14092
