module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Ehud Friedgut, Gil Kalai, Guy
   Kindler, "The Success Probability in Levine’s Hat Problem, and Independent Sets in Graphs",
   arXiv:2208.06858, https://arxiv.org/abs/2208.06858, DOI: https://doi.org/10.1137/22m1515975.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2208_06858.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity

/-!
# Looped Graphs, Hamming Box Powers, and Looped Kneser Cubes

Definitions and core graph-theoretic APIs for Subsection 2.1 (`main.tex:318–342`) of
Alon–Friedgut–Kalai–Kindler (`arXiv:2208.06858`), all under standard Lean axioms:

1. **Looped graphs (`LoopedGraph`)**:
   Represented without `Prop`-valued structure fields via a `SimpleGraph V` of non-loop edges
   and a `loopSet : Set V` of looped vertices, with `LoopedGraph.Adj`, `LoopedGraph.ofAdj`,
   `LoopedGraph.ext_adj`, `LoopedGraph.IsIndepSet`, `LoopedGraph.indepSets`,
   `LoopedGraph.indepNum`, and `LoopedGraph.barAlpha`.
2. **Products and simple-graph conversions**:
   `LoopedGraph.boxProd`, `LoopedGraph.piBoxProd`, `LoopedGraph.boxPower`,
   `LoopedGraph.ofSimpleGraph`, `LoopedGraph.toSimpleGraph`, and
   `LoopedGraph.toLooplessSimpleGraph` (preserving `indepNum`).
3. **Looped Kneser cube `kneserCubeGraph n` and `Kneser2Conjecture`**:
   Self-loop characterization for `kneserCubeGraph n` and `(kneserCubeGraph n).boxPower t`,
   embedding `kneserGraphEmbedKneserCubeGraph`, and `Kneser2Conjecture`.
-/

public section

namespace Papers.arxiv_2208_06858

open Finset Filter

section LoopedGraphs

/-- A symmetric graph possibly containing self-loops, stored as its simple graph of non-loop
edges together with its set of looped vertices. -/
@[ext]
structure LoopedGraph (V : Type*) where
  /-- Underlying simple graph of non-loop edges. -/
  toSimpleGraph : SimpleGraph V
  /-- Set of vertices carrying self-loops. -/
  loopSet : Set V

/-- Adjacency relation of a `LoopedGraph`, combining non-loop edges and self-loops. -/
def LoopedGraph.Adj {V : Type*} (G : LoopedGraph V) (x y : V) : Prop :=
  G.toSimpleGraph.Adj x y ∨ (x = y ∧ x ∈ G.loopSet)

/-- Definitional expansion of `LoopedGraph.Adj`. -/
theorem LoopedGraph.adj_def {V : Type*} (G : LoopedGraph V) (x y : V) :
    G.Adj x y ↔ G.toSimpleGraph.Adj x y ∨ (x = y ∧ x ∈ G.loopSet) :=
  Iff.rfl

/-- Symmetry helper for `LoopedGraph.Adj`. -/
theorem LoopedGraph.adj_symm {V : Type*} (G : LoopedGraph V) {x y : V} (h : G.Adj x y) :
    G.Adj y x := by
  rw [LoopedGraph.adj_def] at h ⊢
  rcases h with h | ⟨rfl, hx⟩
  · exact Or.inl (G.toSimpleGraph.adj_symm h)
  · exact Or.inr ⟨rfl, hx⟩

/-- Self-loop characterization for `LoopedGraph.Adj`. -/
theorem LoopedGraph.adj_self_iff {V : Type*} (G : LoopedGraph V) (x : V) :
    G.Adj x x ↔ x ∈ G.loopSet := by
  rw [LoopedGraph.adj_def]
  constructor
  · rintro (h | ⟨_, hx⟩)
    · exact (G.toSimpleGraph.loopless.irrefl x h).elim
    · exact hx
  · exact fun hx ↦ Or.inr ⟨rfl, hx⟩

/-- Extensionality for `LoopedGraph` in terms of `LoopedGraph.Adj`. -/
theorem LoopedGraph.ext_adj {V : Type*} {G H : LoopedGraph V}
    (h : ∀ x y, G.Adj x y ↔ H.Adj x y) : G = H := by
  refine LoopedGraph.ext ?_ ?_
  · ext x y
    constructor
    · intro hadj
      have hne := G.toSimpleGraph.ne_of_adj hadj
      have hH := (h x y).mp ((G.adj_def x y).mpr (Or.inl hadj))
      exact ((H.adj_def x y).mp hH).elim id fun ⟨heq, _⟩ ↦ (hne heq).elim
    · intro hadj
      have hne := H.toSimpleGraph.ne_of_adj hadj
      have hG := (h x y).mpr ((H.adj_def x y).mpr (Or.inl hadj))
      exact ((G.adj_def x y).mp hG).elim id fun ⟨heq, _⟩ ↦ (hne heq).elim
  · ext x
    rw [← G.adj_self_iff, ← H.adj_self_iff, h x x]

/-- Constructs a `LoopedGraph` from an arbitrary symmetric adjacency relation. -/
def LoopedGraph.ofAdj {V : Type*} (Adj : V → V → Prop) (symm : Std.Symm Adj) :
    LoopedGraph V where
  toSimpleGraph :=
    { Adj := fun x y ↦ x ≠ y ∧ Adj x y
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, symm.symm _ _ h.2⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  loopSet := {v | Adj v v}

/-- Adjacency characterization for `LoopedGraph.ofAdj`. -/
@[simp]
theorem LoopedGraph.ofAdj_adj {V : Type*} (Adj : V → V → Prop) (symm : Std.Symm Adj)
    (x y : V) : (LoopedGraph.ofAdj Adj symm).Adj x y ↔ Adj x y := by
  rw [LoopedGraph.adj_def]
  change (x ≠ y ∧ Adj x y) ∨ (x = y ∧ Adj x x) ↔ Adj x y
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy]

/-- An independent set in a looped graph `G` (including no self-loops on elements). -/
def LoopedGraph.IsIndepSet {V : Type*} (G : LoopedGraph V) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

/-- Definitional expansion of `LoopedGraph.IsIndepSet`. -/
theorem LoopedGraph.isIndepSet_def {V : Type*} (G : LoopedGraph V) (S : Set V) :
    G.IsIndepSet S ↔ ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y :=
  Iff.rfl

/-- Every vertex in an independent set of a looped graph is loopless. -/
theorem LoopedGraph.IsIndepSet.not_adj_self {V : Type*} {G : LoopedGraph V} {S : Set V}
    (hS : G.IsIndepSet S) {x : V} (hx : x ∈ S) : ¬ G.Adj x x :=
  hS x hx x hx

/-- The finset of all finite independent sets of a finite looped graph. -/
noncomputable def LoopedGraph.indepSets {V : Type*} [Fintype V] (G : LoopedGraph V) :
    Finset (Finset V) := by
  classical
  exact (Finset.univ : Finset V).powerset.filter fun S ↦ G.IsIndepSet (S : Set V)

/-- Definitional expansion of `LoopedGraph.indepSets`. -/
theorem LoopedGraph.indepSets_def {V : Type*} [Fintype V] (G : LoopedGraph V) :
    (G.indepSets : Set (Finset V)) = {S : Finset V | G.IsIndepSet (S : Set V)} := by
  classical
  ext S
  change S ∈ (Finset.univ : Finset V).powerset.filter
    (fun T : Finset V ↦ G.IsIndepSet (T : Set V)) ↔ _
  simp

/-- Membership characterization for `LoopedGraph.indepSets`. -/
@[simp]
theorem LoopedGraph.mem_indepSets_iff {V : Type*} [Fintype V] {G : LoopedGraph V}
    {S : Finset V} : S ∈ G.indepSets ↔ G.IsIndepSet (S : Set V) := by
  rw [← Finset.mem_coe, G.indepSets_def, Set.mem_ofPred_eq]

/-- The empty finset is always an independent set in a looped graph. -/
theorem LoopedGraph.indepSets_nonempty {V : Type*} [Fintype V] (G : LoopedGraph V) :
    G.indepSets.Nonempty :=
  ⟨∅, G.mem_indepSets_iff.mpr fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩

/-- The independence number `α(G)` of a finite looped graph. -/
noncomputable def LoopedGraph.indepNum {V : Type*} [Fintype V] (G : LoopedGraph V) : ℕ :=
  G.indepSets.sup Finset.card

/-- Definitional expansion of `LoopedGraph.indepNum`. -/
theorem LoopedGraph.indepNum_def {V : Type*} [Fintype V] (G : LoopedGraph V) :
    G.indepNum = G.indepSets.sup Finset.card := by rfl

/-- Every independent finset has cardinality at most `G.indepNum`. -/
theorem LoopedGraph.card_le_indepNum {V : Type*} [Fintype V] {G : LoopedGraph V} {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) : S.card ≤ G.indepNum := by
  rw [LoopedGraph.indepNum_def]; exact Finset.le_sup (G.mem_indepSets_iff.mpr hS)

/-- Some independent finset attains `G.indepNum`. -/
theorem LoopedGraph.exists_isIndepSet_card_eq_indepNum {V : Type*} [Fintype V]
    (G : LoopedGraph V) : ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ S.card = G.indepNum := by
  obtain ⟨S, hS, hEq⟩ := Finset.exists_mem_eq_sup G.indepSets G.indepSets_nonempty Finset.card
  exact ⟨S, G.mem_indepSets_iff.mp hS, by rw [LoopedGraph.indepNum_def, hEq]⟩

/-- The normalized independence number `barAlpha(G) = α(G) / |V|`. -/
noncomputable def LoopedGraph.barAlpha {V : Type*} [Fintype V] (G : LoopedGraph V) : ℝ :=
  (G.indepNum : ℝ) / (Fintype.card V : ℝ)

/-- Definitional expansion of `LoopedGraph.barAlpha`. -/
theorem LoopedGraph.barAlpha_def {V : Type*} [Fintype V] (G : LoopedGraph V) :
    G.barAlpha = (G.indepNum : ℝ) / (Fintype.card V : ℝ) := by rfl

/-- `LoopedGraph.barAlpha` is always nonnegative. -/
theorem LoopedGraph.barAlpha_nonneg {V : Type*} [Fintype V] (G : LoopedGraph V) :
    0 ≤ G.barAlpha := by
  rw [LoopedGraph.barAlpha_def]; positivity

/-- `LoopedGraph.barAlpha` is at most `1`. -/
theorem LoopedGraph.barAlpha_le_one {V : Type*} [Fintype V] (G : LoopedGraph V) :
    G.barAlpha ≤ 1 := by
  obtain ⟨S, _, hcard⟩ := G.exists_isIndepSet_card_eq_indepNum
  rw [LoopedGraph.barAlpha_def, ← hcard, ← unifProb_def]; exact unifProb_le_one S

/-- `sSup` characterization of `LoopedGraph.barAlpha` via `unifProb`. -/
theorem LoopedGraph.barAlpha_eq_sSup {V : Type*} [Fintype V] (G : LoopedGraph V) :
    G.barAlpha = sSup (unifProb '' (G.indepSets : Set (Finset V))) := by
  obtain ⟨S₀, hS₀, hcard₀⟩ := G.exists_isIndepSet_card_eq_indepNum
  refine le_antisymm ?_ (csSup_le ⟨unifProb ∅, ∅, G.mem_indepSets_iff.mpr
      (fun _ hx ↦ (Finset.notMem_empty _ hx).elim), rfl⟩ ?_)
  · rw [LoopedGraph.barAlpha_def, ← hcard₀, ← unifProb_def]
    exact le_csSup ⟨1, fun _ ⟨S, _, h⟩ ↦ h ▸ unifProb_le_one S⟩
      ⟨S₀, G.mem_indepSets_iff.mpr hS₀, rfl⟩
  · rintro _ ⟨S, hS, rfl⟩; rw [unifProb_def, LoopedGraph.barAlpha_def]
    gcongr; exact G.card_le_indepNum (G.mem_indepSets_iff.mp hS)

/-- Binary Hamming (Cartesian box) product of two looped graphs. -/
def LoopedGraph.boxProd {V W : Type*} (G : LoopedGraph V) (H : LoopedGraph W) :
    LoopedGraph (V × W) :=
  LoopedGraph.ofAdj
    (fun x y ↦ (x.1 = y.1 ∧ H.Adj x.2 y.2) ∨ (x.2 = y.2 ∧ G.Adj x.1 y.1))
    ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inl ⟨h.1.symm, H.adj_symm h.2⟩)
      (fun h ↦ Or.inr ⟨h.1.symm, G.adj_symm h.2⟩)⟩

/-- Definitional expansion of `LoopedGraph.boxProd`. -/
theorem LoopedGraph.boxProd_def {V W : Type*} (G : LoopedGraph V) (H : LoopedGraph W) :
    (G.boxProd H).Adj = fun x y ↦
      (x.1 = y.1 ∧ H.Adj x.2 y.2) ∨ (x.2 = y.2 ∧ G.Adj x.1 y.1) :=
  funext fun x ↦ funext fun y ↦ propext (LoopedGraph.ofAdj_adj _ _ x y)

/-- Adjacency characterization for `LoopedGraph.boxProd`. -/
@[simp]
theorem LoopedGraph.boxProd_adj {V W : Type*} (G : LoopedGraph V) (H : LoopedGraph W)
    (x y : V × W) :
    (G.boxProd H).Adj x y ↔ (x.1 = y.1 ∧ H.Adj x.2 y.2) ∨ (x.2 = y.2 ∧ G.Adj x.1 y.1) := by
  rw [LoopedGraph.boxProd_def]

/-- Indexed Hamming (Cartesian box) product of looped graphs. -/
def LoopedGraph.piBoxProd {ι : Type*} {V : ι → Type*} (G : ∀ i, LoopedGraph (V i)) :
    LoopedGraph (∀ i, V i) :=
  LoopedGraph.ofAdj
    (fun x y ↦ ∃ i : ι, (G i).Adj (x i) (y i) ∧ ∀ j : ι, j ≠ i → x j = y j)
    ⟨fun _ _ ⟨i, ha, he⟩ ↦ ⟨i, (G i).adj_symm ha, fun j hj ↦ (he j hj).symm⟩⟩

/-- Definitional expansion of `LoopedGraph.piBoxProd`. -/
theorem LoopedGraph.piBoxProd_def {ι : Type*} {V : ι → Type*} (G : ∀ i, LoopedGraph (V i)) :
    (LoopedGraph.piBoxProd G).Adj =
      fun x y ↦ ∃ i : ι, (G i).Adj (x i) (y i) ∧ ∀ j : ι, j ≠ i → x j = y j :=
  funext fun x ↦ funext fun y ↦ propext (LoopedGraph.ofAdj_adj _ _ x y)

/-- Adjacency characterization for `LoopedGraph.piBoxProd`. -/
@[simp]
theorem LoopedGraph.piBoxProd_adj {ι : Type*} {V : ι → Type*} (G : ∀ i, LoopedGraph (V i))
    (x y : ∀ i, V i) :
    (LoopedGraph.piBoxProd G).Adj x y ↔
      ∃ i : ι, (G i).Adj (x i) (y i) ∧ ∀ j : ι, j ≠ i → x j = y j := by
  rw [LoopedGraph.piBoxProd_def]

/-- The `t`-fold Hamming power `G^{\square t}` of a looped graph `G`. -/
def LoopedGraph.boxPower {V : Type*} (G : LoopedGraph V) (t : ℕ) : LoopedGraph (Fin t → V) :=
  LoopedGraph.piBoxProd fun _ : Fin t ↦ G

/-- Definitional expansion of `LoopedGraph.boxPower`. -/
theorem LoopedGraph.boxPower_def {V : Type*} (G : LoopedGraph V) (t : ℕ) :
    (G.boxPower t).Adj =
      fun x y ↦ ∃ i : Fin t, G.Adj (x i) (y i) ∧ ∀ j : Fin t, j ≠ i → x j = y j :=
  LoopedGraph.piBoxProd_def (fun _ : Fin t ↦ G)

/-- Adjacency characterization for `LoopedGraph.boxPower`. -/
@[simp]
theorem LoopedGraph.boxPower_adj {V : Type*} (G : LoopedGraph V) (t : ℕ) (x y : Fin t → V) :
    (G.boxPower t).Adj x y ↔
      ∃ i : Fin t, G.Adj (x i) (y i) ∧ ∀ j : Fin t, j ≠ i → x j = y j := by
  rw [LoopedGraph.boxPower_def]

/-- Decidable adjacency for `LoopedGraph.boxPower`. -/
instance LoopedGraph.instDecidableRelBoxPowerAdj {V : Type*} [DecidableEq V] (G : LoopedGraph V)
    [DecidableRel G.Adj] (t : ℕ) : DecidableRel (G.boxPower t).Adj := fun x y ↦
  decidable_of_iff (∃ i : Fin t, G.Adj (x i) (y i) ∧ ∀ j : Fin t, j ≠ i → x j = y j)
    (G.boxPower_adj t x y).symm

/-- Embedding a `SimpleGraph` into `LoopedGraph`. -/
def LoopedGraph.ofSimpleGraph {V : Type*} (G : SimpleGraph V) : LoopedGraph V where
  toSimpleGraph := G
  loopSet := ∅

/-- Adjacency characterization for `LoopedGraph.ofSimpleGraph`. -/
@[simp]
theorem LoopedGraph.ofSimpleGraph_adj {V : Type*} (G : SimpleGraph V) (x y : V) :
    (LoopedGraph.ofSimpleGraph G).Adj x y ↔ G.Adj x y := by
  rw [LoopedGraph.adj_def]
  change G.Adj x y ∨ (x = y ∧ x ∈ (∅ : Set V)) ↔ G.Adj x y
  simp

/-- Definitional expansion of `LoopedGraph.ofSimpleGraph`. -/
theorem LoopedGraph.ofSimpleGraph_def {V : Type*} (G : SimpleGraph V) :
    (LoopedGraph.ofSimpleGraph G).Adj = G.Adj :=
  funext fun x ↦ funext fun y ↦ propext (LoopedGraph.ofSimpleGraph_adj G x y)

/-- Independent sets of `LoopedGraph.ofSimpleGraph G` coincide with those of `G`. -/
theorem LoopedGraph.ofSimpleGraph_isIndepSet_iff {V : Type*} (G : SimpleGraph V) (S : Set V) :
    (LoopedGraph.ofSimpleGraph G).IsIndepSet S ↔ G.IsIndepSet S := by
  rw [LoopedGraph.isIndepSet_def, SimpleGraph.isIndepSet_iff, Set.Pairwise]
  refine ⟨fun h x hx y hy _ ↦ by simpa using h x hx y hy, fun h x hx y hy ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp
  · simpa using h hx hy hxy

/-- Independence number of `LoopedGraph.ofSimpleGraph G` equals `G.indepNum`. -/
theorem LoopedGraph.indepNum_ofSimpleGraph {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (LoopedGraph.ofSimpleGraph G).indepNum = G.indepNum := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ := (LoopedGraph.ofSimpleGraph G).exists_isIndepSet_card_eq_indepNum
    exact hcard ▸ ((LoopedGraph.ofSimpleGraph_isIndepSet_iff G S).mp hS).card_le_indepNum
  · obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
    exact hS.card_eq ▸ LoopedGraph.card_le_indepNum
      ((LoopedGraph.ofSimpleGraph_isIndepSet_iff G S).mpr hS.isIndepSet)

/-- `LoopedGraph.boxPower` on `ofSimpleGraph G` agrees with `SimpleGraph.boxPower`. -/
theorem LoopedGraph.ofSimpleGraph_boxPower {V : Type*} (G : SimpleGraph V) (t : ℕ) :
    (LoopedGraph.ofSimpleGraph G).boxPower t =
      LoopedGraph.ofSimpleGraph (SimpleGraph.boxPower t G) := by
  apply LoopedGraph.ext_adj
  intro x y
  simp [SimpleGraph.boxPower_adj]

/-- Adjacency characterization for `LoopedGraph.toSimpleGraph`. -/
@[simp]
theorem LoopedGraph.toSimpleGraph_adj {V : Type*} (G : LoopedGraph V) (x y : V) :
    G.toSimpleGraph.Adj x y ↔ x ≠ y ∧ G.Adj x y := by
  rw [LoopedGraph.adj_def]
  constructor
  · intro h
    exact ⟨G.toSimpleGraph.ne_of_adj h, Or.inl h⟩
  · rintro ⟨hne, h | ⟨heq, _⟩⟩
    · exact h
    · exact (hne heq).elim

/-- Definitional expansion of `LoopedGraph.toSimpleGraph`. -/
theorem LoopedGraph.toSimpleGraph_def {V : Type*} (G : LoopedGraph V) :
    G.toSimpleGraph.Adj = fun x y ↦ x ≠ y ∧ G.Adj x y :=
  funext fun x ↦ funext fun y ↦ propext (G.toSimpleGraph_adj x y)

/-- For a loopless `LoopedGraph`, independent sets match those of `G.toSimpleGraph`. -/
theorem LoopedGraph.isIndepSet_toSimpleGraph_of_irrefl {V : Type*} {G : LoopedGraph V}
    (hirr : ∀ v : V, ¬ G.Adj v v) (S : Set V) :
    G.IsIndepSet S ↔ G.toSimpleGraph.IsIndepSet S := by
  rw [LoopedGraph.isIndepSet_def, SimpleGraph.isIndepSet_iff, Set.Pairwise]
  refine ⟨fun h x hx y hy _ hadj ↦ h x hx y hy (G.toSimpleGraph_adj x y |>.mp hadj).2,
    fun h x hx y hy hadj ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; exact hirr x hadj
  · exact h hx hy hxy ((G.toSimpleGraph_adj x y).mpr ⟨hxy, hadj⟩)

/-- For a loopless `LoopedGraph`, `G.indepNum = G.toSimpleGraph.indepNum`. -/
theorem LoopedGraph.indepNum_toSimpleGraph_of_irrefl {V : Type*} [Fintype V] {G : LoopedGraph V}
    (hirr : ∀ v : V, ¬ G.Adj v v) : G.indepNum = G.toSimpleGraph.indepNum := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ := G.exists_isIndepSet_card_eq_indepNum
    exact hcard ▸ ((G.isIndepSet_toSimpleGraph_of_irrefl hirr S).mp hS).card_le_indepNum
  · obtain ⟨S, hS⟩ := G.toSimpleGraph.exists_isNIndepSet_indepNum
    exact hS.card_eq ▸ LoopedGraph.card_le_indepNum
      ((G.isIndepSet_toSimpleGraph_of_irrefl hirr S).mpr hS.isIndepSet)

/-- Induced `SimpleGraph` on the loopless vertices `{v : V // ¬ G.Adj v v}` of `G`. -/
def LoopedGraph.toLooplessSimpleGraph {V : Type*} (G : LoopedGraph V) :
    SimpleGraph {v : V // ¬ G.Adj v v} where
  Adj u v := G.Adj u.1 v.1
  symm := ⟨fun _ _ h ↦ G.adj_symm h⟩
  loopless := ⟨fun u h ↦ u.2 h⟩

/-- Definitional expansion of `LoopedGraph.toLooplessSimpleGraph`. -/
theorem LoopedGraph.toLooplessSimpleGraph_def {V : Type*} (G : LoopedGraph V) :
    G.toLooplessSimpleGraph.Adj = fun u v : {v : V // ¬ G.Adj v v} ↦ G.Adj u.1 v.1 := by rfl

/-- Adjacency characterization for `LoopedGraph.toLooplessSimpleGraph`. -/
@[simp]
theorem LoopedGraph.toLooplessSimpleGraph_adj {V : Type*} (G : LoopedGraph V)
    (u v : {v : V // ¬ G.Adj v v}) :
    G.toLooplessSimpleGraph.Adj u v ↔ G.Adj u.1 v.1 := by
  rw [LoopedGraph.toLooplessSimpleGraph_def]

/-- Independent sets of `G` correspond bijectively to those of `G.toLooplessSimpleGraph`. -/
theorem LoopedGraph.isIndepSet_iff_toLooplessSimpleGraph {V : Type*} (G : LoopedGraph V)
    (S : Set V) :
    G.IsIndepSet S ↔ (∀ x ∈ S, ¬ G.Adj x x) ∧
      G.toLooplessSimpleGraph.IsIndepSet {u : {v : V // ¬ G.Adj v v} | u.1 ∈ S} := by
  rw [LoopedGraph.isIndepSet_def, SimpleGraph.isIndepSet_iff, Set.Pairwise]
  refine ⟨fun h ↦ ⟨fun x hx ↦ h x hx x hx, fun u hu v hv _ hadj ↦
      h u.1 hu v.1 hv ((G.toLooplessSimpleGraph_adj u v).mp hadj)⟩, ?_⟩
  rintro ⟨hnoloop, h⟩ x hx y hy hadj
  by_cases hxy : x = y
  · subst hxy; exact hnoloop x hx hadj
  · exact h hx hy (fun heq ↦ hxy (congrArg Subtype.val heq))
      ((G.toLooplessSimpleGraph_adj ⟨x, hnoloop x hx⟩ ⟨y, hnoloop y hy⟩).mpr hadj)

/-- `LoopedGraph.indepNum` is preserved by `LoopedGraph.toLooplessSimpleGraph`. -/
theorem LoopedGraph.indepNum_eq_toLooplessSimpleGraph {V : Type*} [Fintype V]
    (G : LoopedGraph V) : G.indepNum = G.toLooplessSimpleGraph.indepNum := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ := G.exists_isIndepSet_card_eq_indepNum
    let S' : Finset {v : V // ¬ G.Adj v v} := S.subtype fun v ↦ ¬ G.Adj v v
    have hmap : S'.map ⟨Subtype.val, Subtype.val_injective⟩ = S := by
      ext x; simp only [S', Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ⟨⟨x, hS.not_adj_self hx⟩, hx, rfl⟩⟩
    have hS' : G.toLooplessSimpleGraph.IsIndepSet (S' : Set {v : V // ¬ G.Adj v v}) :=
      fun u hu v hv _ hadj ↦ hS u.1 (Finset.mem_subtype.mp hu) v.1 (Finset.mem_subtype.mp hv)
        ((G.toLooplessSimpleGraph_adj u v).mp hadj)
    simpa [← hcard, ← hmap] using hS'.card_le_indepNum
  · obtain ⟨S', hS'⟩ := G.toLooplessSimpleGraph.exists_isNIndepSet_indepNum
    let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS : G.IsIndepSet (S : Set V) := fun x hx y hy hadj ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
      by_cases huv : u = v
      · subst huv; exact u.2 hadj
      · exact hS'.isIndepSet hu hv huv ((G.toLooplessSimpleGraph_adj u v).mpr hadj)
    simpa [S, hS'.card_eq] using G.card_le_indepNum hS

/-- The looped Kneser graph `K(n)` on `{0, 1}^n` (`main.tex:319–321`), with a self-loop at
the all-`false` vector `0`. -/
def kneserCubeGraph (n : ℕ) : LoopedGraph (Fin n → Bool) :=
  LoopedGraph.ofAdj (fun x y ↦ ∀ i : Fin n, ¬ (x i = true ∧ y i = true))
    ⟨fun _ _ h i hi ↦ h i ⟨hi.2, hi.1⟩⟩

/-- Definitional expansion of `kneserCubeGraph`. -/
theorem kneserCubeGraph_def (n : ℕ) :
    (kneserCubeGraph n).Adj =
      fun x y : Fin n → Bool ↦ ∀ i : Fin n, ¬ (x i = true ∧ y i = true) :=
  funext fun x ↦ funext fun y ↦ propext (LoopedGraph.ofAdj_adj _ _ x y)

/-- Adjacency characterization for `kneserCubeGraph`. -/
@[simp]
theorem kneserCubeGraph_adj {n : ℕ} (x y : Fin n → Bool) :
    (kneserCubeGraph n).Adj x y ↔ ∀ i : Fin n, ¬ (x i = true ∧ y i = true) := by
  rw [kneserCubeGraph_def]

/-- Decidable adjacency for `kneserCubeGraph`. -/
instance instDecidableRelKneserCubeGraphAdj (n : ℕ) : DecidableRel (kneserCubeGraph n).Adj :=
  fun x y ↦ decidable_of_iff (∀ i : Fin n, ¬ (x i = true ∧ y i = true))
    (kneserCubeGraph_adj x y).symm

/-- Self-loop characterization in `kneserCubeGraph n`: only the all-`false` vector loops. -/
theorem kneserCubeGraph_adj_self_iff {n : ℕ} (v : Fin n → Bool) :
    (kneserCubeGraph n).Adj v v ↔ v = fun _ ↦ false := by
  rw [kneserCubeGraph_adj, funext_iff]
  exact forall_congr' fun i ↦ by cases v i <;> simp

/-- Self-loop characterization in `(kneserCubeGraph n).boxPower t`. -/
theorem kneserCubeGraph_boxPower_adj_self_iff {t n : ℕ} (x : Fin t → Fin n → Bool) :
    ((kneserCubeGraph n).boxPower t).Adj x x ↔ ∃ i : Fin t, x i = fun _ ↦ false := by
  rw [LoopedGraph.boxPower_adj]
  exact exists_congr fun i ↦ by rw [kneserCubeGraph_adj_self_iff]; simp

/-- For `1 ≤ n`, the loopless part of `(kneserCubeGraph n).boxPower t` is nonempty. -/
theorem nonempty_loopless_kneserCubeGraph_boxPower {t n : ℕ} (hn : 1 ≤ n) :
    Nonempty {x : Fin t → Fin n → Bool // ¬ ((kneserCubeGraph n).boxPower t).Adj x x} := by
  refine ⟨⟨fun _ _ ↦ true, fun h ↦ ?_⟩⟩
  obtain ⟨i, hi⟩ := (kneserCubeGraph_boxPower_adj_self_iff _).mp h
  simpa using congrFun hi ⟨0, hn⟩

/-- Exact number of loopless vertices in `(kneserCubeGraph n).boxPower t`. -/
theorem card_loopless_kneserCubeGraph_boxPower (t n : ℕ) :
    Fintype.card {x : Fin t → Fin n → Bool // ¬ ((kneserCubeGraph n).boxPower t).Adj x x} =
      (2 ^ n - 1) ^ t := by
  classical
  let nz := {b : Fin n → Bool // b ≠ fun _ ↦ false}
  have e : {x : Fin t → Fin n → Bool // ¬ ((kneserCubeGraph n).boxPower t).Adj x x} ≃
      (Fin t → nz) :=
    { toFun := fun x i ↦
        ⟨x.1 i, fun h ↦ x.2 ((kneserCubeGraph_boxPower_adj_self_iff x.1).mpr ⟨i, h⟩)⟩
      invFun := fun y ↦ ⟨fun i ↦ (y i).1, fun h ↦ by
        obtain ⟨i, hi⟩ := (kneserCubeGraph_boxPower_adj_self_iff _).mp h; exact (y i).2 hi⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hsub : nz ≃ {b : Fin n → Bool // b ∈ (Finset.univ : Finset (Fin n → Bool)).erase
      (fun _ ↦ false)} :=
    { toFun := fun b ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩⟩
      invFun := fun b ↦ ⟨b.1, (Finset.mem_erase.mp b.2).1⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcard_nz : Fintype.card nz = 2 ^ n - 1 := by
    rw [Fintype.card_congr hsub, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  rw [Fintype.card_congr e, Fintype.card_fun, hcard_nz, Fintype.card_fin]

/-- Canonical embedding of `SimpleGraph.kneserGraph (Fin n) r` (`1 ≤ r`) into the loopless
part of `kneserCubeGraph n`. -/
def kneserGraphEmbedKneserCubeGraph (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    SimpleGraph.kneserGraph (Fin n) r ↪g (kneserCubeGraph n).toLooplessSimpleGraph where
  toFun s := ⟨fun i ↦ decide (i ∈ s.1), fun hadj ↦ by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < s.1.card)
    exact (kneserCubeGraph_adj _ _).mp hadj i ⟨by simp [hi], by simp [hi]⟩⟩
  inj' _ _ h := Subtype.ext (Finset.ext fun i ↦ by simpa using congrFun (congrArg Subtype.val h) i)
  map_rel_iff' {s t} := by
    rw [LoopedGraph.toLooplessSimpleGraph_adj, kneserCubeGraph_adj,
      SimpleGraph.kneserGraph_adj_iff_disjoint hr, Finset.disjoint_left]
    refine forall_congr' fun i ↦ ?_
    change ¬ (decide (i ∈ s.1) = true ∧ decide (i ∈ t.1) = true) ↔ i ∈ s.1 → i ∉ t.1
    simp [not_and]

/-- Conjecture `\ref{Kneser2}` (`main.tex:337–342`): the uniform-over-`n` normalized independence
number of `K(n)^{\square t}` tends to `0` as `t → ∞`. -/
def Kneser2Conjecture : Prop :=
  Tendsto (fun t ↦ sSup (Set.range fun n ↦ ((kneserCubeGraph n).boxPower t).barAlpha))
    atTop (nhds 0)

/-- Definitional expansion of `Kneser2Conjecture`. -/
theorem kneser2Conjecture_def :
    Kneser2Conjecture =
      Tendsto (fun t ↦ sSup (Set.range fun n ↦ ((kneserCubeGraph n).boxPower t).barAlpha))
        atTop (nhds 0) := by rfl

/-- Characterization of `Kneser2Conjecture`. -/
theorem kneser2Conjecture_iff :
    Kneser2Conjecture ↔
      Tendsto (fun t ↦ sSup (Set.range fun n ↦ ((kneserCubeGraph n).boxPower t).barAlpha))
        atTop (nhds 0) := Iff.rfl

end LoopedGraphs

end Papers.arxiv_2208_06858
