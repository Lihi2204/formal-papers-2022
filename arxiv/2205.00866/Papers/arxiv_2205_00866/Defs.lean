module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Bao Liu, Lu-Lu Fang, Qian Zheng,
   Xin-Bei Peng, "The Laplacians, Kirchhoff index and complexity of linear M\"obius and cylinder
   octagonal-quadrilateral networks", arXiv:2205.00866 (v2), https://arxiv.org/abs/2205.00866.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.KirchhoffIndex
public import PaperLib.Combinatorics.MatrixTree.SpectralKirchhoff
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Block

import PaperLib.Combinatorics.ElectricalNetwork.Basic
import PaperLib.Combinatorics.MatrixTree.ConeGraph
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Positivity

/-!
# Octagonal-Quadrilateral Networks and Laplacian Blocks

Core network constructions, structural properties, unordered/ordered-pair Kirchhoff index
identities (on `SimpleGraph.kirchhoffIndex`), and Laplacian block decompositions under standard
Lean axioms for linear, Möbius, and cylinder octagonal-quadrilateral networks.

## Main declarations

- **Kirchhoff index pair-sum identities (on `SimpleGraph.kirchhoffIndex`)**:
  - `Papers.arxiv_2205_00866.kirchhoffIndex_eq_sum_sym2`,
    `Papers.arxiv_2205_00866.kirchhoffIndex_fin_eq_sum_lt`
- **Network vertex sets, simple graphs, and opposite-edge identifications**:
  - `Papers.arxiv_2205_00866.OctQuadVertex`, `LinearOctQuadVertex`, `pathAdj`, `isRungIdx`,
    `isWrapPair`
  - `Papers.arxiv_2205_00866.linearOctQuadGraph` ($L_n^{8,4}$),
    `mobiusOctQuadGraph` ($Q_n(8,4)$), `cylinderOctQuadGraph` ($Q'_n(8,4)$)
  - `Papers.arxiv_2205_00866.mobiusIdentMap`, `cylinderIdentMap`,
    `mobiusOctQuadGraph_adj_iff_linearOctQuadGraph`,
    `cylinderOctQuadGraph_adj_iff_linearOctQuadGraph`,
    `pathAdj_or_isWrapPair_iff_cycleGraph_adj`
- **Counts, degrees, connectedness, and rail-swap automorphisms**:
  - `Papers.arxiv_2205_00866.card_octQuadVertex`, `card_linearOctQuadVertex`,
    `degree_mobiusOctQuadGraph_inl`, `degree_mobiusOctQuadGraph_inr`,
    `degree_cylinderOctQuadGraph_inl`, `degree_cylinderOctQuadGraph_inr`
  - `Papers.arxiv_2205_00866.card_edgeFinset_mobiusOctQuadGraph`,
    `card_edgeFinset_cylinderOctQuadGraph`, `card_edgeFinset_linearOctQuadGraph`
  - `Papers.arxiv_2205_00866.connected_linearOctQuadGraph`, `connected_mobiusOctQuadGraph`,
    `connected_cylinderOctQuadGraph`, `mobiusRailSwapIso`, `cylinderRailSwapIso`
- **Laplacian block submatrices**:
  - `Papers.arxiv_2205_00866.mobiusLapV11`, `mobiusLapV12`, `mobiusLapA`, `mobiusLapS`,
    `cylinderLapV11`, `cylinderLapV12`, `cylinderLapA`, `cylinderLapS`
  - `Papers.arxiv_2205_00866.lapMatrix_mobiusOctQuadGraph`, `lapMatrix_cylinderOctQuadGraph`,
    `mobiusLapA_eq_lapMatrix_cycleGraph`, `cylinderLapA_eq_lapMatrix_cycleGraph`,
    `mobiusLapS_apply`, `cylinderLapS_apply`

## Source correspondence

- `arXiv:2205.00866v2`, Abstract & Section 1: Kirchhoff index $Kf(G) = \sum_{i < j} r_{ij}$
  (`SimpleGraph.kirchhoffIndex`), linear octagonal-quadrilateral network $L_n^{8,4}$ ($8n + 2$
  vertices, $10n + 1$ edges, $n$ octagons and $n$ quadrilaterals), Möbius network $Q_n(8,4)$ and
  cylinder network $Q'_n(8,4)$ via reverse and order-preserving opposite-edge identification, vertex
  count $8n$, and edge count $10n$.
- `arXiv:2205.00866v2`, Section 2 & Section 3 setup: spanning-tree complexity $\mathscr{L}(G)$
  (`SimpleGraph.spanningTreeCount`), rail-swap involution $\pi = (1, 1')(2, 2')\cdots(4n, (4n)')$,
  and $4n \times 4n$ Laplacian blocks $L_{V_1 V_1}$, $L_{V_1 V_2}$,
  $L_A = L_{V_1 V_1} + L_{V_1 V_2} = L(C_{4n})$, $L_S = L_{V_1 V_1} - L_{V_1 V_2}$,
  $L'_A = L(C_{4n})$, and $L'_S$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2205_00866

/-! ### 1. Kirchhoff Index Pair-Sum Characterizations -/

private theorem effectiveResistance_symm' {V : Type*} [Fintype V] (G : SimpleGraph V)
    (R : ℝ) (u v : V) :
    G.effectiveResistance R u v = G.effectiveResistance R v u := by
  rw [SimpleGraph.effectiveResistance_def, SimpleGraph.effectiveResistance_def,
    ElectricalNetwork.ResistorNetwork.effectiveResistance_symm]

private theorem effectiveResistance_self' {V : Type*} [Fintype V] (G : SimpleGraph V)
    (R : ℝ) (u : V) :
    G.effectiveResistance R u u = 0 := by
  rw [SimpleGraph.effectiveResistance_def,
    ElectricalNetwork.ResistorNetwork.effectiveResistance_self]

/-- Unordered-pair (`Sym2 V`) expansion of `SimpleGraph.kirchhoffIndex`. -/
theorem kirchhoffIndex_eq_sum_sym2 {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.kirchhoffIndex =
      ∑ e : Sym2 V, SimpleGraph.sym2Weight (G.effectiveResistance 1) e := by
  classical
  let f : V → V → ℝ := G.effectiveResistance 1
  have hsymm : ∀ u v : V, f u v = f v u := effectiveResistance_symm' G 1
  have hdiag : ∀ u : V, f u u = 0 := effectiveResistance_self' G 1
  let g : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (V × V)))
    (t := (Finset.univ : Finset (Sym2 V))) (g := g) (f := fun p ↦ f p.1 p.2)
    (fun _ _ ↦ Finset.mem_univ _)
  have htwo : 2 * ∑ e : Sym2 V, SimpleGraph.sym2Weight f e = ∑ u : V, ∑ v : V, f u v := by
    rw [← Fintype.sum_prod_type', ← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      by_cases huv : u = v
      · subst huv
        have hzero : ∀ p ∈ Finset.univ.filter (fun p : V × V ↦ g p = s(u, u)), f p.1 p.2 = 0 := by
          rintro ⟨a, b⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Sym2.eq_iff] at hp
          rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hdiag _
        rw [Finset.sum_eq_zero hzero, SimpleGraph.sym2Weight_mk_of_symm hsymm, hdiag, mul_zero]
      · have hfilt : Finset.univ.filter (fun p : V × V ↦ g p = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Sym2.eq_iff,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        have hne : (u, v) ≠ (v, u) := fun h ↦ huv (congrArg Prod.fst h)
        rw [hfilt, Finset.sum_pair hne, SimpleGraph.sym2Weight_mk_of_symm hsymm]
        dsimp only
        rw [hsymm v u]
        ring
  rw [SimpleGraph.kirchhoffIndex_eq_half_sum_sum]
  change (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, f u v = ∑ e : Sym2 V, SimpleGraph.sym2Weight f e
  linarith

/-- On `Fin m`, `SimpleGraph.kirchhoffIndex` equals the sum of effective resistances over strictly
ordered pairs `i < j`. -/
theorem kirchhoffIndex_fin_eq_sum_lt {m : ℕ} (G : SimpleGraph (Fin m)) :
    G.kirchhoffIndex =
      ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, G.effectiveResistance 1 i j := by
  let f : Fin m → Fin m → ℝ := G.effectiveResistance 1
  have hsymm : ∀ i j : Fin m, f i j = f j i := effectiveResistance_symm' G 1
  have hdiag : ∀ i : Fin m, f i i = 0 := effectiveResistance_self' G 1
  have hrow : ∀ i : Fin m,
      ∑ j : Fin m, f i j = (∑ j ∈ Finset.Iio i, f i j) + ∑ j ∈ Finset.Ioi i, f i j := by
    intro i
    have huniv : (Finset.univ : Finset (Fin m)) =
        insert i (Finset.Iio i ∪ Finset.Ioi i) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Iio,
        Finset.mem_Ioi, true_iff]
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hgt)
    have hni : i ∉ Finset.Iio i ∪ Finset.Ioi i := by simp
    have hdisj : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact lt_asymm (Finset.mem_Iio.mp hj1) (Finset.mem_Ioi.mp hj2)
    rw [huniv, Finset.sum_insert hni, hdiag i, zero_add, Finset.sum_union hdisj]
  have hswap : (∑ i : Fin m, ∑ j ∈ Finset.Iio i, f i j) =
      ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, f i j := by
    have h1 : (∑ i : Fin m, ∑ j ∈ Finset.Iio i, f i j) =
        ∑ i : Fin m, ∑ j : Fin m, if j < i then f i j else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j; simp
    have h2 : (∑ j : Fin m, ∑ i ∈ Finset.Ioi j, f j i) =
        ∑ j : Fin m, ∑ i : Fin m, if j < i then f j i else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i; simp
    rw [h1, Finset.sum_comm, h2]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsymm i j]
  rw [SimpleGraph.kirchhoffIndex_eq_half_sum_sum]
  change (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, f i j =
    ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, f i j
  simp_rw [hrow, Finset.sum_add_distrib, hswap]
  ring

/-! ### 2. Vertex Set and Adjacency Predicates for $L_n^{8,4}$, $Q_n(8,4)$, and $Q'_n(8,4)$ -/

/-- Vertex type of the closed `n`-unit Möbius and cylinder octagonal-quadrilateral networks:
`Sum.inl i` represents vertex `i + 1` on the top rail $V_1$, and `Sum.inr i` represents vertex
`(i + 1)'` on the bottom rail $V_2$. -/
abbrev OctQuadVertex (n : ℕ) : Type := Fin (4 * n) ⊕ Fin (4 * n)

/-- Vertex type of the linear octagonal-quadrilateral network $L_n^{8,4}$: two parallel rails of
length `4 * n + 1` (`8 * n + 2` vertices in total), forming `n` octagons and `n` quadrilaterals
bounded by opposite end-rung edges at `0` and `4 * n`. -/
abbrev LinearOctQuadVertex (n : ℕ) : Type := Fin (4 * n + 1) ⊕ Fin (4 * n + 1)

/-- Consecutive path adjacency along a finite rail `Fin m`. -/
def pathAdj {m : ℕ} (i j : Fin m) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- Definitional characterization of `pathAdj`. -/
@[simp, grind =]
theorem pathAdj_iff {m : ℕ} (i j : Fin m) :
    pathAdj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl

/-- `pathAdj` is symmetric. -/
theorem pathAdj_symm {m : ℕ} {i j : Fin m} (h : pathAdj i j) : pathAdj j i :=
  h.symm

/-- `pathAdj` is irreflexive. -/
theorem pathAdj_irrefl {m : ℕ} (i : Fin m) : ¬ pathAdj i i := by
  rw [pathAdj_iff]; omega

/-- Decidable relation instance for `pathAdj`. -/
instance instDecidableRelPathAdj {m : ℕ} : DecidableRel (@pathAdj m) :=
  fun i j ↦ inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

/-- Rung-index predicate selecting indices congruent to `0` or `3` modulo `4`, where vertical
edges connect the two rails into alternating octagons and quadrilaterals. -/
def isRungIdx {m : ℕ} (i : Fin m) : Prop :=
  i.val % 4 = 0 ∨ i.val % 4 = 3

/-- Definitional characterization of `isRungIdx`. -/
@[simp, grind =]
theorem isRungIdx_iff {m : ℕ} (i : Fin m) :
    isRungIdx i ↔ i.val % 4 = 0 ∨ i.val % 4 = 3 := Iff.rfl

/-- Decidable predicate instance for `isRungIdx`. -/
instance instDecidablePredIsRungIdx {m : ℕ} : DecidablePred (@isRungIdx m) :=
  fun i ↦ inferInstanceAs (Decidable (i.val % 4 = 0 ∨ i.val % 4 = 3))

/-- Endpoint wraparound pair `{0, 4n - 1}` on `Fin (4 * n)`. -/
def isWrapPair {n : ℕ} (i j : Fin (4 * n)) : Prop :=
  (i.val = 0 ∧ j.val + 1 = 4 * n) ∨ (j.val = 0 ∧ i.val + 1 = 4 * n)

/-- Definitional characterization of `isWrapPair`. -/
@[simp, grind =]
theorem isWrapPair_iff {n : ℕ} (i j : Fin (4 * n)) :
    isWrapPair i j ↔ (i.val = 0 ∧ j.val + 1 = 4 * n) ∨ (j.val = 0 ∧ i.val + 1 = 4 * n) :=
  Iff.rfl

/-- `isWrapPair` is symmetric. -/
theorem isWrapPair_symm {n : ℕ} {i j : Fin (4 * n)} (h : isWrapPair i j) : isWrapPair j i :=
  h.symm

/-- `isWrapPair` is unconditionally irreflexive on `Fin (4 * n)` since `4 * n ≠ 1`. -/
theorem isWrapPair_irrefl {n : ℕ} (i : Fin (4 * n)) : ¬ isWrapPair i i := by
  rw [isWrapPair_iff]; omega

/-- Decidable relation instance for `isWrapPair`. -/
instance instDecidableRelIsWrapPair {n : ℕ} : DecidableRel (@isWrapPair n) :=
  fun i j ↦ inferInstanceAs
    (Decidable ((i.val = 0 ∧ j.val + 1 = 4 * n) ∨ (j.val = 0 ∧ i.val + 1 = 4 * n)))

private theorem not_pathAdj_and_isWrapPair {n : ℕ} {i j : Fin (4 * n)}
    (hp : pathAdj i j) (hw : isWrapPair i j) : False := by
  have hi := i.isLt
  have hj := j.isLt
  rw [pathAdj_iff] at hp
  rw [isWrapPair_iff] at hw
  omega

/-- The linear octagonal-quadrilateral network $L_n^{8,4}$ on `LinearOctQuadVertex n`, consisting
of `n` eight-member rings and `n` four-member rings along two `(4n + 1)`-vertex rails joined by
`2n + 1` vertical rungs at indices congruent to `0` or `3` modulo `4`. -/
def linearOctQuadGraph (n : ℕ) : SimpleGraph (LinearOctQuadVertex n) where
  Adj u v := match u, v with
    | .inl i, .inl j => pathAdj i j
    | .inr i, .inr j => pathAdj i j
    | .inl i, .inr j => i = j ∧ isRungIdx i
    | .inr i, .inl j => i = j ∧ isRungIdx i
  symm := ⟨by
    rintro (i | i) (j | j) h
    · exact pathAdj_symm h
    · exact ⟨h.1.symm, h.1 ▸ h.2⟩
    · exact ⟨h.1.symm, h.1 ▸ h.2⟩
    · exact pathAdj_symm h⟩
  loopless := ⟨by rintro (i | i) <;> exact pathAdj_irrefl i⟩

/-- Decidable adjacency instance for `linearOctQuadGraph n`. -/
instance instDecidableRelLinearOctQuadAdj (n : ℕ) : DecidableRel (linearOctQuadGraph n).Adj := by
  rintro (i | i) (j | j) <;> dsimp [linearOctQuadGraph] <;> infer_instance

/-- Top-rail adjacency in `linearOctQuadGraph n`. -/
@[simp, grind =]
theorem linearOctQuadGraph_adj_inl_inl {n : ℕ} (i j : Fin (4 * n + 1)) :
    (linearOctQuadGraph n).Adj (.inl i) (.inl j) ↔ pathAdj i j := Iff.rfl

/-- Bottom-rail adjacency in `linearOctQuadGraph n`. -/
@[simp, grind =]
theorem linearOctQuadGraph_adj_inr_inr {n : ℕ} (i j : Fin (4 * n + 1)) :
    (linearOctQuadGraph n).Adj (.inr i) (.inr j) ↔ pathAdj i j := Iff.rfl

/-- Cross-rail (`inl` to `inr`) adjacency in `linearOctQuadGraph n`. -/
@[simp, grind =]
theorem linearOctQuadGraph_adj_inl_inr {n : ℕ} (i j : Fin (4 * n + 1)) :
    (linearOctQuadGraph n).Adj (.inl i) (.inr j) ↔ i = j ∧ isRungIdx i := Iff.rfl

/-- Cross-rail (`inr` to `inl`) adjacency in `linearOctQuadGraph n`. -/
@[simp, grind =]
theorem linearOctQuadGraph_adj_inr_inl {n : ℕ} (i j : Fin (4 * n + 1)) :
    (linearOctQuadGraph n).Adj (.inr i) (.inl j) ↔ i = j ∧ isRungIdx i := Iff.rfl

private def openOctQuadSubgraph (n : ℕ) : SimpleGraph (OctQuadVertex n) where
  Adj u v := match u, v with
    | .inl i, .inl j => pathAdj i j
    | .inr i, .inr j => pathAdj i j
    | .inl i, .inr j => i = j ∧ isRungIdx i
    | .inr i, .inl j => i = j ∧ isRungIdx i
  symm := ⟨by
    rintro (i | i) (j | j) h
    · exact pathAdj_symm h
    · exact ⟨h.1.symm, h.1 ▸ h.2⟩
    · exact ⟨h.1.symm, h.1 ▸ h.2⟩
    · exact pathAdj_symm h⟩
  loopless := ⟨by rintro (i | i) <;> exact pathAdj_irrefl i⟩

/-- The Möbius octagonal-quadrilateral network $Q_n(8,4)$ on `OctQuadVertex n`, obtained from the
linear chain by reverse identification of the opposite end-edge (`mobiusIdentMap`). -/
def mobiusOctQuadGraph (n : ℕ) : SimpleGraph (OctQuadVertex n) where
  Adj u v := match u, v with
    | .inl i, .inl j => pathAdj i j
    | .inr i, .inr j => pathAdj i j
    | .inl i, .inr j => (i = j ∧ isRungIdx i) ∨ isWrapPair i j
    | .inr i, .inl j => (i = j ∧ isRungIdx i) ∨ isWrapPair i j
  symm := ⟨by
    rintro (i | i) (j | j) h
    · exact pathAdj_symm h
    · exact h.elim (fun ⟨he, hr⟩ ↦ Or.inl ⟨he.symm, he ▸ hr⟩) (fun hw ↦ Or.inr (isWrapPair_symm hw))
    · exact h.elim (fun ⟨he, hr⟩ ↦ Or.inl ⟨he.symm, he ▸ hr⟩) (fun hw ↦ Or.inr (isWrapPair_symm hw))
    · exact pathAdj_symm h⟩
  loopless := ⟨by rintro (i | i) <;> exact pathAdj_irrefl i⟩

/-- Decidable adjacency instance for `mobiusOctQuadGraph n`. -/
instance instDecidableRelMobiusOctQuadAdj (n : ℕ) : DecidableRel (mobiusOctQuadGraph n).Adj := by
  rintro (i | i) (j | j) <;> dsimp [mobiusOctQuadGraph] <;> infer_instance

/-- Top-rail adjacency in `mobiusOctQuadGraph n`. -/
@[simp, grind =]
theorem mobiusOctQuadGraph_adj_inl_inl {n : ℕ} (i j : Fin (4 * n)) :
    (mobiusOctQuadGraph n).Adj (.inl i) (.inl j) ↔ pathAdj i j := Iff.rfl

/-- Bottom-rail adjacency in `mobiusOctQuadGraph n`. -/
@[simp, grind =]
theorem mobiusOctQuadGraph_adj_inr_inr {n : ℕ} (i j : Fin (4 * n)) :
    (mobiusOctQuadGraph n).Adj (.inr i) (.inr j) ↔ pathAdj i j := Iff.rfl

/-- Cross-rail (`inl` to `inr`) adjacency in `mobiusOctQuadGraph n`. -/
@[simp, grind =]
theorem mobiusOctQuadGraph_adj_inl_inr {n : ℕ} (i j : Fin (4 * n)) :
    (mobiusOctQuadGraph n).Adj (.inl i) (.inr j) ↔ (i = j ∧ isRungIdx i) ∨ isWrapPair i j :=
  Iff.rfl

/-- Cross-rail (`inr` to `inl`) adjacency in `mobiusOctQuadGraph n`. -/
@[simp, grind =]
theorem mobiusOctQuadGraph_adj_inr_inl {n : ℕ} (i j : Fin (4 * n)) :
    (mobiusOctQuadGraph n).Adj (.inr i) (.inl j) ↔ (i = j ∧ isRungIdx i) ∨ isWrapPair i j :=
  Iff.rfl

/-- The cylinder octagonal-quadrilateral network $Q'_n(8,4)$ on `OctQuadVertex n`, obtained from
the linear chain by untwisted same-rail wraparound edges `{inl 0, inl (4n - 1)}` and
`{inr 0, inr (4n - 1)}`. -/
def cylinderOctQuadGraph (n : ℕ) : SimpleGraph (OctQuadVertex n) where
  Adj u v := match u, v with
    | .inl i, .inl j => pathAdj i j ∨ isWrapPair i j
    | .inr i, .inr j => pathAdj i j ∨ isWrapPair i j
    | .inl i, .inr j => i = j ∧ isRungIdx i
    | .inr i, .inl j => i = j ∧ isRungIdx i
  symm := ⟨by
    rintro (i | i) (j | j) h
    · exact h.imp pathAdj_symm isWrapPair_symm
    · exact ⟨h.1.symm, h.1 ▸ h.2⟩
    · exact ⟨h.1.symm, h.1 ▸ h.2⟩
    · exact h.imp pathAdj_symm isWrapPair_symm⟩
  loopless := ⟨by
    rintro (i | i) h
    · exact h.elim (pathAdj_irrefl i) (isWrapPair_irrefl i)
    · exact h.elim (pathAdj_irrefl i) (isWrapPair_irrefl i)⟩

/-- Decidable adjacency instance for `cylinderOctQuadGraph n`. -/
instance instDecidableRelCylinderOctQuadAdj (n : ℕ) :
    DecidableRel (cylinderOctQuadGraph n).Adj := by
  rintro (i | i) (j | j) <;> dsimp [cylinderOctQuadGraph] <;> infer_instance

/-- Top-rail adjacency in `cylinderOctQuadGraph n`. -/
@[simp, grind =]
theorem cylinderOctQuadGraph_adj_inl_inl {n : ℕ} (i j : Fin (4 * n)) :
    (cylinderOctQuadGraph n).Adj (.inl i) (.inl j) ↔ pathAdj i j ∨ isWrapPair i j := Iff.rfl

/-- Bottom-rail adjacency in `cylinderOctQuadGraph n`. -/
@[simp, grind =]
theorem cylinderOctQuadGraph_adj_inr_inr {n : ℕ} (i j : Fin (4 * n)) :
    (cylinderOctQuadGraph n).Adj (.inr i) (.inr j) ↔ pathAdj i j ∨ isWrapPair i j := Iff.rfl

/-- Cross-rail (`inl` to `inr`) adjacency in `cylinderOctQuadGraph n`. -/
@[simp, grind =]
theorem cylinderOctQuadGraph_adj_inl_inr {n : ℕ} (i j : Fin (4 * n)) :
    (cylinderOctQuadGraph n).Adj (.inl i) (.inr j) ↔ i = j ∧ isRungIdx i := Iff.rfl

/-- Cross-rail (`inr` to `inl`) adjacency in `cylinderOctQuadGraph n`. -/
@[simp, grind =]
theorem cylinderOctQuadGraph_adj_inr_inl {n : ℕ} (i j : Fin (4 * n)) :
    (cylinderOctQuadGraph n).Adj (.inr i) (.inl j) ↔ i = j ∧ isRungIdx i := Iff.rfl

/-- For `1 ≤ n`, consecutive path adjacency together with endpoint wraparound on `Fin (4 * n)` is
equivalent to adjacency in `SimpleGraph.cycleGraph (4 * n)`. -/
theorem pathAdj_or_isWrapPair_iff_cycleGraph_adj {n : ℕ} (hn : 1 ≤ n) (i j : Fin (4 * n)) :
    (pathAdj i j ∨ isWrapPair i j) ↔ (SimpleGraph.cycleGraph (4 * n)).Adj i j := by
  have hpos : 4 ≤ 4 * n := Nat.mul_le_mul_left 4 hn
  have hi : i.val < 4 * n := i.isLt
  have hj : j.val < 4 * n := j.isLt
  rw [SimpleGraph.cycleGraph_adj', pathAdj_iff, isWrapPair_iff]
  have hsub : ∀ a b : Fin (4 * n),
      (a - b).val = if b.val ≤ a.val then a.val - b.val else 4 * n + a.val - b.val := by
    intro a b
    split_ifs with hle
    · exact Fin.sub_val_of_le hle
    · exact Fin.coe_sub_iff_lt.mpr (lt_of_not_ge hle)
  rw [hsub i j, hsub j i]
  split_ifs <;> omega

/-! ### 3. Counts, Degrees, Connectedness, and Rail-Swap Automorphisms -/

/-- The closed octagonal-quadrilateral network vertex set `OctQuadVertex n` has `8 * n`
vertices. -/
theorem card_octQuadVertex (n : ℕ) : Fintype.card (OctQuadVertex n) = 8 * n := by
  simp only [OctQuadVertex, Fintype.card_sum, Fintype.card_fin]
  omega

/-- The linear octagonal-quadrilateral network vertex set `LinearOctQuadVertex n` has `8 * n + 2`
vertices. -/
theorem card_linearOctQuadVertex (n : ℕ) : Fintype.card (LinearOctQuadVertex n) = 8 * n + 2 := by
  simp only [LinearOctQuadVertex, Fintype.card_sum, Fintype.card_fin]
  omega

/-- Reverse opposite-edge identification map from `LinearOctQuadVertex n` onto `OctQuadVertex n`
(`1 ≤ n`), identifying `.inl (4n)` with `.inr 0` and `.inr (4n)` with `.inl 0`. -/
def mobiusIdentMap {n : ℕ} (hn : 1 ≤ n) : LinearOctQuadVertex n → OctQuadVertex n
  | .inl i => if h : i.val < 4 * n then .inl ⟨i.val, h⟩ else .inr ⟨0, by omega⟩
  | .inr i => if h : i.val < 4 * n then .inr ⟨i.val, h⟩ else .inl ⟨0, by omega⟩

/-- Order-preserving opposite-edge identification map from `LinearOctQuadVertex n` onto
`OctQuadVertex n` (`1 ≤ n`), identifying `.inl (4n)` with `.inl 0` and `.inr (4n)` with
`.inr 0`. -/
def cylinderIdentMap {n : ℕ} (hn : 1 ≤ n) : LinearOctQuadVertex n → OctQuadVertex n
  | .inl i => if h : i.val < 4 * n then .inl ⟨i.val, h⟩ else .inl ⟨0, by omega⟩
  | .inr i => if h : i.val < 4 * n then .inr ⟨i.val, h⟩ else .inr ⟨0, by omega⟩

/-- For `1 ≤ n`, `mobiusOctQuadGraph n` is the exact quotient simple graph of `linearOctQuadGraph n`
under reverse identification (`mobiusIdentMap hn`) of its opposite end-rung edge. -/
theorem mobiusOctQuadGraph_adj_iff_linearOctQuadGraph {n : ℕ} (hn : 1 ≤ n)
    (u v : OctQuadVertex n) :
    (mobiusOctQuadGraph n).Adj u v ↔
      ∃ x y : LinearOctQuadVertex n,
        (linearOctQuadGraph n).Adj x y ∧ mobiusIdentMap hn x = u ∧ mobiusIdentMap hn y = v := by
  constructor
  · rintro h
    rcases u with i | i <;> rcases v with j | j
    · refine ⟨.inl i.castSucc, .inl j.castSucc, h, ?_, ?_⟩ <;>
        simp [mobiusIdentMap, i.isLt, j.isLt]
    · rcases h with ⟨rfl, hr⟩ | hw
      · refine ⟨.inl i.castSucc, .inr i.castSucc, ⟨rfl, hr⟩, ?_, ?_⟩ <;>
          simp [mobiusIdentMap, i.isLt]
      · rw [isWrapPair_iff] at hw
        rcases hw with ⟨hi0, hjlast⟩ | ⟨hj0, hilast⟩
        · refine ⟨.inr (Fin.last (4 * n)), .inr j.castSucc, ?_, ?_, ?_⟩
          · simp [pathAdj_iff, hjlast]
          · simp [mobiusIdentMap, Fin.ext_iff, hi0]
          · simp [mobiusIdentMap, j.isLt]
        · refine ⟨.inl i.castSucc, .inl (Fin.last (4 * n)), ?_, ?_, ?_⟩
          · simp [pathAdj_iff, hilast]
          · simp [mobiusIdentMap, i.isLt]
          · simp [mobiusIdentMap, Fin.ext_iff, hj0]
    · rcases h with ⟨rfl, hr⟩ | hw
      · refine ⟨.inr i.castSucc, .inl i.castSucc, ⟨rfl, hr⟩, ?_, ?_⟩ <;>
          simp [mobiusIdentMap, i.isLt]
      · rw [isWrapPair_iff] at hw
        rcases hw with ⟨hi0, hjlast⟩ | ⟨hj0, hilast⟩
        · refine ⟨.inl (Fin.last (4 * n)), .inl j.castSucc, ?_, ?_, ?_⟩
          · simp [pathAdj_iff, hjlast]
          · simp [mobiusIdentMap, Fin.ext_iff, hi0]
          · simp [mobiusIdentMap, j.isLt]
        · refine ⟨.inr i.castSucc, .inr (Fin.last (4 * n)), ?_, ?_, ?_⟩
          · simp [pathAdj_iff, hilast]
          · simp [mobiusIdentMap, i.isLt]
          · simp [mobiusIdentMap, Fin.ext_iff, hj0]
    · refine ⟨.inr i.castSucc, .inr j.castSucc, h, ?_, ?_⟩ <;>
        simp [mobiusIdentMap, i.isLt, j.isLt]
  · rintro ⟨x, y, hxy, rfl, rfl⟩
    rcases x with a | a <;> rcases y with b | b
    · have ha_lt := a.isLt; have hb_lt := b.isLt
      rw [linearOctQuadGraph_adj_inl_inl, pathAdj_iff] at hxy
      by_cases ha : a.val < 4 * n <;> by_cases hb : b.val < 4 * n <;>
        simp only [mobiusIdentMap, ha, hb, ↓reduceDIte]
      · exact hxy
      · exact Or.inr (Or.inr ⟨rfl, by dsimp; omega⟩)
      · exact Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩)
      · omega
    · rcases hxy with ⟨rfl, hr⟩
      by_cases ha : a.val < 4 * n <;> simp only [mobiusIdentMap, ha, ↓reduceDIte]
      · exact Or.inl ⟨rfl, hr⟩
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · rcases hxy with ⟨rfl, hr⟩
      by_cases ha : a.val < 4 * n <;> simp only [mobiusIdentMap, ha, ↓reduceDIte]
      · exact Or.inl ⟨rfl, hr⟩
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · have ha_lt := a.isLt; have hb_lt := b.isLt
      rw [linearOctQuadGraph_adj_inr_inr, pathAdj_iff] at hxy
      by_cases ha : a.val < 4 * n <;> by_cases hb : b.val < 4 * n <;>
        simp only [mobiusIdentMap, ha, hb, ↓reduceDIte]
      · exact hxy
      · exact Or.inr (Or.inr ⟨rfl, by dsimp; omega⟩)
      · exact Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩)
      · omega

/-- For `1 ≤ n`, `cylinderOctQuadGraph n` is the exact quotient simple graph of
`linearOctQuadGraph n` under order-preserving identification (`cylinderIdentMap hn`) of its
opposite end-rung edge. -/
theorem cylinderOctQuadGraph_adj_iff_linearOctQuadGraph {n : ℕ} (hn : 1 ≤ n)
    (u v : OctQuadVertex n) :
    (cylinderOctQuadGraph n).Adj u v ↔
      ∃ x y : LinearOctQuadVertex n,
        (linearOctQuadGraph n).Adj x y ∧ cylinderIdentMap hn x = u ∧ cylinderIdentMap hn y = v := by
  constructor
  · rintro h
    rcases u with i | i <;> rcases v with j | j
    · rcases h with hp | hw
      · refine ⟨.inl i.castSucc, .inl j.castSucc, hp, ?_, ?_⟩ <;>
          simp [cylinderIdentMap, i.isLt, j.isLt]
      · rw [isWrapPair_iff] at hw
        rcases hw with ⟨hi0, hjlast⟩ | ⟨hj0, hilast⟩
        · refine ⟨.inl (Fin.last (4 * n)), .inl j.castSucc, ?_, ?_, ?_⟩
          · simp [pathAdj_iff, hjlast]
          · simp [cylinderIdentMap, Fin.ext_iff, hi0]
          · simp [cylinderIdentMap, j.isLt]
        · refine ⟨.inl i.castSucc, .inl (Fin.last (4 * n)), ?_, ?_, ?_⟩
          · simp [pathAdj_iff, hilast]
          · simp [cylinderIdentMap, i.isLt]
          · simp [cylinderIdentMap, Fin.ext_iff, hj0]
    · rcases h with ⟨rfl, hr⟩
      refine ⟨.inl i.castSucc, .inr i.castSucc, ⟨rfl, hr⟩, ?_, ?_⟩ <;>
        simp [cylinderIdentMap, i.isLt]
    · rcases h with ⟨rfl, hr⟩
      refine ⟨.inr i.castSucc, .inl i.castSucc, ⟨rfl, hr⟩, ?_, ?_⟩ <;>
        simp [cylinderIdentMap, i.isLt]
    · rcases h with hp | hw
      · refine ⟨.inr i.castSucc, .inr j.castSucc, hp, ?_, ?_⟩ <;>
          simp [cylinderIdentMap, i.isLt, j.isLt]
      · rw [isWrapPair_iff] at hw
        rcases hw with ⟨hi0, hjlast⟩ | ⟨hj0, hilast⟩
        · refine ⟨.inr (Fin.last (4 * n)), .inr j.castSucc, ?_, ?_, ?_⟩
          · simp [pathAdj_iff, hjlast]
          · simp [cylinderIdentMap, Fin.ext_iff, hi0]
          · simp [cylinderIdentMap, j.isLt]
        · refine ⟨.inr i.castSucc, .inr (Fin.last (4 * n)), ?_, ?_, ?_⟩
          · simp [pathAdj_iff, hilast]
          · simp [cylinderIdentMap, i.isLt]
          · simp [cylinderIdentMap, Fin.ext_iff, hj0]
  · rintro ⟨x, y, hxy, rfl, rfl⟩
    rcases x with a | a <;> rcases y with b | b
    · have ha_lt := a.isLt; have hb_lt := b.isLt
      rw [linearOctQuadGraph_adj_inl_inl, pathAdj_iff] at hxy
      by_cases ha : a.val < 4 * n <;> by_cases hb : b.val < 4 * n <;>
        simp only [cylinderIdentMap, ha, hb, ↓reduceDIte]
      · exact Or.inl hxy
      · exact Or.inr (Or.inr ⟨rfl, by dsimp; omega⟩)
      · exact Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩)
      · omega
    · rcases hxy with ⟨rfl, hr⟩
      by_cases ha : a.val < 4 * n <;> simp only [cylinderIdentMap, ha, ↓reduceDIte]
      · exact ⟨rfl, hr⟩
      · exact ⟨rfl, Or.inl rfl⟩
    · rcases hxy with ⟨rfl, hr⟩
      by_cases ha : a.val < 4 * n <;> simp only [cylinderIdentMap, ha, ↓reduceDIte]
      · exact ⟨rfl, hr⟩
      · exact ⟨rfl, Or.inl rfl⟩
    · have ha_lt := a.isLt; have hb_lt := b.isLt
      rw [linearOctQuadGraph_adj_inr_inr, pathAdj_iff] at hxy
      by_cases ha : a.val < 4 * n <;> by_cases hb : b.val < 4 * n <;>
        simp only [cylinderIdentMap, ha, hb, ↓reduceDIte]
      · exact Or.inl hxy
      · exact Or.inr (Or.inr ⟨rfl, by dsimp; omega⟩)
      · exact Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩)
      · omega

private theorem open_le_mobius (n : ℕ) : openOctQuadSubgraph n ≤ mobiusOctQuadGraph n := by
  rintro (i | i) (j | j) h
  · exact h
  · exact Or.inl h
  · exact Or.inl h
  · exact h

private theorem open_le_cylinder (n : ℕ) : openOctQuadSubgraph n ≤ cylinderOctQuadGraph n := by
  rintro (i | i) (j | j) h
  · exact Or.inl h
  · exact h
  · exact h
  · exact Or.inl h

/-- Rail-swap involutive automorphism $\pi = (1, 1')\cdots(4n, (4n)')$ of `mobiusOctQuadGraph n`. -/
def mobiusRailSwapIso (n : ℕ) : mobiusOctQuadGraph n ≃g mobiusOctQuadGraph n where
  toEquiv := Equiv.sumComm (Fin (4 * n)) (Fin (4 * n))
  map_rel_iff' := by rintro (i | i) (j | j) <;> simp

/-- Action of `mobiusRailSwapIso` on top-rail vertices. -/
@[simp, grind =]
theorem mobiusRailSwapIso_apply_inl {n : ℕ} (i : Fin (4 * n)) :
    mobiusRailSwapIso n (.inl i) = .inr i := rfl

/-- Action of `mobiusRailSwapIso` on bottom-rail vertices. -/
@[simp, grind =]
theorem mobiusRailSwapIso_apply_inr {n : ℕ} (i : Fin (4 * n)) :
    mobiusRailSwapIso n (.inr i) = .inl i := rfl

/-- `mobiusRailSwapIso n` is an involution. -/
theorem mobiusRailSwapIso_involutive (n : ℕ) :
    Function.Involutive (mobiusRailSwapIso n) := by
  rintro (i | i) <;> rfl

/-- `mobiusRailSwapIso n` has no fixed vertices. -/
theorem mobiusRailSwapIso_ne_self {n : ℕ} (u : OctQuadVertex n) :
    mobiusRailSwapIso n u ≠ u := by
  rcases u with i | i <;> simp

/-- Rail-swap involutive automorphism $\pi = (1, 1')\cdots(4n, (4n)')$ of
`cylinderOctQuadGraph n`. -/
def cylinderRailSwapIso (n : ℕ) : cylinderOctQuadGraph n ≃g cylinderOctQuadGraph n where
  toEquiv := Equiv.sumComm (Fin (4 * n)) (Fin (4 * n))
  map_rel_iff' := by rintro (i | i) (j | j) <;> simp

/-- Action of `cylinderRailSwapIso` on top-rail vertices. -/
@[simp, grind =]
theorem cylinderRailSwapIso_apply_inl {n : ℕ} (i : Fin (4 * n)) :
    cylinderRailSwapIso n (.inl i) = .inr i := rfl

/-- Action of `cylinderRailSwapIso` on bottom-rail vertices. -/
@[simp, grind =]
theorem cylinderRailSwapIso_apply_inr {n : ℕ} (i : Fin (4 * n)) :
    cylinderRailSwapIso n (.inr i) = .inl i := rfl

/-- `cylinderRailSwapIso n` is an involution. -/
theorem cylinderRailSwapIso_involutive (n : ℕ) :
    Function.Involutive (cylinderRailSwapIso n) := by
  rintro (i | i) <;> rfl

/-- `cylinderRailSwapIso n` has no fixed vertices. -/
theorem cylinderRailSwapIso_ne_self {n : ℕ} (u : OctQuadVertex n) :
    cylinderRailSwapIso n u ≠ u := by
  rcases u with i | i <;> simp

private theorem degree_cycleGraph_four_mul {n : ℕ} (hn : 1 ≤ n) (i : Fin (4 * n)) :
    (SimpleGraph.cycleGraph (4 * n)).degree i = 2 := by
  have hm : 4 * n - 3 + 3 = 4 * n := by omega
  let e : Fin (4 * n - 3 + 3) ≃ Fin (4 * n) := finCongr hm
  let iso : SimpleGraph.cycleGraph (4 * n - 3 + 3) ≃g SimpleGraph.cycleGraph (4 * n) :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        rw [SimpleGraph.cycleGraph_adj', SimpleGraph.cycleGraph_adj']
        have hsub : ∀ x y : Fin (4 * n - 3 + 3), (e x - e y).val = (x - y).val := by
          intro x y
          by_cases hle : y.val ≤ x.val
          · have hle' : (e y).val ≤ (e x).val := hle
            rw [Fin.sub_val_of_le hle, Fin.sub_val_of_le hle']
            rfl
          · have hlt : x.val < y.val := lt_of_not_ge hle
            have hlt' : (e x).val < (e y).val := hlt
            rw [Fin.coe_sub_iff_lt.mpr hlt, Fin.coe_sub_iff_lt.mpr hlt']
            have hx : (e x).val = x.val := rfl
            have hy : (e y).val = y.val := rfl
            omega
        rw [hsub a b, hsub b a] }
  have hdeg := iso.degree_eq (e.symm i)
  have he : iso (e.symm i) = i := e.apply_symm_apply i
  rw [he, SimpleGraph.cycleGraph_degree_three_le] at hdeg
  exact hdeg

private theorem card_filter_eq_and_isRungIdx {m : ℕ} (i : Fin m) :
    (Finset.univ.filter (fun j : Fin m ↦ i = j ∧ isRungIdx i)).card =
      if isRungIdx i then 1 else 0 := by
  split_ifs with hr
  · have hset : Finset.univ.filter (fun j : Fin m ↦ i = j ∧ isRungIdx i) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, hr⟩⟩
    rw [hset, Finset.card_singleton]
  · have hset : Finset.univ.filter (fun j : Fin m ↦ i = j ∧ isRungIdx i) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h ↦ hr h.2
    rw [hset, Finset.card_empty]

private theorem card_filter_pathAdj {n : ℕ} (hn : 1 ≤ n) (i : Fin (4 * n)) :
    (Finset.univ.filter (fun j : Fin (4 * n) ↦ pathAdj i j)).card =
      if i.val = 0 ∨ i.val + 1 = 4 * n then 1 else 2 := by
  have hi := i.isLt
  split_ifs with hend
  · rcases hend with h0 | hlast
    · have hset : Finset.univ.filter (fun j : Fin (4 * n) ↦ pathAdj i j) =
          {⟨1, by omega⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathAdj_iff,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset, Finset.card_singleton]
    · have hset : Finset.univ.filter (fun j : Fin (4 * n) ↦ pathAdj i j) =
          {⟨4 * n - 2, by omega⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathAdj_iff,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset, Finset.card_singleton]
  · let j₁ : Fin (4 * n) := ⟨i.val - 1, by omega⟩
    let j₂ : Fin (4 * n) := ⟨i.val + 1, by omega⟩
    have hne : j₁ ≠ j₂ := fun h ↦ by
      have hv : j₁.val = j₂.val := congrArg Fin.val h
      change i.val - 1 = i.val + 1 at hv
      omega
    have hset : Finset.univ.filter (fun j : Fin (4 * n) ↦ pathAdj i j) = {j₁, j₂} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathAdj_iff,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, j₁, j₂]
      omega
    rw [hset, Finset.card_pair hne]

private theorem card_filter_isWrapPair {n : ℕ} (hn : 1 ≤ n) (i : Fin (4 * n)) :
    (Finset.univ.filter (fun j : Fin (4 * n) ↦ isWrapPair i j)).card =
      if i.val = 0 ∨ i.val + 1 = 4 * n then 1 else 0 := by
  have hi := i.isLt
  split_ifs with hend
  · rcases hend with h0 | hlast
    · have hset : Finset.univ.filter (fun j : Fin (4 * n) ↦ isWrapPair i j) =
          {⟨4 * n - 1, by omega⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isWrapPair_iff,
          Finset.mem_singleton, Fin.ext_iff]
        have hj := j.isLt; omega
      rw [hset, Finset.card_singleton]
    · have hset : Finset.univ.filter (fun j : Fin (4 * n) ↦ isWrapPair i j) =
          {⟨0, by omega⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isWrapPair_iff,
          Finset.mem_singleton, Fin.ext_iff]
        have hj := j.isLt; omega
      rw [hset, Finset.card_singleton]
  · have hset : Finset.univ.filter (fun j : Fin (4 * n) ↦ isWrapPair i j) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isWrapPair_iff,
        Finset.notMem_empty, iff_false]
      omega
    rw [hset, Finset.card_empty]

private theorem card_filter_mobiusCross {n : ℕ} (hn : 1 ≤ n) (i : Fin (4 * n)) :
    (Finset.univ.filter (fun j : Fin (4 * n) ↦ (i = j ∧ isRungIdx i) ∨ isWrapPair i j)).card =
      (if isRungIdx i then 1 else 0) + (if i.val = 0 ∨ i.val + 1 = 4 * n then 1 else 0) := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun j : Fin (4 * n) ↦ i = j ∧ isRungIdx i))
      (Finset.univ.filter (fun j : Fin (4 * n) ↦ isWrapPair i j)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    exact isWrapPair_irrefl i (hj1.1 ▸ hj2)
  have hunion : Finset.univ.filter
        (fun j : Fin (4 * n) ↦ (i = j ∧ isRungIdx i) ∨ isWrapPair i j) =
      Finset.univ.filter (fun j : Fin (4 * n) ↦ i = j ∧ isRungIdx i) ∪
      Finset.univ.filter (fun j : Fin (4 * n) ↦ isWrapPair i j) := by
    ext j; simp [Finset.mem_filter]
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_filter_eq_and_isRungIdx,
    card_filter_isWrapPair hn]

private theorem sum_sum_degree_split {m : ℕ} (G : SimpleGraph (Fin m ⊕ Fin m))
    [DecidableRel G.Adj] (u : Fin m ⊕ Fin m) :
    G.degree u =
      (Finset.univ.filter (fun j : Fin m ↦ G.Adj u (.inl j))).card +
      (Finset.univ.filter (fun j : Fin m ↦ G.Adj u (.inr j))).card := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  simp only [Finset.card_filter, Fintype.sum_sum_type]

/-- Degree of top-rail vertex `.inl i` in `mobiusOctQuadGraph n` for `1 ≤ n`: `3` at rung indices
and `2` otherwise. -/
theorem degree_mobiusOctQuadGraph_inl {n : ℕ} (hn : 1 ≤ n) (i : Fin (4 * n)) :
    (mobiusOctQuadGraph n).degree (.inl i) = if isRungIdx i then 3 else 2 := by
  rw [sum_sum_degree_split]
  simp only [mobiusOctQuadGraph_adj_inl_inl, mobiusOctQuadGraph_adj_inl_inr]
  rw [card_filter_pathAdj hn i, card_filter_mobiusCross hn i]
  split_ifs <;> omega

/-- Degree of bottom-rail vertex `.inr i` in `mobiusOctQuadGraph n` for `1 ≤ n`: `3` at rung
indices and `2` otherwise. -/
theorem degree_mobiusOctQuadGraph_inr {n : ℕ} (hn : 1 ≤ n) (i : Fin (4 * n)) :
    (mobiusOctQuadGraph n).degree (.inr i) = if isRungIdx i then 3 else 2 := by
  have h := (mobiusRailSwapIso n).degree_eq (.inl i)
  rw [mobiusRailSwapIso_apply_inl] at h
  exact h.trans (degree_mobiusOctQuadGraph_inl hn i)

/-- Degree of top-rail vertex `.inl i` in `cylinderOctQuadGraph n` for `1 ≤ n`: `3` at rung
indices and `2` otherwise. -/
theorem degree_cylinderOctQuadGraph_inl {n : ℕ} (hn : 1 ≤ n) (i : Fin (4 * n)) :
    (cylinderOctQuadGraph n).degree (.inl i) = if isRungIdx i then 3 else 2 := by
  rw [sum_sum_degree_split]
  simp only [cylinderOctQuadGraph_adj_inl_inl, cylinderOctQuadGraph_adj_inl_inr]
  have hcyc : (Finset.univ.filter (fun j : Fin (4 * n) ↦ pathAdj i j ∨ isWrapPair i j)).card =
      (SimpleGraph.cycleGraph (4 * n)).degree i := by
    rw [← (SimpleGraph.cycleGraph (4 * n)).card_neighborFinset_eq_degree,
      (SimpleGraph.cycleGraph (4 * n)).neighborFinset_eq_filter]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact pathAdj_or_isWrapPair_iff_cycleGraph_adj hn i j
  rw [hcyc, degree_cycleGraph_four_mul hn i, card_filter_eq_and_isRungIdx]
  split_ifs <;> omega

/-- Degree of bottom-rail vertex `.inr i` in `cylinderOctQuadGraph n` for `1 ≤ n`: `3` at rung
indices and `2` otherwise. -/
theorem degree_cylinderOctQuadGraph_inr {n : ℕ} (hn : 1 ≤ n) (i : Fin (4 * n)) :
    (cylinderOctQuadGraph n).degree (.inr i) = if isRungIdx i then 3 else 2 := by
  have h := (cylinderRailSwapIso n).degree_eq (.inl i)
  rw [cylinderRailSwapIso_apply_inl] at h
  exact h.trans (degree_cylinderOctQuadGraph_inl hn i)

private theorem sum_degree_rail_eq_ten_mul :
    ∀ k : ℕ, (∑ i : Fin (4 * k), if isRungIdx i then (3 : ℕ) else 2) = 10 * k
  | 0 => by simp
  | k + 1 => by
    have heq : 4 * k + 4 = 4 * (k + 1) := by ring
    let e : Fin (4 * k + 4) ≃ Fin (4 * (k + 1)) := finCongr heq
    have hcongr : (∑ i : Fin (4 * k + 4), if isRungIdx i then (3 : ℕ) else 2) =
        ∑ i : Fin (4 * (k + 1)), if isRungIdx i then (3 : ℕ) else 2 :=
      Fintype.sum_equiv e (fun i ↦ if isRungIdx i then (3 : ℕ) else 2)
        (fun i ↦ if isRungIdx i then (3 : ℕ) else 2) (fun x ↦ by simp [e, isRungIdx_iff])
    rw [← hcongr, Fin.sum_univ_add]
    have hleft : (∑ i : Fin (4 * k), if isRungIdx (Fin.castAdd 4 i) then 3 else 2) =
        ∑ i : Fin (4 * k), if isRungIdx i then 3 else 2 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [isRungIdx_iff]
    have hright : (∑ i : Fin 4, if isRungIdx (Fin.natAdd (4 * k) i) then 3 else 2) = 10 := by
      have hmod : ∀ i : Fin 4, (4 * k + i.val) % 4 = i.val % 4 := fun i ↦ by omega
      simp only [isRungIdx_iff, Fin.val_natAdd, hmod]
      decide
    rw [hleft, sum_degree_rail_eq_ten_mul k, hright]
    ring

/-- The Möbius octagonal-quadrilateral network $Q_n(8,4)$ has `10 * n` edges for `1 ≤ n`. -/
theorem card_edgeFinset_mobiusOctQuadGraph {n : ℕ} (hn : 1 ≤ n) :
    (mobiusOctQuadGraph n).edgeFinset.card = 10 * n := by
  have h2 := (mobiusOctQuadGraph n).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at h2
  simp_rw [degree_mobiusOctQuadGraph_inl hn, degree_mobiusOctQuadGraph_inr hn,
    sum_degree_rail_eq_ten_mul n] at h2
  omega

/-- The cylinder octagonal-quadrilateral network $Q'_n(8,4)$ has `10 * n` edges for `1 ≤ n`. -/
theorem card_edgeFinset_cylinderOctQuadGraph {n : ℕ} (hn : 1 ≤ n) :
    (cylinderOctQuadGraph n).edgeFinset.card = 10 * n := by
  have h2 := (cylinderOctQuadGraph n).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at h2
  simp_rw [degree_cylinderOctQuadGraph_inl hn, degree_cylinderOctQuadGraph_inr hn,
    sum_degree_rail_eq_ten_mul n] at h2
  omega

private theorem card_filter_pathAdj_succ {n : ℕ} (hn : 1 ≤ n) (i : Fin (4 * n + 1)) :
    (Finset.univ.filter (fun j : Fin (4 * n + 1) ↦ pathAdj i j)).card =
      if i.val = 0 ∨ i.val = 4 * n then 1 else 2 := by
  have hi := i.isLt
  split_ifs with hend
  · rcases hend with h0 | hlast
    · have hset : Finset.univ.filter (fun j : Fin (4 * n + 1) ↦ pathAdj i j) =
          {⟨1, by omega⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathAdj_iff,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset, Finset.card_singleton]
    · have hset : Finset.univ.filter (fun j : Fin (4 * n + 1) ↦ pathAdj i j) =
          {⟨4 * n - 1, by omega⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathAdj_iff,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset, Finset.card_singleton]
  · let j₁ : Fin (4 * n + 1) := ⟨i.val - 1, by omega⟩
    let j₂ : Fin (4 * n + 1) := ⟨i.val + 1, by omega⟩
    have hne : j₁ ≠ j₂ := fun h ↦ by
      have hv : j₁.val = j₂.val := congrArg Fin.val h
      change i.val - 1 = i.val + 1 at hv
      omega
    have hset : Finset.univ.filter (fun j : Fin (4 * n + 1) ↦ pathAdj i j) = {j₁, j₂} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathAdj_iff,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, j₁, j₂]
      omega
    rw [hset, Finset.card_pair hne]

private theorem degree_linearOctQuadGraph_inl {n : ℕ} (hn : 1 ≤ n) (i : Fin (4 * n + 1)) :
    (linearOctQuadGraph n).degree (.inl i) =
      (if i.val = 0 ∨ i.val = 4 * n then 1 else 2) + (if isRungIdx i then 1 else 0) := by
  rw [sum_sum_degree_split]
  simp only [linearOctQuadGraph_adj_inl_inl, linearOctQuadGraph_adj_inl_inr]
  rw [card_filter_pathAdj_succ hn i, card_filter_eq_and_isRungIdx]

private theorem degree_linearOctQuadGraph_inr {n : ℕ} (hn : 1 ≤ n) (i : Fin (4 * n + 1)) :
    (linearOctQuadGraph n).degree (.inr i) =
      (if i.val = 0 ∨ i.val = 4 * n then 1 else 2) + (if isRungIdx i then 1 else 0) := by
  let swapIso : linearOctQuadGraph n ≃g linearOctQuadGraph n :=
    { toEquiv := Equiv.sumComm (Fin (4 * n + 1)) (Fin (4 * n + 1))
      map_rel_iff' := by rintro (a | a) (b | b) <;> simp }
  have h := swapIso.degree_eq (.inl i)
  have happly : swapIso (.inl i) = .inr i := rfl
  rw [happly] at h
  exact h.trans (degree_linearOctQuadGraph_inl hn i)

/-- The linear octagonal-quadrilateral network $L_n^{8,4}$ has `10 * n + 1` edges. -/
theorem card_edgeFinset_linearOctQuadGraph (n : ℕ) :
    (linearOctQuadGraph n).edgeFinset.card = 10 * n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · have h2 := (linearOctQuadGraph n).sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_sum_type] at h2
    simp_rw [degree_linearOctQuadGraph_inl hn, degree_linearOctQuadGraph_inr hn] at h2
    have hsplit : (∑ i : Fin (4 * n + 1),
        ((if i.val = 0 ∨ i.val = 4 * n then 1 else 2) + (if isRungIdx i then 1 else 0))) =
        10 * n + 1 := by
      rw [Fin.sum_univ_castSucc]
      have hlast : ((if (Fin.last (4 * n)).val = 0 ∨ (Fin.last (4 * n)).val = 4 * n
          then 1 else 2) + (if isRungIdx (Fin.last (4 * n)) then 1 else 0)) = 2 := by
        simp [isRungIdx_iff]
      rw [hlast]
      have hcast : ∀ j : Fin (4 * n),
          ((if (j.castSucc).val = 0 ∨ (j.castSucc).val = 4 * n then 1 else 2) +
            (if isRungIdx j.castSucc then 1 else 0)) +
          (if j.val = 0 then 1 else 0) =
          if isRungIdx j then 3 else 2 := by
        intro j
        have hj := j.isLt
        simp only [Fin.val_castSucc, isRungIdx_iff]
        split_ifs <;> omega
      have h0 : (∑ j : Fin (4 * n), if j.val = 0 then (1 : ℕ) else 0) = 1 := by
        rw [← Finset.card_filter]
        have hset : Finset.univ.filter (fun j : Fin (4 * n) ↦ j.val = 0) =
            {⟨0, by omega⟩} := by
          ext j; simp [Fin.ext_iff]
        rw [hset, Finset.card_singleton]
      have hsum_j : (∑ j : Fin (4 * n),
          ((if (j.castSucc).val = 0 ∨ (j.castSucc).val = 4 * n then 1 else 2) +
            (if isRungIdx j.castSucc then 1 else 0))) + 1 = 10 * n := by
        calc (∑ j : Fin (4 * n),
              ((if (j.castSucc).val = 0 ∨ (j.castSucc).val = 4 * n then 1 else 2) +
                (if isRungIdx j.castSucc then 1 else 0))) + 1
          _ = (∑ j : Fin (4 * n),
              ((if (j.castSucc).val = 0 ∨ (j.castSucc).val = 4 * n then 1 else 2) +
                (if isRungIdx j.castSucc then 1 else 0))) +
              ∑ j : Fin (4 * n), if j.val = 0 then 1 else 0 := by rw [h0]
          _ = ∑ j : Fin (4 * n),
              (((if (j.castSucc).val = 0 ∨ (j.castSucc).val = 4 * n then 1 else 2) +
                (if isRungIdx j.castSucc then 1 else 0)) +
                (if j.val = 0 then 1 else 0)) := (Finset.sum_add_distrib).symm
          _ = ∑ j : Fin (4 * n), if isRungIdx j then 3 else 2 :=
              Finset.sum_congr rfl fun j _ ↦ hcast j
          _ = 10 * n := sum_degree_rail_eq_ten_mul n
      omega
    rw [hsplit] at h2
    omega

private theorem reachable_linear_inl_zero (n : ℕ) :
    ∀ k : ℕ, (hk : k < 4 * n + 1) →
      (linearOctQuadGraph n).Reachable (.inl ⟨0, by omega⟩) (.inl ⟨k, hk⟩)
  | 0, _ => SimpleGraph.Reachable.rfl
  | k + 1, hk => by
    have hk' : k < 4 * n + 1 := Nat.lt_of_succ_lt hk
    refine (reachable_linear_inl_zero n k hk').trans (SimpleGraph.Adj.reachable ?_)
    rw [linearOctQuadGraph_adj_inl_inl, pathAdj_iff]
    exact Or.inl rfl

private theorem reachable_linear_inr_zero (n : ℕ) :
    ∀ k : ℕ, (hk : k < 4 * n + 1) →
      (linearOctQuadGraph n).Reachable (.inr ⟨0, by omega⟩) (.inr ⟨k, hk⟩)
  | 0, _ => SimpleGraph.Reachable.rfl
  | k + 1, hk => by
    have hk' : k < 4 * n + 1 := Nat.lt_of_succ_lt hk
    refine (reachable_linear_inr_zero n k hk').trans (SimpleGraph.Adj.reachable ?_)
    rw [linearOctQuadGraph_adj_inr_inr, pathAdj_iff]
    exact Or.inl rfl

/-- The linear octagonal-quadrilateral network $L_n^{8,4}$ is connected. -/
theorem connected_linearOctQuadGraph (n : ℕ) :
    (linearOctQuadGraph n).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let z0 : Fin (4 * n + 1) := ⟨0, by omega⟩
  refine ⟨.inl z0, ?_⟩
  rintro (i | i)
  · exact reachable_linear_inl_zero n i.val i.isLt
  · have hrung : (linearOctQuadGraph n).Adj (.inl z0) (.inr z0) := by
      rw [linearOctQuadGraph_adj_inl_inr]
      exact ⟨rfl, Or.inl rfl⟩
    exact hrung.reachable.trans (reachable_linear_inr_zero n i.val i.isLt)

private theorem reachable_open_inl_zero {n : ℕ} (hn : 1 ≤ n) :
    ∀ k : ℕ, (hk : k < 4 * n) →
      (openOctQuadSubgraph n).Reachable (.inl ⟨0, by omega⟩) (.inl ⟨k, hk⟩)
  | 0, _ => SimpleGraph.Reachable.rfl
  | k + 1, hk => by
    have hk' : k < 4 * n := Nat.lt_of_succ_lt hk
    refine (reachable_open_inl_zero hn k hk').trans (SimpleGraph.Adj.reachable ?_)
    change pathAdj ⟨k, hk'⟩ ⟨k + 1, hk⟩
    exact Or.inl rfl

private theorem reachable_open_inr_zero {n : ℕ} (hn : 1 ≤ n) :
    ∀ k : ℕ, (hk : k < 4 * n) →
      (openOctQuadSubgraph n).Reachable (.inr ⟨0, by omega⟩) (.inr ⟨k, hk⟩)
  | 0, _ => SimpleGraph.Reachable.rfl
  | k + 1, hk => by
    have hk' : k < 4 * n := Nat.lt_of_succ_lt hk
    refine (reachable_open_inr_zero hn k hk').trans (SimpleGraph.Adj.reachable ?_)
    change pathAdj ⟨k, hk'⟩ ⟨k + 1, hk⟩
    exact Or.inl rfl

private theorem connected_openOctQuadSubgraph {n : ℕ} (hn : 1 ≤ n) :
    (openOctQuadSubgraph n).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let z0 : Fin (4 * n) := ⟨0, by omega⟩
  refine ⟨.inl z0, ?_⟩
  rintro (i | i)
  · exact reachable_open_inl_zero hn i.val i.isLt
  · have hrung : (openOctQuadSubgraph n).Adj (.inl z0) (.inr z0) := ⟨rfl, Or.inl rfl⟩
    exact hrung.reachable.trans (reachable_open_inr_zero hn i.val i.isLt)

/-- The Möbius octagonal-quadrilateral network $Q_n(8,4)$ is connected for `1 ≤ n`. -/
theorem connected_mobiusOctQuadGraph {n : ℕ} (hn : 1 ≤ n) :
    (mobiusOctQuadGraph n).Connected :=
  (connected_openOctQuadSubgraph hn).mono (open_le_mobius n)

/-- The cylinder octagonal-quadrilateral network $Q'_n(8,4)$ is connected for `1 ≤ n`. -/
theorem connected_cylinderOctQuadGraph {n : ℕ} (hn : 1 ≤ n) :
    (cylinderOctQuadGraph n).Connected :=
  (connected_openOctQuadSubgraph hn).mono (open_le_cylinder n)

/-! ### 4. Laplacian Block Submatrices ($L_{V_1 V_1}, L_{V_1 V_2}, L_A, L_S, L'_A, L'_S$) -/

/-- Upper-left $4n \times 4n$ block $L_{V_1 V_1}$ of the Laplacian matrix of
`mobiusOctQuadGraph n`. -/
def mobiusLapV11 (n : ℕ) : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ :=
  ((mobiusOctQuadGraph n).lapMatrix ℝ).submatrix Sum.inl Sum.inl

/-- Definitional expansion of `mobiusLapV11`. -/
theorem mobiusLapV11_def (n : ℕ) :
    mobiusLapV11 n = ((mobiusOctQuadGraph n).lapMatrix ℝ).submatrix Sum.inl Sum.inl := rfl

/-- Entrywise evaluation of `mobiusLapV11`. -/
@[simp, grind =]
theorem mobiusLapV11_apply (n : ℕ) (i j : Fin (4 * n)) :
    mobiusLapV11 n i j = (mobiusOctQuadGraph n).lapMatrix ℝ (.inl i) (.inl j) := rfl

/-- Upper-right $4n \times 4n$ block $L_{V_1 V_2}$ of the Laplacian matrix of
`mobiusOctQuadGraph n`. -/
def mobiusLapV12 (n : ℕ) : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ :=
  ((mobiusOctQuadGraph n).lapMatrix ℝ).submatrix Sum.inl Sum.inr

/-- Definitional expansion of `mobiusLapV12`. -/
theorem mobiusLapV12_def (n : ℕ) :
    mobiusLapV12 n = ((mobiusOctQuadGraph n).lapMatrix ℝ).submatrix Sum.inl Sum.inr := rfl

/-- Entrywise evaluation of `mobiusLapV12`. -/
@[simp, grind =]
theorem mobiusLapV12_apply (n : ℕ) (i j : Fin (4 * n)) :
    mobiusLapV12 n i j = (mobiusOctQuadGraph n).lapMatrix ℝ (.inl i) (.inr j) := rfl

/-- Symmetric block sum $L_A = L_{V_1 V_1} + L_{V_1 V_2}$ for `mobiusOctQuadGraph n`. -/
def mobiusLapA (n : ℕ) : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ :=
  mobiusLapV11 n + mobiusLapV12 n

/-- Definitional expansion of `mobiusLapA`. -/
theorem mobiusLapA_def (n : ℕ) :
    mobiusLapA n = mobiusLapV11 n + mobiusLapV12 n := rfl

/-- Entrywise evaluation of `mobiusLapA`. -/
@[simp, grind =]
theorem mobiusLapA_apply (n : ℕ) (i j : Fin (4 * n)) :
    mobiusLapA n i j = mobiusLapV11 n i j + mobiusLapV12 n i j := rfl

/-- Skew-symmetric-orbit block difference $L_S = L_{V_1 V_1} - L_{V_1 V_2}$ for
`mobiusOctQuadGraph n`. -/
def mobiusLapS (n : ℕ) : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ :=
  mobiusLapV11 n - mobiusLapV12 n

/-- Definitional expansion of `mobiusLapS`. -/
theorem mobiusLapS_def (n : ℕ) :
    mobiusLapS n = mobiusLapV11 n - mobiusLapV12 n := rfl

/-- Upper-left $4n \times 4n$ block $L'_{V_1 V_1}$ of the Laplacian matrix of
`cylinderOctQuadGraph n`. -/
def cylinderLapV11 (n : ℕ) : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ :=
  ((cylinderOctQuadGraph n).lapMatrix ℝ).submatrix Sum.inl Sum.inl

/-- Definitional expansion of `cylinderLapV11`. -/
theorem cylinderLapV11_def (n : ℕ) :
    cylinderLapV11 n = ((cylinderOctQuadGraph n).lapMatrix ℝ).submatrix Sum.inl Sum.inl := rfl

/-- Entrywise evaluation of `cylinderLapV11`. -/
@[simp, grind =]
theorem cylinderLapV11_apply (n : ℕ) (i j : Fin (4 * n)) :
    cylinderLapV11 n i j = (cylinderOctQuadGraph n).lapMatrix ℝ (.inl i) (.inl j) := rfl

/-- Upper-right $4n \times 4n$ block $L'_{V_1 V_2}$ of the Laplacian matrix of
`cylinderOctQuadGraph n`. -/
def cylinderLapV12 (n : ℕ) : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ :=
  ((cylinderOctQuadGraph n).lapMatrix ℝ).submatrix Sum.inl Sum.inr

/-- Definitional expansion of `cylinderLapV12`. -/
theorem cylinderLapV12_def (n : ℕ) :
    cylinderLapV12 n = ((cylinderOctQuadGraph n).lapMatrix ℝ).submatrix Sum.inl Sum.inr := rfl

/-- Entrywise evaluation of `cylinderLapV12`. -/
@[simp, grind =]
theorem cylinderLapV12_apply (n : ℕ) (i j : Fin (4 * n)) :
    cylinderLapV12 n i j = (cylinderOctQuadGraph n).lapMatrix ℝ (.inl i) (.inr j) := rfl

/-- Symmetric block sum $L'_A = L'_{V_1 V_1} + L'_{V_1 V_2}$ for `cylinderOctQuadGraph n`. -/
def cylinderLapA (n : ℕ) : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ :=
  cylinderLapV11 n + cylinderLapV12 n

/-- Definitional expansion of `cylinderLapA`. -/
theorem cylinderLapA_def (n : ℕ) :
    cylinderLapA n = cylinderLapV11 n + cylinderLapV12 n := rfl

/-- Entrywise evaluation of `cylinderLapA`. -/
@[simp, grind =]
theorem cylinderLapA_apply (n : ℕ) (i j : Fin (4 * n)) :
    cylinderLapA n i j = cylinderLapV11 n i j + cylinderLapV12 n i j := rfl

/-- Skew-symmetric-orbit block difference $L'_S = L'_{V_1 V_1} - L'_{V_1 V_2}$ for
`cylinderOctQuadGraph n`. -/
def cylinderLapS (n : ℕ) : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ :=
  cylinderLapV11 n - cylinderLapV12 n

/-- Definitional expansion of `cylinderLapS`. -/
theorem cylinderLapS_def (n : ℕ) :
    cylinderLapS n = cylinderLapV11 n - cylinderLapV12 n := rfl

private theorem lapMatrix_apply_iso_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G ≃g G) (u v : V) :
    G.lapMatrix ℝ (σ u) (σ v) = G.lapMatrix ℝ u v := by
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, σ.injective.eq_iff, σ.map_rel_iff]
  by_cases huv : u = v
  · subst huv; simp [σ.degree_eq]
  · simp [huv]

/-- Block decomposition of the Laplacian matrix of `mobiusOctQuadGraph n` into its $4n \times 4n$
blocks `mobiusLapV11 n` and `mobiusLapV12 n`. -/
theorem lapMatrix_mobiusOctQuadGraph (n : ℕ) :
    (mobiusOctQuadGraph n).lapMatrix ℝ =
      Matrix.fromBlocks (mobiusLapV11 n) (mobiusLapV12 n) (mobiusLapV12 n) (mobiusLapV11 n) := by
  ext (i | i) (j | j)
  · rfl
  · rfl
  · have h := lapMatrix_apply_iso_eq (mobiusOctQuadGraph n) (mobiusRailSwapIso n) (.inl i) (.inr j)
    simpa using h
  · have h := lapMatrix_apply_iso_eq (mobiusOctQuadGraph n) (mobiusRailSwapIso n) (.inl i) (.inl j)
    simpa using h

/-- Block decomposition of the Laplacian matrix of `cylinderOctQuadGraph n` into its $4n \times 4n$
blocks `cylinderLapV11 n` and `cylinderLapV12 n`. -/
theorem lapMatrix_cylinderOctQuadGraph (n : ℕ) :
    (cylinderOctQuadGraph n).lapMatrix ℝ =
      Matrix.fromBlocks (cylinderLapV11 n) (cylinderLapV12 n)
        (cylinderLapV12 n) (cylinderLapV11 n) := by
  ext (i | i) (j | j)
  · rfl
  · rfl
  · have h := lapMatrix_apply_iso_eq (cylinderOctQuadGraph n)
      (cylinderRailSwapIso n) (.inl i) (.inr j)
    simpa using h
  · have h := lapMatrix_apply_iso_eq (cylinderOctQuadGraph n)
      (cylinderRailSwapIso n) (.inl i) (.inl j)
    simpa using h

/-- For `1 ≤ n`, the symmetric block sum `mobiusLapA n` equals the Laplacian matrix of
`SimpleGraph.cycleGraph (4 * n)`. -/
theorem mobiusLapA_eq_lapMatrix_cycleGraph {n : ℕ} (hn : 1 ≤ n) :
    mobiusLapA n = (SimpleGraph.cycleGraph (4 * n)).lapMatrix ℝ := by
  ext i j
  simp only [mobiusLapA_def, Matrix.add_apply, mobiusLapV11_apply, mobiusLapV12_apply,
    SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, zero_sub,
    mobiusOctQuadGraph_adj_inl_inl, mobiusOctQuadGraph_adj_inl_inr]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, pathAdj_irrefl, degree_mobiusOctQuadGraph_inl hn i,
      degree_cycleGraph_four_mul hn i, isWrapPair_irrefl, or_false, true_and,
      (SimpleGraph.cycleGraph (4 * n)).loopless.irrefl]
    split_ifs <;> norm_num
  · simp only [hij, ↓reduceIte, false_and, false_or, ← pathAdj_or_isWrapPair_iff_cycleGraph_adj hn]
    by_cases hp : pathAdj i j
    · have hnw : ¬ isWrapPair i j := not_pathAdj_and_isWrapPair hp
      simp only [hp, hnw, true_or, ↓reduceIte]; norm_num
    · by_cases hw : isWrapPair i j
      · simp only [hp, hw, false_or, ↓reduceIte]; norm_num
      · simp only [hp, hw, or_self, ↓reduceIte]; norm_num

/-- For `1 ≤ n`, the symmetric block sum `cylinderLapA n` equals the Laplacian matrix of
`SimpleGraph.cycleGraph (4 * n)`. -/
theorem cylinderLapA_eq_lapMatrix_cycleGraph {n : ℕ} (hn : 1 ≤ n) :
    cylinderLapA n = (SimpleGraph.cycleGraph (4 * n)).lapMatrix ℝ := by
  ext i j
  simp only [cylinderLapA_def, Matrix.add_apply, cylinderLapV11_apply, cylinderLapV12_apply,
    SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, zero_sub,
    cylinderOctQuadGraph_adj_inl_inl, cylinderOctQuadGraph_adj_inl_inr]
  by_cases hij : i = j
  · subst hij
    have hncyc : ¬ (pathAdj i i ∨ isWrapPair i i) :=
      fun h ↦ h.elim (pathAdj_irrefl i) (isWrapPair_irrefl i)
    simp only [↓reduceIte, hncyc, degree_cylinderOctQuadGraph_inl hn i,
      degree_cycleGraph_four_mul hn i, true_and,
      (SimpleGraph.cycleGraph (4 * n)).loopless.irrefl]
    split_ifs <;> norm_num
  · simp only [hij, ↓reduceIte, false_and, neg_zero, add_zero,
      pathAdj_or_isWrapPair_iff_cycleGraph_adj hn]

/-- Entrywise characterization of the Möbius block difference $L_S$ for `1 ≤ n`. -/
theorem mobiusLapS_apply {n : ℕ} (hn : 1 ≤ n) (i j : Fin (4 * n)) :
    mobiusLapS n i j =
      if i = j then (if isRungIdx i then 4 else 2)
      else (if pathAdj i j then -1 else if isWrapPair i j then 1 else 0) := by
  simp only [mobiusLapS_def, Matrix.sub_apply, mobiusLapV11_apply, mobiusLapV12_apply,
    SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, zero_sub,
    mobiusOctQuadGraph_adj_inl_inl, mobiusOctQuadGraph_adj_inl_inr]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, pathAdj_irrefl, degree_mobiusOctQuadGraph_inl hn i,
      isWrapPair_irrefl, or_false, true_and]
    split_ifs <;> norm_num
  · simp only [hij, ↓reduceIte, false_and, false_or]
    split_ifs with hp hw
    · exact absurd hw (not_pathAdj_and_isWrapPair hp)
    · norm_num
    · norm_num
    · norm_num

/-- Entrywise characterization of the cylinder block difference $L'_S$ for `1 ≤ n`. -/
theorem cylinderLapS_apply {n : ℕ} (hn : 1 ≤ n) (i j : Fin (4 * n)) :
    cylinderLapS n i j =
      if i = j then (if isRungIdx i then 4 else 2)
      else (if pathAdj i j then -1 else if isWrapPair i j then -1 else 0) := by
  simp only [cylinderLapS_def, Matrix.sub_apply, cylinderLapV11_apply, cylinderLapV12_apply,
    SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, zero_sub,
    cylinderOctQuadGraph_adj_inl_inl, cylinderOctQuadGraph_adj_inl_inr]
  by_cases hij : i = j
  · subst hij
    have hncyc : ¬ (pathAdj i i ∨ isWrapPair i i) :=
      fun h ↦ h.elim (pathAdj_irrefl i) (isWrapPair_irrefl i)
    simp only [↓reduceIte, hncyc, degree_cylinderOctQuadGraph_inl hn i, true_and]
    split_ifs <;> norm_num
  · simp only [hij, ↓reduceIte, false_and, neg_zero, sub_zero]
    by_cases hp : pathAdj i j
    · simp only [hp, true_or, ↓reduceIte]; norm_num
    · by_cases hw : isWrapPair i j
      · simp only [hp, hw, false_or, ↓reduceIte]; norm_num
      · simp only [hp, hw, or_self, ↓reduceIte]; norm_num

end Papers.arxiv_2205_00866

end
