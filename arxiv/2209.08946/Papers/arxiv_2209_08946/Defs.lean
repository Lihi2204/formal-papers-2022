module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, "On the Wiener Index of
   Orientations of Graphs", arXiv:2209.08946, https://arxiv.org/abs/2209.08946v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MixedGraph.PartialOrientation
public import PaperLib.Computability.Complexity.HamiltonianPath.Reduction

/-!
# Definitions and Constructions for `arXiv:2209.08946`

Core definitions, carriers, and partial-orientation background lemmas for Peter Dankelmann,
*On the Wiener Index of Orientations of Graphs* (`arXiv:2209.08946v1`):

1. **Knor–Škrekovski–Tepeh Core-Vertex Conjecture and Henning–Oellermann Background**:
   - `knorSkrekovskiTepehConjecture` (`\label{conj:core-vertex}`, Section 1, lines 126–130) on
     finite nonempty trees `Fin n`, plus universe-polymorphic `knorSkrekovskiTepehConjectureUniv`
     and the equivalent zig-zag formulation `knorSkrekovskiTepehZigZagFormulation` (Section 2,
     lines 180–187).
   - `henning_oellermann_core_vertex` (Section 2, lines 167–172): orientations of finite nonempty
     trees maximizing reachable ordered pairs possess a core vertex.
   - `wienerMax`, `wienerMaxBetween`, `wienerMax_ofSimpleGraph`,
     `wienerMax_orientation_eq_wienerIndex`, `wienerMax_partialOrientation_mono`,
     `wienerMax_add_wienerMaxBetween_le`, and `wienerMax_le_sub_wienerMaxBetween`
     (Section 2, lines 335–385, Lemma 1 `\label{la:Wmax}`).
2. **Counterexample Tree Family $T_k$, Orientation $D_k$, and Partial Orientations** (Section 2):
   - Vertex carrier `TkVert k` (`|V(T_k)| = k^2 / 9 + k + 6`), tree `treeTk k` (Figure 1,
     lines 193–247), zig-zag orientation `orientDk k` (Figure 2, lines 252–320), partial
     orientations `partialDkPrime k` ($D_k'$, lines 461–466) and `partialDkDoublePrime k` ($D_k''$,
     lines 482–484), and the alternative orientation `orientDkTriplePrime k` ($D_k'''$,
     lines 486–489).
3. **Complexity Construction $G^{a,b}$ and `Wiener-Orientation` Decision Language** (Section 3):
   - Cut distance sums `wienerBetween D A B` ($W_D(A, B)$) and `wienerWithin D A` ($W_D(A)$)
     (lines 521–525).
   - Vertex carrier `GabVert n` (`|V(G^{a,b})| = 2 n^3 + n + 2`), graph `graphGab G a b`
     (Figure 3, lines 527–576), and polynomial threshold
     `wienerThresholdM n = n^7 + 3 n^6 + 2 n^4 + 4 n^3 + n + 1` (Lemma 2, line 584).
   - Decision instance `WienerOrientationInstance`, canonical encoding `encodeWienerOrientation`,
     and language `wienerOrientationLanguage` (`Wiener-Orientation`, lines 515–516).
   - Minimum-Wiener-index / comparability decision language `minWienerOrientationLanguage`
     (Section 4, lines 697–707).
-/

@[expose] public section

namespace Papers.arxiv_2209_08946

open Computability Finset Function Relation

universe u

/-! ### 1. Knor–Škrekovski–Tepeh Conjecture, Henning–Oellermann, and Lemma 1 (`la:Wmax`) -/

/-- **Conjecture 1** (Knor, Škrekovski, and Tepeh 2016; `main.tex` lines 126–130): for every
finite nonempty tree `T`, every orientation `D` of `T`
maximizing the directed Wiener index `D.wienerIndex` contains a core vertex `v` (such that every
vertex `u` has either a `(u, v)`-path or a `(v, u)`-path in `D`). -/
def knorSkrekovskiTepehConjecture : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree → Nonempty (Fin n) →
    ∀ D : Digraph (Fin n), D.IsOrientationOf T →
      (∀ D' : Digraph (Fin n), D'.IsOrientationOf T → D'.wienerIndex ≤ D.wienerIndex) →
      D.HasCoreVertex

lemma knorSkrekovskiTepehConjecture_def :
    knorSkrekovskiTepehConjecture =
      (∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree → Nonempty (Fin n) →
        ∀ D : Digraph (Fin n), D.IsOrientationOf T →
          (∀ D' : Digraph (Fin n), D'.IsOrientationOf T → D'.wienerIndex ≤ D.wienerIndex) →
          D.HasCoreVertex) := rfl

@[simp] theorem knorSkrekovskiTepehConjecture_iff :
    knorSkrekovskiTepehConjecture ↔
      ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree → Nonempty (Fin n) →
        ∀ D : Digraph (Fin n), D.IsOrientationOf T →
          (∀ D' : Digraph (Fin n), D'.IsOrientationOf T → D'.wienerIndex ≤ D.wienerIndex) →
          D.HasCoreVertex := .rfl

/-- Universe-polymorphic formulation of Conjecture 1 over arbitrary
finite nonempty vertex types `V : Type u`. -/
def knorSkrekovskiTepehConjectureUniv : Prop :=
  ∀ (V : Type u) [Fintype V] [Nonempty V] (T : SimpleGraph V), T.IsTree →
    ∀ D : Digraph V, D.IsOrientationOf T →
      (∀ D' : Digraph V, D'.IsOrientationOf T → D'.wienerIndex ≤ D.wienerIndex) →
      D.HasCoreVertex

lemma knorSkrekovskiTepehConjectureUniv_def :
    knorSkrekovskiTepehConjectureUniv.{u} =
      (∀ (V : Type u) [Fintype V] [Nonempty V] (T : SimpleGraph V), T.IsTree →
        ∀ D : Digraph V, D.IsOrientationOf T →
          (∀ D' : Digraph V, D'.IsOrientationOf T → D'.wienerIndex ≤ D.wienerIndex) →
          D.HasCoreVertex) := rfl

@[simp] theorem knorSkrekovskiTepehConjectureUniv_iff :
    knorSkrekovskiTepehConjectureUniv.{u} ↔
      ∀ (V : Type u) [Fintype V] [Nonempty V] (T : SimpleGraph V), T.IsTree →
        ∀ D : Digraph V, D.IsOrientationOf T →
          (∀ D' : Digraph V, D'.IsOrientationOf T → D'.wienerIndex ≤ D.wienerIndex) →
          D.HasCoreVertex := .rfl

/-- Equivalent zig-zag formulation of Conjecture 1 (`main.tex` lines 180–187): for every finite
nonempty tree `T`, no orientation of `T` maximizing `wienerIndex` is zig-zag. -/
def knorSkrekovskiTepehZigZagFormulation : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree → Nonempty (Fin n) →
    ∀ D : Digraph (Fin n), D.IsOrientationOf T →
      (∀ D' : Digraph (Fin n), D'.IsOrientationOf T → D'.wienerIndex ≤ D.wienerIndex) →
      ¬ D.IsZigZag T

lemma knorSkrekovskiTepehZigZagFormulation_def :
    knorSkrekovskiTepehZigZagFormulation =
      (∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree → Nonempty (Fin n) →
        ∀ D : Digraph (Fin n), D.IsOrientationOf T →
          (∀ D' : Digraph (Fin n), D'.IsOrientationOf T → D'.wienerIndex ≤ D.wienerIndex) →
          ¬ D.IsZigZag T) := rfl

@[simp] theorem knorSkrekovskiTepehZigZagFormulation_iff :
    knorSkrekovskiTepehZigZagFormulation ↔
      ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree → Nonempty (Fin n) →
        ∀ D : Digraph (Fin n), D.IsOrientationOf T →
          (∀ D' : Digraph (Fin n), D'.IsOrientationOf T → D'.wienerIndex ≤ D.wienerIndex) →
          ¬ D.IsZigZag T := .rfl

/-- Equivalence between Conjecture 1 (`knorSkrekovskiTepehConjecture`) and its zig-zag formulation
(`knorSkrekovskiTepehZigZagFormulation`, `main.tex` lines 182–187). -/
theorem knorSkrekovskiTepehConjecture_iff_zigZag :
    knorSkrekovskiTepehConjecture ↔ knorSkrekovskiTepehZigZagFormulation := by
  refine ⟨fun h n T hT hne D hDT hmax ↦ ?_, fun h n T hT hne D hDT hmax ↦ ?_⟩
  · exact (hDT.hasCoreVertex_iff_not_isZigZag hT).mp (h n T hT hne D hDT hmax)
  · exact (hDT.hasCoreVertex_iff_not_isZigZag hT).mpr (h n T hT hne D hDT hmax)

/-- **Henning–Oellermann Theorem** (`main.tex` lines 167–172, `\cite{HenOel2004}`): every
orientation `D` of a finite nonempty tree `T` that maximizes the number of reachable ordered pairs
`D.reachPairCount` contains a core vertex. -/
theorem henning_oellermann_core_vertex {V : Type*} [Fintype V] [Nonempty V]
    {T : SimpleGraph V} (hT : T.IsTree) {D : Digraph V} (hDT : D.IsOrientationOf T)
    (hmax : ∀ D' : Digraph V, D'.IsOrientationOf T → D'.reachPairCount ≤ D.reachPairCount) :
    D.HasCoreVertex :=
  hDT.hasCoreVertex_of_max_reachPairCount hT hmax

private lemma even_double_sum_of_symm_diag_zero {V : Type*} [Fintype V] (f : V → V → ℕ)
    (hsymm : ∀ u v, f u v = f v u) (hdiag : ∀ v, f v v = 0) :
    Even (∑ u : V, ∑ v : V, f u v) := by
  let e := Fintype.equivFin V
  let g : Fin (Fintype.card V) → Fin (Fintype.card V) → ℕ :=
    fun i j ↦ f (e.symm i) (e.symm j)
  have h1 : (∑ u : V, ∑ v : V, f u v) =
      ∑ p : Fin (Fintype.card V) × Fin (Fintype.card V), g p.1 p.2 := by
    calc (∑ u : V, ∑ v : V, f u v)
        = ∑ i : Fin (Fintype.card V), ∑ v : V, f (e.symm i) v :=
          (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
      _ = ∑ i : Fin (Fintype.card V), ∑ j : Fin (Fintype.card V), g i j :=
          Finset.sum_congr rfl fun _ _ ↦ (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
      _ = ∑ p : Fin (Fintype.card V) × Fin (Fintype.card V), g p.1 p.2 :=
          (Fintype.sum_prod_type fun p : Fin (Fintype.card V) × Fin (Fintype.card V) ↦
            g p.1 p.2).symm
  have hsplit : ∀ p : Fin (Fintype.card V) × Fin (Fintype.card V),
      g p.1 p.2 = (if p.1 < p.2 then g p.1 p.2 else 0) +
        (if p.2 < p.1 then g p.1 p.2 else 0) := fun ⟨i, j⟩ ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.asymm]
    · simp [g, hdiag]
    · simp [hji, hji.asymm]
  have hcomm : (∑ p : Fin (Fintype.card V) × Fin (Fintype.card V),
        if p.2 < p.1 then g p.1 p.2 else 0) =
      ∑ p : Fin (Fintype.card V) × Fin (Fintype.card V),
        if p.1 < p.2 then g p.1 p.2 else 0 := by
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun ⟨i, j⟩ ↦ ?_
    simp [g, hsymm]
  rw [h1, Finset.sum_congr rfl fun p _ ↦ hsplit p, Finset.sum_add_distrib, hcomm, ← two_mul]
  exact even_two_mul _

/-- Auxiliary maximum-distance Wiener invariant $W^{\max}(X)$ (`main.tex` line 336): for a finite
mixed graph $X$, $W^{\max}(X) = \frac{1}{2} \sum_{u, v \in V} \max\{d_X(u, v), d_X(v, u)\}$. -/
noncomputable def wienerMax {V : Type*} [Fintype V] (X : MixedGraph V) : ℕ :=
  (∑ u : V, ∑ v : V, max (X.dist u v) (X.dist v u)) / 2

/-- Definitional unfolding of `wienerMax`. -/
lemma wienerMax_def {V : Type*} [Fintype V] (X : MixedGraph V) :
    wienerMax X = (∑ u : V, ∑ v : V, max (X.dist u v) (X.dist v u)) / 2 := rfl

/-- The double sum $\sum_{u, v \in V} \max\{d_X(u, v), d_X(v, u)\}$ is always even. -/
theorem even_sum_max_dist {V : Type*} [Fintype V] (X : MixedGraph V) :
    Even (∑ u : V, ∑ v : V, max (X.dist u v) (X.dist v u)) :=
  even_double_sum_of_symm_diag_zero (fun u v ↦ max (X.dist u v) (X.dist v u))
    (fun _ _ ↦ max_comm _ _) (fun v ↦ by simp)

/-- Twice `wienerMax X` equals $\sum_{u, v \in V} \max\{d_X(u, v), d_X(v, u)\}$. -/
theorem two_mul_wienerMax {V : Type*} [Fintype V] (X : MixedGraph V) :
    2 * wienerMax X = ∑ u : V, ∑ v : V, max (X.dist u v) (X.dist v u) := by
  rw [wienerMax_def]
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (even_sum_max_dist X))

/-- Reversing all oriented arcs preserves `wienerMax`. -/
@[simp] theorem wienerMax_reverse {V : Type*} [Fintype V] (X : MixedGraph V) :
    wienerMax X.reverse = wienerMax X := by
  simp only [wienerMax_def, MixedGraph.dist_reverse, max_comm]

/-- Mixed-graph isomorphisms preserve `wienerMax`. -/
theorem wienerMax_iso_eq {V W : Type*} [Fintype V] [Fintype W] {X : MixedGraph V}
    {Y : MixedGraph W} (φ : X.Iso Y) : wienerMax X = wienerMax Y := by
  rw [wienerMax_def, wienerMax_def]
  congr 1
  refine Fintype.sum_equiv φ.toEquiv _ _ fun u ↦ ?_
  refine Fintype.sum_equiv φ.toEquiv _ _ fun v ↦ ?_
  change max (X.dist u v) (X.dist v u) = max (Y.dist (φ u) (φ v)) (Y.dist (φ v) (φ u))
  rw [φ.dist_eq u v, φ.dist_eq v u]

/-- Bipartite maximum-distance sum $W^{\max}_X(A, B)$ (`main.tex` line 340): for finite subsets
$A, B \subseteq V$, $W^{\max}_X(A, B) = \sum_{a \in A} \sum_{b \in B} \max\{d_X(a, b), d_X(b, a)\}$.
-/
noncomputable def wienerMaxBetween {V : Type*} (X : MixedGraph V) (A B : Finset V) : ℕ :=
  ∑ a ∈ A, ∑ b ∈ B, max (X.dist a b) (X.dist b a)

/-- Definitional unfolding of `wienerMaxBetween`. -/
lemma wienerMaxBetween_def {V : Type*} (X : MixedGraph V) (A B : Finset V) :
    wienerMaxBetween X A B = ∑ a ∈ A, ∑ b ∈ B, max (X.dist a b) (X.dist b a) := rfl

/-- Symmetry of `wienerMaxBetween` in its two vertex subsets. -/
theorem wienerMaxBetween_comm {V : Type*} (X : MixedGraph V) (A B : Finset V) :
    wienerMaxBetween X A B = wienerMaxBetween X B A := by
  rw [wienerMaxBetween_def, wienerMaxBetween_def, Finset.sum_comm]
  simp only [max_comm]

/-- Reversing all oriented arcs preserves `wienerMaxBetween`. -/
@[simp] theorem wienerMaxBetween_reverse {V : Type*} (X : MixedGraph V) (A B : Finset V) :
    wienerMaxBetween X.reverse A B = wienerMaxBetween X A B := by
  simp only [wienerMaxBetween_def, MixedGraph.dist_reverse, max_comm]

/-- **Lemma 1(a)** (`main.tex` lines 345–346): for any finite graph `G`
(and in particular any finite tree `T`), `wienerMax (MixedGraph.ofSimpleGraph G) = G.wienerIndex`.
-/
@[simp] theorem wienerMax_ofSimpleGraph {V : Type*} [Fintype V] (G : SimpleGraph V) :
    wienerMax (MixedGraph.ofSimpleGraph G) = G.wienerIndex := by
  have h2 : 2 * wienerMax (MixedGraph.ofSimpleGraph G) = 2 * G.wienerIndex := by
    rw [two_mul_wienerMax, G.two_mul_wienerIndex]
    simp only [MixedGraph.dist_ofSimpleGraph, SimpleGraph.transmission_def]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [SimpleGraph.dist_comm (G := G) (u := v) (v := u), max_self]
  omega

/-- **Lemma 1(b)** (`main.tex` lines 347–348): if `D` is an orientation of a
finite tree `T`, then `wienerMax (MixedGraph.ofOrientedDigraph D hDT.isOriented) = D.wienerIndex`.
-/
theorem wienerMax_orientation_eq_wienerIndex {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {D : Digraph V} (hDT : D.IsOrientationOf T) :
    wienerMax (MixedGraph.ofOrientedDigraph D hDT.isOriented) = D.wienerIndex := by
  have h2 : 2 * wienerMax (MixedGraph.ofOrientedDigraph D hDT.isOriented) = 2 * D.wienerIndex := by
    rw [two_mul_wienerMax, Digraph.wienerIndex_def]
    have hmax : ∀ u v : V,
        max ((MixedGraph.ofOrientedDigraph D hDT.isOriented).dist u v)
          ((MixedGraph.ofOrientedDigraph D hDT.isOriented).dist v u) =
        D.dist u v + D.dist v u := by
      intro u v
      rw [MixedGraph.dist_ofOrientedDigraph, MixedGraph.dist_ofOrientedDigraph]
      rcases hDT.dist_eq_zero_or_dist_eq_zero_of_isTree hT u v with h0 | h0 <;> simp [h0]
    simp_rw [hmax, Finset.sum_add_distrib]
    have hswap : (∑ x : V, ∑ y : V, D.dist y x) = ∑ x : V, ∑ y : V, D.dist x y :=
      Finset.sum_comm
    omega
  omega

/-- **Lemma 1(c)** (`main.tex` lines 349–351): if `D₁` is a partial orientation
of a finite tree `T` and `D₂` is a partial orientation of `D₁`, then
`wienerMax D₂ ≤ wienerMax D₁ ∧ wienerMax D₁ ≤ T.wienerIndex`. -/
theorem wienerMax_partialOrientation_mono {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {D₁ D₂ : MixedGraph V}
    (h₁ : D₁.IsPartialOrientationOf (MixedGraph.ofSimpleGraph T))
    (h₂ : D₂.IsPartialOrientationOf D₁) :
    wienerMax D₂ ≤ wienerMax D₁ ∧ wienerMax D₁ ≤ T.wienerIndex := by
  have h2_12 : 2 * wienerMax D₂ ≤ 2 * wienerMax D₁ := by
    rw [two_mul_wienerMax, two_mul_wienerMax]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    exact max_le_max (MixedGraph.IsTree.dist_le_of_isPartialOrientationOf hT h₁ h₂ u v).1
      (MixedGraph.IsTree.dist_le_of_isPartialOrientationOf hT h₁ h₂ v u).1
  have h2_1T : 2 * wienerMax D₁ ≤ 2 * T.wienerIndex := by
    rw [← wienerMax_ofSimpleGraph T, two_mul_wienerMax, two_mul_wienerMax]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    rw [MixedGraph.dist_ofSimpleGraph, MixedGraph.dist_ofSimpleGraph,
      SimpleGraph.dist_comm (G := T) (u := v) (v := u), max_self]
    exact max_le (MixedGraph.IsTree.dist_le_of_isPartialOrientationOf hT h₁ h₂ u v).2
      ((MixedGraph.IsTree.dist_le_of_isPartialOrientationOf hT h₁ h₂ v u).2.trans_eq
        (SimpleGraph.dist_comm (G := T) (u := v) (v := u)))
  exact ⟨by omega, by omega⟩

/-- **Lemma 1(d), additive form** (`main.tex` lines 352–385): if `D₁` is a
partial orientation of a finite tree `T`, `D₂` is a partial orientation of `D₁`, and `A, B` are
disjoint vertex sets with no directed path in `D₂` between `A` and `B` in either direction, then
`wienerMax D₂ + wienerMaxBetween D₁ A B ≤ wienerMax D₁`. -/
theorem wienerMax_add_wienerMaxBetween_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {D₁ D₂ : MixedGraph V}
    (h₁ : D₁.IsPartialOrientationOf (MixedGraph.ofSimpleGraph T))
    (h₂ : D₂.IsPartialOrientationOf D₁) {A B : Finset V} (hdisj : Disjoint A B)
    (hno : ∀ a ∈ A, ∀ b ∈ B,
      ¬ ReflTransGen D₂.toDigraph.Adj a b ∧ ¬ ReflTransGen D₂.toDigraph.Adj b a) :
    wienerMax D₂ + wienerMaxBetween D₁ A B ≤ wienerMax D₁ := by
  classical
  let f₁ : V × V → ℕ := fun p ↦ max (D₁.dist p.1 p.2) (D₁.dist p.2 p.1)
  let f₂ : V × V → ℕ := fun p ↦ max (D₂.dist p.1 p.2) (D₂.dist p.2 p.1)
  have hf_le : ∀ p : V × V, f₂ p ≤ f₁ p := fun ⟨u, v⟩ ↦
    max_le_max (MixedGraph.IsTree.dist_le_of_isPartialOrientationOf hT h₁ h₂ u v).1
      (MixedGraph.IsTree.dist_le_of_isPartialOrientationOf hT h₁ h₂ v u).1
  have hdisj_prod : Disjoint (A ×ˢ B) (B ×ˢ A) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    rw [Finset.mem_product] at h1 h2
    exact Finset.disjoint_left.mp hdisj h1.1 h2.1
  have hsub_prod : A ×ˢ B ∪ B ×ˢ A ⊆ (Finset.univ : Finset (V × V)) :=
    Finset.subset_univ _
  have hsum1 : (∑ p : V × V, f₁ p) =
      2 * wienerMaxBetween D₁ A B +
        ∑ p ∈ (Finset.univ : Finset (V × V)) \ (A ×ˢ B ∪ B ×ˢ A), f₁ p := by
    rw [← Finset.sum_sdiff hsub_prod, Finset.sum_union hdisj_prod]
    have hAB : (∑ p ∈ A ×ˢ B, f₁ p) = wienerMaxBetween D₁ A B := by
      rw [Finset.sum_product, wienerMaxBetween_def]
    have hBA : (∑ p ∈ B ×ˢ A, f₁ p) = wienerMaxBetween D₁ A B := by
      rw [Finset.sum_product, ← wienerMaxBetween_def, wienerMaxBetween_comm]
    rw [hAB, hBA]
    omega
  have hzero_AB : (∑ p ∈ A ×ˢ B, f₂ p) = 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
    obtain ⟨hab, hba⟩ := hno a ha b hb
    simp [f₂, MixedGraph.dist_eq_zero_of_not_reflTransGen hab,
      MixedGraph.dist_eq_zero_of_not_reflTransGen hba]
  have hzero_BA : (∑ p ∈ B ×ˢ A, f₂ p) = 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_eq_zero fun b hb ↦ Finset.sum_eq_zero fun a ha ↦ ?_
    obtain ⟨hab, hba⟩ := hno a ha b hb
    simp [f₂, MixedGraph.dist_eq_zero_of_not_reflTransGen hab,
      MixedGraph.dist_eq_zero_of_not_reflTransGen hba]
  have hsum2 : (∑ p : V × V, f₂ p) =
      ∑ p ∈ (Finset.univ : Finset (V × V)) \ (A ×ˢ B ∪ B ×ˢ A), f₂ p := by
    rw [← Finset.sum_sdiff hsub_prod, Finset.sum_union hdisj_prod, hzero_AB, hzero_BA]
    omega
  have hrest_le :
      (∑ p ∈ (Finset.univ : Finset (V × V)) \ (A ×ˢ B ∪ B ×ˢ A), f₂ p) ≤
        ∑ p ∈ (Finset.univ : Finset (V × V)) \ (A ×ˢ B ∪ B ×ˢ A), f₁ p :=
    Finset.sum_le_sum fun p _ ↦ hf_le p
  have hw1 : 2 * wienerMax D₁ = ∑ p : V × V, f₁ p := by
    rw [two_mul_wienerMax, ← Fintype.sum_prod_type f₁]
  have hw2 : 2 * wienerMax D₂ = ∑ p : V × V, f₂ p := by
    rw [two_mul_wienerMax, ← Fintype.sum_prod_type f₂]
  omega

/-- **Lemma 1(d)** (`main.tex` lines 352–355): if `D₁` is a partial orientation
of a finite tree `T`, `D₂` is a partial orientation of `D₁`, and `A, B` are disjoint vertex sets
with no directed path in `D₂` between `A` and `B` in either direction, then
`wienerMax D₂ ≤ wienerMax D₁ - wienerMaxBetween D₁ A B` (and additively
`wienerMax D₂ + wienerMaxBetween D₁ A B ≤ wienerMax D₁`). -/
theorem wienerMax_le_sub_wienerMaxBetween {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {D₁ D₂ : MixedGraph V}
    (h₁ : D₁.IsPartialOrientationOf (MixedGraph.ofSimpleGraph T))
    (h₂ : D₂.IsPartialOrientationOf D₁) {A B : Finset V} (hdisj : Disjoint A B)
    (hno : ∀ a ∈ A, ∀ b ∈ B,
      ¬ ReflTransGen D₂.toDigraph.Adj a b ∧ ¬ ReflTransGen D₂.toDigraph.Adj b a) :
    wienerMax D₂ + wienerMaxBetween D₁ A B ≤ wienerMax D₁ ∧
      wienerMax D₂ ≤ wienerMax D₁ - wienerMaxBetween D₁ A B := by
  have hadd := wienerMax_add_wienerMaxBetween_le hT h₁ h₂ hdisj hno
  exact ⟨hadd, Nat.le_sub_of_add_le hadd⟩

/-! ### 2. Counterexample Tree $T_k$, Orientation $D_k$, and Partial Orientations -/

/-- Vertex set of Dankelmann's counterexample tree $T_k$ (`main.tex` lines 193–197, 419–421),
partitioned into:
- `u i` (`i : Fin (k ^ 2 / 9)`), representing $u_1, \dots, u_{k^2 / 9}$ appended to $w_1$,
- `w j` (`j : Fin k`), representing the spine path $w_1, \dots, w_k$ (0-indexed as `0 .. k - 1`),
- `x r` (`r : Fin 5`), representing the pendant path $x_1, \dots, x_5$ appended to $w_2$ (`w 1`),
- `y` (representing the leaf $y_1$ appended to $w_3$, i.e. `w 2`). -/
inductive TkVert (k : ℕ) : Type
  | u : Fin (k ^ 2 / 9) → TkVert k
  | w : Fin k → TkVert k
  | x : Fin 5 → TkVert k
  | y : TkVert k
  deriving DecidableEq

/-- Canonical equivalence between `TkVert k` and `(Fin (k ^ 2 / 9) ⊕ Fin k) ⊕ (Fin 5 ⊕ Unit)`. -/
def tkVertEquivSum (k : ℕ) : TkVert k ≃ (Fin (k ^ 2 / 9) ⊕ Fin k) ⊕ (Fin 5 ⊕ Unit) where
  toFun
    | .u i => .inl (.inl i)
    | .w j => .inl (.inr j)
    | .x r => .inr (.inl r)
    | .y => .inr (.inr ())
  invFun
    | .inl (.inl i) => .u i
    | .inl (.inr j) => .w j
    | .inr (.inl r) => .x r
    | .inr (.inr _) => .y
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with (i | j) | (r | ⟨⟩) <;> rfl

instance instFintypeTkVert (k : ℕ) : Fintype (TkVert k) :=
  Fintype.ofEquiv _ (tkVertEquivSum k).symm

instance instNonemptyTkVert (k : ℕ) : Nonempty (TkVert k) := ⟨.y⟩

@[simp] theorem card_tkVert (k : ℕ) : Fintype.card (TkVert k) = k ^ 2 / 9 + k + 6 := by
  rw [Fintype.card_congr (tkVertEquivSum k)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]

/-- Directed edge relation of the optimal orientation $D_k$ on `TkVert k` (`main.tex`
lines 315–320, Figure 2):
- `u i → w 0` ($u_i \to w_1$),
- `w j → w (j + 1)` ($w_1 \to w_2 \to \dots \to w_k$),
- `w 1 → x 0` and `x r → x (r + 1)` ($w_2 \to x_1 \to x_2 \to x_3 \to x_4 \to x_5$),
- `y → w 2` ($y_1 \to w_3$). -/
def orientDkAdj (k : ℕ) (a b : TkVert k) : Prop :=
  match a, b with
  | .u _, .w j => j.1 = 0
  | .w j₁, .w j₂ => j₁.1 + 1 = j₂.1
  | .w j, .x r => j.1 = 1 ∧ r.1 = 0
  | .x r₁, .x r₂ => r₁.1 + 1 = r₂.1
  | .y, .w j => j.1 = 2
  | _, _ => False

lemma orientDkAdj_def (k : ℕ) (a b : TkVert k) :
    orientDkAdj k a b =
      match a, b with
      | .u _, .w j => j.1 = 0
      | .w j₁, .w j₂ => j₁.1 + 1 = j₂.1
      | .w j, .x r => j.1 = 1 ∧ r.1 = 0
      | .x r₁, .x r₂ => r₁.1 + 1 = r₂.1
      | .y, .w j => j.1 = 2
      | _, _ => False := rfl

instance instDecidableRelOrientDkAdj (k : ℕ) : DecidableRel (orientDkAdj k) := fun a b ↦ by
  cases a <;> cases b <;> unfold orientDkAdj <;> infer_instance

@[simp] theorem orientDkAdj_u_w {k : ℕ} (i : Fin (k ^ 2 / 9)) (j : Fin k) :
    orientDkAdj k (.u i) (.w j) ↔ j.1 = 0 := .rfl

@[simp] theorem orientDkAdj_w_w {k : ℕ} (j₁ j₂ : Fin k) :
    orientDkAdj k (.w j₁) (.w j₂) ↔ j₁.1 + 1 = j₂.1 := .rfl

@[simp] theorem orientDkAdj_w_x {k : ℕ} (j : Fin k) (r : Fin 5) :
    orientDkAdj k (.w j) (.x r) ↔ j.1 = 1 ∧ r.1 = 0 := .rfl

@[simp] theorem orientDkAdj_x_x {k : ℕ} (r₁ r₂ : Fin 5) :
    orientDkAdj k (.x r₁) (.x r₂) ↔ r₁.1 + 1 = r₂.1 := .rfl

@[simp] theorem orientDkAdj_y_w {k : ℕ} (j : Fin k) :
    orientDkAdj k .y (.w j) ↔ j.1 = 2 := .rfl

theorem orientDkAdj_asymm {k : ℕ} {a b : TkVert k} (h : orientDkAdj k a b) :
    ¬ orientDkAdj k b a := by
  cases a <;> cases b <;> simp_all [orientDkAdj] <;> omega

/-- Dankelmann's counterexample orientation $D_k$ (`main.tex` Figure 2, lines 252–320). -/
def orientDk (k : ℕ) : Digraph (TkVert k) where
  Adj := orientDkAdj k

lemma orientDk_def (k : ℕ) : orientDk k = ⟨orientDkAdj k⟩ := rfl

@[simp] theorem orientDk_adj (k : ℕ) (a b : TkVert k) :
    (orientDk k).Adj a b ↔ orientDkAdj k a b := .rfl

instance instDecidableRelOrientDk (k : ℕ) : DecidableRel (orientDk k).Adj :=
  instDecidableRelOrientDkAdj k

/-- Dankelmann's counterexample tree $T_k$ (`main.tex` Figure 1, lines 193–247), defined as the
underlying simple graph `(orientDk k).toSimpleGraphInclusive` (symmetrization of `orientDkAdj k`).
-/
def treeTk (k : ℕ) : SimpleGraph (TkVert k) :=
  (orientDk k).toSimpleGraphInclusive

lemma treeTk_def (k : ℕ) : treeTk k = (orientDk k).toSimpleGraphInclusive := rfl

@[simp] theorem treeTk_adj (k : ℕ) (a b : TkVert k) :
    (treeTk k).Adj a b ↔ orientDkAdj k a b ∨ orientDkAdj k b a := by
  rw [treeTk_def, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, orientDk_def]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ by
    subst heq
    rcases h with h | h <;> exact orientDkAdj_asymm h h, h⟩⟩

instance instDecidableRelTreeTk (k : ℕ) : DecidableRel (treeTk k).Adj := fun a b ↦
  decidable_of_iff (orientDkAdj k a b ∨ orientDkAdj k b a) (treeTk_adj k a b).symm

/-- `orientDk k` is an orientation of `treeTk k`. -/
theorem orientDk_isOrientationOf (k : ℕ) : (orientDk k).IsOrientationOf (treeTk k) := by
  rw [Digraph.isOrientationOf_iff]
  exact ⟨fun _ _ ↦ orientDkAdj_asymm, rfl⟩

/-- Vertex subset $U = \{u_1, \dots, u_{k^2/9}\} \subseteq V(T_k)$ from the proof of Theorem 2
(`main.tex` lines 419–421). -/
def tkSetU (k : ℕ) : Finset (TkVert k) := Finset.univ.image TkVert.u

/-- Vertex subset $W = \{w_1, \dots, w_k\} \subseteq V(T_k)$ from the proof of Theorem 2
(`main.tex` lines 419–421). -/
def tkSetW (k : ℕ) : Finset (TkVert k) := Finset.univ.image TkVert.w

/-- Vertex subset $X = \{x_1, x_2, x_3, x_4, x_5\} \subseteq V(T_k)$ from the proof of Theorem 2
(`main.tex` lines 419–421). -/
def tkSetX (k : ℕ) : Finset (TkVert k) := Finset.univ.image TkVert.x

/-- Vertex subset $Y = \{y_1\} \subseteq V(T_k)$ from the proof of Theorem 2
(`main.tex` lines 419–421). -/
def tkSetY (k : ℕ) : Finset (TkVert k) := {.y}

lemma tkSetU_def (k : ℕ) : tkSetU k = Finset.univ.image TkVert.u := rfl
lemma tkSetW_def (k : ℕ) : tkSetW k = Finset.univ.image TkVert.w := rfl
lemma tkSetX_def (k : ℕ) : tkSetX k = Finset.univ.image TkVert.x := rfl
lemma tkSetY_def (k : ℕ) : tkSetY k = {.y} := rfl

@[simp] theorem mem_tkSetU_iff {k : ℕ} {v : TkVert k} :
    v ∈ tkSetU k ↔ ∃ i, v = .u i := by simp [tkSetU, eq_comm]

@[simp] theorem mem_tkSetW_iff {k : ℕ} {v : TkVert k} :
    v ∈ tkSetW k ↔ ∃ j, v = .w j := by simp [tkSetW, eq_comm]

@[simp] theorem mem_tkSetX_iff {k : ℕ} {v : TkVert k} :
    v ∈ tkSetX k ↔ ∃ r, v = .x r := by simp [tkSetX, eq_comm]

@[simp] theorem mem_tkSetY_iff {k : ℕ} {v : TkVert k} :
    v ∈ tkSetY k ↔ v = .y := Finset.mem_singleton

/-- Unoriented edge relation of $D_k'$ (`main.tex` lines 461–465). -/
def partialDkPrimeDigonRel (k : ℕ) (a b : TkVert k) : Prop :=
  match a, b with
  | .w j, .x r => j.1 = 1 ∧ r.1 = 0
  | .x r₁, .x r₂ => r₁.1 + 1 = r₂.1
  | .y, .w j => j.1 = 2
  | _, _ => False

/-- Directed arc relation of $D_k'$ (`main.tex` lines 461–465). -/
def partialDkPrimeArc (k : ℕ) (a b : TkVert k) : Prop :=
  match a, b with
  | .u _, .w j => j.1 = 0
  | .w j₁, .w j₂ => j₁.1 + 1 = j₂.1
  | _, _ => False

/-- Partial orientation $D_k'$ of $T_k$ (`main.tex` lines 461–465): `u i → w 0` and
`w j → w (j + 1)` are oriented, while the 5 edges on $w_2, x_1, \dots, x_5$ and the edge $y_1 w_3$
remain unoriented digons. -/
def partialDkPrime (k : ℕ) : MixedGraph (TkVert k) where
  digon := SimpleGraph.fromRel (partialDkPrimeDigonRel k)
  arc := partialDkPrimeArc k
  arc_asymm := by
    intro a b hab hba
    cases a <;> cases b <;> simp_all [partialDkPrimeArc]
    omega
  disjoint_digon_arc := by
    intro a b hd ha
    rw [SimpleGraph.fromRel_adj] at hd
    cases a <;> cases b <;> simp_all [partialDkPrimeDigonRel, partialDkPrimeArc]

@[simp] theorem partialDkPrime_digon_adj (k : ℕ) (a b : TkVert k) :
    (partialDkPrime k).digon.Adj a b ↔
      a ≠ b ∧ (partialDkPrimeDigonRel k a b ∨ partialDkPrimeDigonRel k b a) :=
  SimpleGraph.fromRel_adj (partialDkPrimeDigonRel k) a b

@[simp] theorem partialDkPrime_arc (k : ℕ) (a b : TkVert k) :
    (partialDkPrime k).arc a b ↔ partialDkPrimeArc k a b := .rfl

/-- Unoriented edge relation of $D_k''$ (`main.tex` lines 482–484). -/
def partialDkDoublePrimeDigonRel (k : ℕ) (a b : TkVert k) : Prop :=
  match a, b with
  | .y, .w j => j.1 = 2
  | _, _ => False

/-- Directed arc relation of $D_k''$ (`main.tex` lines 482–484). -/
def partialDkDoublePrimeArc (k : ℕ) (a b : TkVert k) : Prop :=
  match a, b with
  | .u _, .w j => j.1 = 0
  | .w j₁, .w j₂ => j₁.1 + 1 = j₂.1
  | .w j, .x r => j.1 = 1 ∧ r.1 = 0
  | .x r₁, .x r₂ => r₁.1 + 1 = r₂.1
  | _, _ => False

/-- Partial orientation $D_k''$ of $D_k'$ (`main.tex` lines 482–484): only the edge $y_1 w_3$
remains unoriented, while all other edges follow $D_k$. -/
def partialDkDoublePrime (k : ℕ) : MixedGraph (TkVert k) where
  digon := SimpleGraph.fromRel (partialDkDoublePrimeDigonRel k)
  arc := partialDkDoublePrimeArc k
  arc_asymm := by
    intro a b hab hba
    cases a <;> cases b <;> simp_all [partialDkDoublePrimeArc] <;> omega
  disjoint_digon_arc := by
    intro a b hd ha
    rw [SimpleGraph.fromRel_adj] at hd
    cases a <;> cases b <;> simp_all [partialDkDoublePrimeDigonRel, partialDkDoublePrimeArc]

@[simp] theorem partialDkDoublePrime_digon_adj (k : ℕ) (a b : TkVert k) :
    (partialDkDoublePrime k).digon.Adj a b ↔
      a ≠ b ∧ (partialDkDoublePrimeDigonRel k a b ∨ partialDkDoublePrimeDigonRel k b a) :=
  SimpleGraph.fromRel_adj (partialDkDoublePrimeDigonRel k) a b

@[simp] theorem partialDkDoublePrime_arc (k : ℕ) (a b : TkVert k) :
    (partialDkDoublePrime k).arc a b ↔ partialDkDoublePrimeArc k a b := .rfl

/-- Alternative orientation $D_k'''$ of $T_k$ (`main.tex` lines 486–489), agreeing with $D_k$ on
all edges except orienting $w_3 \to y_1$ (`w 2 → y`) instead of $y_1 \to w_3$. -/
def orientDkTriplePrimeAdj (k : ℕ) (a b : TkVert k) : Prop :=
  match a, b with
  | .u _, .w j => j.1 = 0
  | .w j₁, .w j₂ => j₁.1 + 1 = j₂.1
  | .w j, .x r => j.1 = 1 ∧ r.1 = 0
  | .x r₁, .x r₂ => r₁.1 + 1 = r₂.1
  | .w j, .y => j.1 = 2
  | _, _ => False

lemma orientDkTriplePrimeAdj_def (k : ℕ) (a b : TkVert k) :
    orientDkTriplePrimeAdj k a b =
      match a, b with
      | .u _, .w j => j.1 = 0
      | .w j₁, .w j₂ => j₁.1 + 1 = j₂.1
      | .w j, .x r => j.1 = 1 ∧ r.1 = 0
      | .x r₁, .x r₂ => r₁.1 + 1 = r₂.1
      | .w j, .y => j.1 = 2
      | _, _ => False := rfl

instance instDecidableRelOrientDkTriplePrimeAdj (k : ℕ) :
    DecidableRel (orientDkTriplePrimeAdj k) := fun a b ↦ by
  cases a <;> cases b <;> unfold orientDkTriplePrimeAdj <;> infer_instance

/-- Digraph $D_k'''$ (`main.tex` lines 486–489). -/
def orientDkTriplePrime (k : ℕ) : Digraph (TkVert k) where
  Adj := orientDkTriplePrimeAdj k

lemma orientDkTriplePrime_def (k : ℕ) :
    orientDkTriplePrime k = ⟨orientDkTriplePrimeAdj k⟩ := rfl

@[simp] theorem orientDkTriplePrime_adj (k : ℕ) (a b : TkVert k) :
    (orientDkTriplePrime k).Adj a b ↔ orientDkTriplePrimeAdj k a b := .rfl

instance instDecidableRelOrientDkTriplePrime (k : ℕ) :
    DecidableRel (orientDkTriplePrime k).Adj :=
  instDecidableRelOrientDkTriplePrimeAdj k

/-! ### 3. Section 3 Cut Sums, Graph $G^{a,b}$, and `Wiener-Orientation` Complexity Language -/

/-- Ordered-pair directed distance sum $W_D(A, B) = \sum_{a \in A, b \in B} d_D(a, b)$ (`main.tex`
lines 522–523). -/
noncomputable def wienerBetween {V : Type*} (D : Digraph V) (A B : Finset V) : ℕ :=
  ∑ a ∈ A, ∑ b ∈ B, D.dist a b

lemma wienerBetween_def {V : Type*} (D : Digraph V) (A B : Finset V) :
    wienerBetween D A B = ∑ a ∈ A, ∑ b ∈ B, D.dist a b := rfl

@[simp] theorem wienerBetween_apply {V : Type*} (D : Digraph V) (A B : Finset V) :
    wienerBetween D A B = ∑ a ∈ A, ∑ b ∈ B, D.dist a b := rfl

/-- Ordered-pair internal directed distance sum $W_D(A) = \sum_{(a_1, a_2) \in A \times A}
d_D(a_1, a_2)$ (`main.tex` lines 523–524). -/
noncomputable def wienerWithin {V : Type*} (D : Digraph V) (A : Finset V) : ℕ :=
  wienerBetween D A A

lemma wienerWithin_def {V : Type*} (D : Digraph V) (A : Finset V) :
    wienerWithin D A = wienerBetween D A A := rfl

@[simp] theorem wienerWithin_apply {V : Type*} (D : Digraph V) (A : Finset V) :
    wienerWithin D A = ∑ a₁ ∈ A, ∑ a₂ ∈ A, D.dist a₁ a₂ := rfl

/-- Vertex set of $G^{a,b}$ (`main.tex` lines 527–576, Figure 3), of total order $2n^3 + n + 2$:
- `v u` (`u : Fin n`) for the original vertices of $G$,
- `a i` (`i : Fin (n ^ 3 + 1)`) for $A = \{a_0, a_1, \dots, a_{n^3}\}$,
- `b i` (`i : Fin (n ^ 3 + 1)`) for $B = \{b_0, b_1, \dots, b_{n^3}\}$. -/
inductive GabVert (n : ℕ) : Type
  | v : Fin n → GabVert n
  | a : Fin (n ^ 3 + 1) → GabVert n
  | b : Fin (n ^ 3 + 1) → GabVert n
  deriving DecidableEq

/-- Canonical equivalence between `GabVert n` and `Fin n ⊕ (Fin (n ^ 3 + 1) ⊕ Fin (n ^ 3 + 1))`. -/
def gabVertEquivSum (n : ℕ) :
    GabVert n ≃ Fin n ⊕ (Fin (n ^ 3 + 1) ⊕ Fin (n ^ 3 + 1)) where
  toFun
    | .v u => .inl u
    | .a i => .inr (.inl i)
    | .b j => .inr (.inr j)
  invFun
    | .inl u => .v u
    | .inr (.inl i) => .a i
    | .inr (.inr j) => .b j
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with u | i | j <;> rfl

instance instFintypeGabVert (n : ℕ) : Fintype (GabVert n) :=
  Fintype.ofEquiv _ (gabVertEquivSum n).symm

instance instNonemptyGabVert (n : ℕ) : Nonempty (GabVert n) := ⟨.a 0⟩

@[simp] theorem card_gabVert (n : ℕ) : Fintype.card (GabVert n) = 2 * n ^ 3 + n + 2 := by
  rw [Fintype.card_congr (gabVertEquivSum n)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Adjacency relation of $G^{a,b}$ (`main.tex` lines 527–531, Figure 3): retains edges of $G$ on
`v`, joins `a 0` to `v a` and to `a i` for $1 \le i \le n^3$, and joins `b 0` to `v b` and to `b i`
for $1 \le i \le n^3$. -/
def graphGabAdj {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) (x y : GabVert n) : Prop :=
  match x, y with
  | .v u₁, .v u₂ => G.Adj u₁ u₂
  | .a i, .v u => i.1 = 0 ∧ u = a
  | .v u, .a i => i.1 = 0 ∧ u = a
  | .a i₁, .a i₂ => (i₁.1 = 0 ∧ 0 < i₂.1) ∨ (i₂.1 = 0 ∧ 0 < i₁.1)
  | .b j, .v u => j.1 = 0 ∧ u = b
  | .v u, .b j => j.1 = 0 ∧ u = b
  | .b j₁, .b j₂ => (j₁.1 = 0 ∧ 0 < j₂.1) ∨ (j₂.1 = 0 ∧ 0 < j₁.1)
  | _, _ => False

lemma graphGabAdj_def {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) (x y : GabVert n) :
    graphGabAdj G a b x y =
      match x, y with
      | .v u₁, .v u₂ => G.Adj u₁ u₂
      | .a i, .v u => i.1 = 0 ∧ u = a
      | .v u, .a i => i.1 = 0 ∧ u = a
      | .a i₁, .a i₂ => (i₁.1 = 0 ∧ 0 < i₂.1) ∨ (i₂.1 = 0 ∧ 0 < i₁.1)
      | .b j, .v u => j.1 = 0 ∧ u = b
      | .v u, .b j => j.1 = 0 ∧ u = b
      | .b j₁, .b j₂ => (j₁.1 = 0 ∧ 0 < j₂.1) ∨ (j₂.1 = 0 ∧ 0 < j₁.1)
      | _, _ => False := rfl

/-- The reduction graph $G^{a,b}$ (`main.tex` lines 527–576, Figure 3). -/
def graphGab {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) : SimpleGraph (GabVert n) where
  Adj := graphGabAdj G a b
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> unfold graphGabAdj at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact h
    · exact h.symm
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    cases x <;> unfold graphGabAdj at h
    · exact G.loopless.irrefl _ h
    · omega
    · omega⟩

@[simp] theorem graphGab_adj {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) (x y : GabVert n) :
    (graphGab G a b).Adj x y ↔ graphGabAdj G a b x y := .rfl

/-- Polynomial Wiener-index threshold $M(n) = n^7 + 3n^6 + 2n^4 + 4n^3 + n + 1$ in Lemma 2
(`main.tex` line 584). -/
def wienerThresholdM (n : ℕ) : ℕ :=
  n ^ 7 + 3 * n ^ 6 + 2 * n ^ 4 + 4 * n ^ 3 + n + 1

lemma wienerThresholdM_def (n : ℕ) :
    wienerThresholdM n = n ^ 7 + 3 * n ^ 6 + 2 * n ^ 4 + 4 * n ^ 3 + n + 1 := rfl

@[simp] theorem wienerThresholdM_apply (n : ℕ) :
    wienerThresholdM n = n ^ 7 + 3 * n ^ 6 + 2 * n ^ 4 + 4 * n ^ 3 + n + 1 := rfl

/-- Decision instance for `Wiener-Orientation` (`main.tex` lines 515–516): a finite simple graph
`I.1 : SimpleGraph.FinGraph` paired with an integer threshold `I.2 : ℕ`. -/
abbrev WienerOrientationInstance : Type := SimpleGraph.FinGraph × ℕ

/-- Canonical injective encoding of `(G, M) : WienerOrientationInstance`, pairing the row-major
adjacency-matrix bit-string `SimpleGraph.encodeFinGraph G` with Mathlib's binary natural-number
encoding `Computability.encodeNat M`. -/
noncomputable def encodeWienerOrientation : WienerOrientationInstance → List (Bool ⊕ Bool) :=
  encodeProdList SimpleGraph.encodeFinGraph Computability.encodeNat

lemma encodeWienerOrientation_def (I : WienerOrientationInstance) :
    encodeWienerOrientation I =
      encodeProdList SimpleGraph.encodeFinGraph Computability.encodeNat I := rfl

@[simp] theorem encodeWienerOrientation_apply (G : SimpleGraph.FinGraph) (M : ℕ) :
    encodeWienerOrientation (G, M) =
      (SimpleGraph.encodeFinGraph G).map Sum.inl ++ (Computability.encodeNat M).map Sum.inr :=
  encodeProdList_apply SimpleGraph.encodeFinGraph Computability.encodeNat G M

/-- `encodeWienerOrientation` is injective on `WienerOrientationInstance`. -/
theorem encodeWienerOrientation_injective : Function.Injective encodeWienerOrientation := by
  rintro ⟨G₁, M₁⟩ ⟨G₂, M₂⟩ h
  have hG : SimpleGraph.encodeFinGraph G₁ = SimpleGraph.encodeFinGraph G₂ := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeWienerOrientation_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hM : Computability.encodeNat M₁ = Computability.encodeNat M₂ := by
    have hflt := congrArg (List.filterMap Sum.getRight?) h
    simpa [encodeWienerOrientation_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hM_eq : M₁ = M₂ := by
    have hd := congrArg Computability.decodeNat hM
    rwa [Computability.decode_encodeNat, Computability.decode_encodeNat] at hd
  exact Prod.ext (SimpleGraph.encodeFinGraph_injective hG) hM_eq

/-- The `Wiener-Orientation` decision language (`main.tex` lines 515–516): pairs `(⟨n, G⟩, M)` such
that `G` admits a (not necessarily strong) orientation `D` with `M ≤ D.wienerIndex`. -/
def wienerOrientationLanguage : Set WienerOrientationInstance :=
  {I | ∃ D : Digraph (Fin I.1.1), D.IsOrientationOf I.1.2 ∧ I.2 ≤ D.wienerIndex}

lemma wienerOrientationLanguage_def :
    wienerOrientationLanguage =
      {I : WienerOrientationInstance |
        ∃ D : Digraph (Fin I.1.1), D.IsOrientationOf I.1.2 ∧ I.2 ≤ D.wienerIndex} := rfl

@[simp] theorem mem_wienerOrientationLanguage_iff {I : WienerOrientationInstance} :
    I ∈ wienerOrientationLanguage ↔
      ∃ D : Digraph (Fin I.1.1), D.IsOrientationOf I.1.2 ∧ I.2 ≤ D.wienerIndex := .rfl

/-- Decision language of finite simple graphs `⟨n, G⟩ : SimpleGraph.FinGraph` admitting an
orientation whose Wiener index equals the edge count `Nat.card I.2.edgeSet` (`main.tex` Section 4,
lines 689–691, 702–707). -/
def minWienerOrientationLanguage : Set SimpleGraph.FinGraph :=
  {I | ∃ D : Digraph (Fin I.1), D.IsOrientationOf I.2 ∧ D.wienerIndex = Nat.card I.2.edgeSet}

lemma minWienerOrientationLanguage_def :
    minWienerOrientationLanguage =
      {I : SimpleGraph.FinGraph |
        ∃ D : Digraph (Fin I.1), D.IsOrientationOf I.2 ∧ D.wienerIndex = Nat.card I.2.edgeSet} :=
  rfl

@[simp] theorem mem_minWienerOrientationLanguage_iff {I : SimpleGraph.FinGraph} :
    I ∈ minWienerOrientationLanguage ↔
      ∃ D : Digraph (Fin I.1), D.IsOrientationOf I.2 ∧ D.wienerIndex = Nat.card I.2.edgeSet := .rfl

end Papers.arxiv_2209_08946
