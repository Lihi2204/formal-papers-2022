module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Hoang Ha, "Spanning trees of
   $K_{1,4}$-free graphs with a bounded number of leaves and branch vertices", arXiv:2201.01043
   (v1), https://arxiv.org/abs/2201.01043. Original paper copyright (c) 2022 Pham Hoang Ha,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import PaperLib.Combinatorics.DistanceSpectrum.Starlike
public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal

/-!
# Core Definitions for `arXiv:2201.01043v1`

Formalizes the definitions and notations from Sections 1 and 3 of Pham Hoang Ha,
*Spanning trees of $K_{1,4}$-free graphs with a bounded number of leaves and branch vertices*
(`arXiv:2201.01043v1`), using canonical `SimpleGraph`, `IsTree`, `IsLeaf`, `IsBranchVertex`,
`IndepSetFreeOn`, `RootedTree`, and `TreeGluing` carriers.

## Main definitions

- `IsStarFree`: $K_{1,r}$-freeness (`∀ v, G.IndepSetFreeOn (G.neighborSet v) r`).
- `minIndepDegreeSum`: the independent degree sum $\sigma_p(G) \in \mathbb{N}_\infty$.
- `firstNeighbor`, `nearEndpoint`: Definition 3.1 ($u_v$ and $e_v$ relative to $P_T[u, v]$).
- `farEndpoint`, `IsObliqueNeighbor`: Definition 3.2 ($g(e, v)$ and oblique neighbors).
- `Pseudoadjacent`, `IsPseudoindependent`: Definition 3.3 (pseudoadjacency and
  pseudoindependence with respect to $T$).
- `nearestBranch`, `reducibleStemVerts`, `reducibleStemCard`: Definition 3.4 (nearest branch
  vertex $y_x$ of $x \in L(T)$ and reducible stem $R\_Stem(T)$).
- `OptimalSpanningTree`: a spanning tree of $G$ satisfying conditions (C1) and (C2).
-/

@[expose] public section

namespace Papers.arxiv_2201_01043

open SimpleGraph Finset

/-! ### 1. $K_{1,r}$-Free Graphs and Independent Degree Sum $\sigma_p(G)$ -/

section BasicGraphDefs

variable {V : Type*}

/-- A simple graph `G` is **$K_{1,r}$-free** if no vertex has `r` pairwise nonadjacent neighbors. -/
def IsStarFree (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ v : V, G.IndepSetFreeOn (G.neighborSet v) r

/-- Definitional unfolding of `IsStarFree`. -/
theorem isStarFree_def (G : SimpleGraph V) (r : ℕ) :
    IsStarFree G r = ∀ v : V, G.IndepSetFreeOn (G.neighborSet v) r := by
  unfold IsStarFree; rfl

/-- Characterization of `IsStarFree` in terms of `r`-element independent subsets of
neighborhoods. -/
@[simp] theorem isStarFree_iff (G : SimpleGraph V) (r : ℕ) :
    IsStarFree G r ↔
      ∀ v (t : Finset V), (t : Set V) ⊆ G.neighborSet v → ¬ G.IsNIndepSet r t := by
  unfold IsStarFree; rfl

/-- In a $K_{1,4}$-free graph, among any four pairwise distinct neighbors of a vertex `v`, at least
two are adjacent. -/
theorem exists_adj_of_isStarFree_four {G : SimpleGraph V} (hG : IsStarFree G 4)
    {v a b c d : V} (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) (hd : G.Adj v d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    G.Adj a b ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d ∨ G.Adj c d := by
  classical
  by_contra h
  push Not at h
  rcases h with ⟨hnab, hnac, hnad, hnbc, hnbd, hncd⟩
  let t : Finset V := {a, b, c, d}
  have ht_sub : (t : Set V) ⊆ G.neighborSet v := by
    intro x hx
    simp only [t, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have ht_card : t.card = 4 := by
    simp [t, hab, hac, had, hbc, hbd, hcd]
  have ht_indep : G.IsIndepSet (t : Set V) := by
    intro x hx y hy hxy hadj
    simp only [t, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals first
      | exact hxy rfl
      | exact hnab hadj | exact hnab hadj.symm
      | exact hnac hadj | exact hnac hadj.symm
      | exact hnad hadj | exact hnad hadj.symm
      | exact hnbc hadj | exact hnbc hadj.symm
      | exact hnbd hadj | exact hnbd hadj.symm
      | exact hncd hadj | exact hncd hadj.symm
  exact (isStarFree_iff G 4).mp hG v t ht_sub ⟨ht_indep, ht_card⟩

/-- The minimum degree sum $\sigma_p(G)$ over all `p`-element independent sets of a finite graph
`G`, taking the value `⊤` ($+\infty$) when $\alpha(G) < p$. -/
noncomputable def minIndepDegreeSum (G : SimpleGraph V) [Fintype V] (p : ℕ) : ℕ∞ := by
  classical
  exact ⨅ (S : Finset V) (_ : G.IsNIndepSet p S), ((∑ v ∈ S, G.degree v : ℕ) : ℕ∞)

/-- Definitional unfolding of `minIndepDegreeSum`. -/
theorem minIndepDegreeSum_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (p : ℕ) :
    minIndepDegreeSum G p =
      ⨅ (S : Finset V) (_ : G.IsNIndepSet p S), ((∑ v ∈ S, G.degree v : ℕ) : ℕ∞) := by
  classical
  unfold minIndepDegreeSum
  congr 1
  ext S
  congr 1
  ext _
  exact congrArg Nat.cast (Finset.sum_congr rfl fun v _ ↦ by convert rfl)

/-- Lower bound characterization of `minIndepDegreeSum`. -/
theorem le_minIndepDegreeSum_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {p : ℕ} {c : ℕ∞} :
    c ≤ minIndepDegreeSum G p ↔
      ∀ S : Finset V, G.IsNIndepSet p S → c ≤ ((∑ v ∈ S, G.degree v : ℕ) : ℕ∞) := by
  rw [minIndepDegreeSum_def]
  simp only [le_iInf_iff]

/-- Every `p`-element independent set gives an upper bound on `minIndepDegreeSum G p`. -/
theorem minIndepDegreeSum_le_of_isNIndepSet {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {p : ℕ} {S : Finset V} (hS : G.IsNIndepSet p S) :
    minIndepDegreeSum G p ≤ ((∑ v ∈ S, G.degree v : ℕ) : ℕ∞) := by
  rw [minIndepDegreeSum_def]
  exact iInf₂_le S hS

/-- Exact value criterion for `minIndepDegreeSum G p`. -/
theorem minIndepDegreeSum_eq_of_isNIndepSet_and_le {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {p d : ℕ} {S : Finset V} (hS : G.IsNIndepSet p S)
    (hsum : ∑ v ∈ S, G.degree v = d)
    (hle : ∀ U : Finset V, G.IsNIndepSet p U → d ≤ ∑ v ∈ U, G.degree v) :
    minIndepDegreeSum G p = (d : ℕ∞) := by
  apply le_antisymm
  · rw [← hsum]; exact minIndepDegreeSum_le_of_isNIndepSet hS
  · rw [le_minIndepDegreeSum_iff]
    intro U hU
    exact Nat.cast_le.mpr (hle U hU)

/-- For every finite graph `G`, $3 \sigma_2(G) \le 2 \sigma_3(G)$ in $\mathbb{N}_\infty$. -/
theorem three_mul_minIndepDegreeSum_two_le_two_mul_three {G : SimpleGraph V} [Fintype V] :
    3 * minIndepDegreeSum G 2 ≤ 2 * minIndepDegreeSum G 3 := by
  classical
  have hbound : ∀ S : Finset V, G.IsNIndepSet 3 S →
      3 * minIndepDegreeSum G 2 ≤ 2 * ((∑ v ∈ S, G.degree v : ℕ) : ℕ∞) := by
    intro S hS
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS.2
    have hsub : ∀ {x y : V}, x ∈ ({a, b, c} : Finset V) → y ∈ ({a, b, c} : Finset V) → x ≠ y →
        G.IsNIndepSet 2 {x, y} := by
      intro x y hx hy hxy
      refine ⟨hS.1.mono ?_, Finset.card_pair hxy⟩
      intro z hz
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      rcases hz with rfl | rfl
      · simpa using hx
      · simpa using hy
    have h1 := minIndepDegreeSum_le_of_isNIndepSet
      (hsub (by simp) (by simp) hab)
    have h2 := minIndepDegreeSum_le_of_isNIndepSet
      (hsub (by simp) (by simp) hac)
    have h3 := minIndepDegreeSum_le_of_isNIndepSet
      (hsub (by simp) (by simp) hbc)
    rw [Finset.sum_pair hab] at h1
    rw [Finset.sum_pair hac] at h2
    rw [Finset.sum_pair hbc] at h3
    have hadd : minIndepDegreeSum G 2 + minIndepDegreeSum G 2 + minIndepDegreeSum G 2 ≤
        ((G.degree a + G.degree b : ℕ) : ℕ∞) +
        ((G.degree a + G.degree c : ℕ) : ℕ∞) +
        ((G.degree b + G.degree c : ℕ) : ℕ∞) := add_le_add (add_le_add h1 h2) h3
    have h3s : (3 : ℕ∞) * minIndepDegreeSum G 2 =
        minIndepDegreeSum G 2 + minIndepDegreeSum G 2 + minIndepDegreeSum G 2 := by
      rw [show (3 : ℕ∞) = 1 + 1 + 1 by rfl, add_mul, add_mul, one_mul]
    rw [h3s]
    refine hadd.trans ?_
    have hsum : ∑ v ∈ ({a, b, c} : Finset V), G.degree v =
        G.degree a + G.degree b + G.degree c := by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
    rw [hsum]
    norm_cast
    omega
  by_cases h3 : ∃ S : Finset V, G.IsNIndepSet 3 S
  · have hRHS : 2 * minIndepDegreeSum G 3 =
        ⨅ (S : Finset V) (_ : G.IsNIndepSet 3 S),
          2 * ((∑ v ∈ S, G.degree v : ℕ) : ℕ∞) := by
      rw [minIndepDegreeSum_def]
      apply le_antisymm
      · simp only [le_iInf_iff]
        intro S hS
        exact mul_le_mul_right (iInf₂_le S hS) 2
      · obtain ⟨S₀, hS₀⟩ := h3
        let s : Finset ℕ := (Finset.univ.filter fun S : Finset V ↦ G.IsNIndepSet 3 S).image
          fun S ↦ ∑ v ∈ S, G.degree v
        have hs : s.Nonempty := ⟨∑ v ∈ S₀, G.degree v,
          Finset.mem_image.mpr ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀⟩, rfl⟩⟩
        obtain ⟨m, hm⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
        have hm_indep : G.IsNIndepSet 3 m := (Finset.mem_filter.mp hm.1).2
        have hmin : (⨅ (S : Finset V) (_ : G.IsNIndepSet 3 S),
            ((∑ v ∈ S, G.degree v : ℕ) : ℕ∞)) = ((∑ v ∈ m, G.degree v : ℕ) : ℕ∞) := by
          apply le_antisymm (iInf₂_le m hm_indep)
          simp only [le_iInf_iff]
          intro S hS
          rw [hm.2]
          exact Nat.cast_le.mpr (Finset.min'_le s _ (Finset.mem_image.mpr
            ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, rfl⟩))
        rw [hmin]
        exact iInf₂_le m hm_indep
    rw [hRHS]
    simp only [le_iInf_iff]
    exact hbound
  · push Not at h3
    have htop : minIndepDegreeSum G 3 = ⊤ := by
      rw [minIndepDegreeSum_def]
      simp [h3]
    rw [htop]
    have h2top : (2 : ℕ∞) * ⊤ = ⊤ := ENat.mul_top (by norm_num)
    rw [h2top]
    exact le_top

end BasicGraphDefs

/-! ### 2. Tree Paths, Edge Orientation, Oblique Neighbors, and Reducible Stem -/

section TreeDefs

variable {V : Type*}

/-- **Definition 3.1** ($u_v$): for vertices `u, v` in a tree `T`, `firstNeighbor hT u v` is the
unique neighbor $u_v$ of `u` lying on the unique path $P_T[u, v]$ (defined as `u` when `u = v`). -/
noncomputable def firstNeighbor {T : SimpleGraph V} (hT : T.IsTree) (u v : V) : V :=
  hT.treeParent v u

/-- Definitional unfolding of `firstNeighbor`. -/
theorem firstNeighbor_def {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    firstNeighbor hT u v = hT.treeParent v u := by
  unfold firstNeighbor; rfl

/-- When `u ≠ v`, `u` is adjacent to `firstNeighbor hT u v` in `T`. -/
theorem firstNeighbor_adj {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (huv : u ≠ v) :
    T.Adj u (firstNeighbor hT u v) :=
  (hT.adj_treeParent huv).symm

/-- When `u ≠ v`, `firstNeighbor hT u v` lies on the unique path $P_T[u, v]$. -/
theorem firstNeighbor_mem_support {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (huv : u ≠ v) :
    firstNeighbor hT u v ∈ (hT.uniquePath u v).support := by
  have hanc : hT.IsAncestor v (firstNeighbor hT u v) u := hT.treeParent_isAncestor huv
  rw [hT.isAncestor_def] at hanc
  rw [← hT.uniquePath_reverse v u, Walk.support_reverse]
  exact List.mem_reverse.mpr hanc

/-- Characterization of `firstNeighbor hT u v` for `u ≠ v`. -/
theorem firstNeighbor_eq_iff {T : SimpleGraph V} (hT : T.IsTree) {u v w : V} (huv : u ≠ v) :
    firstNeighbor hT u v = w ↔ T.Adj u w ∧ w ∈ (hT.uniquePath u v).support := by
  rw [firstNeighbor_def, hT.treeParent_eq_iff huv, hT.isChild_def, hT.isAncestor_def,
    ← hT.uniquePath_reverse v u, Walk.support_reverse, List.mem_reverse, adj_comm]

/-- When `u ≠ v`, `v` lies on the `firstNeighbor hT u v`-side of the edge
`{u, firstNeighbor hT u v}`. -/
theorem mem_splitSide_firstNeighbor {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (huv : u ≠ v) :
    v ∈ hT.splitSide (firstNeighbor hT u v) u := by
  have hadj : T.Adj u (firstNeighbor hT u v) := firstNeighbor_adj hT huv
  rw [hT.mem_splitSide_iff_dist_lt hadj.symm, firstNeighbor_def]
  have hchild := hT.isChild_treeParent huv
  rw [hT.isChild_iff_adj_and_dist_eq] at hchild
  omega

/-- Uniqueness of the ordered endpoints `(e_v, g(e, v))` of a tree edge `e` relative to `v`
(Definitions 3.1–3.2). -/
theorem existsUnique_near_far {T : SimpleGraph V} (hT : T.IsTree) {e : Sym2 V}
    (he : e ∈ T.edgeSet) (v : V) :
    ∃! p : V × V, e = s(p.1, p.2) ∧ T.Adj p.1 p.2 ∧ v ∈ hT.splitSide p.1 p.2 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : T.Adj a b := he
    have huniq : ∀ p q : V × V,
        (s(a, b) = s(p.1, p.2) ∧ T.Adj p.1 p.2 ∧ v ∈ hT.splitSide p.1 p.2) →
        (s(a, b) = s(q.1, q.2) ∧ T.Adj q.1 q.2 ∧ v ∈ hT.splitSide q.1 q.2) → p = q := by
      intro p q hp hq
      have hpeq : s(p.1, p.2) = s(q.1, q.2) := hp.1.symm.trans hq.1
      rw [Sym2.eq_iff] at hpeq
      rcases hpeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        rw [h1, h2] at hp
        exact Set.disjoint_left.mp (hT.disjoint_splitSide hq.2.1) hq.2.2 hp.2.2
    by_cases hv : v ∈ hT.splitSide a b
    · exact ⟨(a, b), ⟨rfl, hab, hv⟩, fun q hq ↦ huniq q (a, b) hq ⟨rfl, hab, hv⟩⟩
    · have hv' : v ∈ hT.splitSide b a := by
        rw [← hT.compl_splitSide hab]; exact hv
      exact ⟨(b, a), ⟨Sym2.eq_swap, hab.symm, hv'⟩,
        fun q hq ↦ huniq q (b, a) hq ⟨Sym2.eq_swap, hab.symm, hv'⟩⟩

/-- **Definition 3.1** ($e_v$): for a tree edge `e ∈ E(T)` and vertex `v`, `nearEndpoint hT e he v`
is the vertex $e_v$ incident to `e` in the direction toward `v`. -/
noncomputable def nearEndpoint {T : SimpleGraph V} (hT : T.IsTree) (e : Sym2 V)
    (he : e ∈ T.edgeSet) (v : V) : V :=
  (existsUnique_near_far hT he v).choose.1

/-- **Definition 3.2** ($g(e, v)$): for a tree edge `e ∈ E(T)` and vertex `v`,
`farEndpoint hT e he v` is the vertex $g(e, v)$ incident to `e` farthest away from `v` in `T`. -/
noncomputable def farEndpoint {T : SimpleGraph V} (hT : T.IsTree) (e : Sym2 V)
    (he : e ∈ T.edgeSet) (v : V) : V :=
  (existsUnique_near_far hT he v).choose.2

/-- The edge `e` equals `s(nearEndpoint hT e he v, farEndpoint hT e he v)`. -/
@[scoped simp] theorem mk_nearEndpoint_farEndpoint {T : SimpleGraph V} (hT : T.IsTree)
    {e : Sym2 V} (he : e ∈ T.edgeSet) (v : V) :
    s(nearEndpoint hT e he v, farEndpoint hT e he v) = e :=
  (existsUnique_near_far hT he v).choose_spec.1.1.symm

/-- `nearEndpoint` and `farEndpoint` are adjacent in `T`. -/
theorem nearEndpoint_adj_farEndpoint {T : SimpleGraph V} (hT : T.IsTree)
    {e : Sym2 V} (he : e ∈ T.edgeSet) (v : V) :
    T.Adj (nearEndpoint hT e he v) (farEndpoint hT e he v) :=
  (existsUnique_near_far hT he v).choose_spec.1.2.1

/-- `v` lies on the `nearEndpoint`-side of `e`. -/
theorem mem_splitSide_nearEndpoint_farEndpoint {T : SimpleGraph V} (hT : T.IsTree)
    {e : Sym2 V} (he : e ∈ T.edgeSet) (v : V) :
    v ∈ hT.splitSide (nearEndpoint hT e he v) (farEndpoint hT e he v) :=
  (existsUnique_near_far hT he v).choose_spec.1.2.2

/-- Identifying `nearEndpoint` and `farEndpoint` when `e = s(a, b)` and `v ∈ splitSide a b`. -/
theorem nearEndpoint_farEndpoint_eq {T : SimpleGraph V} (hT : T.IsTree)
    {e : Sym2 V} (he : e ∈ T.edgeSet) {v a b : V} (heq : e = s(a, b))
    (hv : v ∈ hT.splitSide a b) :
    nearEndpoint hT e he v = a ∧ farEndpoint hT e he v = b := by
  have hab : T.Adj a b := by rw [heq] at he; exact he
  have h := (existsUnique_near_far hT he v).choose_spec.2 (a, b) ⟨heq, hab, hv⟩
  exact ⟨congrArg Prod.fst h.symm, congrArg Prod.snd h.symm⟩

/-- Identifying `nearEndpoint` on `s(a, b)` when `v ∈ splitSide a b`. -/
theorem nearEndpoint_eq_of_mem_splitSide {T : SimpleGraph V} (hT : T.IsTree)
    {e : Sym2 V} (he : e ∈ T.edgeSet) {v a b : V} (heq : e = s(a, b))
    (hv : v ∈ hT.splitSide a b) : nearEndpoint hT e he v = a :=
  (nearEndpoint_farEndpoint_eq hT he heq hv).1

/-- Identifying `farEndpoint` on `s(a, b)` when `v ∈ splitSide a b`. -/
theorem farEndpoint_eq_of_mem_splitSide {T : SimpleGraph V} (hT : T.IsTree)
    {e : Sym2 V} (he : e ∈ T.edgeSet) {v a b : V} (heq : e = s(a, b))
    (hv : v ∈ hT.splitSide a b) : farEndpoint hT e he v = b :=
  (nearEndpoint_farEndpoint_eq hT he heq hv).2

/-- `farEndpoint hT e he v` is indeed the endpoint of `e` strictly farther from `v` in `T`. -/
theorem dist_nearEndpoint_lt_farEndpoint {T : SimpleGraph V} (hT : T.IsTree)
    {e : Sym2 V} (he : e ∈ T.edgeSet) (v : V) :
    T.dist v (nearEndpoint hT e he v) < T.dist v (farEndpoint hT e he v) :=
  (hT.mem_splitSide_iff_dist_lt (nearEndpoint_adj_farEndpoint hT he v)).mp
    (mem_splitSide_nearEndpoint_farEndpoint hT he v)

/-- **Definition 3.2**: a vertex `v` is an **oblique neighbor** of `e ∈ E(T)` with respect to `T`
if `v` is adjacent in `G` to $g(e, v)$. -/
def IsObliqueNeighbor (G T : SimpleGraph V) (hT : T.IsTree) (e : Sym2 V)
    (he : e ∈ T.edgeSet) (v : V) : Prop :=
  G.Adj v (farEndpoint hT e he v)

/-- Definitional unfolding of `IsObliqueNeighbor`. -/
theorem isObliqueNeighbor_def (G T : SimpleGraph V) (hT : T.IsTree) (e : Sym2 V)
    (he : e ∈ T.edgeSet) (v : V) :
    IsObliqueNeighbor G T hT e he v = G.Adj v (farEndpoint hT e he v) := by
  unfold IsObliqueNeighbor; rfl

/-- Characterization of `IsObliqueNeighbor`. -/
@[simp] theorem isObliqueNeighbor_iff (G T : SimpleGraph V) (hT : T.IsTree) (e : Sym2 V)
    (he : e ∈ T.edgeSet) (v : V) :
    IsObliqueNeighbor G T hT e he v ↔ G.Adj v (farEndpoint hT e he v) := by
  unfold IsObliqueNeighbor; rfl

/-- **Definition 3.3**: two vertices `u, v` are **pseudoadjacent** with respect to `T` if some edge
`e ∈ E(T)` has both `u` and `v` as oblique neighbors. -/
def Pseudoadjacent (G T : SimpleGraph V) (hT : T.IsTree) (u v : V) : Prop :=
  ∃ (e : Sym2 V) (he : e ∈ T.edgeSet),
    IsObliqueNeighbor G T hT e he u ∧ IsObliqueNeighbor G T hT e he v

/-- Definitional unfolding of `Pseudoadjacent`. -/
theorem pseudoadjacent_def (G T : SimpleGraph V) (hT : T.IsTree) (u v : V) :
    Pseudoadjacent G T hT u v =
      ∃ (e : Sym2 V) (he : e ∈ T.edgeSet),
        IsObliqueNeighbor G T hT e he u ∧ IsObliqueNeighbor G T hT e he v := by
  unfold Pseudoadjacent; rfl

/-- Characterization of `Pseudoadjacent`. -/
@[simp] theorem pseudoadjacent_iff (G T : SimpleGraph V) (hT : T.IsTree) (u v : V) :
    Pseudoadjacent G T hT u v ↔
      ∃ (e : Sym2 V) (he : e ∈ T.edgeSet),
        IsObliqueNeighbor G T hT e he u ∧ IsObliqueNeighbor G T hT e he v := by
  unfold Pseudoadjacent; rfl

/-- **Definition 3.3**: a vertex set `S` is **pseudoindependent** with respect to `T` if no two
distinct vertices in `S` are pseudoadjacent with respect to `T`. -/
def IsPseudoindependent (G T : SimpleGraph V) (hT : T.IsTree) (S : Set V) : Prop :=
  S.Pairwise fun u v ↦ ¬ Pseudoadjacent G T hT u v

/-- Definitional unfolding of `IsPseudoindependent`. -/
theorem isPseudoindependent_def (G T : SimpleGraph V) (hT : T.IsTree) (S : Set V) :
    IsPseudoindependent G T hT S = S.Pairwise fun u v ↦ ¬ Pseudoadjacent G T hT u v := by
  unfold IsPseudoindependent; rfl

/-- Characterization of `IsPseudoindependent`. -/
@[simp] theorem isPseudoindependent_iff (G T : SimpleGraph V) (hT : T.IsTree) (S : Set V) :
    IsPseudoindependent G T hT S ↔ ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → u ≠ v →
      ¬ Pseudoadjacent G T hT u v := by
  unfold IsPseudoindependent; rfl

/-- Every vertex on a tree path `P_T[x, y]` with a branch vertex at `y` has a first branch vertex
along `P_T[x, y]`. -/
theorem exists_nearestBranch_on_path {T : SimpleGraph V} (hT : T.IsTree) {x b₀ : V}
    (hb₀ : T.IsBranchVertex b₀) :
    ∃ b : V, T.IsBranchVertex b ∧ b ∈ (hT.uniquePath x b₀).support ∧
      ∀ w ∈ (hT.uniquePath x b).support, w ≠ b → ¬ T.IsBranchVertex w := by
  classical
  have hEx : ∃ d : ℕ, ∃ b : V, T.dist x b = d ∧ T.IsBranchVertex b ∧
      b ∈ (hT.uniquePath x b₀).support :=
    ⟨T.dist x b₀, b₀, rfl, hb₀, Walk.end_mem_support _⟩
  let d := Nat.find hEx
  obtain ⟨b, hdb, hbB, hbmem⟩ := Nat.find_spec hEx
  refine ⟨b, hbB, hbmem, fun w hw hwb hwB ↦ ?_⟩
  have hle : T.dist x w < d := by
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hw
    have hpos : 0 < T.dist w b := by
      rw [← T.vertexLength_def]
      exact hT.vertexLength_pos_of_ne (Ne.symm hwb)
    omega
  have hwmem : w ∈ (hT.uniquePath x b₀).support := by
    rw [← hT.uniquePath_append_of_mem_support hbmem, Walk.support_append]
    exact List.mem_append_left _ hw
  exact Nat.find_min hEx hle ⟨w, rfl, hwB, hwmem⟩

/-- Helper: if `w ∈ P_T[x, b]` and `u ∈ P_T[w, b]`, then `u ∈ P_T[x, b]`. -/
private theorem mem_uniquePath_of_mem_split {T : SimpleGraph V} (hT : T.IsTree) {x w b u : V}
    (hw : w ∈ (hT.uniquePath x b).support) (hu : u ∈ (hT.uniquePath w b).support) :
    u ∈ (hT.uniquePath x b).support := by
  rw [← hT.uniquePath_append_of_mem_support hw, Walk.support_append]
  by_cases huw : u = w
  · subst huw; exact List.mem_append_left _ (Walk.end_mem_support _)
  · refine List.mem_append_right _ ?_
    cases hp : (hT.uniquePath w b).support with
    | nil => simp [hp] at hu
    | cons a l =>
      have ha : a = w := by
        have hhead := Walk.head_support (hT.uniquePath w b)
        simpa [hp] using hhead
      rw [hp] at hu
      exact (List.mem_cons.mp hu).resolve_left (ha ▸ huw)

/-- For any leaf `x` of a tree `T` with at least one branch vertex, there is a unique branch vertex
$y_x \in B(T)$ such that $(V(P_T[x, y_x]) \setminus \{y_x\}) \cap B(T) = \emptyset$. -/
theorem existsUnique_nearestBranch {T : SimpleGraph V} (hT : T.IsTree)
    (hB : T.branchVertexSet.Nonempty) {x : V} (hx : T.IsLeaf x) :
    ∃! b : V, T.IsBranchVertex b ∧
      ∀ w ∈ (hT.uniquePath x b).support, w ≠ b → ¬ T.IsBranchVertex w := by
  obtain ⟨b₀, hb₀⟩ := hB
  obtain ⟨b, hbB, _, hbmin⟩ := exists_nearestBranch_on_path hT hb₀
  refine ⟨b, ⟨hbB, hbmin⟩, fun b' ⟨hb'B, hb'min⟩ ↦ ?_⟩
  by_contra hne
  have hxne_b : x ≠ b := fun h ↦ hbB.not_isLeaf (h ▸ hx)
  have hxne_b' : x ≠ b' := fun h ↦ hb'B.not_isLeaf (h ▸ hx)
  have hnb_eq : firstNeighbor hT x b = firstNeighbor hT x b' := by
    have h1 := firstNeighbor_adj hT hxne_b
    have h2 := firstNeighbor_adj hT hxne_b'
    obtain ⟨u, _, hu_uniq⟩ := hx
    exact (hu_uniq _ h1).trans (hu_uniq _ h2).symm
  classical
  have hcomm_fin : ((hT.uniquePath x b).support.filter
      (· ∈ (hT.uniquePath x b').support)).toFinset.Nonempty :=
    ⟨x, by simp⟩
  obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image _ (fun z ↦ T.dist x z) hcomm_fin
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hw_mem
  have hw_b : w ∈ (hT.uniquePath x b).support := hw_mem.1
  have hw_b' : w ∈ (hT.uniquePath x b').support := hw_mem.2
  have hwx : w ≠ x := by
    intro h
    have hfn_mem : firstNeighbor hT x b ∈
        ((hT.uniquePath x b).support.filter (· ∈ (hT.uniquePath x b').support)).toFinset := by
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨firstNeighbor_mem_support hT hxne_b,
        hnb_eq ▸ firstNeighbor_mem_support hT hxne_b'⟩
    have hle := hw_max _ hfn_mem
    rw [h, dist_self] at hle
    have hpos : 0 < T.dist x (firstNeighbor hT x b) := by
      rw [← T.vertexLength_def]
      exact hT.vertexLength_pos_of_ne (firstNeighbor_adj hT hxne_b).ne'
    omega
  by_cases hwb : w = b
  · exact hb'min b (hwb ▸ hw_b') (Ne.symm hne) hbB
  · by_cases hwb' : w = b'
    · exact hbmin b' (hwb' ▸ hw_b) hne hb'B
    · let u₁ := firstNeighbor hT w x
      let u₂ := firstNeighbor hT w b
      let u₃ := firstNeighbor hT w b'
      have h1 : T.Adj w u₁ := firstNeighbor_adj hT hwx
      have h2 : T.Adj w u₂ := firstNeighbor_adj hT hwb
      have h3 : T.Adj w u₃ := firstNeighbor_adj hT hwb'
      have hd1 : T.dist x u₁ + 1 = T.dist x w := by
        have := hT.vertexLength_treeParent_add_one hwx
        simpa [u₁, firstNeighbor_def, T.vertexLength_def] using this
      have hu2_xb : u₂ ∈ (hT.uniquePath x b).support :=
        mem_uniquePath_of_mem_split hT hw_b (firstNeighbor_mem_support hT hwb)
      have hu3_xb' : u₃ ∈ (hT.uniquePath x b').support :=
        mem_uniquePath_of_mem_split hT hw_b' (firstNeighbor_mem_support hT hwb')
      have hd2 : T.dist x u₂ = T.dist x w + 1 := by
        have hdist := hT.dist_add_dist_eq_of_mem_uniquePath_support hw_b
        have hdist2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hu2_xb
        have hdist_wu2 := hT.dist_add_dist_eq_of_mem_uniquePath_support
          (firstNeighbor_mem_support hT hwb)
        have h12 : T.dist w u₂ = 1 := dist_eq_one_iff_adj.mpr h2
        change T.dist w u₂ + T.dist u₂ b = T.dist w b at hdist_wu2
        omega
      have hd3 : T.dist x u₃ = T.dist x w + 1 := by
        have hdist := hT.dist_add_dist_eq_of_mem_uniquePath_support hw_b'
        have hdist3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hu3_xb'
        have hdist_wu3 := hT.dist_add_dist_eq_of_mem_uniquePath_support
          (firstNeighbor_mem_support hT hwb')
        have h13 : T.dist w u₃ = 1 := dist_eq_one_iff_adj.mpr h3
        change T.dist w u₃ + T.dist u₃ b' = T.dist w b' at hdist_wu3
        omega
      have h12 : u₁ ≠ u₂ := by intro h; rw [h] at hd1; omega
      have h13 : u₁ ≠ u₃ := by intro h; rw [h] at hd1; omega
      have h23 : u₂ ≠ u₃ := by
        intro h
        have hu2_xb' : u₂ ∈ (hT.uniquePath x b').support := h ▸ hu3_xb'
        have hle := hw_max u₂ (by simp [hu2_xb, hu2_xb'])
        omega
      exact hbmin w hw_b hwb ⟨u₁, u₂, u₃, h1, h2, h3, h12, h13, h23⟩

/-- **Definition 3.4** ($y_x$): for a leaf `x` of a tree `T` with `B(T) ≠ ∅`,
`nearestBranch hT hB x hx` is the unique branch vertex $y_x \in B(T)$ with
$(V(P_T[x, y_x]) \setminus \{y_x\}) \cap B(T) = \emptyset$. -/
noncomputable def nearestBranch {T : SimpleGraph V} (hT : T.IsTree)
    (hB : T.branchVertexSet.Nonempty) (x : V) (hx : T.IsLeaf x) : V :=
  (existsUnique_nearestBranch hT hB hx).choose

/-- `nearestBranch hT hB x hx` is a branch vertex of `T`. -/
theorem nearestBranch_isBranchVertex {T : SimpleGraph V} (hT : T.IsTree)
    (hB : T.branchVertexSet.Nonempty) {x : V} (hx : T.IsLeaf x) :
    T.IsBranchVertex (nearestBranch hT hB x hx) :=
  (existsUnique_nearestBranch hT hB hx).choose_spec.1.1

/-- No vertex of $P_T[x, y_x] \setminus \{y_x\}$ is a branch vertex of `T`. -/
theorem not_isBranchVertex_of_mem_uniquePath_nearestBranch {T : SimpleGraph V} (hT : T.IsTree)
    (hB : T.branchVertexSet.Nonempty) {x : V} (hx : T.IsLeaf x) {w : V}
    (hw : w ∈ (hT.uniquePath x (nearestBranch hT hB x hx)).support)
    (hwb : w ≠ nearestBranch hT hB x hx) : ¬ T.IsBranchVertex w :=
  (existsUnique_nearestBranch hT hB hx).choose_spec.1.2 w hw hwb

/-- Uniqueness characterization of `nearestBranch`. -/
theorem nearestBranch_eq_of_isBranchVertex {T : SimpleGraph V} (hT : T.IsTree)
    (hB : T.branchVertexSet.Nonempty) {x b : V} (hx : T.IsLeaf x) (hb : T.IsBranchVertex b)
    (hmin : ∀ w ∈ (hT.uniquePath x b).support, w ≠ b → ¬ T.IsBranchVertex w) :
    nearestBranch hT hB x hx = b :=
  ((existsUnique_nearestBranch hT hB hx).choose_spec.2 b ⟨hb, hmin⟩).symm

/-- **Definition 3.4**: the vertex set of the reducible stem $R\_Stem(T)$, obtained from `V` by
deleting $V(P_T[x, y_x]) \setminus \{y_x\}$ for every leaf $x \in L(T)$. -/
noncomputable def reducibleStemVerts {T : SimpleGraph V} [Fintype V] (hT : T.IsTree)
    (hB : T.branchVertexSet.Nonempty) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦
    ∀ (x : V) (hx : T.IsLeaf x),
      v ∈ (hT.uniquePath x (nearestBranch hT hB x hx)).support →
        v = nearestBranch hT hB x hx

/-- Membership characterization of `reducibleStemVerts`. -/
@[scoped simp] theorem mem_reducibleStemVerts_iff {T : SimpleGraph V} [Fintype V] (hT : T.IsTree)
    (hB : T.branchVertexSet.Nonempty) {v : V} :
    v ∈ reducibleStemVerts hT hB ↔
      ∀ (x : V) (hx : T.IsLeaf x),
        v ∈ (hT.uniquePath x (nearestBranch hT hB x hx)).support →
          v = nearestBranch hT hB x hx := by
  classical
  simp [reducibleStemVerts]

/-- **Definition 3.4**: order $|V(R\_Stem(T))|$ of the reducible stem of `T` (set to `0` when
$B(T) = \emptyset$). -/
noncomputable def reducibleStemCard {T : SimpleGraph V} [Fintype V] (hT : T.IsTree) : ℕ := by
  classical
  exact if hB : T.branchVertexSet.Nonempty then (reducibleStemVerts hT hB).card else 0

/-- When $B(T) \neq \emptyset$, `reducibleStemCard hT` equals `(reducibleStemVerts hT hB).card`. -/
@[simp] theorem reducibleStemCard_eq {T : SimpleGraph V} [Fintype V] (hT : T.IsTree)
    (hB : T.branchVertexSet.Nonempty) :
    reducibleStemCard hT = (reducibleStemVerts hT hB).card := by
  classical
  unfold reducibleStemCard
  simp [hB]

/-- A spanning tree `T` of `G` is **optimal** if it satisfies conditions (C1) and (C2) of
Section 4:
- (C1) `|L(T)|` is as small as possible among all spanning trees of `G`;
- (C2) `|V(R_Stem(T))|` is as large as possible subject to (C1). -/
def OptimalSpanningTree (G T : SimpleGraph V) [Fintype V] : Prop :=
  ∃ hT : T.IsTree,
    T ≤ G ∧
    (∀ T' : SimpleGraph V, T' ≤ G → T'.IsTree → T.leafFinset.card ≤ T'.leafFinset.card) ∧
    (∀ T' : SimpleGraph V, T' ≤ G → (hT' : T'.IsTree) →
      T'.leafFinset.card = T.leafFinset.card →
      reducibleStemCard hT' ≤ reducibleStemCard hT)

/-- Definitional unfolding of `OptimalSpanningTree`. -/
theorem optimalSpanningTree_def (G T : SimpleGraph V) [Fintype V] :
    OptimalSpanningTree G T =
      (∃ hT : T.IsTree,
        T ≤ G ∧
        (∀ T' : SimpleGraph V, T' ≤ G → T'.IsTree → T.leafFinset.card ≤ T'.leafFinset.card) ∧
        (∀ T' : SimpleGraph V, T' ≤ G → (hT' : T'.IsTree) →
          T'.leafFinset.card = T.leafFinset.card →
          reducibleStemCard hT' ≤ reducibleStemCard hT)) := by
  unfold OptimalSpanningTree; rfl

/-- Every finite connected graph admits an optimal spanning tree satisfying (C1) and (C2). -/
theorem exists_optimalSpanningTree {G : SimpleGraph V} [Fintype V] (hG : G.Connected) :
    ∃ T : SimpleGraph V, OptimalSpanningTree G T := by
  classical
  let trees : Finset (SimpleGraph V) :=
    Finset.univ.filter fun T : SimpleGraph V ↦ T ≤ G ∧ T.IsTree
  have htrees_ne : trees.Nonempty := by
    obtain ⟨T₀, hle, hT₀⟩ := hG.exists_isTree_le
    exact ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle, hT₀⟩⟩
  obtain ⟨T₁, hT₁_mem, hT₁_min⟩ :=
    Finset.exists_min_image trees (fun T ↦ T.leafFinset.card) htrees_ne
  let minTrees : Finset (SimpleGraph V) :=
    trees.filter fun T ↦ T.leafFinset.card = T₁.leafFinset.card
  have hmin_ne : minTrees.Nonempty :=
    ⟨T₁, Finset.mem_filter.mpr ⟨hT₁_mem, rfl⟩⟩
  let stemVal : SimpleGraph V → ℕ := fun T ↦
    if h : T.IsTree then reducibleStemCard h else 0
  obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image minTrees stemVal hmin_ne
  have hT_filt := Finset.mem_filter.mp hT_mem
  have hT_prop := (Finset.mem_filter.mp hT_filt.1).2
  have hT_card : T.leafFinset.card = T₁.leafFinset.card := hT_filt.2
  refine ⟨T, hT_prop.2, hT_prop.1, fun T' hle' hT' ↦ ?_, fun T' hle' hT' hcard' ↦ ?_⟩
  · rw [hT_card]
    exact hT₁_min T' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle', hT'⟩)
  · have hmem' : T' ∈ minTrees :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle', hT'⟩,
        hcard'.trans hT_card⟩
    have hle := hT_max T' hmem'
    simpa [stemVal, hT', hT_prop.2] using hle

end TreeDefs

end Papers.arxiv_2201_01043
