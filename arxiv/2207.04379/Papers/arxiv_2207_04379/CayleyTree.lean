module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, I. A. Sattarov, and
   A. M. Tukhtabaev, "Periodic points of a p-adic operator and their p-adic Gibbs measures",
   arXiv:2207.04379 (v1), https://arxiv.org/abs/2207.04379. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.GroupTheory.GeometricGroupTheory.InvolutionCayleyTree
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Cayley Trees of Order $k \ge 1$

This module formalizes Cayley trees $\Gamma^k = (V, L)$ of order $k \ge 1$ for
`arXiv:2207.04379v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Cayley tree definition, spheres, balls, and direct successors**:
   `IsCayleyTree`, spheres `cayleySphere` ($W_n$), closed balls `cayleyBall` ($V_n$), direct
   successors `directSuccessors` ($S(x)$), successor cardinalities `ncard_directSuccessors_root`
   and `ncard_directSuccessors_of_ne`, and the constant finite-product formula
   `finprod_directSuccessors_const`.
2. **Ball, sphere, and successor finiteness (`Finset` API) & rooted tree properties**:
   `finite_cayleyBall`, `finite_cayleySphere`, `cayleyBallFinset`, `cayleySphereFinset`,
   `directSuccessorsFinset`, `infinite_of_isCayleyTree`, `directSuccessors_eq_children`, and
   `existsUnique_parent_of_dist_eq_succ`.
3. **Canonical free-product Cayley tree model and $G_{k+1}^{(2)}$ parity**:
   `isCayleyTree_involutionCayleyTree` on `SimpleGraph.involutionCayleyTree (Fin (k + 1))`
   over `Group.InvolutionFreeProduct (Fin (k + 1))`, together with the root-distance parity
   characterizations `even_dist_involutionCayleyTree_one_iff` and
   `even_dist_involutionCayleyTree_mul_left_iff` for `Group.evenParitySubgroup (Fin (k + 1))`.

## Main declarations

- `Papers.arxiv_2207_04379.IsCayleyTree`, `Papers.arxiv_2207_04379.cayleySphere`,
  `Papers.arxiv_2207_04379.cayleyBall`, `Papers.arxiv_2207_04379.directSuccessors`,
  `Papers.arxiv_2207_04379.directSuccessors_root_eq_neighborSet`,
  `Papers.arxiv_2207_04379.ncard_directSuccessors_root`,
  `Papers.arxiv_2207_04379.ncard_directSuccessors_of_ne`,
  `Papers.arxiv_2207_04379.finprod_directSuccessors_const`.
- `Papers.arxiv_2207_04379.finite_cayleyBall`,
  `Papers.arxiv_2207_04379.finite_cayleySphere`,
  `Papers.arxiv_2207_04379.cayleyBallFinset`,
  `Papers.arxiv_2207_04379.cayleySphereFinset`,
  `Papers.arxiv_2207_04379.cayleySphereFinset_subset_cayleyBallFinset`,
  `Papers.arxiv_2207_04379.exists_dist_eq_one_of_isCayleyTree`,
  `Papers.arxiv_2207_04379.exists_dist_eq_two_of_isCayleyTree`.
- `Papers.arxiv_2207_04379.infinite_of_isCayleyTree`,
  `Papers.arxiv_2207_04379.directSuccessors_eq_children`,
  `Papers.arxiv_2207_04379.directSuccessorsFinset`,
  `Papers.arxiv_2207_04379.card_directSuccessorsFinset_of_ne`,
  `Papers.arxiv_2207_04379.existsUnique_parent_of_dist_eq_succ`.
- `Papers.arxiv_2207_04379.isCayleyTree_involutionCayleyTree`,
  `Papers.arxiv_2207_04379.even_dist_involutionCayleyTree_one_iff`,
  `Papers.arxiv_2207_04379.even_dist_involutionCayleyTree_mul_left_iff`.

## Source correspondence

- `main.tex` (`arXiv:2207.04379v1`, §4.1, lines 517–529):
  `IsCayleyTree`, `infinite_of_isCayleyTree`, `cayleySphere`, `cayleyBall`, `directSuccessors`,
  `directSuccessors_eq_children`, `directSuccessors_root_eq_neighborSet`,
  `ncard_directSuccessors_root`, `ncard_directSuccessors_of_ne`, `finite_cayleyBall`,
  `finite_cayleySphere`, `cayleyBallFinset`, `cayleySphereFinset`, `directSuccessorsFinset`,
  `existsUnique_parent_of_dist_eq_succ`, `isCayleyTree_involutionCayleyTree`.
- `main.tex` (`arXiv:2207.04379v1`, §4.2–§4.3, lines 587–588, 647):
  `even_dist_involutionCayleyTree_one_iff`, `even_dist_involutionCayleyTree_mul_left_iff`.

## Source formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_04379

/-! ### Cayley tree $\Gamma^k = (V, L)$ of order $k \ge 1$ -/

section CayleyTree

/-- A simple graph $G$ is a Cayley tree of order $k \ge 1$ when $1 \le k$, $G$ is a tree, and
every vertex of $G$ has degree $k + 1$. -/
def IsCayleyTree {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (k : ℕ) : Prop :=
  1 ≤ k ∧ G.IsTree ∧ G.IsRegularOfDegree (k + 1)

/-- Definitional unfolding of `IsCayleyTree`. -/
theorem isCayleyTree_def {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (k : ℕ) :
    IsCayleyTree G k ↔ 1 ≤ k ∧ G.IsTree ∧ G.IsRegularOfDegree (k + 1) := by rfl

@[simp, grind =]
theorem isCayleyTree_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ} :
    IsCayleyTree G k ↔ 1 ≤ k ∧ G.IsTree ∧ G.IsRegularOfDegree (k + 1) := by rfl

/-- The sphere $W_n = \{x \in V \mid d(x_0, x) = n\}$ of radius $n$ around $x_0$ in $G$. -/
def cayleySphere {V : Type*} (G : SimpleGraph V) (x₀ : V) (n : ℕ) : Set V :=
  {x | G.dist x₀ x = n}

/-- Definitional unfolding of `cayleySphere`. -/
theorem cayleySphere_def {V : Type*} (G : SimpleGraph V) (x₀ : V) (n : ℕ) :
    cayleySphere G x₀ n = {x | G.dist x₀ x = n} := by rfl

@[simp, grind =]
theorem mem_cayleySphere_iff {V : Type*} {G : SimpleGraph V} {x₀ x : V} {n : ℕ} :
    x ∈ cayleySphere G x₀ n ↔ G.dist x₀ x = n := by rfl

/-- The closed ball $V_n = \{x \in V \mid d(x_0, x) \le n\}$ of radius $n$ around $x_0$ in $G$. -/
def cayleyBall {V : Type*} (G : SimpleGraph V) (x₀ : V) (n : ℕ) : Set V :=
  {x | G.dist x₀ x ≤ n}

/-- Definitional unfolding of `cayleyBall`. -/
theorem cayleyBall_def {V : Type*} (G : SimpleGraph V) (x₀ : V) (n : ℕ) :
    cayleyBall G x₀ n = {x | G.dist x₀ x ≤ n} := by rfl

@[simp, grind =]
theorem mem_cayleyBall_iff {V : Type*} {G : SimpleGraph V} {x₀ x : V} {n : ℕ} :
    x ∈ cayleyBall G x₀ n ↔ G.dist x₀ x ≤ n := by rfl

/-- Every sphere $W_n$ is contained in the closed ball $V_n$. -/
@[simp]
theorem cayleySphere_subset_cayleyBall {V : Type*} (G : SimpleGraph V) (x₀ : V) (n : ℕ) :
    cayleySphere G x₀ n ⊆ cayleyBall G x₀ n :=
  fun _ hx ↦ hx.le

/-- The set $S(x) = \{y \in V \mid x \sim y \wedge d(x_0, y) = d(x_0, x) + 1\}$ of direct
successors of $x$ relative to the root $x_0$. -/
def directSuccessors {V : Type*} (G : SimpleGraph V) (x₀ x : V) : Set V :=
  {y | G.Adj x y ∧ G.dist x₀ y = G.dist x₀ x + 1}

/-- Definitional unfolding of `directSuccessors`. -/
theorem directSuccessors_def {V : Type*} (G : SimpleGraph V) (x₀ x : V) :
    directSuccessors G x₀ x = {y | G.Adj x y ∧ G.dist x₀ y = G.dist x₀ x + 1} := by rfl

@[simp, grind =]
theorem mem_directSuccessors_iff {V : Type*} {G : SimpleGraph V} {x₀ x y : V} :
    y ∈ directSuccessors G x₀ x ↔ G.Adj x y ∧ G.dist x₀ y = G.dist x₀ x + 1 := by rfl

/-- Every direct successor of $x$ is a neighbor of $x$ in $G$. -/
theorem directSuccessors_subset_neighborSet {V : Type*} (G : SimpleGraph V) (x₀ x : V) :
    directSuccessors G x₀ x ⊆ G.neighborSet x :=
  fun _ hy ↦ hy.1

/-- In a locally finite graph, every vertex has finitely many direct successors. -/
theorem finite_directSuccessors {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (x₀ x : V) :
    (directSuccessors G x₀ x).Finite :=
  (Set.toFinite (G.neighborSet x)).subset (directSuccessors_subset_neighborSet G x₀ x)

/-- At the root $x_0$, the set of direct successors $S(x_0)$ coincides with the full neighbor set
of $x_0$. -/
theorem directSuccessors_root_eq_neighborSet {V : Type*} (G : SimpleGraph V) (x₀ : V) :
    directSuccessors G x₀ x₀ = G.neighborSet x₀ := by
  ext y
  simp only [mem_directSuccessors_iff, SimpleGraph.dist_self, zero_add,
    SimpleGraph.dist_eq_one_iff_adj, SimpleGraph.mem_neighborSet, and_self]

/-- On a Cayley tree of order $k$, the root $x_0$ has $k + 1$ direct successors. -/
theorem ncard_directSuccessors_root {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) :
    (directSuccessors G x₀ x₀).ncard = k + 1 := by
  rw [directSuccessors_root_eq_neighborSet, SimpleGraph.ncard_neighborSet, hG.2.2 x₀]

/-- On a Cayley tree of order $k$, every non-root vertex $x \neq x_0$ has exactly $k$ direct
successors. -/
theorem ncard_directSuccessors_of_ne {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) {x₀ x : V} (hx : x ≠ x₀) :
    (directSuccessors G x₀ x).ncard = k := by
  classical
  obtain ⟨_, hTree, hReg⟩ := hG
  obtain ⟨w, hw_path, hw_len⟩ := hTree.connected.exists_path_of_dist x₀ x
  have hw_nil : ¬w.Nil := SimpleGraph.Walk.not_nil_of_ne hx.symm
  set p := w.penultimate
  have hpx : G.Adj p x := w.adj_penultimate hw_nil
  have hp_supp : p ∈ w.support := w.getVert_mem_support (w.length - 1)
  have hdist_p : G.dist x₀ x = G.dist x₀ p + 1 := by
    obtain ⟨w₀, hw₀_path, hw₀_len⟩ := hTree.connected.exists_path_of_dist x₀ p
    have hw_eq := hTree.isAcyclic.path_concat hw₀_path hw_path hpx hp_supp
    have hlen := congrArg SimpleGraph.Walk.length hw_eq
    rw [SimpleGraph.Walk.length_concat, hw_len, hw₀_len] at hlen
    exact hlen
  have hnot_mem : p ∉ directSuccessors G x₀ x := by
    rw [mem_directSuccessors_iff]
    rintro ⟨_, hp2⟩
    omega
  have hnbr_eq : G.neighborSet x = insert p (directSuccessors G x₀ x) := by
    ext y
    simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, mem_directSuccessors_iff]
    refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim (fun hy ↦ hy ▸ hpx.symm) (fun hy ↦ hy.1)⟩
    rcases hTree.dist_eq_dist_add_one_of_adj x₀ hadj with hup | hdown
    · left
      obtain ⟨q, hq_path, hq_len⟩ := hTree.connected.exists_path_of_dist x₀ y
      have hx_not_q : x ∉ q.support := by
        intro hxq
        have hle := SimpleGraph.dist_le (q.takeUntil x hxq)
        have hlt := q.length_takeUntil_le_length hxq
        omega
      have hq_concat := hTree.existsUnique_path x₀ x |>.unique
        (hq_path.concat hx_not_q hadj.symm) hw_path
      simpa [p] using congrArg SimpleGraph.Walk.penultimate hq_concat
    · exact Or.inr ⟨hadj, hdown⟩
  have hcard : (G.neighborSet x).ncard = k + 1 := by
    rw [SimpleGraph.ncard_neighborSet, hReg x]
  rw [hnbr_eq, Set.ncard_insert_of_notMem hnot_mem (finite_directSuccessors G x₀ x)] at hcard
  omega

/-- For any function $f : V \to M$ taking a constant value $c$ on the direct successors $S(x)$ of
a non-root vertex $x \neq x_0$ on a Cayley tree of order $k$, the finite product
$\prod_{y \in S(x)} f(y)$ equals $c^k$. -/
theorem finprod_directSuccessors_const {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) {x₀ x : V} (hx : x ≠ x₀) {M : Type*} [CommMonoid M]
    {f : V → M} {c : M} (hf : ∀ y ∈ directSuccessors G x₀ x, f y = c) :
    (∏ᶠ y ∈ directSuccessors G x₀ x, f y) = c ^ k := by
  have hfin := finite_directSuccessors G x₀ x
  have hcard : hfin.toFinset.card = k := by
    rw [← Set.ncard_coe_finset, hfin.coe_toFinset, ncard_directSuccessors_of_ne hG hx]
  rw [finprod_mem_eq_finite_toFinset_prod f hfin,
    Finset.prod_congr rfl (fun y hy ↦ hf y (hfin.mem_toFinset.mp hy)),
    Finset.prod_const, hcard]

/-- Every closed ball $V_n$ in a locally finite Cayley tree is finite. -/
theorem finite_cayleyBall {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) : (cayleyBall G x₀ n).Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton x₀).subset fun x hx ↦ ?_
    rw [mem_cayleyBall_iff, Nat.le_zero, hG.2.1.connected.dist_eq_zero_iff] at hx
    exact hx.symm
  | succ n ih =>
    refine (ih.union (ih.biUnion fun y _ ↦ Set.toFinite (G.neighborSet y))).subset
      fun x hx ↦ ?_
    rw [mem_cayleyBall_iff] at hx
    by_cases hle : G.dist x₀ x ≤ n
    · exact Or.inl hle
    · have hdist : G.dist x₀ x = n + 1 := by omega
      obtain ⟨w, hw⟩ := hG.2.1.connected.exists_walk_length_eq_dist x₀ x
      have hex : ∃ y, G.Adj x y ∧ ∃ q : G.Walk y x₀, q.length = n := by
        suffices ∀ r : G.Walk x x₀, r.length = n + 1 →
            ∃ y, G.Adj x y ∧ ∃ q : G.Walk y x₀, q.length = n from
          this w.reverse (by rw [SimpleGraph.Walk.length_reverse, hw, hdist])
        rintro (_ | ⟨hadj, q⟩) hlen
        · simp at hlen
        · exact ⟨_, hadj, q, by simpa using hlen⟩
      obtain ⟨y, hadj, q, hq⟩ := hex
      refine Or.inr (Set.mem_iUnion₂.mpr ⟨y, ?_, hadj.symm⟩)
      rw [mem_cayleyBall_iff]
      calc G.dist x₀ y ≤ q.reverse.length := SimpleGraph.dist_le q.reverse
        _ = q.length := SimpleGraph.Walk.length_reverse q
        _ = n := hq

/-- Every sphere $W_n$ in a locally finite Cayley tree is finite. -/
theorem finite_cayleySphere {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) : (cayleySphere G x₀ n).Finite :=
  (finite_cayleyBall hG x₀ n).subset (cayleySphere_subset_cayleyBall G x₀ n)

/-- The finite closed ball $V_n$ as a `Finset V` on a locally finite Cayley tree. -/
noncomputable def cayleyBallFinset {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) : Finset V :=
  (finite_cayleyBall hG x₀ n).toFinset

/-- Definitional unfolding of `cayleyBallFinset`. -/
theorem cayleyBallFinset_def {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) :
    cayleyBallFinset hG x₀ n = (finite_cayleyBall hG x₀ n).toFinset := by rfl

@[simp, norm_cast]
theorem coe_cayleyBallFinset {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) :
    (cayleyBallFinset hG x₀ n : Set V) = cayleyBall G x₀ n :=
  (finite_cayleyBall hG x₀ n).coe_toFinset

@[simp, grind =]
theorem mem_cayleyBallFinset_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    {hG : IsCayleyTree G k} {x₀ x : V} {n : ℕ} :
    x ∈ cayleyBallFinset hG x₀ n ↔ G.dist x₀ x ≤ n := by
  simp [cayleyBallFinset]

/-- The finite sphere $W_n$ as a `Finset V` on a locally finite Cayley tree. -/
noncomputable def cayleySphereFinset {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) : Finset V :=
  (finite_cayleySphere hG x₀ n).toFinset

/-- Definitional unfolding of `cayleySphereFinset`. -/
theorem cayleySphereFinset_def {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) :
    cayleySphereFinset hG x₀ n = (finite_cayleySphere hG x₀ n).toFinset := by rfl

@[simp, norm_cast]
theorem coe_cayleySphereFinset {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) :
    (cayleySphereFinset hG x₀ n : Set V) = cayleySphere G x₀ n :=
  (finite_cayleySphere hG x₀ n).coe_toFinset

@[simp, grind =]
theorem mem_cayleySphereFinset_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    {hG : IsCayleyTree G k} {x₀ x : V} {n : ℕ} :
    x ∈ cayleySphereFinset hG x₀ n ↔ G.dist x₀ x = n := by
  simp [cayleySphereFinset]

/-- Every finite sphere $W_n$ is a subset of the finite closed ball $V_n$. -/
@[simp]
theorem cayleySphereFinset_subset_cayleyBallFinset {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) :
    cayleySphereFinset hG x₀ n ⊆ cayleyBallFinset hG x₀ n := by
  intro x hx
  rw [mem_cayleyBallFinset_iff]
  exact (mem_cayleySphereFinset_iff.mp hx).le

/-- On a Cayley tree of order $k$, every vertex $x_0$ admits a neighbor at distance $1$. -/
theorem exists_dist_eq_one_of_isCayleyTree {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) :
    ∃ x₁ : V, G.dist x₀ x₁ = 1 := by
  have hpos : 0 < G.degree x₀ := by
    rw [hG.2.2 x₀]
    omega
  obtain ⟨x₁, hadj⟩ := (G.degree_pos_iff_exists_adj x₀).mp hpos
  exact ⟨x₁, SimpleGraph.dist_eq_one_iff_adj.mpr hadj⟩

/-- On a Cayley tree of order $k$, every vertex $x_0$ admits a vertex at distance $2$. -/
theorem exists_dist_eq_two_of_isCayleyTree {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) :
    ∃ x₂ : V, G.dist x₀ x₂ = 2 := by
  obtain ⟨x₁, hd1⟩ := exists_dist_eq_one_of_isCayleyTree hG x₀
  have hx₁_ne : x₁ ≠ x₀ := by
    rintro rfl
    simp at hd1
  have hpos : 0 < (directSuccessors G x₀ x₁).ncard := by
    rw [ncard_directSuccessors_of_ne hG hx₁_ne]
    exact hG.1
  obtain ⟨x₂, hx₂⟩ := (Set.ncard_pos (finite_directSuccessors G x₀ x₁)).mp hpos
  exact ⟨x₂, by rw [hx₂.2, hd1]⟩

/-- Every locally finite Cayley tree of order $k \ge 1$ has infinitely many vertices. -/
theorem infinite_of_isCayleyTree {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) : Infinite V := by
  obtain ⟨x₀⟩ := hG.2.1.connected.nonempty
  obtain ⟨x₁, hd1⟩ := exists_dist_eq_one_of_isCayleyTree hG x₀
  have hne : x₁ ≠ x₀ := by
    rintro rfl
    simp at hd1
  have : Nontrivial V := ⟨⟨x₁, x₀, hne⟩⟩
  have hk := hG.1
  have hnt : G.HasNoTerminalVertices := by
    rw [SimpleGraph.hasNoTerminalVertices_def]
    intro v
    rw [SimpleGraph.isTerminalVertex_def]
    rintro ⟨u, _, huniq⟩
    have hsub : G.neighborFinset v ⊆ {u} := by
      intro w hw
      rw [Finset.mem_singleton]
      exact huniq w ((G.mem_neighborFinset v w).mp hw)
    have hcard : G.degree v ≤ 1 := by
      rw [← G.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans (Finset.card_singleton u).le
    have hdeg := hG.2.2 v
    omega
  exact hG.2.1.infinite_of_hasNoTerminalVertices hnt

/-- On any tree $G$, the direct successors $S(x)$ relative to $x_0$ coincide with the rooted
tree children `hG.children x₀ x`. -/
theorem directSuccessors_eq_children {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (x₀ x : V) :
    directSuccessors G x₀ x = hG.children x₀ x := by
  ext y
  rw [mem_directSuccessors_iff, hG.mem_children_iff, hG.isChild_iff_adj_and_dist_eq]

/-- The finite set of direct successors $S(x)$ of $x$ relative to $x_0$ in a locally finite
graph. -/
noncomputable def directSuccessorsFinset {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (x₀ x : V) : Finset V :=
  (finite_directSuccessors G x₀ x).toFinset

/-- Definitional unfolding of `directSuccessorsFinset`. -/
theorem directSuccessorsFinset_def {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (x₀ x : V) :
    directSuccessorsFinset G x₀ x = (finite_directSuccessors G x₀ x).toFinset := by rfl

@[simp, norm_cast]
theorem coe_directSuccessorsFinset {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (x₀ x : V) :
    (directSuccessorsFinset G x₀ x : Set V) = directSuccessors G x₀ x :=
  (finite_directSuccessors G x₀ x).coe_toFinset

@[simp, grind =]
theorem mem_directSuccessorsFinset_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {x₀ x y : V} :
    y ∈ directSuccessorsFinset G x₀ x ↔ G.Adj x y ∧ G.dist x₀ y = G.dist x₀ x + 1 := by
  rw [directSuccessorsFinset_def, (finite_directSuccessors G x₀ x).mem_toFinset,
    mem_directSuccessors_iff]

/-- On a Cayley tree of order $k$, every non-root vertex $x \neq x_0$ has $k$ direct
successors in `directSuccessorsFinset`. -/
theorem card_directSuccessorsFinset_of_ne {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) {x₀ x : V} (hx : x ≠ x₀) :
    (directSuccessorsFinset G x₀ x).card = k := by
  rw [← Set.ncard_coe_finset, coe_directSuccessorsFinset, ncard_directSuccessors_of_ne hG hx]

/-- On a Cayley tree, every vertex $y$ at distance $n + 1$ from $x_0$ has a unique parent $x$ at
distance $n$ from $x_0$ with $y \in S(x)$. -/
theorem existsUnique_parent_of_dist_eq_succ {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) {n : ℕ} {y : V} (hy : G.dist x₀ y = n + 1) :
    ∃! x : V, G.dist x₀ x = n ∧ y ∈ directSuccessors G x₀ x := by
  have hy_ne : y ≠ x₀ := by
    rintro rfl
    simp at hy
  have hchild : hG.2.1.IsChild x₀ (hG.2.1.treeParent x₀ y) y :=
    hG.2.1.isChild_treeParent hy_ne
  obtain ⟨hadj, hdist⟩ := hG.2.1.isChild_iff_adj_and_dist_eq.mp hchild
  refine ⟨hG.2.1.treeParent x₀ y, ⟨by omega, mem_directSuccessors_iff.mpr ⟨hadj, hdist⟩⟩, ?_⟩
  rintro x' ⟨_, hx'⟩
  exact (hG.2.1.isChild_iff_adj_and_dist_eq.mpr (mem_directSuccessors_iff.mp hx')).unique_parent
    hchild

/-- For every $k \ge 1$, the canonical free-product Cayley tree
`SimpleGraph.involutionCayleyTree (Fin (k + 1))` on `Group.InvolutionFreeProduct (Fin (k + 1))`
is a Cayley tree of order $k$. -/
theorem isCayleyTree_involutionCayleyTree {k : ℕ} (hk : 1 ≤ k) :
    IsCayleyTree (SimpleGraph.involutionCayleyTree (Fin (k + 1))) k := by
  refine ⟨hk, SimpleGraph.isTree_involutionCayleyTree (Fin (k + 1)), ?_⟩
  simpa using SimpleGraph.isRegularOfDegree_involutionCayleyTree (α := Fin (k + 1))

/-- Distance from the root $1$ in `SimpleGraph.involutionCayleyTree (Fin (k + 1))` is even iff
$w$ belongs to the index-$2$ parity subgroup $G_{k+1}^{(2)}$ (`Group.evenParitySubgroup`). -/
theorem even_dist_involutionCayleyTree_one_iff (k : ℕ)
    (w : Group.InvolutionFreeProduct (Fin (k + 1))) :
    Even ((SimpleGraph.involutionCayleyTree (Fin (k + 1))).dist 1 w) ↔
      w ∈ Group.evenParitySubgroup (Fin (k + 1)) := by
  rw [SimpleGraph.dist_involutionCayleyTree_eq_wordLen, inv_one, one_mul,
    Group.mem_evenParitySubgroup_iff_even_wordLen]

/-- Left multiplication by elements of $G_{k+1}^{(2)}$ (`Group.evenParitySubgroup (Fin (k + 1))`)
preserves the parity of root distance in `SimpleGraph.involutionCayleyTree (Fin (k + 1))`. -/
theorem even_dist_involutionCayleyTree_mul_left_iff {k : ℕ}
    {g : Group.InvolutionFreeProduct (Fin (k + 1))}
    (hg : g ∈ Group.evenParitySubgroup (Fin (k + 1)))
    (w : Group.InvolutionFreeProduct (Fin (k + 1))) :
    Even ((SimpleGraph.involutionCayleyTree (Fin (k + 1))).dist 1 (g * w)) ↔
      Even ((SimpleGraph.involutionCayleyTree (Fin (k + 1))).dist 1 w) := by
  rw [even_dist_involutionCayleyTree_one_iff, even_dist_involutionCayleyTree_one_iff]
  exact (Group.evenParitySubgroup (Fin (k + 1))).mul_mem_cancel_left hg

end CayleyTree

end Papers.arxiv_2207_04379
