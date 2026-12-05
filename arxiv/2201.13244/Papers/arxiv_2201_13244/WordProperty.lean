module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Lucchini, "A generalization of a
   question asked by B. H. Neumann", arXiv:2201.13244, https://arxiv.org/abs/2201.13244.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.KovariSosTuran
public import PaperLib.GroupTheory.Commutator.VerbalProbability.Basic

import PaperLib.GroupTheory.Commutator.CommutingProbability

/-!
# Subset Word-Satisfaction Properties and Order Bounds in Finite Groups

This module formalizes in Lean with standard Lean axioms the general group-class and
two-variable word results of Andrea Lucchini, *"A generalization of a question asked by B. H.
Neumann"*, `arXiv:2201.13244v1`:

1. **The $(m, n)$-word property**: `Papers.arxiv_2201_13244.satisfiesWordProperty G w m n`
   expresses that for every pair of finite subsets `M, N : Finset G` with `#M = m` and `#N = n`,
   there exist `x ∈ M` and `y ∈ N` with `FreeGroup.evalWord w ![x, y] = 1`, together with law,
   `(1, 1)`-equivalence, `MulEquiv` invariance, monotonicity in `(m, n)`, and specializations to
   `FreeGroup.commutatorWord` and `FreeGroup.engelWord`.
2. **Word non-satisfaction digraph $\Gamma_w(G)$ and directed Kővári–Sós–Turán**:
   `Papers.arxiv_2201_13244.wordDigraph G w` has directed arcs `x → y` whenever
   `FreeGroup.evalWord w ![x, y] ≠ 1`, with diagonal looplessness criteria, exact arc-count
   identity `((wordDigraph G w).arcCount : ℚ) = (1 - Group.wordProb G w) * |G| ^ 2`,
   equivalence of `satisfiesWordProperty` with forbidden `m × n` arc rectangles (and with
   $\vec{K}_{m, n}$-freeness when `wordDigraph G w` is loopless), the directed Kővári–Sós–Turán
   and Zarankiewicz bounds `kovariSosTuran_directed` and `zarankiewicz_directed`, and the
   arc-count bound `arcCount_wordDigraph_le_of_satisfiesWordProperty`.
3. **Order bounds from verbal and subgroup-generation probability gaps**:
   - `Papers.arxiv_2201_13244.satisfiesIdentity_or_card_le_of_satisfiesWordProperty`: if
     non-identities of `w : FreeGroup (Fin 2)` on finite groups satisfy
     `(Group.wordProb X w : ℝ) ≤ γ < 1`, `m ≤ n`, and `G` satisfies
     `satisfiesWordProperty G w m n`, then either `Group.SatisfiesIdentity G w` or
     `(Nat.card G : ℝ) ≤ (2 / (1 - γ)) ^ m * (n - 1)`.
   - `Papers.arxiv_2201_13244.mem_class_or_card_le_of_forall_finset_closure`: the analogous
     dichotomy for a group class `ℭ : GroupClass.{u}` with pairwise generation-probability
     threshold `0 < γ < 1`.
   - `Papers.arxiv_2201_13244.card_le_of_forall_finset_commute_of_not_isMulCommutative`:
     specialization via Gustafson's `5 / 8` commuting-probability theorem yielding
     `(Nat.card G : ℝ) ≤ (16 / 3) ^ m * (n - 1)` for non-commutative finite groups.
4. **Intended-domain non-vacuity witnesses and statement-discrepancy counterexamples**:
   joint non-vacuity benchmarks on `Equiv.Perm (Fin 3)` at `(m, n) = (2, 5)` and standalone
   counterexamples documenting the two minor statement discrepancies noted under *Source
   discrepancies*.

## Main declarations

* `Papers.arxiv_2201_13244.satisfiesWordProperty`,
  `Papers.arxiv_2201_13244.satisfiesWordProperty_def`,
  `Papers.arxiv_2201_13244.satisfiesWordProperty_iff`,
  `Papers.arxiv_2201_13244.satisfiesIdentity_satisfiesWordProperty`,
  `Papers.arxiv_2201_13244.satisfiesWordProperty_one_one_iff`,
  `Papers.arxiv_2201_13244.mulEquiv_satisfiesWordProperty_iff`,
  `Papers.arxiv_2201_13244.satisfiesWordProperty.mono`,
  `Papers.arxiv_2201_13244.satisfiesWordProperty_commutatorWord_iff`,
  `Papers.arxiv_2201_13244.satisfiesWordProperty_engelWord_iff`.
* `Papers.arxiv_2201_13244.wordDigraph`,
  `Papers.arxiv_2201_13244.wordDigraph_def`,
  `Papers.arxiv_2201_13244.wordDigraph_adj`,
  `Papers.arxiv_2201_13244.isLoopless_wordDigraph_iff`,
  `Papers.arxiv_2201_13244.isLoopless_wordDigraph_commutatorWord`,
  `Papers.arxiv_2201_13244.isLoopless_wordDigraph_engelWord`,
  `Papers.arxiv_2201_13244.cast_arcCount_wordDigraph`,
  `Papers.arxiv_2201_13244.satisfiesWordProperty_iff_forall_finset_not_wordDigraph_adj`,
  `Papers.arxiv_2201_13244.satisfiesWordProperty_iff_isFree_wordDigraph`,
  `Papers.arxiv_2201_13244.kovariSosTuran_directed`,
  `Papers.arxiv_2201_13244.zarankiewicz_directed`,
  `Papers.arxiv_2201_13244.arcCount_wordDigraph_le_of_satisfiesWordProperty`.
* `Papers.arxiv_2201_13244.satisfiesIdentity_or_card_le_of_satisfiesWordProperty`,
  `Papers.arxiv_2201_13244.mem_class_or_card_le_of_forall_finset_closure`,
  `Papers.arxiv_2201_13244.card_le_of_forall_finset_commute_of_not_isMulCommutative`.
* `Papers.arxiv_2201_13244.perm_fin_three_satisfiesWordProperty_commutatorWord`,
  `Papers.arxiv_2201_13244.perm_fin_three_satisfiesWordProperty_engelWord_two`,
  `Papers.arxiv_2201_13244.perm_fin_three_wordProperty_nonvacuity`,
  `Papers.arxiv_2201_13244.perm_fin_three_coro_two_nonvacuity`,
  `Papers.arxiv_2201_13244.counterexample_mem_class_or_card_le_without_gamma_lt_one`,
  `Papers.arxiv_2201_13244.literal_wordProperty_engelWord_two_perm_fin_three_prod_zmod`,
  `Papers.arxiv_2201_13244.exists_finite_group_literal_wordProperty_engelWord_two_card_gt`.

## Source correspondence

* `main.tex` (`arXiv:2201.13244v1`):
  * Theorem 1 (, lines 140–146):
    `Papers.arxiv_2201_13244.mem_class_or_card_le_of_forall_finset_closure` (with `γ < 1` made
    explicit),
    `Papers.arxiv_2201_13244.counterexample_mem_class_or_card_le_without_gamma_lt_one`.
  * Corollary 2 (, lines 148–156):
    `Papers.arxiv_2201_13244.card_le_of_forall_finset_commute_of_not_isMulCommutative`,
    `Papers.arxiv_2201_13244.perm_fin_three_satisfiesWordProperty_commutatorWord`,
    `Papers.arxiv_2201_13244.perm_fin_three_coro_two_nonvacuity`.
  * Definition 3 (unlabeled `\begin{defn}`, lines 160–163; cf. Abstract lines 115–117):
    `Papers.arxiv_2201_13244.satisfiesWordProperty`,
    `Papers.arxiv_2201_13244.satisfiesWordProperty_def`,
    `Papers.arxiv_2201_13244.satisfiesWordProperty_iff`,
    `Papers.arxiv_2201_13244.satisfiesIdentity_satisfiesWordProperty`,
    `Papers.arxiv_2201_13244.satisfiesWordProperty_one_one_iff`,
    `Papers.arxiv_2201_13244.mulEquiv_satisfiesWordProperty_iff`,
    `Papers.arxiv_2201_13244.satisfiesWordProperty.mono`,
    `Papers.arxiv_2201_13244.literal_wordProperty_engelWord_two_perm_fin_three_prod_zmod`,
    `Papers.arxiv_2201_13244.exists_finite_group_literal_wordProperty_engelWord_two_card_gt`.
  * Theorem 5 (, lines 178–182):
    `Papers.arxiv_2201_13244.kovariSosTuran_directed`,
    `Papers.arxiv_2201_13244.zarankiewicz_directed`.
  * Theorem 4 (, lines 166–170) and proof via Theorem 5 (, lines
    178–205, equations , , ):
    `Papers.arxiv_2201_13244.wordDigraph`,
    `Papers.arxiv_2201_13244.cast_arcCount_wordDigraph`,
    `Papers.arxiv_2201_13244.satisfiesWordProperty_iff_forall_finset_not_wordDigraph_adj`,
    `Papers.arxiv_2201_13244.satisfiesWordProperty_iff_isFree_wordDigraph`,
    `Papers.arxiv_2201_13244.arcCount_wordDigraph_le_of_satisfiesWordProperty`,
    `Papers.arxiv_2201_13244.satisfiesIdentity_or_card_le_of_satisfiesWordProperty`,
    `Papers.arxiv_2201_13244.perm_fin_three_satisfiesWordProperty_engelWord_two`,
    `Papers.arxiv_2201_13244.perm_fin_three_wordProperty_nonvacuity`.

## Formalization Notes

Two minor typographical/hypothesis discrepancies in `arXiv:2201.13244v1` are documented with
compiling counterexamples and repaired statements:

1. **Upper bound `γ < 1` in Theorem 1 (, line 142)**: Theorem 1 assumes only that
   `γ` is a positive real number (whereas Theorem 4 at line 166 explicitly assumes `γ < 1`).
   Because pairwise subgroup-generation probabilities never exceed `1`, any `γ ≥ 1` satisfies the
   probability-gap hypothesis vacuously; for `γ = 3`, `m = 2`, `n = 6` on the non-abelian group
   `Equiv.Perm (Fin 3)` of order `6`, `1 - γ = -2 ≠ 0` and `(2 / (1 - γ)) ^ m * (n - 1) = 5 < 6`
   (`Papers.arxiv_2201_13244.counterexample_mem_class_or_card_le_without_gamma_lt_one`). Adding
   `γ < 1` restores the intended theorem
   (`Papers.arxiv_2201_13244.mem_class_or_card_le_of_forall_finset_closure`).
2. **Membership `y ∈ N` in Definition 3 (line 161 and Abstract line 116)**: Definition 3 writes
   "there exist at least one element of $x \in M$ and at least one element of $y \in M$ such that
   $w(x, y) = 1$", repeating $M$ in place of $N$ (contrast lines 128–129, 144, and 190, where the
   bipartite argument uses $x \in M$ and $y \in N$). Under the literal $y \in M$ reading, every
   word satisfying $w(x, x) = 1$ (including `FreeGroup.engelWord 2`) holds on every nonempty `M`
   by taking `y = x`, so the direct products `Equiv.Perm (Fin 3) × Multiplicative (ZMod k)` refute
   any order bound for non-`2`-Engel finite groups
   (`Papers.arxiv_2201_13244.exists_finite_group_literal_wordProperty_engelWord_two_card_gt`).
   `Papers.arxiv_2201_13244.satisfiesWordProperty` formalizes the intended $x \in M, y \in N$
   condition.
-/

public section

namespace Papers.arxiv_2201_13244

open PaperLib Finset
open scoped commutatorElement IsMulCommutative

universe u

/-! ### 1. The `(m, n)`-Word Property -/

/-- A group `G` satisfies the `(m, n)`-word property (`satisfiesWordProperty G w m n`) for a
two-variable word `w : FreeGroup (Fin 2)` if for every pair of finite subsets `M, N : Finset G` of
cardinalities `#M = m` and `#N = n`, there exist `x ∈ M` and `y ∈ N` such that
`FreeGroup.evalWord w ![x, y] = 1`. -/
def satisfiesWordProperty (G : Type*) [Group G] (w : FreeGroup (Fin 2)) (m n : ℕ) : Prop :=
  ∀ M N : Finset G, #M = m → #N = n → ∃ x ∈ M, ∃ y ∈ N, FreeGroup.evalWord w ![x, y] = 1

/-- Definitional unfolding of `satisfiesWordProperty`. -/
theorem satisfiesWordProperty_def (G : Type*) [Group G] (w : FreeGroup (Fin 2)) (m n : ℕ) :
    satisfiesWordProperty G w m n =
      (∀ M N : Finset G, #M = m → #N = n →
        ∃ x ∈ M, ∃ y ∈ N, FreeGroup.evalWord w ![x, y] = 1) := by
  rfl

/-- Characterization of `satisfiesWordProperty`. -/
@[simp, grind =]
theorem satisfiesWordProperty_iff {G : Type*} [Group G] {w : FreeGroup (Fin 2)} {m n : ℕ} :
    satisfiesWordProperty G w m n ↔
      ∀ M N : Finset G, #M = m → #N = n →
        ∃ x ∈ M, ∃ y ∈ N, FreeGroup.evalWord w ![x, y] = 1 := by
  rfl

/-- If `G` satisfies the group identity `w : FreeGroup (Fin 2)`, then `G` satisfies
`satisfiesWordProperty G w m n` for all positive integers `1 ≤ m` and `1 ≤ n`. -/
theorem satisfiesIdentity_satisfiesWordProperty {G : Type*} [Group G] {w : FreeGroup (Fin 2)}
    (h : Group.SatisfiesIdentity G w) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    satisfiesWordProperty G w m n := by
  intro M N hM hN
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #M)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < #N)
  exact ⟨x, hx, y, hy, Group.satisfiesIdentity_iff.mp h ![x, y]⟩

/-- A group `G` satisfies `satisfiesWordProperty G w 1 1` if and only if `w` is an identity in
`G`. -/
theorem satisfiesWordProperty_one_one_iff {G : Type*} [Group G] {w : FreeGroup (Fin 2)} :
    satisfiesWordProperty G w 1 1 ↔ Group.SatisfiesIdentity G w := by
  constructor
  · intro hw
    rw [Group.satisfiesIdentity_iff]
    intro g
    obtain ⟨x, hx, y, hy, heval⟩ :=
      hw {g 0} {g 1} (Finset.card_singleton _) (Finset.card_singleton _)
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at heval
    have hfun : ![g 0, g 1] = g := by
      ext i
      fin_cases i <;> rfl
    rwa [hfun] at heval
  · exact fun h ↦ satisfiesIdentity_satisfiesWordProperty h le_rfl le_rfl

private lemma satisfiesWordProperty_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {w : FreeGroup (Fin 2)} {m n : ℕ}
    (hw : satisfiesWordProperty G w m n) :
    satisfiesWordProperty H w m n := by
  intro M N hM hN
  let emb : H ↪ G := e.symm.toEquiv.toEmbedding
  obtain ⟨x, hx, y, hy, heval⟩ :=
    hw (M.map emb) (N.map emb) (by rw [Finset.card_map, hM]) (by rw [Finset.card_map, hN])
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  refine ⟨a, ha, b, hb, ?_⟩
  have hcomp : (e.toMonoidHom ∘ ![emb a, emb b] : Fin 2 → H) = ![a, b] := by
    ext i
    fin_cases i <;> exact e.apply_symm_apply _
  rw [← hcomp, ← FreeGroup.map_evalWord, heval, map_one]

/-- Multiplicatively isomorphic groups satisfy the same `(m, n)`-word properties. -/
theorem mulEquiv_satisfiesWordProperty_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {w : FreeGroup (Fin 2)} {m n : ℕ} :
    satisfiesWordProperty G w m n ↔ satisfiesWordProperty H w m n :=
  ⟨satisfiesWordProperty_of_mulEquiv e, satisfiesWordProperty_of_mulEquiv e.symm⟩

/-- Monotonicity of `satisfiesWordProperty` in the subset sizes: if `m₁ ≤ m₂`, `n₁ ≤ n₂`, and
`satisfiesWordProperty G w m₁ n₁` holds, then `satisfiesWordProperty G w m₂ n₂` holds. -/
theorem satisfiesWordProperty.mono {G : Type*} [Group G] {w : FreeGroup (Fin 2)}
    {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂)
    (hw : satisfiesWordProperty G w m₁ n₁) :
    satisfiesWordProperty G w m₂ n₂ := by
  intro M₂ N₂ hM₂ hN₂
  obtain ⟨M₁, hM₁sub, hM₁⟩ := Finset.exists_subset_card_eq (hm.trans_eq hM₂.symm)
  obtain ⟨N₁, hN₁sub, hN₁⟩ := Finset.exists_subset_card_eq (hn.trans_eq hN₂.symm)
  obtain ⟨x, hx, y, hy, heval⟩ := hw M₁ N₁ hM₁ hN₁
  exact ⟨x, hM₁sub hx, y, hN₁sub hy, heval⟩

/-- For `FreeGroup.commutatorWord`, `satisfiesWordProperty G FreeGroup.commutatorWord m n`
holds if and only if every `m`-element subset `M` and `n`-element subset `N` of `G` contain a
commuting pair `Commute x y`. -/
theorem satisfiesWordProperty_commutatorWord_iff {G : Type*} [Group G] {m n : ℕ} :
    satisfiesWordProperty G FreeGroup.commutatorWord m n ↔
      ∀ M N : Finset G, #M = m → #N = n → ∃ x ∈ M, ∃ y ∈ N, Commute x y := by
  simp_rw [satisfiesWordProperty_iff, FreeGroup.evalWord_commutatorWord_eq_commutatorElement,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    commutatorElement_eq_one_iff_commute]

/-- For `FreeGroup.engelWord k`, `satisfiesWordProperty G (FreeGroup.engelWord k) m n` holds
if and only if every `m`-element subset `M` and `n`-element subset `N` of `G` contain `x ∈ M`
and `y ∈ N` with `engelCommutator x y k = 1`. -/
theorem satisfiesWordProperty_engelWord_iff {G : Type*} [Group G] {k m n : ℕ} :
    satisfiesWordProperty G (FreeGroup.engelWord k) m n ↔
      ∀ M N : Finset G, #M = m → #N = n → ∃ x ∈ M, ∃ y ∈ N, engelCommutator x y k = 1 := by
  simp_rw [satisfiesWordProperty_iff, FreeGroup.evalWord_engelWord, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_zero]

/-! ### 2. The Word Non-Satisfaction Digraph `wordDigraph G w` and Kővári–Sós–Turán -/

/-- The word non-satisfaction digraph `wordDigraph G w` on a group `G` for a two-variable word
`w : FreeGroup (Fin 2)`, with a directed arc from `x` to `y` precisely when
`FreeGroup.evalWord w ![x, y] ≠ 1`. -/
def wordDigraph (G : Type*) [Group G] (w : FreeGroup (Fin 2)) : Digraph G where
  Adj x y := FreeGroup.evalWord w ![x, y] ≠ 1

/-- Definitional unfolding of `wordDigraph`. -/
theorem wordDigraph_def (G : Type*) [Group G] (w : FreeGroup (Fin 2)) :
    wordDigraph G w = ⟨fun x y ↦ FreeGroup.evalWord w ![x, y] ≠ 1⟩ := by
  rfl

/-- Adjacency characterization for `wordDigraph`. -/
@[simp, grind =]
theorem wordDigraph_adj {G : Type*} [Group G] {w : FreeGroup (Fin 2)} (x y : G) :
    (wordDigraph G w).Adj x y ↔ FreeGroup.evalWord w ![x, y] ≠ 1 := by
  rfl

/-- `wordDigraph G w` is loopless if and only if `FreeGroup.evalWord w ![x, x] = 1` for every
`x : G`. -/
theorem isLoopless_wordDigraph_iff {G : Type*} [Group G] {w : FreeGroup (Fin 2)} :
    (wordDigraph G w).IsLoopless ↔ ∀ x : G, FreeGroup.evalWord w ![x, x] = 1 := by
  rw [Digraph.isLoopless_iff]
  simp only [wordDigraph_adj, not_not]

/-- For `FreeGroup.commutatorWord`, `wordDigraph G FreeGroup.commutatorWord` is loopless on every
group `G`. -/
@[simp]
theorem isLoopless_wordDigraph_commutatorWord (G : Type*) [Group G] :
    (wordDigraph G FreeGroup.commutatorWord).IsLoopless := by
  rw [isLoopless_wordDigraph_iff]
  intro x
  rw [FreeGroup.evalWord_commutatorWord_eq_commutatorElement, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_zero, commutatorElement_self]

/-- For every `1 ≤ k`, `wordDigraph G (FreeGroup.engelWord k)` is loopless on every group `G`. -/
theorem isLoopless_wordDigraph_engelWord (G : Type*) [Group G] {k : ℕ} (hk : 1 ≤ k) :
    (wordDigraph G (FreeGroup.engelWord k)).IsLoopless := by
  rw [isLoopless_wordDigraph_iff]
  intro x
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [FreeGroup.evalWord_engelWord, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, engelCommutator_add, engelCommutator_succ, engelCommutator_zero,
    commutatorElement_self, engelCommutator_one_left]

/-- In a finite group `G`, the number of directed arcs of `wordDigraph G w` cast to `ℚ` equals
`(1 - Group.wordProb G w) * (Nat.card G : ℚ) ^ 2`. -/
theorem cast_arcCount_wordDigraph (G : Type*) [Group G] [Fintype G] (w : FreeGroup (Fin 2)) :
    ((wordDigraph G w).arcCount : ℚ) = (1 - Group.wordProb G w) * (Nat.card G : ℚ) ^ 2 := by
  have harc : (wordDigraph G w).arcSet =
      { p : G × G | FreeGroup.evalWord w ![p.1, p.2] ≠ 1 } := by
    ext p
    rw [Digraph.mem_arcSet_iff, Set.mem_ofPred_eq, wordDigraph_adj]
  rw [Digraph.arcCount_eq_ncard, harc, Group.cast_ncard_evalWord_ne_one]

/-- `satisfiesWordProperty G w m n` holds if and only if `wordDigraph G w` contains no `m × n`
directed arc rectangle `∀ x ∈ M, ∀ y ∈ N, (wordDigraph G w).Adj x y`. -/
theorem satisfiesWordProperty_iff_forall_finset_not_wordDigraph_adj {G : Type*} [Group G]
    {w : FreeGroup (Fin 2)} {m n : ℕ} :
    satisfiesWordProperty G w m n ↔
      ∀ M N : Finset G, #M = m → #N = n → ¬ ∀ x ∈ M, ∀ y ∈ N, (wordDigraph G w).Adj x y := by
  rw [satisfiesWordProperty_iff]
  constructor
  · rintro hw M N hM hN hadj
    obtain ⟨x, hx, y, hy, heval⟩ := hw M N hM hN
    exact (wordDigraph_adj x y).mp (hadj x hx y hy) heval
  · intro hfree M N hM hN
    have hnot := hfree M N hM hN
    push Not at hnot
    obtain ⟨x, hx, y, hy, hxy⟩ := hnot
    rw [wordDigraph_adj, not_not] at hxy
    exact ⟨x, hx, y, hy, hxy⟩

/-- When `wordDigraph G w` is loopless, `satisfiesWordProperty G w m n` holds if and only if
`wordDigraph G w` is free of copies of
`Digraph.completeDirectedBipartiteGraph (Fin m) (Fin n)`. -/
theorem satisfiesWordProperty_iff_isFree_wordDigraph {G : Type*} [Group G]
    {w : FreeGroup (Fin 2)} (hloop : (wordDigraph G w).IsLoopless) {m n : ℕ} :
    satisfiesWordProperty G w m n ↔
      (Digraph.completeDirectedBipartiteGraph (Fin m) (Fin n)).IsFree (wordDigraph G w) := by
  rw [satisfiesWordProperty_iff_forall_finset_not_wordDigraph_adj,
    hloop.isFree_completeDirectedBipartiteGraph_iff]

/-- **Directed Kővári–Sós–Turán upper bound**: for any `1 ≤ r`, `1 ≤ s`, and any finite loopless
digraph `D` containing no copy of `Digraph.completeDirectedBipartiteGraph (Fin r) (Fin s)`,
`(D.arcCount : ℝ) ≤ (s - 1)^(1 / r) * |V|^(2 - 1 / r) + (r - 1) * |V|`. -/
theorem kovariSosTuran_directed {V : Type*} [Fintype V] {D : Digraph V} {r s : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hD : D.IsLoopless)
    (hfree : (Digraph.completeDirectedBipartiteGraph (Fin r) (Fin s)).IsFree D) :
    (D.arcCount : ℝ) ≤
      ((s : ℝ) - 1) ^ ((1 : ℝ) / (r : ℝ)) * (Fintype.card V : ℝ) ^ (2 - (1 : ℝ) / (r : ℝ)) +
        ((r : ℝ) - 1) * (Fintype.card V : ℝ) :=
  Digraph.arcCount_le_of_isLoopless_of_isFree_completeDirectedBipartiteGraph hr hs hD hfree

/-- **Directed Zarankiewicz upper bound** (self-loops permitted): for any finite digraph `D`,
`1 ≤ r`, `1 ≤ s`, and `hfree` excluding `r × s` directed arc rectangles
`∀ a ∈ A, ∀ b ∈ B, D.Adj a b`,
`(D.arcCount : ℝ) ≤ (s - 1)^(1 / r) * |V|^(2 - 1 / r) + (r - 1) * |V|`. -/
theorem zarankiewicz_directed {V : Type*} [Fintype V] {D : Digraph V} {r s : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hfree : ∀ A B : Finset V, #A = r → #B = s → ¬ ∀ a ∈ A, ∀ b ∈ B, D.Adj a b) :
    (D.arcCount : ℝ) ≤
      ((s : ℝ) - 1) ^ ((1 : ℝ) / (r : ℝ)) * (Fintype.card V : ℝ) ^ (2 - (1 : ℝ) / (r : ℝ)) +
        ((r : ℝ) - 1) * (Fintype.card V : ℝ) :=
  Digraph.arcCount_le_of_forall_finset_not_adj hr hs hfree

/-- Directed Zarankiewicz upper bound on the arc count of `wordDigraph G w` for a finite group `G`
satisfying `satisfiesWordProperty G w m n` with `1 ≤ m` and `1 ≤ n`:
`((wordDigraph G w).arcCount : ℝ) ≤ (n - 1)^(1 / m) * |G|^(2 - 1 / m) + (m - 1) * |G|`. -/
theorem arcCount_wordDigraph_le_of_satisfiesWordProperty {G : Type*} [Group G] [Fintype G]
    {w : FreeGroup (Fin 2)} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hw : satisfiesWordProperty G w m n) :
    ((wordDigraph G w).arcCount : ℝ) ≤
      ((n : ℝ) - 1) ^ ((1 : ℝ) / (m : ℝ)) * (Nat.card G : ℝ) ^ (2 - (1 : ℝ) / (m : ℝ)) +
        ((m : ℝ) - 1) * (Nat.card G : ℝ) := by
  rw [Nat.card_eq_fintype_card]
  exact zarankiewicz_directed hm hn
    (satisfiesWordProperty_iff_forall_finset_not_wordDigraph_adj.mp hw)

/-! ### 3. Order Bounds from Verbal and Subgroup-Generation Probability Gaps -/

private lemma card_le_sub_one_of_forall_finset_card_eq_false {V : Type*} [Finite V] {n : ℕ}
    (hno : ∀ N : Finset V, #N = n → False) :
    (Nat.card V : ℝ) ≤ (n : ℝ) - 1 := by
  let hfin := Fintype.ofFinite V
  by_cases hn : n ≤ Fintype.card V
  · obtain ⟨N, -, hN⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (by simpa using hn)
    exact False.elim (hno N hN)
  · have hlt : Nat.card V + 1 ≤ n := by
      rw [Nat.card_eq_fintype_card]
      omega
    have hcast : (Nat.card V : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
    linarith

private lemma card_le_pow_two_div_one_sub_of_kst_bound {m n t : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (ht : 1 ≤ t) {γ η : ℝ} (hγ_nonneg : 0 ≤ γ) (hγ_lt : γ < 1)
    (hlow : (1 - γ) * (t : ℝ) ^ 2 ≤ η)
    (hupp : η ≤ ((n : ℝ) - 1) ^ ((1 : ℝ) / (m : ℝ)) * (t : ℝ) ^ (2 - (1 : ℝ) / (m : ℝ)) +
      ((m : ℝ) - 1) * (t : ℝ)) :
    (t : ℝ) ≤ (2 / (1 - γ)) ^ m * ((n : ℝ) - 1) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_sub_nonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (hm.trans hmn)
    linarith
  have hm_le_n : (m : ℝ) - 1 ≤ (n : ℝ) - 1 := by
    have hmn_cast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    linarith
  have hsub_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt
  by_cases htn : (t : ℝ) ≤ (n : ℝ) - 1
  · have hbase_ge_one : (1 : ℝ) ≤ 2 / (1 - γ) := by
      rw [one_le_div hsub_pos]
      linarith
    have hpow_ge_one : (1 : ℝ) ≤ (2 / (1 - γ)) ^ m := one_le_pow₀ hbase_ge_one
    calc
      (t : ℝ) ≤ 1 * ((n : ℝ) - 1) := by linarith
      _ ≤ (2 / (1 - γ)) ^ m * ((n : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hpow_ge_one hn_sub_nonneg
  · push Not at htn
    let q : ℝ := ((n : ℝ) - 1) / (t : ℝ)
    have hq_nonneg : 0 ≤ q := div_nonneg hn_sub_nonneg ht_pos.le
    have hq_lt_one : q < 1 := (div_lt_one ht_pos).mpr htn
    have hqt : q * (t : ℝ) = (n : ℝ) - 1 := div_mul_cancel₀ _ ht_pos.ne'
    let u : ℝ := q ^ ((1 : ℝ) / (m : ℝ))
    have hu_nonneg : 0 ≤ u := Real.rpow_nonneg hq_nonneg _
    have hu_le_one : u ≤ 1 := Real.rpow_le_one hq_nonneg hq_lt_one.le (by positivity)
    have hum : u ^ m = q := by
      rw [← Real.rpow_natCast u m, ← Real.rpow_mul hq_nonneg,
        one_div_mul_cancel hm_pos.ne', Real.rpow_one]
    have hq_le_u : q ≤ u := by
      rw [← hum]
      exact pow_le_of_le_one hu_nonneg hu_le_one (by omega)
    have hterm1 :
        ((n : ℝ) - 1) ^ ((1 : ℝ) / (m : ℝ)) * (t : ℝ) ^ (2 - (1 : ℝ) / (m : ℝ)) =
          u * (t : ℝ) ^ 2 := by
      rw [← hqt, Real.mul_rpow hq_nonneg ht_pos.le, mul_assoc, ← Real.rpow_add ht_pos,
        add_sub_cancel, Real.rpow_two]
    have hterm2 : ((m : ℝ) - 1) * (t : ℝ) ≤ q * (t : ℝ) ^ 2 := by
      calc
        ((m : ℝ) - 1) * (t : ℝ) ≤ ((n : ℝ) - 1) * (t : ℝ) :=
          mul_le_mul_of_nonneg_right hm_le_n ht_pos.le
        _ = (q * (t : ℝ)) * (t : ℝ) := by rw [hqt]
        _ = q * (t : ℝ) ^ 2 := by ring
    have hcomb : (1 - γ) * (t : ℝ) ^ 2 ≤ (u + q) * (t : ℝ) ^ 2 := by
      calc
        (1 - γ) * (t : ℝ) ^ 2 ≤ η := hlow
        _ ≤ ((n : ℝ) - 1) ^ ((1 : ℝ) / (m : ℝ)) * (t : ℝ) ^ (2 - (1 : ℝ) / (m : ℝ)) +
              ((m : ℝ) - 1) * (t : ℝ) := hupp
        _ ≤ u * (t : ℝ) ^ 2 + q * (t : ℝ) ^ 2 := by linarith [hterm1]
        _ = (u + q) * (t : ℝ) ^ 2 := by ring
    have htre : 1 - γ ≤ u + q := le_of_mul_le_mul_right hcomb (sq_pos_of_pos ht_pos)
    have half_le_u : (1 - γ) / 2 ≤ u := by linarith
    have hpow_le_q : ((1 - γ) / 2) ^ m ≤ q := by
      rw [← hum]
      exact pow_le_pow_left₀ (by positivity) half_le_u m
    have hmul_t : ((1 - γ) / 2) ^ m * (t : ℝ) ≤ (n : ℝ) - 1 := by
      calc
        ((1 - γ) / 2) ^ m * (t : ℝ) ≤ q * (t : ℝ) :=
          mul_le_mul_of_nonneg_right hpow_le_q ht_pos.le
        _ = (n : ℝ) - 1 := hqt
    have hinv_pow : (2 / (1 - γ)) ^ m * ((1 - γ) / 2) ^ m = 1 := by
      rw [← mul_pow]
      have hcancel : (2 / (1 - γ)) * ((1 - γ) / 2) = 1 := by
        field_simp [hsub_pos.ne']
      rw [hcancel, one_pow]
    calc
      (t : ℝ) = ((2 / (1 - γ)) ^ m * ((1 - γ) / 2) ^ m) * (t : ℝ) := by rw [hinv_pow, one_mul]
      _ = (2 / (1 - γ)) ^ m * (((1 - γ) / 2) ^ m * (t : ℝ)) := by ring
      _ ≤ (2 / (1 - γ)) ^ m * ((n : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hmul_t (by positivity)

/-- Suppose `w : FreeGroup (Fin 2)` and `γ < 1` are such that every finite group `X` in universe
`u` not satisfying the identity `w` has `(Group.wordProb X w : ℝ) ≤ γ`. If `m ≤ n` and a finite
group `G` in universe `u` satisfies `satisfiesWordProperty G w m n`, then either
`Group.SatisfiesIdentity G w` or `(Nat.card G : ℝ) ≤ (2 / (1 - γ)) ^ m * ((n : ℝ) - 1)`. -/
theorem satisfiesIdentity_or_card_le_of_satisfiesWordProperty
    {w : FreeGroup (Fin 2)} {γ : ℝ} (hγ : γ < 1)
    (hgap : ∀ (X : Type u) [Group X] [Finite X],
      ¬ Group.SatisfiesIdentity X w → (Group.wordProb X w : ℝ) ≤ γ)
    {m n : ℕ} (hmn : m ≤ n) {G : Type u} [Group G] [Finite G]
    (hw : satisfiesWordProperty G w m n) :
    Group.SatisfiesIdentity G w ∨ (Nat.card G : ℝ) ≤ (2 / (1 - γ)) ^ m * ((n : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine Or.inr ?_
    rw [pow_zero, one_mul]
    refine card_le_sub_one_of_forall_finset_card_eq_false fun N hN ↦ ?_
    obtain ⟨x, hx, -⟩ := hw ∅ N Finset.card_empty hN
    exact Finset.notMem_empty x hx
  · by_cases hsat : Group.SatisfiesIdentity G w
    · exact Or.inl hsat
    · refine Or.inr ?_
      have hp_le : (Group.wordProb G w : ℝ) ≤ γ := hgap G hsat
      have hp_pos : (0 : ℝ) < (Group.wordProb G w : ℝ) := by
        exact_mod_cast Group.wordProb_pos G w
      let hfin := Fintype.ofFinite G
      have harc :
          ((wordDigraph G w).arcCount : ℝ) =
            (1 - (Group.wordProb G w : ℝ)) * (Nat.card G : ℝ) ^ 2 := by
        exact_mod_cast cast_arcCount_wordDigraph G w
      have hlow : (1 - γ) * (Nat.card G : ℝ) ^ 2 ≤ ((wordDigraph G w).arcCount : ℝ) := by
        rw [harc]
        gcongr
      have hupp := arcCount_wordDigraph_le_of_satisfiesWordProperty hm (hm.trans_le hmn) hw
      exact card_le_pow_two_div_one_sub_of_kst_bound hm hmn Finite.card_pos
        (hp_pos.le.trans hp_le) hγ hlow hupp

/-- Let `ℭ : GroupClass.{u}` be a class of groups and `0 < γ < 1` be such that every finite group
`X` with `γ < (Group.subgroupGenProb2 ℭ X : ℝ)` belongs to `ℭ`. If `G` is a finite group such that
every `m`-element subset `M` and `n`-element subset `N` contain `x ∈ M` and `y ∈ N` with
`ℭ ↥(Subgroup.closure ({x, y} : Set G))`, and `m ≤ n`, then either `ℭ G` or
`(Nat.card G : ℝ) ≤ (2 / (1 - γ)) ^ m * ((n : ℝ) - 1)`. -/
theorem mem_class_or_card_le_of_forall_finset_closure
    {ℭ : GroupClass.{u}} {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < 1)
    (hgap : ∀ (X : Type u) [Group X] [Finite X],
      γ < (Group.subgroupGenProb2 ℭ X : ℝ) → ℭ X)
    {G : Type u} [Group G] [Finite G] {m n : ℕ}
    (hMN : ∀ M N : Finset G, #M = m → #N = n →
      ∃ x ∈ M, ∃ y ∈ N, ℭ ↥(Subgroup.closure ({x, y} : Set G)))
    (hmn : m ≤ n) :
    ℭ G ∨ (Nat.card G : ℝ) ≤ (2 / (1 - γ)) ^ m * ((n : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine Or.inr ?_
    rw [pow_zero, one_mul]
    refine card_le_sub_one_of_forall_finset_card_eq_false fun N hN ↦ ?_
    obtain ⟨x, hx, -⟩ := hMN ∅ N Finset.card_empty hN
    exact Finset.notMem_empty x hx
  · by_cases hG : ℭ G
    · exact Or.inl hG
    · refine Or.inr ?_
      have hp_le : (Group.subgroupGenProb2 ℭ G : ℝ) ≤ γ :=
        le_of_not_gt fun hlt ↦ hG (hgap G hlt)
      let hfin := Fintype.ofFinite G
      let D : Digraph G := ⟨fun x y ↦ ¬ ℭ ↥(Subgroup.closure ({x, y} : Set G))⟩
      have harcSet :
          D.arcSet = { p : G × G | ¬ ℭ ↥(Subgroup.closure ({p.1, p.2} : Set G)) } := by
        ext p
        rw [Digraph.mem_arcSet_iff, Set.mem_ofPred_eq]
      have harc : (D.arcCount : ℝ) =
          (1 - (Group.subgroupGenProb2 ℭ G : ℝ)) * (Nat.card G : ℝ) ^ 2 := by
        have hrat : (D.arcCount : ℚ) =
            (1 - Group.subgroupGenProb2 ℭ G) * (Nat.card G : ℚ) ^ 2 := by
          rw [Digraph.arcCount_eq_ncard, harcSet, Group.cast_ncard_not_subgroupGen2]
        exact_mod_cast hrat
      have hlow : (1 - γ) * (Nat.card G : ℝ) ^ 2 ≤ (D.arcCount : ℝ) := by
        rw [harc]
        gcongr
      have hfree : ∀ M N : Finset G, #M = m → #N = n → ¬ ∀ x ∈ M, ∀ y ∈ N, D.Adj x y := by
        intro M N hM hN hadj
        obtain ⟨x, hx, y, hy, hxy⟩ := hMN M N hM hN
        exact hadj x hx y hy hxy
      have hupp :
          (D.arcCount : ℝ) ≤
            ((n : ℝ) - 1) ^ ((1 : ℝ) / (m : ℝ)) *
                (Nat.card G : ℝ) ^ (2 - (1 : ℝ) / (m : ℝ)) +
              ((m : ℝ) - 1) * (Nat.card G : ℝ) := by
        rw [Nat.card_eq_fintype_card]
        exact zarankiewicz_directed hm (hm.trans_le hmn) hfree
      exact card_le_pow_two_div_one_sub_of_kst_bound hm hmn Finite.card_pos
        hγ_pos.le hγ_lt hlow hupp

/-- If `G` is a non-commutative finite group in which every `m`-element subset `M` and `n`-element
subset `N` contain at least one commuting pair `Commute x y`, and `m ≤ n`, then
`(Nat.card G : ℝ) ≤ (16 / 3 : ℝ) ^ m * ((n : ℝ) - 1)`. -/
theorem card_le_of_forall_finset_commute_of_not_isMulCommutative
    {G : Type u} [Group G] [Finite G] {m n : ℕ}
    (hcomm : ∀ M N : Finset G, #M = m → #N = n → ∃ x ∈ M, ∃ y ∈ N, Commute x y)
    (hmn : m ≤ n) (hG : ¬ IsMulCommutative G) :
    (Nat.card G : ℝ) ≤ (16 / 3 : ℝ) ^ m * ((n : ℝ) - 1) := by
  let ℭ : GroupClass.{u} := fun (H : Type u) [Group H] ↦ IsMulCommutative H
  have hgap : ∀ (X : Type u) [Group X] [Finite X],
      (5 / 8 : ℝ) < (Group.subgroupGenProb2 ℭ X : ℝ) → ℭ X := by
    intro X _ _ hlt
    rw [Group.subgroupGenProb2_isMulCommutative] at hlt
    by_contra hX
    have hle_rat : commProb X ≤ 5 / 8 := commProb_le_five_eighths_of_not_isMulCommutative hX
    have hle_real : (commProb X : ℝ) ≤ ((5 / 8 : ℚ) : ℝ) := Rat.cast_le.mpr hle_rat
    norm_num at hle_real
    linarith
  have hMN : ∀ M N : Finset G, #M = m → #N = n →
      ∃ x ∈ M, ∃ y ∈ N, ℭ ↥(Subgroup.closure ({x, y} : Set G)) := by
    intro M N hM hN
    obtain ⟨x, hx, y, hy, hxy⟩ := hcomm M N hM hN
    exact ⟨x, hx, y, hy, (Subgroup.isMulCommutative_closure_pair_iff x y).mpr hxy⟩
  have hdisj := mem_class_or_card_le_of_forall_finset_closure
    (ℭ := ℭ) (γ := (5 / 8 : ℝ)) (by norm_num) (by norm_num) hgap hMN hmn
  have hbound := hdisj.resolve_left hG
  have hconst : (2 / (1 - (5 / 8 : ℝ))) = (16 / 3 : ℝ) := by norm_num
  rwa [hconst] at hbound

/-! ### 4. Intended-Domain Non-Vacuity Witnesses and Statement-Discrepancy Counterexamples -/

private lemma perm_fin_three_card_eq_six : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

private lemma perm_fin_three_not_isMulCommutative :
    ¬ IsMulCommutative (Equiv.Perm (Fin 3)) := by
  intro hcomm
  have heq : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 =
      Equiv.swap 1 2 * Equiv.swap (0 : Fin 3) 1 :=
    mul_comm' _ _
  revert heq
  decide

private lemma perm_fin_three_not_satisfiesIdentity_engelWord_two :
    ¬ Group.SatisfiesIdentity (Equiv.Perm (Fin 3)) (FreeGroup.engelWord 2) := by
  rw [Group.satisfiesIdentity_engelWord_iff]
  exact fun h ↦ Equiv.Perm.not_isEngel_fin_three h.isEngel

private lemma perm_fin_three_forall_finset_commute_two_five :
    ∀ M N : Finset (Equiv.Perm (Fin 3)), #M = 2 → #N = 5 → ∃ x ∈ M, ∃ y ∈ N, Commute x y := by
  intro M N hM hN
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #M)
  by_cases hx1 : x = 1
  · obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < #N)
    exact ⟨x, hx, y, hy, hx1 ▸ Commute.one_left y⟩
  · let C : Finset (Equiv.Perm (Fin 3)) := {1, x}
    have hC : #C = 2 := Finset.card_pair (Ne.symm hx1)
    have huniv : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Fintype.card_perm, Fintype.card_fin]
      rfl
    have hunion_le : #(C ∪ N) ≤ 6 := huniv ▸ Finset.card_le_univ (C ∪ N)
    have hsum := Finset.card_union_add_card_inter C N
    have hinter_pos : 0 < #(C ∩ N) := by omega
    obtain ⟨y, hyCN⟩ := Finset.card_pos.mp hinter_pos
    obtain ⟨hyC, hyN⟩ := Finset.mem_inter.mp hyCN
    refine ⟨x, hx, y, hyN, ?_⟩
    rcases Finset.mem_insert.mp hyC with rfl | hyx
    · exact Commute.one_right x
    · rw [Finset.mem_singleton.mp hyx]

/-- On the symmetric group `Equiv.Perm (Fin 3)` of order `6`, every `2`-element subset `M` and
`5`-element subset `N` satisfy `satisfiesWordProperty` for `FreeGroup.commutatorWord`. -/
theorem perm_fin_three_satisfiesWordProperty_commutatorWord :
    satisfiesWordProperty (Equiv.Perm (Fin 3)) FreeGroup.commutatorWord 2 5 :=
  satisfiesWordProperty_commutatorWord_iff.mpr perm_fin_three_forall_finset_commute_two_five

/-- On the symmetric group `Equiv.Perm (Fin 3)` of order `6`, every `2`-element subset `M` and
`5`-element subset `N` satisfy `satisfiesWordProperty` for `FreeGroup.engelWord 2`. -/
theorem perm_fin_three_satisfiesWordProperty_engelWord_two :
    satisfiesWordProperty (Equiv.Perm (Fin 3)) (FreeGroup.engelWord 2) 2 5 := by
  rw [satisfiesWordProperty_engelWord_iff]
  intro M N hM hN
  obtain ⟨x, hx, y, hy, hxy⟩ := perm_fin_three_forall_finset_commute_two_five M N hM hN
  refine ⟨x, hx, y, hy, ?_⟩
  rw [engelCommutator_succ, engelCommutator_succ, engelCommutator_zero,
    commutatorElement_eq_one_iff_commute.mpr hxy, commutatorElement_one_left]

/-- Joint non-vacuity benchmark on `Equiv.Perm (Fin 3)` at `(m, n) = (2, 5)` (`2 ≤ 5 < 6`):
`Equiv.Perm (Fin 3)` is non-commutative, does not satisfy the `2`-Engel identity, and satisfies
both the `(2, 5)`-commutator property and the `(2, 5)`-`2`-Engel word property. -/
theorem perm_fin_three_wordProperty_nonvacuity :
    Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
      ¬ IsMulCommutative (Equiv.Perm (Fin 3)) ∧
      ¬ Group.SatisfiesIdentity (Equiv.Perm (Fin 3)) (FreeGroup.engelWord 2) ∧
      (∀ M N : Finset (Equiv.Perm (Fin 3)), #M = 2 → #N = 5 →
        ∃ x ∈ M, ∃ y ∈ N, Commute x y) ∧
      satisfiesWordProperty (Equiv.Perm (Fin 3)) FreeGroup.commutatorWord 2 5 ∧
      satisfiesWordProperty (Equiv.Perm (Fin 3)) (FreeGroup.engelWord 2) 2 5 :=
  ⟨perm_fin_three_card_eq_six,
   perm_fin_three_not_isMulCommutative,
   perm_fin_three_not_satisfiesIdentity_engelWord_two,
   perm_fin_three_forall_finset_commute_two_five,
   perm_fin_three_satisfiesWordProperty_commutatorWord,
   perm_fin_three_satisfiesWordProperty_engelWord_two⟩

/-- Joint non-vacuity check on `Equiv.Perm (Fin 3)` at `(m, n) = (2, 5)` for the commuting
subset order bound: `1 ≤ 2 ≤ 5`, `Equiv.Perm (Fin 3)` is non-commutative, every `2`-element
subset and `5`-element subset contain a commuting pair, and
`(Nat.card (Equiv.Perm (Fin 3)) : ℝ) ≤ (16 / 3) ^ 2 * (5 - 1)`. -/
theorem perm_fin_three_coro_two_nonvacuity :
    1 ≤ 2 ∧ 2 ≤ 5 ∧
      ¬ IsMulCommutative (Equiv.Perm (Fin 3)) ∧
      (∀ M N : Finset (Equiv.Perm (Fin 3)), #M = 2 → #N = 5 →
        ∃ x ∈ M, ∃ y ∈ N, Commute x y) ∧
      (Nat.card (Equiv.Perm (Fin 3)) : ℝ) ≤ (16 / 3 : ℝ) ^ 2 * ((5 : ℝ) - 1) :=
  ⟨by decide, by decide,
   perm_fin_three_not_isMulCommutative,
   perm_fin_three_forall_finset_commute_two_five,
   card_le_of_forall_finset_commute_of_not_isMulCommutative
     perm_fin_three_forall_finset_commute_two_five (by decide)
     perm_fin_three_not_isMulCommutative⟩

/-- Counterexample showing that `γ < 1` cannot be omitted in
`mem_class_or_card_le_of_forall_finset_closure`: for the isomorphism-closed class `ℭ` of
commutative groups, `γ = 3`, `m = 2`, `n = 6`, and `G = Equiv.Perm (Fin 3)`, all hypotheses other
than `γ < 1` hold (with `0 < γ` and `1 - γ ≠ 0`), whereas `Equiv.Perm (Fin 3)` is non-commutative
and `Nat.card (Equiv.Perm (Fin 3)) = 6 > 5 = (2 / (1 - γ)) ^ m * (n - 1)`. -/
theorem counterexample_mem_class_or_card_le_without_gamma_lt_one :
    let ℭ : GroupClass.{0} := fun (H : Type) [Group H] ↦ IsMulCommutative H
    let γ : ℝ := 3
    let m : ℕ := 2
    let n : ℕ := 6
    IsGroupClass ℭ ∧
      (0 < γ ∧ 1 - γ ≠ 0) ∧
      (1 ≤ m ∧ 1 ≤ n ∧ m ≤ n) ∧
      (∀ (X : Type) [Group X] [Finite X], γ < (Group.subgroupGenProb2 ℭ X : ℝ) → ℭ X) ∧
      (∀ M N : Finset (Equiv.Perm (Fin 3)), #M = m → #N = n →
        ∃ x ∈ M, ∃ y ∈ N, ℭ ↥(Subgroup.closure ({x, y} : Set (Equiv.Perm (Fin 3))))) ∧
      ¬ (ℭ (Equiv.Perm (Fin 3)) ∨
          (Nat.card (Equiv.Perm (Fin 3)) : ℝ) ≤ (2 / (1 - γ)) ^ m * ((n : ℝ) - 1)) := by
  dsimp only
  refine ⟨?_, ⟨by norm_num, by norm_num⟩, ⟨by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
  · rw [isGroupClass_iff]
    exact ⟨fun H _ _ ↦ ⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩,
      fun e _ ↦ ⟨⟨fun a b ↦ e.symm.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩⟩
  · intro X _ _ hlt
    have hle1 : (Group.subgroupGenProb2 (fun H _ ↦ IsMulCommutative H) X : ℝ) ≤ 1 := by
      exact_mod_cast Group.subgroupGenProb2_le_one (fun H _ ↦ IsMulCommutative H) X
    linarith
  · intro M N hM hN
    have hcomm26 : satisfiesWordProperty (Equiv.Perm (Fin 3)) FreeGroup.commutatorWord 2 6 :=
      perm_fin_three_satisfiesWordProperty_commutatorWord.mono le_rfl (by decide)
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      satisfiesWordProperty_commutatorWord_iff.mp hcomm26 M N hM hN
    exact ⟨x, hx, y, hy, (Subgroup.isMulCommutative_closure_pair_iff x y).mpr hxy⟩
  · rintro (hcomm | hle)
    · exact perm_fin_three_wordProperty_nonvacuity.2.1 hcomm
    · rw [perm_fin_three_wordProperty_nonvacuity.1] at hle
      norm_num at hle

/-- For every positive integer `k` (`[NeZero k]`), the finite group
`Equiv.Perm (Fin 3) × Multiplicative (ZMod k)` of order `6 * k` satisfies the literal `y ∈ M`
condition `∀ M N : Finset G, #M = 1 → #N = 2 → ∃ x ∈ M, ∃ y ∈ M,
FreeGroup.evalWord (FreeGroup.engelWord 2) ![x, y] = 1` while failing
`Group.SatisfiesIdentity G (FreeGroup.engelWord 2)`. -/
theorem literal_wordProperty_engelWord_two_perm_fin_three_prod_zmod (k : ℕ) [NeZero k] :
    let G := Equiv.Perm (Fin 3) × Multiplicative (ZMod k)
    Finite G ∧
      Nat.card G = 6 * k ∧
      (∀ M N : Finset G, #M = 1 → #N = 2 →
        ∃ x ∈ M, ∃ y ∈ M, FreeGroup.evalWord (FreeGroup.engelWord 2) ![x, y] = 1) ∧
      ¬ Group.SatisfiesIdentity G (FreeGroup.engelWord 2) := by
  dsimp only
  let G := Equiv.Perm (Fin 3) × Multiplicative (ZMod k)
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [Nat.card_prod, perm_fin_three_wordProperty_nonvacuity.1,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  · intro M _ hM _
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #M)
    exact ⟨x, hx, x, hx,
      isLoopless_wordDigraph_iff.mp (isLoopless_wordDigraph_engelWord G (by decide)) x⟩
  · intro hsat
    have hinj : Function.Injective
        (MonoidHom.inl (Equiv.Perm (Fin 3)) (Multiplicative (ZMod k))) :=
      fun _ _ h ↦ congrArg Prod.fst h
    exact perm_fin_three_wordProperty_nonvacuity.2.2.1
      (hsat.of_injective _ hinj)

/-- Unbounded-order counterexample for the literal `y ∈ M` wording at `(m, n) = (1, 2)` and
`w = FreeGroup.engelWord 2`: for every real bound `B : ℝ`, there exists a finite group `G : Type`
such that `∀ M N : Finset G, #M = 1 → #N = 2 → ∃ x ∈ M, ∃ y ∈ M,
FreeGroup.evalWord (FreeGroup.engelWord 2) ![x, y] = 1`,
`¬ Group.SatisfiesIdentity G (FreeGroup.engelWord 2)`, and `B < (Nat.card G : ℝ)`. -/
theorem exists_finite_group_literal_wordProperty_engelWord_two_card_gt (B : ℝ) :
    (1 ≤ (1 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧ (1 : ℕ) ≤ 2) ∧
      ∃ (G : Type) (_ : Group G),
        Finite G ∧
          (∀ M N : Finset G, #M = 1 → #N = 2 →
            ∃ x ∈ M, ∃ y ∈ M, FreeGroup.evalWord (FreeGroup.engelWord 2) ![x, y] = 1) ∧
          ¬ Group.SatisfiesIdentity G (FreeGroup.engelWord 2) ∧
          B < (Nat.card G : ℝ) := by
  refine ⟨⟨le_rfl, by decide, by decide⟩, ?_⟩
  let k : ℕ := ⌊max B 0⌋₊ + 1
  have hk_pos : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hk_nz : NeZero k := ⟨by omega⟩
  obtain ⟨hfin, hcard, hlit, hnsat⟩ :=
    literal_wordProperty_engelWord_two_perm_fin_three_prod_zmod k
  refine ⟨Equiv.Perm (Fin 3) × Multiplicative (ZMod k), inferInstance, hfin,
    hlit, hnsat, ?_⟩
  have hB_lt_k : B < (k : ℝ) :=
    (le_max_left B 0).trans_lt (by simpa [k] using Nat.lt_floor_add_one (max B 0))
  have hk_real_pos : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_pos
  rw [hcard, Nat.cast_mul, Nat.cast_ofNat]
  linarith

end Papers.arxiv_2201_13244

end
