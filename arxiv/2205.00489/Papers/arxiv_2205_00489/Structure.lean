module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dominique Désérable, "Arrowhead and Diamond Diameters", arXiv:2205.00489 (v1),
https://arxiv.org/abs/2205.00489. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2205_00489.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.LinearCombination

/-!
# Structural Properties and Recursive Dilation Embeddings

Structural properties, symmetries, degrees, arc/edge counts, and recursive dilation subgroups for
Section 2 of Dominique Désérable, *Arrowhead and Diamond Diameters* (`arXiv:2205.00489v1`,
`ADD_arXiv.tex`), Definitions 2.1–2.2 and Equations (1)–(2).
-/

@[expose] public section

namespace Papers.arxiv_2205_00489

/-! ### Cardinality, generator identities, and coordinate expansion in $G_n$ -/

/-- The vertex group $G_n = \mathbb{Z}_{2^n} \times \mathbb{Z}_{2^n}$ has order $4^n$. -/
theorem card_vertex (n : ℕ) : Fintype.card (Vertex n) = 4 ^ n := by
  rw [Fintype.card_prod, ZMod.card, ← mul_pow]
  norm_num

/-- Square root of the vertex group order: $\sqrt{|G_n|} = 2^n$. -/
theorem sqrt_card_vertex (n : ℕ) :
    Real.sqrt (Fintype.card (Vertex n)) = (2 ^ n : ℝ) := by
  rw [card_vertex]
  have h4 : ((4 ^ n : ℕ) : ℝ) = ((2 ^ n : ℝ) ^ 2) := by
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h4, Real.sqrt_sq (by positivity)]

@[simp] theorem neg_s1 (n : ℕ) : -s1 n = t1 n := by ext <;> simp
@[simp] theorem neg_t1 (n : ℕ) : -t1 n = s1 n := by ext <;> simp

/-- Coordinate expansion $(x, y) = x s_2 + y s_3$ in $G_n$ (Equation (1)). -/
theorem vertex_eq_smul_s2_add_smul_s3 {n : ℕ} (v : Vertex n) :
    v = v.1 • s2 n + v.2 • s3 n := by ext <;> simp

/-- Undirected diamond and arrowhead generating sets coincide: $T = S$. -/
theorem diamondGen_eq_arrowheadGen (n : ℕ) : diamondGen n = arrowheadGen n := by
  rw [diamondGen_def, arrowheadGen_def]
  ext v
  simp only [Set.mem_union, mem_diamondGenPos, mem_diamondGenNeg,
    mem_arrowheadGenPos, mem_arrowheadGenNeg]
  tauto

@[simp, grind =] theorem mem_diamondGen {n : ℕ} {v : Vertex n} : v ∈ diamondGen n ↔
    v = (1, 1) ∨ v = (1, 0) ∨ v = (0, 1) ∨ v = (-1, -1) ∨ v = (-1, 0) ∨ v = (0, -1) := by
  rw [diamondGen_def]
  simp only [Set.mem_union, mem_diamondGenPos, mem_diamondGenNeg]
  tauto

/-- The undirected generating set $S$ is closed under negation. -/
theorem neg_mem_arrowheadGen {n : ℕ} {v : Vertex n} (hv : v ∈ arrowheadGen n) :
    -v ∈ arrowheadGen n := by
  rw [mem_arrowheadGen] at hv ⊢
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma one_ne_zero_zmod {n : ℕ} (hn : 0 < n) : (1 : ZMod (2 ^ n)) ≠ 0 :=
  have : Fact (1 < 2 ^ n) := ⟨Nat.one_lt_two_pow hn.ne'⟩
  one_ne_zero

private lemma neg_one_ne_zero_zmod {n : ℕ} (hn : 0 < n) : (-1 : ZMod (2 ^ n)) ≠ 0 :=
  neg_ne_zero.mpr (one_ne_zero_zmod hn)

private lemma one_ne_neg_one_zmod {n : ℕ} (hn : 1 < n) :
    (1 : ZMod (2 ^ n)) ≠ (-1 : ZMod (2 ^ n)) := by
  intro h
  have h2 : ((2 : ℕ) : ZMod (2 ^ n)) = 0 := by
    rw [Nat.cast_two]
    linear_combination h
  have hle : 2 ^ n ≤ 2 :=
    Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 (2 ^ n)).mp h2)
  have h4 : 4 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  omega

private lemma zero_notMem_triple {n : ℕ} {a b c : Vertex n} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) : (0 : Vertex n) ∉ ({a, b, c} : Set (Vertex n)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨ha.symm, hb.symm, hc.symm⟩

private lemma ncard_triple {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set α).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]),
    Set.ncard_insert_of_notMem (by simp [hbc]), Set.ncard_singleton]

/-- For $n > 0$, $(0, 0) \notin S^+$. -/
theorem zero_notMem_arrowheadGenPos {n : ℕ} (hn : 0 < n) :
    (0 : Vertex n) ∉ arrowheadGenPos n := by
  rw [arrowheadGenPos_def]
  exact zero_notMem_triple
    (by simp [s1_def, Prod.ext_iff, neg_one_ne_zero_zmod hn])
    (by simp [s2_def, Prod.ext_iff, one_ne_zero_zmod hn])
    (by simp [s3_def, Prod.ext_iff, one_ne_zero_zmod hn])

/-- For $n > 0$, $(0, 0) \notin T^+$. -/
theorem zero_notMem_diamondGenPos {n : ℕ} (hn : 0 < n) :
    (0 : Vertex n) ∉ diamondGenPos n := by
  rw [diamondGenPos_def]
  exact zero_notMem_triple
    (by simp [t1_def, Prod.ext_iff, one_ne_zero_zmod hn])
    (by simp [t2_def, Prod.ext_iff, one_ne_zero_zmod hn])
    (by simp [t3_def, Prod.ext_iff, one_ne_zero_zmod hn])

/-- For $n > 0$, $(0, 0) \notin S$. -/
theorem zero_notMem_arrowheadGen {n : ℕ} (hn : 0 < n) : (0 : Vertex n) ∉ arrowheadGen n := by
  rw [arrowheadGen_def, Set.mem_union, not_or]
  refine ⟨zero_notMem_arrowheadGenPos hn, ?_⟩
  rw [arrowheadGenNeg_def]
  exact zero_notMem_triple
    (by simp [s1_def, Prod.ext_iff, one_ne_zero_zmod hn])
    (by simp [s2_def, Prod.ext_iff, neg_one_ne_zero_zmod hn])
    (by simp [s3_def, Prod.ext_iff, neg_one_ne_zero_zmod hn])

/-- For $n > 0$, $|S^+| = 3$. -/
theorem ncard_arrowheadGenPos {n : ℕ} (hn : 0 < n) : (arrowheadGenPos n).ncard = 3 := by
  rw [arrowheadGenPos_def]
  exact ncard_triple
    (by simp [s1_def, s2_def, Prod.ext_iff, neg_one_ne_zero_zmod hn])
    (by simp [s1_def, s3_def, Prod.ext_iff, neg_one_ne_zero_zmod hn])
    (by simp [s2_def, s3_def, Prod.ext_iff, one_ne_zero_zmod hn])

/-- For $n > 0$, $|T^+| = 3$. -/
theorem ncard_diamondGenPos {n : ℕ} (hn : 0 < n) : (diamondGenPos n).ncard = 3 := by
  rw [diamondGenPos_def]
  exact ncard_triple
    (by simp [t1_def, t2_def, Prod.ext_iff, one_ne_zero_zmod hn])
    (by simp [t1_def, t3_def, Prod.ext_iff, one_ne_zero_zmod hn])
    (by simp [t2_def, t3_def, Prod.ext_iff, one_ne_zero_zmod hn])

/-- For $n > 1$, $|S| = 6$. -/
theorem ncard_arrowheadGen {n : ℕ} (hn : 1 < n) : (arrowheadGen n).ncard = 6 := by
  have hn0 : 0 < n := by omega
  have h1 := one_ne_zero_zmod hn0
  have hm1 := neg_one_ne_zero_zmod hn0
  have h1m1 := one_ne_neg_one_zmod hn
  have hdisj : Disjoint (arrowheadGenPos n) (arrowheadGenNeg n) := by
    rw [Set.disjoint_left]
    intro v hp hneg
    rw [mem_arrowheadGenPos] at hp
    rw [mem_arrowheadGenNeg] at hneg
    rcases hp with rfl | rfl | rfl <;> rcases hneg with h | h | h <;>
      simp only [Prod.ext_iff] at h <;> tauto
  rw [arrowheadGen_def, Set.ncard_union_eq hdisj, ncard_arrowheadGenPos hn0,
    arrowheadGenNeg_def, ncard_triple (a := -s1 n) (b := -s2 n) (c := -s3 n)
      (by simp [s1_def, s2_def, Prod.ext_iff, h1])
      (by simp [s1_def, s3_def, Prod.ext_iff, h1])
      (by simp [s2_def, s3_def, Prod.ext_iff, hm1])]

/-! ### Graph equality, adjacency, symmetries, and metric invariance -/

/-- Undirected diamond and arrowhead Cayley graphs coincide: $\mathcal{DT}_n = \mathcal{AT}_n$. -/
theorem diamondGraph_eq_arrowheadGraph (n : ℕ) : diamondGraph n = arrowheadGraph n := by
  rw [diamondGraph_def, arrowheadGraph_def, diamondGen_eq_arrowheadGen]

/-- Graph isomorphism $\mathcal{DT}_n \simeq_g \mathcal{AT}_n$ induced by $T = S$. -/
def diamondGraphIsoArrowheadGraph (n : ℕ) : diamondGraph n ≃g arrowheadGraph n where
  toEquiv := Equiv.refl (Vertex n)
  map_rel_iff' := by
    intro u v
    rw [diamondGraph_eq_arrowheadGraph]
    rfl

/-- Adjacency characterization in $\mathcal{T}_n$: $u \sim v \iff u \ne v \land v - u \in S$. -/
@[simp, grind =] theorem torusGraph_adj {n : ℕ} (u v : Vertex n) :
    (torusGraph n).Adj u v ↔ u ≠ v ∧ v - u ∈ arrowheadGen n := by
  rw [torusGraph_def, arrowheadGraph_def, SimpleGraph.addCayley_adj]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ Or.inl (by simpa [sub_eq_neg_add] using h)⟩
  rintro (h | h)
  · simpa [sub_eq_neg_add] using h
  · have h1 : -(u - v) ∈ arrowheadGen n :=
      neg_mem_arrowheadGen (by simpa [sub_eq_add_neg, add_comm] using h)
    rwa [neg_sub] at h1

/-- Left translation automorphism $v \mapsto u + v$ of $\mathcal{T}_n$. -/
def torusGraphAddLeftIso (n : ℕ) (u : Vertex n) : torusGraph n ≃g torusGraph n where
  toEquiv := Equiv.addLeft u
  map_rel_iff' := by simp [torusGraph_adj]

@[simp] theorem torusGraphAddLeftIso_apply {n : ℕ} (u v : Vertex n) :
    torusGraphAddLeftIso n u v = u + v := rfl

/-- Negation automorphism $v \mapsto -v$ of $\mathcal{T}_n$. -/
def torusGraphNegIso (n : ℕ) : torusGraph n ≃g torusGraph n where
  toEquiv := Equiv.neg (Vertex n)
  map_rel_iff' := by
    intro a b
    simp only [Equiv.neg_apply, torusGraph_adj, ne_eq, neg_inj]
    refine and_congr_right fun _ ↦ ?_
    rw [show -b - -a = -(b - a) by ring]
    exact ⟨fun h ↦ by simpa using neg_mem_arrowheadGen h, neg_mem_arrowheadGen⟩

@[simp] theorem torusGraphNegIso_apply {n : ℕ} (v : Vertex n) : torusGraphNegIso n v = -v := rfl

private lemma swap_mem_arrowheadGenPos {n : ℕ} {v : Vertex n} :
    v.swap ∈ arrowheadGenPos n ↔ v ∈ arrowheadGenPos n := by
  simp only [mem_arrowheadGenPos, Prod.ext_iff, Prod.fst_swap, Prod.snd_swap]
  tauto

private lemma swap_mem_diamondGenPos {n : ℕ} {v : Vertex n} :
    v.swap ∈ diamondGenPos n ↔ v ∈ diamondGenPos n := by
  simp only [mem_diamondGenPos, Prod.ext_iff, Prod.fst_swap, Prod.snd_swap]
  tauto

private lemma swap_mem_arrowheadGen {n : ℕ} {v : Vertex n} :
    v.swap ∈ arrowheadGen n ↔ v ∈ arrowheadGen n := by
  simp only [mem_arrowheadGen, Prod.ext_iff, Prod.fst_swap, Prod.snd_swap]
  tauto

/-- Coordinate-swap automorphism $(x, y) \mapsto (y, x)$ of $\mathcal{T}_n$. -/
def torusGraphSwapIso (n : ℕ) : torusGraph n ≃g torusGraph n where
  toEquiv := Equiv.prodComm _ _
  map_rel_iff' := by
    intro a b
    simp only [Equiv.prodComm_apply, torusGraph_adj, ne_eq, Prod.swap_inj]
    exact and_congr_right fun _ ↦ swap_mem_arrowheadGen (v := b - a)

@[simp] theorem torusGraphSwapIso_apply {n : ℕ} (v : Vertex n) :
    torusGraphSwapIso n v = v.swap := rfl

/-- Coordinate-swap automorphism $(x, y) \mapsto (y, x)$ of $\overrightarrow{\mathcal{AT}}_n$. -/
def arrowheadDigraphSwapIso (n : ℕ) :
    (arrowheadDigraph n).Iso (arrowheadDigraph n) where
  toEquiv := Equiv.prodComm _ _
  map_rel_iff' := by
    intro a b
    simp only [Equiv.prodComm_apply, arrowheadDigraph_adj]
    exact swap_mem_arrowheadGenPos (v := b - a)

@[simp] theorem arrowheadDigraphSwapIso_apply {n : ℕ} (v : Vertex n) :
    arrowheadDigraphSwapIso n v = v.swap := rfl

/-- Coordinate-swap automorphism $(x, y) \mapsto (y, x)$ of $\overrightarrow{\mathcal{DT}}_n$. -/
def diamondDigraphSwapIso (n : ℕ) : (diamondDigraph n).Iso (diamondDigraph n) where
  toEquiv := Equiv.prodComm _ _
  map_rel_iff' := by
    intro a b
    simp only [Equiv.prodComm_apply, diamondDigraph_adj]
    exact swap_mem_diamondGenPos (v := b - a)

@[simp] theorem diamondDigraphSwapIso_apply {n : ℕ} (v : Vertex n) :
    diamondDigraphSwapIso n v = v.swap := rfl

/-- Left translation automorphism $v \mapsto u + v$ of $\overrightarrow{\mathcal{AT}}_n$. -/
def arrowheadDigraphAddLeftIso (n : ℕ) (u : Vertex n) :
    (arrowheadDigraph n).Iso (arrowheadDigraph n) where
  toEquiv := Equiv.addLeft u
  map_rel_iff' := by simp [arrowheadDigraph_adj]

@[simp] theorem arrowheadDigraphAddLeftIso_apply {n : ℕ} (u v : Vertex n) :
    arrowheadDigraphAddLeftIso n u v = u + v := rfl

/-- Left translation automorphism $v \mapsto u + v$ of $\overrightarrow{\mathcal{DT}}_n$. -/
def diamondDigraphAddLeftIso (n : ℕ) (u : Vertex n) :
    (diamondDigraph n).Iso (diamondDigraph n) where
  toEquiv := Equiv.addLeft u
  map_rel_iff' := by simp [diamondDigraph_adj]

@[simp] theorem diamondDigraphAddLeftIso_apply {n : ℕ} (u v : Vertex n) :
    diamondDigraphAddLeftIso n u v = u + v := rfl

private def arrowheadDigraphIsoCayley (n : ℕ) : (arrowheadDigraph n).Iso
    (Digraph.cayley (Multiplicative (Vertex n)) (Multiplicative.ofAdd '' arrowheadGenPos n)) where
  toEquiv := Multiplicative.ofAdd
  map_rel_iff' := @fun _ _ ↦ by rw [arrowheadDigraph_def]

private def diamondDigraphIsoCayley (n : ℕ) : (diamondDigraph n).Iso
    (Digraph.cayley (Multiplicative (Vertex n)) (Multiplicative.ofAdd '' diamondGenPos n)) where
  toEquiv := Multiplicative.ofAdd
  map_rel_iff' := @fun _ _ ↦ by rw [diamondDigraph_def]

/-- $\overrightarrow{\mathcal{AT}}_n$ is vertex-transitive. -/
theorem isVertexTransitive_arrowheadDigraph (n : ℕ) : (arrowheadDigraph n).IsVertexTransitive :=
  (arrowheadDigraphIsoCayley n).isVertexTransitive_iff.mpr (Digraph.isVertexTransitive_cayley _ _)

/-- $\overrightarrow{\mathcal{DT}}_n$ is vertex-transitive. -/
theorem isVertexTransitive_diamondDigraph (n : ℕ) : (diamondDigraph n).IsVertexTransitive :=
  (diamondDigraphIsoCayley n).isVertexTransitive_iff.mpr (Digraph.isVertexTransitive_cayley _ _)

/-- $\mathcal{T}_n$ is vertex-transitive. -/
theorem isVertexTransitive_torusGraph (n : ℕ) : (torusGraph n).IsVertexTransitive := by
  rw [torusGraph_def, arrowheadGraph_def]
  exact SimpleGraph.addCayley_isVertexTransitive (arrowheadGen n)

theorem dist_torusGraph_eq_zero {n : ℕ} (u v : Vertex n) : (torusGraph n).dist u v =
    (torusGraph n).dist 0 (v - u) := by
  simpa using (torusGraphAddLeftIso n u).dist_eq 0 (v - u)

theorem edist_torusGraph_eq_zero {n : ℕ} (u v : Vertex n) : (torusGraph n).edist u v =
    (torusGraph n).edist 0 (v - u) := by
  simpa using (torusGraphAddLeftIso n u).edist_eq 0 (v - u)

theorem dist_torusGraph_neg {n : ℕ} (v : Vertex n) : (torusGraph n).dist 0 (-v) =
    (torusGraph n).dist 0 v := by
  simpa using (torusGraphNegIso n).dist_eq 0 v

theorem dist_torusGraph_swap {n : ℕ} (v : Vertex n) : (torusGraph n).dist 0 v.swap =
    (torusGraph n).dist 0 v := by
  simpa [Prod.swap_zero] using (torusGraphSwapIso n).dist_eq 0 v

theorem dist_arrowheadDigraph_eq_zero {n : ℕ} (u v : Vertex n) :
    (arrowheadDigraph n).dist u v = (arrowheadDigraph n).dist 0 (v - u) := by
  simpa using (arrowheadDigraphAddLeftIso n u).dist_eq 0 (v - u)

theorem edist_arrowheadDigraph_eq_zero {n : ℕ} (u v : Vertex n) :
    (arrowheadDigraph n).edist u v = (arrowheadDigraph n).edist 0 (v - u) := by
  simpa using (arrowheadDigraphAddLeftIso n u).edist_eq 0 (v - u)

theorem dist_arrowheadDigraph_swap {n : ℕ} (v : Vertex n) :
    (arrowheadDigraph n).dist 0 v.swap = (arrowheadDigraph n).dist 0 v := by
  simpa [Prod.swap_zero] using (arrowheadDigraphSwapIso n).dist_eq 0 v

theorem dist_diamondDigraph_eq_zero {n : ℕ} (u v : Vertex n) :
    (diamondDigraph n).dist u v = (diamondDigraph n).dist 0 (v - u) := by
  simpa using (diamondDigraphAddLeftIso n u).dist_eq 0 (v - u)

theorem edist_diamondDigraph_eq_zero {n : ℕ} (u v : Vertex n) :
    (diamondDigraph n).edist u v = (diamondDigraph n).edist 0 (v - u) := by
  simpa using (diamondDigraphAddLeftIso n u).edist_eq 0 (v - u)

theorem dist_diamondDigraph_swap {n : ℕ} (v : Vertex n) : (diamondDigraph n).dist 0 v.swap =
    (diamondDigraph n).dist 0 v := by
  simpa [Prod.swap_zero] using (diamondDigraphSwapIso n).dist_eq 0 v

/-! ### Degrees, arc counts, and edge counts -/

private lemma cayley_iso_outDegree {n : ℕ} {D : Digraph (Vertex n)} {S : Set (Vertex n)}
    (φ : D.Iso (Digraph.cayley (Multiplicative (Vertex n)) (Multiplicative.ofAdd '' S)))
    (hS : S.ncard = 3) (v : Vertex n) : D.outDegree v = 3 := by
  rw [← φ.outDegree_eq v, Digraph.outDegree_eq_ncard, Digraph.ncard_outNeighborSet_cayley,
    Set.ncard_image_of_injective _ Multiplicative.ofAdd.injective, hS]

private lemma cayley_iso_inDegree {n : ℕ} {D : Digraph (Vertex n)} {S : Set (Vertex n)}
    (φ : D.Iso (Digraph.cayley (Multiplicative (Vertex n)) (Multiplicative.ofAdd '' S)))
    (hS : S.ncard = 3) (v : Vertex n) : D.inDegree v = 3 := by
  rw [← φ.inDegree_eq v, Digraph.inDegree_eq_ncard, Digraph.ncard_inNeighborSet_cayley,
    Set.ncard_image_of_injective _ Multiplicative.ofAdd.injective, hS]

private lemma arcCount_of_outDegree {n : ℕ} {D : Digraph (Vertex n)} (h : ∀ v, D.outDegree v = 3) :
    D.arcCount = 3 * 4 ^ n := by
  rw [← Digraph.sum_outDegree_eq_arcCount]
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [card_vertex, mul_comm]

/-- Every vertex in $\overrightarrow{\mathcal{AT}}_n$ ($n > 0$) has out-degree $3$. -/
theorem outDegree_arrowheadDigraph {n : ℕ} (hn : 0 < n) (v : Vertex n) :
    (arrowheadDigraph n).outDegree v = 3 :=
  cayley_iso_outDegree (arrowheadDigraphIsoCayley n) (ncard_arrowheadGenPos hn) v

/-- Every vertex in $\overrightarrow{\mathcal{AT}}_n$ ($n > 0$) has in-degree $3$. -/
theorem inDegree_arrowheadDigraph {n : ℕ} (hn : 0 < n) (v : Vertex n) :
    (arrowheadDigraph n).inDegree v = 3 :=
  cayley_iso_inDegree (arrowheadDigraphIsoCayley n) (ncard_arrowheadGenPos hn) v

/-- Every vertex in $\overrightarrow{\mathcal{DT}}_n$ ($n > 0$) has out-degree $3$. -/
theorem outDegree_diamondDigraph {n : ℕ} (hn : 0 < n) (v : Vertex n) :
    (diamondDigraph n).outDegree v = 3 :=
  cayley_iso_outDegree (diamondDigraphIsoCayley n) (ncard_diamondGenPos hn) v

/-- Every vertex in $\overrightarrow{\mathcal{DT}}_n$ ($n > 0$) has in-degree $3$. -/
theorem inDegree_diamondDigraph {n : ℕ} (hn : 0 < n) (v : Vertex n) :
    (diamondDigraph n).inDegree v = 3 :=
  cayley_iso_inDegree (diamondDigraphIsoCayley n) (ncard_diamondGenPos hn) v

/-- Total number of directed arcs in $\overrightarrow{\mathcal{AT}}_n$ ($n > 0$): $3 \cdot 4^n$. -/
theorem arcCount_arrowheadDigraph {n : ℕ} (hn : 0 < n) : (arrowheadDigraph n).arcCount =
    3 * 4 ^ n :=
  arcCount_of_outDegree (outDegree_arrowheadDigraph hn)

/-- Total number of directed arcs in $\overrightarrow{\mathcal{DT}}_n$ ($n > 0$): $3 \cdot 4^n$. -/
theorem arcCount_diamondDigraph {n : ℕ} (hn : 0 < n) : (diamondDigraph n).arcCount = 3 * 4 ^ n :=
  arcCount_of_outDegree (outDegree_diamondDigraph hn)

private lemma degree_torusGraph_of_pos {n : ℕ} (hn : 0 < n) (v : Vertex n)
    [Fintype ((torusGraph n).neighborSet v)] :
    (torusGraph n).degree v = (arrowheadGen n).ncard := by
  have hset : (torusGraph n).neighborSet v = (fun s ↦ v + s) '' arrowheadGen n := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, torusGraph_adj, Set.mem_image]
    refine ⟨fun ⟨_, hw⟩ ↦ ⟨w - v, hw, add_sub_cancel v w⟩, fun ⟨s, hs, h⟩ ↦ ?_⟩
    subst h
    exact ⟨fun heq ↦ zero_notMem_arrowheadGen hn ((add_eq_left.mp heq.symm) ▸ hs),
      by simpa using hs⟩
  have hdeg : ((torusGraph n).neighborSet v).ncard = (torusGraph n).degree v := by
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset]
    rfl
  rw [← hdeg, hset, Set.ncard_image_of_injective _ (add_right_injective v)]

/-- For $n > 0$, $2 |E(\mathcal{T}_n)| = |S| \cdot 4^n$. -/
theorem twice_card_edgeFinset_torusGraph_of_pos {n : ℕ} (hn : 0 < n)
    [inst : Fintype (torusGraph n).edgeSet] :
    2 * (torusGraph n).edgeFinset.card = (arrowheadGen n).ncard * 4 ^ n := by
  let hdec : DecidableRel (torusGraph n).Adj := Classical.decRel _
  have hsum := @SimpleGraph.sum_degrees_eq_twice_card_edges (Vertex n) (torusGraph n)
    inferInstance hdec
  have hdeg : ∀ (v : Vertex n) [Fintype ((torusGraph n).neighborSet v)],
      (torusGraph n).degree v = (arrowheadGen n).ncard := fun v _ ↦ degree_torusGraph_of_pos hn v
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hcard : ∀ inst1 inst2 : Fintype (torusGraph n).edgeSet,
      @Finset.card _ (@SimpleGraph.edgeFinset _ (torusGraph n) inst1) =
        @Finset.card _ (@SimpleGraph.edgeFinset _ (torusGraph n) inst2) :=
    fun inst1 inst2 ↦ congrArg Finset.card (by ext e; simp only [SimpleGraph.mem_edgeFinset])
  rw [hcard inst _, ← hsum, card_vertex, mul_comm]

/-- Every vertex in $\mathcal{T}_n$ ($n > 1$) has degree $6$. -/
theorem degree_torusGraph {n : ℕ} (hn : 1 < n) (v : Vertex n)
    [Fintype ((torusGraph n).neighborSet v)] : (torusGraph n).degree v = 6 := by
  rw [degree_torusGraph_of_pos (by omega) v, ncard_arrowheadGen hn]

/-- Total number of undirected edges in $\mathcal{T}_n$ ($n > 1$): $3 \cdot 4^n$. -/
theorem card_edgeFinset_torusGraph {n : ℕ} (hn : 1 < n) [Fintype (torusGraph n).edgeSet] :
    (torusGraph n).edgeFinset.card = 3 * 4 ^ n := by
  have h2 := twice_card_edgeFinset_torusGraph_of_pos (by omega : 0 < n)
  rw [ncard_arrowheadGen hn] at h2
  omega

/-! ### Recursive dilation embeddings and subgroups $G_{n,k}$ -/

@[simp] theorem dilationHom_t1 {n k : ℕ} (hk : k ≤ n) :
    dilationHom n k hk (t1 (n - k)) = 2 ^ k • t1 n := by
  have ht : t1 (n - k) = (((1 : ℕ) : ZMod (2 ^ (n - k))), ((1 : ℕ) : ZMod (2 ^ (n - k)))) := by
    ext <;> simp
  rw [ht, dilationHom_natCast]
  ext <;> simp [nsmul_eq_mul]

@[simp] theorem dilationHom_t2 {n k : ℕ} (hk : k ≤ n) :
    dilationHom n k hk (t2 (n - k)) = 2 ^ k • t2 n := by
  have ht : t2 (n - k) = (((1 : ℕ) : ZMod (2 ^ (n - k))), ((0 : ℕ) : ZMod (2 ^ (n - k)))) := by
    ext <;> simp
  rw [ht, dilationHom_natCast]
  ext <;> simp [nsmul_eq_mul]

@[simp] theorem dilationHom_t3 {n k : ℕ} (hk : k ≤ n) :
    dilationHom n k hk (t3 (n - k)) = 2 ^ k • t3 n := by
  have ht : t3 (n - k) = (((0 : ℕ) : ZMod (2 ^ (n - k))), ((1 : ℕ) : ZMod (2 ^ (n - k)))) := by
    ext <;> simp
  rw [ht, dilationHom_natCast]
  ext <;> simp [nsmul_eq_mul]

@[simp] theorem dilationHom_s1 {n k : ℕ} (hk : k ≤ n) :
    dilationHom n k hk (s1 (n - k)) = 2 ^ k • s1 n := by
  rw [← neg_t1, map_neg, dilationHom_t1 hk, ← smul_neg, neg_t1]

@[simp] theorem dilationHom_s2 {n k : ℕ} (hk : k ≤ n) :
    dilationHom n k hk (s2 (n - k)) = 2 ^ k • s2 n := by
  have hs : s2 (n - k) = t2 (n - k) := by ext <;> simp
  have hs' : s2 n = t2 n := by ext <;> simp
  rw [hs, hs', dilationHom_t2 hk]

@[simp] theorem dilationHom_s3 {n k : ℕ} (hk : k ≤ n) :
    dilationHom n k hk (s3 (n - k)) = 2 ^ k • s3 n := by
  have hs : s3 (n - k) = t3 (n - k) := by ext <;> simp
  have hs' : s3 n = t3 n := by ext <;> simp
  rw [hs, hs', dilationHom_t3 hk]

private lemma image_dilationHom_triple {n k : ℕ} (hk : k ≤ n)
    {a₁ b₁ c₁ : Vertex (n - k)} {a₂ b₂ c₂ : Vertex n}
    (ha : dilationHom n k hk a₁ = 2 ^ k • a₂) (hb : dilationHom n k hk b₁ = 2 ^ k • b₂)
    (hc : dilationHom n k hk c₁ = 2 ^ k • c₂) : dilationHom n k hk ''
      ({a₁, b₁, c₁} : Set (Vertex (n - k))) = (2 ^ k • ·) '' ({a₂, b₂, c₂} : Set (Vertex n)) := by
  ext v
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨u, rfl | rfl | rfl, rfl⟩ <;> [exact ⟨a₂, Or.inl rfl, ha.symm⟩;
    exact ⟨b₂, Or.inr (Or.inl rfl), hb.symm⟩; exact ⟨c₂, Or.inr (Or.inr rfl), hc.symm⟩],
    by rintro ⟨u, rfl | rfl | rfl, rfl⟩ <;> [exact ⟨a₁, Or.inl rfl, ha⟩;
    exact ⟨b₁, Or.inr (Or.inl rfl), hb⟩; exact ⟨c₁, Or.inr (Or.inr rfl), hc⟩]⟩

/-- Image of $S^+$ under dilation equals $2^k S^+$. -/
theorem image_dilationHom_arrowheadGenPos {n k : ℕ} (hk : k ≤ n) :
    dilationHom n k hk '' arrowheadGenPos (n - k) = (2 ^ k • ·) '' arrowheadGenPos n := by
  rw [arrowheadGenPos_def, arrowheadGenPos_def]
  exact image_dilationHom_triple hk (dilationHom_s1 hk) (dilationHom_s2 hk) (dilationHom_s3 hk)

/-- Image of $T^+$ under dilation equals $2^k T^+$. -/
theorem image_dilationHom_diamondGenPos {n k : ℕ} (hk : k ≤ n) :
    dilationHom n k hk '' diamondGenPos (n - k) = (2 ^ k • ·) '' diamondGenPos n := by
  rw [diamondGenPos_def, diamondGenPos_def]
  exact image_dilationHom_triple hk (dilationHom_t1 hk) (dilationHom_t2 hk) (dilationHom_t3 hk)

/-- Image of $S$ under dilation equals $2^k S$. -/
theorem image_dilationHom_arrowheadGen {n k : ℕ} (hk : k ≤ n) :
    dilationHom n k hk '' arrowheadGen (n - k) = (2 ^ k • ·) '' arrowheadGen n := by
  rw [arrowheadGen_def, arrowheadGen_def, Set.image_union, Set.image_union,
    image_dilationHom_arrowheadGenPos hk, arrowheadGenNeg_def, arrowheadGenNeg_def]
  refine congrArg₂ (· ∪ ·) rfl (image_dilationHom_triple hk ?_ ?_ ?_) <;> simp

/-- $G_{n,0} = G_n$. -/
@[simp] theorem dilationSubgroup_zero (n : ℕ) : dilationSubgroup n 0 (Nat.zero_le n) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  refine ⟨v, ?_⟩
  have hv : v = (((v.1.val : ℕ) : ZMod (2 ^ (n - 0))), ((v.2.val : ℕ) : ZMod (2 ^ (n - 0)))) := by
    ext <;> simp
  conv_lhs => rw [hv, dilationHom_natCast]
  ext <;> simp

/-- $G_{n,n} = G_0 = \{(0, 0)\}$. -/
@[simp] theorem dilationSubgroup_self (n : ℕ) : dilationSubgroup n n le_rfl = ⊥ := by
  have : Subsingleton (ZMod (2 ^ (n - n))) := by
    simp only [Nat.sub_self, pow_zero]
    infer_instance
  rw [eq_bot_iff]
  rintro v ⟨u, rfl⟩
  rw [Subsingleton.elim u 0, map_zero]
  rfl

@[simp, grind =] theorem mem_dilationArrowheadGenPos {n k : ℕ} (hk : k ≤ n)
    {v : dilationSubgroup n k hk} : v ∈ dilationArrowheadGenPos n k hk ↔
      ∃ u ∈ arrowheadGenPos (n - k), dilationHom n k hk u = v.1 := by
  rw [dilationArrowheadGenPos_def, Set.mem_image]
  simp only [Subtype.ext_iff]

@[simp, grind =] theorem mem_dilationDiamondGenPos {n k : ℕ} (hk : k ≤ n)
    {v : dilationSubgroup n k hk} : v ∈ dilationDiamondGenPos n k hk ↔
      ∃ u ∈ diamondGenPos (n - k), dilationHom n k hk u = v.1 := by
  rw [dilationDiamondGenPos_def, Set.mem_image]
  simp only [Subtype.ext_iff]

@[simp, grind =] theorem mem_dilationArrowheadGen {n k : ℕ} (hk : k ≤ n)
    {v : dilationSubgroup n k hk} : v ∈ dilationArrowheadGen n k hk ↔
      ∃ u ∈ arrowheadGen (n - k), dilationHom n k hk u = v.1 := by
  rw [dilationArrowheadGen_def, Set.mem_image]
  simp only [Subtype.ext_iff]

private lemma dilationCayley_adj {n k : ℕ} (hk : k ≤ n) (S : Set (dilationSubgroup n k hk))
    (u v : dilationSubgroup n k hk) : (Digraph.cayley (Multiplicative (dilationSubgroup n k hk))
      (Multiplicative.ofAdd '' S)).Adj (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) ↔
      v - u ∈ S := by
  rw [Digraph.cayley_adj, Set.mem_image]
  refine ⟨fun ⟨s, hs, h⟩ ↦ ?_, fun h ↦ ⟨v - u, h, by simp [sub_eq_neg_add]⟩⟩
  have h' : s = v - u := by simpa [sub_eq_neg_add] using congrArg Multiplicative.toAdd h
  exact h' ▸ hs

@[simp, grind =] theorem dilationArrowheadDigraph_adj {n k : ℕ} (hk : k ≤ n)
    (u v : dilationSubgroup n k hk) :
    (dilationArrowheadDigraph n k hk).Adj u v ↔ v - u ∈ dilationArrowheadGenPos n k hk := by
  rw [dilationArrowheadDigraph_def]
  exact dilationCayley_adj hk (dilationArrowheadGenPos n k hk) u v

@[simp, grind =] theorem dilationDiamondDigraph_adj {n k : ℕ} (hk : k ≤ n)
    (u v : dilationSubgroup n k hk) :
    (dilationDiamondDigraph n k hk).Adj u v ↔ v - u ∈ dilationDiamondGenPos n k hk := by
  rw [dilationDiamondDigraph_def]
  exact dilationCayley_adj hk (dilationDiamondGenPos n k hk) u v

private lemma neg_mem_dilationArrowheadGen {n k : ℕ} (hk : k ≤ n)
    {v : dilationSubgroup n k hk} (hv : v ∈ dilationArrowheadGen n k hk) :
    -v ∈ dilationArrowheadGen n k hk := by
  rw [mem_dilationArrowheadGen] at hv ⊢
  rcases hv with ⟨u, hu, h⟩
  exact ⟨-u, neg_mem_arrowheadGen hu, by rw [map_neg, h]; rfl⟩

@[simp, grind =] theorem dilationTorusGraph_adj {n k : ℕ} (hk : k ≤ n)
    (u v : dilationSubgroup n k hk) :
    (dilationTorusGraph n k hk).Adj u v ↔ u ≠ v ∧ v - u ∈ dilationArrowheadGen n k hk := by
  rw [dilationTorusGraph_def, SimpleGraph.addCayley_adj]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ Or.inl (by simpa [sub_eq_neg_add] using h)⟩
  rintro (h | h)
  · simpa [sub_eq_neg_add] using h
  · simpa [sub_eq_neg_add] using neg_mem_dilationArrowheadGen hk h

/-- Additive group isomorphism $G_{n-k} \simeq+ G_{n,k}$ induced by `dilationHom`. -/
noncomputable def dilationAddEquiv (n k : ℕ) (hk : k ≤ n) :
    Vertex (n - k) ≃+ dilationSubgroup n k hk where
  toEquiv := Equiv.ofInjective (dilationHom n k hk) (dilationHom_injective hk)
  map_add' x y := Subtype.ext (map_add (dilationHom n k hk) x y)

@[simp] theorem dilationAddEquiv_apply {n k : ℕ} (hk : k ≤ n) (u : Vertex (n - k)) :
    (dilationAddEquiv n k hk u : Vertex n) = dilationHom n k hk u := rfl

private lemma dilationHom_mem_image_iff {n k : ℕ} (hk : k ≤ n) (S : Set (Vertex (n - k)))
    (a b : Vertex (n - k)) : (∃ u ∈ S, dilationHom n k hk u =
      (dilationAddEquiv n k hk b : Vertex n) - (dilationAddEquiv n k hk a : Vertex n)) ↔
      b - a ∈ S := by
  simp only [dilationAddEquiv_apply, ← map_sub, (dilationHom_injective hk).eq_iff, exists_eq_right]

/-- Isomorphism $\overrightarrow{\mathcal{AT}}_{n-k} \simeq \overrightarrow{\mathcal{AT}}_{n,k}$. -/
noncomputable def dilationArrowheadDigraphIso (n k : ℕ) (hk : k ≤ n) :
    (arrowheadDigraph (n - k)).Iso (dilationArrowheadDigraph n k hk) where
  toEquiv := (dilationAddEquiv n k hk).toEquiv
  map_rel_iff' := @fun a b ↦ by
    rw [dilationArrowheadDigraph_adj, mem_dilationArrowheadGenPos, arrowheadDigraph_adj]
    exact dilationHom_mem_image_iff hk (arrowheadGenPos (n - k)) a b

/-- Isomorphism $\overrightarrow{\mathcal{DT}}_{n-k} \simeq \overrightarrow{\mathcal{DT}}_{n,k}$. -/
noncomputable def dilationDiamondDigraphIso (n k : ℕ) (hk : k ≤ n) :
    (diamondDigraph (n - k)).Iso (dilationDiamondDigraph n k hk) where
  toEquiv := (dilationAddEquiv n k hk).toEquiv
  map_rel_iff' := @fun a b ↦ by
    rw [dilationDiamondDigraph_adj, mem_dilationDiamondGenPos, diamondDigraph_adj]
    exact dilationHom_mem_image_iff hk (diamondGenPos (n - k)) a b

/-- Isomorphism $\mathcal{T}_{n-k} \simeq_g \mathcal{T}_{n,k}$. -/
noncomputable def dilationTorusGraphIso (n k : ℕ) (hk : k ≤ n) :
    torusGraph (n - k) ≃g dilationTorusGraph n k hk where
  toEquiv := (dilationAddEquiv n k hk).toEquiv
  map_rel_iff' := @fun a b ↦ by
    rw [dilationTorusGraph_adj, mem_dilationArrowheadGen, torusGraph_adj]
    exact and_congr (dilationAddEquiv n k hk).injective.ne_iff
      (dilationHom_mem_image_iff hk (arrowheadGen (n - k)) a b)

private lemma closure_arrowheadGenPos (m : ℕ) : AddSubgroup.closure (arrowheadGenPos m) = ⊤ := by
  refine eq_top_iff.mpr fun u _ ↦ ?_
  rw [show u = u.1.val • s2 m + u.2.val • s3 m from by ext <;> simp]
  exact AddSubgroup.add_mem _
    (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp [s2_def])) _)
    (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp [s3_def])) _)

private lemma closure_diamondGenPos (m : ℕ) : AddSubgroup.closure (diamondGenPos m) = ⊤ := by
  refine eq_top_iff.mpr fun u _ ↦ ?_
  rw [show u = u.1.val • t2 m + u.2.val • t3 m from by ext <;> simp]
  exact AddSubgroup.add_mem _
    (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp [t2_def])) _)
    (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp [t3_def])) _)

/-- $2^k S^+$ generates $G_{n,k}$. -/
theorem closure_dilationArrowheadGenPos {n k : ℕ} (hk : k ≤ n) :
    AddSubgroup.closure (dilationArrowheadGenPos n k hk) = ⊤ := by
  rw [← (dilationAddEquiv n k hk).toAddMonoidHom.range_eq_top.mpr
    (dilationAddEquiv n k hk).surjective, AddMonoidHom.range_eq_map,
    ← closure_arrowheadGenPos (n - k), AddMonoidHom.map_closure]
  rfl

/-- The subgroup of $G_n$ generated by $2^k S^+$ equals $G_{n,k}$ (Definition 2.2). -/
theorem closure_nsmul_arrowheadGenPos {n k : ℕ} (hk : k ≤ n) :
    AddSubgroup.closure ((2 ^ k • ·) '' arrowheadGenPos n) = dilationSubgroup n k hk := by
  rw [← image_dilationHom_arrowheadGenPos hk, ← AddMonoidHom.map_closure, closure_arrowheadGenPos,
    ← AddMonoidHom.range_eq_map, dilationSubgroup_def]

/-- The subgroup of $G_n$ generated by $2^k T^+$ equals $G_{n,k}$. -/
theorem closure_nsmul_diamondGenPos {n k : ℕ} (hk : k ≤ n) :
    AddSubgroup.closure ((2 ^ k • ·) '' diamondGenPos n) = dilationSubgroup n k hk := by
  rw [← image_dilationHom_diamondGenPos hk, ← AddMonoidHom.map_closure, closure_diamondGenPos,
    ← AddMonoidHom.range_eq_map, dilationSubgroup_def]

/-- The subgroup of $G_n$ generated by $2^k S$ equals $G_{n,k}$. -/
theorem closure_nsmul_arrowheadGen {n k : ℕ} (hk : k ≤ n) :
    AddSubgroup.closure ((2 ^ k • ·) '' arrowheadGen n) = dilationSubgroup n k hk := by
  have hsub : arrowheadGenPos (n - k) ⊆ arrowheadGen (n - k) := by
    rw [arrowheadGen_def]
    exact Set.subset_union_left
  have hcl : AddSubgroup.closure (arrowheadGen (n - k)) = ⊤ :=
    top_unique (closure_arrowheadGenPos (n - k) ▸ AddSubgroup.closure_mono hsub)
  rw [← image_dilationHom_arrowheadGen hk, ← AddMonoidHom.map_closure, hcl,
    ← AddMonoidHom.range_eq_map, dilationSubgroup_def]

end Papers.arxiv_2205_00489
