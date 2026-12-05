module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debabani Chowdhury, Debesh K. Das, Bhargab
   B. Bhattacharya, "Improved Upper Bound on Independent Domination Number for Hypercubes",
   arXiv:2205.06671 (v1), https://arxiv.org/abs/2205.06671. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Independent
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

/-!
# Hypercube Independent Domination Lower Bound and Iterative Doubling Construction (Procedure 1)

This module formalizes Sections 1–3 of Debabani Chowdhury, Debesh K. Das, and Bhargab B.
Bhattacharya, *"Improved Upper Bound on Independent Domination Number for Hypercubes"*
(`arXiv:2205.06671v1`), under standard Lean axioms:

1. **Section 2 — Concepts, Techniques, and Sphere-Packing Lower Bound**:
   On the canonical $n$-dimensional hypercube graph `SimpleGraph.hypercubeGraph n` with vertex set
   `Fin n → Bool` of cardinality $2^n$ and uniform vertex degree $n$, every closed neighborhood has
   cardinality $n + 1$. Consequently, any dominating or independent dominating set $S$ satisfies
   $2^n \le |S|(n + 1)$, yielding both the floor lower bound
   $\lfloor 2^n / (n + 1) \rfloor \le \alpha_n$ (`div_succ_le_indepDominationNumber`) and the sharp
   ceiling form $\lceil 2^n / (n + 1) \rceil \le \alpha_n$
   (`ceil_div_succ_le_indepDominationNumber`).
2. **Section 3 — Iterative Construction of an Independent Dominating Set (Procedure 1)**:
   Given an independent dominating set $S_n$ of $Q_n$ (for dimension $n \ge 1$, modeled on
   `Fin (n + 1) → Bool`), Procedure 1 forms the LSB-complemented set $S'_n$ (`procedure1ShiftedSet`
   via `flipLSB`), appends a most-significant bit $b \in \{0, 1\}$ to every vertex of $S_n$ and
   $\overline{b}$ to every vertex of $S'_n$ (`snocMSB`), and takes their union (`procedure1`).
   We prove that $|S_{n+1}| = 2 |S_n|$ (`card_procedure1`) and that $S_{n+1}$ is an independent
   dominating set of $Q_{n+1}$ (`isIndepDominatingSet_procedure1`), establishing the doubling
   recurrences $\alpha_{n+1} \le 2 \alpha_n$ and $\alpha_n \le 2^{n-m} \alpha_m$ ($m \le n$) as well
   as the small-dimension values $\alpha_0 = 1$, $\alpha_1 = 1$, $\alpha_2 = 2$, $\alpha_3 = 2$,
   and $\alpha_4 = 4$.

## Main declarations

* `Papers.arxiv_2205_06671.card_hypercube_vertices`,
  `Papers.arxiv_2205_06671.card_closedNeighborFinset_hypercubeGraph`,
  `Papers.arxiv_2205_06671.two_pow_le_card_mul_succ_of_isDominatingSet`,
  `Papers.arxiv_2205_06671.two_pow_le_card_mul_succ_of_isIndepDominatingSet`,
  `Papers.arxiv_2205_06671.two_pow_le_indepDominationNumber_mul_succ`,
  `Papers.arxiv_2205_06671.div_succ_le_indepDominationNumber`,
  `Papers.arxiv_2205_06671.ceil_div_succ_le_indepDominationNumber`.
* `Papers.arxiv_2205_06671.flipLSB`, `Papers.arxiv_2205_06671.flipLSBEquiv`,
  `Papers.arxiv_2205_06671.flipLSBAut`,
  `Papers.arxiv_2205_06671.adj_hypercubeGraph_flipLSB`,
  `Papers.arxiv_2205_06671.hammingDist_flipLSB_self`,
  `Papers.arxiv_2205_06671.hammingDist_flipLSB_flipLSB`.
* `Papers.arxiv_2205_06671.procedure1ShiftedSet`,
  `Papers.arxiv_2205_06671.card_procedure1ShiftedSet`,
  `Papers.arxiv_2205_06671.isIndepSet_procedure1ShiftedSet_iff`,
  `Papers.arxiv_2205_06671.isDominatingSet_procedure1ShiftedSet_iff`,
  `Papers.arxiv_2205_06671.isIndepDominatingSet_procedure1ShiftedSet_iff`,
  `Papers.arxiv_2205_06671.disjoint_procedure1ShiftedSet_of_isIndepSet`.
* `Papers.arxiv_2205_06671.snocMSB`, `Papers.arxiv_2205_06671.snocMSBEmbedding`,
  `Papers.arxiv_2205_06671.hammingDist_snocMSB_snocMSB`,
  `Papers.arxiv_2205_06671.hypercubeGraph_adj_snocMSB_same_iff`,
  `Papers.arxiv_2205_06671.hypercubeGraph_adj_snocMSB_not_iff`.
* `Papers.arxiv_2205_06671.procedure1`,
  `Papers.arxiv_2205_06671.card_procedure1`,
  `Papers.arxiv_2205_06671.isIndepSet_procedure1`,
  `Papers.arxiv_2205_06671.isDominatingSet_procedure1`,
  `Papers.arxiv_2205_06671.isIndepDominatingSet_procedure1`.
* `Papers.arxiv_2205_06671.exists_isIndepDominatingSet_succ_card_eq_two_mul`,
  `Papers.arxiv_2205_06671.exists_isIndepDominatingSet_card_eq_pow_sub_mul`,
  `Papers.arxiv_2205_06671.indepDominationNumber_hypercubeGraph_succ_le`,
  `Papers.arxiv_2205_06671.indepDominationNumber_hypercubeGraph_add_le`,
  `Papers.arxiv_2205_06671.indepDominationNumber_hypercubeGraph_le_pow_sub_mul`.
* `Papers.arxiv_2205_06671.indepDominationNumber_hypercubeGraph_zero`,
  `Papers.arxiv_2205_06671.indepDominationNumber_hypercubeGraph_one`,
  `Papers.arxiv_2205_06671.indepDominationNumber_hypercubeGraph_two`,
  `Papers.arxiv_2205_06671.indepDominationNumber_hypercubeGraph_three`,
  `Papers.arxiv_2205_06671.indepDominationNumber_hypercubeGraph_four`.

## Source correspondence

Corresponds to Sections 1–3 of `main.tex` (`arXiv:2205.06671v1`):
* Section 1 (line 179, small-dimension benchmark values $\alpha_1 = 1$, $\alpha_2 = 2$,
  $\alpha_3 = 2$, $\alpha_4 = 4$): `indepDominationNumber_hypercubeGraph_zero`,
  `indepDominationNumber_hypercubeGraph_one`, `indepDominationNumber_hypercubeGraph_two`,
  `indepDominationNumber_hypercubeGraph_three`, `indepDominationNumber_hypercubeGraph_four`.
* Section 2 (`\label{concept}`, lines 207–246) and Lemma 1
  (`\label{lower_bound}`, line 241): `card_hypercube_vertices`,
  `card_closedNeighborFinset_hypercubeGraph`,
  `two_pow_le_card_mul_succ_of_isDominatingSet`,
  `two_pow_le_card_mul_succ_of_isIndepDominatingSet`,
  `two_pow_le_indepDominationNumber_mul_succ`,
  `div_succ_le_indepDominationNumber`,
  `ceil_div_succ_le_indepDominationNumber`.
* Section 3 (Procedure 1, lines 247–262): `flipLSB`, `flipLSBEquiv`, `flipLSBAut`,
  `procedure1ShiftedSet`, `snocMSB`, `snocMSBEmbedding`, `procedure1`.
* Section 3, Lemma 2 (`\label{twice_cardinality}`, line 263): `card_procedure1`.
* Section 3, Lemma 3 (line 268): `isIndepSet_procedure1`, `isDominatingSet_procedure1`,
  `isIndepDominatingSet_procedure1`, `exists_isIndepDominatingSet_succ_card_eq_two_mul`,
  `exists_isIndepDominatingSet_card_eq_pow_sub_mul`,
  `indepDominationNumber_hypercubeGraph_succ_le`,
  `indepDominationNumber_hypercubeGraph_add_le`,
  `indepDominationNumber_hypercubeGraph_le_pow_sub_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2205_06671

open Finset Function SimpleGraph

/-! ### 1. Section 2: Hypercube Vertex/Neighborhood Counts and Sphere-Packing Lower Bound -/

section LowerBound

/-- The vertex set `Fin n → Bool` of the $n$-dimensional hypercube graph $Q_n$ has cardinality
$2^n$. -/
theorem card_hypercube_vertices (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp

/-- Every closed neighborhood $N[v]$ in the $n$-dimensional hypercube graph $Q_n$ contains
$n + 1$ vertices (the vertex $v$ together with its $n$ neighbors at unit Hamming distance). -/
theorem card_closedNeighborFinset_hypercubeGraph {n : ℕ} (v : Fin n → Bool) :
    ((hypercubeGraph n).closedNeighborFinset v).card = n + 1 := by
  rw [(hypercubeGraph n).closedNeighborFinset_def v,
    Finset.card_insert_of_notMem ((hypercubeGraph n).notMem_neighborFinset_self v),
    (hypercubeGraph n).card_neighborFinset_eq_degree v, degree_hypercubeGraph, Nat.add_comm]

/-- Sphere-packing lower bound for any dominating finset `S` of $Q_n$: since each vertex in `S`
dominates itself and at most $n$ neighbors, $2^n \le |S|(n + 1)$. -/
theorem two_pow_le_card_mul_succ_of_isDominatingSet {n : ℕ} {S : Finset (Fin n → Bool)}
    (hS : (hypercubeGraph n).IsDominatingSet (S : Set (Fin n → Bool))) :
    2 ^ n ≤ S.card * (n + 1) := by
  calc
    2 ^ n = (Finset.univ : Finset (Fin n → Bool)).card := by simp
    _ = (S.biUnion (hypercubeGraph n).closedNeighborFinset).card := by
      rw [← (hypercubeGraph n).finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset,
        ((hypercubeGraph n).isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ S).mp hS]
    _ ≤ ∑ v ∈ S, ((hypercubeGraph n).closedNeighborFinset v).card := Finset.card_biUnion_le
    _ = ∑ _v ∈ S, (n + 1) := Finset.sum_congr rfl fun v _ ↦
      card_closedNeighborFinset_hypercubeGraph v
    _ = S.card * (n + 1) := by rw [Finset.sum_const, smul_eq_mul]

/-- Sphere-packing lower bound for any independent dominating finset `S` of $Q_n$:
$2^n \le |S|(n + 1)$. -/
theorem two_pow_le_card_mul_succ_of_isIndepDominatingSet {n : ℕ} {S : Finset (Fin n → Bool)}
    (hS : (hypercubeGraph n).IsIndepDominatingSet (S : Set (Fin n → Bool))) :
    2 ^ n ≤ S.card * (n + 1) :=
  two_pow_le_card_mul_succ_of_isDominatingSet hS.isDominatingSet

/-- Multiplicative sphere-packing lower bound on the independent domination number $\alpha_n$ of
$Q_n$: $2^n \le \alpha_n (n + 1)$. -/
theorem two_pow_le_indepDominationNumber_mul_succ (n : ℕ) :
    2 ^ n ≤ (hypercubeGraph n).indepDominationNumber * (n + 1) := by
  obtain ⟨S, hS, hcard⟩ :=
    (hypercubeGraph n).exists_isIndepDominatingSet_card_eq_indepDominationNumber
  exact hcard ▸ two_pow_le_card_mul_succ_of_isIndepDominatingSet hS

/-- Floor lower bound on the independent domination number $\alpha_n$ of the $n$-dimensional
hypercube $Q_n$: $\lfloor 2^n / (n + 1) \rfloor \le \alpha_n$. -/
theorem div_succ_le_indepDominationNumber (n : ℕ) :
    2 ^ n / (n + 1) ≤ (hypercubeGraph n).indepDominationNumber :=
  Nat.div_le_of_le_mul <| by
    rw [Nat.mul_comm]
    exact two_pow_le_indepDominationNumber_mul_succ n

/-- Rational ceiling lower bound on the independent domination number $\alpha_n$ of the
$n$-dimensional hypercube $Q_n$: $\lceil 2^n / (n + 1) \rceil \le \alpha_n$. -/
theorem ceil_div_succ_le_indepDominationNumber (n : ℕ) :
    ⌈(2 ^ n : ℚ) / (n + 1 : ℚ)⌉₊ ≤ (hypercubeGraph n).indepDominationNumber := by
  have h := (hypercubeGraph n).ceil_card_div_one_add_maxDegree_le_indepDominationNumber
  simpa [card_hypercube_vertices, maxDegree_hypercubeGraph, add_comm] using h

end LowerBound

/-! ### 2. Section 3, Step 2: LSB Complement (`flipLSB`) and Hypercube Automorphism -/

section FlipLSB

/-- Step 2 of Procedure 1: given a vertex `v : Fin (n + 1) → Bool`, form the vertex `v'` that
differs from `v` purely in the least-significant bit (coordinate `0`). -/
def flipLSB {n : ℕ} (v : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  Function.update v 0 (!v 0)

/-- Definitional unfolding of `flipLSB`. -/
lemma flipLSB_def {n : ℕ} (v : Fin (n + 1) → Bool) :
    flipLSB v = Function.update v 0 (!v 0) := rfl

/-- At coordinate `0`, `flipLSB v` negates the least-significant bit of `v`. -/
@[simp, grind =]
lemma flipLSB_apply_zero {n : ℕ} (v : Fin (n + 1) → Bool) :
    flipLSB v 0 = !v 0 := by
  simp [flipLSB]

/-- At every nonzero coordinate `i ≠ 0`, `flipLSB v` agrees with `v`. -/
lemma flipLSB_apply_ne_zero {n : ℕ} (v : Fin (n + 1) → Bool) {i : Fin (n + 1)} (hi : i ≠ 0) :
    flipLSB v i = v i := by
  simp [flipLSB, hi]

/-- Complementing the least-significant bit is an involution on `Fin (n + 1) → Bool`. -/
theorem flipLSB_involutive (n : ℕ) : Function.Involutive (flipLSB (n := n)) := fun v ↦ by
  ext i
  by_cases hi : i = 0
  · subst hi; simp
  · simp [flipLSB_apply_ne_zero _ hi]

/-- Applying `flipLSB` twice returns the original vertex. -/
@[simp]
lemma flipLSB_flipLSB {n : ℕ} (v : Fin (n + 1) → Bool) :
    flipLSB (flipLSB v) = v :=
  flipLSB_involutive n v

/-- `flipLSB` is injective on `Fin (n + 1) → Bool`. -/
theorem flipLSB_injective (n : ℕ) : Function.Injective (flipLSB (n := n)) :=
  (flipLSB_involutive n).injective

/-- `flipLSB` is bijective on `Fin (n + 1) → Bool`. -/
theorem flipLSB_bijective (n : ℕ) : Function.Bijective (flipLSB (n := n)) :=
  (flipLSB_involutive n).bijective

/-- Self-inverse permutation on `Fin (n + 1) → Bool` induced by `flipLSB`. -/
def flipLSBEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool) :=
  (flipLSB_involutive n).toPerm

@[simp, grind =]
lemma flipLSBEquiv_apply {n : ℕ} (v : Fin (n + 1) → Bool) :
    flipLSBEquiv n v = flipLSB v := rfl

@[simp]
lemma flipLSBEquiv_symm (n : ℕ) :
    (flipLSBEquiv n).symm = flipLSBEquiv n := rfl

/-- Every vertex `v : Fin (n + 1) → Bool` is adjacent in `hypercubeGraph (n + 1)` to its LSB
complement `flipLSB v`. -/
theorem adj_hypercubeGraph_flipLSB {n : ℕ} (v : Fin (n + 1) → Bool) :
    (hypercubeGraph (n + 1)).Adj v (flipLSB v) :=
  adj_hypercubeGraph_update v 0 (Bool.not_ne_self (v 0))

/-- A vertex `v` is never equal to its LSB complement `flipLSB v`. -/
theorem ne_flipLSB {n : ℕ} (v : Fin (n + 1) → Bool) : v ≠ flipLSB v :=
  (hypercubeGraph (n + 1)).ne_of_adj (adj_hypercubeGraph_flipLSB v)

/-- The Hamming distance between `v` and `flipLSB v` is `1`. -/
@[simp]
theorem hammingDist_flipLSB_self {n : ℕ} (v : Fin (n + 1) → Bool) :
    hammingDist v (flipLSB v) = 1 :=
  hypercubeGraph_adj_iff_hammingDist_eq_one.mp (adj_hypercubeGraph_flipLSB v)

/-- The Hamming distance between `flipLSB v` and `v` is `1`. -/
@[simp]
theorem hammingDist_self_flipLSB {n : ℕ} (v : Fin (n + 1) → Bool) :
    hammingDist (flipLSB v) v = 1 := by
  rw [hammingDist_comm, hammingDist_flipLSB_self]

/-- Complementing the least-significant bit preserves Hamming distance. -/
@[simp]
theorem hammingDist_flipLSB_flipLSB {n : ℕ} (u v : Fin (n + 1) → Bool) :
    hammingDist (flipLSB u) (flipLSB v) = hammingDist u v := by
  simp only [hammingDist]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i = 0
  · subst hi
    simp
  · rw [flipLSB_apply_ne_zero u hi, flipLSB_apply_ne_zero v hi]

/-- Complementing the least-significant bit is a graph automorphism of `hypercubeGraph (n + 1)`. -/
def flipLSBAut (n : ℕ) : hypercubeGraph (n + 1) ≃g hypercubeGraph (n + 1) where
  toEquiv := flipLSBEquiv n
  map_rel_iff' {u v} := by
    rw [hypercubeGraph_adj_iff_hammingDist_eq_one, hypercubeGraph_adj_iff_hammingDist_eq_one]
    exact hammingDist_flipLSB_flipLSB u v ▸ Iff.rfl

@[simp, grind =]
lemma flipLSBAut_apply {n : ℕ} (v : Fin (n + 1) → Bool) :
    flipLSBAut n v = flipLSB v := rfl

@[simp]
lemma flipLSBAut_symm (n : ℕ) :
    (flipLSBAut n).symm = flipLSBAut n := rfl

end FlipLSB

/-! ### 3. Section 3, Step 3: The LSB-Complemented Vertex Set $S'_n$ (`procedure1ShiftedSet`) -/

section ShiftedSet

/-- Step 3 of Procedure 1: the LSB-complemented vertex set
$S'_n = \{v' : v \in S_n\}$ obtained by flipping coordinate `0` of every vertex in `S`. -/
def procedure1ShiftedSet {n : ℕ} (S : Finset (Fin (n + 1) → Bool)) :
    Finset (Fin (n + 1) → Bool) :=
  S.map (flipLSBEquiv n).toEmbedding

/-- Definitional unfolding of `procedure1ShiftedSet`. -/
lemma procedure1ShiftedSet_def {n : ℕ} (S : Finset (Fin (n + 1) → Bool)) :
    procedure1ShiftedSet S = S.map (flipLSBEquiv n).toEmbedding := rfl

/-- Membership in `procedure1ShiftedSet S` holds if and only if `flipLSB v ∈ S`. -/
@[simp, grind =]
lemma mem_procedure1ShiftedSet {n : ℕ} {S : Finset (Fin (n + 1) → Bool)}
    {v : Fin (n + 1) → Bool} :
    v ∈ procedure1ShiftedSet S ↔ flipLSB v ∈ S := by
  rw [procedure1ShiftedSet_def, Finset.mem_map]
  refine ⟨fun ⟨u, hu, huv⟩ ↦ ?_, fun hv ↦ ⟨flipLSB v, hv, flipLSB_flipLSB v⟩⟩
  have h : u = flipLSB v := by
    simpa using congrArg flipLSB huv
  exact h ▸ hu

/-- Existential characterization of membership in `procedure1ShiftedSet S`. -/
lemma mem_procedure1ShiftedSet_iff_exists {n : ℕ} {S : Finset (Fin (n + 1) → Bool)}
    {v : Fin (n + 1) → Bool} :
    v ∈ procedure1ShiftedSet S ↔ ∃ u ∈ S, flipLSB u = v := by
  rw [procedure1ShiftedSet_def, Finset.mem_map]
  rfl

/-- `flipLSB v` belongs to `procedure1ShiftedSet S` if and only if `v ∈ S`. -/
lemma flipLSB_mem_procedure1ShiftedSet_iff {n : ℕ} {S : Finset (Fin (n + 1) → Bool)}
    {v : Fin (n + 1) → Bool} :
    flipLSB v ∈ procedure1ShiftedSet S ↔ v ∈ S := by
  rw [mem_procedure1ShiftedSet, flipLSB_flipLSB]

/-- The shifted set $S'_n$ has the same cardinality as $S_n$: $|S'_n| = |S_n|$. -/
@[simp]
theorem card_procedure1ShiftedSet {n : ℕ} (S : Finset (Fin (n + 1) → Bool)) :
    (procedure1ShiftedSet S).card = S.card :=
  Finset.card_map _

/-- Coercion of `procedure1ShiftedSet S` to `Set` is the image of `S` under the graph automorphism
`flipLSBAut n`. -/
lemma coe_procedure1ShiftedSet {n : ℕ} (S : Finset (Fin (n + 1) → Bool)) :
    ((procedure1ShiftedSet S : Finset (Fin (n + 1) → Bool)) : Set (Fin (n + 1) → Bool)) =
      flipLSBAut n '' (S : Set (Fin (n + 1) → Bool)) := by
  rw [procedure1ShiftedSet_def, Finset.coe_map]
  rfl

/-- `procedure1ShiftedSet S` is an independent set of `hypercubeGraph (n + 1)` if and only if `S`
is an independent set. -/
@[simp]
theorem isIndepSet_procedure1ShiftedSet_iff {n : ℕ} (S : Finset (Fin (n + 1) → Bool)) :
    (hypercubeGraph (n + 1)).IsIndepSet
        ((procedure1ShiftedSet S : Finset (Fin (n + 1) → Bool)) : Set (Fin (n + 1) → Bool)) ↔
      (hypercubeGraph (n + 1)).IsIndepSet (S : Set (Fin (n + 1) → Bool)) := by
  refine ⟨fun h u hu v hv huv hadj ↦ ?_, fun h u hu v hv huv hadj ↦ ?_⟩
  · have hu' : flipLSB u ∈ (procedure1ShiftedSet S : Set (Fin (n + 1) → Bool)) := by
      simpa using hu
    have hv' : flipLSB v ∈ (procedure1ShiftedSet S : Set (Fin (n + 1) → Bool)) := by
      simpa using hv
    exact h hu' hv' ((flipLSB_injective n).ne huv) ((flipLSBAut n).map_adj_iff.mpr hadj)
  · have hu' : flipLSB u ∈ (S : Set (Fin (n + 1) → Bool)) := by simpa using hu
    have hv' : flipLSB v ∈ (S : Set (Fin (n + 1) → Bool)) := by simpa using hv
    exact h hu' hv' ((flipLSB_injective n).ne huv) ((flipLSBAut n).map_adj_iff.mpr hadj)

/-- `procedure1ShiftedSet S` is a dominating set of `hypercubeGraph (n + 1)` if and only if `S` is
a dominating set. -/
@[simp]
theorem isDominatingSet_procedure1ShiftedSet_iff {n : ℕ} (S : Finset (Fin (n + 1) → Bool)) :
    (hypercubeGraph (n + 1)).IsDominatingSet
        ((procedure1ShiftedSet S : Finset (Fin (n + 1) → Bool)) : Set (Fin (n + 1) → Bool)) ↔
      (hypercubeGraph (n + 1)).IsDominatingSet (S : Set (Fin (n + 1) → Bool)) := by
  rw [coe_procedure1ShiftedSet]
  exact (flipLSBAut n).isDominatingSet_image_iff (S : Set (Fin (n + 1) → Bool))

/-- `procedure1ShiftedSet S` is an independent dominating set of `hypercubeGraph (n + 1)` if and
only if `S` is an independent dominating set. -/
@[simp]
theorem isIndepDominatingSet_procedure1ShiftedSet_iff {n : ℕ}
    (S : Finset (Fin (n + 1) → Bool)) :
    (hypercubeGraph (n + 1)).IsIndepDominatingSet
        ((procedure1ShiftedSet S : Finset (Fin (n + 1) → Bool)) : Set (Fin (n + 1) → Bool)) ↔
      (hypercubeGraph (n + 1)).IsIndepDominatingSet (S : Set (Fin (n + 1) → Bool)) := by
  rw [coe_procedure1ShiftedSet]
  exact (flipLSBAut n).isIndepDominatingSet_image_iff (S : Set (Fin (n + 1) → Bool))

/-- Whenever `S` is an independent set of `hypercubeGraph (n + 1)`, `S` and its LSB-complemented
set `procedure1ShiftedSet S` are disjoint (since every vertex `v` is adjacent to `flipLSB v`). -/
theorem disjoint_procedure1ShiftedSet_of_isIndepSet {n : ℕ} {S : Finset (Fin (n + 1) → Bool)}
    (hS : (hypercubeGraph (n + 1)).IsIndepSet (S : Set (Fin (n + 1) → Bool))) :
    Disjoint S (procedure1ShiftedSet S) := by
  rw [Finset.disjoint_left]
  intro v hvS hvShift
  rw [mem_procedure1ShiftedSet] at hvShift
  exact hS hvS hvShift (ne_flipLSB v) (adj_hypercubeGraph_flipLSB v)

end ShiftedSet

/-! ### 4. Section 3, Step 4: Appending MSB (`snocMSB`) and Hypercube Adjacency Decomposition -/

section SnocMSB

/-- Step 4 of Procedure 1: append a most-significant bit `b : Bool` at the top index `Fin.last m`
of an $m$-bit vector `v : Fin m → Bool` to obtain an $(m + 1)$-bit vector. -/
def snocMSB {m : ℕ} (b : Bool) (v : Fin m → Bool) : Fin (m + 1) → Bool :=
  Fin.snoc v b

/-- Definitional unfolding of `snocMSB`. -/
lemma snocMSB_def {m : ℕ} (b : Bool) (v : Fin m → Bool) :
    snocMSB b v = Fin.snoc v b := rfl

/-- On the lower `m` coordinates `i.castSucc`, `snocMSB b v` agrees with `v i`. -/
@[simp, grind =]
lemma snocMSB_castSucc {m : ℕ} (b : Bool) (v : Fin m → Bool) (i : Fin m) :
    snocMSB b v i.castSucc = v i := by
  simp [snocMSB]

/-- At the most-significant coordinate `Fin.last m`, `snocMSB b v` equals `b`. -/
@[simp, grind =]
lemma snocMSB_last {m : ℕ} (b : Bool) (v : Fin m → Bool) :
    snocMSB b v (Fin.last m) = b := by
  simp [snocMSB]

/-- Taking the initial `m` bits of `snocMSB b v` recovers `v`. -/
@[simp]
lemma init_snocMSB {m : ℕ} (b : Bool) (v : Fin m → Bool) :
    Fin.init (snocMSB b v) = v := by
  simp [snocMSB]

/-- Every $(m + 1)$-bit vector decomposes into its initial `m` bits and its most-significant bit
at `Fin.last m`. -/
lemma snocMSB_init_last {m : ℕ} (w : Fin (m + 1) → Bool) :
    snocMSB (w (Fin.last m)) (Fin.init w) = w :=
  Fin.snoc_init_self w

/-- Appending a fixed MSB `b` is injective. -/
theorem snocMSB_injective (m : ℕ) (b : Bool) :
    Function.Injective (snocMSB (m := m) b) := fun u v h ↦ by
  simpa using congrArg Fin.init h

/-- Embedding `(Fin m → Bool) ↪ (Fin (m + 1) → Bool)` that appends MSB `b`. -/
def snocMSBEmbedding (m : ℕ) (b : Bool) : (Fin m → Bool) ↪ (Fin (m + 1) → Bool) where
  toFun := snocMSB b
  inj' := snocMSB_injective m b

@[simp, grind =]
lemma snocMSBEmbedding_apply {m : ℕ} (b : Bool) (v : Fin m → Bool) :
    snocMSBEmbedding m b v = snocMSB b v := rfl

/-- Hamming distance decomposition when appending MSBs `b₁` and `b₂` to `u, v : Fin m → Bool`. -/
theorem hammingDist_snocMSB_snocMSB {m : ℕ} (b₁ b₂ : Bool) (u v : Fin m → Bool) :
    hammingDist (snocMSB b₁ u) (snocMSB b₂ v) =
      hammingDist u v + if b₁ ≠ b₂ then 1 else 0 := by
  simp only [hammingDist, Finset.card_filter]
  rw [Fin.sum_univ_castSucc]
  simp

/-- Appending the same MSB `b` to two vectors preserves their Hamming distance. -/
@[simp]
theorem hammingDist_snocMSB_same {m : ℕ} (b : Bool) (u v : Fin m → Bool) :
    hammingDist (snocMSB b u) (snocMSB b v) = hammingDist u v := by
  simp [hammingDist_snocMSB_snocMSB]

/-- Appending opposite MSBs `b` and `!b` increases the Hamming distance by `1`. -/
@[simp]
theorem hammingDist_snocMSB_not_right {m : ℕ} (b : Bool) (u v : Fin m → Bool) :
    hammingDist (snocMSB b u) (snocMSB (!b) v) = hammingDist u v + 1 := by
  rw [hammingDist_snocMSB_snocMSB]
  have hne : b ≠ !b := (Bool.not_ne_self b).symm
  simp [hne]

/-- Appending opposite MSBs `!b` and `b` increases the Hamming distance by `1`. -/
@[simp]
theorem hammingDist_snocMSB_not_left {m : ℕ} (b : Bool) (u v : Fin m → Bool) :
    hammingDist (snocMSB (!b) u) (snocMSB b v) = hammingDist u v + 1 := by
  rw [hammingDist_snocMSB_snocMSB]
  have hne : (!b) ≠ b := Bool.not_ne_self b
  simp [hne]

/-- Two vertices with the same MSB `b` are adjacent in `hypercubeGraph (m + 1)` if and only if
their lower $m$-bit prefixes are adjacent in `hypercubeGraph m`. -/
theorem hypercubeGraph_adj_snocMSB_same_iff {m : ℕ} (b : Bool) (u v : Fin m → Bool) :
    (hypercubeGraph (m + 1)).Adj (snocMSB b u) (snocMSB b v) ↔
      (hypercubeGraph m).Adj u v := by
  rw [hypercubeGraph_adj_iff_hammingDist_eq_one, hypercubeGraph_adj_iff_hammingDist_eq_one,
    hammingDist_snocMSB_same]

/-- Two vertices with opposite MSBs `b` and `!b` are adjacent in `hypercubeGraph (m + 1)` if and
only if their lower $m$-bit prefixes are equal. -/
theorem hypercubeGraph_adj_snocMSB_not_iff {m : ℕ} (b : Bool) (u v : Fin m → Bool) :
    (hypercubeGraph (m + 1)).Adj (snocMSB b u) (snocMSB (!b) v) ↔ u = v := by
  rw [hypercubeGraph_adj_iff_hammingDist_eq_one, hammingDist_snocMSB_not_right,
    Nat.add_eq_right, hammingDist_eq_zero]

end SnocMSB

/-! ### 5. Section 3: Procedure 1, Lemma 2 (Twice Cardinality), and Lemma 3 (Correctness) -/

section Procedure1

/-- **Procedure 1**: given a vertex subset `S` of $Q_{n+1}$ and a chosen most-significant bit
`b : Bool`, construct a subset $S_{n+2}$ of $Q_{n+2}$ by appending MSB `b` to every vertex of `S`
and MSB `!b` to every vertex of the LSB-complemented set `procedure1ShiftedSet S`. -/
def procedure1 {n : ℕ} (b : Bool) (S : Finset (Fin (n + 1) → Bool)) :
    Finset (Fin (n + 2) → Bool) :=
  S.map (snocMSBEmbedding (n + 1) b) ∪
    (procedure1ShiftedSet S).map (snocMSBEmbedding (n + 1) (!b))

/-- Definitional unfolding of `procedure1`. -/
lemma procedure1_def {n : ℕ} (b : Bool) (S : Finset (Fin (n + 1) → Bool)) :
    procedure1 b S =
      S.map (snocMSBEmbedding (n + 1) b) ∪
        (procedure1ShiftedSet S).map (snocMSBEmbedding (n + 1) (!b)) := rfl

/-- Membership characterization for `procedure1 b S`. -/
@[simp, grind =]
lemma mem_procedure1 {n : ℕ} {b : Bool} {S : Finset (Fin (n + 1) → Bool)}
    {w : Fin (n + 2) → Bool} :
    w ∈ procedure1 b S ↔
      (∃ u ∈ S, snocMSB b u = w) ∨ (∃ u ∈ S, snocMSB (!b) (flipLSB u) = w) := by
  simp only [procedure1_def, Finset.mem_union, Finset.mem_map, snocMSBEmbedding_apply,
    mem_procedure1ShiftedSet_iff_exists]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨flipLSB u, ⟨u, hu, rfl⟩, rfl⟩

/-- A vertex with MSB `b` belongs to `procedure1 b S` if and only if its $(n + 1)$-bit prefix
belongs to `S`. -/
lemma snocMSB_same_mem_procedure1_iff {n : ℕ} (b : Bool) (S : Finset (Fin (n + 1) → Bool))
    (u : Fin (n + 1) → Bool) :
    snocMSB b u ∈ procedure1 b S ↔ u ∈ S := by
  rw [procedure1_def, Finset.mem_union, Finset.mem_map, Finset.mem_map]
  refine ⟨?_, fun hu ↦ Or.inl ⟨u, hu, rfl⟩⟩
  rintro (⟨v, hv, hvu⟩ | ⟨v, _, hvu⟩)
  · exact snocMSB_injective (n + 1) b hvu ▸ hv
  · have hlast := congrFun hvu (Fin.last (n + 1))
    simp at hlast

/-- A vertex with MSB `!b` belongs to `procedure1 b S` if and only if its $(n + 1)$-bit prefix
belongs to `procedure1ShiftedSet S`. -/
lemma snocMSB_not_mem_procedure1_iff {n : ℕ} (b : Bool) (S : Finset (Fin (n + 1) → Bool))
    (u : Fin (n + 1) → Bool) :
    snocMSB (!b) u ∈ procedure1 b S ↔ u ∈ procedure1ShiftedSet S := by
  rw [procedure1_def, Finset.mem_union, Finset.mem_map, Finset.mem_map]
  refine ⟨?_, fun hu ↦ Or.inr ⟨u, hu, rfl⟩⟩
  rintro (⟨v, _, hvu⟩ | ⟨v, hv, hvu⟩)
  · have hlast := congrFun hvu (Fin.last (n + 1))
    simp at hlast
  · exact snocMSB_injective (n + 1) (!b) hvu ▸ hv

/-- The two halves of `procedure1 b S` have opposite MSBs (`b` vs `!b`) and are therefore always
disjoint. -/
theorem disjoint_procedure1_halves {n : ℕ} (b : Bool) (S : Finset (Fin (n + 1) → Bool)) :
    Disjoint (S.map (snocMSBEmbedding (n + 1) b))
      ((procedure1ShiftedSet S).map (snocMSBEmbedding (n + 1) (!b))) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hw₁
  obtain ⟨v, -, hvw⟩ := Finset.mem_map.mp hw₂
  have hlast := congrFun hvw (Fin.last (n + 1))
  simp at hlast

/-- The output of Procedure 1 has twice the cardinality of the input set:
$|S_{n+1}| = 2 \times |S_n|$. -/
@[simp]
theorem card_procedure1 {n : ℕ} (b : Bool) (S : Finset (Fin (n + 1) → Bool)) :
    (procedure1 b S).card = 2 * S.card := by
  rw [procedure1_def, Finset.card_union_of_disjoint (disjoint_procedure1_halves b S),
    Finset.card_map, Finset.card_map, card_procedure1ShiftedSet, two_mul]

/-- If `S` is an independent set of $Q_{n+1}$, then `procedure1 b S` is an independent set of
$Q_{n+2}$. -/
theorem isIndepSet_procedure1 {n : ℕ} (b : Bool) {S : Finset (Fin (n + 1) → Bool)}
    (hS : (hypercubeGraph (n + 1)).IsIndepSet (S : Set (Fin (n + 1) → Bool))) :
    (hypercubeGraph (n + 2)).IsIndepSet
      ((procedure1 b S : Finset (Fin (n + 2) → Bool)) : Set (Fin (n + 2) → Bool)) := by
  intro x hx y hy hxy hadj
  rw [Finset.mem_coe, procedure1_def, Finset.mem_union, Finset.mem_map, Finset.mem_map] at hx hy
  have hShiftIndep :
      (hypercubeGraph (n + 1)).IsIndepSet
        ((procedure1ShiftedSet S : Finset (Fin (n + 1) → Bool)) : Set (Fin (n + 1) → Bool)) :=
    (isIndepSet_procedure1ShiftedSet_iff S).mpr hS
  have hDisj : Disjoint S (procedure1ShiftedSet S) :=
    disjoint_procedure1ShiftedSet_of_isIndepSet hS
  rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> rcases hy with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · exact hS hu hv (fun huv ↦ hxy (congrArg (snocMSB b) huv))
      ((hypercubeGraph_adj_snocMSB_same_iff b u v).mp hadj)
  · have huv : u = v := (hypercubeGraph_adj_snocMSB_not_iff b u v).mp hadj
    exact Finset.disjoint_left.mp hDisj hu (huv ▸ hv)
  · have hvu : v = u := (hypercubeGraph_adj_snocMSB_not_iff b v u).mp hadj.symm
    exact Finset.disjoint_left.mp hDisj hv (hvu ▸ hu)
  · exact hShiftIndep hu hv (fun huv ↦ hxy (congrArg (snocMSB (!b)) huv))
      ((hypercubeGraph_adj_snocMSB_same_iff (!b) u v).mp hadj)

/-- If `S` is a dominating set of $Q_{n+1}$, then `procedure1 b S` is a dominating set of
$Q_{n+2}$. -/
theorem isDominatingSet_procedure1 {n : ℕ} (b : Bool) {S : Finset (Fin (n + 1) → Bool)}
    (hS : (hypercubeGraph (n + 1)).IsDominatingSet (S : Set (Fin (n + 1) → Bool))) :
    (hypercubeGraph (n + 2)).IsDominatingSet
      ((procedure1 b S : Finset (Fin (n + 2) → Bool)) : Set (Fin (n + 2) → Bool)) := by
  intro w hw
  rw [Finset.mem_coe] at hw
  rw [← snocMSB_init_last w] at hw ⊢
  let u : Fin (n + 1) → Bool := Fin.init w
  change snocMSB (w (Fin.last (n + 1))) u ∉ procedure1 b S at hw
  rcases Bool.eq_or_eq_not (w (Fin.last (n + 1))) b with hlast | hlast
  · rw [hlast] at hw ⊢
    rw [snocMSB_same_mem_procedure1_iff] at hw
    obtain ⟨v, hv, hadj⟩ := hS u hw
    refine ⟨snocMSB b v, ?_, (hypercubeGraph_adj_snocMSB_same_iff b u v).mpr hadj⟩
    rw [Finset.mem_coe, snocMSB_same_mem_procedure1_iff]
    exact hv
  · rw [hlast] at hw ⊢
    rw [snocMSB_not_mem_procedure1_iff] at hw
    have hShiftDom :
        (hypercubeGraph (n + 1)).IsDominatingSet
          ((procedure1ShiftedSet S : Finset (Fin (n + 1) → Bool)) : Set (Fin (n + 1) → Bool)) :=
      (isDominatingSet_procedure1ShiftedSet_iff S).mpr hS
    obtain ⟨v, hv, hadj⟩ := hShiftDom u hw
    refine ⟨snocMSB (!b) v, ?_, (hypercubeGraph_adj_snocMSB_same_iff (!b) u v).mpr hadj⟩
    rw [Finset.mem_coe, snocMSB_not_mem_procedure1_iff]
    exact hv

/-- If `S` is an independent dominating set of $Q_{n+1}$, then `procedure1 b S` is an independent
dominating set of $Q_{n+2}$. -/
theorem isIndepDominatingSet_procedure1 {n : ℕ} (b : Bool) {S : Finset (Fin (n + 1) → Bool)}
    (hS : (hypercubeGraph (n + 1)).IsIndepDominatingSet (S : Set (Fin (n + 1) → Bool))) :
    (hypercubeGraph (n + 2)).IsIndepDominatingSet
      ((procedure1 b S : Finset (Fin (n + 2) → Bool)) : Set (Fin (n + 2) → Bool)) :=
  ⟨isIndepSet_procedure1 b hS.isIndepSet, isDominatingSet_procedure1 b hS.isDominatingSet⟩

end Procedure1

/-! ### 6. Constructive Existence, Iterated Doubling Bounds, and Small-Dimension Values -/

section DoublingAndSmallDimensions

/-- From any independent dominating set `S` of $Q_n$ ($n \ge 1$), Procedure 1 constructs an
independent dominating set `T` of $Q_{n+1}$ with $|T| = 2 |S|$. -/
theorem exists_isIndepDominatingSet_succ_card_eq_two_mul {n : ℕ} (hn : 0 < n)
    {S : Finset (Fin n → Bool)}
    (hS : (hypercubeGraph n).IsIndepDominatingSet (S : Set (Fin n → Bool))) :
    ∃ T : Finset (Fin (n + 1) → Bool),
      (hypercubeGraph (n + 1)).IsIndepDominatingSet (T : Set (Fin (n + 1) → Bool)) ∧
        T.card = 2 * S.card := by
  rcases n with _ | m
  · omega
  · exact ⟨procedure1 false S, isIndepDominatingSet_procedure1 false hS, card_procedure1 false S⟩

/-- Iterating Procedure 1 $n - m$ times from an independent dominating set `S` of $Q_m$
($1 \le m \le n$) produces an independent dominating set `T` of $Q_n$ with
$|T| = 2^{n - m} |S|$. -/
theorem exists_isIndepDominatingSet_card_eq_pow_sub_mul {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {S : Finset (Fin m → Bool)}
    (hS : (hypercubeGraph m).IsIndepDominatingSet (S : Set (Fin m → Bool))) :
    ∃ T : Finset (Fin n → Bool),
      (hypercubeGraph n).IsIndepDominatingSet (T : Set (Fin n → Bool)) ∧
        T.card = 2 ^ (n - m) * S.card := by
  induction n, hmn using Nat.le_induction with
  | base =>
    exact ⟨S, hS, by simp⟩
  | succ k hmk ih =>
    obtain ⟨T, hT, hcard⟩ := ih
    obtain ⟨T', hT', hcard'⟩ :=
      exists_isIndepDominatingSet_succ_card_eq_two_mul (hm.trans_le hmk) hT
    refine ⟨T', hT', ?_⟩
    rw [hcard', hcard, Nat.succ_sub hmk, pow_succ', Nat.mul_assoc]

/-- The independent domination number of $Q_{n+1}$ is at most twice the independent domination
number of $Q_n$: $\alpha_{n+1} \le 2 \alpha_n$. -/
theorem indepDominationNumber_hypercubeGraph_succ_le (n : ℕ) :
    (hypercubeGraph (n + 1)).indepDominationNumber ≤
      2 * (hypercubeGraph n).indepDominationNumber := by
  rcases n with _ | m
  · have h0 : (hypercubeGraph 0).indepDominationNumber = 1 :=
      (hypercubeGraph 0).indepDominationNumber_of_unique
    have h1 : (hypercubeGraph 1).indepDominationNumber ≤ Fintype.card (Fin 1 → Bool) :=
      (hypercubeGraph 1).indepDominationNumber_le_card
    simpa [h0] using h1
  · obtain ⟨S, hS, hcard⟩ :=
      (hypercubeGraph (m + 1)).exists_isIndepDominatingSet_card_eq_indepDominationNumber
    have hT := isIndepDominatingSet_procedure1 false hS
    calc
      (hypercubeGraph (m + 2)).indepDominationNumber ≤ (procedure1 false S).card :=
        indepDominationNumber_le_of_isIndepDominatingSet hT
      _ = 2 * S.card := card_procedure1 false S
      _ = 2 * (hypercubeGraph (m + 1)).indepDominationNumber := by rw [hcard]

/-- Iterated doubling upper bound on the independent domination number of hypercubes:
$\alpha_{n + d} \le 2^d \alpha_n$. -/
theorem indepDominationNumber_hypercubeGraph_add_le (n d : ℕ) :
    (hypercubeGraph (n + d)).indepDominationNumber ≤
      2 ^ d * (hypercubeGraph n).indepDominationNumber := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      (hypercubeGraph (n + (d + 1))).indepDominationNumber =
          (hypercubeGraph ((n + d) + 1)).indepDominationNumber := by rw [Nat.add_assoc]
      _ ≤ 2 * (hypercubeGraph (n + d)).indepDominationNumber :=
          indepDominationNumber_hypercubeGraph_succ_le (n + d)
      _ ≤ 2 * (2 ^ d * (hypercubeGraph n).indepDominationNumber) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (d + 1) * (hypercubeGraph n).indepDominationNumber := by ring

/-- Subtraction form of the iterated doubling bound: for $m \le n$,
$\alpha_n \le 2^{n - m} \alpha_m$. -/
theorem indepDominationNumber_hypercubeGraph_le_pow_sub_mul {m n : ℕ} (hmn : m ≤ n) :
    (hypercubeGraph n).indepDominationNumber ≤
      2 ^ (n - m) * (hypercubeGraph m).indepDominationNumber := by
  have h := indepDominationNumber_hypercubeGraph_add_le m (n - m)
  rwa [Nat.add_sub_of_le hmn] at h

/-- The $0$-dimensional hypercube $Q_0$ has independent domination number $\alpha_0 = 1$. -/
theorem indepDominationNumber_hypercubeGraph_zero :
    (hypercubeGraph 0).indepDominationNumber = 1 :=
  (hypercubeGraph 0).indepDominationNumber_of_unique

/-- The $1$-dimensional hypercube $Q_1$ has independent domination number $\alpha_1 = 1$. -/
theorem indepDominationNumber_hypercubeGraph_one :
    (hypercubeGraph 1).indepDominationNumber = 1 := by
  refine le_antisymm ?_ (hypercubeGraph 1).one_le_indepDominationNumber_of_nonempty
  have hdom :
      (hypercubeGraph 1).IsIndepDominatingSet
        (({fun _ ↦ false} : Finset (Fin 1 → Bool)) : Set (Fin 1 → Bool)) := by
    decide
  exact (indepDominationNumber_le_of_isIndepDominatingSet hdom).trans_eq (by decide)

/-- The $2$-dimensional hypercube $Q_2$ has independent domination number $\alpha_2 = 2$. -/
theorem indepDominationNumber_hypercubeGraph_two :
    (hypercubeGraph 2).indepDominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · calc
      (hypercubeGraph 2).indepDominationNumber ≤
          2 * (hypercubeGraph 1).indepDominationNumber :=
        indepDominationNumber_hypercubeGraph_succ_le 1
      _ = 2 := by rw [indepDominationNumber_hypercubeGraph_one]
  · have hlow := ceil_div_succ_le_indepDominationNumber 2
    exact (Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by norm_num))).trans hlow

/-- The $3$-dimensional hypercube $Q_3$ has independent domination number $\alpha_3 = 2$. -/
theorem indepDominationNumber_hypercubeGraph_three :
    (hypercubeGraph 3).indepDominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have hdom :
        (hypercubeGraph 3).IsIndepDominatingSet
          (({fun _ ↦ false, fun _ ↦ true} : Finset (Fin 3 → Bool)) : Set (Fin 3 → Bool)) := by
      decide
    exact (indepDominationNumber_le_of_isIndepDominatingSet hdom).trans_eq (by decide)
  · have hlow := ceil_div_succ_le_indepDominationNumber 3
    exact (Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by norm_num))).trans hlow

/-- The $4$-dimensional hypercube $Q_4$ has independent domination number $\alpha_4 = 4$, matching
both the sphere-packing ceiling lower bound $\lceil 16 / 5 \rceil = 4$ and the Procedure 1 doubling
bound $2 \alpha_3 = 4$. -/
theorem indepDominationNumber_hypercubeGraph_four :
    (hypercubeGraph 4).indepDominationNumber = 4 := by
  refine le_antisymm ?_ ?_
  · calc
      (hypercubeGraph 4).indepDominationNumber ≤
          2 * (hypercubeGraph 3).indepDominationNumber :=
        indepDominationNumber_hypercubeGraph_succ_le 3
      _ = 4 := by rw [indepDominationNumber_hypercubeGraph_three]
  · have hlow := ceil_div_succ_le_indepDominationNumber 4
    exact (Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by norm_num))).trans hlow

end DoublingAndSmallDimensions

end Papers.arxiv_2205_06671
