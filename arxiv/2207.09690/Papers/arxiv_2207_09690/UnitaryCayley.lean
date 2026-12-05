module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianzhang Wu, Minquan Cheng, Li Chen,
   Congduan Li, Zifan Shi, "Design of Coded Caching Schemes with Linear Subpacketizations Based
   on Injective Arc Coloring of Regular Digraphs", arXiv:2207.09690 (v1),
   https://arxiv.org/abs/2207.09690. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.InducedMatching
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Data.ZMod.QuotientRing

import PaperLib.Data.ZMod.LocalStructure
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Unitary Cayley Graph Regularity and Strong Edge Coloring

This module formalizes the degree, edge count, Chinese Remainder product decomposition, and exact
strong chromatic index (partition into induced matchings of maximum possible cardinality
$2^{m-1}$) of the unitary Cayley graph $\mathrm{Cay}(\mathbb{Z}_n, \mathbb{Z}_n^\times)$ on
`ZMod n` for $n = \prod_{i=0}^{m-1} p_i^{n_i}$ from Section V-A of Wu, Cheng, Chen, Li, and Shi
(`arXiv:2207.09690v1`), under standard Lean axioms.

## Main declarations

* **Unitary Cayley graph degree and edge count**:
  * `Papers.arxiv_2207_09690.unitaryCayleyGraph_adj_iff_coprime`,
    `Papers.arxiv_2207_09690.unitaryCayleyGraph_adj_iff_gcd_eq_one`: greatest common divisor and
    coprimality characterizations of adjacency in `SimpleGraph.unitaryCayleyGraph n` for `2 ≤ n`.
  * `Papers.arxiv_2207_09690.degree_unitaryCayleyGraph`,
    `Papers.arxiv_2207_09690.isRegularOfDegree_unitaryCayleyGraph`: Euler totient regularity of
    `SimpleGraph.unitaryCayleyGraph n` for `2 ≤ n`.
  * `Papers.arxiv_2207_09690.two_mul_card_edgeFinset_unitaryCayleyGraph`,
    `Papers.arxiv_2207_09690.two_dvd_mul_totient`,
    `Papers.arxiv_2207_09690.card_edgeFinset_unitaryCayleyGraph`: exact edge count
    $n \varphi(n) / 2$ of `SimpleGraph.unitaryCayleyGraph n` for `2 ≤ n`.
* **Chinese Remainder product graph and isomorphism**:
  * `Papers.arxiv_2207_09690.prodUnitaryCayleyGraph`,
    `Papers.arxiv_2207_09690.prodUnitaryCayleyGraph_adj_iff`,
    `Papers.arxiv_2207_09690.prodUnitaryCayleyGraph_adj_iff_not_dvd`,
    `Papers.arxiv_2207_09690.prodUnitaryCayleyGraph_adj_iff_mod_ne`: coordinatewise product of
    prime-power unitary Cayley graphs on `∀ i : Fin m, ZMod (p i ^ exp i)` and its residue
    characterizations modulo `p i`.
  * `Papers.arxiv_2207_09690.unitaryCayleyGraphProdIso`: explicit graph isomorphism
    `SimpleGraph.unitaryCayleyGraph (∏ i : Fin m, p i ^ exp i) ≃g prodUnitaryCayleyGraph m p exp`.
* **Strong edge coloring partition into induced matchings (Upper bound)**:
  * `Papers.arxiv_2207_09690.prodEdgeProj`, `Papers.arxiv_2207_09690.prodEdgeFiber`,
    `Papers.arxiv_2207_09690.isInducedMatching_prodEdgeFiber`,
    `Papers.arxiv_2207_09690.card_prodEdgeFiber`: coordinate edge projection onto factor edges
    whose fibers are non-empty induced matchings of exact cardinality $2^{m-1}$.
  * `Papers.arxiv_2207_09690.pow_two_dvd_prod_mul_totient`,
    `Papers.arxiv_2207_09690.card_pi_unitaryCayleyGraph_edgeSet`: exact count
    $n \varphi(n) / 2^m$ of factor-edge tuples and divisibility $2^m \mid n \varphi(n)$.
  * `Papers.arxiv_2207_09690.unitaryCayleyStrongEdgeLabeling`,
    `Papers.arxiv_2207_09690.surjective_unitaryCayleyStrongEdgeLabeling`,
    `Papers.arxiv_2207_09690.isInducedMatching_unitaryCayleyStrongColorClass`,
    `Papers.arxiv_2207_09690.card_unitaryCayleyStrongColorClass`: explicit surjective edge
    coloring of `SimpleGraph.unitaryCayleyGraph n` into `Fin (n * Nat.totient n / 2 ^ m)` whose
    color classes are non-empty induced matchings of cardinality $2^{m-1}$.
* **Multilinear rank bound on induced matchings (Lower bound)**:
  * `Papers.arxiv_2207_09690.two_mul_card_isInducedMatching_prodUnitaryCayleyGraph_le`,
    `Papers.arxiv_2207_09690.card_isInducedMatching_prodUnitaryCayleyGraph_le`,
    `Papers.arxiv_2207_09690.card_isInducedMatching_unitaryCayleyGraph_prod_le`,
    `Papers.arxiv_2207_09690.card_isInducedMatching_unitaryCayleyGraph_le`: every induced
    matching in `prodUnitaryCayleyGraph m p exp` or `SimpleGraph.unitaryCayleyGraph n` has size at
    most $2^{m-1}$.
  * `Papers.arxiv_2207_09690.le_card_colors_of_isInducedMatching_unitaryCayleyGraph`,
    `Papers.arxiv_2207_09690.strongChromaticIndex_unitaryCayleyGraph`: any edge coloring of
    `SimpleGraph.unitaryCayleyGraph n` into `Fin k` whose color classes are induced matchings
    satisfies $n \varphi(n) / 2^m \le k$, and $k = n \varphi(n) / 2^m$ is achieved.

## Source correspondence

Corresponds to `PDA_1_.tex`, Section V-A:
* Line 766 (Unitary Cayley graph definition, $\gcd(i - j, n) = 1$, $\varphi(n)$-regularity, and
  $n \varphi(n) / 2$ edges):
  `unitaryCayleyGraph_adj_iff_coprime`, `unitaryCayleyGraph_adj_iff_gcd_eq_one`,
  `degree_unitaryCayleyGraph`, `isRegularOfDegree_unitaryCayleyGraph`,
  `two_mul_card_edgeFinset_unitaryCayleyGraph`, `two_dvd_mul_totient`,
  `card_edgeFinset_unitaryCayleyGraph`.
* Lines 770–772 (Lemma 3, strong chromatic index $\frac{n \varphi(n)}{2^m}$ of unitary Cayley
  graphs for $n = p_0^{n_0} \cdots p_{m-1}^{n_{m-1}}$):
  `prodUnitaryCayleyGraph`, `unitaryCayleyGraphProdIso`, `prodEdgeProj`, `prodEdgeFiber`,
  `isInducedMatching_prodEdgeFiber`, `card_prodEdgeFiber`,
  `card_isInducedMatching_prodUnitaryCayleyGraph_le`,
  `card_isInducedMatching_unitaryCayleyGraph_le`,
  `unitaryCayleyStrongEdgeLabeling`,
  `le_card_colors_of_isInducedMatching_unitaryCayleyGraph`,
  `strongChromaticIndex_unitaryCayleyGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_09690

/-! ### 1. Unitary Cayley Graph Degree, Edge Count, and GCD Characterization -/

section DegreeAndEdges

/-- For `2 ≤ n`, two residues `x, y : ZMod n` are adjacent in `SimpleGraph.unitaryCayleyGraph n`
if and only if `(x - y).val` is coprime to `n`. -/
theorem unitaryCayleyGraph_adj_iff_coprime {n : ℕ} (hn : 2 ≤ n) (x y : ZMod n) :
    (SimpleGraph.unitaryCayleyGraph n).Adj x y ↔ Nat.Coprime (x - y).val n := by
  have : NeZero n := ⟨by omega⟩
  rw [SimpleGraph.unitaryCayleyGraph_adj_of_ne_one (by omega),
    ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]

/-- For `2 ≤ n`, two residues `x, y : ZMod n` are adjacent in `SimpleGraph.unitaryCayleyGraph n`
if and only if `Nat.gcd (x - y).val n = 1`. -/
theorem unitaryCayleyGraph_adj_iff_gcd_eq_one {n : ℕ} (hn : 2 ≤ n) (x y : ZMod n) :
    (SimpleGraph.unitaryCayleyGraph n).Adj x y ↔ Nat.gcd (x - y).val n = 1 := by
  rw [unitaryCayleyGraph_adj_iff_coprime hn, Nat.coprime_iff_gcd_eq_one]

private def neighborSetEquivUnitsSubtype {n : ℕ} (hn : 2 ≤ n) (v : ZMod n) :
    (SimpleGraph.unitaryCayleyGraph n).neighborSet v ≃ {u : ZMod n // IsUnit u} where
  toFun w := ⟨v - w.1, (SimpleGraph.unitaryCayleyGraph_adj.mp w.2).2⟩
  invFun u := ⟨v - u.1,
    (SimpleGraph.unitaryCayleyGraph_adj_of_ne_one (by omega)).mpr (by simpa using u.2)⟩
  left_inv w := Subtype.ext (sub_sub_cancel v w.1)
  right_inv u := Subtype.ext (sub_sub_cancel v u.1)

/-- For `2 ≤ n`, every vertex `v : ZMod n` in `SimpleGraph.unitaryCayleyGraph n` has degree
`Nat.totient n`. -/
theorem degree_unitaryCayleyGraph {n : ℕ} [NeZero n] (hn : 2 ≤ n) (v : ZMod n) :
    (SimpleGraph.unitaryCayleyGraph n).degree v = Nat.totient n := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    Nat.card_congr (neighborSetEquivUnitsSubtype hn v), ZMod.card_isUnit (by omega)]

/-- For `2 ≤ n`, `SimpleGraph.unitaryCayleyGraph n` is regular of degree `Nat.totient n`. -/
theorem isRegularOfDegree_unitaryCayleyGraph {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (SimpleGraph.unitaryCayleyGraph n).IsRegularOfDegree (Nat.totient n) :=
  degree_unitaryCayleyGraph hn

/-- For `2 ≤ n`, twice the number of edges of `SimpleGraph.unitaryCayleyGraph n` equals
`n * Nat.totient n`. -/
theorem two_mul_card_edgeFinset_unitaryCayleyGraph {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    2 * (SimpleGraph.unitaryCayleyGraph n).edgeFinset.card = n * Nat.totient n := by
  have hsum := (SimpleGraph.unitaryCayleyGraph n).sum_degrees_eq_twice_card_edges
  simp only [degree_unitaryCayleyGraph hn, Finset.sum_const, Finset.card_univ,
    ZMod.card, smul_eq_mul] at hsum
  exact hsum.symm

/-- For `2 ≤ n`, `n * Nat.totient n` is even. -/
theorem two_dvd_mul_totient {n : ℕ} (hn : 2 ≤ n) : 2 ∣ n * Nat.totient n := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨(SimpleGraph.unitaryCayleyGraph n).edgeFinset.card,
    (two_mul_card_edgeFinset_unitaryCayleyGraph hn).symm⟩

/-- For `2 ≤ n`, the number of edges of `SimpleGraph.unitaryCayleyGraph n` is
`n * Nat.totient n / 2`. -/
theorem card_edgeFinset_unitaryCayleyGraph {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (SimpleGraph.unitaryCayleyGraph n).edgeFinset.card = n * Nat.totient n / 2 := by
  rw [← two_mul_card_edgeFinset_unitaryCayleyGraph hn, Nat.mul_div_right _ (by omega)]

end DegreeAndEdges

/-! ### 2. Chinese Remainder Product Graph and Graph Isomorphism -/

section ChineseRemainderProduct

/-- Coordinatewise tensor product of prime-power unitary Cayley graphs on
`∀ i : Fin m, ZMod (p i ^ exp i)`: two tuples `x` and `y` are adjacent iff `x ≠ y` and `x i` is
adjacent to `y i` in `SimpleGraph.unitaryCayleyGraph (p i ^ exp i)` for every `i : Fin m`. -/
def prodUnitaryCayleyGraph (m : ℕ) (p exp : Fin m → ℕ) :
    SimpleGraph (∀ i : Fin m, ZMod (p i ^ exp i)) where
  Adj x y := x ≠ y ∧ ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).Adj (x i) (y i)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun i ↦ (h i).symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of adjacency in `prodUnitaryCayleyGraph`. -/
theorem prodUnitaryCayleyGraph_def (m : ℕ) (p exp : Fin m → ℕ)
    (x y : ∀ i : Fin m, ZMod (p i ^ exp i)) :
    (prodUnitaryCayleyGraph m p exp).Adj x y =
      (x ≠ y ∧ ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).Adj (x i) (y i)) :=
  rfl

/-- Logical characterization of adjacency in `prodUnitaryCayleyGraph`. -/
@[simp, grind =]
theorem prodUnitaryCayleyGraph_adj {m : ℕ} {p exp : Fin m → ℕ}
    {x y : ∀ i : Fin m, ZMod (p i ^ exp i)} :
    (prodUnitaryCayleyGraph m p exp).Adj x y ↔
      x ≠ y ∧ ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).Adj (x i) (y i) :=
  Iff.rfl

/-- Adjacency in `prodUnitaryCayleyGraph m p exp` is decidable. -/
instance instDecidableRelProdUnitaryCayleyGraphAdj (m : ℕ) (p exp : Fin m → ℕ) :
    DecidableRel (prodUnitaryCayleyGraph m p exp).Adj :=
  fun x y ↦ inferInstanceAs <|
    Decidable (x ≠ y ∧ ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).Adj (x i) (y i))

/-- When `0 < m`, `x ≠ y` is automatic from coordinatewise adjacency in
`prodUnitaryCayleyGraph m p exp`. -/
theorem prodUnitaryCayleyGraph_adj_iff {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    {x y : ∀ i : Fin m, ZMod (p i ^ exp i)} :
    (prodUnitaryCayleyGraph m p exp).Adj x y ↔
      ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).Adj (x i) (y i) := by
  rw [prodUnitaryCayleyGraph_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun hxy ↦ ?_, h⟩⟩
  exact (h ⟨0, hm⟩).ne (congrFun hxy ⟨0, hm⟩)

/-- For a prime `p` and positive exponent `0 < k`, `2 ≤ p ^ k`. -/
theorem two_le_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) : 2 ≤ p ^ k :=
  le_trans hp.two_le (Nat.le_self_pow hk.ne' p)

/-- For a prime `p` and `0 < k`, two residues `u, v : ZMod (p ^ k)` are adjacent in
`SimpleGraph.unitaryCayleyGraph (p ^ k)` iff `(p : ZMod (p ^ k))` does not divide `u - v`. -/
theorem unitaryCayleyGraph_prime_pow_adj_iff_not_dvd {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (u v : ZMod (p ^ k)) :
    (SimpleGraph.unitaryCayleyGraph (p ^ k)).Adj u v ↔ ¬ ((p : ZMod (p ^ k)) ∣ (u - v)) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hpk2 : 2 ≤ p ^ k := two_le_prime_pow hp hk
  let π : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  have h1 : IsUnit (u - v) ↔ ¬ p ∣ (u - v).val := by
    rw [← ZMod.isUnit_natCast_iff_not_dvd_pow hp hk, ZMod.natCast_zmod_val]
  have h2 : p ∣ (u - v).val ↔ π (u - v) = 0 := by
    rw [← ZMod.natCast_eq_zero_iff (u - v).val p, ← map_natCast π, ZMod.natCast_zmod_val]
  have h3 : π (u - v) = 0 ↔ (p : ZMod (p ^ k)) ∣ (u - v) := by
    rw [← RingHom.mem_ker, ZMod.ker_castHom_eq_span (dvd_pow_self p hk.ne'),
      Ideal.mem_span_singleton]
  rw [SimpleGraph.unitaryCayleyGraph_adj_of_ne_one (by omega), h1, h2, h3]

/-- For a prime `p` and `0 < k`, two residues `u, v : ZMod (p ^ k)` are adjacent in
`SimpleGraph.unitaryCayleyGraph (p ^ k)` iff `u.val % p ≠ v.val % p`. -/
theorem unitaryCayleyGraph_prime_pow_adj_iff_mod_ne {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (u v : ZMod (p ^ k)) :
    (SimpleGraph.unitaryCayleyGraph (p ^ k)).Adj u v ↔ u.val % p ≠ v.val % p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [unitaryCayleyGraph_prime_pow_adj_iff_not_dvd hp hk]
  refine not_congr ?_
  let π : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  have hker : (p : ZMod (p ^ k)) ∣ (u - v) ↔ π u = π v := by
    rw [← Ideal.mem_span_singleton, ← ZMod.ker_castHom_eq_span (dvd_pow_self p hk.ne'),
      RingHom.mem_ker, map_sub, sub_eq_zero]
  have hπ : ∀ z : ZMod (p ^ k), (π z).val = z.val % p := fun z ↦ by
    have hz : π z = (z.val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      exact map_natCast π z.val
    rw [hz, ZMod.val_natCast]
  have hval : π u = π v ↔ (π u).val = (π v).val :=
    ⟨congrArg ZMod.val, fun h ↦ ZMod.val_injective p h⟩
  rw [hker, hval, hπ u, hπ v]

/-- Divisibility characterization of adjacency in `prodUnitaryCayleyGraph m p exp` when `0 < m`,
each `p i` is prime, and each `0 < exp i`. -/
theorem prodUnitaryCayleyGraph_adj_iff_not_dvd {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hexp : ∀ i : Fin m, 0 < exp i)
    {x y : ∀ i : Fin m, ZMod (p i ^ exp i)} :
    (prodUnitaryCayleyGraph m p exp).Adj x y ↔
      ∀ i : Fin m, ¬ ((p i : ZMod (p i ^ exp i)) ∣ (x i - y i)) := by
  rw [prodUnitaryCayleyGraph_adj_iff hm]
  exact forall_congr' fun i ↦ unitaryCayleyGraph_prime_pow_adj_iff_not_dvd (hp i) (hexp i) _ _

/-- Modulo-`p i` characterization of adjacency in `prodUnitaryCayleyGraph m p exp` when `0 < m`,
each `p i` is prime, and each `0 < exp i`. -/
theorem prodUnitaryCayleyGraph_adj_iff_mod_ne {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hexp : ∀ i : Fin m, 0 < exp i)
    {x y : ∀ i : Fin m, ZMod (p i ^ exp i)} :
    (prodUnitaryCayleyGraph m p exp).Adj x y ↔
      ∀ i : Fin m, (x i).val % p i ≠ (y i).val % p i := by
  rw [prodUnitaryCayleyGraph_adj_iff hm]
  exact forall_congr' fun i ↦ unitaryCayleyGraph_prime_pow_adj_iff_mod_ne (hp i) (hexp i) _ _

open scoped Function in
/-- Distinct primes raised to arbitrary exponents are pairwise coprime. -/
theorem pairwise_coprime_prime_pow {m : ℕ} {p : Fin m → ℕ} (hp : ∀ i : Fin m, (p i).Prime)
    (hinj : Function.Injective p) (exp : Fin m → ℕ) :
    Pairwise (Nat.Coprime on fun i : Fin m ↦ p i ^ exp i) := by
  intro i j hij
  exact ((Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hij)).pow (exp i) (exp j)

/-- For `0 < m`, primes `p i`, and positive exponents `0 < exp i`, the product
`∏ i : Fin m, p i ^ exp i` is at least `2`. -/
theorem two_le_prod_prime_pow {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hexp : ∀ i : Fin m, 0 < exp i) :
    2 ≤ ∏ i : Fin m, p i ^ exp i := by
  let i₀ : Fin m := ⟨0, hm⟩
  have hi₀ : 2 ≤ p i₀ ^ exp i₀ := two_le_prime_pow (hp i₀) (hexp i₀)
  have hpos : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 < p i ^ exp i :=
    fun i _ ↦ Nat.pos_of_ne_zero (pow_ne_zero (exp i) (hp i).ne_zero)
  have hdvd : p i₀ ^ exp i₀ ∣ ∏ i : Fin m, p i ^ exp i :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀)
  exact le_trans hi₀ (Nat.le_of_dvd (Finset.prod_pos hpos) hdvd)

/-- Chinese Remainder graph isomorphism between
`SimpleGraph.unitaryCayleyGraph (∏ i : Fin m, p i ^ exp i)` and `prodUnitaryCayleyGraph m p exp`
induced by `ZMod.prodEquivPi`. -/
noncomputable def unitaryCayleyGraphProdIso {m : ℕ} {p exp : Fin m → ℕ}
    (hp : ∀ i : Fin m, (p i).Prime) (hinj : Function.Injective p)
    (hexp : ∀ i : Fin m, 0 < exp i) :
    SimpleGraph.unitaryCayleyGraph (∏ i : Fin m, p i ^ exp i) ≃g
      prodUnitaryCayleyGraph m p exp where
  toEquiv := (ZMod.prodEquivPi (fun i : Fin m ↦ p i ^ exp i)
    (pairwise_coprime_prime_pow hp hinj exp)).toEquiv
  map_rel_iff' {x y} := by
    let e := ZMod.prodEquivPi (fun i : Fin m ↦ p i ^ exp i)
      (pairwise_coprime_prime_pow hp hinj exp)
    change (prodUnitaryCayleyGraph m p exp).Adj (e x) (e y) ↔
      (SimpleGraph.unitaryCayleyGraph (∏ i : Fin m, p i ^ exp i)).Adj x y
    rw [prodUnitaryCayleyGraph_adj, SimpleGraph.unitaryCayleyGraph_adj, e.injective.ne_iff]
    refine and_congr_right fun _ ↦ ?_
    have hunit : IsUnit (x - y) ↔ ∀ i : Fin m, IsUnit (e x i - e y i) := by
      have he : IsUnit (x - y) ↔ IsUnit (e (x - y)) :=
        ⟨fun hu ↦ hu.map e, fun hu ↦ by simpa using hu.map e.symm⟩
      rw [he, map_sub]
      refine ⟨fun ⟨u, hu⟩ i ↦ ⟨⟨u.val i, u.inv i, congrFun u.val_inv i, congrFun u.inv_val i⟩,
          congrFun hu i⟩,
        fun h ↦ ⟨⟨fun i ↦ (h i).unit.val, fun i ↦ (h i).unit.inv,
          funext fun i ↦ (h i).unit.val_inv, funext fun i ↦ (h i).unit.inv_val⟩,
          funext fun i ↦ (h i).unit_spec⟩⟩
    rw [hunit]
    refine forall_congr' fun i ↦ ?_
    have hpk2 : 2 ≤ p i ^ exp i := two_le_prime_pow (hp i) (hexp i)
    exact SimpleGraph.unitaryCayleyGraph_adj_of_ne_one (by omega)

end ChineseRemainderProduct

/-! ### 3. Part A — Explicit Partition into Induced Matchings of Size $2^{m-1}$ -/

section InducedMatchingPartition

/-- Coordinate projection mapping an edge of `prodUnitaryCayleyGraph m p exp` to its tuple of
factor edges in `∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet`. -/
def prodEdgeProj {m : ℕ} {p exp : Fin m → ℕ}
    (e : (prodUnitaryCayleyGraph m p exp).edgeSet) :
    ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet :=
  fun i ↦ ⟨Sym2.map (fun v ↦ v i) e.1, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y => exact he.2 i⟩

/-- Definitional evaluation of `prodEdgeProj` at coordinate `i`. -/
@[simp, grind =]
theorem prodEdgeProj_apply_coe {m : ℕ} {p exp : Fin m → ℕ}
    (e : (prodUnitaryCayleyGraph m p exp).edgeSet) (i : Fin m) :
    ((prodEdgeProj e i : (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet) :
      Sym2 (ZMod (p i ^ exp i))) = Sym2.map (fun v ↦ v i) e.1 :=
  rfl

/-- The fiber of `prodEdgeProj` over a tuple of factor edges
`E : ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet`, as a set of edges in
`Sym2 (∀ i : Fin m, ZMod (p i ^ exp i))`. -/
def prodEdgeFiber {m : ℕ} {p exp : Fin m → ℕ}
    (E : ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet) :
    Set (Sym2 (∀ i : Fin m, ZMod (p i ^ exp i))) :=
  {e | ∃ h : e ∈ (prodUnitaryCayleyGraph m p exp).edgeSet, prodEdgeProj ⟨e, h⟩ = E}

/-- Membership characterization for `prodEdgeFiber E`. -/
@[simp, grind =]
theorem mem_prodEdgeFiber_iff {m : ℕ} {p exp : Fin m → ℕ}
    {E : ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet}
    {e : Sym2 (∀ i : Fin m, ZMod (p i ^ exp i))} :
    e ∈ prodEdgeFiber E ↔
      ∃ h : e ∈ (prodUnitaryCayleyGraph m p exp).edgeSet, prodEdgeProj ⟨e, h⟩ = E :=
  Iff.rfl

private lemma sym2_eq_of_mem_prodEdgeFiber {m : ℕ} {p exp : Fin m → ℕ}
    {E : ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet}
    {u u' : ∀ i : Fin m, ZMod (p i ^ exp i)} (he : s(u, u') ∈ prodEdgeFiber E) (i : Fin m) :
    s(u i, u' i) = (E i).1 ∧ u i ≠ u' i := by
  rcases he with ⟨hadj, hproj⟩
  have hi := congrArg (fun f ↦ (f i).1) hproj
  exact ⟨hi, (hadj.2 i).ne⟩

/-- Every fiber `prodEdgeFiber E` of `prodEdgeProj` is an induced matching of
`prodUnitaryCayleyGraph m p exp`. -/
theorem isInducedMatching_prodEdgeFiber {m : ℕ} {p exp : Fin m → ℕ}
    (E : ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet) :
    (prodUnitaryCayleyGraph m p exp).IsInducedMatching (prodEdgeFiber E) := by
  refine ⟨fun e ⟨h, _⟩ ↦ h, fun e₁ he₁ e₂ he₂ hne u hu v hv ↦ ?_⟩
  obtain ⟨u', rfl⟩ := Sym2.mem_iff_exists.mp hu
  obtain ⟨v', rfl⟩ := Sym2.mem_iff_exists.mp hv
  refine ⟨fun huv ↦ hne ?_, fun hadj ↦ hne ?_⟩
  · subst huv
    have hu'v' : u' = v' := funext fun i ↦ by
      obtain ⟨h1, hne1⟩ := sym2_eq_of_mem_prodEdgeFiber he₁ i
      obtain ⟨h2, _⟩ := sym2_eq_of_mem_prodEdgeFiber he₂ i
      have hsym : s(u i, u' i) = s(u i, v' i) := h1.trans h2.symm
      rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd h.symm hne1
    rw [hu'v']
  · have huv' : u = v' ∧ u' = v := by
      rw [funext_iff, funext_iff, ← forall_and]
      intro i
      obtain ⟨h1, _⟩ := sym2_eq_of_mem_prodEdgeFiber he₁ i
      obtain ⟨h2, _⟩ := sym2_eq_of_mem_prodEdgeFiber he₂ i
      have hsym : s(u i, u' i) = s(v i, v' i) := h1.trans h2.symm
      rcases Sym2.eq_iff.mp hsym with ⟨h, _⟩ | ⟨h1', h2'⟩
      · exact absurd h (hadj.2 i).ne
      · exact ⟨h1', h2'⟩
    rw [huv'.1, huv'.2, Sym2.eq_swap]

private noncomputable def factorOutFst {m : ℕ} {p exp : Fin m → ℕ}
    (E : ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet) (i : Fin m) :
    ZMod (p i ^ exp i) :=
  (Quot.out (E i).1).1

private noncomputable def factorOutSnd {m : ℕ} {p exp : Fin m → ℕ}
    (E : ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet) (i : Fin m) :
    ZMod (p i ^ exp i) :=
  (Quot.out (E i).1).2

private lemma factorOut_mk_eq {m : ℕ} {p exp : Fin m → ℕ}
    (E : ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet) (i : Fin m) :
    s(factorOutFst E i, factorOutSnd E i) = (E i).1 := by
  change Quot.mk _ (Quot.out (E i).1) = (E i).1
  exact Quot.out_eq (E i).1

private lemma factorOut_adj {m : ℕ} {p exp : Fin m → ℕ}
    (E : ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet) (i : Fin m) :
    (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).Adj (factorOutFst E i) (factorOutSnd E i) := by
  have hmem : s(factorOutFst E i, factorOutSnd E i) ∈
      (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet := by
    rw [factorOut_mk_eq]
    exact (E i).2
  exact hmem

private lemma factorOut_ne {m : ℕ} {p exp : Fin m → ℕ}
    (E : ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet) (i : Fin m) :
    factorOutFst E i ≠ factorOutSnd E i :=
  (factorOut_adj E i).ne

private noncomputable def vertexOfBool {m : ℕ} {p exp : Fin m → ℕ}
    (E : ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet)
    (b : Fin m → Bool) : ∀ i : Fin m, ZMod (p i ^ exp i) :=
  fun i ↦ bif b i then factorOutSnd E i else factorOutFst E i

private def notBool {m : ℕ} (b : Fin m → Bool) : Fin m → Bool :=
  fun i ↦ !(b i)

@[simp]
private lemma notBool_notBool {m : ℕ} (b : Fin m → Bool) : notBool (notBool b) = b := by
  ext i; simp [notBool]

private lemma decide_bif_eq_snd {α : Type*} [DecidableEq α] {x y : α} (hne : x ≠ y)
    (c : Bool) : decide ((bif c then y else x) = y) = c := by
  cases c <;> simp [hne]

private lemma vertexOfBool_adj_notBool {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (E : ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet)
    (b : Fin m → Bool) :
    (prodUnitaryCayleyGraph m p exp).Adj (vertexOfBool E b) (vertexOfBool E (notBool b)) := by
  rw [prodUnitaryCayleyGraph_adj_iff hm]
  intro i
  dsimp only [vertexOfBool, notBool]
  cases b i
  · exact factorOut_adj E i
  · exact (factorOut_adj E i).symm

private lemma sym2_vertexOfBool_notBool {m : ℕ} {p exp : Fin m → ℕ}
    (E : ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet)
    (b : Fin m → Bool) (i : Fin m) :
    s(vertexOfBool E b i, vertexOfBool E (notBool b) i) = (E i).1 := by
  dsimp only [vertexOfBool, notBool]
  cases b i
  · exact factorOut_mk_eq E i
  · rw [Sym2.eq_swap]
    exact factorOut_mk_eq E i

private noncomputable def edgeOfBool {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (E : ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet)
    (b : Fin m → Bool) : prodEdgeFiber E :=
  ⟨s(vertexOfBool E b, vertexOfBool E (notBool b)),
    ⟨vertexOfBool_adj_notBool hm E b,
      funext fun i ↦ Subtype.ext (sym2_vertexOfBool_notBool E b i)⟩⟩

private lemma exists_bool_of_mem_prodEdgeFiber {m : ℕ} {p exp : Fin m → ℕ}
    {E : ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet}
    {x y : ∀ i : Fin m, ZMod (p i ^ exp i)} (he : s(x, y) ∈ prodEdgeFiber E) :
    ∃ b : Fin m → Bool, x = vertexOfBool E b ∧ y = vertexOfBool E (notBool b) := by
  let b : Fin m → Bool := fun i ↦ decide (x i = factorOutSnd E i)
  refine ⟨b, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · obtain ⟨h1, _⟩ := sym2_eq_of_mem_prodEdgeFiber he i
    rw [← factorOut_mk_eq E i] at h1
    dsimp only [vertexOfBool, b]
    rcases Sym2.eq_iff.mp h1 with ⟨hx, _⟩ | ⟨hx, _⟩
    · have hne : x i ≠ factorOutSnd E i := hx ▸ factorOut_ne E i
      simp [hx]
    · simp [hx]
  · obtain ⟨h1, _⟩ := sym2_eq_of_mem_prodEdgeFiber he i
    rw [← factorOut_mk_eq E i] at h1
    dsimp only [vertexOfBool, notBool, b]
    rcases Sym2.eq_iff.mp h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hne' : x i ≠ factorOutSnd E i := hx ▸ factorOut_ne E i
      simp [hne', hy]
    · simp [hx, hy]

private noncomputable def boolOfProdEdge {m : ℕ} {p exp : Fin m → ℕ}
    (E : ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet)
    (e : Sym2 (∀ i : Fin m, ZMod (p i ^ exp i))) : Fin m → Bool :=
  fun i ↦ decide ((Quot.out e).1 i = factorOutSnd E i)

private lemma boolOfProdEdge_eq_of_out_fst {m : ℕ} {p exp : Fin m → ℕ}
    (E : ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet)
    (e : Sym2 (∀ i : Fin m, ZMod (p i ^ exp i))) (b : Fin m → Bool)
    (h1 : (Quot.out e).1 = vertexOfBool E b) :
    boolOfProdEdge E e = b := by
  ext j
  change decide ((Quot.out e).1 j = factorOutSnd E j) = b j
  rw [h1]
  exact decide_bif_eq_snd (factorOut_ne E j) (b j)

private noncomputable def halfBoolEquivProdEdgeFiber {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (E : ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet) :
    {b : Fin m → Bool // b ⟨0, hm⟩ = false} ≃ prodEdgeFiber E where
  toFun b := edgeOfBool hm E b.1
  invFun e :=
    let b₀ := boolOfProdEdge E e.1
    ⟨bif b₀ ⟨0, hm⟩ then notBool b₀ else b₀, by
      cases h0 : b₀ ⟨0, hm⟩ <;> simp [notBool, h0]⟩
  left_inv := by
    rintro ⟨b, hb0⟩
    ext1
    change (bif boolOfProdEdge E (edgeOfBool hm E b).1 ⟨0, hm⟩ then
      notBool (boolOfProdEdge E (edgeOfBool hm E b).1) else
      boolOfProdEdge E (edgeOfBool hm E b).1) = b
    have hout : s((Quot.out (edgeOfBool hm E b).1).1,
        (Quot.out (edgeOfBool hm E b).1).2) =
        s(vertexOfBool E b, vertexOfBool E (notBool b)) :=
      Quot.out_eq _
    rcases Sym2.eq_iff.mp hout with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [boolOfProdEdge_eq_of_out_fst E _ b h1, hb0, Bool.cond_false]
    · rw [boolOfProdEdge_eq_of_out_fst E _ (notBool b) h1]
      have hnb0 : notBool b ⟨0, hm⟩ = true := by simp [notBool, hb0]
      rw [hnb0, Bool.cond_true, notBool_notBool]
  right_inv := by
    rintro ⟨e, he⟩
    ext1
    change s(vertexOfBool E (bif boolOfProdEdge E e ⟨0, hm⟩ then
        notBool (boolOfProdEdge E e) else boolOfProdEdge E e),
      vertexOfBool E (notBool (bif boolOfProdEdge E e ⟨0, hm⟩ then
        notBool (boolOfProdEdge E e) else boolOfProdEdge E e))) = e
    have hout : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
    have he' : s((Quot.out e).1, (Quot.out e).2) ∈ prodEdgeFiber E := hout.symm ▸ he
    obtain ⟨b, hx, hy⟩ := exists_bool_of_mem_prodEdgeFiber he'
    rw [boolOfProdEdge_eq_of_out_fst E e b hx]
    cases h0 : b ⟨0, hm⟩
    · rw [Bool.cond_false, ← hx, ← hy, hout]
    · rw [Bool.cond_true, notBool_notBool, Sym2.eq_swap, ← hx, ← hy, hout]

private def boolProdHalfBoolEquiv {m : ℕ} (hm : 0 < m) :
    Bool × {b : Fin m → Bool // b ⟨0, hm⟩ = false} ≃ (Fin m → Bool) where
  toFun p := bif p.1 then notBool p.2.1 else p.2.1
  invFun f := (f ⟨0, hm⟩, ⟨bif f ⟨0, hm⟩ then notBool f else f, by
    cases h : f ⟨0, hm⟩ <;> simp [notBool, h]⟩)
  left_inv := by
    rintro ⟨c, ⟨b, hb⟩⟩
    ext
    · cases c <;> simp [notBool, hb]
    · cases c <;> simp [notBool, hb]
  right_inv f := by
    ext i
    cases h : f ⟨0, hm⟩ <;> simp [h]

private lemma card_halfBool {m : ℕ} (hm : 0 < m) :
    Fintype.card {b : Fin m → Bool // b ⟨0, hm⟩ = false} = 2 ^ (m - 1) := by
  have hmul : 2 * Fintype.card {b : Fin m → Bool // b ⟨0, hm⟩ = false} = 2 ^ m := by
    have hcard := Fintype.card_congr (boolProdHalfBoolEquiv hm)
    simpa [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin] using hcard
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  omega

private noncomputable instance instFintypeProdEdgeFiber {m : ℕ} {p exp : Fin m → ℕ} [NeZero m]
    (E : ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet) :
    Fintype (prodEdgeFiber E) :=
  Fintype.ofEquiv _ (halfBoolEquivProdEdgeFiber (Nat.pos_of_ne_zero (NeZero.ne m)) E)

/-- For `0 < m`, every fiber `prodEdgeFiber E` has exact `Nat.card` equal to `2 ^ (m - 1)`. -/
theorem natCard_prodEdgeFiber {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (E : ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet) :
    Nat.card (prodEdgeFiber E) = 2 ^ (m - 1) := by
  rw [← Nat.card_congr (halfBoolEquivProdEdgeFiber hm E), Nat.card_eq_fintype_card,
    card_halfBool hm]

/-- For `0 < m`, every fiber `prodEdgeFiber E` has exact `Set.ncard` equal to `2 ^ (m - 1)`. -/
theorem card_prodEdgeFiber {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (E : ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet) :
    (prodEdgeFiber E).ncard = 2 ^ (m - 1) := by
  rw [← Nat.card_coe_set_eq, natCard_prodEdgeFiber hm E]

/-- For `0 < m`, every fiber `prodEdgeFiber E` is non-empty. -/
theorem nonempty_prodEdgeFiber {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (E : ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet) :
    (prodEdgeFiber E).Nonempty :=
  ⟨(edgeOfBool hm E (fun _ ↦ false)).1, (edgeOfBool hm E (fun _ ↦ false)).2⟩

private def prodEdgeSetEquivSigmaFiber {m : ℕ} {p exp : Fin m → ℕ} :
    (prodUnitaryCayleyGraph m p exp).edgeSet ≃
      Σ E : ∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet,
        prodEdgeFiber E where
  toFun e := ⟨prodEdgeProj e, ⟨e.1, e.2, rfl⟩⟩
  invFun s := ⟨s.2.1, s.2.2.1⟩
  left_inv e := Subtype.ext rfl
  right_inv s := by
    rcases s with ⟨E, ⟨e, he, rfl⟩⟩
    rfl

/-- For `0 < m` and primes `p i`, the number of edges of `prodUnitaryCayleyGraph m p exp` equals
the number of tuples of factor edges multiplied by `2 ^ (m - 1)`. -/
theorem card_edgeSet_prodUnitaryCayleyGraph {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) :
    Nat.card (prodUnitaryCayleyGraph m p exp).edgeSet =
      Nat.card (∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet) *
        2 ^ (m - 1) := by
  have : ∀ i : Fin m, NeZero (p i ^ exp i) := fun i ↦ ⟨pow_ne_zero (exp i) (hp i).ne_zero⟩
  have : NeZero m := ⟨hm.ne'⟩
  rw [Nat.card_congr prodEdgeSetEquivSigmaFiber, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, natCard_prodEdgeFiber hm]
  simp [Nat.card_eq_fintype_card]

/-- For `0 < m`, distinct primes `p i`, and positive exponents `0 < exp i`,
`Nat.card (∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet) * 2 ^ m`
equals `(∏ i : Fin m, p i ^ exp i) * Nat.totient (∏ i : Fin m, p i ^ exp i)`. -/
theorem card_pi_unitaryCayleyGraph_edgeSet_mul_pow_two {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hinj : Function.Injective p)
    (hexp : ∀ i : Fin m, 0 < exp i) :
    Nat.card (∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet) * 2 ^ m =
      (∏ i : Fin m, p i ^ exp i) * Nat.totient (∏ i : Fin m, p i ^ exp i) := by
  set n := ∏ i : Fin m, p i ^ exp i
  have : NeZero n :=
    ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (exp i) (hp i).ne_zero⟩
  have hn2 : 2 ≤ n := two_le_prod_prime_pow hm hp hexp
  have hiso : Nat.card (SimpleGraph.unitaryCayleyGraph n).edgeSet =
      Nat.card (prodUnitaryCayleyGraph m p exp).edgeSet :=
    Nat.card_congr (unitaryCayleyGraphProdIso hp hinj hexp).mapEdgeSet
  have htwo := two_mul_card_edgeFinset_unitaryCayleyGraph hn2
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, hiso,
    card_edgeSet_prodUnitaryCayleyGraph hm hp] at htwo
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  rw [hpow, ← mul_left_comm, htwo]

/-- For `0 < m`, distinct primes `p i`, and positive exponents `0 < exp i`, `2 ^ m` divides
`(∏ i : Fin m, p i ^ exp i) * Nat.totient (∏ i : Fin m, p i ^ exp i)`. -/
theorem pow_two_dvd_prod_mul_totient {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hinj : Function.Injective p)
    (hexp : ∀ i : Fin m, 0 < exp i) :
    2 ^ m ∣ (∏ i : Fin m, p i ^ exp i) * Nat.totient (∏ i : Fin m, p i ^ exp i) :=
  ⟨Nat.card (∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet), by
    rw [← card_pi_unitaryCayleyGraph_edgeSet_mul_pow_two hm hp hinj hexp, mul_comm]⟩

/-- For `0 < m`, distinct primes `p i`, and positive exponents `0 < exp i`, the number of tuples of
factor edges in `∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet` is
`((∏ i : Fin m, p i ^ exp i) * Nat.totient (∏ i : Fin m, p i ^ exp i)) / 2 ^ m`. -/
theorem card_pi_unitaryCayleyGraph_edgeSet {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hinj : Function.Injective p)
    (hexp : ∀ i : Fin m, 0 < exp i) :
    Nat.card (∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet) =
      (∏ i : Fin m, p i ^ exp i) * Nat.totient (∏ i : Fin m, p i ^ exp i) / 2 ^ m := by
  rw [← card_pi_unitaryCayleyGraph_edgeSet_mul_pow_two hm hp hinj hexp,
    Nat.mul_div_cancel _ (by positivity)]

/-- Equivalence between tuples of factor edges and
`Fin ((∏ i : Fin m, p i ^ exp i) * Nat.totient (∏ i : Fin m, p i ^ exp i) / 2 ^ m)`. -/
noncomputable def piEdgeSetEquivFin {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hinj : Function.Injective p)
    (hexp : ∀ i : Fin m, 0 < exp i) :
    (∀ i : Fin m, (SimpleGraph.unitaryCayleyGraph (p i ^ exp i)).edgeSet) ≃
      Fin ((∏ i : Fin m, p i ^ exp i) * Nat.totient (∏ i : Fin m, p i ^ exp i) / 2 ^ m) :=
  have : ∀ i : Fin m, NeZero (p i ^ exp i) := fun i ↦ ⟨pow_ne_zero (exp i) (hp i).ne_zero⟩
  Fintype.equivFinOfCardEq
    (Nat.card_eq_fintype_card.symm.trans (card_pi_unitaryCayleyGraph_edgeSet hm hp hinj hexp))

/-- Explicit strong edge labeling of `SimpleGraph.unitaryCayleyGraph (∏ i : Fin m, p i ^ exp i)`
with `(∏ i : Fin m, p i ^ exp i) * Nat.totient (∏ i : Fin m, p i ^ exp i) / 2 ^ m` colors, obtained
by transporting `prodEdgeProj` along `unitaryCayleyGraphProdIso`. -/
noncomputable def unitaryCayleyStrongEdgeLabeling {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hinj : Function.Injective p)
    (hexp : ∀ i : Fin m, 0 < exp i) :
    (SimpleGraph.unitaryCayleyGraph (∏ i : Fin m, p i ^ exp i)).EdgeLabeling
      (Fin ((∏ i : Fin m, p i ^ exp i) * Nat.totient (∏ i : Fin m, p i ^ exp i) / 2 ^ m)) :=
  fun e ↦ piEdgeSetEquivFin hm hp hinj hexp
    (prodEdgeProj ((unitaryCayleyGraphProdIso hp hinj hexp).mapEdgeSet e))

/-- The strong edge labeling `unitaryCayleyStrongEdgeLabeling` is surjective. -/
theorem surjective_unitaryCayleyStrongEdgeLabeling {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hinj : Function.Injective p)
    (hexp : ∀ i : Fin m, 0 < exp i) :
    Function.Surjective (unitaryCayleyStrongEdgeLabeling hm hp hinj hexp) := by
  intro c
  let E := (piEdgeSetEquivFin hm hp hinj hexp).symm c
  obtain ⟨e_prod, ⟨he_edge, he_proj⟩⟩ := nonempty_prodEdgeFiber hm E
  let iso := unitaryCayleyGraphProdIso hp hinj hexp
  refine ⟨iso.symm.mapEdgeSet ⟨e_prod, he_edge⟩, ?_⟩
  dsimp only [unitaryCayleyStrongEdgeLabeling]
  have hmap : iso.mapEdgeSet (iso.symm.mapEdgeSet ⟨e_prod, he_edge⟩) = ⟨e_prod, he_edge⟩ := by
    ext1
    change Sym2.map iso (Sym2.map iso.symm e_prod) = e_prod
    rw [Sym2.map_map]
    simp
  rw [hmap, he_proj, Equiv.apply_symm_apply]

/-- The color class of color `c` under `unitaryCayleyStrongEdgeLabeling`. -/
def unitaryCayleyStrongColorClass {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hinj : Function.Injective p)
    (hexp : ∀ i : Fin m, 0 < exp i)
    (c : Fin ((∏ i : Fin m, p i ^ exp i) * Nat.totient (∏ i : Fin m, p i ^ exp i) / 2 ^ m)) :
    Set (Sym2 (ZMod (∏ i : Fin m, p i ^ exp i))) :=
  {e | ∃ h : e ∈ (SimpleGraph.unitaryCayleyGraph (∏ i : Fin m, p i ^ exp i)).edgeSet,
    unitaryCayleyStrongEdgeLabeling hm hp hinj hexp ⟨e, h⟩ = c}

private lemma image_unitaryCayleyStrongColorClass {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hinj : Function.Injective p)
    (hexp : ∀ i : Fin m, 0 < exp i)
    (c : Fin ((∏ i : Fin m, p i ^ exp i) * Nat.totient (∏ i : Fin m, p i ^ exp i) / 2 ^ m)) :
    Sym2.map (unitaryCayleyGraphProdIso hp hinj hexp) ''
      unitaryCayleyStrongColorClass hm hp hinj hexp c =
      prodEdgeFiber ((piEdgeSetEquivFin hm hp hinj hexp).symm c) := by
  let iso := unitaryCayleyGraphProdIso hp hinj hexp
  ext e'
  simp only [Set.mem_image, unitaryCayleyStrongColorClass, Set.mem_ofPred_eq,
    unitaryCayleyStrongEdgeLabeling, mem_prodEdgeFiber_iff]
  constructor
  · rintro ⟨e, ⟨he, hc⟩, rfl⟩
    refine ⟨(iso.mapEdgeSet ⟨e, he⟩).2, ?_⟩
    exact ((piEdgeSetEquivFin hm hp hinj hexp).symm_apply_eq.mpr hc.symm).symm
  · rintro ⟨he', hproj⟩
    let e : (SimpleGraph.unitaryCayleyGraph (∏ i : Fin m, p i ^ exp i)).edgeSet :=
      iso.symm.mapEdgeSet ⟨e', he'⟩
    have hmap : iso.mapEdgeSet e = ⟨e', he'⟩ := by
      ext1
      change Sym2.map iso (Sym2.map iso.symm e') = e'
      rw [Sym2.map_map]
      simp
    refine ⟨e.1, ⟨e.2, ?_⟩, congrArg Subtype.val hmap⟩
    rw [show (⟨e.1, e.2⟩ : (SimpleGraph.unitaryCayleyGraph _).edgeSet) = e from rfl,
      hmap, hproj, Equiv.apply_symm_apply]

/-- Every color class of `unitaryCayleyStrongEdgeLabeling` is an induced matching of
`SimpleGraph.unitaryCayleyGraph (∏ i : Fin m, p i ^ exp i)`. -/
theorem isInducedMatching_unitaryCayleyStrongColorClass {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hinj : Function.Injective p)
    (hexp : ∀ i : Fin m, 0 < exp i)
    (c : Fin ((∏ i : Fin m, p i ^ exp i) * Nat.totient (∏ i : Fin m, p i ^ exp i) / 2 ^ m)) :
    (SimpleGraph.unitaryCayleyGraph (∏ i : Fin m, p i ^ exp i)).IsInducedMatching
      (unitaryCayleyStrongColorClass hm hp hinj hexp c) := by
  rw [(unitaryCayleyGraphProdIso hp hinj hexp).isInducedMatching_iff,
    image_unitaryCayleyStrongColorClass hm hp hinj hexp c]
  exact isInducedMatching_prodEdgeFiber _

/-- Every color class of `unitaryCayleyStrongEdgeLabeling` is non-empty. -/
theorem nonempty_unitaryCayleyStrongColorClass {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hinj : Function.Injective p)
    (hexp : ∀ i : Fin m, 0 < exp i)
    (c : Fin ((∏ i : Fin m, p i ^ exp i) * Nat.totient (∏ i : Fin m, p i ^ exp i) / 2 ^ m)) :
    (unitaryCayleyStrongColorClass hm hp hinj hexp c).Nonempty := by
  obtain ⟨e, he⟩ := surjective_unitaryCayleyStrongEdgeLabeling hm hp hinj hexp c
  exact ⟨e.1, e.2, he⟩

/-- Every color class of `unitaryCayleyStrongEdgeLabeling` has exact cardinality `2 ^ (m - 1)`. -/
theorem card_unitaryCayleyStrongColorClass {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hinj : Function.Injective p)
    (hexp : ∀ i : Fin m, 0 < exp i)
    (c : Fin ((∏ i : Fin m, p i ^ exp i) * Nat.totient (∏ i : Fin m, p i ^ exp i) / 2 ^ m)) :
    (unitaryCayleyStrongColorClass hm hp hinj hexp c).ncard = 2 ^ (m - 1) := by
  let iso := unitaryCayleyGraphProdIso hp hinj hexp
  have hinj_map : Function.Injective (Sym2.map iso) := Sym2.map.injective iso.injective
  rw [← Set.ncard_image_of_injective _ hinj_map,
    image_unitaryCayleyStrongColorClass hm hp hinj hexp c,
    card_prodEdgeFiber hm]

end InducedMatchingPartition

/-! ### 4. Part B — Multilinear Rank Upper Bound $\le 2^{m-1}$ on Induced Matchings -/

section MultilinearRankBound

private def matchingEndpoints {V : Type*} [Fintype V] [DecidableEq V]
    (M : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun x : V ↦ ∃ e ∈ M, x ∈ e

private lemma mem_matchingEndpoints_iff {V : Type*} [Fintype V] [DecidableEq V]
    {M : Finset (Sym2 V)} {x : V} :
    x ∈ matchingEndpoints M ↔ ∃ e ∈ M, x ∈ e := by
  simp [matchingEndpoints]

private noncomputable def edgeOfMatchingEndpoint {V : Type*} [Fintype V] [DecidableEq V]
    {M : Finset (Sym2 V)} (x : matchingEndpoints M) : M :=
  have hx : ∃ e ∈ M, x.1 ∈ e := (mem_matchingEndpoints_iff.mp x.2)
  ⟨Classical.choose hx, (Classical.choose_spec hx).1⟩

private lemma mem_edgeOfMatchingEndpoint {V : Type*} [Fintype V] [DecidableEq V]
    {M : Finset (Sym2 V)} (x : matchingEndpoints M) :
    x.1 ∈ (edgeOfMatchingEndpoint x).1 := by
  have hx : ∃ e ∈ M, x.1 ∈ e := (mem_matchingEndpoints_iff.mp x.2)
  exact (Classical.choose_spec hx).2

private lemma edgeOfMatchingEndpoint_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : G.IsInducedMatching (M : Set (Sym2 V)))
    (x : matchingEndpoints M) (e : M) :
    edgeOfMatchingEndpoint x = e ↔ x.1 ∈ e.1 := by
  refine ⟨fun h ↦ h ▸ mem_edgeOfMatchingEndpoint x, fun hx ↦ Subtype.ext ?_⟩
  by_contra hne
  exact hM.not_mem_of_ne (edgeOfMatchingEndpoint x).2 e.2 hne (mem_edgeOfMatchingEndpoint x) hx

private lemma card_matchingEndpoints_eq_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : G.IsInducedMatching (M : Set (Sym2 V))) :
    Fintype.card (matchingEndpoints M) = 2 * M.card := by
  classical
  have hfiber : ∀ e ∈ (Finset.univ : Finset M),
      (Finset.univ.filter fun x : matchingEndpoints M ↦ edgeOfMatchingEndpoint x = e).card = 2 := by
    rintro ⟨e, heM⟩ _
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := hM.1 s(u, v) heM
      have hu_mem : u ∈ matchingEndpoints M :=
        mem_matchingEndpoints_iff.mpr ⟨s(u, v), heM, Sym2.mem_mk_left u v⟩
      have hv_mem : v ∈ matchingEndpoints M :=
        mem_matchingEndpoints_iff.mpr ⟨s(u, v), heM, Sym2.mem_mk_right u v⟩
      have hset : (Finset.univ.filter fun x : matchingEndpoints M ↦
          edgeOfMatchingEndpoint x = ⟨s(u, v), heM⟩) =
          {⟨u, hu_mem⟩, ⟨v, hv_mem⟩} := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          edgeOfMatchingEndpoint_eq_iff hM, Sym2.mem_iff, Finset.mem_insert,
          Finset.mem_singleton, Subtype.mk.injEq]
      rw [hset, Finset.card_pair]
      exact fun h ↦ huv.ne (congrArg Subtype.val h)
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := edgeOfMatchingEndpoint (M := M)) (s := Finset.univ) (t := Finset.univ)
    (fun x _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe M, smul_eq_mul, mul_comm] at hsum
  exact hsum

private noncomputable def mateOfMatchingEndpoint {V : Type*} [Fintype V] [DecidableEq V]
    {M : Finset (Sym2 V)} (x : matchingEndpoints M) : V :=
  Classical.choose (Sym2.mem_iff_exists.mp (mem_edgeOfMatchingEndpoint x))

private lemma sym2_mateOfMatchingEndpoint_eq {V : Type*} [Fintype V] [DecidableEq V]
    {M : Finset (Sym2 V)} (x : matchingEndpoints M) :
    s(x.1, mateOfMatchingEndpoint x) = (edgeOfMatchingEndpoint x).1 :=
  (Classical.choose_spec (Sym2.mem_iff_exists.mp (mem_edgeOfMatchingEndpoint x))).symm

private lemma sym2_mateOfMatchingEndpoint_mem {V : Type*} [Fintype V] [DecidableEq V]
    {M : Finset (Sym2 V)} (x : matchingEndpoints M) :
    s(x.1, mateOfMatchingEndpoint x) ∈ M := by
  rw [sym2_mateOfMatchingEndpoint_eq]
  exact (edgeOfMatchingEndpoint x).2

private lemma adj_mateOfMatchingEndpoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : G.IsInducedMatching (M : Set (Sym2 V)))
    (x : matchingEndpoints M) :
    G.Adj x.1 (mateOfMatchingEndpoint x) :=
  hM.1 _ (sym2_mateOfMatchingEndpoint_mem x)

private lemma not_adj_mateOfMatchingEndpoint_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : G.IsInducedMatching (M : Set (Sym2 V)))
    {x y : matchingEndpoints M} (hxy : x ≠ y) :
    ¬ G.Adj x.1 (mateOfMatchingEndpoint y) := by
  intro hadj
  by_cases hedge : s(x.1, mateOfMatchingEndpoint x) = s(y.1, mateOfMatchingEndpoint y)
  · have hx_mem : x.1 ∈ s(y.1, mateOfMatchingEndpoint y) :=
      hedge ▸ Sym2.mem_mk_left x.1 (mateOfMatchingEndpoint x)
    rcases Sym2.mem_iff.mp hx_mem with h1 | h2
    · exact hxy (Subtype.ext h1)
    · exact hadj.ne h2
  · exact hM.not_adj (sym2_mateOfMatchingEndpoint_mem x) (sym2_mateOfMatchingEndpoint_mem y) hedge
      (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) hadj

/-- **Multilinear rank upper bound on induced matchings (doubled form)**: for `0 < m`, primes
`p i`, positive exponents `0 < exp i`, and any finite induced matching `M` of
`prodUnitaryCayleyGraph m p exp`, twice the cardinality of `M` is at most `2 ^ m`. -/
theorem two_mul_card_isInducedMatching_prodUnitaryCayleyGraph_le
    {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hexp : ∀ i : Fin m, 0 < exp i)
    (M : Finset (Sym2 (∀ i : Fin m, ZMod (p i ^ exp i))))
    (hM : (prodUnitaryCayleyGraph m p exp).IsInducedMatching (M : Set _)) :
    2 * M.card ≤ 2 ^ m := by
  classical
  have : ∀ i : Fin m, NeZero (p i ^ exp i) := fun i ↦ ⟨pow_ne_zero (exp i) (hp i).ne_zero⟩
  let a (x : matchingEndpoints M) (i : Fin m) : ℚ := ((x.1 i).val % p i : ℕ)
  let b (x : matchingEndpoints M) (i : Fin m) : ℚ :=
    (((mateOfMatchingEndpoint x : ∀ j : Fin m, ZMod (p j ^ exp j)) i).val % p i : ℕ)
  have hprod_self : ∀ x : matchingEndpoints M, ∏ i : Fin m, (a x i - b x i) ≠ 0 := by
    intro x
    rw [Finset.prod_ne_zero_iff]
    intro i _
    have hadj := adj_mateOfMatchingEndpoint hM x
    have hmod : (x.1 i).val % p i ≠
        ((mateOfMatchingEndpoint x : ∀ j : Fin m, ZMod (p j ^ exp j)) i).val % p i :=
      (prodUnitaryCayleyGraph_adj_iff_mod_ne hm hp hexp).mp hadj i
    exact sub_ne_zero.mpr (by dsimp only [a, b]; exact_mod_cast hmod)
  have hprod_ne : ∀ {x y : matchingEndpoints M}, x ≠ y → ∏ i : Fin m, (a x i - b y i) = 0 := by
    intro x y hxy
    have hnadj := not_adj_mateOfMatchingEndpoint_of_ne hM hxy
    rw [prodUnitaryCayleyGraph_adj_iff_mod_ne hm hp hexp, not_forall] at hnadj
    obtain ⟨i, hi⟩ := hnadj
    rw [not_ne_iff] at hi
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    exact sub_eq_zero.mpr (by dsimp only [a, b]; exact_mod_cast hi)
  have hexpand : ∀ x y : matchingEndpoints M,
      ∏ i : Fin m, (a x i - b y i) =
        ∑ S : Finset (Fin m), (∏ i ∈ S, a x i) * (∏ i ∈ Sᶜ, (-b y i)) := by
    intro x y
    simp only [sub_eq_add_neg]
    exact Fintype.prod_add (a x) (fun i ↦ -b y i)
  let A (x : matchingEndpoints M) (S : Finset (Fin m)) : ℚ := ∏ i ∈ S, a x i
  let B (y : matchingEndpoints M) (S : Finset (Fin m)) : ℚ :=
    (∏ i ∈ Sᶜ, (-b y i)) * (∏ i : Fin m, (a y i - b y i))⁻¹
  have hortho : ∀ x y : matchingEndpoints M,
      ∑ S : Finset (Fin m), A x S * B y S = if x = y then 1 else 0 := by
    intro x y
    have hpull : ∑ S : Finset (Fin m), A x S * B y S =
        (∑ S : Finset (Fin m), (∏ i ∈ S, a x i) * (∏ i ∈ Sᶜ, (-b y i))) *
          (∏ i : Fin m, (a y i - b y i))⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      dsimp only [A, B]
      ring
    rw [hpull, ← hexpand x y]
    split_ifs with hxy
    · subst hxy
      exact mul_inv_cancel₀ (hprod_self x)
    · rw [hprod_ne hxy, zero_mul]
  let L₁ : (matchingEndpoints M → ℚ) →ₗ[ℚ] (Finset (Fin m) → ℚ) :=
    { toFun := fun c S ↦ ∑ x : matchingEndpoints M, c x * A x S
      map_add' := fun c₁ c₂ ↦ by
        ext S; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext S; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  let L₂ : (Finset (Fin m) → ℚ) →ₗ[ℚ] (matchingEndpoints M → ℚ) :=
    { toFun := fun d y ↦ ∑ S : Finset (Fin m), d S * B y S
      map_add' := fun d₁ d₂ ↦ by
        ext y; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r d ↦ by
        ext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hleft : Function.LeftInverse L₂ L₁ := by
    intro c
    ext y
    change ∑ S : Finset (Fin m), (∑ x : matchingEndpoints M, c x * A x S) * B y S = c y
    have hswap : ∑ S : Finset (Fin m), (∑ x : matchingEndpoints M, c x * A x S) * B y S =
        ∑ x : matchingEndpoints M, c x * (∑ S : Finset (Fin m), A x S * B y S) := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.mul_sum]
    rw [hswap]
    simp [hortho]
  have hrank := LinearMap.finrank_le_finrank_of_injective hleft.injective
  rw [Module.finrank_eq_card_basis (Pi.basisFun ℚ (matchingEndpoints M)),
    Module.finrank_eq_card_basis (Pi.basisFun ℚ (Finset (Fin m))),
    card_matchingEndpoints_eq_two_mul hM, Fintype.card_finset, Fintype.card_fin] at hrank
  exact hrank

/-- **Multilinear rank upper bound on induced matchings**: for `0 < m`, primes `p i`, positive
exponents `0 < exp i`, and any finite induced matching `M` of `prodUnitaryCayleyGraph m p exp`,
`M.card ≤ 2 ^ (m - 1)`. -/
theorem card_isInducedMatching_prodUnitaryCayleyGraph_le
    {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hexp : ∀ i : Fin m, 0 < exp i)
    (M : Finset (Sym2 (∀ i : Fin m, ZMod (p i ^ exp i))))
    (hM : (prodUnitaryCayleyGraph m p exp).IsInducedMatching (M : Set _)) :
    M.card ≤ 2 ^ (m - 1) := by
  have h2 := two_mul_card_isInducedMatching_prodUnitaryCayleyGraph_le hm hp hexp M hM
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  omega

/-- Every finite induced matching `M` of
`SimpleGraph.unitaryCayleyGraph (∏ i : Fin m, p i ^ exp i)` has cardinality at most
`2 ^ (m - 1)`. -/
theorem card_isInducedMatching_unitaryCayleyGraph_prod_le
    {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hinj : Function.Injective p)
    (hexp : ∀ i : Fin m, 0 < exp i)
    (M : Finset (Sym2 (ZMod (∏ i : Fin m, p i ^ exp i))))
    (hM : (SimpleGraph.unitaryCayleyGraph (∏ i : Fin m, p i ^ exp i)).IsInducedMatching
      (M : Set _)) :
    M.card ≤ 2 ^ (m - 1) := by
  classical
  let iso := unitaryCayleyGraphProdIso hp hinj hexp
  let M' : Finset (Sym2 (∀ i : Fin m, ZMod (p i ^ exp i))) := M.image (Sym2.map iso)
  have hcard : M'.card = M.card :=
    Finset.card_image_of_injective M (Sym2.map.injective iso.injective)
  have hM' : (prodUnitaryCayleyGraph m p exp).IsInducedMatching (M' : Set _) := by
    rw [Finset.coe_image]
    exact hM.of_iso iso
  rw [← hcard]
  exact card_isInducedMatching_prodUnitaryCayleyGraph_le hm hp hexp M' hM'

/-- Equality-modulus form of `card_isInducedMatching_unitaryCayleyGraph_prod_le`: if
`n = ∏ i : Fin m, p i ^ exp i`, then every finite induced matching `M` of
`SimpleGraph.unitaryCayleyGraph n` has cardinality at most `2 ^ (m - 1)`. -/
theorem card_isInducedMatching_unitaryCayleyGraph_le
    {n m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hinj : Function.Injective p)
    (hexp : ∀ i : Fin m, 0 < exp i) (hn : n = ∏ i : Fin m, p i ^ exp i)
    (M : Finset (Sym2 (ZMod n)))
    (hM : (SimpleGraph.unitaryCayleyGraph n).IsInducedMatching (M : Set _)) :
    M.card ≤ 2 ^ (m - 1) := by
  subst hn
  exact card_isInducedMatching_unitaryCayleyGraph_prod_le hm hp hinj hexp M hM

/-- **Strong edge coloring lower bound for unitary Cayley graphs**: for
`n = ∏ i : Fin m, p i ^ exp i` (`0 < m`, distinct primes `p i`, `0 < exp i`), any edge labeling
`c : (SimpleGraph.unitaryCayleyGraph n).EdgeLabeling (Fin k)` whose color classes are induced
matchings requires at least `n * Nat.totient n / 2 ^ m` colors (`n * Nat.totient n / 2 ^ m ≤ k`). -/
theorem le_card_colors_of_isInducedMatching_unitaryCayleyGraph
    {n m k : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hinj : Function.Injective p)
    (hexp : ∀ i : Fin m, 0 < exp i) (hn : n = ∏ i : Fin m, p i ^ exp i)
    (c : (SimpleGraph.unitaryCayleyGraph n).EdgeLabeling (Fin k))
    (hc : ∀ j : Fin k, (SimpleGraph.unitaryCayleyGraph n).IsInducedMatching
      {e | ∃ h : e ∈ (SimpleGraph.unitaryCayleyGraph n).edgeSet, c ⟨e, h⟩ = j}) :
    n * Nat.totient n / 2 ^ m ≤ k := by
  classical
  subst hn
  let N := ∏ i : Fin m, p i ^ exp i
  have : NeZero N :=
    ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (exp i) (hp i).ne_zero⟩
  have hN2 : 2 ≤ N := two_le_prod_prime_pow hm hp hexp
  let fiberFinset (j : Fin k) : Finset (Sym2 (ZMod N)) :=
    (SimpleGraph.unitaryCayleyGraph N).edgeFinset.filter fun e ↦
      ∃ h : e ∈ (SimpleGraph.unitaryCayleyGraph N).edgeSet, c ⟨e, h⟩ = j
  have hfiber_le : ∀ j ∈ (Finset.univ : Finset (Fin k)), (fiberFinset j).card ≤ 2 ^ (m - 1) := by
    intro j _
    refine card_isInducedMatching_unitaryCayleyGraph_prod_le hm hp hinj hexp (fiberFinset j) ?_
    refine (hc j).mono_subset ?_
    intro e he
    exact (Finset.mem_filter.mp he).2
  have htotal : (SimpleGraph.unitaryCayleyGraph N).edgeFinset.card ≤ k * 2 ^ (m - 1) := by
    have hcov : (SimpleGraph.unitaryCayleyGraph N).edgeFinset ⊆
        Finset.univ.biUnion fiberFinset := by
      intro e he
      have he' : e ∈ (SimpleGraph.unitaryCayleyGraph N).edgeSet :=
        SimpleGraph.mem_edgeFinset.mp he
      rw [Finset.mem_biUnion]
      exact ⟨c ⟨e, he'⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨he, he', rfl⟩⟩
    calc (SimpleGraph.unitaryCayleyGraph N).edgeFinset.card
        ≤ (Finset.univ.biUnion fiberFinset).card := Finset.card_le_card hcov
      _ ≤ ∑ j : Fin k, (fiberFinset j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin k, 2 ^ (m - 1) := Finset.sum_le_sum hfiber_le
      _ = k * 2 ^ (m - 1) := by simp
  have htwo := two_mul_card_edgeFinset_unitaryCayleyGraph hN2
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  have hmul : N * Nat.totient N ≤ 2 ^ m * k := by
    calc N * Nat.totient N
        = 2 * (SimpleGraph.unitaryCayleyGraph N).edgeFinset.card := htwo.symm
      _ ≤ 2 * (k * 2 ^ (m - 1)) := Nat.mul_le_mul_left 2 htotal
      _ = (2 * 2 ^ (m - 1)) * k := by ring
      _ = 2 ^ m * k := by rw [← hpow]
  exact Nat.div_le_of_le_mul hmul

/-- **Lemma 3 (Strong Chromatic Index of Unitary Cayley Graphs)**: for any positive integer
$n = \prod_{i=0}^{m-1} p_i^{n_i}$ (`0 < m`, distinct primes `p i`, `0 < exp i`), the unitary Cayley
graph `SimpleGraph.unitaryCayleyGraph n` admits a surjective edge coloring into
`Fin (n * Nat.totient n / 2 ^ m)` whose color classes are induced matchings of size `2 ^ (m - 1)`,
and every edge coloring into `Fin k` whose color classes are induced matchings satisfies
`n * Nat.totient n / 2 ^ m ≤ k`. -/
theorem strongChromaticIndex_unitaryCayleyGraph
    {n m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hinj : Function.Injective p)
    (hexp : ∀ i : Fin m, 0 < exp i) (hn : n = ∏ i : Fin m, p i ^ exp i) :
    (2 ^ m ∣ n * Nat.totient n) ∧
    (∃ c : (SimpleGraph.unitaryCayleyGraph n).EdgeLabeling (Fin (n * Nat.totient n / 2 ^ m)),
      Function.Surjective c ∧
      ∀ j : Fin (n * Nat.totient n / 2 ^ m),
        (SimpleGraph.unitaryCayleyGraph n).IsInducedMatching
          {e | ∃ h : e ∈ (SimpleGraph.unitaryCayleyGraph n).edgeSet, c ⟨e, h⟩ = j} ∧
        ({e | ∃ h : e ∈ (SimpleGraph.unitaryCayleyGraph n).edgeSet, c ⟨e, h⟩ = j}).ncard =
          2 ^ (m - 1)) ∧
    (∀ (k : ℕ) (c : (SimpleGraph.unitaryCayleyGraph n).EdgeLabeling (Fin k)),
      (∀ j : Fin k, (SimpleGraph.unitaryCayleyGraph n).IsInducedMatching
        {e | ∃ h : e ∈ (SimpleGraph.unitaryCayleyGraph n).edgeSet, c ⟨e, h⟩ = j}) →
      n * Nat.totient n / 2 ^ m ≤ k) := by
  subst hn
  refine ⟨pow_two_dvd_prod_mul_totient hm hp hinj hexp,
    ⟨unitaryCayleyStrongEdgeLabeling hm hp hinj hexp,
      surjective_unitaryCayleyStrongEdgeLabeling hm hp hinj hexp, fun j ↦
        ⟨isInducedMatching_unitaryCayleyStrongColorClass hm hp hinj hexp j,
          card_unitaryCayleyStrongColorClass hm hp hinj hexp j⟩⟩,
    fun k c hc ↦ le_card_colors_of_isInducedMatching_unitaryCayleyGraph hm hp hinj hexp rfl c hc⟩

end MultilinearRankBound

end Papers.arxiv_2207_09690
