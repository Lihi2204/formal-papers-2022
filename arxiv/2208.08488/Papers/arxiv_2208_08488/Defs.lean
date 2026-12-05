module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holly Carter, N. Bradley Fox, "Odd Prime
   Graph Labelings", arXiv:2208.08488, https://arxiv.org/abs/2208.08488. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PrimeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Odd Prime Graph Labelings: Section 2 Preliminaries and Arithmetic Observations

This module formalizes Section 2 (*Preliminary Material*, ) of Holly Carter and
N. Bradley Fox, *Odd Prime Graph Labelings* (`arXiv:2208.08488v1`), on top of the canonical
prime and odd prime graph labeling definitions in
`PaperLib.Combinatorics.SimpleGraph.PrimeLabeling` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_08488.isOddPrime_of_le`,
  `Papers.arxiv_2208_08488.isOddPrime_of_spanningSubgraph`,
  `Papers.arxiv_2208_08488.isOddPrime_spanningCoe`:
  Lemma 1, proving that every spanning subgraph of an odd prime graph is
  odd prime.
* `Papers.arxiv_2208_08488.le_indepNum_of_isOddPrime`,
  `Papers.arxiv_2208_08488.not_isOddPrime_of_indepNum_lt`,
  `Papers.arxiv_2208_08488.isOddPrime_top_fin_four`,
  `Papers.arxiv_2208_08488.not_isOddPrime_top_fin_five`:
  Lemma 2, establishing the independence-number lower bound
  `⌊(n + 1) / 3⌋ ≤ G.indepNum` for odd prime graphs of order `n`, its contrapositive obstruction,
  and concrete witnesses showing $K_4$ is odd prime whereas $K_5$ is not.
* `Papers.arxiv_2208_08488.int_gcd_add_two_pow_of_odd`,
  `Papers.arxiv_2208_08488.int_gcd_sub_left`,
  `Papers.arxiv_2208_08488.int_gcd_add_mul_right`, and `ℕ` coprimality specializations
  `Papers.arxiv_2208_08488.nat_coprime_add_two_pow_of_odd`,
  `Papers.arxiv_2208_08488.nat_coprime_of_odd_of_sub_eq_two_pow`,
  `Papers.arxiv_2208_08488.nat_coprime_of_odd_of_dist_eq_two_pow`,
  `Papers.arxiv_2208_08488.nat_coprime_of_odd_of_dist_eq_two`,
  `Papers.arxiv_2208_08488.nat_coprime_of_odd_of_dist_eq_four`,
  `Papers.arxiv_2208_08488.nat_coprime_of_odd_of_dist_eq_eight`,
  `Papers.arxiv_2208_08488.nat_coprime_of_odd_of_dist_eq_sixteen`, together with the odd-index
  construction helper `Papers.arxiv_2208_08488.isOddPrime_of_index`:
  Observation 3 and power-of-two distance coprimality lemmas.

## Source correspondence

* Section 2, Lemma 1: `isOddPrime_of_le`, `isOddPrime_of_spanningSubgraph`,
  `isOddPrime_spanningCoe`.
* Section 2, Lemma 2: `le_indepNum_of_isOddPrime`,
  `not_isOddPrime_of_indepNum_lt`, `isOddPrime_top_fin_four`, `not_isOddPrime_top_fin_five`.
* Section 2, Observation 3: `int_gcd_add_two_pow_of_odd`, `int_gcd_sub_left`,
  `int_gcd_add_mul_right`, `nat_coprime_add_two_pow_of_odd`,
  `nat_coprime_of_odd_of_sub_eq_two_pow`, `nat_coprime_of_odd_of_dist_eq_two_pow`,
  `nat_coprime_of_odd_of_dist_eq_two`, `nat_coprime_of_odd_of_dist_eq_four`,
  `nat_coprime_of_odd_of_dist_eq_eight`, `nat_coprime_of_odd_of_dist_eq_sixteen`,
  `isOddPrime_of_index`.

## Formalization Notes

None. The integer GCD identities in Section 2 hold for all integers `a`, `b`,
`t` and all natural numbers `k` without requiring nonzero or positivity side conditions.
-/

public section

namespace Papers.arxiv_2208_08488

open SimpleGraph

/-! ### 1. Spanning Subgraphs and Independence Number Bounds (Section 2, Lemmas 1–2) -/

section Preliminaries

variable {V : Type*}

/-- Every spanning subgraph `G ≤ H` of an odd prime graph `H` is odd prime. -/
theorem isOddPrime_of_le [Fintype V] {G H : SimpleGraph V}
    (hH : H.IsOddPrime) (hle : G ≤ H) : G.IsOddPrime := by
  rcases isOddPrime_iff.mp hH with ⟨ℓ, hℓ⟩
  exact isOddPrime_iff.mpr ⟨ℓ, hℓ.of_le hle⟩

/-- Every spanning `SimpleGraph.Subgraph` of an odd prime graph `G` is odd prime via its induced
subgraph coercion `H'.coe`. -/
theorem isOddPrime_of_spanningSubgraph [Fintype V] {G : SimpleGraph V}
    (hG : G.IsOddPrime) (H' : G.Subgraph) (hspan : H'.IsSpanning) [Fintype H'.verts] :
    H'.coe.IsOddPrime :=
  (H'.spanningCoeEquivCoeOfSpanning hspan).isOddPrime_iff.mp
    (isOddPrime_of_le hG H'.spanningCoe_le)

/-- The spanning simple-graph coercion `H'.spanningCoe` of any subgraph `H'` of an odd prime
graph `G` is odd prime. -/
theorem isOddPrime_spanningCoe [Fintype V] {G : SimpleGraph V}
    (hG : G.IsOddPrime) (H' : G.Subgraph) : H'.spanningCoe.IsOddPrime :=
  isOddPrime_of_le hG H'.spanningCoe_le

private lemma card_oddMultiplesOfThree (n : ℕ) :
    ((Finset.range ((n + 1) / 3)).image (fun i ↦ 6 * i + 3)).card = (n + 1) / 3 := by
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro a b h
    dsimp only at h
    omega

/-- In any odd prime graph `G` on `n` vertices, the independence number satisfies
`⌊(n + 1) / 3⌋ ≤ G.indepNum`, because the `⌊(n + 1) / 3⌋` odd multiples of `3` in
`{1, 3, ..., 2n - 1}` must be assigned to pairwise non-adjacent vertices. -/
theorem le_indepNum_of_isOddPrime [Fintype V] {G : SimpleGraph V} (hG : G.IsOddPrime) :
    (Fintype.card V + 1) / 3 ≤ G.indepNum := by
  classical
  rcases isOddPrime_iff.mp hG with ⟨ℓ, hℓ⟩
  rcases isOddPrimeLabeling_iff.mp hℓ with ⟨hinj, _, hcop⟩
  let S : Finset ℕ := (Finset.range ((Fintype.card V + 1) / 3)).image (fun i ↦ 6 * i + 3)
  let I : Finset V := Finset.univ.filter (fun v ↦ ℓ v ∈ S)
  have hS_sub : S ⊆ oddLabelSet (Fintype.card V) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    exact mem_oddLabelSet_iff.mpr ⟨⟨3 * i + 1, by ring⟩, by omega⟩
  have himage : I.image ℓ = S := by
    ext m
    constructor
    · intro hm
      rcases Finset.mem_image.mp hm with ⟨v, hv, rfl⟩
      exact (Finset.mem_filter.mp hv).2
    · intro hm
      have hmem : m ∈ (oddLabelSet (Fintype.card V) : Set ℕ) :=
        Finset.mem_coe.mpr (hS_sub hm)
      rcases hℓ.bijOn.2.2 hmem with ⟨v, _, rfl⟩
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hm⟩, rfl⟩
  have hcard : I.card = (Fintype.card V + 1) / 3 := by
    have h1 : (I.image ℓ).card = I.card := Finset.card_image_of_injective I hinj
    rw [← h1, himage, card_oddMultiplesOfThree]
  have hindep : G.IsIndepSet (I : Set V) := by
    rw [isIndepSet_iff]
    intro u hu v hv _ hadj
    have huS : ℓ u ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    have hvS : ℓ v ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    rcases Finset.mem_image.mp huS with ⟨i, _, hi⟩
    rcases Finset.mem_image.mp hvS with ⟨j, _, hj⟩
    have h3u : 3 ∣ ℓ u := ⟨2 * i + 1, by omega⟩
    have h3v : 3 ∣ ℓ v := ⟨2 * j + 1, by omega⟩
    have h3dvd : 3 ∣ Nat.gcd (ℓ u) (ℓ v) := Nat.dvd_gcd h3u h3v
    rw [(hcop hadj).gcd_eq_one] at h3dvd
    omega
  simpa [hcard] using hindep.card_le_indepNum

/-- Contrapositive of `le_indepNum_of_isOddPrime`: if `G.indepNum < (|V| + 1) / 3`, then `G` is
not odd prime. -/
theorem not_isOddPrime_of_indepNum_lt [Fintype V] {G : SimpleGraph V}
    (h : G.indepNum < (Fintype.card V + 1) / 3) : ¬ G.IsOddPrime :=
  fun hG ↦ not_le_of_gt h (le_indepNum_of_isOddPrime hG)

/-- Positive concrete witness: the complete graph $K_4$ is odd prime (with labels
`1, 3, 5, 7`). -/
theorem isOddPrime_top_fin_four : (⊤ : SimpleGraph (Fin 4)).IsOddPrime := by
  refine isOddPrime_iff.mpr ⟨fun i ↦ 2 * (i : ℕ) + 1, isOddPrimeLabeling_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro i j h
    dsimp only at h
    exact Fin.ext (by omega)
  · intro i
    refine mem_oddLabelSet_iff.mpr ⟨⟨(i : ℕ), rfl⟩, ?_⟩
    rw [Fintype.card_fin]
    omega
  · intro i j hij
    have hne : i ≠ j := hij
    fin_cases i <;> fin_cases j <;> simp_all [Nat.Coprime]

/-- Negative concrete witness: the complete graph $K_5$ is not odd prime, since its independence
number is `1 < (5 + 1) / 3 = 2`. -/
theorem not_isOddPrime_top_fin_five : ¬ (⊤ : SimpleGraph (Fin 5)).IsOddPrime := by
  apply not_isOddPrime_of_indepNum_lt
  have hindep : (⊤ : SimpleGraph (Fin 5)).indepNum = 1 := by
    rw [← cliqueNum_compl, compl_top]
    exact cliqueNum_bot (Fin 5)
  rw [hindep, Fintype.card_fin]
  decide

end Preliminaries

/-! ### 2. Arithmetic GCD Observations and Odd-Index Construction Helper (Observation 3) -/

section ArithmeticObservations

/-- For every odd integer `a` and natural number `k`, `Int.gcd a (a + 2 ^ k) = 1`. -/
theorem int_gcd_add_two_pow_of_odd {a : ℤ} {k : ℕ} (ha : Odd a) :
    Int.gcd a (a + (2 : ℤ) ^ k) = 1 := by
  have hdvd : Int.gcd a (a + (2 : ℤ) ^ k) ∣ 2 ^ k := by
    have h1 : (Int.gcd a (a + (2 : ℤ) ^ k) : ℤ) ∣ a := Int.gcd_dvd_left a _
    have h2 : (Int.gcd a (a + (2 : ℤ) ^ k) : ℤ) ∣ a + (2 : ℤ) ^ k := Int.gcd_dvd_right a _
    have hsub : (Int.gcd a (a + (2 : ℤ) ^ k) : ℤ) ∣ (2 : ℤ) ^ k := by
      have := dvd_sub h2 h1
      simpa using this
    exact Int.natCast_dvd_natCast.mp (by simpa using hsub)
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨j, _, hj⟩
  rcases j with _ | j
  · simpa using hj
  · exfalso
    have h2dvd : (2 : ℤ) ∣ (Int.gcd a (a + (2 : ℤ) ^ k) : ℤ) := by
      rw [hj]
      exact Int.natCast_dvd_natCast.mpr (dvd_pow_self 2 (Nat.succ_ne_zero j))
    have h2a : (2 : ℤ) ∣ a := dvd_trans h2dvd (Int.gcd_dvd_left a _)
    rcases ha with ⟨m, rfl⟩
    rcases h2a with ⟨q, hq⟩
    omega

/-- For all integers `a` and `b`, `Int.gcd a b = Int.gcd a (a - b)`. -/
theorem int_gcd_sub_left (a b : ℤ) : Int.gcd a b = Int.gcd a (a - b) := by
  apply Nat.dvd_antisymm
  · exact Int.dvd_gcd (Int.gcd_dvd_left a b)
      (dvd_sub (Int.gcd_dvd_left a b) (Int.gcd_dvd_right a b))
  · refine Int.dvd_gcd (Int.gcd_dvd_left a (a - b)) ?_
    have h := dvd_sub (Int.gcd_dvd_left a (a - b)) (Int.gcd_dvd_right a (a - b))
    simpa using h

/-- For all integers `a`, `b`, and `t`, `Int.gcd a b = Int.gcd (a + t * b) b`. -/
theorem int_gcd_add_mul_right (a b t : ℤ) : Int.gcd a b = Int.gcd (a + t * b) b := by
  apply Nat.dvd_antisymm
  · exact Int.dvd_gcd
      (dvd_add (Int.gcd_dvd_left a b) (dvd_mul_of_dvd_right (Int.gcd_dvd_right a b) t))
      (Int.gcd_dvd_right a b)
  · refine Int.dvd_gcd ?_ (Int.gcd_dvd_right (a + t * b) b)
    have h := dvd_sub (Int.gcd_dvd_left (a + t * b) b)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right (a + t * b) b) t)
    simpa using h

/-- For every odd natural number `a` and every `k : ℕ`, `a` and `a + 2 ^ k` are coprime. -/
theorem nat_coprime_add_two_pow_of_odd {a k : ℕ} (ha : Odd a) :
    Nat.Coprime a (a + 2 ^ k) := by
  have haZ : Odd (a : ℤ) := by
    rcases ha with ⟨m, rfl⟩
    exact ⟨m, by push_cast; ring⟩
  have h := int_gcd_add_two_pow_of_odd (k := k) haZ
  rw [Nat.Coprime, ← Int.gcd_natCast_natCast]
  simpa using h

/-- If `a` is odd, `a ≤ b`, and `b - a = 2 ^ k`, then `a` and `b` are coprime. -/
theorem nat_coprime_of_odd_of_sub_eq_two_pow {a b k : ℕ} (ha : Odd a) (hab : a ≤ b)
    (hsub : b - a = 2 ^ k) : Nat.Coprime a b := by
  have hb : b = a + 2 ^ k := by omega
  rw [hb]
  exact nat_coprime_add_two_pow_of_odd ha

/-- Two natural numbers at distance `2 ^ k` (`1 ≤ k`) with one odd are coprime. -/
theorem nat_coprime_of_odd_of_dist_eq_two_pow {a b k : ℕ} (hk : 1 ≤ k) (ha : Odd a)
    (hdist : a + 2 ^ k = b ∨ b + 2 ^ k = a) : Nat.Coprime a b := by
  rcases hdist with rfl | rfl
  · exact nat_coprime_add_two_pow_of_odd ha
  · have heven : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    rcases heven with ⟨r, hr⟩
    rcases ha with ⟨m, hm⟩
    have hb : Odd b := ⟨m - r, by omega⟩
    exact (nat_coprime_add_two_pow_of_odd (k := k) hb).symm

/-- Two natural numbers at distance `2` with one odd are coprime. -/
theorem nat_coprime_of_odd_of_dist_eq_two {a b : ℕ} (ha : Odd a)
    (hdist : a + 2 = b ∨ b + 2 = a) : Nat.Coprime a b :=
  nat_coprime_of_odd_of_dist_eq_two_pow (k := 1) (by omega) ha hdist

/-- Two natural numbers at distance `4` with one odd are coprime. -/
theorem nat_coprime_of_odd_of_dist_eq_four {a b : ℕ} (ha : Odd a)
    (hdist : a + 4 = b ∨ b + 4 = a) : Nat.Coprime a b :=
  nat_coprime_of_odd_of_dist_eq_two_pow (k := 2) (by omega) ha hdist

/-- Two natural numbers at distance `8` with one odd are coprime. -/
theorem nat_coprime_of_odd_of_dist_eq_eight {a b : ℕ} (ha : Odd a)
    (hdist : a + 8 = b ∨ b + 8 = a) : Nat.Coprime a b :=
  nat_coprime_of_odd_of_dist_eq_two_pow (k := 3) (by omega) ha hdist

/-- Two natural numbers at distance `16` with one odd are coprime. -/
theorem nat_coprime_of_odd_of_dist_eq_sixteen {a b : ℕ} (ha : Odd a)
    (hdist : a + 16 = b ∨ b + 16 = a) : Nat.Coprime a b :=
  nat_coprime_of_odd_of_dist_eq_two_pow (k := 4) (by omega) ha hdist

/-- Constructing an odd prime labeling of `G` from an injective index map `f : V → ℕ` bounded
strictly by `Fintype.card V` whose induced odd labels `2 * f u + 1` and `2 * f v + 1` are
coprime on every edge of `G`. -/
theorem isOddPrime_of_index {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : V → ℕ) (hinj : Function.Injective f) (hlt : ∀ v, f v < Fintype.card V)
    (hcop : ∀ ⦃u v⦄, G.Adj u v → Nat.Coprime (2 * f u + 1) (2 * f v + 1)) :
    G.IsOddPrime := by
  refine isOddPrime_iff.mpr ⟨fun v ↦ 2 * f v + 1, isOddPrimeLabeling_iff.mpr ⟨?_, ?_, hcop⟩⟩
  · intro u v h
    dsimp only at h
    exact hinj (by omega)
  · exact fun v ↦ mem_oddLabelSet_iff.mpr ⟨⟨f v, rfl⟩, by have := hlt v; omega⟩

end ArithmeticObservations

end Papers.arxiv_2208_08488
