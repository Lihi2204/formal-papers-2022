module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchai Tapanyo, Tanyaton Tongpikul,
   Suphansa Kaewpradit, "gcd-Pairs in $\mathbb{Z}_{n}$ and their graph representations",
   arXiv:2206.01847, https://arxiv.org/abs/2206.01847. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.NumberTheory.PrimeCounting
public import Papers.arxiv_2206_01847.GraphCliques

/-!
# Chromatic Numbers of $G_n$ (Section 4, Part 2)

Formalizes Corollary 4.8(1)–(4) of Tapanyo, Tongpikul, and Kaewpradit (`arXiv:2206.01847`) under
standard Lean axioms, together with the counterexample at $pq = 10$ and sharp repair for
Corollary 4.8(2).

## Main declarations

* `chromaticNumber_gcdGraph_two` through `chromaticNumber_gcdGraph_seven`: exact chromatic
  numbers for $2 \le n \le 7$ (Corollary 4.8(1)).
* `chromaticNumber_gcdGraph_ten`, `gcdGraph_ten_chromaticNumber_counterexample`,
  `not_corollary_4_8_2_chromaticNumber_formula`, `le_chromaticNumber_gcdGraph_prime_mul_prime`:
  counterexample $\chi(G_{10}) = 6 < 7$, universal Case-1 refutation, and sharp repaired lower
  bound $\chi(G_{pq}) \ge m + 4$ for primes $p < q$ (Corollary 4.8(2)).
* `le_chromaticNumber_gcdGraph_prime_pow`, `le_chromaticNumber_gcdGraph_prime_pow_all`: lower
  bound $\chi(G_{p^k}) \ge m + k$ for all prime powers $p^k$ with $k \ge 1$ (Corollary 4.8(3)).
* `le_chromaticNumber_gcdGraph`, `le_chromaticNumber_gcdGraph_primeCounting'`: lower bound
  $\chi(G_n) \ge \pi'(n) + 1$ for all $n \ge 1$ (Corollary 4.8(4)).
-/

public section

namespace Papers.arxiv_2206_01847

open SimpleGraph

private lemma chromaticNumber_gcdGraph_eq_of_coloring {n k : ℕ} [NeZero n]
    (s : Finset (ZMod n)) (hclq : (gcdGraph n).IsClique s) (hcard : s.card = k)
    (c : (gcdGraph n).Coloring (Fin k)) :
    (gcdGraph n).chromaticNumber = k := by
  apply le_antisymm
  · simpa using c.colorable.chromaticNumber_le
  · have hle : k ≤ (gcdGraph n).cliqueNum := hcard ▸ hclq.card_le_cliqueNum
    exact le_trans (Nat.cast_le.mpr hle) SimpleGraph.cliqueNum_le_chromaticNumber

/-- $\chi(G_2) = 2$ (Corollary 4.8(1)). -/
theorem chromaticNumber_gcdGraph_two :
    (gcdGraph 2).chromaticNumber = 2 := by
  refine chromaticNumber_gcdGraph_eq_of_coloring {0, 1} (by decide) (by decide) ?_
  exact SimpleGraph.Coloring.mk (fun x ↦ ⟨x.val, ZMod.val_lt x⟩) (by decide)

/-- $\chi(G_3) = 2$ (Corollary 4.8(1)). -/
theorem chromaticNumber_gcdGraph_three :
    (gcdGraph 3).chromaticNumber = 2 := by
  refine chromaticNumber_gcdGraph_eq_of_coloring {0, 1} (by decide) (by decide) ?_
  exact SimpleGraph.Coloring.mk (fun x ↦ if x = 1 then 1 else 0) (by decide)

/-- $\chi(G_4) = 3$, realized by the $3$-coloring with color classes $\{0, 3\}$, $\{1\}$,
and $\{2\}$ (Corollary 4.8(1)). -/
theorem chromaticNumber_gcdGraph_four :
    (gcdGraph 4).chromaticNumber = 3 := by
  refine chromaticNumber_gcdGraph_eq_of_coloring {1, 2, 3} (by decide) (by decide) ?_
  exact SimpleGraph.Coloring.mk
    (fun x ↦ if x = 1 then 1 else if x = 2 then 2 else 0) (by decide)

/-- $\chi(G_5) = 3$, realized by the $3$-coloring with color classes $\{1\}$, $\{2, 4\}$,
and $\{0, 3\}$ (Corollary 4.8(1)). -/
theorem chromaticNumber_gcdGraph_five :
    (gcdGraph 5).chromaticNumber = 3 := by
  refine chromaticNumber_gcdGraph_eq_of_coloring {1, 2, 3} (by decide) (by decide) ?_
  exact SimpleGraph.Coloring.mk
    (fun x ↦ if x = 1 then 0 else if x = 2 ∨ x = 4 then 1 else 2) (by decide)

/-- $\chi(G_6) = 5$ (Corollary 4.8(1)). -/
theorem chromaticNumber_gcdGraph_six :
    (gcdGraph 6).chromaticNumber = 5 := by
  refine chromaticNumber_gcdGraph_eq_of_coloring {1, 2, 3, 4, 5} (by decide) (by decide) ?_
  exact SimpleGraph.Coloring.mk
    (fun x ↦ if x = 1 then 0 else if x = 2 then 1 else if x = 3 then 2
      else if x = 4 then 3 else 4) (by decide)

/-- $\chi(G_7) = 4$ (Corollary 4.8(1)). -/
theorem chromaticNumber_gcdGraph_seven :
    (gcdGraph 7).chromaticNumber = 4 := by
  refine chromaticNumber_gcdGraph_eq_of_coloring {1, 2, 3, 5} (by decide) (by decide) ?_
  exact SimpleGraph.Coloring.mk
    (fun x ↦ if x = 1 then 0 else if x = 2 ∨ x = 4 ∨ x = 6 then 1
      else if x = 3 then 2 else 3) (by decide)

/-- $\chi(G_{10}) = 6$, realized by the $6$-coloring with color classes $\{1\}$, $\{2\}$,
$\{5\}$, $\{0, 3, 6, 9\}$, $\{4, 8\}$, and $\{7\}$. -/
theorem chromaticNumber_gcdGraph_ten :
    (gcdGraph 10).chromaticNumber = 6 := by
  refine chromaticNumber_gcdGraph_eq_of_coloring {1, 2, 3, 4, 5, 7} (by decide) (by decide) ?_
  exact SimpleGraph.Coloring.mk
    (fun x ↦ if x = 1 then 0 else if x = 2 then 1 else if x = 5 then 2
      else if x = 4 ∨ x = 8 then 3 else if x = 7 then 4 else 5) (by decide)

/-- Counterexample at $p = 2, q = 5$ ($pq = 10$) to the bound $\chi(G_{pq}) \ge m + k + 2$
in Corollary 4.8(2): here $m = 2$ and $k = 3$ give $m + k + 2 = 7$, whereas $\chi(G_{10}) = 6$. -/
theorem gcdGraph_ten_chromaticNumber_counterexample :
    (oddPrimesBelowExcluding (2 * 5) 2 5).card = 2 ∧
      (gcdGraph (2 * 5)).chromaticNumber = 6 ∧
      (gcdGraph (2 * 5)).chromaticNumber <
        ((oddPrimesBelowExcluding (2 * 5) 2 5).card + 3 + 2 : ℕ) ∧
      ¬ (((oddPrimesBelowExcluding (2 * 5) 2 5).card + 3 + 2 : ℕ) : ℕ∞) ≤
        (gcdGraph (2 * 5)).chromaticNumber := by
  have hm : (oddPrimesBelowExcluding (2 * 5) 2 5).card = 2 := by decide
  have hcn : (gcdGraph (2 * 5)).chromaticNumber = 6 := chromaticNumber_gcdGraph_ten
  refine ⟨hm, hcn, ?_, ?_⟩
  · rw [hcn, hm]
    decide
  · rw [hcn, hm]
    decide

/-- Universal refutation of the lower bound $\chi(G_{pq}) \ge m + k + 2$ in Corollary 4.8(2)
(`main.tex:713`), witnessed at $p = 2, q = 5$ ($m = 2$, $k = 3$). -/
theorem not_corollary_4_8_2_chromaticNumber_formula :
    ¬ ∀ p q m k : ℕ, p.Prime → q.Prime → p < q →
      m = (oddPrimesBelowExcluding (p * q) p q).card →
      1 ≤ k → p ^ k < p * q → ¬ p ^ (k + 1) < p * q →
      ((m + k + 2 : ℕ) : ℕ∞) ≤ (gcdGraph (p * q)).chromaticNumber := by
  intro hall
  obtain ⟨_, hk3, hk4, _, _, _⟩ := gcdGraph_ten_maximalClique_counterexample
  obtain ⟨_, _, _, hnot⟩ := gcdGraph_ten_chromaticNumber_counterexample
  exact hnot (hall 2 5 ((oddPrimesBelowExcluding (2 * 5) 2 5).card) 3
    Nat.prime_two (by decide) (by decide) rfl (by decide) hk3 hk4)

/-- Repaired Corollary 4.8(2): for any primes $p < q$, $\chi(G_{pq}) \ge m + 4$, where
$m = |P_{pq}|$. -/
theorem le_chromaticNumber_gcdGraph_prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) :
    (((oddPrimesBelowExcluding (p * q) p q).card + 4 : ℕ) : ℕ∞) ≤
      (gcdGraph (p * q)).chromaticNumber :=
  le_trans (Nat.cast_le.mpr (le_cliqueNum_gcdGraph_prime_mul_prime hp hq hpq))
    SimpleGraph.cliqueNum_le_chromaticNumber

/-- Corollary 4.8(3): for a prime $p$ and $k \ge 1$ with $p^k \ge 3$, $\chi(G_{p^k}) \ge m + k$,
where $m = |\{r < p^k \mid r \text{ prime}, r \neq p\}|$. -/
theorem le_chromaticNumber_gcdGraph_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hpk3 : 3 ≤ p ^ k) :
    (((primesBelowExcluding (p ^ k) p).card + k : ℕ) : ℕ∞) ≤
      (gcdGraph (p ^ k)).chromaticNumber :=
  le_trans (Nat.cast_le.mpr (le_cliqueNum_gcdGraph_prime_pow hp hk hpk3))
    SimpleGraph.cliqueNum_le_chromaticNumber

/-- Corollary 4.8(3) for all prime powers $p^k$ ($k \ge 1$, including $p = 2, k = 1$):
$\chi(G_{p^k}) \ge m + k$, where $m = |\{r < p^k \mid r \text{ prime}, r \neq p\}|$. -/
theorem le_chromaticNumber_gcdGraph_prime_pow_all {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (((primesBelowExcluding (p ^ k) p).card + k : ℕ) : ℕ∞) ≤
      (gcdGraph (p ^ k)).chromaticNumber := by
  by_cases h21 : p = 2 ∧ k = 1
  · obtain ⟨rfl, rfl⟩ := h21
    have hm : (primesBelowExcluding (2 ^ 1) 2).card = 0 := by decide
    rw [hm, pow_one, chromaticNumber_gcdGraph_two]
    decide
  · have hp2 := hp.two_le
    rcases eq_or_ne p 2 with rfl | hp_ne2
    · have hk2 : 2 ≤ k := by omega
      exact le_chromaticNumber_gcdGraph_prime_pow hp hk
        (le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk2))
    · have hp3 : 3 ≤ p := by omega
      exact le_chromaticNumber_gcdGraph_prime_pow hp hk
        (le_trans (by simpa using hp3) (Nat.pow_le_pow_right hp.pos hk))

/-- Corollary 4.8(4): for every $n \ge 1$, $\chi(G_n) \ge m + 1$, where
$m = |\{r < n \mid r \text{ prime}\}|$. -/
theorem le_chromaticNumber_gcdGraph (n : ℕ) [NeZero n] :
    ((n.primesBelow.card + 1 : ℕ) : ℕ∞) ≤ (gcdGraph n).chromaticNumber :=
  le_trans (Nat.cast_le.mpr (le_cliqueNum_gcdGraph n)) SimpleGraph.cliqueNum_le_chromaticNumber

/-- Chromatic lower bound $\chi(G_n) \ge \pi'(n) + 1$ using `Nat.primeCounting'`. -/
theorem le_chromaticNumber_gcdGraph_primeCounting' (n : ℕ) [NeZero n] :
    ((Nat.primeCounting' n + 1 : ℕ) : ℕ∞) ≤ (gcdGraph n).chromaticNumber := by
  rw [← Nat.primesBelow_card_eq_primeCounting']
  exact le_chromaticNumber_gcdGraph n

end Papers.arxiv_2206_01847
