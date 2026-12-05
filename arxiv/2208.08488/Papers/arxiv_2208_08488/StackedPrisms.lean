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

public import PaperLib.Combinatorics.Grid.RectGrid
public import Papers.arxiv_2208_08488.Defs

import Mathlib.Tactic.Ring

/-!
# Odd Prime Labelings of Stacked Prisms and Grid Graphs

This module formalizes the second part of Section 3 (*Combinations of Cycles*, ) of
Holly Carter and N. Bradley Fox, *Odd Prime Graph Labelings* (`arXiv:2208.08488v1`), proving that
triangular, pentagonal, hexagonal, and $2^m$-gonal stacked prism graphs
$Y_{k, n} = C_k \mathbin{\square} P_n$ admit odd prime labelings, bridging the canonical open
conjecture `SimpleGraph.StackedPrismOddPrimeConjecture`, and deducing odd primality for the
corresponding rectangular grid graphs $P_m \mathbin{\square} P_n$.

## Main declarations

* `Papers.arxiv_2208_08488.stackedPrismGraph`,
  `Papers.arxiv_2208_08488.stackedPrismGraph_def`,
  `Papers.arxiv_2208_08488.stackedPrismGraph_adj`:
  the $k$-polygonal stacked prism graph $Y_{k, n} = C_k \mathbin{\square} P_n$ on `Fin k × Fin n`.
* `Papers.arxiv_2208_08488.isOddPrime_stackedPrismGraph_three`:
  every triangular stacked prism $Y_{3, n}$ ($n \ge 1$) is odd prime.
* `Papers.arxiv_2208_08488.isOddPrime_stackedPrismGraph_five`:
  every pentagonal stacked prism $Y_{5, n}$ ($n \ge 1$) is odd prime.
* `Papers.arxiv_2208_08488.isOddPrime_stackedPrismGraph_six`:
  every hexagonal stacked prism $Y_{6, n}$ ($n \ge 1$) is odd prime.
* `Papers.arxiv_2208_08488.isOddPrime_stackedPrismGraph_two_pow`:
  every $2^m$-sided stacked prism $Y_{2^m, n}$ ($m \ge 2$, $n \ge 1$) is odd prime.
* `Papers.arxiv_2208_08488.stackedPrismOddPrimeConjecture_iff`:
  equivalence bridging `SimpleGraph.StackedPrismOddPrimeConjecture` with
  `∀ k n, 3 ≤ k → 1 ≤ n → (stackedPrismGraph k n).IsOddPrime`.
* `Papers.arxiv_2208_08488.isOddPrime_gridGraph`,
  `Papers.arxiv_2208_08488.isOddPrime_rectGridGraph`:
  grid graphs $P_m \mathbin{\square} P_n$ and `Combinatorics.Grid.rectGridGraph m n` are odd prime
  whenever $m \in \{3, 5, 6\} \cup \{2^k \mid k \ge 2\}$ and for every $n \in \mathbb{N}$.

## Source correspondence

* Section 3 (Stacked prism definition $Y_{k, n} = C_k \mathbin{\square} P_n$):
  `stackedPrismGraph`, `stackedPrismGraph_def`, `stackedPrismGraph_adj`.
* Section 3, : `isOddPrime_stackedPrismGraph_three`.
* Section 3, : `isOddPrime_stackedPrismGraph_five`.
* Section 3 (Hexagonal stacked prisms $Y_{6, n}$): `isOddPrime_stackedPrismGraph_six`.
* Section 3 ($2^m$-sided stacked prisms $Y_{2^m, n}$): `isOddPrime_stackedPrismGraph_two_pow`.
* Section 3 (Stacked prism conjecture): `stackedPrismOddPrimeConjecture_iff` (bridging
  `SimpleGraph.StackedPrismOddPrimeConjecture`).
* Section 3 (Grid graph corollary): `isOddPrime_gridGraph`, `isOddPrime_rectGridGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_08488

open SimpleGraph

/-! ### 1. Stacked Prism Graphs $Y_{k, n} = C_k \mathbin{\square} P_n$ -/

section StackedPrismDef

/-- The $k$-polygonal stacked prism graph $Y_{k, n}$, defined as the Cartesian box product
`SimpleGraph.cycleGraph k □ SimpleGraph.pathGraph n` on `Fin k × Fin n`. -/
def stackedPrismGraph (k n : ℕ) : SimpleGraph (Fin k × Fin n) :=
  cycleGraph k □ pathGraph n

/-- Definitional unfolding of `stackedPrismGraph`. -/
theorem stackedPrismGraph_def (k n : ℕ) :
    stackedPrismGraph k n = cycleGraph k □ pathGraph n := by rfl

/-- Adjacency characterization of `stackedPrismGraph`. -/
@[simp, grind =]
theorem stackedPrismGraph_adj {k n : ℕ} {u v : Fin k × Fin n} :
    (stackedPrismGraph k n).Adj u v ↔
      (cycleGraph k).Adj u.1 v.1 ∧ u.2 = v.2 ∨ (pathGraph n).Adj u.2 v.2 ∧ u.1 = v.1 := by rfl

/-- Decidability of adjacency in `stackedPrismGraph`. -/
instance instDecidableRelStackedPrismGraphAdj (k n : ℕ) :
    DecidableRel (stackedPrismGraph k n).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((cycleGraph k).Adj u.1 v.1 ∧ u.2 = v.2 ∨ (pathGraph n).Adj u.2 v.2 ∧ u.1 = v.1))

end StackedPrismDef

/-! ### 2. Periodic-Layer Labeling Engine for Small Polygonal Stacked Prisms -/

section PeriodicStackedPrisms

private lemma nat_coprime_of_odd_of_natAbs_sub_eq_two_pow {a b s : ℕ} (ha : Odd a)
    (hs : 1 ≤ s) (habs : Int.natAbs ((a : ℤ) - (b : ℤ)) = 2 ^ s) :
    Nat.Coprime a b := by
  refine nat_coprime_of_odd_of_dist_eq_two_pow hs ha ?_
  omega

private lemma isOddPrime_stackedPrismGraph_of_periodicTable {k P n : ℕ}
    (hP : 1 ≤ P) (hn : 1 ≤ n)
    (tbl : Fin P → Fin k → ℕ)
    (hodd : ∀ (b : Fin P) (j : Fin k), tbl b j % 2 = 1)
    (hlo : ∀ (b : Fin P) (j : Fin k), 2 * k * (b : ℕ) + 1 ≤ tbl b j)
    (hhi : ∀ (b : Fin P) (j : Fin k), tbl b j < 2 * k * ((b : ℕ) + 1))
    (hinj : ∀ (b : Fin P) (j₁ j₂ : Fin k), tbl b j₁ = tbl b j₂ → j₁ = j₂)
    (hcycle : ∀ (b : Fin P) (j₁ j₂ : Fin k), (cycleGraph k).Adj j₁ j₂ →
      ∃ s : Fin 5, 1 ≤ (s : ℕ) ∧ Int.natAbs ((tbl b j₁ : ℤ) - (tbl b j₂ : ℤ)) = 2 ^ (s : ℕ))
    (hstep : ∀ (b b' : Fin P) (j : Fin k), (b : ℕ) + 1 = (b' : ℕ) →
      ∃ s : Fin 5, 1 ≤ (s : ℕ) ∧ Int.natAbs ((tbl b j : ℤ) - (tbl b' j : ℤ)) = 2 ^ (s : ℕ))
    (hwrap : ∀ (b_last b_zero : Fin P) (j : Fin k),
      (b_last : ℕ) + 1 = P → (b_zero : ℕ) = 0 →
      ∃ s : Fin 5, 1 ≤ (s : ℕ) ∧
        Int.natAbs ((tbl b_last j : ℤ) - ((tbl b_zero j + 2 * P * k : ℕ) : ℤ)) = 2 ^ (s : ℕ)) :
    (stackedPrismGraph k n).IsOddPrime := by
  let ℓ : Fin k × Fin n → ℕ :=
    fun v ↦ tbl ⟨(v.2 : ℕ) % P, Nat.mod_lt _ hP⟩ v.1 + 2 * P * k * ((v.2 : ℕ) / P)
  have hbounds : ∀ v : Fin k × Fin n,
      2 * k * (v.2 : ℕ) + 1 ≤ ℓ v ∧ ℓ v < 2 * k * ((v.2 : ℕ) + 1) := by
    intro v
    set a := (v.2 : ℕ) / P
    set b : Fin P := ⟨(v.2 : ℕ) % P, Nat.mod_lt _ hP⟩
    have hdiv : P * a + (b : ℕ) = (v.2 : ℕ) := Nat.div_add_mod (v.2 : ℕ) P
    have h1 := hlo b v.1
    have h2 := hhi b v.1
    dsimp only [ℓ]
    refine ⟨?_, ?_⟩
    · calc 2 * k * (v.2 : ℕ) + 1
          = 2 * k * (P * a + (b : ℕ)) + 1 := by rw [hdiv]
        _ = (2 * k * (b : ℕ) + 1) + 2 * P * k * a := by ring
        _ ≤ tbl b v.1 + 2 * P * k * a := Nat.add_le_add_right h1 _
    · calc tbl b v.1 + 2 * P * k * a
          < 2 * k * ((b : ℕ) + 1) + 2 * P * k * a := Nat.add_lt_add_right h2 _
        _ = 2 * k * (P * a + (b : ℕ) + 1) := by ring
        _ = 2 * k * ((v.2 : ℕ) + 1) := by rw [hdiv]
  have hℓ_odd : ∀ v, Odd (ℓ v) := by
    intro v
    have hm := hodd ⟨(v.2 : ℕ) % P, Nat.mod_lt _ hP⟩ v.1
    have hmul : 2 * (P * k * ((v.2 : ℕ) / P)) = 2 * P * k * ((v.2 : ℕ) / P) := by ring
    refine ⟨tbl ⟨(v.2 : ℕ) % P, Nat.mod_lt _ hP⟩ v.1 / 2 + P * k * ((v.2 : ℕ) / P), ?_⟩
    dsimp only [ℓ]
    omega
  have hinter : ∀ (j : Fin k) (i₁ i₂ : Fin n), (i₁ : ℕ) + 1 = (i₂ : ℕ) →
      Nat.Coprime (ℓ (j, i₁)) (ℓ (j, i₂)) := by
    intro j i₁ i₂ hi
    set i := (i₁ : ℕ)
    set a := i / P
    set r := i % P
    have hr : r < P := Nat.mod_lt i hP
    have hdiv : P * a + r = i := Nat.div_add_mod i P
    have ha_eq : (i₁ : ℕ) / P = a := rfl
    have hr_eq : (⟨(i₁ : ℕ) % P, Nat.mod_lt _ hP⟩ : Fin P) = ⟨r, hr⟩ := rfl
    by_cases hr1 : r + 1 < P
    · have hi2 : (i₂ : ℕ) = (r + 1) + a * P := by
        calc (i₂ : ℕ) = i + 1 := hi.symm
          _ = P * a + r + 1 := by rw [hdiv]
          _ = (r + 1) + a * P := by ring
      have hdiv2 : (i₂ : ℕ) / P = a := by
        rw [hi2, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hr1, zero_add]
      have hmod2 : (i₂ : ℕ) % P = r + 1 := by
        rw [hi2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr1]
      obtain ⟨s, hs, habs⟩ := hstep ⟨r, hr⟩ ⟨(i₂ : ℕ) % P, Nat.mod_lt _ hP⟩ j hmod2.symm
      refine nat_coprime_of_odd_of_natAbs_sub_eq_two_pow (hℓ_odd (j, i₁)) hs ?_
      have hsub : (ℓ (j, i₁) : ℤ) - (ℓ (j, i₂) : ℤ) =
          (tbl ⟨r, hr⟩ j : ℤ) - (tbl ⟨(i₂ : ℕ) % P, Nat.mod_lt _ hP⟩ j : ℤ) := by
        dsimp only [ℓ]
        rw [ha_eq, hr_eq, hdiv2]
        push_cast
        ring
      rw [hsub]
      exact habs
    · have hrP : r + 1 = P := by omega
      have hi2 : (i₂ : ℕ) = P * (a + 1) := by
        calc (i₂ : ℕ) = i + 1 := hi.symm
          _ = P * a + (r + 1) := by omega
          _ = P * (a + 1) := by rw [hrP]; ring
      have hdiv2 : (i₂ : ℕ) / P = a + 1 := by rw [hi2, Nat.mul_div_right _ hP]
      have hmod2 : (i₂ : ℕ) % P = 0 := by rw [hi2, Nat.mul_mod_right]
      obtain ⟨s, hs, habs⟩ :=
        hwrap ⟨r, hr⟩ ⟨(i₂ : ℕ) % P, Nat.mod_lt _ hP⟩ j hrP hmod2
      refine nat_coprime_of_odd_of_natAbs_sub_eq_two_pow (hℓ_odd (j, i₁)) hs ?_
      have hsub : (ℓ (j, i₁) : ℤ) - (ℓ (j, i₂) : ℤ) =
          (tbl ⟨r, hr⟩ j : ℤ) -
            ((tbl ⟨(i₂ : ℕ) % P, Nat.mod_lt _ hP⟩ j + 2 * P * k : ℕ) : ℤ) := by
        dsimp only [ℓ]
        rw [ha_eq, hr_eq, hdiv2]
        push_cast
        ring
      rw [hsub]
      exact habs
  refine isOddPrime_iff.mpr ⟨ℓ, isOddPrimeLabeling_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro u v heq
    have hu := hbounds u
    have hv := hbounds v
    have hlayer : (u.2 : ℕ) = (v.2 : ℕ) := by
      rcases lt_trichotomy (u.2 : ℕ) (v.2 : ℕ) with hlt | hsame | hgt
      · have hle : (u.2 : ℕ) + 1 ≤ (v.2 : ℕ) := hlt
        have hm := Nat.mul_le_mul_left (2 * k) hle
        omega
      · exact hsame
      · have hle : (v.2 : ℕ) + 1 ≤ (u.2 : ℕ) := hgt
        have hm := Nat.mul_le_mul_left (2 * k) hle
        omega
    have hu2 : u.2 = v.2 := Fin.ext hlayer
    rcases u with ⟨j₁, i₁⟩
    rcases v with ⟨j₂, i₂⟩
    dsimp only at hu2
    subst hu2
    dsimp only [ℓ] at heq
    have htbl : tbl ⟨(i₁ : ℕ) % P, Nat.mod_lt _ hP⟩ j₁ =
        tbl ⟨(i₁ : ℕ) % P, Nat.mod_lt _ hP⟩ j₂ := by omega
    exact Prod.ext (hinj _ j₁ j₂ htbl) rfl
  · intro v
    refine mem_oddLabelSet_iff.mpr ⟨hℓ_odd v, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_fin]
    have hv := (hbounds v).2
    have hle : (v.2 : ℕ) + 1 ≤ (n - 1) + 1 := by have := v.2.isLt; omega
    have hm : 2 * k * ((v.2 : ℕ) + 1) ≤ 2 * (k * n) := calc
      2 * k * ((v.2 : ℕ) + 1) ≤ 2 * k * ((n - 1) + 1) := Nat.mul_le_mul_left (2 * k) hle
      _ = 2 * k * n := by rw [Nat.sub_add_cancel hn]
      _ = 2 * (k * n) := by ring
    exact lt_of_lt_of_le hv hm
  · intro u v hadj
    rcases stackedPrismGraph_adj.mp hadj with ⟨hcyc, h2⟩ | ⟨hpath, h1⟩
    · rcases u with ⟨j₁, i₁⟩
      rcases v with ⟨j₂, i₂⟩
      dsimp only at hcyc h2
      subst h2
      obtain ⟨s, hs, habs⟩ := hcycle ⟨(i₁ : ℕ) % P, Nat.mod_lt _ hP⟩ j₁ j₂ hcyc
      refine nat_coprime_of_odd_of_natAbs_sub_eq_two_pow (hℓ_odd (j₁, i₁)) hs ?_
      have hsub : (ℓ (j₁, i₁) : ℤ) - (ℓ (j₂, i₁) : ℤ) =
          (tbl ⟨(i₁ : ℕ) % P, Nat.mod_lt _ hP⟩ j₁ : ℤ) -
            (tbl ⟨(i₁ : ℕ) % P, Nat.mod_lt _ hP⟩ j₂ : ℤ) := by
        dsimp only [ℓ]
        push_cast
        ring
      rw [hsub]
      exact habs
    · rcases u with ⟨j₁, i₁⟩
      rcases v with ⟨j₂, i₂⟩
      dsimp at hpath h1
      subst h1
      rcases pathGraph_adj.mp hpath with hstep1 | hstep2
      · exact hinter j₁ i₁ i₂ hstep1
      · exact (hinter j₁ i₂ i₁ hstep2).symm

/-- Base $3 \times 3$ periodic odd-label table for the triangular stacked prism $Y_{3, n}$. -/
private def triangularPrismTable (b j : Fin 3) : ℕ :=
  match b.val, j.val with
  | 0, 0 => 1 | 0, 1 => 3 | 0, _ => 5
  | 1, 0 => 9 | 1, 1 => 11 | 1, _ => 7
  | _, 0 => 17 | _, 1 => 13 | _, _ => 15

/-- Every triangular stacked prism $Y_{3, n}$ with $n \ge 1$ is odd prime. -/
theorem isOddPrime_stackedPrismGraph_three {n : ℕ} (hn : 1 ≤ n) :
    (stackedPrismGraph 3 n).IsOddPrime :=
  isOddPrime_stackedPrismGraph_of_periodicTable (by decide) hn triangularPrismTable
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Base $5 \times 5$ periodic odd-label table for the pentagonal stacked prism $Y_{5, n}$. -/
private def pentagonalPrismTable (b j : Fin 5) : ℕ :=
  match b.val, j.val with
  | 0, 0 => 1 | 0, 1 => 3 | 0, 2 => 7 | 0, 3 => 9 | 0, _ => 5
  | 1, 0 => 17 | 1, 1 => 19 | 1, 2 => 15 | 1, 3 => 11 | 1, _ => 13
  | 2, 0 => 25 | 2, 1 => 21 | 2, 2 => 23 | 2, 3 => 27 | 2, _ => 29
  | 3, 0 => 33 | 3, 1 => 37 | 3, 2 => 39 | 3, 3 => 35 | 3, _ => 31
  | _, 0 => 49 | _, 1 => 45 | _, 2 => 41 | _, 3 => 43 | _, _ => 47

/-- Every pentagonal stacked prism $Y_{5, n}$ with $n \ge 1$ is odd prime. -/
theorem isOddPrime_stackedPrismGraph_five {n : ℕ} (hn : 1 ≤ n) :
    (stackedPrismGraph 5 n).IsOddPrime :=
  isOddPrime_stackedPrismGraph_of_periodicTable (by decide) hn pentagonalPrismTable
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Base $3 \times 6$ periodic odd-label table for the hexagonal stacked prism $Y_{6, n}$. -/
private def hexagonalPrismTable (b : Fin 3) (j : Fin 6) : ℕ :=
  match b.val, j.val with
  | 0, 0 => 1 | 0, 1 => 9 | 0, 2 => 11 | 0, 3 => 3 | 0, 4 => 7 | 0, _ => 5
  | 1, 0 => 17 | 1, 1 => 13 | 1, 2 => 15 | 1, 3 => 19 | 1, 4 => 23 | 1, _ => 21
  | _, 0 => 33 | _, 1 => 29 | _, 2 => 31 | _, 3 => 35 | _, 4 => 27 | _, _ => 25

/-- Every hexagonal stacked prism $Y_{6, n}$ with $n \ge 1$ is odd prime. -/
theorem isOddPrime_stackedPrismGraph_six {n : ℕ} (hn : 1 ≤ n) :
    (stackedPrismGraph 6 n).IsOddPrime :=
  isOddPrime_stackedPrismGraph_of_periodicTable (by decide) hn hexagonalPrismTable
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end PeriodicStackedPrisms

/-! ### 3. $2^m$-Gonal Stacked Prisms and the Stacked Prism Conjecture -/

section TwoPowStackedPrisms

private def prismAltRank {k : ℕ} (u : Fin k) : ℕ :=
  if 2 * (u : ℕ) < k then 2 * (u : ℕ) else 2 * (k - 1 - (u : ℕ)) + 1

private lemma prismAltRank_lt {k : ℕ} (u : Fin k) : prismAltRank u < k := by
  dsimp [prismAltRank]
  have hu := u.isLt
  split_ifs <;> omega

private lemma prismAltRank_injective {k : ℕ} : Function.Injective (@prismAltRank k) := by
  intro u v h
  dsimp [prismAltRank] at h
  have hu := u.isLt
  have hv := v.isLt
  apply Fin.ext
  split_ifs at h <;> omega

private lemma prismAltRank_dist_of_sub_eq_one {k : ℕ} {u v : Fin k}
    (h : (u - v).val = 1) :
    prismAltRank u + 1 = prismAltRank v ∨ prismAltRank v + 1 = prismAltRank u ∨
      prismAltRank u + 2 = prismAltRank v ∨ prismAltRank v + 2 = prismAltRank u := by
  have hu := u.isLt
  have hv := v.isLt
  dsimp [prismAltRank]
  by_cases hle : v ≤ u
  · rw [Fin.sub_val_of_le hle] at h
    split_ifs <;> omega
  · rw [Fin.coe_sub_iff_lt.mpr (not_le.mp hle)] at h
    split_ifs <;> omega

/-- Every $2^m$-sided polygonal stacked prism $Y_{2^m, n}$ with $m \ge 2$ and $n \ge 1$ is odd
prime. -/
theorem isOddPrime_stackedPrismGraph_two_pow {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (stackedPrismGraph (2 ^ m) n).IsOddPrime := by
  let k := 2 ^ m
  have hk4 : 4 ≤ k := calc
    4 = 2 ^ 2 := rfl
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  let f : Fin k × Fin n → ℕ := fun v ↦ k * (v.2 : ℕ) + prismAltRank v.1
  let ℓ : Fin k × Fin n → ℕ := fun v ↦ 2 * f v + 1
  refine isOddPrime_iff.mpr ⟨ℓ, isOddPrimeLabeling_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro u v heq
    dsimp only [ℓ] at heq
    have hf : f u = f v := by omega
    dsimp only [f] at hf
    have hkpos : 0 < k := by omega
    have hdiv₁ : (k * (u.2 : ℕ) + prismAltRank u.1) / k = u.2 := by
      rw [add_comm, mul_comm k, Nat.add_mul_div_right _ _ hkpos,
        Nat.div_eq_of_lt (prismAltRank_lt u.1), zero_add]
    have hdiv₂ : (k * (v.2 : ℕ) + prismAltRank v.1) / k = v.2 := by
      rw [add_comm, mul_comm k, Nat.add_mul_div_right _ _ hkpos,
        Nat.div_eq_of_lt (prismAltRank_lt v.1), zero_add]
    have hi : (u.2 : ℕ) = (v.2 : ℕ) := by rw [← hdiv₁, hf, hdiv₂]
    rw [hi] at hf
    exact Prod.ext (prismAltRank_injective (by omega)) (Fin.ext hi)
  · intro v
    refine mem_oddLabelSet_iff.mpr ⟨⟨f v, rfl⟩, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_fin]
    change 2 * (k * (v.2 : ℕ) + prismAltRank v.1) + 1 < 2 * (k * n)
    have hr := prismAltRank_lt v.1
    have hi : (v.2 : ℕ) ≤ n - 1 := by have := v.2.isLt; omega
    have hm_le := Nat.mul_le_mul_left k hi
    have hkn : k * (n - 1) + k = k * n := by
      calc k * (n - 1) + k = k * ((n - 1) + 1) := by ring
        _ = k * n := by rw [Nat.sub_add_cancel hn]
    omega
  · intro u v hadj
    rcases stackedPrismGraph_adj.mp hadj with ⟨hcyc, h2⟩ | ⟨hpath, h1⟩
    · rcases u with ⟨j₁, i₁⟩
      rcases v with ⟨j₂, i₂⟩
      dsimp only at hcyc h2
      subst h2
      have hdist : prismAltRank j₁ + 1 = prismAltRank j₂ ∨
          prismAltRank j₂ + 1 = prismAltRank j₁ ∨
          prismAltRank j₁ + 2 = prismAltRank j₂ ∨
          prismAltRank j₂ + 2 = prismAltRank j₁ := by
        rcases cycleGraph_adj'.mp hcyc with h | h
        · exact prismAltRank_dist_of_sub_eq_one h
        · rcases prismAltRank_dist_of_sub_eq_one h with h1 | h2 | h3 | h4
          · exact Or.inr (Or.inl h1)
          · exact Or.inl h2
          · exact Or.inr (Or.inr (Or.inr h3))
          · exact Or.inr (Or.inr (Or.inl h4))
      dsimp only [ℓ, f]
      rcases hdist with h | h | h | h
      · exact nat_coprime_of_odd_of_dist_eq_two ⟨_, rfl⟩ (Or.inl (by omega))
      · exact nat_coprime_of_odd_of_dist_eq_two ⟨_, rfl⟩ (Or.inr (by omega))
      · exact nat_coprime_of_odd_of_dist_eq_four ⟨_, rfl⟩ (Or.inl (by omega))
      · exact nat_coprime_of_odd_of_dist_eq_four ⟨_, rfl⟩ (Or.inr (by omega))
    · rcases u with ⟨j₁, i₁⟩
      rcases v with ⟨j₂, i₂⟩
      dsimp only at hpath h1
      subst h1
      have hpow : 2 * k = 2 ^ (m + 1) := by
        dsimp only [k]; rw [pow_succ, mul_comm]
      dsimp only [ℓ, f]
      rcases pathGraph_adj.mp hpath with hstep | hstep
      · refine nat_coprime_of_odd_of_dist_eq_two_pow (k := m + 1) (by omega) ⟨_, rfl⟩ (Or.inl ?_)
        rw [← hstep, ← hpow]
        ring
      · refine nat_coprime_of_odd_of_dist_eq_two_pow (k := m + 1) (by omega) ⟨_, rfl⟩ (Or.inr ?_)
        rw [← hstep, ← hpow]
        ring

/-- Equivalence bridging the canonical open conjecture `SimpleGraph.StackedPrismOddPrimeConjecture`
with `stackedPrismGraph`. -/
theorem stackedPrismOddPrimeConjecture_iff :
    SimpleGraph.StackedPrismOddPrimeConjecture ↔
      ∀ (k n : ℕ), 3 ≤ k → 1 ≤ n → (stackedPrismGraph k n).IsOddPrime := by
  simp only [SimpleGraph.stackedPrismOddPrimeConjecture_iff, stackedPrismGraph_def]

end TwoPowStackedPrisms

/-! ### 4. Rectangular Grid Graphs $P_m \mathbin{\square} P_n$ -/

section GridGraphs

private lemma gridGraph_le_stackedPrismGraph (m n : ℕ) :
    pathGraph m □ pathGraph n ≤ stackedPrismGraph m n := by
  rw [stackedPrismGraph_def]
  intro u v hadj
  rcases boxProd_adj.mp hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact boxProd_adj.mpr (Or.inl ⟨pathGraph_le_cycleGraph h1, h2⟩)
  · exact boxProd_adj.mpr (Or.inr ⟨h1, h2⟩)

/-- Every grid graph `SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n` with
$m \in \{3, 5, 6\} \cup \{2^k \mid k \ge 2\}$ and arbitrary $n \in \mathbb{N}$ is odd prime. -/
theorem isOddPrime_gridGraph {m n : ℕ}
    (hm : m = 3 ∨ m = 5 ∨ m = 6 ∨ ∃ k, 2 ≤ k ∧ m = 2 ^ k) :
    (pathGraph m □ pathGraph n).IsOddPrime := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine isOddPrime_iff.mpr ⟨fun x ↦ x.2.elim0, isOddPrimeLabeling_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · intro x
      exact x.2.elim0
    · intro x
      exact x.2.elim0
    · intro x
      exact x.2.elim0
  · refine IsOddPrime.of_le ?_ (gridGraph_le_stackedPrismGraph m n)
    rcases hm with rfl | rfl | rfl | ⟨k, hk, rfl⟩
    · exact isOddPrime_stackedPrismGraph_three hn
    · exact isOddPrime_stackedPrismGraph_five hn
    · exact isOddPrime_stackedPrismGraph_six hn
    · exact isOddPrime_stackedPrismGraph_two_pow hk hn

/-- Every finite rectangular grid graph `Combinatorics.Grid.rectGridGraph m n` with
$m \in \{3, 5, 6\} \cup \{2^k \mid k \ge 2\}$ and arbitrary $n \in \mathbb{N}$ is odd prime. -/
theorem isOddPrime_rectGridGraph {m n : ℕ}
    (hm : m = 3 ∨ m = 5 ∨ m = 6 ∨ ∃ k, 2 ≤ k ∧ m = 2 ^ k) :
    (Combinatorics.Grid.rectGridGraph m n).IsOddPrime :=
  (Combinatorics.Grid.rectGridIsoBoxProd m n).isOddPrime_iff.mpr (isOddPrime_gridGraph hm)

end GridGraphs

end Papers.arxiv_2208_08488
