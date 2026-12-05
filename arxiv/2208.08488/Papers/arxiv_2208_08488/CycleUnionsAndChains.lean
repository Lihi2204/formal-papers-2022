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

public import Papers.arxiv_2208_08488.Defs

import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-!
# Odd Prime Labelings of Disjoint Cycle Unions, Snake Graphs, and Cycle Chains

This module formalizes the first three graph families in Section 3 (*Combinations of Cycles*,
) of Holly Carter and N. Bradley Fox, *Odd Prime Graph Labelings*
(`arXiv:2208.08488v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_08488.disjointUnionCycles`,
  `Papers.arxiv_2208_08488.isOddPrime_cycleGraph`,
  `Papers.arxiv_2208_08488.isOddPrime_disjointUnionCycles`:
  disjoint union $\bigsqcup_{i=1}^n C_{k_i}$ of arbitrary finite cycles on
  `Σ i : Fin n, Fin (k i)` and proof that every single cycle and every finite disjoint union of
  cycles is odd prime.
* `Papers.arxiv_2208_08488.SnakeGraphVert`, `Papers.arxiv_2208_08488.snakeGraph`,
  `Papers.arxiv_2208_08488.card_snakeGraphVert`,
  `Papers.arxiv_2208_08488.isOddPrime_snakeGraph`:
  snake graph $S_{k, n}$ on `Fin n ⊕ (Fin (n - 1) × Fin (k - 2))` formed by attaching $k$-cycles
  along an $n$-vertex spine path, vertex count `(k - 1) * (n - 1) + 1`, and proof that $S_{k, n}$
  is odd prime for $k \ge 3$ and $n \ge 2$.
* `Papers.arxiv_2208_08488.CycleChainVert`, `Papers.arxiv_2208_08488.cycleChain`,
  `Papers.arxiv_2208_08488.card_cycleChainVert`,
  `Papers.arxiv_2208_08488.isOddPrime_cycleChain`:
  cycle chain $\mathcal{C}_k^n$ linking $n$ cycles of length $k$ through shared opposite junction
  vertices, vertex count `(k - 1) * n + 1`, and proof that $\mathcal{C}_k^n$ is odd prime for
  $k \ge 3$ and $n \ge 1$.

## Source correspondence

* Section 3, Theorem 4: `disjointUnionCycles`, `isOddPrime_cycleGraph`,
  `isOddPrime_disjointUnionCycles`.
* Section 3, snake graphs $S_{k, n}$ (`OddPrimeGraphLabelings.tex`, lines 162–178):
  `SnakeGraphVert`, `snakeGraph`, `card_snakeGraphVert`, `isOddPrime_snakeGraph`.
* Section 3, cycle chains $\mathcal{C}_k^n$ (`OddPrimeGraphLabelings.tex`, lines 187–209):
  `CycleChainVert`, `cycleChain`, `card_cycleChainVert`, `isOddPrime_cycleChain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_08488

open SimpleGraph

/-! ### Alternating Cycle Rank and Distance-2/4 Coprimality Helpers -/

section CycleHelpers

private lemma coprime_odd_of_index_dist_one_or_two {a b : ℕ}
    (h : a + 1 = b ∨ b + 1 = a ∨ a + 2 = b ∨ b + 2 = a) :
    Nat.Coprime (2 * a + 1) (2 * b + 1) := by
  rcases h with h | h | h | h
  · exact nat_coprime_of_odd_of_dist_eq_two ⟨a, rfl⟩ (Or.inl (by omega))
  · exact nat_coprime_of_odd_of_dist_eq_two ⟨a, rfl⟩ (Or.inr (by omega))
  · exact nat_coprime_of_odd_of_dist_eq_four ⟨a, rfl⟩ (Or.inl (by omega))
  · exact nat_coprime_of_odd_of_dist_eq_four ⟨a, rfl⟩ (Or.inr (by omega))

private def cycleAltRank {m : ℕ} (u : Fin m) : ℕ :=
  if 2 * (u : ℕ) < m then 2 * (u : ℕ) else 2 * (m - 1 - (u : ℕ)) + 1

private lemma cycleAltRank_lt {m : ℕ} (u : Fin m) : cycleAltRank u < m := by
  dsimp only [cycleAltRank]
  have := u.isLt
  split_ifs <;> omega

private lemma cycleAltRank_injective {m : ℕ} : Function.Injective (@cycleAltRank m) := by
  intro u v h
  dsimp only [cycleAltRank] at h
  have := u.isLt
  have := v.isLt
  exact Fin.ext (by split_ifs at h <;> omega)

private lemma fin_sub_val_eq_one_cases {m : ℕ} {u v : Fin m} (h : (u - v).val = 1) :
    (u : ℕ) = (v : ℕ) + 1 ∨ ((u : ℕ) = 0 ∧ (v : ℕ) + 1 = m) := by
  have := u.isLt
  have := v.isLt
  by_cases hle : v ≤ u
  · rw [Fin.sub_val_of_le hle] at h
    exact Or.inl (by omega)
  · rw [Fin.coe_sub_iff_lt.mpr (not_le.mp hle)] at h
    exact Or.inr ⟨by omega, by omega⟩

private lemma cycleAltRank_dist_of_sub_eq_one {m : ℕ} {u v : Fin m} (h : (u - v).val = 1) :
    cycleAltRank u + 1 = cycleAltRank v ∨ cycleAltRank v + 1 = cycleAltRank u ∨
      cycleAltRank u + 2 = cycleAltRank v ∨ cycleAltRank v + 2 = cycleAltRank u := by
  have := u.isLt
  have := v.isLt
  dsimp only [cycleAltRank]
  rcases fin_sub_val_eq_one_cases h with huv | ⟨hu0, hvm⟩ <;> split_ifs <;> omega

private lemma cycleAltRank_dist_of_adj {m : ℕ} {u v : Fin m} (hadj : (cycleGraph m).Adj u v) :
    cycleAltRank u + 1 = cycleAltRank v ∨ cycleAltRank v + 1 = cycleAltRank u ∨
      cycleAltRank u + 2 = cycleAltRank v ∨ cycleAltRank v + 2 = cycleAltRank u := by
  match m with
  | 0 => exact u.elim0
  | 1 => exact False.elim (cycleGraph_one_adj hadj)
  | m' + 2 =>
    rcases cycleGraph_adj'.mp hadj with h | h
    · exact cycleAltRank_dist_of_sub_eq_one h
    · rcases cycleAltRank_dist_of_sub_eq_one h with h1 | h2 | h3 | h4
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr (Or.inr h3))
      · exact Or.inr (Or.inr (Or.inl h4))

end CycleHelpers

/-! ### 1. Disjoint Unions of Cycles -/

section DisjointUnionCycles

/-- The disjoint union $\bigsqcup_{i=1}^n C_{k_i}$ of $n$ cycle graphs of lengths $k_i$, modeled
on the dependent sum `Σ i : Fin n, Fin (k i)`. Two vertices are adjacent if and only if they
belong to the same component $i$ and are adjacent in `SimpleGraph.cycleGraph (k i)`. -/
def disjointUnionCycles {n : ℕ} (k : Fin n → ℕ) : SimpleGraph (Σ i : Fin n, Fin (k i)) where
  Adj x y := ∃ h : x.1 = y.1, (cycleGraph (k y.1)).Adj (h ▸ x.2) y.2
  symm := ⟨by
    rintro ⟨i, u⟩ ⟨j, v⟩ ⟨h, hadj⟩
    dsimp only at h hadj
    subst h
    exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨by
    rintro ⟨i, u⟩ ⟨h, hadj⟩
    cases Subsingleton.elim h rfl
    exact (cycleGraph (k i)).loopless.irrefl u hadj⟩

/-- Defining characterization of adjacency in `disjointUnionCycles`. -/
theorem disjointUnionCycles_adj_def {n : ℕ} (k : Fin n → ℕ) (x y : Σ i : Fin n, Fin (k i)) :
    (disjointUnionCycles k).Adj x y ↔
      ∃ h : x.1 = y.1, (cycleGraph (k y.1)).Adj (h ▸ x.2) y.2 := by rfl

/-- Equivalent characterization of adjacency in `disjointUnionCycles` with implicit arguments. -/
@[grind =]
theorem disjointUnionCycles_adj_iff {n : ℕ} {k : Fin n → ℕ} {x y : Σ i : Fin n, Fin (k i)} :
    (disjointUnionCycles k).Adj x y ↔
      ∃ h : x.1 = y.1, (cycleGraph (k y.1)).Adj (h ▸ x.2) y.2 := by rfl

/-- Adjacency within the same cycle component `i` of `disjointUnionCycles` reduces to adjacency
in `SimpleGraph.cycleGraph (k i)`. -/
@[simp, grind =]
theorem disjointUnionCycles_adj_mk_same {n : ℕ} {k : Fin n → ℕ} {i : Fin n} {u v : Fin (k i)} :
    (disjointUnionCycles k).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (cycleGraph (k i)).Adj u v := by
  refine ⟨fun ⟨h, hadj⟩ ↦ ?_, fun hadj ↦ ⟨rfl, hadj⟩⟩
  cases Subsingleton.elim h rfl
  exact hadj

/-- Vertices in distinct cycle components of `disjointUnionCycles` are non-adjacent. -/
theorem disjointUnionCycles_not_adj_of_fst_ne {n : ℕ} {k : Fin n → ℕ}
    {x y : Σ i : Fin n, Fin (k i)} (h : x.1 ≠ y.1) :
    ¬ (disjointUnionCycles k).Adj x y := by
  rintro ⟨heq, _⟩
  exact h heq

/-- Decidability of adjacency in `disjointUnionCycles`. -/
instance instDecidableRelDisjointUnionCyclesAdj {n : ℕ} (k : Fin n → ℕ) :
    DecidableRel (disjointUnionCycles k).Adj := fun x y ↦
  if h : x.1 = y.1 then
    decidable_of_iff ((cycleGraph (k y.1)).Adj (h ▸ x.2) y.2)
      (by
        rw [disjointUnionCycles_adj_iff]
        exact ⟨fun hadj ↦ ⟨h, hadj⟩, fun ⟨h', hadj⟩ ↦ Subsingleton.elim h' h ▸ hadj⟩)
  else
    isFalse (disjointUnionCycles_not_adj_of_fst_ne h)

/-- Every cycle graph `SimpleGraph.cycleGraph n` admits an odd prime labeling. -/
theorem isOddPrime_cycleGraph (n : ℕ) : (cycleGraph n).IsOddPrime :=
  isOddPrime_of_index cycleAltRank cycleAltRank_injective
    (fun u ↦ by simpa [Fintype.card_fin] using cycleAltRank_lt u)
    (fun _ _ hadj ↦ coprime_odd_of_index_dist_one_or_two (cycleAltRank_dist_of_adj hadj))

private lemma sum_Iio_add_le_of_lt {n : ℕ} (k : Fin n → ℕ) {i j : Fin n} (hij : i < j) :
    (Finset.Iio i).sum k + k i ≤ (Finset.Iio j).sum k := by
  have hsub : insert i (Finset.Iio i) ⊆ Finset.Iio j := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_Iio.mpr hij
    · exact Finset.mem_Iio.mpr ((Finset.mem_Iio.mp hx').trans hij)
  calc (Finset.Iio i).sum k + k i
      = (insert i (Finset.Iio i)).sum k := by rw [Finset.sum_insert (by simp), add_comm]
    _ ≤ (Finset.Iio j).sum k := Finset.sum_le_sum_of_subset hsub

private lemma sum_Iio_add_le_univ {n : ℕ} (k : Fin n → ℕ) (i : Fin n) :
    (Finset.Iio i).sum k + k i ≤ Finset.univ.sum k := calc
  (Finset.Iio i).sum k + k i
      = (insert i (Finset.Iio i)).sum k := by rw [Finset.sum_insert (by simp), add_comm]
    _ ≤ Finset.univ.sum k := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Every finite disjoint union of cycle graphs $\bigsqcup_{i=1}^n C_{k_i}$ is odd prime, for any
number of components $n$ and any component sizes $k_i$. -/
theorem isOddPrime_disjointUnionCycles {n : ℕ} (k : Fin n → ℕ) :
    (disjointUnionCycles k).IsOddPrime := by
  let f : (Σ i : Fin n, Fin (k i)) → ℕ := fun x ↦ (Finset.Iio x.1).sum k + cycleAltRank x.2
  refine isOddPrime_of_index f ?_ ?_ ?_
  · rintro ⟨i, u⟩ ⟨j, v⟩ h
    dsimp only [f] at h
    rcases lt_trichotomy i j with hij | rfl | hji
    · have := sum_Iio_add_le_of_lt k hij
      have := cycleAltRank_lt u
      omega
    · exact congrArg (Sigma.mk i) (cycleAltRank_injective (by omega))
    · have := sum_Iio_add_le_of_lt k hji
      have := cycleAltRank_lt v
      omega
  · rintro ⟨i, u⟩
    dsimp only [f]
    have hcard : Fintype.card (Σ j : Fin n, Fin (k j)) = Finset.univ.sum k := by
      simp [Fintype.card_sigma]
    have := sum_Iio_add_le_univ k i
    have := cycleAltRank_lt u
    omega
  · rintro ⟨i, u⟩ ⟨j, v⟩ ⟨h, hadj⟩
    dsimp only at h
    subst h
    dsimp only at hadj
    refine coprime_odd_of_index_dist_one_or_two ?_
    dsimp only [f]
    rcases cycleAltRank_dist_of_adj hadj with h1 | h1 | h1 | h1 <;> omega

end DisjointUnionCycles

/-! ### 2. Snake Graphs $S_{k, n}$ -/

section SnakeGraphs

/-- Vertex carrier of the snake graph $S_{k, n}$, consisting of $n$ spine vertices `Fin n` and
$n - 1$ attached paths of $k - 2$ internal vertices `Fin (n - 1) × Fin (k - 2)`. -/
abbrev SnakeGraphVert (k n : ℕ) : Type :=
  Fin n ⊕ (Fin (n - 1) × Fin (k - 2))

/-- The snake graph $S_{k, n}$ formed by attaching $n - 1$ cycles of length $k$ along an
$n$-vertex spine path. Vertices `.inl i` (`i : Fin n`) form the spine $v_0, \dots, v_{n-1}$, and
vertices `.inr (p, j)` (`p : Fin (n - 1)`, `j : Fin (k - 2)`) form the attached path
$w_{p, 0}, \dots, w_{p, k-3}$ joining $v_p$ to $v_{p+1}$. -/
def snakeGraph (k n : ℕ) : SimpleGraph (SnakeGraphVert k n) where
  Adj x y :=
    match x, y with
    | .inl i, .inl i' => (i : ℕ) + 1 = i' ∨ (i' : ℕ) + 1 = i
    | .inl i, .inr (p, j) =>
        ((i : ℕ) = p ∧ (j : ℕ) = 0) ∨ ((i : ℕ) = (p : ℕ) + 1 ∧ (j : ℕ) + 1 = k - 2)
    | .inr (p, j), .inl i =>
        ((i : ℕ) = p ∧ (j : ℕ) = 0) ∨ ((i : ℕ) = (p : ℕ) + 1 ∧ (j : ℕ) + 1 = k - 2)
    | .inr (p, j), .inr (p', j') =>
        p = p' ∧ ((j : ℕ) + 1 = j' ∨ (j' : ℕ) + 1 = j)
  symm := ⟨by
    rintro (i | ⟨p, j⟩) (i' | ⟨p', j'⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (i | ⟨p, j⟩) h <;> omega⟩

/-- Defining characterization of adjacency in `snakeGraph`. -/
theorem snakeGraph_adj_def (k n : ℕ) (x y : SnakeGraphVert k n) :
    (snakeGraph k n).Adj x y ↔
      match x, y with
      | .inl i, .inl i' => (i : ℕ) + 1 = i' ∨ (i' : ℕ) + 1 = i
      | .inl i, .inr (p, j) | .inr (p, j), .inl i =>
          ((i : ℕ) = p ∧ (j : ℕ) = 0) ∨ ((i : ℕ) = (p : ℕ) + 1 ∧ (j : ℕ) + 1 = k - 2)
      | .inr (p, j), .inr (p', j') =>
          p = p' ∧ ((j : ℕ) + 1 = j' ∨ (j' : ℕ) + 1 = j) := by
  rcases x with i | ⟨p, j⟩ <;> rcases y with i' | ⟨p', j'⟩ <;> rfl

/-- Adjacency between two spine vertices in `snakeGraph`. -/
@[simp, grind =]
theorem snakeGraph_adj_inl_inl {k n : ℕ} (i i' : Fin n) :
    (snakeGraph k n).Adj (.inl i) (.inl i') ↔ (i : ℕ) + 1 = i' ∨ (i' : ℕ) + 1 = i := by rfl

/-- Adjacency between a spine vertex and an internal lobe vertex in `snakeGraph`. -/
@[simp, grind =]
theorem snakeGraph_adj_inl_inr {k n : ℕ} (i : Fin n) (p : Fin (n - 1)) (j : Fin (k - 2)) :
    (snakeGraph k n).Adj (.inl i) (.inr (p, j)) ↔
      ((i : ℕ) = p ∧ (j : ℕ) = 0) ∨ ((i : ℕ) = (p : ℕ) + 1 ∧ (j : ℕ) + 1 = k - 2) := by rfl

/-- Adjacency between an internal lobe vertex and a spine vertex in `snakeGraph`. -/
@[simp, grind =]
theorem snakeGraph_adj_inr_inl {k n : ℕ} (p : Fin (n - 1)) (j : Fin (k - 2)) (i : Fin n) :
    (snakeGraph k n).Adj (.inr (p, j)) (.inl i) ↔
      ((i : ℕ) = p ∧ (j : ℕ) = 0) ∨ ((i : ℕ) = (p : ℕ) + 1 ∧ (j : ℕ) + 1 = k - 2) := by rfl

/-- Adjacency between two internal lobe vertices in `snakeGraph`. -/
@[simp, grind =]
theorem snakeGraph_adj_inr_inr {k n : ℕ} (p p' : Fin (n - 1)) (j j' : Fin (k - 2)) :
    (snakeGraph k n).Adj (.inr (p, j)) (.inr (p', j')) ↔
      p = p' ∧ ((j : ℕ) + 1 = j' ∨ (j' : ℕ) + 1 = j) := by rfl

/-- Decidability of adjacency in `snakeGraph`. -/
instance instDecidableRelSnakeGraphAdj (k n : ℕ) : DecidableRel (snakeGraph k n).Adj := fun x y ↦
  match x, y with
  | .inl i, .inl i' => decidable_of_iff _ (snakeGraph_adj_inl_inl i i').symm
  | .inl i, .inr (p, j) => decidable_of_iff _ (snakeGraph_adj_inl_inr i p j).symm
  | .inr (p, j), .inl i => decidable_of_iff _ (snakeGraph_adj_inr_inl p j i).symm
  | .inr (p, j), .inr (p', j') => decidable_of_iff _ (snakeGraph_adj_inr_inr p p' j j').symm

/-- For $k \ge 3$ and $n \ge 2$, the snake graph $S_{k, n}$ has `(k - 1) * (n - 1) + 1`
vertices. -/
theorem card_snakeGraphVert {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    Fintype.card (SnakeGraphVert k n) = (k - 1) * (n - 1) + 1 := by
  simp only [SnakeGraphVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hn' : n = (n - 1) + 1 := by omega
  calc n + (n - 1) * (k - 2)
      = ((n - 1) + 1) + (n - 1) * (k - 2) := by rw [← hn']
    _ = ((k - 2) + 1) * (n - 1) + 1 := by ring
    _ = (k - 1) * (n - 1) + 1 := by congr 2; omega

private lemma coprime_snake_spine (d m : ℕ) :
    Nat.Coprime (d * m + 1) (d * (m + 1) + 1) := by
  rw [Nat.Coprime, Nat.gcd_comm, ← Int.gcd_natCast_natCast]
  have h1 : Int.gcd ((d * (m + 1) + 1 : ℕ) : ℤ) ((d * m + 1 : ℕ) : ℤ) =
      Int.gcd ((d : ℤ) * (m + 1) + 1) (d : ℤ) := by
    have hsub : ((d * (m + 1) + 1 : ℕ) : ℤ) - ((d * m + 1 : ℕ) : ℤ) = (d : ℤ) := by
      push_cast
      ring
    have hg := int_gcd_sub_left ((d * (m + 1) + 1 : ℕ) : ℤ) ((d * m + 1 : ℕ) : ℤ)
    rw [hsub] at hg
    simpa [Nat.cast_add, Nat.cast_mul] using hg
  have h2 : Int.gcd (1 : ℤ) (d : ℤ) = Int.gcd (1 + ((m : ℤ) + 1) * (d : ℤ)) (d : ℤ) :=
    int_gcd_add_mul_right 1 (d : ℤ) ((m : ℤ) + 1)
  have heq : (1 : ℤ) + ((m : ℤ) + 1) * (d : ℤ) = (d : ℤ) * (m + 1) + 1 := by ring
  rw [heq] at h2
  exact h1.trans (h2.symm.trans (by simp))

private def snakeIndex {k n : ℕ} (x : SnakeGraphVert k n) : ℕ :=
  match x with
  | .inl i => (k - 1) * (i : ℕ)
  | .inr (p, j) => (k - 1) * (p : ℕ) + (j : ℕ) + 1

private lemma snakeIndex_div_mod {k n : ℕ} (hk : 3 ≤ k) (x : SnakeGraphVert k n) :
    match x with
    | .inl i => snakeIndex x / (k - 1) = i ∧ snakeIndex x % (k - 1) = 0
    | .inr (p, j) => snakeIndex x / (k - 1) = p ∧ snakeIndex x % (k - 1) = (j : ℕ) + 1 := by
  have hkpos : 0 < k - 1 := by omega
  rcases x with i | ⟨p, j⟩ <;> dsimp only [snakeIndex]
  · exact ⟨Nat.mul_div_right (i : ℕ) hkpos, Nat.mul_mod_right (k - 1) (i : ℕ)⟩
  · have hr : (j : ℕ) + 1 < k - 1 := by have := j.isLt; omega
    have hsum : (k - 1) * (p : ℕ) + (j : ℕ) + 1 = ((j : ℕ) + 1) + (p : ℕ) * (k - 1) := by ring
    exact ⟨by rw [hsum, Nat.add_mul_div_right _ _ hkpos, Nat.div_eq_of_lt hr, zero_add],
      by rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]⟩

/-- Every snake graph $S_{k, n}$ with $k \ge 3$ and $n \ge 2$ admits an odd prime labeling. -/
theorem isOddPrime_snakeGraph {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    (snakeGraph k n).IsOddPrime := by
  have hcard := card_snakeGraphVert hk hn
  refine isOddPrime_of_index snakeIndex ?_ ?_ ?_
  · intro x y h
    have hx := snakeIndex_div_mod hk x
    have hy := snakeIndex_div_mod hk y
    rcases x with i₁ | ⟨p₁, j₁⟩ <;> rcases y with i₂ | ⟨p₂, j₂⟩ <;>
      dsimp only at hx hy <;> rw [h] at hx
    · exact congrArg Sum.inl (Fin.ext (hx.1.symm.trans hy.1))
    · have := hx.2.symm.trans hy.2; omega
    · have := hx.2.symm.trans hy.2; omega
    · have hp : p₁ = p₂ := Fin.ext (hx.1.symm.trans hy.1)
      have hj : j₁ = j₂ := Fin.ext (by have := hx.2.symm.trans hy.2; omega)
      exact congrArg Sum.inr (congrArg₂ Prod.mk hp hj)
  · intro x
    rw [hcard]
    rcases x with i | ⟨p, j⟩ <;> dsimp only [snakeIndex]
    · have hi : (i : ℕ) ≤ n - 1 := by have := i.isLt; omega
      have hm := Nat.mul_le_mul_left (k - 1) hi
      omega
    · have hp : (p : ℕ) + 1 ≤ n - 1 := p.isLt
      have hj := j.isLt
      have hm := Nat.mul_le_mul_left (k - 1) hp
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega
  · rintro (i | ⟨p, j⟩) (i' | ⟨p', j'⟩) hadj
    · dsimp only [snakeIndex]
      rcases (snakeGraph_adj_inl_inl i i').mp hadj with h | h
      · rw [← h]
        simpa [Nat.mul_assoc] using coprime_snake_spine (2 * (k - 1)) (i : ℕ)
      · rw [← h]
        simpa [Nat.mul_assoc] using (coprime_snake_spine (2 * (k - 1)) (i' : ℕ)).symm
    · refine coprime_odd_of_index_dist_one_or_two ?_
      dsimp only [snakeIndex]
      rcases (snakeGraph_adj_inl_inr i p' j').mp hadj with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi]; exact Or.inl (by omega)
      · rw [hi, Nat.mul_add, Nat.mul_one]; exact Or.inr (Or.inl (by omega))
    · refine coprime_odd_of_index_dist_one_or_two ?_
      dsimp only [snakeIndex]
      rcases (snakeGraph_adj_inr_inl p j i').mp hadj with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi]; exact Or.inr (Or.inl (by omega))
      · rw [hi, Nat.mul_add, Nat.mul_one]; exact Or.inl (by omega)
    · refine coprime_odd_of_index_dist_one_or_two ?_
      dsimp only [snakeIndex]
      rcases (snakeGraph_adj_inr_inr p p' j j').mp hadj with ⟨rfl, h | h⟩ <;> omega

end SnakeGraphs

/-! ### 3. Cycle Chains $\mathcal{C}_k^n$ -/

section CycleChains

/-- Vertex carrier of the cycle chain $\mathcal{C}_k^n$, consisting of $n + 1$ junction vertices
`Fin (n + 1)`, $n$ upper paths of `(k - 2) / 2` internal vertices, and $n$ lower paths of
`(k - 1) / 2` internal vertices. -/
abbrev CycleChainVert (k n : ℕ) : Type :=
  Fin (n + 1) ⊕ (Fin n × Fin ((k - 2) / 2)) ⊕ (Fin n × Fin ((k - 1) / 2))

/-- The cycle chain $\mathcal{C}_k^n$ formed by linking $n$ cycles of length $k$ through junction
vertices $v_0, \dots, v_n$ connected in parallel by a $w$-path of `(k - 2) / 2` internal vertices
(degenerating to a direct edge $v_p v_{p+1}$ when $k = 3$) and an $x$-path of `(k - 1) / 2`
internal vertices. -/
def cycleChain (k n : ℕ) : SimpleGraph (CycleChainVert k n) where
  Adj x y :=
    match x, y with
    | .inl i, .inl i' => (k - 2) / 2 = 0 ∧ ((i : ℕ) + 1 = i' ∨ (i' : ℕ) + 1 = i)
    | .inl i, .inr (.inl (p, j)) =>
        ((i : ℕ) = p ∧ (j : ℕ) = 0) ∨ ((i : ℕ) = (p : ℕ) + 1 ∧ (j : ℕ) + 1 = (k - 2) / 2)
    | .inr (.inl (p, j)), .inl i =>
        ((i : ℕ) = p ∧ (j : ℕ) = 0) ∨ ((i : ℕ) = (p : ℕ) + 1 ∧ (j : ℕ) + 1 = (k - 2) / 2)
    | .inl i, .inr (.inr (p, j)) =>
        ((i : ℕ) = p ∧ (j : ℕ) = 0) ∨ ((i : ℕ) = (p : ℕ) + 1 ∧ (j : ℕ) + 1 = (k - 1) / 2)
    | .inr (.inr (p, j)), .inl i =>
        ((i : ℕ) = p ∧ (j : ℕ) = 0) ∨ ((i : ℕ) = (p : ℕ) + 1 ∧ (j : ℕ) + 1 = (k - 1) / 2)
    | .inr (.inl (p, j)), .inr (.inl (p', j')) =>
        p = p' ∧ ((j : ℕ) + 1 = j' ∨ (j' : ℕ) + 1 = j)
    | .inr (.inr (p, j)), .inr (.inr (p', j')) =>
        p = p' ∧ ((j : ℕ) + 1 = j' ∨ (j' : ℕ) + 1 = j)
    | .inr (.inl _), .inr (.inr _) => False
    | .inr (.inr _), .inr (.inl _) => False
  symm := ⟨by
    rintro (i | (⟨p, j⟩ | ⟨p, j⟩)) (i' | (⟨p', j'⟩ | ⟨p', j'⟩)) h
    · exact ⟨h.1, h.2.symm⟩
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (i | (⟨p, j⟩ | ⟨p, j⟩)) h <;> omega⟩

/-- Defining characterization of adjacency in `cycleChain`. -/
theorem cycleChain_adj_def (k n : ℕ) (x y : CycleChainVert k n) :
    (cycleChain k n).Adj x y ↔
      match x, y with
      | .inl i, .inl i' => (k - 2) / 2 = 0 ∧ ((i : ℕ) + 1 = i' ∨ (i' : ℕ) + 1 = i)
      | .inl i, .inr (.inl (p, j)) | .inr (.inl (p, j)), .inl i =>
          ((i : ℕ) = p ∧ (j : ℕ) = 0) ∨ ((i : ℕ) = (p : ℕ) + 1 ∧ (j : ℕ) + 1 = (k - 2) / 2)
      | .inl i, .inr (.inr (p, j)) | .inr (.inr (p, j)), .inl i =>
          ((i : ℕ) = p ∧ (j : ℕ) = 0) ∨ ((i : ℕ) = (p : ℕ) + 1 ∧ (j : ℕ) + 1 = (k - 1) / 2)
      | .inr (.inl (p, j)), .inr (.inl (p', j')) =>
          p = p' ∧ ((j : ℕ) + 1 = j' ∨ (j' : ℕ) + 1 = j)
      | .inr (.inr (p, j)), .inr (.inr (p', j')) =>
          p = p' ∧ ((j : ℕ) + 1 = j' ∨ (j' : ℕ) + 1 = j)
      | .inr (.inl _), .inr (.inr _) | .inr (.inr _), .inr (.inl _) => False := by
  rcases x with i | (⟨p, j⟩ | ⟨p, j⟩) <;> rcases y with i' | (⟨p', j'⟩ | ⟨p', j'⟩) <;> rfl

/-- Adjacency between two junction vertices in `cycleChain` (occurring when `(k - 2) / 2 = 0`). -/
@[simp, grind =]
theorem cycleChain_adj_inl_inl {k n : ℕ} (i i' : Fin (n + 1)) :
    (cycleChain k n).Adj (.inl i) (.inl i') ↔
      (k - 2) / 2 = 0 ∧ ((i : ℕ) + 1 = i' ∨ (i' : ℕ) + 1 = i) := by rfl

/-- Adjacency between a junction vertex and an upper-path vertex in `cycleChain`. -/
@[simp, grind =]
theorem cycleChain_adj_inl_w {k n : ℕ} (i : Fin (n + 1)) (p : Fin n) (j : Fin ((k - 2) / 2)) :
    (cycleChain k n).Adj (.inl i) (.inr (.inl (p, j))) ↔
      ((i : ℕ) = p ∧ (j : ℕ) = 0) ∨ ((i : ℕ) = (p : ℕ) + 1 ∧ (j : ℕ) + 1 = (k - 2) / 2) := by rfl

/-- Adjacency between an upper-path vertex and a junction vertex in `cycleChain`. -/
@[simp, grind =]
theorem cycleChain_adj_w_inl {k n : ℕ} (p : Fin n) (j : Fin ((k - 2) / 2)) (i : Fin (n + 1)) :
    (cycleChain k n).Adj (.inr (.inl (p, j))) (.inl i) ↔
      ((i : ℕ) = p ∧ (j : ℕ) = 0) ∨ ((i : ℕ) = (p : ℕ) + 1 ∧ (j : ℕ) + 1 = (k - 2) / 2) := by rfl

/-- Adjacency between a junction vertex and a lower-path vertex in `cycleChain`. -/
@[simp, grind =]
theorem cycleChain_adj_inl_x {k n : ℕ} (i : Fin (n + 1)) (p : Fin n) (j : Fin ((k - 1) / 2)) :
    (cycleChain k n).Adj (.inl i) (.inr (.inr (p, j))) ↔
      ((i : ℕ) = p ∧ (j : ℕ) = 0) ∨ ((i : ℕ) = (p : ℕ) + 1 ∧ (j : ℕ) + 1 = (k - 1) / 2) := by rfl

/-- Adjacency between a lower-path vertex and a junction vertex in `cycleChain`. -/
@[simp, grind =]
theorem cycleChain_adj_x_inl {k n : ℕ} (p : Fin n) (j : Fin ((k - 1) / 2)) (i : Fin (n + 1)) :
    (cycleChain k n).Adj (.inr (.inr (p, j))) (.inl i) ↔
      ((i : ℕ) = p ∧ (j : ℕ) = 0) ∨ ((i : ℕ) = (p : ℕ) + 1 ∧ (j : ℕ) + 1 = (k - 1) / 2) := by rfl

/-- Adjacency between two upper-path vertices in `cycleChain`. -/
@[simp, grind =]
theorem cycleChain_adj_w_w {k n : ℕ} (p p' : Fin n) (j j' : Fin ((k - 2) / 2)) :
    (cycleChain k n).Adj (.inr (.inl (p, j))) (.inr (.inl (p', j'))) ↔
      p = p' ∧ ((j : ℕ) + 1 = j' ∨ (j' : ℕ) + 1 = j) := by rfl

/-- Adjacency between two lower-path vertices in `cycleChain`. -/
@[simp, grind =]
theorem cycleChain_adj_x_x {k n : ℕ} (p p' : Fin n) (j j' : Fin ((k - 1) / 2)) :
    (cycleChain k n).Adj (.inr (.inr (p, j))) (.inr (.inr (p', j'))) ↔
      p = p' ∧ ((j : ℕ) + 1 = j' ∨ (j' : ℕ) + 1 = j) := by rfl

/-- Upper-path and lower-path internal vertices in `cycleChain` are never adjacent. -/
@[simp]
theorem cycleChain_adj_w_x {k n : ℕ} (u : Fin n × Fin ((k - 2) / 2))
    (v : Fin n × Fin ((k - 1) / 2)) :
    ¬ (cycleChain k n).Adj (.inr (.inl u)) (.inr (.inr v)) := by
  intro h
  exact h

/-- Lower-path and upper-path internal vertices in `cycleChain` are never adjacent. -/
@[simp]
theorem cycleChain_adj_x_w {k n : ℕ} (u : Fin n × Fin ((k - 1) / 2))
    (v : Fin n × Fin ((k - 2) / 2)) :
    ¬ (cycleChain k n).Adj (.inr (.inr u)) (.inr (.inl v)) := by
  intro h
  exact h

/-- Decidability of adjacency in `cycleChain`. -/
instance instDecidableRelCycleChainAdj (k n : ℕ) : DecidableRel (cycleChain k n).Adj := fun x y ↦
  match x, y with
  | .inl i, .inl i' => decidable_of_iff _ (cycleChain_adj_inl_inl i i').symm
  | .inl i, .inr (.inl (p, j)) => decidable_of_iff _ (cycleChain_adj_inl_w i p j).symm
  | .inr (.inl (p, j)), .inl i => decidable_of_iff _ (cycleChain_adj_w_inl p j i).symm
  | .inl i, .inr (.inr (p, j)) => decidable_of_iff _ (cycleChain_adj_inl_x i p j).symm
  | .inr (.inr (p, j)), .inl i => decidable_of_iff _ (cycleChain_adj_x_inl p j i).symm
  | .inr (.inl (p, j)), .inr (.inl (p', j')) =>
      decidable_of_iff _ (cycleChain_adj_w_w p p' j j').symm
  | .inr (.inr (p, j)), .inr (.inr (p', j')) =>
      decidable_of_iff _ (cycleChain_adj_x_x p p' j j').symm
  | .inr (.inl u), .inr (.inr v) => isFalse (cycleChain_adj_w_x u v)
  | .inr (.inr u), .inr (.inl v) => isFalse (cycleChain_adj_x_w u v)

/-- For $k \ge 3$, the cycle chain $\mathcal{C}_k^n$ has `(k - 1) * n + 1` vertices. -/
theorem card_cycleChainVert {k n : ℕ} (hk : 3 ≤ k) :
    Fintype.card (CycleChainVert k n) = (k - 1) * n + 1 := by
  simp only [CycleChainVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hsum : (k - 2) / 2 + (k - 1) / 2 = k - 2 := by omega
  calc n + 1 + (n * ((k - 2) / 2) + n * ((k - 1) / 2))
      = n + 1 + n * ((k - 2) / 2 + (k - 1) / 2) := by ring
    _ = n + 1 + n * (k - 2) := by rw [hsum]
    _ = ((k - 2) + 1) * n + 1 := by ring
    _ = (k - 1) * n + 1 := by congr 2; omega

private def cycleChainIndex {k n : ℕ} (x : CycleChainVert k n) : ℕ :=
  match x with
  | .inl i => (k - 1) * (i : ℕ)
  | .inr (.inl (p, j)) =>
      (k - 1) * (p : ℕ) + if k % 2 = 0 then 2 * (j : ℕ) + 1 else 2 * (j : ℕ) + 2
  | .inr (.inr (p, j)) =>
      (k - 1) * (p : ℕ) + if k % 2 = 0 then 2 * (j : ℕ) + 2 else 2 * (j : ℕ) + 1

private lemma cycleChainIndex_div_mod {k n : ℕ} (hk : 3 ≤ k) (x : CycleChainVert k n) :
    match x with
    | .inl i => cycleChainIndex x / (k - 1) = i ∧ cycleChainIndex x % (k - 1) = 0
    | .inr (.inl (p, j)) =>
        cycleChainIndex x / (k - 1) = p ∧
          cycleChainIndex x % (k - 1) =
            if k % 2 = 0 then 2 * (j : ℕ) + 1 else 2 * (j : ℕ) + 2
    | .inr (.inr (p, j)) =>
        cycleChainIndex x / (k - 1) = p ∧
          cycleChainIndex x % (k - 1) =
            if k % 2 = 0 then 2 * (j : ℕ) + 2 else 2 * (j : ℕ) + 1 := by
  have hkpos : 0 < k - 1 := by omega
  rcases x with i | (⟨p, j⟩ | ⟨p, j⟩) <;> dsimp only [cycleChainIndex]
  · exact ⟨Nat.mul_div_right (i : ℕ) hkpos, Nat.mul_mod_right (k - 1) (i : ℕ)⟩
  · set r := if k % 2 = 0 then 2 * (j : ℕ) + 1 else 2 * (j : ℕ) + 2
    have hr : r < k - 1 := by have := j.isLt; dsimp only [r]; split_ifs <;> omega
    exact ⟨by rw [add_comm, mul_comm (k - 1), Nat.add_mul_div_right _ _ hkpos,
        Nat.div_eq_of_lt hr, zero_add],
      by rw [add_comm, mul_comm (k - 1), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]⟩
  · set r := if k % 2 = 0 then 2 * (j : ℕ) + 2 else 2 * (j : ℕ) + 1
    have hr : r < k - 1 := by have := j.isLt; dsimp only [r]; split_ifs <;> omega
    exact ⟨by rw [add_comm, mul_comm (k - 1), Nat.add_mul_div_right _ _ hkpos,
        Nat.div_eq_of_lt hr, zero_add],
      by rw [add_comm, mul_comm (k - 1), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]⟩

/-- Every cycle chain $\mathcal{C}_k^n$ with $k \ge 3$ and $n \ge 1$ admits an odd prime
labeling. -/
theorem isOddPrime_cycleChain {k n : ℕ} (hk : 3 ≤ k) (_hn : 1 ≤ n) :
    (cycleChain k n).IsOddPrime := by
  have hcard := card_cycleChainVert (n := n) hk
  refine isOddPrime_of_index cycleChainIndex ?_ ?_ ?_
  · intro x y h
    have hx := cycleChainIndex_div_mod hk x
    have hy := cycleChainIndex_div_mod hk y
    rcases x with i₁ | (⟨p₁, j₁⟩ | ⟨p₁, j₁⟩) <;>
      rcases y with i₂ | (⟨p₂, j₂⟩ | ⟨p₂, j₂⟩) <;>
      dsimp only at hx hy <;> rw [h] at hx
    · exact congrArg Sum.inl (Fin.ext (hx.1.symm.trans hy.1))
    · have h0 := hx.2.symm.trans hy.2; split_ifs at h0
    · have h0 := hx.2.symm.trans hy.2; split_ifs at h0
    · have h0 := hx.2.symm.trans hy.2; split_ifs at h0
    · have hp : p₁ = p₂ := Fin.ext (hx.1.symm.trans hy.1)
      have h0 := hx.2.symm.trans hy.2
      exact congrArg (Sum.inr ∘ Sum.inl)
        (congrArg₂ Prod.mk hp (Fin.ext (by split_ifs at h0 <;> omega)))
    · have h0 := hx.2.symm.trans hy.2; split_ifs at h0 <;> omega
    · have h0 := hx.2.symm.trans hy.2; split_ifs at h0
    · have h0 := hx.2.symm.trans hy.2; split_ifs at h0 <;> omega
    · have hp : p₁ = p₂ := Fin.ext (hx.1.symm.trans hy.1)
      have h0 := hx.2.symm.trans hy.2
      exact congrArg (Sum.inr ∘ Sum.inr)
        (congrArg₂ Prod.mk hp (Fin.ext (by split_ifs at h0 <;> omega)))
  · intro x
    rw [hcard]
    rcases x with i | (⟨p, j⟩ | ⟨p, j⟩) <;> dsimp only [cycleChainIndex]
    · have hm := Nat.mul_le_mul_left (k - 1) (Nat.lt_succ_iff.mp i.isLt)
      omega
    · have hj := j.isLt
      have hm := Nat.mul_le_mul_left (k - 1) p.isLt
      rw [Nat.mul_succ] at hm
      split_ifs <;> omega
    · have hj := j.isLt
      have hm := Nat.mul_le_mul_left (k - 1) p.isLt
      rw [Nat.mul_succ] at hm
      split_ifs <;> omega
  · rintro (i | (⟨p, j⟩ | ⟨p, j⟩)) (i' | (⟨p', j'⟩ | ⟨p', j'⟩)) hadj
    · refine coprime_odd_of_index_dist_one_or_two ?_
      dsimp only [cycleChainIndex]
      rcases (cycleChain_adj_inl_inl i i').mp hadj with ⟨hk0, h | h⟩
      · have hk3 : k = 3 := by omega
        subst hk3; omega
      · have hk3 : k = 3 := by omega
        subst hk3; omega
    · refine coprime_odd_of_index_dist_one_or_two ?_
      dsimp only [cycleChainIndex]
      rcases (cycleChain_adj_inl_w i p' j').mp hadj with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi]; split_ifs <;> omega
      · rw [hi, Nat.mul_add, Nat.mul_one]; split_ifs <;> omega
    · refine coprime_odd_of_index_dist_one_or_two ?_
      dsimp only [cycleChainIndex]
      rcases (cycleChain_adj_inl_x i p' j').mp hadj with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi]; split_ifs <;> omega
      · rw [hi, Nat.mul_add, Nat.mul_one]; split_ifs <;> omega
    · refine coprime_odd_of_index_dist_one_or_two ?_
      dsimp only [cycleChainIndex]
      rcases (cycleChain_adj_w_inl p j i').mp hadj with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi]; split_ifs <;> omega
      · rw [hi, Nat.mul_add, Nat.mul_one]; split_ifs <;> omega
    · refine coprime_odd_of_index_dist_one_or_two ?_
      dsimp only [cycleChainIndex]
      rcases (cycleChain_adj_w_w p p' j j').mp hadj with ⟨rfl, h | h⟩ <;> split_ifs <;> omega
    · exact False.elim hadj
    · refine coprime_odd_of_index_dist_one_or_two ?_
      dsimp only [cycleChainIndex]
      rcases (cycleChain_adj_x_inl p j i').mp hadj with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi]; split_ifs <;> omega
      · rw [hi, Nat.mul_add, Nat.mul_one]; split_ifs <;> omega
    · exact False.elim hadj
    · refine coprime_odd_of_index_dist_one_or_two ?_
      dsimp only [cycleChainIndex]
      rcases (cycleChain_adj_x_x p p' j j').mp hadj with ⟨rfl, h | h⟩ <;> split_ifs <;> omega

end CycleChains

end Papers.arxiv_2208_08488
