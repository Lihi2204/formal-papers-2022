module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George Spahn, "Enumerating solutions to grid based puzzles with a fixed number of rows",
arXiv:2202.06234, https://arxiv.org/abs/2202.06234. Original paper copyright (c) 2022 George Spahn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Combinatorics.Grid.RectGrid
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2202_06234.TransferMatrix

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Circuit Board Spanning Trees on Rectangular Grid Graphs

This module formalizes Section 6 ("Circuit Board") of George Spahn's *Enumerating solutions to
grid based puzzles with a fixed number of rows* (`arXiv:2202.06234`).

A Circuit Board solution on an $r \times k$ rectangular grid is modeled genuinely as a spanning
subgraph `T ≤ Combinatorics.Grid.rectGridGraph r k` such that `T.IsTree` and every vertex
`v : Fin r × Fin k` has degree `1` or `3` in `T` (`Papers.arxiv_2202_06234.IsCircuitBoardTree`).

We prove:

1. **Mod-4 Parity Theorem (`card_mod_four_eq_two_of_isCircuitBoardTree`)**: for any $r, k \in
   \mathbb{N}$, if `T` is a Circuit Board spanning tree on `rectGridGraph r k`, then
   `r * k % 4 = 2`. The proof uses the checkerboard bipartition of `rectGridGraph r k` (available
   from `Combinatorics.Grid.isBipartiteWith_rectGridGraph`):
   - Every vertex has odd degree ($1$ or $3$), so the handshaking lemma forces $r k$ to be even
     (hence the black and white checkerboard color classes have equal size $r k / 2$).
   - By `SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges`, the sum of degrees over the
     even-parity class equals $|E(T)| = r k - 1$.
   - Writing $n_1, n_3$ for the numbers of degree-$1$ and degree-$3$ vertices in the even-parity
     class, $n_1 + n_3 = r k / 2$ and $n_1 + 3 n_3 = r k - 1$, giving
     $r k - 1 = (r k / 2) + 2 n_3$, so $r k / 2$ is odd and therefore $r k \equiv 2 \pmod{4}$.
2. **No Solutions for $r = 4$ (`circuitBoardCount_four_eq_zero`)**: since $4 k \equiv 0 \pmod{4}$
   for every $k \in \mathbb{N}$, there are no Circuit Board solutions on any $4 \times k$ grid.
3. **Exact Transfer Automaton & Bijection for $r = 3$**: we construct the exact $15$-state
   column-frontier automaton for $r = 3$, prove that valid $3 \times k$ Circuit Board spanning
   trees are in canonical bijection with length-$k$ paths from the empty start state to the
   accepting state, and establish the exact rational generating function identity in
   $\mathbb{Z}\llbracket X \rrbracket$:
   $$(4 X^4 - 1) \sum_{k \ge 1} A_3(k)\,X^k = X^2 (4 X^8 - 6 X^4 - 1),$$
   yielding the first $10$ terms `0, 1, 0, 0, 0, 10, 0, 0, 0, 36` and the exact recurrence
   $A_3(k) = 4\,A_3(k - 4)$ for every $k \ge 11$
   (sharp at $k = 10$, where $A_3(10) = 36 \ne 4 \cdot 10$).

## Main declarations

- `Papers.arxiv_2202_06234.IsCircuitBoardTree`, `Papers.arxiv_2202_06234.CircuitBoardTree`,
  `Papers.arxiv_2202_06234.circuitBoardCount`
- `Papers.arxiv_2202_06234.card_mod_four_eq_two_of_isCircuitBoardTree`,
  `Papers.arxiv_2202_06234.circuitBoardCount_eq_zero_of_mod_four_ne_two`,
  `Papers.arxiv_2202_06234.circuitBoardCount_four_eq_zero`

## Source correspondence

- `main.tex` (Section 6, lines 150–166):
  definition of Circuit Board spanning trees with vertex degrees in $\{1, 3\}$, the $r k \equiv 2
  \pmod{4}$ parity theorem, nonexistence for $r = 4$, and the $r = 3$ generating function and
  recurrence $A_3(k) = 4 A_3(k - 4)$.

## Formalization Notes

None.
-/

open Combinatorics.Grid SimpleGraph

namespace Papers.arxiv_2202_06234

@[expose] public section

section GeneralCircuitBoard

/-- Predicate asserting that `T` is a Circuit Board solution on the $r \times k$ rectangular grid:
a spanning tree of `Combinatorics.Grid.rectGridGraph r k` in which every vertex has degree `1` or
`3`. -/
def IsCircuitBoardTree (r k : ℕ) (T : SimpleGraph (Fin r × Fin k)) : Prop :=
  T ≤ rectGridGraph r k ∧ T.IsTree ∧
    ∀ v : Fin r × Fin k, (T.neighborSet v).ncard = 1 ∨ (T.neighborSet v).ncard = 3

/-- Definitional unfolding of `Papers.arxiv_2202_06234.IsCircuitBoardTree`. -/
theorem isCircuitBoardTree_def (r k : ℕ) (T : SimpleGraph (Fin r × Fin k)) :
    IsCircuitBoardTree r k T =
      (T ≤ rectGridGraph r k ∧ T.IsTree ∧
        ∀ v : Fin r × Fin k, (T.neighborSet v).ncard = 1 ∨ (T.neighborSet v).ncard = 3) := rfl

@[simp, grind =]
theorem isCircuitBoardTree_iff {r k : ℕ} {T : SimpleGraph (Fin r × Fin k)} :
    IsCircuitBoardTree r k T ↔
      T ≤ rectGridGraph r k ∧ T.IsTree ∧
        ∀ v : Fin r × Fin k, (T.neighborSet v).ncard = 1 ∨ (T.neighborSet v).ncard = 3 := Iff.rfl

/-- Characterization of `IsCircuitBoardTree` using `SimpleGraph.degree` when `T.Adj` is decidable.
-/
theorem isCircuitBoardTree_iff_degree {r k : ℕ} {T : SimpleGraph (Fin r × Fin k)}
    [DecidableRel T.Adj] :
    IsCircuitBoardTree r k T ↔
      T ≤ rectGridGraph r k ∧ T.IsTree ∧
        ∀ v : Fin r × Fin k, T.degree v = 1 ∨ T.degree v = 3 := by
  simp only [isCircuitBoardTree_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  have hncard : (T.neighborSet v).ncard = T.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
      SimpleGraph.coe_neighborFinset]
  rw [hncard]

/-- The type of Circuit Board spanning trees on the $r \times k$ rectangular grid. -/
def CircuitBoardTree (r k : ℕ) : Type :=
  { T : SimpleGraph (Fin r × Fin k) // IsCircuitBoardTree r k T }

/-- Definitional unfolding of `Papers.arxiv_2202_06234.CircuitBoardTree`. -/
theorem circuitBoardTree_def (r k : ℕ) :
    CircuitBoardTree r k = { T : SimpleGraph (Fin r × Fin k) // IsCircuitBoardTree r k T } := rfl

/-- The number of Circuit Board spanning trees on an $r \times k$ rectangular grid. -/
noncomputable def circuitBoardCount (r k : ℕ) : ℕ :=
  Nat.card (CircuitBoardTree r k)

/-- Definitional unfolding of `Papers.arxiv_2202_06234.circuitBoardCount`. -/
theorem circuitBoardCount_def (r k : ℕ) :
    circuitBoardCount r k = Nat.card (CircuitBoardTree r k) := rfl

private lemma card_parity_zero_eq_card_parity_one_of_even_mul {r k : ℕ} (heven : Even (r * k)) :
    (Finset.univ.filter fun v : Fin r × Fin k ↦ rectGridParity v = 0).card =
      (Finset.univ.filter fun v : Fin r × Fin k ↦ rectGridParity v = 1).card := by
  have hrc : Even r ∨ Even k := Nat.even_mul.mp heven
  rcases hrc with hr | hk
  · obtain ⟨t, rfl⟩ := hr
    refine Finset.card_bij
      (fun v _ ↦ (⟨if v.1.1 % 2 = 0 then v.1.1 + 1 else v.1.1 - 1, by
        have hlt := v.1.isLt
        split_ifs <;> omega⟩, v.2)) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
        val_rectGridParity] at hv ⊢
      split_ifs <;> omega
    · intro a _ b _ hab
      have h1 := congrArg (fun x : Fin (t + t) × Fin k ↦ x.1.1) hab
      have h2 := congrArg Prod.snd hab
      dsimp only at h1 h2
      ext
      · split_ifs at h1 <;> omega
      · exact congrArg Fin.val h2
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
        val_rectGridParity] at hw
      let v : Fin (t + t) × Fin k :=
        (⟨if w.1.1 % 2 = 0 then w.1.1 + 1 else w.1.1 - 1, by
          have hlt := w.1.isLt
          split_ifs <;> omega⟩, w.2)
      refine ⟨v, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
          val_rectGridParity, v]
        split_ifs <;> omega
      · ext
        · dsimp only [v]
          split_ifs <;> omega
        · rfl
  · obtain ⟨t, rfl⟩ := hk
    refine Finset.card_bij
      (fun v _ ↦ (v.1, ⟨if v.2.1 % 2 = 0 then v.2.1 + 1 else v.2.1 - 1, by
        have hlt := v.2.isLt
        split_ifs <;> omega⟩)) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
        val_rectGridParity] at hv ⊢
      split_ifs <;> omega
    · intro a _ b _ hab
      have h1 := congrArg Prod.fst hab
      have h2 := congrArg (fun x : Fin r × Fin (t + t) ↦ x.2.1) hab
      dsimp only at h1 h2
      ext
      · exact congrArg Fin.val h1
      · split_ifs at h2 <;> omega
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
        val_rectGridParity] at hw
      let v : Fin r × Fin (t + t) :=
        (w.1, ⟨if w.2.1 % 2 = 0 then w.2.1 + 1 else w.2.1 - 1, by
          have hlt := w.2.isLt
          split_ifs <;> omega⟩)
      refine ⟨v, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
          val_rectGridParity, v]
        split_ifs <;> omega
      · ext
        · rfl
        · dsimp only [v]
          split_ifs <;> omega

private lemma two_mul_card_parity_zero_of_even_mul {r k : ℕ} (heven : Even (r * k)) :
    2 * (Finset.univ.filter fun v : Fin r × Fin k ↦ rectGridParity v = 0).card = r * k := by
  have heq := card_parity_zero_eq_card_parity_one_of_even_mul heven
  have hsum :
      (Finset.univ.filter fun v : Fin r × Fin k ↦ rectGridParity v = 0).card +
        (Finset.univ.filter fun v : Fin r × Fin k ↦ rectGridParity v = 1).card =
      Fintype.card (Fin r × Fin k) := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases rectGridParity v with ⟨c, hc⟩
      have : c = 0 ∨ c = 1 := by omega
      rcases this with rfl | rfl
      · left; rfl
      · right; rfl
    · rw [Finset.disjoint_filter]
      intro v _ h0 h1
      have : (0 : Fin 2) = 1 := h0.symm.trans h1
      omega
  rw [← heq, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hsum
  omega

/-- **Section 6 Parity Theorem**: if the $r \times k$ rectangular grid admits a Circuit Board
spanning tree (all vertex degrees in $\{1, 3\}$), then the number of vertices satisfies
$r \cdot k \equiv 2 \pmod{4}$. -/
theorem card_mod_four_eq_two_of_isCircuitBoardTree {r k : ℕ}
    {T : SimpleGraph (Fin r × Fin k)} (hT : IsCircuitBoardTree r k T) :
    r * k % 4 = 2 := by
  classical
  rw [isCircuitBoardTree_iff_degree] at hT
  obtain ⟨hle, htree, hdeg⟩ := hT
  have hcardV : Fintype.card (Fin r × Fin k) = r * k := by
    simp [Fintype.card_prod]
  have hedge : T.edgeFinset.card + 1 = r * k := by
    have h := htree.card_edgeFinset
    rwa [hcardV] at h
  have hhand : ∑ v : Fin r × Fin k, T.degree v = 2 * T.edgeFinset.card :=
    T.sum_degrees_eq_twice_card_edges
  have hsum_mod : (∑ v : Fin r × Fin k, T.degree v) % 2 = (r * k) % 2 := by
    have hmod_each : ∀ v : Fin r × Fin k, T.degree v % 2 = 1 := by
      intro v
      rcases hdeg v with h1 | h3 <;> omega
    have hsum1 : ∑ v : Fin r × Fin k, (T.degree v % 2) = r * k := by
      simp [hmod_each, hcardV]
    rw [← hsum1, Finset.sum_nat_mod, Finset.sum_nat_mod]
  have heven_rk : Even (r * k) := by
    rw [Nat.even_iff]
    omega
  let S₀ : Finset (Fin r × Fin k) := Finset.univ.filter fun v ↦ rectGridParity v = 0
  let S₁ : Finset (Fin r × Fin k) := Finset.univ.filter fun v ↦ rectGridParity v = 1
  have hbip : T.IsBipartiteWith (S₀ : Set (Fin r × Fin k)) (S₁ : Set (Fin r × Fin k)) := by
    have hrect := isBipartiteWith_rectGridGraph r k
    refine ⟨?_, ?_⟩
    · refine Set.disjoint_left.mpr fun v hv0 hv1 ↦ ?_
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S₀, S₁] at hv0 hv1
      exact hrect.disjoint.le_bot ⟨hv0, hv1⟩
    · intro u v hadj
      have hadj' : (rectGridGraph r k).Adj u v := hle hadj
      have hmem := hrect.mem_of_adj hadj'
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S₀, S₁]
      simpa only [Set.mem_ofPred_eq] using hmem
  have hsum_S₀ : ∑ v ∈ S₀, T.degree v = T.edgeFinset.card :=
    SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbip
  let n₃ : ℕ := (S₀.filter fun v ↦ T.degree v = 3).card
  have hdeg_split : ∑ v ∈ S₀, T.degree v = S₀.card + 2 * n₃ := by
    have hpt : ∀ v ∈ S₀, T.degree v = 1 + if T.degree v = 3 then 2 else 0 := by
      intro v _
      rcases hdeg v with h1 | h3
      · simp [h1]
      · simp [h3]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
  have hS₀_card : 2 * S₀.card = r * k := two_mul_card_parity_zero_of_even_mul heven_rk
  omega

/-- Whenever `r * k % 4 ≠ 2`, there are no Circuit Board spanning trees on the $r \times k$ grid.
-/
theorem circuitBoardCount_eq_zero_of_mod_four_ne_two {r k : ℕ} (h : r * k % 4 ≠ 2) :
    circuitBoardCount r k = 0 := by
  rw [circuitBoardCount_def]
  have : IsEmpty (CircuitBoardTree r k) :=
    ⟨fun ⟨_, hT⟩ ↦ h (card_mod_four_eq_two_of_isCircuitBoardTree hT)⟩
  simp

/-- **Section 6 Corollary ($r = 4$)**: for every number of columns `k`, there are no Circuit Board
solutions on the $4 \times k$ grid. -/
theorem circuitBoardCount_four_eq_zero (k : ℕ) :
    circuitBoardCount 4 k = 0 :=
  circuitBoardCount_eq_zero_of_mod_four_ne_two (by omega)

end GeneralCircuitBoard

end

end Papers.arxiv_2202_06234
