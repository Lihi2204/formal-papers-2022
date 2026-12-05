module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Y. Chan, K. Morgan, J. Ugon, "Exact
   Counts of $C_{4}$s in Blow-Up Graphs", arXiv:2207.13007 (v1), https://arxiv.org/abs/2207.13007.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2207_13007.Basic
public import Papers.arxiv_2207_13007.LexProdCount

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nested Blow-Ups of $C_4$: Non-Edge Count and Exact Induced $C_4$ Count (Theorem 1)

This file establishes the base invariants of `cycleGraph 4`, the edge and non-edge formulas for
its iterated nested blow-up `nestedBlowup (cycleGraph 4) N` (Lemma 1), the exact induced $4$-cycle
recurrence on `nestedBlowup (cycleGraph 4) N`, and the exact closed-form solution for the number of
induced $4$-cycles in `nestedBlowup (cycleGraph 4) N` (Theorem 1).

## Main declarations

- `Papers.arxiv_2207_13007.card_edgeFinset_cycleGraph_four`,
  `Papers.arxiv_2207_13007.nonEdgeCount_cycleGraph_four`,
  `Papers.arxiv_2207_13007.inducedCycleFourCount_cycleGraph_four`,
  `Papers.arxiv_2207_13007.inducedPathThreeCount_cycleGraph_four`: base counts for $C_4$.
- `Papers.arxiv_2207_13007.card_edgeFinset_nestedBlowup_cycleGraph_four`: edge count of the
  level-`N` nested blow-up of $C_4$.
- `Papers.arxiv_2207_13007.nonEdgeCount_nestedBlowup_cycleGraph_four_sub`,
  `Papers.arxiv_2207_13007.six_mul_nonEdgeCount_nestedBlowup_cycleGraph_four`,
  `Papers.arxiv_2207_13007.nonEdgeCount_nestedBlowup_cycleGraph_four_rat`: non-edge count
  formulas for the nested blow-up of $C_4$ (Lemma 1).
- `Papers.arxiv_2207_13007.cycleFourCountFormula`,
  `Papers.arxiv_2207_13007.cycleFourCountFormula_eq_sum`,
  `Papers.arxiv_2207_13007.five_thousand_six_hundred_seventy_mul_cycleFourCountFormula`,
  `Papers.arxiv_2207_13007.cycleFourCountFormula_rat`: algebraic recurrence and closed forms.
- `Papers.arxiv_2207_13007.inducedCycleFourCount_nestedBlowup_cycleGraph_four_succ`,
  `Papers.arxiv_2207_13007.inducedCycleFourCount_nestedBlowup_cycleGraph_four_eq_formula`,
  `Papers.arxiv_2207_13007.theorem1_cycleGraph_four`,
  `Papers.arxiv_2207_13007.theorem1_cycleGraph_four_rat`: exact induced $4$-cycle recurrence and
  Theorem 1 closed-form counts for `nestedBlowup (cycleGraph 4) N`.
- `Papers.arxiv_2207_13007.theorem1_statement_typo_counterexample`: disproof at `N = 0` of the
  transcribed display formula in the statement of Theorem 1.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.13007v1`), Section 3
(`Exact Counts`, lines 194–440):
- Base values $n_0 = 4$, $m_0^c = 2$, $T_0 = 1$ (line 195).
- Lemma 1 (lines 199–223): `nonEdgeCount_nestedBlowup_cycleGraph_four_sub`,
  `six_mul_nonEdgeCount_nestedBlowup_cycleGraph_four`, and
  `nonEdgeCount_nestedBlowup_cycleGraph_four_rat`.
- Theorem 1 recurrence and algebraic proof (lines 234–440): `cycleFourCountFormula`,
  `cycleFourCountFormula_eq_sum` (line 385), Equations (1)–(3) for $Q_N, R_N, S_N$
  (lines 393–431), and the final closed form (line 438) in
  `five_thousand_six_hundred_seventy_mul_cycleFourCountFormula` and `cycleFourCountFormula_rat`.
-/

namespace Papers.arxiv_2207_13007

open SimpleGraph Finset

public section

section BaseInvariants

/-- The $4$-cycle `cycleGraph 4` has exactly $4$ edges. -/
theorem card_edgeFinset_cycleGraph_four : (cycleGraph 4).edgeFinset.card = 4 := by
  decide

/-- The $4$-cycle `cycleGraph 4` has exactly $2$ non-edges. -/
theorem nonEdgeCount_cycleGraph_four : nonEdgeCount (cycleGraph 4) = 2 := by
  rw [nonEdgeCount_eq_choose_sub, card_edgeFinset_cycleGraph_four, Fintype.card_fin]
  decide

/-- The $4$-cycle `cycleGraph 4` contains $1$ unlabeled induced copy of itself. -/
theorem inducedCycleFourCount_cycleGraph_four : inducedCycleFourCount (cycleGraph 4) = 1 := by
  rw [inducedCycleFourCount_def]
  exact inducedSubgraphCopyCount_self (cycleGraph 4)

private lemma card_aut_pathGraph_three : Nat.card (pathGraph 3 ≃g pathGraph 3) = 2 := by
  have he : (pathGraph 3 ≃g pathGraph 3) ≃
      {f : Fin 3 → Fin 3 // Function.Injective f ∧
        ∀ a b : Fin 3, (pathGraph 3).Adj (f a) (f b) ↔ (pathGraph 3).Adj a b} :=
    { toFun := fun e ↦ ⟨e, e.injective, fun a b ↦ e.map_rel_iff'⟩
      invFun := fun f ↦
        { toEquiv := Equiv.ofBijective f.1 (Finite.injective_iff_bijective.mp f.2.1)
          map_rel_iff' := fun {a b} ↦ f.2.2 a b }
      left_inv := fun _ ↦ RelIso.ext fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [Nat.card_congr he, Nat.card_eq_fintype_card]
  decide

private lemma card_emb_pathGraph_three_cycleGraph_four :
    Nat.card (pathGraph 3 ↪g cycleGraph 4) = 8 := by
  have he : (pathGraph 3 ↪g cycleGraph 4) ≃
      {f : Fin 3 → Fin 4 // Function.Injective f ∧
        ∀ a b : Fin 3, (cycleGraph 4).Adj (f a) (f b) ↔ (pathGraph 3).Adj a b} :=
    { toFun := fun e ↦ ⟨e, e.injective, fun a b ↦ e.map_rel_iff⟩
      invFun := fun f ↦ ⟨⟨f.1, f.2.1⟩, f.2.2 _ _⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr he, Nat.card_eq_fintype_card]
  decide

/-- The $4$-cycle `cycleGraph 4` contains exactly $4$ unlabeled induced copies of `pathGraph 3`. -/
theorem inducedPathThreeCount_cycleGraph_four : inducedPathThreeCount (cycleGraph 4) = 4 := by
  rw [inducedPathThreeCount_def]
  have hmul := inducedSubgraphCopyCount_mul_card_aut (cycleGraph 4) (pathGraph 3)
  rw [card_aut_pathGraph_three, card_emb_pathGraph_three_cycleGraph_four] at hmul
  omega

end BaseInvariants

section NestedBlowupNonEdges

private lemma card_nestedBlowupVert_fin_four (N : ℕ) :
    Fintype.card (NestedBlowupVert (Fin 4) N) = 4 ^ (N + 1) := by
  rw [card_nestedBlowupVert, Fintype.card_fin]

private lemma three_mul_sum_four_pow :
    ∀ m : ℕ, 3 * ∑ i ∈ Finset.range m, 4 ^ i = 4 ^ m - 1
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, mul_add, three_mul_sum_four_pow m]
    have h1 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
    have h4 : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
    omega

private lemma two_mul_choose_two : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1)
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, two_mul_choose_two (m + 1)]
    have h1 : m + 1 - 1 = m := by omega
    have h2 : m + 2 - 1 = m + 1 := by omega
    rw [h1, h2]
    ring

/-- The edge count of the level-`N` nested blow-up of `cycleGraph 4` is
$4^{N+1} \sum_{i=0}^N 4^i$. -/
theorem card_edgeFinset_nestedBlowup_cycleGraph_four (N : ℕ) :
    (nestedBlowup (cycleGraph 4) N).edgeFinset.card =
      4 ^ (N + 1) * ∑ i ∈ Finset.range (N + 1), 4 ^ i := by
  induction N with
  | zero =>
    change (cycleGraph 4).edgeFinset.card = 4 ^ 1 * ∑ i ∈ Finset.range 1, 4 ^ i
    rw [card_edgeFinset_cycleGraph_four]
    norm_num
  | succ N ih =>
    have hstep : (nestedBlowup (cycleGraph 4) (N + 1)).edgeFinset.card =
        Fintype.card (NestedBlowupVert (Fin 4) N) ^ 2 * (cycleGraph 4).edgeFinset.card +
          Fintype.card (Fin 4) * (nestedBlowup (cycleGraph 4) N).edgeFinset.card :=
      card_edgeFinset_lexProd (cycleGraph 4) (nestedBlowup (cycleGraph 4) N)
    rw [hstep, card_nestedBlowupVert_fin_four, card_edgeFinset_cycleGraph_four,
      Fintype.card_fin, ih, Finset.sum_range_succ _ (N + 1)]
    ring

/-- The non-edge count of the level-`N` nested blow-up of `cycleGraph 4` expressed as total vertex
pairs minus edges: $\binom{4^{N+1}}{2} - 4^{N+1} \sum_{i=0}^N 4^i$. -/
theorem nonEdgeCount_nestedBlowup_cycleGraph_four_sub (N : ℕ) :
    nonEdgeCount (nestedBlowup (cycleGraph 4) N) =
      (4 ^ (N + 1)).choose 2 - 4 ^ (N + 1) * ∑ i ∈ Finset.range (N + 1), 4 ^ i := by
  rw [nonEdgeCount_eq_choose_sub, card_nestedBlowupVert_fin_four,
    card_edgeFinset_nestedBlowup_cycleGraph_four]

/-- Cleared-denominator closed form for the non-edge count of the level-`N` nested blow-up of
`cycleGraph 4`: $6 m_N^c = 4^{N+1}(4^{N+1} - 1)$. -/
theorem six_mul_nonEdgeCount_nestedBlowup_cycleGraph_four (N : ℕ) :
    6 * nonEdgeCount (nestedBlowup (cycleGraph 4) N) =
      4 ^ (N + 1) * (4 ^ (N + 1) - 1) := by
  have hadd := card_edgeFinset_add_nonEdgeCount (nestedBlowup (cycleGraph 4) N)
  rw [card_nestedBlowupVert_fin_four, card_edgeFinset_nestedBlowup_cycleGraph_four] at hadd
  have hchoose := two_mul_choose_two (4 ^ (N + 1))
  have hgeom := three_mul_sum_four_pow (N + 1)
  have h3edge : 3 * (4 ^ (N + 1) * ∑ i ∈ Finset.range (N + 1), 4 ^ i) =
      4 ^ (N + 1) * (4 ^ (N + 1) - 1) := by
    calc 3 * (4 ^ (N + 1) * ∑ i ∈ Finset.range (N + 1), 4 ^ i)
        = 4 ^ (N + 1) * (3 * ∑ i ∈ Finset.range (N + 1), 4 ^ i) := by ring
      _ = 4 ^ (N + 1) * (4 ^ (N + 1) - 1) := by rw [hgeom]
  have h6add : 6 * (4 ^ (N + 1) * ∑ i ∈ Finset.range (N + 1), 4 ^ i) +
      6 * nonEdgeCount (nestedBlowup (cycleGraph 4) N) =
      3 * (4 ^ (N + 1) * (4 ^ (N + 1) - 1)) := by
    calc 6 * (4 ^ (N + 1) * ∑ i ∈ Finset.range (N + 1), 4 ^ i) +
            6 * nonEdgeCount (nestedBlowup (cycleGraph 4) N)
        = 3 * (2 * (4 ^ (N + 1) * ∑ i ∈ Finset.range (N + 1), 4 ^ i +
            nonEdgeCount (nestedBlowup (cycleGraph 4) N))) := by ring
      _ = 3 * (2 * (4 ^ (N + 1)).choose 2) := by rw [hadd]
      _ = 3 * (4 ^ (N + 1) * (4 ^ (N + 1) - 1)) := by rw [hchoose]
  have h6edge : 6 * (4 ^ (N + 1) * ∑ i ∈ Finset.range (N + 1), 4 ^ i) =
      2 * (4 ^ (N + 1) * (4 ^ (N + 1) - 1)) := by
    calc 6 * (4 ^ (N + 1) * ∑ i ∈ Finset.range (N + 1), 4 ^ i)
        = 2 * (3 * (4 ^ (N + 1) * ∑ i ∈ Finset.range (N + 1), 4 ^ i)) := by ring
      _ = 2 * (4 ^ (N + 1) * (4 ^ (N + 1) - 1)) := by rw [h3edge]
  omega

/-- Rational closed form for the non-edge count of the level-`N` nested blow-up of `cycleGraph 4`:
$m_N^c = \frac{4^{N+1}(4^{N+1} - 1)}{6}$. -/
theorem nonEdgeCount_nestedBlowup_cycleGraph_four_rat (N : ℕ) :
    (nonEdgeCount (nestedBlowup (cycleGraph 4) N) : ℚ) =
      (4 : ℚ) ^ (N + 1) * ((4 : ℚ) ^ (N + 1) - 1) / 6 := by
  have h1 : 1 ≤ 4 ^ (N + 1) := Nat.one_le_pow (N + 1) 4 (by decide)
  have h6 : ((6 * nonEdgeCount (nestedBlowup (cycleGraph 4) N) : ℕ) : ℚ) =
      ((4 ^ (N + 1) * (4 ^ (N + 1) - 1) : ℕ) : ℚ) :=
    congr_arg Nat.cast (six_mul_nonEdgeCount_nestedBlowup_cycleGraph_four N)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one,
    Nat.cast_ofNat] at h6
  linarith

end NestedBlowupNonEdges

section CycleFourRecurrenceAndClosedForm

/-- Recursive formula for the count of unlabeled induced $4$-cycles in the level-`N` nested
blow-up of `cycleGraph 4`: $T_0 = 1$ and
$T_{N+1} = 4 T_N + (4^{N+1})^4 + 4 m_N^c (4^{N+1})^2 + 4 (m_N^c)^2$. -/
@[expose] noncomputable def cycleFourCountFormula : (N : ℕ) → ℕ
  | 0 => 1
  | N + 1 =>
    4 * cycleFourCountFormula N + (4 ^ (N + 1)) ^ 4 +
      4 * nonEdgeCount (nestedBlowup (cycleGraph 4) N) * (4 ^ (N + 1)) ^ 2 +
      4 * nonEdgeCount (nestedBlowup (cycleGraph 4) N) ^ 2

/-- Base case `cycleFourCountFormula 0 = 1`. -/
@[simp]
theorem cycleFourCountFormula_zero : cycleFourCountFormula 0 = 1 := rfl

/-- Recursive step for `cycleFourCountFormula (N + 1)`. -/
@[simp]
theorem cycleFourCountFormula_succ (N : ℕ) :
    cycleFourCountFormula (N + 1) =
      4 * cycleFourCountFormula N + (4 ^ (N + 1)) ^ 4 +
        4 * nonEdgeCount (nestedBlowup (cycleGraph 4) N) * (4 ^ (N + 1)) ^ 2 +
        4 * nonEdgeCount (nestedBlowup (cycleGraph 4) N) ^ 2 := rfl

private def cycleFourSumQ (N : ℕ) : ℕ :=
  4 ^ N * ∑ i ∈ Finset.range (N + 1), 4 ^ (3 * i)

private noncomputable def cycleFourSumR (N : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 N,
    4 ^ (N + i + 1) * nonEdgeCount (nestedBlowup (cycleGraph 4) (i - 1))

private noncomputable def cycleFourSumS (N : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 N,
    4 ^ i * nonEdgeCount (nestedBlowup (cycleGraph 4) (N - i)) ^ 2

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ i ∈ Finset.Icc 1 N, f i = ∑ j ∈ Finset.range N, f (j + 1) := by
  symm
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ h
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _
    rfl

private lemma cycleFourSumR_eq_sum_range (N : ℕ) :
    cycleFourSumR N =
      ∑ j ∈ Finset.range N,
        4 ^ (N + j + 2) * nonEdgeCount (nestedBlowup (cycleGraph 4) j) := by
  unfold cycleFourSumR
  rw [sum_Icc_one_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : N + (j + 1) + 1 = N + j + 2 := by omega
  rw [hexp, Nat.add_sub_cancel]

private lemma cycleFourSumS_eq_sum_range (N : ℕ) :
    cycleFourSumS N =
      ∑ k ∈ Finset.range N,
        4 ^ (N - k) * nonEdgeCount (nestedBlowup (cycleGraph 4) k) ^ 2 := by
  unfold cycleFourSumS
  symm
  refine Finset.sum_bij (fun k _ ↦ N - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k₁ hk₁ k₂ hk₂ h
    rw [Finset.mem_range] at hk₁ hk₂
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact ⟨N - i, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    rw [Finset.mem_range] at hk
    have hsub : N - (N - k) = k := by omega
    rw [hsub]

private lemma cycleFourSumQ_succ (N : ℕ) :
    cycleFourSumQ (N + 1) = 4 * cycleFourSumQ N + (4 ^ (N + 1)) ^ 4 := by
  unfold cycleFourSumQ
  rw [Finset.sum_range_succ]
  ring

private lemma cycleFourSumR_succ (N : ℕ) :
    cycleFourSumR (N + 1) =
      4 * cycleFourSumR N +
        4 * nonEdgeCount (nestedBlowup (cycleGraph 4) N) * (4 ^ (N + 1)) ^ 2 := by
  rw [cycleFourSumR_eq_sum_range, cycleFourSumR_eq_sum_range, Finset.sum_range_succ,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : N + 1 + j + 2 = (N + j + 2) + 1 := by omega
    rw [hexp]
    ring
  · ring

private lemma cycleFourSumS_succ (N : ℕ) :
    cycleFourSumS (N + 1) =
      4 * cycleFourSumS N + 4 * nonEdgeCount (nestedBlowup (cycleGraph 4) N) ^ 2 := by
  rw [cycleFourSumS_eq_sum_range, cycleFourSumS_eq_sum_range, Finset.sum_range_succ,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hsub : N + 1 - k = (N - k) + 1 := by omega
    rw [hsub]
    ring
  · simp

/-- Finite-sum expansion $T_N = Q_N + R_N + S_N$ decomposing `cycleFourCountFormula N` into the
four-blob geometric sum, the three-blob non-edge sum, and the two-blob squared non-edge sum. -/
theorem cycleFourCountFormula_eq_sum (N : ℕ) :
    cycleFourCountFormula N =
      4 ^ N * ∑ i ∈ Finset.range (N + 1), 4 ^ (3 * i) +
        (∑ i ∈ Finset.Icc 1 N,
          4 ^ (N + i + 1) * nonEdgeCount (nestedBlowup (cycleGraph 4) (i - 1))) +
        ∑ i ∈ Finset.Icc 1 N,
          4 ^ i * nonEdgeCount (nestedBlowup (cycleGraph 4) (N - i)) ^ 2 := by
  change cycleFourCountFormula N = cycleFourSumQ N + cycleFourSumR N + cycleFourSumS N
  induction N with
  | zero =>
    simp [cycleFourSumQ, cycleFourSumR, cycleFourSumS]
  | succ N ih =>
    rw [cycleFourCountFormula_succ, ih, cycleFourSumQ_succ, cycleFourSumR_succ, cycleFourSumS_succ]
    ring

private lemma sum_four_pow_mul_rat (d m : ℕ) (hd : (4 : ℚ) ^ d ≠ 1) :
    ∑ i ∈ Finset.range m, (4 : ℚ) ^ (d * i) =
      ((4 : ℚ) ^ (d * m) - 1) / ((4 : ℚ) ^ d - 1) := by
  calc ∑ i ∈ Finset.range m, (4 : ℚ) ^ (d * i)
      = ∑ i ∈ Finset.range m, ((4 : ℚ) ^ d) ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_mul]
    _ = (((4 : ℚ) ^ d) ^ m - 1) / ((4 : ℚ) ^ d - 1) := geom_sum_eq hd m
    _ = ((4 : ℚ) ^ (d * m) - 1) / ((4 : ℚ) ^ d - 1) := by rw [← pow_mul]

private lemma cycleFourSumQ_rat (N : ℕ) :
    (cycleFourSumQ N : ℚ) = (4 : ℚ) ^ N / 63 * (64 * (4 : ℚ) ^ (3 * N) - 1) := by
  unfold cycleFourSumQ
  push_cast
  rw [sum_four_pow_mul_rat 3 (N + 1) (by norm_num)]
  have hexp : (4 : ℚ) ^ (3 * (N + 1)) = 64 * (4 : ℚ) ^ (3 * N) := by
    rw [show 3 * (N + 1) = 3 * N + 3 by omega, pow_add]
    ring
  rw [hexp]
  ring

private lemma cycleFourSumR_rat (N : ℕ) :
    (cycleFourSumR N : ℚ) =
      (4 : ℚ) ^ (N + 1) / 1890 *
        (320 * (4 : ℚ) ^ (3 * N) - 336 * (4 : ℚ) ^ (2 * N) + 16) := by
  rw [cycleFourSumR_eq_sum_range]
  push_cast
  have hterm : ∀ j ∈ Finset.range N,
      (4 : ℚ) ^ (N + j + 2) * (nonEdgeCount (nestedBlowup (cycleGraph 4) j) : ℚ) =
        (4 : ℚ) ^ (N + 1) / 6 * (64 * (4 : ℚ) ^ (3 * j) - 16 * (4 : ℚ) ^ (2 * j)) := by
    intro j _
    rw [nonEdgeCount_nestedBlowup_cycleGraph_four_rat]
    have hp1 : (4 : ℚ) ^ (N + j + 2) = 4 * (4 : ℚ) ^ (N + 1) * (4 : ℚ) ^ j := by
      rw [show N + j + 2 = (N + 1) + j + 1 by omega, pow_add, pow_add]
      ring
    have hp2 : (4 : ℚ) ^ (j + 1) = 4 * (4 : ℚ) ^ j := by
      rw [pow_succ]
      ring
    have hp3 : (4 : ℚ) ^ (3 * j) = ((4 : ℚ) ^ j) ^ 3 := by
      rw [mul_comm, pow_mul]
    have hp2' : (4 : ℚ) ^ (2 * j) = ((4 : ℚ) ^ j) ^ 2 := by
      rw [mul_comm, pow_mul]
    rw [hp1, hp2, hp3, hp2']
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_four_pow_mul_rat 3 N (by norm_num),
    sum_four_pow_mul_rat 2 N (by norm_num)]
  ring

private lemma cycleFourSumS_rat (N : ℕ) :
    (cycleFourSumS N : ℚ) =
      (4 : ℚ) ^ (N + 1) / 2835 *
        (80 * (4 : ℚ) ^ (3 * N) - 168 * (4 : ℚ) ^ (2 * N) + 105 * (4 : ℚ) ^ N - 17) := by
  rw [cycleFourSumS_eq_sum_range]
  push_cast
  have hterm : ∀ k ∈ Finset.range N,
      (4 : ℚ) ^ (N - k) * (nonEdgeCount (nestedBlowup (cycleGraph 4) k) : ℚ) ^ 2 =
        (4 : ℚ) ^ (N + 1) / 9 *
          (16 * (4 : ℚ) ^ (3 * k) - 8 * (4 : ℚ) ^ (2 * k) + (4 : ℚ) ^ k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [nonEdgeCount_nestedBlowup_cycleGraph_four_rat]
    have hprod : (4 : ℚ) ^ (N - k) * ((4 : ℚ) ^ (k + 1)) ^ 2 =
        4 * (4 : ℚ) ^ (N + 1) * (4 : ℚ) ^ k := by
      calc (4 : ℚ) ^ (N - k) * ((4 : ℚ) ^ (k + 1)) ^ 2
          = (4 : ℚ) ^ (N - k) * (4 : ℚ) ^ ((k + 1) * 2) := by rw [← pow_mul]
        _ = (4 : ℚ) ^ ((N - k) + (k + 1) * 2) := by rw [← pow_add]
        _ = (4 : ℚ) ^ ((N + 1) + k + 1) := by
          congr 1
          omega
        _ = 4 * (4 : ℚ) ^ (N + 1) * (4 : ℚ) ^ k := by
          rw [pow_add, pow_add]
          ring
    have hp1 : (4 : ℚ) ^ (k + 1) = 4 * (4 : ℚ) ^ k := by
      rw [pow_succ]
      ring
    have hp3 : (4 : ℚ) ^ (3 * k) = ((4 : ℚ) ^ k) ^ 3 := by
      rw [mul_comm, pow_mul]
    have hp2 : (4 : ℚ) ^ (2 * k) = ((4 : ℚ) ^ k) ^ 2 := by
      rw [mul_comm, pow_mul]
    calc (4 : ℚ) ^ (N - k) * ((4 : ℚ) ^ (k + 1) * ((4 : ℚ) ^ (k + 1) - 1) / 6) ^ 2
        = ((4 : ℚ) ^ (N - k) * ((4 : ℚ) ^ (k + 1)) ^ 2) *
            (((4 : ℚ) ^ (k + 1) - 1) ^ 2 / 36) := by ring
      _ = (4 * (4 : ℚ) ^ (N + 1) * (4 : ℚ) ^ k) *
            ((4 * (4 : ℚ) ^ k - 1) ^ 2 / 36) := by rw [hprod, hp1]
      _ = (4 : ℚ) ^ (N + 1) / 9 *
            (16 * ((4 : ℚ) ^ k) ^ 3 - 8 * ((4 : ℚ) ^ k) ^ 2 + (4 : ℚ) ^ k) := by ring
      _ = (4 : ℚ) ^ (N + 1) / 9 *
            (16 * (4 : ℚ) ^ (3 * k) - 8 * (4 : ℚ) ^ (2 * k) + (4 : ℚ) ^ k) := by
          rw [← hp3, ← hp2]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsplit : (∑ k ∈ Finset.range N,
        (16 * (4 : ℚ) ^ (3 * k) - 8 * (4 : ℚ) ^ (2 * k) + (4 : ℚ) ^ k)) =
      16 * (∑ k ∈ Finset.range N, (4 : ℚ) ^ (3 * k)) -
        8 * (∑ k ∈ Finset.range N, (4 : ℚ) ^ (2 * k)) +
        ∑ k ∈ Finset.range N, (4 : ℚ) ^ (1 * k) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [one_mul]
  rw [hsplit, sum_four_pow_mul_rat 3 N (by norm_num), sum_four_pow_mul_rat 2 N (by norm_num),
    sum_four_pow_mul_rat 1 N (by norm_num)]
  simp only [one_mul, pow_one]
  ring

/-- Exact rational closed form for `cycleFourCountFormula N`:
$T_N = \frac{4^N}{5670}(10240 \cdot 4^{3N} - 5376 \cdot 4^{2N} + 840 \cdot 4^N - 34)$. -/
theorem cycleFourCountFormula_rat (N : ℕ) :
    (cycleFourCountFormula N : ℚ) =
      (4 : ℚ) ^ N / 5670 *
        (10240 * (4 : ℚ) ^ (3 * N) - 5376 * (4 : ℚ) ^ (2 * N) + 840 * (4 : ℚ) ^ N - 34) := by
  have hsum : cycleFourCountFormula N = cycleFourSumQ N + cycleFourSumR N + cycleFourSumS N :=
    cycleFourCountFormula_eq_sum N
  have hcast : (cycleFourCountFormula N : ℚ) =
      (cycleFourSumQ N : ℚ) + (cycleFourSumR N : ℚ) + (cycleFourSumS N : ℚ) := by
    exact_mod_cast hsum
  rw [hcast, cycleFourSumQ_rat, cycleFourSumR_rat, cycleFourSumS_rat]
  have hp : (4 : ℚ) ^ (N + 1) = 4 * (4 : ℚ) ^ N := by
    rw [pow_succ]
    ring
  rw [hp]
  ring

/-- Cleared-denominator natural-number closed form for `cycleFourCountFormula N`:
$5670 T_N = 4^N (10240 \cdot 4^{3N} - 5376 \cdot 4^{2N} + 840 \cdot 4^N - 34)$. -/
theorem five_thousand_six_hundred_seventy_mul_cycleFourCountFormula (N : ℕ) :
    5670 * cycleFourCountFormula N =
      4 ^ N * (10240 * 4 ^ (3 * N) - 5376 * 4 ^ (2 * N) + 840 * 4 ^ N - 34) := by
  apply Nat.cast_injective (R := ℚ)
  have hsub1 : 5376 * 4 ^ (2 * N) ≤ 10240 * 4 ^ (3 * N) := by
    have hpow : 4 ^ (2 * N) ≤ 4 ^ (3 * N) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsub2 : 34 ≤ 10240 * 4 ^ (3 * N) - 5376 * 4 ^ (2 * N) + 840 * 4 ^ N := by
    have h1 : 1 ≤ 4 ^ N := Nat.one_le_pow N 4 (by decide)
    omega
  rw [Nat.cast_mul, Nat.cast_ofNat, cycleFourCountFormula_rat, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub hsub2, Nat.cast_add, Nat.cast_sub hsub1]
  push_cast
  ring

/-- Exact recurrence for the number of induced $4$-cycles in the nested blow-up of $C_4$:
$T_{N+1} = 4 T_N + (4^{N+1})^4 + 4 m_N^c (4^{N+1})^2 + 4 (m_N^c)^2$. -/
theorem inducedCycleFourCount_nestedBlowup_cycleGraph_four_succ (N : ℕ) :
    inducedCycleFourCount (nestedBlowup (cycleGraph 4) (N + 1)) =
      4 * inducedCycleFourCount (nestedBlowup (cycleGraph 4) N) +
      (4 ^ (N + 1)) ^ 4 +
      4 * nonEdgeCount (nestedBlowup (cycleGraph 4) N) * (4 ^ (N + 1)) ^ 2 +
      4 * nonEdgeCount (nestedBlowup (cycleGraph 4) N) ^ 2 := by
  change inducedCycleFourCount ((cycleGraph 4).lexProd (nestedBlowup (cycleGraph 4) N)) = _
  rw [inducedCycleFourCount_lexProd, card_nestedBlowupVert, Fintype.card_fin,
    inducedCycleFourCount_cycleGraph_four, inducedPathThreeCount_cycleGraph_four,
    card_edgeFinset_cycleGraph_four]
  ring

/-- The number of induced $4$-cycles in `nestedBlowup (cycleGraph 4) N` equals
`cycleFourCountFormula N` for every `N : ℕ`. -/
theorem inducedCycleFourCount_nestedBlowup_cycleGraph_four_eq_formula :
    ∀ N : ℕ, inducedCycleFourCount (nestedBlowup (cycleGraph 4) N) = cycleFourCountFormula N
  | 0 => by
    change inducedCycleFourCount (cycleGraph 4) = cycleFourCountFormula 0
    rw [inducedCycleFourCount_cycleGraph_four, cycleFourCountFormula_zero]
  | N + 1 => by
    rw [inducedCycleFourCount_nestedBlowup_cycleGraph_four_succ,
      inducedCycleFourCount_nestedBlowup_cycleGraph_four_eq_formula N, cycleFourCountFormula_succ]

/-- Cleared-denominator natural-number closed form for the level-`N` nested blow-up
`nestedBlowup (cycleGraph 4) N`:
$5670 T_N = 4^N (10240 \cdot 4^{3N} - 5376 \cdot 4^{2N} + 840 \cdot 4^N - 34)$. -/
theorem theorem1_cycleGraph_four (N : ℕ) :
    5670 * inducedCycleFourCount (nestedBlowup (cycleGraph 4) N) =
      4 ^ N * (10240 * 4 ^ (3 * N) - 5376 * 4 ^ (2 * N) + 840 * 4 ^ N - 34) := by
  rw [inducedCycleFourCount_nestedBlowup_cycleGraph_four_eq_formula,
    five_thousand_six_hundred_seventy_mul_cycleFourCountFormula]

/-- Exact rational closed form for the level-`N` nested blow-up `nestedBlowup (cycleGraph 4) N`,
giving precisely
$T_N = \frac{4^N}{5670}(10240 \cdot 4^{3N} - 5376 \cdot 4^{2N} + 840 \cdot 4^N - 34)$
induced subgraphs isomorphic to $C_4$. -/
theorem theorem1_cycleGraph_four_rat (N : ℕ) :
    (inducedCycleFourCount (nestedBlowup (cycleGraph 4) N) : ℚ) =
      (4 : ℚ) ^ N / 5670 *
        (10240 * (4 : ℚ) ^ (3 * N) - 5376 * (4 : ℚ) ^ (2 * N) + 840 * (4 : ℚ) ^ N - 34) := by
  rw [inducedCycleFourCount_nestedBlowup_cycleGraph_four_eq_formula, cycleFourCountFormula_rat]

/-- Counterexample at `N = 0` to the unreduced display expression
$\frac{8 \cdot 4^N}{5670}(1280 \cdot 4^{3N} + 672 \cdot 4^{2N} + 105 \cdot 4^N - 713)$:
at `N = 0` it evaluates to $\frac{10752}{5670} \neq 1$, whereas the level-`0` nested blow-up
`cycleGraph 4` has exactly $1$ induced $4$-cycle. -/
theorem theorem1_statement_typo_counterexample :
    (8 : ℚ) * (4 : ℚ) ^ (0 : ℕ) / 5670 *
      (1280 * (4 : ℚ) ^ (3 * 0) + 672 * (4 : ℚ) ^ (2 * 0) + 105 * (4 : ℚ) ^ (0 : ℕ) - 713) ≠
      (inducedCycleFourCount (nestedBlowup (cycleGraph 4) 0) : ℚ) := by
  have h0 : inducedCycleFourCount (nestedBlowup (cycleGraph 4) 0) =
      inducedCycleFourCount (cycleGraph 4) := rfl
  rw [h0, inducedCycleFourCount_cycleGraph_four]
  norm_num

end CycleFourRecurrenceAndClosedForm

end

end Papers.arxiv_2207_13007
