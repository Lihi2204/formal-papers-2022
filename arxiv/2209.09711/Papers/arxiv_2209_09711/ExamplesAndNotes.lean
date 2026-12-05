module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Chang Yeh, "Development of a Parallel
   BAT and Its Applications in Binary-state Network Reliability Problems", arXiv:2209.09711,
   https://arxiv.org/abs/2209.09711. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2209_09711.BAT
public import Papers.arxiv_2209_09711.Defs
public import Papers.arxiv_2209_09711.EqualDivision
public import Papers.arxiv_2209_09711.PBAT
public import Papers.arxiv_2209_09711.PLSA
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Examples, Non-Degenerate Witnesses, and Formalization Notes (`arXiv:2209.09711`)

This module provides:
1. Concrete non-degenerate intended-domain witnesses inhabiting `BinaryStateNetwork` (a 5-node,
   6-arc directed network realizing Table 1 & Table 4's exact reliability $0.9601757222$) and
   `UndirectedBinaryStateNetwork` (the 4-node, 5-edge Wheatstone bridge network from Table 6,
   row (1), realizing exact reliability $0.97848$).
2. Machine-checked verifications of the paper's worked BAT, decimal-conversion, and equal-division
   examples from Sections 3.1, 4.2, 4.3, 4.4, and 5.2 ($m = 6$, $\chi = 4$, $\mu = 16$).
3. Compiling counterexample theorems under standard Lean axioms documenting five typographical
   discrepancies in `arXiv:2209.09711` (Section 2.2 probability formulas,
   Section 3.2 literal PLSA without visited tracking, Section 4.2 Eqs. (2)–(5) exponent shifts,
   Section 4.4 Eq. (7) endpoint/guard typos, and Section 5.1 STEP 3 summation upper bound).

## Main definitions

* `Papers.arxiv_2209_09711.seriesParallelWitness`: 5-node, 6-arc directed `BinaryStateNetwork`
  with Table 1 probabilities $(0.99, 0.89, 0.88, 0.95, 0.85, 0.87)$.
* `Papers.arxiv_2209_09711.wheatstoneBridgeWitness`: 4-node, 5-edge undirected
  `UndirectedBinaryStateNetwork` with uniform edge probability $0.9$ (Table 6, row (1)).
* `Papers.arxiv_2209_09711.cycleCounterexampleDigraph`: 3-node loopless simple digraph with a
  2-cycle and isolated sink witnessing non-termination of unguarded raw PLSA.

## Main results

* `seriesParallelWitness_reliability`, `seriesParallelWitness_pbat_reliability`: exact reliability
  $4800878611 / 5000000000 = 0.9601757222$ (matching Section 5.2 to 9 decimal places) and PBAT
  agreement for $\chi = 4$.
* `wheatstoneBridgeWitness_reliability`, `wheatstoneBridgeWitness_pbat_reliability`: exact
  reliability $12231 / 12500 = 0.97848$ (matching Table 6, row (1) identically) and PBAT
  agreement for $\chi = 4$.
* `worked_example_sec42_back`, `worked_example_sec42_fwd`, `worked_example_sec43_indices`,
  `worked_example_sec44_endpoints`: verified worked examples from Sections 4.2–4.4.
* `note_section22_prob_counterexample`, `note_plsa_cycle_nontermination`,
  `note_eq2_eq3_eq4_exponent_counterexample`, `note_eq7_counterexample`,
  `note_pbat_step3_summation_upper_bound`: compiling counterexamples backing `README.md`
  `## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2209_09711

open Cslib

/-! ### Helper Bitstring Constructors -/

/-- Helper constructor for 6-bit state vectors used in the $m = 6$ worked examples. -/
def mkVec6 (b0 b1 b2 b3 b4 b5 : Bool) : BitString 6 :=
  ![b0, b1, b2, b3, b4, b5]

/-! ### Worked Examples from Sections 4.2, 4.3, and 4.4 ($m = 6$, $\chi = 4$, $\mu = 16$) -/

/-- Section 4.2 backward BAT worked examples: $X_{17} = (0, 1, 0, 0, 0, 0)$ and
$X_{31} = (0, 1, 1, 1, 1, 0)$ satisfy $\mathrm{Dec}_1(X_{17}) = 17$, $\mathrm{Dec}_1(X_{31}) = 31$,
and match `batBackVectorOne 6`. -/
theorem worked_example_sec42_back :
    decBackOne (mkVec6 false true false false false false) = 17 ∧
    decBackOne (mkVec6 false true true true true false) = 31 ∧
    batBackVectorOne 6 17 = mkVec6 false true false false false false ∧
    batBackVectorOne 6 31 = mkVec6 false true true true true false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [decBackOne_eq, decBack_eq_sum]
    simp only [mkVec6, Fin.sum_univ_six]
    decide
  · rw [decBackOne_eq, decBack_eq_sum]
    simp only [mkVec6, Fin.sum_univ_six]
    decide
  · apply decBack_injective
    rw [batBackVectorOne_eq, decBack_batBackVector 6 (by decide), decBack_eq_sum]
    simp only [mkVec6, Fin.sum_univ_six]
    decide
  · apply decBack_injective
    rw [batBackVectorOne_eq, decBack_batBackVector 6 (by decide), decBack_eq_sum]
    simp only [mkVec6, Fin.sum_univ_six]
    decide

/-- Section 4.2 forward BAT worked examples: $X_3 = (0, 1, 0, 0, 0, 0)$ and
$X_{31} = (0, 1, 1, 1, 1, 0)$ (1-indexed), or $X_2$ and $X_{30}$ (0-indexed). -/
theorem worked_example_sec42_fwd :
    decFwdOne (mkVec6 false true false false false false) = 3 ∧
    decFwdOne (mkVec6 false true true true true false) = 31 ∧
    decFwd (mkVec6 false true false false false false) = 2 ∧
    decFwd (mkVec6 false true true true true false) = 30 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [decFwdOne_eq, decFwd_eq_sum]
    simp only [mkVec6, Fin.sum_univ_six]
    decide
  · rw [decFwdOne_eq, decFwd_eq_sum]
    simp only [mkVec6, Fin.sum_univ_six]
    decide
  · rw [decFwd_eq_sum]
    simp only [mkVec6, Fin.sum_univ_six]
    decide
  · rw [decFwd_eq_sum]
    simp only [mkVec6, Fin.sum_univ_six]
    decide

/-- Section 4.3 equal-division indices for $m = 6$, $\chi = 4$ ($d = 2$), $\mu = 16$:
$X_{1, 1} = X_1$, $X_{2, 1} = X_{17}$, $X_{3, 1} = X_{33}$, $X_{4, 1} = X_{49}$. -/
theorem worked_example_sec43_indices :
    divSize 2 6 = 16 ∧
    divIndexOne 2 6 1 1 = 1 ∧
    divIndexOne 2 6 2 1 = 17 ∧
    divIndexOne 2 6 3 1 = 33 ∧
    divIndexOne 2 6 4 1 = 49 := by
  simp only [divSize_eq_pow, divIndexOne_eq_formula]
  decide

/-- Section 4.4 division endpoints for $m = 6$, $\chi = 4$ ($d = 2$):
$X_{2, 1} = X_{17} = (0, 1, 0, 0, 0, 0)$ and $X_{2, 16} = X_{32} = (0, 1, 1, 1, 1, 1)$. -/
theorem worked_example_sec44_endpoints :
    divVector (by decide : 2 ≤ 6) ⟨1, by decide⟩ ⟨0, by decide⟩ =
      mkVec6 false true false false false false ∧
    divVector (by decide : 2 ≤ 6) ⟨1, by decide⟩ ⟨15, by decide⟩ =
      mkVec6 false true true true true true := by
  constructor
  · apply decBack_injective
    rw [decBack_divVector, decBack_eq_sum]
    simp only [mkVec6, Fin.sum_univ_six]
    decide
  · apply decBack_injective
    rw [decBack_divVector, decBack_eq_sum]
    simp only [mkVec6, Fin.sum_univ_six]
    decide

/-! ### Non-Degenerate Directed Witness (5 Nodes, 6 Arcs, Table 1 Probabilities) -/

/-- Non-degenerate 5-node, 6-arc directed `BinaryStateNetwork` with Table 1 arc reliabilities
$(0.99, 0.89, 0.88, 0.95, 0.85, 0.87)$, source node `0` (node 1), sink node `3` (node 4), and
minimal paths $\{a_2, a_5\}$, $\{a_1, a_3, a_5\}$, $\{a_2, a_4, a_6\}$, $\{a_1, a_3, a_4, a_6\}$
realizing the Table 4 connectivity structure and Section 5.2 reliability $0.9601757222$. -/
noncomputable def seriesParallelWitness : BinaryStateNetwork (Fin 5) 6 where
  arc := ![(0, 1), (0, 2), (1, 2), (2, 4), (2, 3), (4, 3)]
  source := 0
  sink := 3
  arcProb := ![99 / 100, 89 / 100, 88 / 100, 95 / 100, 85 / 100, 87 / 100]
  arcProb_mem_Icc := fun k ↦ by
    fin_cases k <;> constructor <;> norm_num
  loopless := fun k ↦ by
    fin_cases k <;> decide
  arc_injective := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all

/-- Exact connectivity characterization of `seriesParallelWitness`: source `0` reaches sink `3`
iff one of `{a_2}` or `{a_1, a_3}` works AND one of `{a_5}` or `{a_4, a_6}` works. -/
theorem seriesParallelWitness_isConnected_iff (X : BitString 6) :
    seriesParallelWitness.IsConnected X ↔
      (X 1 = true ∨ (X 0 = true ∧ X 2 = true)) ∧
      (X 4 = true ∨ (X 3 = true ∧ X 5 = true)) := by
  rw [seriesParallelWitness.isConnected_iff_reflTransGen]
  have hadj : ∀ (k : Fin 6), X k = true →
      (seriesParallelWitness.subgraph X).Adj (seriesParallelWitness.arc k).1
        (seriesParallelWitness.arc k).2 :=
    fun k hk ↦ (seriesParallelWitness.subgraph_adj_iff X _ _).mpr ⟨k, hk, Prod.mk.eta.symm⟩
  constructor
  · intro hreach
    constructor
    · by_contra hleft
      let S : Fin 5 → Prop := fun v ↦ v = 0 ∨ (X 0 = true ∧ v = 1)
      have hpres : ∀ u v, (seriesParallelWitness.subgraph X).Adj u v → S u → S v := by
        intro u v huv hu
        obtain ⟨k, hXk, hk⟩ := (seriesParallelWitness.subgraph_adj_iff X u v).mp huv
        fin_cases k <;> dsimp [seriesParallelWitness] at hk <;> rw [Prod.mk.injEq] at hk
        · rcases hk with ⟨rfl, rfl⟩
          exact Or.inr ⟨hXk, rfl⟩
        · exact False.elim (hleft (Or.inl hXk))
        · rcases hk with ⟨rfl, rfl⟩
          rcases hu with h01 | ⟨hX0, -⟩
          · exact False.elim ((by decide : (1 : Fin 5) ≠ 0) h01)
          · exact False.elim (hleft (Or.inr ⟨hX0, hXk⟩))
        · rcases hk with ⟨rfl, rfl⟩
          rcases hu with h20 | ⟨-, h21⟩
          · exact False.elim ((by decide : (2 : Fin 5) ≠ 0) h20)
          · exact False.elim ((by decide : (2 : Fin 5) ≠ 1) h21)
        · rcases hk with ⟨rfl, rfl⟩
          rcases hu with h20 | ⟨-, h21⟩
          · exact False.elim ((by decide : (2 : Fin 5) ≠ 0) h20)
          · exact False.elim ((by decide : (2 : Fin 5) ≠ 1) h21)
        · rcases hk with ⟨rfl, rfl⟩
          rcases hu with h40 | ⟨-, h41⟩
          · exact False.elim ((by decide : (4 : Fin 5) ≠ 0) h40)
          · exact False.elim ((by decide : (4 : Fin 5) ≠ 1) h41)
      have hS3 : S 3 := by
        have hstep : ∀ {a b}, Relation.ReflTransGen (seriesParallelWitness.subgraph X).Adj a b →
            S a → S b := by
          intro a b hab ha
          induction hab with
          | refl => exact ha
          | tail _ hstep ih => exact hpres _ _ hstep ih
        exact hstep hreach (Or.inl rfl)
      rcases hS3 with h30 | ⟨-, h31⟩
      · exact (by decide : (3 : Fin 5) ≠ 0) h30
      · exact (by decide : (3 : Fin 5) ≠ 1) h31
    · by_contra hright
      let S : Fin 5 → Prop := fun v ↦ v = 0 ∨ v = 1 ∨ v = 2 ∨ (X 3 = true ∧ v = 4)
      have hpres : ∀ u v, (seriesParallelWitness.subgraph X).Adj u v → S u → S v := by
        intro u v huv hu
        obtain ⟨k, hXk, hk⟩ := (seriesParallelWitness.subgraph_adj_iff X u v).mp huv
        fin_cases k <;> dsimp [seriesParallelWitness] at hk <;> rw [Prod.mk.injEq] at hk
        · rcases hk with ⟨rfl, rfl⟩
          exact Or.inr (Or.inl rfl)
        · rcases hk with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inl rfl))
        · rcases hk with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inl rfl))
        · rcases hk with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inr ⟨hXk, rfl⟩))
        · exact False.elim (hright (Or.inl hXk))
        · rcases hk with ⟨rfl, rfl⟩
          rcases hu with h40 | h41 | h42 | ⟨hX3, -⟩
          · exact False.elim ((by decide : (4 : Fin 5) ≠ 0) h40)
          · exact False.elim ((by decide : (4 : Fin 5) ≠ 1) h41)
          · exact False.elim ((by decide : (4 : Fin 5) ≠ 2) h42)
          · exact False.elim (hright (Or.inr ⟨hX3, hXk⟩))
      have hS3 : S 3 := by
        have hstep : ∀ {a b}, Relation.ReflTransGen (seriesParallelWitness.subgraph X).Adj a b →
            S a → S b := by
          intro a b hab ha
          induction hab with
          | refl => exact ha
          | tail _ hstep ih => exact hpres _ _ hstep ih
        exact hstep hreach (Or.inl rfl)
      rcases hS3 with h30 | h31 | h32 | ⟨-, h34⟩
      · exact (by decide : (3 : Fin 5) ≠ 0) h30
      · exact (by decide : (3 : Fin 5) ≠ 1) h31
      · exact (by decide : (3 : Fin 5) ≠ 2) h32
      · exact (by decide : (3 : Fin 5) ≠ 4) h34
  · rintro ⟨hleft, hright⟩
    have h02 : Relation.ReflTransGen (seriesParallelWitness.subgraph X).Adj 0 2 := by
      rcases hleft with h1 | ⟨h0, h2⟩
      · exact Relation.ReflTransGen.single (hadj 1 h1)
      · exact (Relation.ReflTransGen.single (hadj 0 h0)).trans
          (Relation.ReflTransGen.single (hadj 2 h2))
    have h23 : Relation.ReflTransGen (seriesParallelWitness.subgraph X).Adj 2 3 := by
      rcases hright with h4 | ⟨h3, h5⟩
      · exact Relation.ReflTransGen.single (hadj 4 h4)
      · exact (Relation.ReflTransGen.single (hadj 3 h3)).trans
          (Relation.ReflTransGen.single (hadj 5 h5))
    exact h02.trans h23

private theorem parallel_series_block_sum (p0 p1 p2 : ℝ) :
    (∑ u : BitString 3,
      if (u 1 = true ∨ (u 0 = true ∧ u 2 = true)) then
        (if u 0 then p0 else 1 - p0) * (if u 1 then p1 else 1 - p1) *
          (if u 2 then p2 else 1 - p2)
      else 0) = 1 - (1 - p1) * (1 - p0 * p2) := by
  let e : Bool × Bool × Bool ≃ BitString 3 :=
    { toFun := fun ⟨b0, b1, b2⟩ i ↦
        match i with
        | ⟨0, _⟩ => b0
        | ⟨1, _⟩ => b1
        | ⟨2, _⟩ => b2
      invFun := fun u ↦ (u 0, u 1, u 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun u ↦ by
        funext i
        fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e]
  simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true,
    or_false, or_true, and_self, and_false, false_and, ↓reduceIte]
  ring

/-- Exact reliability of `seriesParallelWitness`:
$R(G) = 4800878611 / 5000000000 = 0.9601757222$ (matching Section 5.2's $0.960175722$ to 9
decimal places). -/
theorem seriesParallelWitness_reliability :
    seriesParallelWitness.reliability = 4800878611 / 5000000000 := by
  rw [seriesParallelWitness.reliability_eq_sum_ite]
  let e : BitString 3 × BitString 3 ≃ BitString 6 :=
    { toFun := fun ⟨u, v⟩ i ↦
        match i with
        | ⟨0, _⟩ => u 0
        | ⟨1, _⟩ => u 1
        | ⟨2, _⟩ => u 2
        | ⟨3, _⟩ => v 0
        | ⟨4, _⟩ => v 1
        | ⟨5, _⟩ => v 2
      invFun := fun X ↦ (![X 0, X 1, X 2], ![X 3, X 4, X 5])
      left_inv := fun ⟨u, v⟩ ↦ by
        ext i <;> fin_cases i <;> rfl
      right_inv := fun X ↦ by
        funext i
        fin_cases i <;> rfl }
  let f1 (u : BitString 3) : ℝ :=
    if (u 1 = true ∨ (u 0 = true ∧ u 2 = true)) then
      (if u 0 then (99 / 100 : ℝ) else 1 - 99 / 100) *
      (if u 1 then (89 / 100 : ℝ) else 1 - 89 / 100) *
      (if u 2 then (88 / 100 : ℝ) else 1 - 88 / 100)
    else 0
  let f2 (v : BitString 3) : ℝ :=
    if (v 1 = true ∨ (v 0 = true ∧ v 2 = true)) then
      (if v 0 then (95 / 100 : ℝ) else 1 - 95 / 100) *
      (if v 1 then (85 / 100 : ℝ) else 1 - 85 / 100) *
      (if v 2 then (87 / 100 : ℝ) else 1 - 87 / 100)
    else 0
  have hrew : ∑ X : BitString 6,
      (if seriesParallelWitness.IsConnected X then seriesParallelWitness.stateProb X else 0) =
      ∑ p : BitString 3 × BitString 3, f1 p.1 * f2 p.2 := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun ⟨u, v⟩ _ ↦ ?_
    rw [if_congr (seriesParallelWitness_isConnected_iff (e (u, v))) rfl rfl,
      seriesParallelWitness.stateProb_eq_prod]
    simp only [e, f1, f2, Equiv.coe_fn_mk, seriesParallelWitness, Fin.prod_univ_six,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    by_cases h1 : u 1 = true ∨ (u 0 = true ∧ u 2 = true) <;>
      by_cases h2 : v 1 = true ∨ (v 0 = true ∧ v 2 = true) <;>
      simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul, mul_assoc]
  rw [hrew, Fintype.sum_prod_type, ← Finset.sum_mul_sum]
  have hf1 : ∑ u : BitString 3, f1 u =
      1 - (1 - (89 / 100 : ℝ)) * (1 - (99 / 100) * (88 / 100)) :=
    parallel_series_block_sum (99 / 100) (89 / 100) (88 / 100)
  have hf2 : ∑ v : BitString 3, f2 v =
      1 - (1 - (85 / 100 : ℝ)) * (1 - (95 / 100) * (87 / 100)) :=
    parallel_series_block_sum (95 / 100) (85 / 100) (87 / 100)
  rw [hf1, hf2]
  norm_num

/-- PBAT with $\chi = 4$ ($d = 2$) threads computes the exact reliability of
`seriesParallelWitness` (joint non-vacuity witness for `pbatReliability_eq_reliability`). -/
theorem seriesParallelWitness_pbat_reliability :
    pbatReliability seriesParallelWitness 2 = 4800878611 / 5000000000 := by
  rw [pbatReliability_eq_reliability seriesParallelWitness (by decide : 2 ≤ 6),
    seriesParallelWitness_reliability]

/-! ### Non-Degenerate Undirected Witness (4 Nodes, 5 Edges, Table 6 Row (1)) -/

/-- Non-degenerate 4-node, 5-edge undirected Wheatstone bridge network with uniform edge
reliability $0.9$ (Section 5.3, Figure 3(1) / Table 6 row (1)). -/
noncomputable def wheatstoneBridgeWitness : UndirectedBinaryStateNetwork (Fin 4) 5 where
  edge := ![s(0, 1), s(0, 2), s(1, 2), s(1, 3), s(2, 3)]
  source := 0
  sink := 3
  edgeProb := fun _ ↦ 9 / 10
  edgeProb_mem_Icc := fun _ ↦ ⟨by norm_num, by norm_num⟩
  loopless := fun k ↦ by
    fin_cases k <;> decide
  edge_injective := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all

/-- Exact connectivity characterization of the 4-node, 5-edge Wheatstone bridge network. -/
theorem wheatstoneBridgeWitness_isConnected_iff (X : BitString 5) :
    wheatstoneBridgeWitness.IsConnected X ↔
      (X 0 = true ∧ X 3 = true) ∨ (X 1 = true ∧ X 4 = true) ∨
      (X 2 = true ∧ ((X 0 = true ∧ X 4 = true) ∨ (X 1 = true ∧ X 3 = true))) := by
  rw [wheatstoneBridgeWitness.isConnected_iff_digraphReachable]
  have hadj : ∀ (k : Fin 5) (u v : Fin 4), X k = true →
      wheatstoneBridgeWitness.edge k = s(u, v) →
      (wheatstoneBridgeWitness.subgraphDigraph X).Adj u v :=
    fun k u v hXk hk ↦ (wheatstoneBridgeWitness.subgraphDigraph_adj_iff X u v).mpr ⟨k, hXk, hk⟩
  constructor
  · intro hreach
    by_contra hdisc
    let S : Fin 4 → Prop := fun v ↦
      match v with
      | ⟨0, _⟩ => True
      | ⟨1, _⟩ => X 0 = true ∨ (X 1 = true ∧ X 2 = true)
      | ⟨2, _⟩ => X 1 = true ∨ (X 0 = true ∧ X 2 = true)
      | ⟨3, _⟩ => False
    have hpres : ∀ u v, (wheatstoneBridgeWitness.subgraphDigraph X).Adj u v → S u → S v := by
      intro u v huv hu
      obtain ⟨k, hXk, hk⟩ := (wheatstoneBridgeWitness.subgraphDigraph_adj_iff X u v).mp huv
      fin_cases k <;> dsimp [wheatstoneBridgeWitness] at hk <;> rw [Sym2.eq_iff] at hk
      · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl hXk
        · trivial
      · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl hXk
        · trivial
      · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hu with hX0 | ⟨hX1, -⟩
          · exact Or.inr ⟨hX0, hXk⟩
          · exact Or.inl hX1
        · rcases hu with hX1 | ⟨hX0, -⟩
          · exact Or.inr ⟨hX1, hXk⟩
          · exact Or.inl hX0
      · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hu with hX0 | ⟨hX1, hX2⟩
          · exact hdisc (Or.inl ⟨hX0, hXk⟩)
          · exact hdisc (Or.inr (Or.inr ⟨hX2, Or.inr ⟨hX1, hXk⟩⟩))
        · exact False.elim hu
      · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hu with hX1 | ⟨hX0, hX2⟩
          · exact hdisc (Or.inr (Or.inl ⟨hX1, hXk⟩))
          · exact hdisc (Or.inr (Or.inr ⟨hX2, Or.inl ⟨hX0, hXk⟩⟩))
        · exact False.elim hu
    have hS3 : S 3 := by
      have hstep : ∀ {a b},
          Relation.ReflTransGen (wheatstoneBridgeWitness.subgraphDigraph X).Adj a b →
          S a → S b := by
        intro a b hab ha
        induction hab with
        | refl => exact ha
        | tail _ hstep ih => exact hpres _ _ hstep ih
      exact hstep hreach trivial
    exact hS3
  · rintro (⟨h0, h3⟩ | ⟨h1, h4⟩ | ⟨h2, ⟨h0, h4⟩ | ⟨h1, h3⟩⟩)
    · exact (Relation.ReflTransGen.single (hadj 0 0 1 h0 rfl)).trans
        (Relation.ReflTransGen.single (hadj 3 1 3 h3 rfl))
    · exact (Relation.ReflTransGen.single (hadj 1 0 2 h1 rfl)).trans
        (Relation.ReflTransGen.single (hadj 4 2 3 h4 rfl))
    · exact ((Relation.ReflTransGen.single (hadj 0 0 1 h0 rfl)).trans
        (Relation.ReflTransGen.single (hadj 2 1 2 h2 rfl))).trans
        (Relation.ReflTransGen.single (hadj 4 2 3 h4 rfl))
    · exact ((Relation.ReflTransGen.single (hadj 1 0 2 h1 rfl)).trans
        (Relation.ReflTransGen.single (hadj 2 2 1 h2 (Sym2.eq_swap)))).trans
        (Relation.ReflTransGen.single (hadj 3 1 3 h3 rfl))

/-- Exact reliability of `wheatstoneBridgeWitness`: $R(G) = 12231 / 12500 = 0.9784800000$,
matching Section 5.3 Table 6, row (1) identically. -/
theorem wheatstoneBridgeWitness_reliability :
    wheatstoneBridgeWitness.reliability = 12231 / 12500 := by
  rw [wheatstoneBridgeWitness.reliability_eq_sum_ite]
  let e : Bool × Bool × Bool × Bool × Bool ≃ BitString 5 :=
    { toFun := fun ⟨b0, b1, b2, b3, b4⟩ i ↦
        match i with
        | ⟨0, _⟩ => b0
        | ⟨1, _⟩ => b1
        | ⟨2, _⟩ => b2
        | ⟨3, _⟩ => b3
        | ⟨4, _⟩ => b4
      invFun := fun u ↦ (u 0, u 1, u 2, u 3, u 4)
      left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
      right_inv := fun u ↦ by
        funext i
        fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e]
  have hcongr : ∑ x : Bool × Bool × Bool × Bool × Bool,
      (if wheatstoneBridgeWitness.IsConnected (e x) then
        wheatstoneBridgeWitness.stateProb (e x) else 0) =
      ∑ x : Bool × Bool × Bool × Bool × Bool,
        if (x.1 = true ∧ x.2.2.2.1 = true) ∨ (x.2.1 = true ∧ x.2.2.2.2 = true) ∨
            (x.2.2.1 = true ∧
              ((x.1 = true ∧ x.2.2.2.2 = true) ∨ (x.2.1 = true ∧ x.2.2.2.1 = true))) then
          (if x.1 then (9 / 10 : ℝ) else 1 - 9 / 10) *
          (if x.2.1 then (9 / 10 : ℝ) else 1 - 9 / 10) *
          (if x.2.2.1 then (9 / 10 : ℝ) else 1 - 9 / 10) *
          (if x.2.2.2.1 then (9 / 10 : ℝ) else 1 - 9 / 10) *
          (if x.2.2.2.2 then (9 / 10 : ℝ) else 1 - 9 / 10)
        else 0 := by
    refine Finset.sum_congr rfl fun ⟨b0, b1, b2, b3, b4⟩ _ ↦ ?_
    rw [if_congr (wheatstoneBridgeWitness_isConnected_iff (e (b0, b1, b2, b3, b4))) rfl rfl,
      wheatstoneBridgeWitness.stateProb_eq_prod]
    simp only [e, Equiv.coe_fn_mk, wheatstoneBridgeWitness, Fin.prod_univ_five, mul_assoc]
  rw [hcongr]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, and_self, and_false,
    false_and, or_self, or_false, or_true, ↓reduceIte]
  norm_num

/-- PBAT with $\chi = 4$ ($d = 2$) threads computes the exact reliability $0.97848$ of the
Wheatstone bridge network (joint non-vacuity witness for
`pbatUndirectedReliability_eq_reliability`). -/
theorem wheatstoneBridgeWitness_pbat_reliability :
    pbatUndirectedReliability wheatstoneBridgeWitness 2 = 12231 / 12500 := by
  rw [pbatUndirectedReliability_eq_reliability wheatstoneBridgeWitness (by decide : 2 ≤ 5),
    wheatstoneBridgeWitness_reliability]

/-! ### Compiling Counterexamples for `## Formalization Notes` -/

/-- Counterexample backing Formalization Note 1 (`arXiv:2209.09711`, §2.2):
the literal Section 2.2 formulas setting $\Pr_{\mathrm{lit}}(X(a_i)) = 0$ when $X(a_i) = 0$ and
$\Pr_{\mathrm{sum}}(X) = \sum_{X(a_i)=1} \Pr(a_i)$ yield:
(1) product $0$ on $X_{32} = (0, 1, 1, 1, 1, 1)$ whereas the true `stateProb` is positive;
(2) total sum over all $2^6$ vectors strictly less than $1$ under the `0`-otherwise product;
(3) additive sum $> 1$ on $X = \mathbf{1}$ (specifically $543 / 100 > 1$). -/
theorem note_section22_prob_counterexample :
    let litArc (k : Fin 6) (b : Bool) : ℝ := if b then seriesParallelWitness.arcProb k else 0
    let x32 : BitString 6 := mkVec6 false true true true true true
    (∏ k : Fin 6, litArc k (x32 k)) = 0 ∧
    0 < seriesParallelWitness.stateProb x32 ∧
    (∑ X : BitString 6, ∏ k : Fin 6, litArc k (X k)) < 1 ∧
    1 < (∑ k : Fin 6, litArc k true) := by
  intro litArc x32
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fin.prod_univ_six]
    simp only [litArc, x32, mkVec6, Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte, zero_mul]
  · rw [seriesParallelWitness.stateProb_eq_prod]
    simp only [seriesParallelWitness, x32, mkVec6, Fin.prod_univ_six, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]
    norm_num
  · have hsum : ∑ X : BitString 6, ∏ k : Fin 6, litArc k (X k) =
        ∏ k : Fin 6, ∑ b : Bool, litArc k b := (Fintype.prod_sum litArc).symm
    rw [hsum, Fin.prod_univ_six]
    simp only [Fintype.sum_bool, litArc, seriesParallelWitness, Bool.false_eq_true, ↓reduceIte,
      add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · rw [Fin.sum_univ_six]
    simp only [litArc, seriesParallelWitness, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num

/-- 3-node loopless simple digraph with a 2-cycle $0 \leftrightarrow 1$ and unreachable sink `2`,
witnessing non-termination of literal PLSA without visited-set tracking (§3.2). -/
def cycleCounterexampleDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)

/-- Decidable adjacency for `cycleCounterexampleDigraph`. -/
instance instDecidableRelCycleCounterexample : DecidableRel cycleCounterexampleDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)))

/-- Counterexample backing Formalization Note 2 (`arXiv:2209.09711`, §3.2, STEP P0–P4):
on the loopless simple digraph `cycleCounterexampleDigraph`, every raw layer $L_{k+1}$ without
visited-set filtering is nonempty and never contains the sink `2`, so literal STEP P0–P4 never
halts; by contrast, deduplicated `plsaConnected` halts and correctly returns `false`. -/
theorem note_plsa_cycle_nontermination :
    (∀ k : ℕ, (rawLayer cycleCounterexampleDigraph 0 k).Nonempty ∧
      (2 : Fin 3) ∉ rawLayer cycleCounterexampleDigraph 0 k) ∧
    plsaConnected cycleCounterexampleDigraph 0 2 = false := by
  have hlayer : ∀ k : ℕ,
      rawLayer cycleCounterexampleDigraph 0 k = if Even k then {0} else {1} := by
    intro k
    induction k with
    | zero =>
      simp only [rawLayer_zero, Even.zero, ↓reduceIte]
    | succ k ih =>
      ext v
      rw [mem_rawLayer_succ, ih]
      by_cases hk : Even k
      · have hk' : ¬ Even (k + 1) := by
          rw [Nat.even_add_one]
          exact not_not.mpr hk
        simp only [hk, hk', ↓reduceIte, Finset.mem_singleton, exists_eq_left,
          cycleCounterexampleDigraph]
        constructor
        · rintro (⟨-, rfl⟩ | ⟨h01, -⟩)
          · rfl
          · exact False.elim ((by decide : (0 : Fin 3) ≠ 1) h01)
        · rintro rfl
          exact Or.inl ⟨trivial, rfl⟩
      · have hk' : Even (k + 1) := by
          rw [Nat.even_add_one]
          exact hk
        simp only [hk, hk', ↓reduceIte, Finset.mem_singleton, exists_eq_left,
          cycleCounterexampleDigraph]
        constructor
        · rintro (⟨h10, -⟩ | ⟨-, rfl⟩)
          · exact False.elim ((by decide : (1 : Fin 3) ≠ 0) h10)
          · rfl
        · rintro rfl
          exact Or.inr ⟨trivial, rfl⟩
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [hlayer k]
    split_ifs
    · exact ⟨Finset.singleton_nonempty 0, by decide⟩
    · exact ⟨Finset.singleton_nonempty 1, by decide⟩
  · cases hc : plsaConnected cycleCounterexampleDigraph 0 2
    · rfl
    · have hreach := (plsaConnected_eq_true_iff cycleCounterexampleDigraph 0 2).mp hc
      obtain ⟨k, -, hk⟩ :=
        (reachable_iff_exists_mem_rawLayer cycleCounterexampleDigraph 0 2).mp hreach
      rw [hlayer k] at hk
      split_ifs at hk
      · exact False.elim ((by decide : (2 : Fin 3) ∉ ({0} : Finset (Fin 3))) hk)
      · exact False.elim ((by decide : (2 : Fin 3) ∉ ({1} : Finset (Fin 3))) hk)

/-- Counterexample backing Formalization Note 3 (`arXiv:2209.09711`, §4.2, Eqs. (2)–(5)):
on the paper's own vector $X = (0, 1, 0, 0, 0, 0)$ (for which the §4.2 worked examples give
backward index $17$ and forward index $3$), the literal printed exponent formulas give $9 \ne 17$
(Eq. (2) $2^{m-k-1}+1$), $33 \ne 17$ (Eq. (3) $2^{m-k+1}+1$), and $5 \ne 3$ (Eqs. (4)–(5)
$2^k + 1$). -/
theorem note_eq2_eq3_eq4_exponent_counterexample :
    let x : BitString 6 := mkVec6 false true false false false false
    (∑ k : Fin 6, (x k).toNat * 2 ^ (6 - (k.val + 1) - 1)) + 1 = 9 ∧
    (∑ k : Fin 6, (x k).toNat * 2 ^ (6 - (k.val + 1) + 1)) + 1 = 33 ∧
    (∑ k : Fin 6, (x k).toNat * 2 ^ (k.val + 1)) + 1 = 5 ∧
    decBackOne x = 17 ∧ decFwdOne x = 3 := by
  intro x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [x, mkVec6, Fin.sum_univ_six]
    decide
  · simp only [x, mkVec6, Fin.sum_univ_six]
    decide
  · simp only [x, mkVec6, Fin.sum_univ_six]
    decide
  · exact worked_example_sec42_back.1
  · exact worked_example_sec42_fwd.1

/-- Counterexample backing Formalization Note 4 (`arXiv:2209.09711`, §4.4, Eq. (7)):
for $m = 6$, $\chi = 4$ ($d = 2$, $\mu = 16$):
(1) at $i = 2$ (0-indexed `1`), coordinate $k = 3 > \log_2 4$ (0-indexed `2`) satisfies
$X_{2, 1, 3} = 0$ whereas $X_{2, 16, 3} = 1$, refuting the literal claim
$X_{i, 1, k} = X_{i, \mu, k} = 0$;
(2) at $i = 3 > \log_2 4 = 2$ (0-indexed `2`), coordinate $k = 1$ (0-indexed `0`) satisfies
$X_{3, 1, 1} = 1 \ne 0$, refuting the printed `if i = 1, ..., log_2 chi` branch condition. -/
theorem note_eq7_counterexample :
    divVector (by decide : 2 ≤ 6) ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ = false ∧
    divVector (by decide : 2 ≤ 6) ⟨1, by decide⟩ ⟨15, by decide⟩ ⟨2, by decide⟩ = true ∧
    divVector (by decide : 2 ≤ 6) ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by
  refine ⟨?_, ?_, ?_⟩
  · rw [divVector_apply_ge (by decide : 2 ≤ 6) ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩
      (by decide)]
    simp only [batBackVector_zero]
  · rw [divVector_apply_ge (by decide : 2 ≤ 6) ⟨1, by decide⟩ ⟨15, by decide⟩ ⟨2, by decide⟩
      (by decide), batBackVector_eq_decBackInv, decBackInv_apply]
    decide
  · rw [divVector_apply_lt (by decide : 2 ≤ 6) ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
      (by decide), batBackVector_eq_decBackInv, decBackInv_apply]
    decide

/-- Counterexample backing Formalization Note 5 (`arXiv:2209.09711`, §5.1 STEP 3 & §5.2):
for $m = 6$ and $\chi = 4$ ($d = 2$), the number of equal divisions is $\chi = 2^2 = 4$ whereas
$\mu = 2^{6 - 2} = 16 \ne 4$, so PBAT STEP 3 sums $R_1 + \dots + R_\chi$ rather than
$R_1 + \dots + R_\mu$. -/
theorem note_pbat_step3_summation_upper_bound :
    2 ^ 2 = 4 ∧ divSize 2 6 = 16 ∧ 2 ^ 2 ≠ divSize 2 6 := by
  rw [divSize_eq_pow]
  decide

end Papers.arxiv_2209_09711
