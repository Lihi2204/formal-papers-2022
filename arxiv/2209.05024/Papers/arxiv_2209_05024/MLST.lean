module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Carvalho, "QUBO formulations for
   NP-Hard spanning tree problems", arXiv:2209.05024 (v1), https://arxiv.org/abs/2209.05024.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05024.MLSTFormulation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum and Maximum Leaf Spanning Tree QUBO Optimality and Erratum (Section 5.3)

Formalizes the QUBO ground-state soundness and optimality theorems for Minimum Leaf Spanning
Tree (MLST) and Maximum Leaf Spanning Tree in Section 5.3 of Ivan Carvalho, *"QUBO formulations
for NP-Hard spanning tree problems"* (`arXiv:2209.05024v1`), together with a formal counterexample
on `K_4` for the literal paper remainder weight `M_{d-1} + 1 - 2^{M_d}` and the sharp repair
`M_{d-1} + 2 - 2^{M_d}`.

## Main declarations

- `IsMLSTSpanningTree`, `IsMaxLeafSpanningTree`: optimality predicates over `G.SpanningTree`.
- `mlstCounterPenaltyWith_nonneg`, `one_le_mlstCounterPenaltyWith_of_ne_zero`, `mlstTreeObj_bounds`.
- `mlstTreeObj_eq_leaf_card_of_counterPenalty_eq_zero`,
  `exists_binaryVec_of_rootedTreeOrdering`: exact hierarchical leaf-counting soundness and
  completeness.
- `mlst_qubo_sound_and_optimal`, `maxLeaf_qubo_sound_and_optimal`: exact QUBO ground-state
  soundness and optimality `↔` characterizations for MLST and MaxLeaf under
  `\lambda_A > \lambda_B |V| > 0`, plus existence (`exists_isQUBOMinSol_mlst`,
  `exists_isQUBOMinSol_maxLeaf`) and concrete `K_4` witness (`mlst_and_maxLeaf_concrete_witness`).
- `k4StarOrdering`, `k4PathOrdering`, `k4StarSlack`, `k4StarVec`,
  `paperMlstHamiltonian_suboptimal_star_on_K4`: `K_4` counterexample showing `paperMlstHamiltonian`
  minimizes to `\lambda_B` on the 3-leaf star `K_{1,3}` rather than a 2-leaf path `P_4`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2209.05024v1`), Section 5.3
(`paper.tex:294-369`):

- `paper.tex:296-301`: Minimum and Maximum Leaf Spanning Tree definitions.
- `paper.tex:305-318`: hierarchical leaf detection `\mathcal{Z}_{d, i}`, `\mathcal{B}_{d, i}`.
- `paper.tex:357-366`: `H_{MLST}`, `H_{MaxLeaf}`, and penalty threshold
  `\lambda_A > \lambda_B |V| > 0`.

## Formalization Notes

- `paper.tex:309-311, 357-360`: Setting `M_d = \lfloor \log_2(1 + M_{d-1}) \rfloor` while keeping
  remainder weight `M_{d-1} + 1 - 2^{M_d}` produces a zero-weight bit whenever
  `M_{d-1} = 2^m - 1` (e.g. `|V| = 4`, `M_0 = 3`, `M_1 = 2`). On `K_4`, `paperMlstHamiltonian`
  minimizes to `\lambda_B` on `k4StarVec` (encoding the 3-leaf star `K_{1,3}`) rather than a
  2-leaf spanning path `P_4` (which attains `2 \lambda_B` in the repaired `mlstHamiltonian`).
  Replacing `M_{d-1} + 1 - 2^{M_d}` by `M_{d-1} + 2 - 2^{M_d}` makes all bit weights positive and
  restores exact optimality for all `2 \le |V|`.
- `paper.tex:345`: `H_{Cst}^{(2)}` prints `|V|` as the upper index of `y`, interpreted consistently
  with `|V| - 1` as in `spanningStructuralPenalty`.
-/

public section

namespace Papers.arxiv_2209_05024

open scoped BigOperators
open PaperLib

section SoundnessOptimalityAndErratum

/-- Minimum-leaf spanning tree optimality predicate (`paper.tex:296-299`). -/
@[expose]
def IsMLSTSpanningTree {V : Type*} [Fintype V]
    (G : SimpleGraph V) (T : G.SpanningTree) : Prop :=
  ∀ T' : G.SpanningTree, T.toSimpleGraph.leafFinset.card ≤ T'.toSimpleGraph.leafFinset.card

lemma isMLSTSpanningTree_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) (T : G.SpanningTree) :
    IsMLSTSpanningTree G T =
      (∀ T' : G.SpanningTree,
        T.toSimpleGraph.leafFinset.card ≤ T'.toSimpleGraph.leafFinset.card) :=
  rfl

lemma isMLSTSpanningTree_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (T : G.SpanningTree) :
    IsMLSTSpanningTree G T ↔
      ∀ T' : G.SpanningTree,
        T.toSimpleGraph.leafFinset.card ≤ T'.toSimpleGraph.leafFinset.card :=
  Iff.rfl

/-- Maximum-leaf spanning tree optimality predicate (`paper.tex:362-365`). -/
@[expose]
def IsMaxLeafSpanningTree {V : Type*} [Fintype V]
    (G : SimpleGraph V) (T : G.SpanningTree) : Prop :=
  ∀ T' : G.SpanningTree, T'.toSimpleGraph.leafFinset.card ≤ T.toSimpleGraph.leafFinset.card

lemma isMaxLeafSpanningTree_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) (T : G.SpanningTree) :
    IsMaxLeafSpanningTree G T =
      (∀ T' : G.SpanningTree,
        T'.toSimpleGraph.leafFinset.card ≤ T.toSimpleGraph.leafFinset.card) :=
  rfl

lemma isMaxLeafSpanningTree_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (T : G.SpanningTree) :
    IsMaxLeafSpanningTree G T ↔
      ∀ T' : G.SpanningTree,
        T'.toSimpleGraph.leafFinset.card ≤ T.toSimpleGraph.leafFinset.card :=
  Iff.rfl

/-- Nonnegativity of the hierarchical counter penalty `mlstCounterPenaltyWith`. -/
theorem mlstCounterPenaltyWith_nonneg {V : Type*} [Fintype V]
    (w : ∀ d : Fin (mlstDepth (Fintype.card V)),
      Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1) → ℕ)
    (u : MLSTVar V → ℝ) : 0 ≤ mlstCounterPenaltyWith w u := by
  rw [mlstCounterPenaltyWith_def]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ ?_)
  split_ifs <;> [exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _; exact le_rfl]

private lemma exists_nat_sum_of_binary_vec {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i = 0 ∨ f i = 1) : ∃ m : ℕ, (∑ i ∈ s, f i) = (m : ℝ) := by
  classical
  refine ⟨(s.filter fun i ↦ f i = 1).card, ?_⟩
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by rcases hf i hi with h | h <;> simp [h]

private lemma exists_nat_mul_binary (c : ℕ) {x : ℝ} (hx : x = 0 ∨ x = 1) :
    ∃ m : ℕ, (c : ℝ) * x = m := by
  rcases hx with h0 | h1
  · exact ⟨0, by simp [h0]⟩
  · exact ⟨c, by simp [h1]⟩

private lemma exists_int_sq_sub_of_nat {x y : ℝ} {m n : ℕ} (hx : x = m) (hy : y = n) :
    ∃ z : ℤ, (x - y) ^ 2 = z :=
  ⟨((m : ℤ) - n) ^ 2, by rw [hx, hy]; push_cast; ring⟩

/-- Integer quantization lower bound: on any binary assignment, a nonzero hierarchical counter
penalty is at least `1`. -/
theorem one_le_mlstCounterPenaltyWith_of_ne_zero {V : Type*} [Fintype V]
    (w : ∀ d : Fin (mlstDepth (Fintype.card V)),
      Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1) → ℕ)
    {u : MLSTVar V → ℝ} (hu : UnitCommitment.IsBinaryVec u)
    (hne : mlstCounterPenaltyWith w u ≠ 0) : 1 ≤ mlstCounterPenaltyWith w u := by
  have hnonneg := mlstCounterPenaltyWith_nonneg w u
  have hbin := (isBinaryVec_iff_mlst u).mp hu
  have hint : ∃ z : ℤ, mlstCounterPenaltyWith w u = z := by
    rw [mlstCounterPenaltyWith_def]
    have h1 : ∀ i : Fin (Fintype.card V - 1), ∃ z : ℤ,
        ((weightedSlackCounter w (mlstFirstDepthIdx (Fintype.card V))
            (mlstSlackZ u (mlstFirstDepthIdx (Fintype.card V)) i) +
          (if i.1 = 0 then (1 : ℝ) else 0) - ∑ v : V, mlstParY u v i) ^ 2) = z := by
      intro i
      choose fw hfw using fun j ↦
        exists_nat_mul_binary (w (mlstFirstDepthIdx (Fintype.card V)) j)
          ((UnitCommitment.isBinaryVec_iff _).mp
            (hbin.2.2 (mlstFirstDepthIdx (Fintype.card V)) i) j)
      rcases exists_nat_sum_of_binary_vec Finset.univ (fun v ↦ mlstParY u v i)
        (fun v _ ↦ hbin.2.1 v i) with ⟨my, hmy⟩
      rcases (by split_ifs <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩] :
        ∃ c : ℕ, (if i.1 = 0 then (1 : ℝ) else 0) = c) with ⟨c, hc⟩
      exact exists_int_sq_sub_of_nat (m := (∑ j, fw j) + c) (n := my)
        (by simp only [weightedSlackCounter_def, hfw, hc]; push_cast; rfl) hmy
    choose f1 hf1 using h1
    have h2 : ∀ d : Fin (mlstDepth (Fintype.card V)), ∃ z : ℤ,
        (if h : 1 ≤ d.1 then
          ∑ i : Fin (Fintype.card V - 1),
            (weightedSlackCounter w d (mlstSlackZ u d i) -
              mlstBitSum (mlstSlackZ u ⟨d.1 - 1, by omega⟩ i)) ^ 2 else 0) = z := by
      intro d; split_ifs with hd
      · have hi : ∀ i : Fin (Fintype.card V - 1), ∃ z : ℤ,
            ((weightedSlackCounter w d (mlstSlackZ u d i) -
              mlstBitSum (mlstSlackZ u ⟨d.1 - 1, by omega⟩ i)) ^ 2) = z := by
          intro i
          choose fw hfw using fun j ↦
            exists_nat_mul_binary (w d j) ((UnitCommitment.isBinaryVec_iff _).mp (hbin.2.2 d i) j)
          rcases exists_nat_sum_of_binary_vec Finset.univ
            (fun k ↦ mlstSlackZ u ⟨d.1 - 1, by omega⟩ i k)
            (fun k _ ↦ (UnitCommitment.isBinaryVec_iff _).mp
              (hbin.2.2 ⟨d.1 - 1, by omega⟩ i) k) with ⟨mb, hmb⟩
          exact exists_int_sq_sub_of_nat (m := ∑ j, fw j) (n := mb)
            (by simp only [weightedSlackCounter_def, hfw]; push_cast; rfl)
            (by rw [mlstBitSum_def, hmb])
        choose fi hfi using hi
        exact ⟨∑ i, fi i, by simp only [hfi, Int.cast_sum]⟩
      · exact ⟨0, by simp⟩
    choose f2 hf2 using h2
    exact ⟨∑ i, f1 i + ∑ d, f2 d, by simp only [hf1, hf2, Int.cast_add, Int.cast_sum]⟩
  rcases hint with ⟨z, hz⟩; rw [hz] at hnonneg hne ⊢
  have hpos : (0 : ℤ) < z :=
    lt_of_le_of_ne (by exact_mod_cast hnonneg) (by exact_mod_cast hne.symm)
  exact_mod_cast hpos

/-- Bounds `\lambda_B \le H_{Tree}(u) \le \lambda_B |V|` on every binary vector (`1 \le |V|`). -/
theorem mlstTreeObj_bounds {V : Type*} [Fintype V] (hn : 1 ≤ Fintype.card V) {lamB : ℝ}
    (hB : 0 < lamB) {u : MLSTVar V → ℝ} (hu : UnitCommitment.IsBinaryVec u) :
    lamB ≤ mlstTreeObj lamB u ∧ mlstTreeObj lamB u ≤ lamB * (Fintype.card V : ℝ) := by
  rw [mlstTreeObj_def]
  have hterm : ∀ i : Fin (Fintype.card V - 1),
      0 ≤ (1 - mlstFinalBit1 u i) * (1 - mlstFinalBit0 u i) ∧
        (1 - mlstFinalBit1 u i) * (1 - mlstFinalBit0 u i) ≤ 1 := fun i ↦ by
    have hb0 := (UnitCommitment.isBinaryVec_iff u).mp hu
      (.slack (mlstLastDepthIdx (Fintype.card V)) i ⟨0, Nat.succ_pos _⟩)
    have hb1 : mlstFinalBit1 u i = 0 ∨ mlstFinalBit1 u i = 1 := by
      rw [mlstFinalBit1_def]; split_ifs
      · rw [mlstSlackZ_apply]; exact (UnitCommitment.isBinaryVec_iff u).mp hu _
      · exact Or.inl rfl
    rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1 <;>
      · simp only [mlstFinalBit0_def, mlstSlackZ_apply, h0, h1]; norm_num
  have hlo : (0 : ℝ) ≤ ∑ i : Fin (Fintype.card V - 1),
      (1 - mlstFinalBit1 u i) * (1 - mlstFinalBit0 u i) := Finset.sum_nonneg fun i _ ↦ (hterm i).1
  have hhi : (∑ i : Fin (Fintype.card V - 1),
      (1 - mlstFinalBit1 u i) * (1 - mlstFinalBit0 u i)) ≤ (Fintype.card V - 1 : ℕ) :=
    (Finset.sum_le_sum fun i _ ↦ (hterm i).2).trans (by simp)
  have hcard : (1 : ℝ) + (Fintype.card V - 1 : ℕ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (by omega : 1 + (Fintype.card V - 1) ≤ Fintype.card V)
  exact ⟨by nlinarith, by nlinarith⟩

private lemma mlstCounter_eq_zero_iff {V : Type*} [Fintype V] (_hn : 2 ≤ Fintype.card V)
    {u : MLSTVar V → ℝ} (hu : UnitCommitment.IsBinaryVec u)
    (d : Fin (mlstDepth (Fintype.card V))) (i : Fin (Fintype.card V - 1)) :
    mlstCounter (Fintype.card V) d (mlstSlackZ u d i) = 0 ↔
      ∀ j : Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1), mlstSlackZ u d i j = 0 := by
  rw [mlstCounter_def]
  change boundedBinaryVal (1 + mlstBitWidth (Fintype.card V) d.1) (mlstSlackZ u d i) = 0 ↔
    ∀ j : Fin (Nat.log2 (1 + mlstBitWidth (Fintype.card V) d.1) + 1), mlstSlackZ u d i j = 0
  have hz := ((isBinaryVec_iff_mlst u).mp hu).2.2 d i
  exact boundedBinaryVal_eq_zero_iff (by omega) hz

private lemma mlstCounter_last_eq_zero_iff {V : Type*} [Fintype V] (hn : 2 ≤ Fintype.card V)
    {u : MLSTVar V → ℝ} (hu : UnitCommitment.IsBinaryVec u) (i : Fin (Fintype.card V - 1)) :
    mlstCounter (Fintype.card V) (mlstLastDepthIdx (Fintype.card V))
        (mlstSlackZ u (mlstLastDepthIdx (Fintype.card V)) i) = 0 ↔
      mlstFinalBit0 u i = 0 ∧ mlstFinalBit1 u i = 0 := by
  rw [mlstCounter_eq_zero_iff hn hu]
  have hw1 := one_le_mlstBitWidth hn ((mlstLastDepthIdx (Fintype.card V)).1 + 1)
  have hbw : mlstBitWidth (Fintype.card V) ((mlstLastDepthIdx (Fintype.card V)).1 + 1) = 1 := by
    rw [mlstLastDepthIdx_val_succ, mlstBitWidth_mlstDepth hn]
  simp only [mlstFinalBit0_def, mlstFinalBit1_def, hw1, ↓reduceDIte]
  refine ⟨fun hall ↦ ⟨hall ⟨0, Nat.succ_pos _⟩, hall ⟨1, Nat.lt_succ_of_le hw1⟩⟩,
    fun ⟨h0, h1⟩ j ↦ ?_⟩
  have hj : j.1 < 2 := by have := j.2; omega
  rcases (by omega : j.1 = 0 ∨ j.1 = 1) with hj0 | hj1
  · convert h0
  · convert h1

private lemma mlstCounterPenalty_eq_zero_iff {V : Type*} [Fintype V] (u : MLSTVar V → ℝ) :
    mlstCounterPenalty u = 0 ↔
      (∀ i : Fin (Fintype.card V - 1),
        mlstCounter (Fintype.card V) (mlstFirstDepthIdx (Fintype.card V))
            (mlstSlackZ u (mlstFirstDepthIdx (Fintype.card V)) i) +
          (if i.1 = 0 then (1 : ℝ) else 0) = ∑ v : V, mlstParY u v i) ∧
      (∀ (d : ℕ) (hd1 : 1 ≤ d) (hd : d < mlstDepth (Fintype.card V))
        (i : Fin (Fintype.card V - 1)),
        mlstCounter (Fintype.card V) ⟨d, hd⟩ (mlstSlackZ u ⟨d, hd⟩ i) =
          mlstBitSum (mlstSlackZ u ⟨d - 1, by omega⟩ i)) := by
  rw [mlstCounterPenalty_def, mlstCounterPenaltyWith_def]
  let s1 := ∑ i : Fin (Fintype.card V - 1),
    (weightedSlackCounter (mlstCounterWeight (Fintype.card V)) (mlstFirstDepthIdx (Fintype.card V))
        (mlstSlackZ u (mlstFirstDepthIdx (Fintype.card V)) i) +
      (if i.1 = 0 then (1 : ℝ) else 0) - ∑ v : V, mlstParY u v i) ^ 2
  let s2 := ∑ d : Fin (mlstDepth (Fintype.card V)),
    if h : 1 ≤ d.1 then
      ∑ i : Fin (Fintype.card V - 1),
        (weightedSlackCounter (mlstCounterWeight (Fintype.card V)) d (mlstSlackZ u d i) -
          mlstBitSum (mlstSlackZ u ⟨d.1 - 1, by omega⟩ i)) ^ 2 else 0
  have h1_nn : 0 ≤ s1 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2_nn : 0 ≤ s2 := Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> [exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _; exact le_rfl]
  change s1 + s2 = 0 ↔ _
  constructor
  · intro hpen
    have hp1 : s1 = 0 := by linarith
    have hp2 : s2 = 0 := by linarith
    refine ⟨fun i ↦ ?_, fun d hd1 hd i ↦ ?_⟩
    · have hi := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun _ _ ↦ sq_nonneg _).mp
        hp1 i (Finset.mem_univ i)
      rwa [sq_eq_zero_iff, sub_eq_zero, weightedSlackCounter_mlstCounterWeight] at hi
    · have hd_eq := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun _ _ ↦ by
        split_ifs <;> [exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _; exact le_rfl]).mp
        hp2 ⟨d, hd⟩ (Finset.mem_univ _)
      simp only [hd1, ↓reduceDIte] at hd_eq
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun _ _ ↦ sq_nonneg _).mp
        hd_eq i (Finset.mem_univ i)
      rwa [sq_eq_zero_iff, sub_eq_zero, weightedSlackCounter_mlstCounterWeight] at hi
  · rintro ⟨hinit, hstep⟩
    have hp1 : s1 = 0 := Finset.sum_eq_zero fun i _ ↦ by
      simp only [weightedSlackCounter_mlstCounterWeight, hinit i, sub_self, sq, mul_zero]
    have hp2 : s2 = 0 := Finset.sum_eq_zero fun d _ ↦ by
      split_ifs with hd
      · exact Finset.sum_eq_zero fun i _ ↦ by
          simp only [weightedSlackCounter_mlstCounterWeight, hstep d.1 hd d.2 i,
            sub_self, sq, mul_zero]
      · rfl
    rw [hp1, hp2, add_zero]

/-- Forward soundness of the hierarchical leaf counter on valid tree encodings: when
`mlstCounterPenalty u = 0` and `(mlstPosX u, mlstParY u)` encodes `w`, `mlstTreeObj lamB u`
equals `\lambda_B` times the leaf count of `orderingTree w`. -/
theorem mlstTreeObj_eq_leaf_card_of_counterPenalty_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) (lamB : ℝ) {u : MLSTVar V → ℝ}
    (hu : UnitCommitment.IsBinaryVec u) (w : RootedTreeOrdering V (Fintype.card V))
    (_hx : mlstPosX u = ordPosX w) (hy : mlstParY u = ordParY w)
    (hpen : mlstCounterPenalty u = 0) :
    mlstTreeObj lamB u = lamB * ((orderingTree w).leafFinset.card : ℝ) := by
  classical
  rcases (mlstCounterPenalty_eq_zero_iff u).mp hpen with ⟨hinit, hstep⟩
  have hleaf_bit : ∀ i : Fin (Fintype.card V - 1),
      (1 - mlstFinalBit1 u i) * (1 - mlstFinalBit0 u i) =
        if (orderingTree w).IsLeaf (w.ord ⟨i.1, by omega⟩) then 1 else 0 := by
    intro i; let vi := w.ord ⟨i.1, by omega⟩
    have hdeg := degree_orderingTree_pos w ⟨i.1, by omega⟩
    have hilt : i.1 < Fintype.card V - 1 := i.2
    simp only [hilt, ↓reduceDIte] at hdeg
    have hinit_i := hinit i; rw [hy, mlstFirstDepthIdx_def] at hinit_i
    have hsum_eq : (∑ x, ordParY w x ⟨i.1, hilt⟩) = ∑ v, ordParY w v i := rfl
    rw [hsum_eq] at hdeg
    have hc0 : mlstCounter (Fintype.card V) ⟨0, one_le_mlstDepth (Fintype.card V)⟩
        (mlstSlackZ u ⟨0, one_le_mlstDepth (Fintype.card V)⟩ i) + 1 =
          ((orderingTree w).degree vi : ℝ) := by
      have h01 : (if 0 < i.1 then (1 : ℝ) else 0) + (if i.1 = 0 then (1 : ℝ) else 0) = 1 := by
        by_cases hi0 : i.1 = 0 <;> simp [hi0, Nat.pos_iff_ne_zero]
      dsimp only [vi]; linarith
    have hzero_ind : ∀ (d : ℕ) (hd : d < mlstDepth (Fintype.card V)),
        mlstCounter (Fintype.card V) ⟨d, hd⟩ (mlstSlackZ u ⟨d, hd⟩ i) = 0 ↔
          (orderingTree w).IsLeaf vi := by
      intro d; induction d with
      | zero =>
        intro hd; rw [SimpleGraph.isLeaf_iff_degree_eq_one]
        refine ⟨fun hz ↦ ?_, fun h1 ↦ ?_⟩
        · have : ((orderingTree w).degree vi : ℝ) = 1 := by
            change mlstCounter _ ⟨0, one_le_mlstDepth _⟩ _ = 0 at hz; linarith
          exact_mod_cast this
        · have h1' : ((orderingTree w).degree vi : ℝ) = 1 := by exact_mod_cast h1
          change mlstCounter _ ⟨0, one_le_mlstDepth _⟩ _ = 0; linarith
      | succ d ih =>
        intro hd; rw [hstep (d + 1) (by omega) hd i]
        have hz_prev := ((isBinaryVec_iff_mlst u).mp hu).2.2 ⟨d, by omega⟩ i
        have hsum_iff : mlstBitSum (mlstSlackZ u ⟨d, by omega⟩ i) = 0 ↔
            ∀ j : Fin (mlstBitWidth (Fintype.card V) (d + 1) + 1),
              mlstSlackZ u ⟨d, by omega⟩ i j = 0 := by
          rw [mlstBitSum_def]
          simpa using Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun j _ ↦ hz_prev.nonneg j
        rw [show (⟨d + 1 - 1, by omega⟩ : Fin (mlstDepth (Fintype.card V))) = ⟨d, by omega⟩ from
              rfl,
          hsum_iff, ← mlstCounter_eq_zero_iff hn hu ⟨d, by omega⟩ i]
        exact ih (by omega)
    have hlast_iff := hzero_ind (mlstLastDepthIdx (Fintype.card V)).1
      (mlstLastDepthIdx (Fintype.card V)).2
    have hlast_bits := mlstCounter_last_eq_zero_iff hn hu i
    have hw1 := one_le_mlstBitWidth hn ((mlstLastDepthIdx (Fintype.card V)).1 + 1)
    have hb0 : mlstFinalBit0 u i = 0 ∨ mlstFinalBit0 u i = 1 := by
      rw [mlstFinalBit0_def, mlstSlackZ_apply]
      exact (UnitCommitment.isBinaryVec_iff u).mp hu _
    have hb1 : mlstFinalBit1 u i = 0 ∨ mlstFinalBit1 u i = 1 := by
      rw [mlstFinalBit1_def]; simp only [hw1, ↓reduceDIte, mlstSlackZ_apply]
      exact (UnitCommitment.isBinaryVec_iff u).mp hu _
    split_ifs with hleaf
    · rcases hlast_bits.mp (hlast_iff.mpr hleaf) with ⟨h0, h1⟩; simp [h0, h1]
    · have hnot : ¬(mlstFinalBit0 u i = 0 ∧ mlstFinalBit1 u i = 0) :=
        fun h ↦ hleaf (hlast_iff.mp (hlast_bits.mpr h))
      rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1 <;> simp [h0, h1] at hnot ⊢
  let hord_equiv : Fin (Fintype.card V) ≃ V :=
    Equiv.ofBijective w.ord ((Fintype.bijective_iff_injective_and_card w.ord).mpr
      ⟨w.ord.injective, Fintype.card_fin (Fintype.card V)⟩)
  have hleaf_sum : ((orderingTree w).leafFinset.card : ℝ) =
      1 + ∑ i : Fin (Fintype.card V - 1), (1 - mlstFinalBit1 u i) * (1 - mlstFinalBit0 u i) := by
    have hfilt : (orderingTree w).leafFinset =
        Finset.univ.filter fun v ↦ (orderingTree w).IsLeaf v := by
      ext v; simp [SimpleGraph.mem_leafFinset]
    have hcard : ((orderingTree w).leafFinset.card : ℝ) =
        ∑ v : V, if (orderingTree w).IsLeaf v then (1 : ℝ) else 0 := by
      rw [hfilt, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
    have hord_eq : ∀ k : Fin (Fintype.card V), hord_equiv k = w.ord k :=
      fun k ↦ Equiv.ofBijective_apply w.ord _ k
    have hreindex : (∑ k : Fin (Fintype.card V),
        (if (orderingTree w).IsLeaf (w.ord k) then (1 : ℝ) else 0)) =
        ∑ v : V, (if (orderingTree w).IsLeaf v then (1 : ℝ) else 0) := by
      simp_rw [← hord_eq]
      exact Equiv.sum_comp hord_equiv fun v : V ↦ if (orderingTree w).IsLeaf v then (1 : ℝ) else 0
    have hn_eq : Fintype.card V - 1 + 1 = Fintype.card V := by omega
    have hcast_sum : (∑ k : Fin (Fintype.card V - 1 + 1),
        if (orderingTree w).IsLeaf (w.ord (k.cast hn_eq)) then (1 : ℝ) else 0) =
        ∑ k : Fin (Fintype.card V), (if (orderingTree w).IsLeaf (w.ord k) then (1 : ℝ) else 0) :=
      Equiv.sum_comp (finCongr hn_eq) fun k : Fin (Fintype.card V) ↦
        if (orderingTree w).IsLeaf (w.ord k) then (1 : ℝ) else 0
    rw [hcard, ← hreindex, ← hcast_sum, Fin.sum_univ_castSucc]
    have hlast_term : (if (orderingTree w).IsLeaf
        (w.ord ((Fin.last (Fintype.card V - 1)).cast hn_eq)) then (1 : ℝ) else 0) = 1 :=
      ite_eq_left_iff.mpr fun hnot ↦ absurd (isLeaf_orderingTree_last hn w) hnot
    rw [hlast_term, add_comm]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hleaf_bit i]; rfl
  rw [mlstTreeObj_def, ← hleaf_sum]

/-- Backward completeness: every valid `w : RootedTreeOrdering V (Fintype.card V)` (`2 ≤ |V|`)
extends to a binary vector `u` with `mlstCounterPenalty u = 0` and exact leaf-count objective. -/
theorem exists_binaryVec_of_rootedTreeOrdering {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) (lamB : ℝ) (w : RootedTreeOrdering V (Fintype.card V)) :
    ∃ u : MLSTVar V → ℝ, UnitCommitment.IsBinaryVec u ∧
      mlstPosX u = ordPosX w ∧ mlstParY u = ordParY w ∧
      mlstCounterPenalty u = 0 ∧
      mlstTreeObj lamB u = lamB * ((orderingTree w).leafFinset.card : ℝ) := by
  classical
  have htree : (orderingTree w).IsTree := isTree_orderingTree_of_card (by omega) rfl w
  let Step (d : ℕ) :=
    { p : (Fin (Fintype.card V - 1) → ℕ) ×
        (Fin (Fintype.card V - 1) → Fin (mlstBitWidth (Fintype.card V) (d + 1) + 1) → ℝ) //
      ∀ i : Fin (Fintype.card V - 1), UnitCommitment.IsBinaryVec (p.2 i) ∧
        boundedBinaryVal (1 + mlstBitWidth (Fintype.card V) d) (p.2 i) = (p.1 i : ℝ) }
  let mkStep : ∀ (d : ℕ) (val : Fin (Fintype.card V - 1) → ℕ)
      (_hval : ∀ i : Fin (Fintype.card V - 1), val i ≤ 1 + mlstBitWidth (Fintype.card V) d),
      Step d := fun d val hval ↦ by
    choose z hz using fun i ↦ exists_isBinaryVec_boundedBinaryVal_eq (by omega) (hval i)
    exact ⟨⟨val, z⟩, hz⟩
  let seq : ∀ d : ℕ, Step d := Nat.rec
    (mkStep 0 (fun i ↦ (orderingTree w).degree (w.ord ⟨i.1, by omega⟩) - 1) (fun i ↦ by
      have hne_mem : w.ord ⟨i.1, by omega⟩ ∉
          (orderingTree w).neighborFinset (w.ord ⟨i.1, by omega⟩) := by simp
      have hsub : (orderingTree w).neighborFinset (w.ord ⟨i.1, by omega⟩) ⊆
          Finset.univ.erase (w.ord ⟨i.1, by omega⟩) :=
        fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxeq ↦ hne_mem (hxeq ▸ hx), Finset.mem_univ x⟩
      have hdeg_le : (orderingTree w).degree (w.ord ⟨i.1, by omega⟩) ≤ Fintype.card V - 1 := by
        simpa [SimpleGraph.card_neighborFinset_eq_degree] using
          (Finset.card_le_card hsub).trans (by simp)
      change (orderingTree w).degree (w.ord ⟨i.1, by omega⟩) - 1 ≤ 1 + (Fintype.card V - 1)
      omega))
    (fun d prev ↦ mkStep (d + 1) (fun i ↦ (Finset.univ.filter fun j ↦ prev.1.2 i j = 1).card)
      (fun i ↦ (Finset.card_filter_le _ _).trans (by simp [add_comm])))
  let u : MLSTVar V → ℝ := packMLSTVar (ordPosX w) (ordParY w) (fun d i ↦ (seq d.1).1.2 i)
  have hxu : mlstPosX u = ordPosX w := mlstPosX_packMLSTVar _ _ _
  have hyu : mlstParY u = ordParY w := mlstParY_packMLSTVar _ _ _
  have hzu : ∀ d, mlstSlackZ u d = (seq d.1).1.2 := fun d ↦ mlstSlackZ_packMLSTVar _ _ _ d
  have hu : UnitCommitment.IsBinaryVec u :=
    (isBinaryVec_iff_mlst u).mpr
      ⟨hxu ▸ isBinaryMatrix_ordPosX w, hyu ▸ isBinaryMatrix_ordParY w,
        fun d i ↦ congrFun (hzu d) i ▸ ((seq d.1).2 i).1⟩
  have hpen : mlstCounterPenalty u = 0 := by
    refine (mlstCounterPenalty_eq_zero_iff u).mpr ⟨fun i ↦ ?_, fun d hd1 hd i ↦ ?_⟩
    · rw [mlstCounter_def]
      have hval0 := ((seq 0).2 i).2
      have hdeg := degree_orderingTree_pos w ⟨i.1, by omega⟩
      have hilt : i.1 < Fintype.card V - 1 := i.2
      simp only [hilt, ↓reduceDIte] at hdeg
      have hdeg_pos : 1 ≤ (orderingTree w).degree (w.ord ⟨i.1, by omega⟩) := by
        have hcard_gt : 1 < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
        obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp hcard_gt
        have hex_ne : ∃ v' : V, v' ≠ w.ord ⟨i.1, by omega⟩ :=
          if h : a = w.ord ⟨i.1, by omega⟩ then ⟨b, fun hb ↦ hab (h.trans hb.symm)⟩ else ⟨a, h⟩
        rcases hex_ne with ⟨v', hv'⟩
        rcases htree.connected.preconnected (w.ord ⟨i.1, by omega⟩) v' with ⟨p⟩
        cases p with
        | nil => exact absurd rfl hv'.symm
        | @cons _ y _ hadj _ =>
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
      have hcast : (((orderingTree w).degree (w.ord ⟨i.1, by omega⟩) - 1 : ℕ) : ℝ) =
          ((orderingTree w).degree (w.ord ⟨i.1, by omega⟩) : ℝ) - 1 := by
        simpa using Nat.cast_sub hdeg_pos
      have h01 : (if 0 < i.1 then (1 : ℝ) else 0) + (if i.1 = 0 then (1 : ℝ) else 0) = 1 := by
        by_cases hi0 : i.1 = 0 <;> simp [hi0, Nat.pos_iff_ne_zero]
      have hseq0 : (seq 0).1.1 i = (orderingTree w).degree (w.ord ⟨i.1, by omega⟩) - 1 := rfl
      simp only [u, mlstSlackZ_packMLSTVar, mlstParY_packMLSTVar]
      rw [mlstFirstDepthIdx_def]; dsimp only
      rw [hval0, hseq0, hcast]
      linarith
    · rw [mlstCounter_def]
      have hval_d := ((seq d).2 i).2
      have hstep_val : (seq d).1.1 i =
          (Finset.univ.filter fun j ↦ (seq (d - 1)).1.2 i j = 1).card := by
        obtain ⟨m, hm⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
        subst hm; rfl
      have hbits : mlstBitSum ((seq (d - 1)).1.2 i) =
          ((Finset.univ.filter fun j ↦ (seq (d - 1)).1.2 i j = 1).card : ℝ) := by
        rw [mlstBitSum_def, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases (UnitCommitment.isBinaryVec_iff _).mp ((seq (d - 1)).2 i).1 j with h0 | h0 <;>
          simp [h0]
      simp only [u, mlstSlackZ_packMLSTVar]
      rw [hval_d, hstep_val, hbits]
  exact ⟨u, hu, hxu, hyu, hpen,
    mlstTreeObj_eq_leaf_card_of_counterPenalty_eq_zero hn lamB hu w hxu hyu hpen⟩

private lemma spanningTree_to_ordering {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) (T : G.SpanningTree) :
    ∃ w : RootedTreeOrdering V (Fintype.card V), orderingTree w = T.toSimpleGraph := by
  classical
  let S : Set V := ↑(Finset.univ : Finset V)
  let e : S ≃ V :=
    { toFun := fun x ↦ x.1,
      invFun := fun v ↦ ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩,
      left_inv := fun _ ↦ Subtype.ext rfl,
      right_inv := fun _ ↦ rfl }
  have hiso : T.toSimpleGraph.induce S ≃g T.toSimpleGraph :=
    { toEquiv := e, map_rel_iff' := Iff.rfl }
  rcases exists_validTreeWitness_of_isKTreeSubgraph (by omega)
      (⟨T.le, Finset.card_univ, fun _ _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        hiso.isTree_iff.mpr T.isTree⟩ :
        IsKTreeSubgraph G (Fintype.card V) Finset.univ T.toSimpleGraph) with ⟨w, _, hw⟩
  exact ⟨w, hw⟩

private lemma one_le_penalty_sum_of_ne_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : ∀ d : Fin (mlstDepth (Fintype.card V)),
      Fin (mlstBitWidth (Fintype.card V) (d.1 + 1) + 1) → ℕ)
    {u : MLSTVar V → ℝ} (hu : UnitCommitment.IsBinaryVec u)
    (hne : nonEdgePenalty G (mlstPosX u) (mlstParY u) +
      spanningStructuralPenalty (mlstPosX u) (mlstParY u) + mlstCounterPenaltyWith w u ≠ 0) :
    1 ≤ nonEdgePenalty G (mlstPosX u) (mlstParY u) +
      spanningStructuralPenalty (mlstPosX u) (mlstParY u) + mlstCounterPenaltyWith w u := by
  classical
  have hx_bin : IsBinaryMatrix (mlstPosX u) := ((isBinaryVec_iff_mlst u).mp hu).1
  have hy_bin : IsBinaryMatrix (mlstParY u) := ((isBinaryVec_iff_mlst u).mp hu).2.1
  have hp1 := nonEdgePenalty_nonneg G hx_bin hy_bin
  have hp2 := spanningStructuralPenalty_nonneg hx_bin hy_bin
  have hp3 := mlstCounterPenaltyWith_nonneg w u
  by_cases hst : spanningStructuralPenalty (mlstPosX u) (mlstParY u) = 0
  · rcases (spanningStructuralPenalty_eq_zero_iff rfl hx_bin hy_bin).mp hst with ⟨w₀, hxw, hyw⟩
    by_cases hne_edge : nonEdgePenalty G (mlstPosX u) (mlstParY u) = 0
    · have := one_le_mlstCounterPenaltyWith_of_ne_zero w hu (fun hc ↦ hne (by linarith)); linarith
    · have := one_le_nonEdgePenalty_of_not_le G w₀ (fun hle ↦
        hne_edge (hxw ▸ hyw ▸ (nonEdgePenalty_witness_eq_zero_iff G w₀).mpr hle))
      rw [← hxw, ← hyw] at this; linarith
  · have := one_le_spanningStructuralPenalty_of_not rfl hx_bin hy_bin (fun henc ↦
      hst ((spanningStructuralPenalty_eq_zero_iff rfl hx_bin hy_bin).mpr henc))
    linarith

private lemma mlstHamiltonianWith_feasible_value {V : Type*} [Fintype V]
    (sTree : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (lamA lamB : ℝ) (w : RootedTreeOrdering V (Fintype.card V)) (hle : orderingTree w ≤ G) :
    ∃ u : MLSTVar V → ℝ, UnitCommitment.IsBinaryVec u ∧
      mlstHamiltonianWith sTree (mlstCounterWeight (Fintype.card V)) G lamA lamB u =
        sTree * (lamB * ((orderingTree w).leafFinset.card : ℝ)) := by
  classical
  rcases exists_binaryVec_of_rootedTreeOrdering hn lamB w with ⟨u, hu, hxu, hyu, hpen, hobj⟩
  refine ⟨u, hu, ?_⟩
  rw [mlstHamiltonianWith_def, hxu, hyu,
    (nonEdgePenalty_witness_eq_zero_iff G w).mpr hle,
    (spanningStructuralPenalty_eq_zero_iff rfl (isBinaryMatrix_ordPosX w)
      (isBinaryMatrix_ordParY w)).mpr ⟨w, rfl, rfl⟩]
  rw [← mlstCounterPenalty_def, hpen, hobj]; ring

private lemma decode_valid_ordering_of_pen_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) (sTree lamA lamB : ℝ)
    {u : MLSTVar V → ℝ} (hu : UnitCommitment.IsBinaryVec u)
    (hpen0 : nonEdgePenalty G (mlstPosX u) (mlstParY u) +
      spanningStructuralPenalty (mlstPosX u) (mlstParY u) +
      mlstCounterPenaltyWith (mlstCounterWeight (Fintype.card V)) u = 0) :
    ∃ w : RootedTreeOrdering V (Fintype.card V),
      mlstPosX u = ordPosX w ∧ mlstParY u = ordParY w ∧ orderingTree w ≤ G ∧
      mlstHamiltonianWith sTree (mlstCounterWeight (Fintype.card V)) G lamA lamB u =
        sTree * (lamB * ((orderingTree w).leafFinset.card : ℝ)) := by
  have hx_bin : IsBinaryMatrix (mlstPosX u) := ((isBinaryVec_iff_mlst u).mp hu).1
  have hy_bin : IsBinaryMatrix (mlstParY u) := ((isBinaryVec_iff_mlst u).mp hu).2.1
  have hp1 := nonEdgePenalty_nonneg G hx_bin hy_bin
  have hp2 := spanningStructuralPenalty_nonneg hx_bin hy_bin
  have hp3 := mlstCounterPenaltyWith_nonneg (mlstCounterWeight (Fintype.card V)) u
  have hst0 : spanningStructuralPenalty (mlstPosX u) (mlstParY u) = 0 := by linarith
  have hne0 : nonEdgePenalty G (mlstPosX u) (mlstParY u) = 0 := by linarith
  have hcp0 : mlstCounterPenalty u = 0 := by
    rw [mlstCounterPenalty_def]; linarith
  rcases (spanningStructuralPenalty_eq_zero_iff rfl hx_bin hy_bin).mp hst0 with ⟨w, hxw, hyw⟩
  refine ⟨w, hxw, hyw, (nonEdgePenalty_witness_eq_zero_iff G w).mp (hxw ▸ hyw ▸ hne0), ?_⟩
  rw [mlstHamiltonianWith_def, hne0, hst0, ← mlstCounterPenalty_def, hcp0,
    mlstTreeObj_eq_leaf_card_of_counterPenalty_eq_zero hn lamB hu w hxw hyw hcp0]
  ring

private lemma mlstHamiltonianWith_signed_optimal_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hconn : G.Connected) {sTree lamA lamB : ℝ} (hs : sTree = 1 ∨ sTree = -1)
    (hB : 0 < lamB) (hAB : lamB * (Fintype.card V : ℝ) < lamA) (u : MLSTVar V → ℝ) :
    Optimization.Qubo.IsQUBOMinSol
        (mlstQuboMatrixWith sTree (mlstCounterWeight (Fintype.card V)) G lamA lamB)
        (mlstQuboLinearWith sTree (mlstCounterWeight (Fintype.card V)) lamA lamB)
        (mlstQuboConstWith (V := V) sTree lamA lamB) u ↔
      UnitCommitment.IsBinaryVec u ∧ mlstCounterPenalty u = 0 ∧
        ∃ w : RootedTreeOrdering V (Fintype.card V),
          mlstPosX u = ordPosX w ∧ mlstParY u = ordParY w ∧
          ∃ (_hle : orderingTree w ≤ G),
            ∀ (T' : G.SpanningTree) [DecidableRel T'.toSimpleGraph.Adj],
              sTree * (orderingTree w).leafFinset.card ≤
                sTree * T'.toSimpleGraph.leafFinset.card := by
  classical
  constructor
  · intro hmin
    have hu : UnitCommitment.IsBinaryVec u := hmin.isBinaryVec
    rcases hconn.exists_isTree_le with ⟨T₀_g, hT₀_le, hT₀_tree⟩
    rcases spanningTree_to_ordering G hn ⟨T₀_g, hT₀_le, hT₀_tree⟩ with ⟨w₀, hw₀⟩
    rcases mlstHamiltonianWith_feasible_value sTree G hn lamA lamB w₀ (hw₀ ▸ hT₀_le) with
      ⟨u₀, hu₀, hval₀⟩
    have hle_u₀ :
        mlstHamiltonianWith sTree (mlstCounterWeight (Fintype.card V)) G lamA lamB u ≤
          mlstHamiltonianWith sTree (mlstCounterWeight (Fintype.card V)) G lamA lamB u₀ := by
      have hq := hmin.le_of_isBinaryVec hu₀
      rwa [quboObj_mlstQuboMatrixWith_eq sTree _ G lamA lamB hu,
        quboObj_mlstQuboMatrixWith_eq sTree _ G lamA lamB hu₀] at hq
    have hcard_le₀ : ((orderingTree w₀).leafFinset.card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (orderingTree w₀).leafFinset)
    have hpen0 : nonEdgePenalty G (mlstPosX u) (mlstParY u) +
        spanningStructuralPenalty (mlstPosX u) (mlstParY u) +
        mlstCounterPenaltyWith (mlstCounterWeight (Fintype.card V)) u = 0 := by
      by_contra hne
      have hge1 := one_le_penalty_sum_of_ne_zero G (mlstCounterWeight (Fintype.card V)) hu hne
      have hbounds := mlstTreeObj_bounds (by omega) hB hu
      rcases hs with rfl | rfl
      · rw [mlstHamiltonianWith_def, one_mul] at hle_u₀
        rw [hval₀, one_mul] at hle_u₀; nlinarith
      · rw [mlstHamiltonianWith_def] at hle_u₀; rw [hval₀] at hle_u₀
        have : (0 : ℝ) ≤ lamB * ((orderingTree w₀).leafFinset.card : ℝ) := by positivity
        nlinarith
    have hx_bin : IsBinaryMatrix (mlstPosX u) := ((isBinaryVec_iff_mlst u).mp hu).1
    have hy_bin : IsBinaryMatrix (mlstParY u) := ((isBinaryVec_iff_mlst u).mp hu).2.1
    have hp1 := nonEdgePenalty_nonneg G hx_bin hy_bin
    have hp2 := spanningStructuralPenalty_nonneg hx_bin hy_bin
    have hp3 := mlstCounterPenaltyWith_nonneg (mlstCounterWeight (Fintype.card V)) u
    have hcp0 : mlstCounterPenalty u = 0 := by rw [mlstCounterPenalty_def]; linarith
    rcases decode_valid_ordering_of_pen_zero G hn sTree lamA lamB hu hpen0 with
      ⟨w, hxw, hyw, hw_le, hT_obj⟩
    refine ⟨hu, hcp0, w, hxw, hyw, hw_le, fun T' _ ↦ ?_⟩
    rcases spanningTree_to_ordering G hn T' with ⟨w', hw'⟩
    rcases mlstHamiltonianWith_feasible_value sTree G hn lamA lamB w' (hw' ▸ T'.le) with
      ⟨u', hu', hval'⟩
    have hle' :
        mlstHamiltonianWith sTree (mlstCounterWeight (Fintype.card V)) G lamA lamB u ≤
          mlstHamiltonianWith sTree (mlstCounterWeight (Fintype.card V)) G lamA lamB u' := by
      have hq := hmin.le_of_isBinaryVec hu'
      rwa [quboObj_mlstQuboMatrixWith_eq sTree _ G lamA lamB hu,
        quboObj_mlstQuboMatrixWith_eq sTree _ G lamA lamB hu'] at hq
    rw [hT_obj, hval', hw'] at hle'
    have hmul : lamB * (sTree * ((orderingTree w).leafFinset.card : ℝ)) ≤
        lamB * (sTree * (T'.toSimpleGraph.leafFinset.card : ℝ)) := by linarith
    exact (mul_le_mul_iff_of_pos_left hB).mp hmul
  · rintro ⟨hu, hcp, w, hxw, hyw, hle, hopt⟩
    rw [Optimization.Qubo.isQUBOMinSol_def]
    refine ⟨hu, fun u' hu' ↦ ?_⟩
    rw [quboObj_mlstQuboMatrixWith_eq sTree _ G lamA lamB hu,
      quboObj_mlstQuboMatrixWith_eq sTree _ G lamA lamB hu']
    have hne0 : nonEdgePenalty G (mlstPosX u) (mlstParY u) = 0 :=
      hxw ▸ hyw ▸ (nonEdgePenalty_witness_eq_zero_iff G w).mpr hle
    have hst0 : spanningStructuralPenalty (mlstPosX u) (mlstParY u) = 0 :=
      hxw ▸ hyw ▸ (spanningStructuralPenalty_eq_zero_iff rfl (isBinaryMatrix_ordPosX w)
        (isBinaryMatrix_ordParY w)).mpr ⟨w, rfl, rfl⟩
    have hcp' : mlstCounterPenaltyWith (mlstCounterWeight (Fintype.card V)) u = 0 := by
      rw [← mlstCounterPenalty_def]; exact hcp
    have hu_val :
        mlstHamiltonianWith sTree (mlstCounterWeight (Fintype.card V)) G lamA lamB u =
          sTree * (lamB * ((orderingTree w).leafFinset.card : ℝ)) := by
      rw [mlstHamiltonianWith_def, hne0, hst0, hcp',
        mlstTreeObj_eq_leaf_card_of_counterPenalty_eq_zero hn lamB hu w hxw hyw hcp]
      ring
    by_cases hpen : nonEdgePenalty G (mlstPosX u') (mlstParY u') +
        spanningStructuralPenalty (mlstPosX u') (mlstParY u') +
        mlstCounterPenaltyWith (mlstCounterWeight (Fintype.card V)) u' = 0
    · rcases decode_valid_ordering_of_pen_zero G hn sTree lamA lamB hu' hpen with
        ⟨w', _, _, hw'_le, hval'⟩
      rw [hu_val, hval']
      let T' : G.SpanningTree :=
        ⟨orderingTree w', hw'_le, isTree_orderingTree_of_card (by omega) rfl w'⟩
      have hle_card := hopt T'
      have hmul : lamB * (sTree * ((orderingTree w).leafFinset.card : ℝ)) ≤
          lamB * (sTree * (T'.toSimpleGraph.leafFinset.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hle_card (le_of_lt hB)
      linarith
    · have hge1 := one_le_penalty_sum_of_ne_zero G (mlstCounterWeight (Fintype.card V)) hu' hpen
      have hbounds := mlstTreeObj_bounds (by omega) hB hu'
      have hcard_le : ((orderingTree w).leafFinset.card : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast (Finset.card_le_univ (orderingTree w).leafFinset)
      rcases hs with rfl | rfl
      · rw [hu_val, mlstHamiltonianWith_def, one_mul, one_mul]; nlinarith
      · rw [hu_val, mlstHamiltonianWith_def]
        have : (0 : ℝ) ≤ lamB * ((orderingTree w).leafFinset.card : ℝ) := by positivity
        nlinarith

/-- **Exact QUBO Ground-State Soundness and Optimality for MLST** (`paper.tex:357-360`, repaired):
on any connected graph with `2 \le |V|` and `\lambda_A > \lambda_B |V| > 0`, a vector `u` is a
global binary minimizer of `mlstQuboMatrix G lamA lamB` iff `u` is binary, has zero counter
penalty, and encodes a spanning tree of `G` achieving the minimum possible number of leaves. -/
theorem mlst_qubo_sound_and_optimal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hconn : G.Connected) {lamA lamB : ℝ} (hB : 0 < lamB)
    (hAB : lamB * (Fintype.card V : ℝ) < lamA) (u : MLSTVar V → ℝ) :
    Optimization.Qubo.IsQUBOMinSol (mlstQuboMatrix G lamA lamB)
        (mlstQuboLinear lamA lamB) (mlstQuboConst (V := V) lamA lamB) u ↔
      UnitCommitment.IsBinaryVec u ∧ mlstCounterPenalty u = 0 ∧
        ∃ w : RootedTreeOrdering V (Fintype.card V),
          mlstPosX u = ordPosX w ∧ mlstParY u = ordParY w ∧
          ∃ (hle : orderingTree w ≤ G),
            IsMLSTSpanningTree G
              ⟨orderingTree w, hle, isTree_orderingTree_of_card (by omega) rfl w⟩ := by
  classical
  rw [mlstQuboMatrix_def, mlstQuboLinear_def, mlstQuboConst_def,
    mlstHamiltonianWith_signed_optimal_iff G hn hconn (Or.inl rfl) hB hAB u]
  constructor
  · rintro ⟨hu, hcp, w, hxw, hyw, hle, hopt⟩
    refine ⟨hu, hcp, w, hxw, hyw, hle, fun T' ↦ ?_⟩
    have h := hopt T'
    simp only [one_mul] at h
    exact_mod_cast h
  · rintro ⟨hu, hcp, w, hxw, hyw, hle, hopt⟩
    refine ⟨hu, hcp, w, hxw, hyw, hle, fun T' _ ↦ ?_⟩
    simp only [one_mul]
    exact_mod_cast hopt T'

/-- **Exact QUBO Ground-State Soundness and Optimality for Maximum Leaf Spanning Tree**
(`paper.tex:365`, repaired): on any connected graph with `2 \le |V|` and
`\lambda_A > \lambda_B |V| > 0`, a vector `u` is a global binary minimizer of
`maxLeafQuboMatrix G lamA lamB` iff `u` is binary, has zero counter penalty, and encodes a
spanning tree of `G` maximizing the number of leaves. -/
theorem maxLeaf_qubo_sound_and_optimal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hconn : G.Connected) {lamA lamB : ℝ} (hB : 0 < lamB)
    (hAB : lamB * (Fintype.card V : ℝ) < lamA) (u : MLSTVar V → ℝ) :
    Optimization.Qubo.IsQUBOMinSol (maxLeafQuboMatrix G lamA lamB)
        (maxLeafQuboLinear lamA lamB) (maxLeafQuboConst (V := V) lamA lamB) u ↔
      UnitCommitment.IsBinaryVec u ∧ mlstCounterPenalty u = 0 ∧
        ∃ w : RootedTreeOrdering V (Fintype.card V),
          mlstPosX u = ordPosX w ∧ mlstParY u = ordParY w ∧
          ∃ (hle : orderingTree w ≤ G),
            IsMaxLeafSpanningTree G
              ⟨orderingTree w, hle, isTree_orderingTree_of_card (by omega) rfl w⟩ := by
  classical
  rw [maxLeafQuboMatrix_def, maxLeafQuboLinear_def, maxLeafQuboConst_def,
    mlstHamiltonianWith_signed_optimal_iff G hn hconn (Or.inr rfl) hB hAB u]
  constructor
  · rintro ⟨hu, hcp, w, hxw, hyw, hle, hopt⟩
    refine ⟨hu, hcp, w, hxw, hyw, hle, fun T' ↦ ?_⟩
    have h := hopt T'
    have hreal : (T'.toSimpleGraph.leafFinset.card : ℝ) ≤
        ((orderingTree w).leafFinset.card : ℝ) := by linarith
    exact_mod_cast hreal
  · rintro ⟨hu, hcp, w, hxw, hyw, hle, hopt⟩
    refine ⟨hu, hcp, w, hxw, hyw, hle, fun T' _ ↦ ?_⟩
    have hnat : T'.toSimpleGraph.leafFinset.card ≤ (orderingTree w).leafFinset.card := hopt T'
    have hreal : (T'.toSimpleGraph.leafFinset.card : ℝ) ≤
        ((orderingTree w).leafFinset.card : ℝ) := by exact_mod_cast hnat
    linarith

/-- Existence of an optimal QUBO ground state for MLST on any connected graph with `2 ≤ |V|`. -/
theorem exists_isQUBOMinSol_mlst {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hconn : G.Connected) {lamA lamB : ℝ} (hB : 0 < lamB)
    (hAB : lamB * (Fintype.card V : ℝ) < lamA) :
    ∃ (u : MLSTVar V → ℝ) (w : RootedTreeOrdering V (Fintype.card V)),
      Optimization.Qubo.IsQUBOMinSol (mlstQuboMatrix G lamA lamB)
        (mlstQuboLinear lamA lamB) (mlstQuboConst (V := V) lamA lamB) u ∧
      mlstPosX u = ordPosX w ∧ mlstParY u = ordParY w ∧
      ∃ (hle : orderingTree w ≤ G),
        IsMLSTSpanningTree G
          ⟨orderingTree w, hle, isTree_orderingTree_of_card (by omega) rfl w⟩ := by
  classical
  let trees : Finset (SimpleGraph V) :=
    Finset.univ.filter fun T : SimpleGraph V ↦ T ≤ G ∧ T.IsTree
  have hne : trees.Nonempty := by
    rcases hconn.exists_isTree_le with ⟨T₀, hle₀, ht₀⟩
    exact ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle₀, ht₀⟩⟩
  rcases trees.exists_min_image (fun T : SimpleGraph V ↦ T.leafFinset.card) hne with
    ⟨Tmin, hTmin_mem, hTmin_le⟩
  rcases Finset.mem_filter.mp hTmin_mem with ⟨_, hTmin_G, hTmin_tree⟩
  rcases spanningTree_to_ordering G hn ⟨Tmin, hTmin_G, hTmin_tree⟩ with ⟨w, hw⟩
  rcases exists_binaryVec_of_rootedTreeOrdering hn lamB w with ⟨u, hu, hxw, hyw, hpen, _⟩
  have hle : orderingTree w ≤ G := hw ▸ hTmin_G
  have hmlst :
      IsMLSTSpanningTree G
        ⟨orderingTree w, hle, isTree_orderingTree_of_card (by omega) rfl w⟩ := by
    intro T'
    have hmem : T'.toSimpleGraph ∈ trees :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, T'.le, T'.isTree⟩
    have hmin := hTmin_le T'.toSimpleGraph hmem
    simpa [hw] using hmin
  have hsol : Optimization.Qubo.IsQUBOMinSol (mlstQuboMatrix G lamA lamB)
      (mlstQuboLinear lamA lamB) (mlstQuboConst (V := V) lamA lamB) u :=
    (mlst_qubo_sound_and_optimal G hn hconn hB hAB u).mpr
      ⟨hu, hpen, w, hxw, hyw, hle, hmlst⟩
  exact ⟨u, w, hsol, hxw, hyw, hle, hmlst⟩

/-- Existence of an optimal QUBO ground state for Maximum Leaf Spanning Tree on any connected
graph with `2 ≤ |V|`. -/
theorem exists_isQUBOMinSol_maxLeaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hconn : G.Connected) {lamA lamB : ℝ} (hB : 0 < lamB)
    (hAB : lamB * (Fintype.card V : ℝ) < lamA) :
    ∃ (u : MLSTVar V → ℝ) (w : RootedTreeOrdering V (Fintype.card V)),
      Optimization.Qubo.IsQUBOMinSol (maxLeafQuboMatrix G lamA lamB)
        (maxLeafQuboLinear lamA lamB) (maxLeafQuboConst (V := V) lamA lamB) u ∧
      mlstPosX u = ordPosX w ∧ mlstParY u = ordParY w ∧
      ∃ (hle : orderingTree w ≤ G),
        IsMaxLeafSpanningTree G
          ⟨orderingTree w, hle, isTree_orderingTree_of_card (by omega) rfl w⟩ := by
  classical
  let trees : Finset (SimpleGraph V) :=
    Finset.univ.filter fun T : SimpleGraph V ↦ T ≤ G ∧ T.IsTree
  have hne : trees.Nonempty := by
    rcases hconn.exists_isTree_le with ⟨T₀, hle₀, ht₀⟩
    exact ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle₀, ht₀⟩⟩
  rcases trees.exists_max_image (fun T : SimpleGraph V ↦ T.leafFinset.card) hne with
    ⟨Tmax, hTmax_mem, hTmax_le⟩
  rcases Finset.mem_filter.mp hTmax_mem with ⟨_, hTmax_G, hTmax_tree⟩
  rcases spanningTree_to_ordering G hn ⟨Tmax, hTmax_G, hTmax_tree⟩ with ⟨w, hw⟩
  rcases exists_binaryVec_of_rootedTreeOrdering hn lamB w with ⟨u, hu, hxw, hyw, hpen, _⟩
  have hle : orderingTree w ≤ G := hw ▸ hTmax_G
  have hmax :
      IsMaxLeafSpanningTree G
        ⟨orderingTree w, hle, isTree_orderingTree_of_card (by omega) rfl w⟩ := by
    intro T'
    have hmem : T'.toSimpleGraph ∈ trees :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, T'.le, T'.isTree⟩
    have hle' := hTmax_le T'.toSimpleGraph hmem
    simpa [hw] using hle'
  have hsol : Optimization.Qubo.IsQUBOMinSol (maxLeafQuboMatrix G lamA lamB)
      (maxLeafQuboLinear lamA lamB) (maxLeafQuboConst (V := V) lamA lamB) u :=
    (maxLeaf_qubo_sound_and_optimal G hn hconn hB hAB u).mpr
      ⟨hu, hpen, w, hxw, hyw, hle, hmax⟩
  exact ⟨u, w, hsol, hxw, hyw, hle, hmax⟩

/-- Joint non-vacuity witness on `K_4 = (⊤ : SimpleGraph (Fin 4))` with `λ_B = 1`, `λ_A = 5`:
the hypotheses of `mlst_qubo_sound_and_optimal` and `maxLeaf_qubo_sound_and_optimal` hold
jointly, strictly outperforming the zero vector in both formulations. -/
theorem mlst_and_maxLeaf_concrete_witness :
    (∃ u : MLSTVar (Fin 4) → ℝ,
      Optimization.Qubo.IsQUBOMinSol (mlstQuboMatrix (⊤ : SimpleGraph (Fin 4)) 5 1)
        (mlstQuboLinear 5 1) (mlstQuboConst (V := Fin 4) 5 1) u ∧
      Optimization.Qubo.quboObj (mlstQuboMatrix (⊤ : SimpleGraph (Fin 4)) 5 1)
        (mlstQuboLinear 5 1) (mlstQuboConst (V := Fin 4) 5 1) u <
      Optimization.Qubo.quboObj (mlstQuboMatrix (⊤ : SimpleGraph (Fin 4)) 5 1)
        (mlstQuboLinear 5 1) (mlstQuboConst (V := Fin 4) 5 1) 0) ∧
    (∃ v : MLSTVar (Fin 4) → ℝ,
      Optimization.Qubo.IsQUBOMinSol (maxLeafQuboMatrix (⊤ : SimpleGraph (Fin 4)) 5 1)
        (maxLeafQuboLinear 5 1) (maxLeafQuboConst (V := Fin 4) 5 1) v ∧
      Optimization.Qubo.quboObj (maxLeafQuboMatrix (⊤ : SimpleGraph (Fin 4)) 5 1)
        (maxLeafQuboLinear 5 1) (maxLeafQuboConst (V := Fin 4) 5 1) v <
      Optimization.Qubo.quboObj (maxLeafQuboMatrix (⊤ : SimpleGraph (Fin 4)) 5 1)
        (maxLeafQuboLinear 5 1) (maxLeafQuboConst (V := Fin 4) 5 1) 0) := by
  have hconn : (⊤ : SimpleGraph (Fin 4)).Connected :=
    ⟨fun u v ↦ by
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.refl u
      · exact SimpleGraph.Adj.reachable huv⟩
  have hn : 2 ≤ Fintype.card (Fin 4) := by decide
  have hB : (0 : ℝ) < 1 := by norm_num
  have hAB : (1 : ℝ) * (Fintype.card (Fin 4) : ℝ) < 5 := by norm_num
  have h0_bin : UnitCommitment.IsBinaryVec (0 : MLSTVar (Fin 4) → ℝ) :=
    (UnitCommitment.isBinaryVec_iff _).mpr fun _ ↦ Or.inl rfl
  constructor
  · rcases exists_isQUBOMinSol_mlst (⊤ : SimpleGraph (Fin 4)) hn hconn hB hAB with
      ⟨u, w, hsol, -, -, -, -⟩
    refine ⟨u, hsol, ?_⟩
    rw [quboObj_mlstQuboMatrix_eq _ 5 1 hsol.isBinaryVec,
      quboObj_mlstQuboMatrix_eq _ 5 1 h0_bin]
    have hcp : mlstCounterPenalty u = 0 :=
      ((mlst_qubo_sound_and_optimal (⊤ : SimpleGraph (Fin 4)) hn hconn hB hAB u).mp hsol).2.1
    rcases ((mlst_qubo_sound_and_optimal (⊤ : SimpleGraph (Fin 4)) hn hconn hB hAB u).mp
        hsol).2.2 with ⟨w', hxw', hyw', hle', _⟩
    have hne0 : nonEdgePenalty (⊤ : SimpleGraph (Fin 4)) (mlstPosX u) (mlstParY u) = 0 :=
      hxw' ▸ hyw' ▸ (nonEdgePenalty_witness_eq_zero_iff _ w').mpr hle'
    have hst0 : spanningStructuralPenalty (mlstPosX u) (mlstParY u) = 0 :=
      hxw' ▸ hyw' ▸ (spanningStructuralPenalty_eq_zero_iff rfl (isBinaryMatrix_ordPosX w')
        (isBinaryMatrix_ordParY w')).mpr ⟨w', rfl, rfl⟩
    have hu_le : mlstHamiltonian (⊤ : SimpleGraph (Fin 4)) 5 1 u ≤ 4 := by
      rw [mlstHamiltonian_def, mlstHamiltonianWith_def, one_mul, hne0, hst0,
        ← mlstCounterPenalty_def, hcp,
        mlstTreeObj_eq_leaf_card_of_counterPenalty_eq_zero hn 1 hsol.isBinaryVec w' hxw' hyw' hcp]
      have hcard : ((orderingTree w').leafFinset.card : ℝ) ≤ 4 := by
        exact_mod_cast (Finset.card_le_univ (orderingTree w').leafFinset)
      linarith
    have h0_ge : 5 ≤ mlstHamiltonian (⊤ : SimpleGraph (Fin 4)) 5 1 0 := by
      have hsp0 : spanningStructuralPenalty (mlstPosX (0 : MLSTVar (Fin 4) → ℝ))
          (mlstParY (0 : MLSTVar (Fin 4) → ℝ)) ≠ 0 := by
        intro hzero
        rcases (spanningStructuralPenalty_eq_zero_iff rfl
          ((isBinaryVec_iff_mlst _).mp h0_bin).1
          ((isBinaryVec_iff_mlst _).mp h0_bin).2.1).mp hzero with ⟨w₀, hxw₀, _⟩
        have h00 : ordPosX w₀ (w₀.ord ⟨0, by decide⟩) ⟨0, by decide⟩ = 0 := by
          have := congrFun (congrFun hxw₀ (w₀.ord ⟨0, by decide⟩)) ⟨0, by decide⟩
          simpa using this.symm
        rw [ordPosX_apply] at h00; simp at h00
      have hpen0 : nonEdgePenalty (⊤ : SimpleGraph (Fin 4))
            (mlstPosX (0 : MLSTVar (Fin 4) → ℝ)) (mlstParY (0 : MLSTVar (Fin 4) → ℝ)) +
          spanningStructuralPenalty (mlstPosX (0 : MLSTVar (Fin 4) → ℝ))
            (mlstParY (0 : MLSTVar (Fin 4) → ℝ)) +
          mlstCounterPenaltyWith (mlstCounterWeight (Fintype.card (Fin 4))) 0 ≠ 0 := by
        have h1 := nonEdgePenalty_nonneg (⊤ : SimpleGraph (Fin 4))
          ((isBinaryVec_iff_mlst _).mp h0_bin).1 ((isBinaryVec_iff_mlst _).mp h0_bin).2.1
        have h2 := spanningStructuralPenalty_nonneg
          ((isBinaryVec_iff_mlst _).mp h0_bin).1 ((isBinaryVec_iff_mlst _).mp h0_bin).2.1
        have h3 := mlstCounterPenaltyWith_nonneg (mlstCounterWeight (Fintype.card (Fin 4)))
          (0 : MLSTVar (Fin 4) → ℝ)
        intro hsum; apply hsp0; linarith
      have hge1 := one_le_penalty_sum_of_ne_zero (⊤ : SimpleGraph (Fin 4))
        (mlstCounterWeight (Fintype.card (Fin 4))) h0_bin hpen0
      have htree := (mlstTreeObj_bounds (by decide) hB h0_bin).1
      rw [mlstHamiltonian_def, mlstHamiltonianWith_def, one_mul]; nlinarith
    linarith
  · rcases exists_isQUBOMinSol_maxLeaf (⊤ : SimpleGraph (Fin 4)) hn hconn hB hAB with
      ⟨v, w, hsol, -, -, -, -⟩
    refine ⟨v, hsol, ?_⟩
    rw [quboObj_maxLeafQuboMatrix_eq _ 5 1 hsol.isBinaryVec,
      quboObj_maxLeafQuboMatrix_eq _ 5 1 h0_bin]
    have hcp : mlstCounterPenalty v = 0 :=
      ((maxLeaf_qubo_sound_and_optimal (⊤ : SimpleGraph (Fin 4)) hn hconn hB hAB v).mp hsol).2.1
    rcases ((maxLeaf_qubo_sound_and_optimal (⊤ : SimpleGraph (Fin 4)) hn hconn hB hAB v).mp
        hsol).2.2 with ⟨w', hxw', hyw', hle', _⟩
    have hne0 : nonEdgePenalty (⊤ : SimpleGraph (Fin 4)) (mlstPosX v) (mlstParY v) = 0 :=
      hxw' ▸ hyw' ▸ (nonEdgePenalty_witness_eq_zero_iff _ w').mpr hle'
    have hst0 : spanningStructuralPenalty (mlstPosX v) (mlstParY v) = 0 :=
      hxw' ▸ hyw' ▸ (spanningStructuralPenalty_eq_zero_iff rfl (isBinaryMatrix_ordPosX w')
        (isBinaryMatrix_ordParY w')).mpr ⟨w', rfl, rfl⟩
    have hv_le : maxLeafHamiltonian (⊤ : SimpleGraph (Fin 4)) 5 1 v ≤ 0 := by
      rw [maxLeafHamiltonian_def, mlstHamiltonianWith_def, hne0, hst0,
        ← mlstCounterPenalty_def, hcp,
        mlstTreeObj_eq_leaf_card_of_counterPenalty_eq_zero hn 1 hsol.isBinaryVec w' hxw' hyw' hcp]
      have : (0 : ℝ) ≤ ((orderingTree w').leafFinset.card : ℝ) := by positivity
      linarith
    have h0_gt : 0 < maxLeafHamiltonian (⊤ : SimpleGraph (Fin 4)) 5 1 0 := by
      have hsp0 : spanningStructuralPenalty (mlstPosX (0 : MLSTVar (Fin 4) → ℝ))
          (mlstParY (0 : MLSTVar (Fin 4) → ℝ)) ≠ 0 := by
        intro hzero
        rcases (spanningStructuralPenalty_eq_zero_iff rfl
          ((isBinaryVec_iff_mlst _).mp h0_bin).1
          ((isBinaryVec_iff_mlst _).mp h0_bin).2.1).mp hzero with ⟨w₀, hxw₀, _⟩
        have h00 : ordPosX w₀ (w₀.ord ⟨0, by decide⟩) ⟨0, by decide⟩ = 0 := by
          have := congrFun (congrFun hxw₀ (w₀.ord ⟨0, by decide⟩)) ⟨0, by decide⟩
          simpa using this.symm
        rw [ordPosX_apply] at h00; simp at h00
      have hpen0 : nonEdgePenalty (⊤ : SimpleGraph (Fin 4))
            (mlstPosX (0 : MLSTVar (Fin 4) → ℝ)) (mlstParY (0 : MLSTVar (Fin 4) → ℝ)) +
          spanningStructuralPenalty (mlstPosX (0 : MLSTVar (Fin 4) → ℝ))
            (mlstParY (0 : MLSTVar (Fin 4) → ℝ)) +
          mlstCounterPenaltyWith (mlstCounterWeight (Fintype.card (Fin 4))) 0 ≠ 0 := by
        have h1 := nonEdgePenalty_nonneg (⊤ : SimpleGraph (Fin 4))
          ((isBinaryVec_iff_mlst _).mp h0_bin).1 ((isBinaryVec_iff_mlst _).mp h0_bin).2.1
        have h2 := spanningStructuralPenalty_nonneg
          ((isBinaryVec_iff_mlst _).mp h0_bin).1 ((isBinaryVec_iff_mlst _).mp h0_bin).2.1
        have h3 := mlstCounterPenaltyWith_nonneg (mlstCounterWeight (Fintype.card (Fin 4)))
          (0 : MLSTVar (Fin 4) → ℝ)
        intro hsum; apply hsp0; linarith
      have hge1 := one_le_penalty_sum_of_ne_zero (⊤ : SimpleGraph (Fin 4))
        (mlstCounterWeight (Fintype.card (Fin 4))) h0_bin hpen0
      have htree := (mlstTreeObj_bounds (by decide) hB h0_bin).2
      rw [maxLeafHamiltonian_def, mlstHamiltonianWith_def]; nlinarith
    linarith

/-- Rooted ordering of the 3-leaf star `K_{1,3}` on `Fin 4` (`0` connected to `1, 2, 3`). -/
@[expose]
def k4StarOrdering : RootedTreeOrdering (Fin 4) 4 where
  ord := Function.Embedding.refl (Fin 4)
  par _ _ := ⟨0, by decide⟩
  par_lt _ hi := hi

lemma k4StarOrdering_def :
    k4StarOrdering =
      { ord := Function.Embedding.refl (Fin 4)
        par := fun _ _ ↦ ⟨0, by decide⟩
        par_lt := fun _ hi ↦ hi } :=
  rfl

/-- Rooted ordering of the 2-leaf spanning path `P_4` on `Fin 4` (`0 - 1 - 2 - 3`). -/
@[expose]
def k4PathOrdering : RootedTreeOrdering (Fin 4) 4 where
  ord := Function.Embedding.refl (Fin 4)
  par i _ := ⟨i.1 - 1, by omega⟩
  par_lt _ hi := by dsimp only; omega

lemma k4PathOrdering_def :
    k4PathOrdering =
      { ord := Function.Embedding.refl (Fin 4)
        par := fun i _ ↦ ⟨i.1 - 1, by omega⟩
        par_lt := fun _ hi ↦ by dsimp only; omega } :=
  rfl

/-- Falsified slack assignment on `Fin 4` exploiting the zero remainder weight
`paperMlstWeight 4 0 2 = 3 + 1 - 2^2 = 0` (`paper.tex:309-311`). -/
@[expose]
def k4StarSlack (d : Fin (mlstDepth (Fintype.card (Fin 4))))
    (i : Fin (Fintype.card (Fin 4) - 1))
    (j : Fin (mlstBitWidth (Fintype.card (Fin 4)) (d.1 + 1) + 1)) : ℝ :=
  if d.1 = 0 then
    if (i.1 = 0 ∧ (j.1 = 1 ∨ j.1 = 2)) ∨ ((i.1 = 1 ∨ i.1 = 2) ∧ j.1 = 2) then 1 else 0
  else
    if i.1 = 0 ∨ ((i.1 = 1 ∨ i.1 = 2) ∧ j.1 = 0) then 1 else 0

lemma k4StarSlack_def (d : Fin (mlstDepth (Fintype.card (Fin 4))))
    (i : Fin (Fintype.card (Fin 4) - 1))
    (j : Fin (mlstBitWidth (Fintype.card (Fin 4)) (d.1 + 1) + 1)) :
    k4StarSlack d i j =
      if d.1 = 0 then
        if (i.1 = 0 ∧ (j.1 = 1 ∨ j.1 = 2)) ∨ ((i.1 = 1 ∨ i.1 = 2) ∧ j.1 = 2) then 1 else 0
      else
        if i.1 = 0 ∨ ((i.1 = 1 ∨ i.1 = 2) ∧ j.1 = 0) then 1 else 0 :=
  rfl

/-- Complete `Fin 4` QUBO assignment encoding `k4StarOrdering` with falsified leaf bits. -/
@[expose]
def k4StarVec : MLSTVar (Fin 4) → ℝ :=
  packMLSTVar (ordPosX k4StarOrdering) (ordParY k4StarOrdering) k4StarSlack

lemma k4StarVec_def :
    k4StarVec = packMLSTVar (ordPosX k4StarOrdering) (ordParY k4StarOrdering) k4StarSlack :=
  rfl

private lemma mlstDepth_four : mlstDepth 4 = 2 := by
  rw [mlstDepth_def, iterLog2_of_two_le (by decide), iterLog2_of_two_le (by decide),
    iterLog2_of_le_one (by decide)]
  decide

private lemma mlstBitWidth_four_zero : mlstBitWidth 4 0 = 3 := by rw [mlstBitWidth_zero]

private lemma mlstBitWidth_four_one : mlstBitWidth 4 1 = 2 := by
  rw [mlstBitWidth_succ, mlstBitWidth_four_zero]; decide

private lemma mlstBitWidth_four_two : mlstBitWidth 4 2 = 1 := by
  rw [mlstBitWidth_succ, mlstBitWidth_four_one]; decide

/-- Bit index `2` is valid in the first slack layer on `Fin 4` (`M_1 + 1 = 3`). -/
lemma fin4_first_bit2_lt : 2 < mlstBitWidth 4 ((mlstFirstDepthIdx 4).1 + 1) + 1 := by
  rw [mlstFirstDepthIdx_def]; dsimp only; rw [zero_add, mlstBitWidth_four_one]; omega

private lemma fin4_isLeaf_iff (w : RootedTreeOrdering (Fin 4) 4) (v : Fin 4) :
    (orderingTree w).IsLeaf v ↔
      (Finset.univ.filter fun u : Fin 4 ↦
        ∃ (i : Fin 4) (hi : 1 ≤ i.1),
          (w.ord ⟨(w.par i hi).1, by omega⟩ = u ∧ w.ord i = v) ∨
            (w.ord ⟨(w.par i hi).1, by omega⟩ = v ∧ w.ord i = u)).card = 1 := by
  classical
  suffices h : (orderingTree w).neighborFinset v =
      Finset.univ.filter fun u : Fin 4 ↦
        ∃ (i : Fin 4) (hi : 1 ≤ i.1),
          (w.ord ⟨(w.par i hi).1, by omega⟩ = u ∧ w.ord i = v) ∨
            (w.ord ⟨(w.par i hi).1, by omega⟩ = v ∧ w.ord i = u) by
    rw [SimpleGraph.isLeaf_iff_degree_eq_one, ← SimpleGraph.card_neighborFinset_eq_degree, h]
  ext u
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    orderingTree_adj_iff]
  constructor
  · rintro ⟨i, hi, h | h⟩
    · exact ⟨i, hi, Or.inr h⟩
    · exact ⟨i, hi, Or.inl h⟩
  · rintro ⟨i, hi, h | h⟩
    · exact ⟨i, hi, Or.inr h⟩
    · exact ⟨i, hi, Or.inl h⟩

private lemma k4Star_leaf_card : (orderingTree k4StarOrdering).leafFinset.card = 3 := by
  have hfilt : (orderingTree k4StarOrdering).leafFinset =
      Finset.univ.filter fun v : Fin 4 ↦
        (Finset.univ.filter fun u : Fin 4 ↦
          ∃ (i : Fin 4) (hi : 1 ≤ i.1),
            (k4StarOrdering.ord ⟨(k4StarOrdering.par i hi).1, by omega⟩ = u ∧
              k4StarOrdering.ord i = v) ∨
            (k4StarOrdering.ord ⟨(k4StarOrdering.par i hi).1, by omega⟩ = v ∧
              k4StarOrdering.ord i = u)).card = 1 := by
    ext v; rw [SimpleGraph.mem_leafFinset, fin4_isLeaf_iff]; simp
  rw [hfilt]; decide

private lemma k4Path_leaf_card : (orderingTree k4PathOrdering).leafFinset.card = 2 := by
  have hfilt : (orderingTree k4PathOrdering).leafFinset =
      Finset.univ.filter fun v : Fin 4 ↦
        (Finset.univ.filter fun u : Fin 4 ↦
          ∃ (i : Fin 4) (hi : 1 ≤ i.1),
            (k4PathOrdering.ord ⟨(k4PathOrdering.par i hi).1, by omega⟩ = u ∧
              k4PathOrdering.ord i = v) ∨
            (k4PathOrdering.ord ⟨(k4PathOrdering.par i hi).1, by omega⟩ = v ∧
              k4PathOrdering.ord i = u)).card = 1 := by
    ext v; rw [SimpleGraph.mem_leafFinset, fin4_isLeaf_iff]; simp
  rw [hfilt]; decide

/-- **Section 5.3 Erratum Counterexample on `K_4`** (`paper.tex:309-311, 357-360`):
for `|V| = 4`, the literal remainder weight `M_0 + 1 - 2^{M_1} = 3 + 1 - 2^2 = 0` vanishes, so
`paperMlstHamiltonian` attains its global QUBO minimum `\lambda_B` at `k4StarVec` (encoding the
3-leaf star `K_{1,3}`) rather than a 2-leaf spanning path `P_4` (which attains `2 \lambda_B` in the
repaired `mlstHamiltonian`). -/
theorem paperMlstHamiltonian_suboptimal_star_on_K4 {lamA lamB : ℝ}
    (hB : 0 < lamB) (hAB : 4 * lamB < lamA) :
    paperMlstWeight 4 (mlstFirstDepthIdx 4) ⟨2, fin4_first_bit2_lt⟩ = 0 ∧
      UnitCommitment.IsBinaryVec k4StarVec ∧
      Optimization.Qubo.IsQUBOMinSol (paperMlstQuboMatrix (⊤ : SimpleGraph (Fin 4)) lamA lamB)
        (paperMlstQuboLinear lamA lamB) (paperMlstQuboConst (V := Fin 4) lamA lamB) k4StarVec ∧
      paperMlstHamiltonian (⊤ : SimpleGraph (Fin 4)) lamA lamB k4StarVec = lamB ∧
      (∃ uPath : MLSTVar (Fin 4) → ℝ, UnitCommitment.IsBinaryVec uPath ∧
        mlstHamiltonian (⊤ : SimpleGraph (Fin 4)) lamA lamB uPath = 2 * lamB) ∧
      (orderingTree k4PathOrdering).leafFinset.card = 2 ∧
      (orderingTree k4StarOrdering).leafFinset.card = 3 ∧
      mlstPosX k4StarVec = ordPosX k4StarOrdering ∧
      mlstParY k4StarVec = ordParY k4StarOrdering ∧
      ∃ (hle : orderingTree k4StarOrdering ≤ (⊤ : SimpleGraph (Fin 4))),
        ¬ IsMLSTSpanningTree (⊤ : SimpleGraph (Fin 4))
          ⟨orderingTree k4StarOrdering, hle,
            isTree_orderingTree_of_card (by decide) rfl k4StarOrdering⟩ := by
  have hw0 : paperMlstWeight 4 (mlstFirstDepthIdx 4) ⟨2, fin4_first_bit2_lt⟩ = 0 := by
    rw [paperMlstWeight_def]
    simp only [mlstFirstDepthIdx_def, zero_add, mlstBitWidth_four_zero, mlstBitWidth_four_one]
    decide
  have hx_star : mlstPosX k4StarVec = ordPosX k4StarOrdering := mlstPosX_packMLSTVar _ _ _
  have hy_star : mlstParY k4StarVec = ordParY k4StarOrdering := mlstParY_packMLSTVar _ _ _
  have hbin : UnitCommitment.IsBinaryVec k4StarVec :=
    (isBinaryVec_iff_mlst k4StarVec).mpr
      ⟨hx_star ▸ isBinaryMatrix_ordPosX k4StarOrdering,
        hy_star ▸ isBinaryMatrix_ordParY k4StarOrdering, fun d i ↦
        (UnitCommitment.isBinaryVec_iff _).mpr fun j ↦ by
          simp only [k4StarVec, mlstSlackZ_packMLSTVar, k4StarSlack]; split_ifs <;> simp⟩
  have hstar_le : orderingTree k4StarOrdering ≤ (⊤ : SimpleGraph (Fin 4)) := fun u v hadj ↦ by
    rcases (orderingTree_adj_iff _ _ _).mp hadj with ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      · simp only [SimpleGraph.top_adj, ne_eq, Fin.ext_iff, k4StarOrdering,
          Function.Embedding.refl_apply]
        omega
  have hpath_le : orderingTree k4PathOrdering ≤ (⊤ : SimpleGraph (Fin 4)) := fun u v hadj ↦ by
    rcases (orderingTree_adj_iff _ _ _).mp hadj with ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      · simp only [SimpleGraph.top_adj, ne_eq, Fin.ext_iff, k4PathOrdering,
          Function.Embedding.refl_apply]
        omega
  have hord : ∀ (v : Fin 4) (i : Fin (Fintype.card (Fin 4) - 1)),
      mlstParY k4StarVec v i = if i.1 = 0 ∧ v ≠ 0 then 1 else 0 := by
    intro v i
    dsimp only [k4StarVec]
    rw [mlstParY_packMLSTVar]
    erw [ordParY_apply]
    split_ifs with hex h1 h1
    · rfl
    · exfalso
      rcases hex with ⟨u, hu, huv, h0⟩
      dsimp only [k4StarOrdering, Function.Embedding.refl_apply] at huv h0
      have hv_pos : 1 ≤ v.1 := huv ▸ hu
      exact h1 ⟨(congrArg Fin.val h0).symm, fun hv0 ↦ by simp [hv0] at hv_pos⟩
    · exfalso
      exact hex ⟨v, by omega, rfl, Fin.ext h1.1.symm⟩
    · rfl
  have hcp_zero : paperMlstCounterPenalty k4StarVec = 0 := by
    rw [paperMlstCounterPenalty_def, mlstCounterPenaltyWith_def]
    have hp1 : (∑ i : Fin (Fintype.card (Fin 4) - 1),
        (weightedSlackCounter (paperMlstWeight (Fintype.card (Fin 4)))
            (mlstFirstDepthIdx (Fintype.card (Fin 4)))
            (mlstSlackZ k4StarVec (mlstFirstDepthIdx (Fintype.card (Fin 4))) i) +
          (if i.1 = 0 then (1 : ℝ) else 0) - ∑ v : Fin 4, mlstParY k4StarVec v i) ^ 2) = 0 := by
      simp only [hord]
      simp only [weightedSlackCounter_def, mlstFirstDepthIdx_def, k4StarVec,
        mlstSlackZ_packMLSTVar, k4StarSlack, paperMlstWeight_def, Finset.sum_fin_eq_sum_range,
        Fintype.card_fin, zero_add, mlstBitWidth_four_zero, mlstBitWidth_four_one,
        Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    have hp2 : (∑ d : Fin (mlstDepth (Fintype.card (Fin 4))),
        if h : 1 ≤ d.1 then
          ∑ i : Fin (Fintype.card (Fin 4) - 1),
            (weightedSlackCounter (paperMlstWeight (Fintype.card (Fin 4))) d
                (mlstSlackZ k4StarVec d i) -
              mlstBitSum (mlstSlackZ k4StarVec ⟨d.1 - 1, by omega⟩ i)) ^ 2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      rcases d with ⟨dv, hdv⟩
      have hdv' : dv < 2 := by
        have h2 : mlstDepth (Fintype.card (Fin 4)) = 2 := by rw [Fintype.card_fin, mlstDepth_four]
        omega
      rcases (by omega : dv = 0 ∨ dv = 1) with rfl | rfl
      · simp
      · have hw2 : mlstBitWidth 4 (1 + 1) = 1 := mlstBitWidth_four_two
        simp only [weightedSlackCounter_def, mlstBitSum_def, k4StarVec,
          mlstSlackZ_packMLSTVar, k4StarSlack, paperMlstWeight_def, Finset.sum_fin_eq_sum_range,
          Fintype.card_fin, hw2, mlstBitWidth_four_one,
          Finset.sum_range_succ, Finset.sum_range_zero]
        rw [mlstBitWidth_four_one]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
    rw [hp1, hp2, add_zero]
  have htree_star : mlstTreeObj lamB k4StarVec = lamB := by
    rw [mlstTreeObj_def]
    simp only [mlstFinalBit0_def, mlstFinalBit1_def, mlstLastDepthIdx_def, k4StarVec,
      mlstSlackZ_packMLSTVar, k4StarSlack]
    simp only [Fintype.card_fin, mlstDepth_four]
    change lamB * (1 + ∑ i : Fin 3, _) = lamB
    simp only [Fin.sum_univ_three]
    norm_num
  have hham_star : paperMlstHamiltonian (⊤ : SimpleGraph (Fin 4)) lamA lamB k4StarVec = lamB := by
    rw [paperMlstHamiltonian_def, mlstHamiltonianWith_def, one_mul, htree_star]
    have hne0 : nonEdgePenalty (⊤ : SimpleGraph (Fin 4))
        (mlstPosX k4StarVec) (mlstParY k4StarVec) = 0 := by
      rw [hx_star, hy_star]
      exact (nonEdgePenalty_witness_eq_zero_iff
        (⊤ : SimpleGraph (Fin 4)) k4StarOrdering).mpr hstar_le
    have hsp0 : spanningStructuralPenalty (mlstPosX k4StarVec) (mlstParY k4StarVec) = 0 := by
      rw [hx_star, hy_star]
      exact (spanningStructuralPenalty_eq_zero_iff rfl (isBinaryMatrix_ordPosX k4StarOrdering)
        (isBinaryMatrix_ordParY k4StarOrdering)).mpr ⟨k4StarOrdering, rfl, rfl⟩
    have hcp0 : mlstCounterPenaltyWith (paperMlstWeight (Fintype.card (Fin 4))) k4StarVec = 0 := by
      rw [← paperMlstCounterPenalty_def]; exact hcp_zero
    rw [hne0, hsp0, hcp0]; ring
  have hmin_star :
      Optimization.Qubo.IsQUBOMinSol (paperMlstQuboMatrix (⊤ : SimpleGraph (Fin 4)) lamA lamB)
        (paperMlstQuboLinear lamA lamB) (paperMlstQuboConst (V := Fin 4) lamA lamB) k4StarVec := by
    rw [Optimization.Qubo.isQUBOMinSol_def]
    refine ⟨hbin, fun u' hu' ↦ ?_⟩
    rw [quboObj_paperMlstQuboMatrix_eq _ lamA lamB hbin,
      quboObj_paperMlstQuboMatrix_eq _ lamA lamB hu', hham_star]
    by_cases hpen : nonEdgePenalty (⊤ : SimpleGraph (Fin 4)) (mlstPosX u') (mlstParY u') +
        spanningStructuralPenalty (mlstPosX u') (mlstParY u') +
        mlstCounterPenaltyWith (paperMlstWeight (Fintype.card (Fin 4))) u' = 0
    · rw [paperMlstHamiltonian_def, mlstHamiltonianWith_def, one_mul, hpen, mul_zero, add_zero]
      exact (mlstTreeObj_bounds (by decide) hB hu').1
    · have hge1 := one_le_penalty_sum_of_ne_zero (⊤ : SimpleGraph (Fin 4))
        (paperMlstWeight (Fintype.card (Fin 4))) hu' hpen
      have htree_lo := (mlstTreeObj_bounds (by decide) hB hu').1
      rw [paperMlstHamiltonian_def, mlstHamiltonianWith_def, one_mul]; nlinarith
  rcases mlstHamiltonianWith_feasible_value 1 (⊤ : SimpleGraph (Fin 4)) (by decide)
      lamA lamB k4PathOrdering hpath_le with ⟨uPath, huPath, hvalPath⟩
  have hham_path : mlstHamiltonian (⊤ : SimpleGraph (Fin 4)) lamA lamB uPath = 2 * lamB := by
    rw [mlstHamiltonian_def, hvalPath]
    change (1 : ℝ) * (lamB * ((orderingTree k4PathOrdering).leafFinset.card : ℝ)) = 2 * lamB
    rw [k4Path_leaf_card]; norm_num; ring
  have hnot_mlst :
      ¬ IsMLSTSpanningTree (⊤ : SimpleGraph (Fin 4))
        ⟨orderingTree k4StarOrdering, hstar_le,
          isTree_orderingTree_of_card (by decide) rfl k4StarOrdering⟩ := by
    intro hmlst
    have hle_cards := hmlst ⟨orderingTree k4PathOrdering, hpath_le,
      isTree_orderingTree_of_card (by decide) rfl k4PathOrdering⟩
    dsimp only at hle_cards
    rw [k4Star_leaf_card, k4Path_leaf_card] at hle_cards
    omega
  exact ⟨hw0, hbin, hmin_star, hham_star, ⟨uPath, huPath, hham_path⟩,
    k4Path_leaf_card, k4Star_leaf_card, hx_star, hy_star, hstar_le, hnot_mlst⟩

end SoundnessOptimalityAndErratum

end Papers.arxiv_2209_05024
