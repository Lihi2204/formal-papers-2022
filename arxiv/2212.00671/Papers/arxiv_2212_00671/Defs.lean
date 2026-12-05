module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Biswas, "Prasatul Matrix: A Direct
   Comparison Approach for Analyzing Evolutionary Optimization Algorithms", arXiv:2212.00671
   (v1), https://arxiv.org/abs/2212.00671. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.FairAggregation.Owa
public import PaperLib.Statistics.Clustering.Standardization
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prasatul Matrix and Direct Comparison Measures: Definitions and Structure

Core definitions and structural identities for the direct comparison framework introduced by
Anupam Biswas (`arXiv:2212.00671v1`):

1. **Universe statistics and optima**: `optima`, `universeVec`, `universeList` (built on
   `Optimization.sortedVec`), `universeBest` ($U_b$), `universeWorst` ($U_w$), and
   `universeMean` ($U_\sigma$, built on `ProbabilityTheory.sampleMean`), together with the ordering
   `U_b ≤ U_σ ≤ U_w`.
2. **Comparability and optimality levels**: `comparabilityLevel1..3` ($L_1^c, L_2^c, L_3^c$),
   `optimalityLevel1..3` ($L_1^o, L_2^o, L_3^o$), and their finite partition theorems.
3. **Prasatul matrix**: `prasatulMatrix` $\mathcal{L}_{ij} = |L_i^c \cap L_j^o|$ on
   `Matrix (Fin 3) (Fin 3) ℕ`, total-count conservation $\sum_{i,j} \mathcal{L}_{ij} = n$, and
   the structural vanishing identity $\mathcal{L}_{31} = 0$.

## Main declarations

- `Papers.arxiv_2212_00671.optima`, `Papers.arxiv_2212_00671.universeList`,
  `Papers.arxiv_2212_00671.universeBest`, `Papers.arxiv_2212_00671.universeMean`,
  `Papers.arxiv_2212_00671.universeWorst`.
- `Papers.arxiv_2212_00671.comparabilityLevel1`, `Papers.arxiv_2212_00671.comparabilityLevel2`,
  `Papers.arxiv_2212_00671.comparabilityLevel3`, `Papers.arxiv_2212_00671.comparabilityLevel`.
- `Papers.arxiv_2212_00671.optimalityLevel1`, `Papers.arxiv_2212_00671.optimalityLevel2`,
  `Papers.arxiv_2212_00671.optimalityLevel3`, `Papers.arxiv_2212_00671.optimalityLevel`.
- `Papers.arxiv_2212_00671.prasatulMatrix`, `Papers.arxiv_2212_00671.sum_prasatulMatrix`,
  `Papers.arxiv_2212_00671.prasatulMatrix_lose_best_eq_zero`.

## Source correspondence

From `bare_jrnl_main.tex` (`arXiv:2212.00671v1`):
- Section 2.1 (lines 91–151): `optima`, `universeVec`, `universeList`, `universeBest`,
  `universeMean`, `universeWorst`.
- Section 2.2 (lines 155–212): `comparabilityLevel1..3`, `optimalityLevel1..3`.
- Section 2.3 (lines 223–240): `prasatulMatrix`.

## Formalization Notes

See `README.md#formalization-notes` for `arXiv:2212.00671v1` notes on $\arg\min$ vs $\min$ in
the optima definition.
-/

public section

namespace Papers.arxiv_2212_00671

open PaperLib
open scoped BigOperators Matrix

/-! ### Preliminary Definitions: Optima and Universe Statistics -/

section PreliminaryDefs

/-- Optimal minimum value $O = \min_{x \in S} f(x)$ of an objective function $f$ on a nonempty
finite search space $S$. -/
noncomputable def optima {S : Type*} [Fintype S] [Nonempty S] (f : S → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty f

/-- Unfolding lemma for `optima`. -/
lemma optima_def {S : Type*} [Fintype S] [Nonempty S] :
    (optima : (S → ℝ) → ℝ) = fun f ↦ Finset.univ.inf' Finset.univ_nonempty f := by
  rfl

/-- Evaluation lemma for `optima`. -/
@[simp, grind =]
lemma optima_apply {S : Type*} [Fintype S] [Nonempty S] (f : S → ℝ) :
    optima f = Finset.univ.inf' Finset.univ_nonempty f := by
  rfl

/-- The objective value at every search-space point is bounded below by `optima f`. -/
theorem optima_le {S : Type*} [Fintype S] [Nonempty S] (f : S → ℝ) (x : S) :
    optima f ≤ f x :=
  Finset.inf'_le f (Finset.mem_univ x)

/-- Lower-bound characterization for `optima f`. -/
theorem le_optima_iff {S : Type*} [Fintype S] [Nonempty S] (f : S → ℝ) (c : ℝ) :
    c ≤ optima f ↔ ∀ x : S, c ≤ f x := by
  simp [optima_apply, Finset.le_inf'_iff]

/-- Concatenation of the $n$ trial solutions `p` and `q` into a single `2n`-vector indexed by
`Fin (n + n)`. -/
noncomputable def universeVec {n : ℕ} (p q : Fin n → ℝ) : Fin (n + n) → ℝ :=
  Sum.elim p q ∘ finSumFinEquiv.symm

/-- Unfolding lemma for `universeVec`. -/
lemma universeVec_def {n : ℕ} (p q : Fin n → ℝ) :
    universeVec p q = Sum.elim p q ∘ finSumFinEquiv.symm := by
  rfl

/-- Evaluation of `universeVec` on left indices via `finSumFinEquiv`. -/
lemma universeVec_inl {n : ℕ} (p q : Fin n → ℝ) (i : Fin n) :
    universeVec p q (finSumFinEquiv (Sum.inl i)) = p i := by
  rw [universeVec_def, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]

/-- Evaluation of `universeVec` on right indices via `finSumFinEquiv`. -/
lemma universeVec_inr {n : ℕ} (p q : Fin n → ℝ) (j : Fin n) :
    universeVec p q (finSumFinEquiv (Sum.inr j)) = q j := by
  rw [universeVec_def, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]

/-- Simp-normal evaluation of `universeVec` on left cast indices `Fin.castAdd n i`. -/
@[simp, grind =]
lemma universeVec_castAdd {n : ℕ} (p q : Fin n → ℝ) (i : Fin n) :
    universeVec p q (Fin.castAdd n i) = p i := by
  rw [← finSumFinEquiv_apply_left, universeVec_inl]

/-- Simp-normal evaluation of `universeVec` on right shifted indices `j.addNat n`. -/
@[simp, grind =]
lemma universeVec_addNat {n : ℕ} (p q : Fin n → ℝ) (j : Fin n) :
    universeVec p q (j.addNat n) = q j := by
  rw [← Fin.natAdd_eq_addNat, ← finSumFinEquiv_apply_right, universeVec_inr]

/-- Nondecreasing ordered universe list $U = [u_1, \dots, u_{2n}]$ comprising all $2n$ solutions
from `p` and `q`, via `Optimization.sortedVec`. -/
noncomputable def universeList {n : ℕ} (p q : Fin n → ℝ) : Fin (n + n) → ℝ :=
  Optimization.sortedVec (universeVec p q)

/-- Unfolding lemma for `universeList`. -/
lemma universeList_def {n : ℕ} (p q : Fin n → ℝ) :
    universeList p q = Optimization.sortedVec (universeVec p q) := by
  rfl

/-- The ordered universe list `universeList p q` is monotone nondecreasing. -/
theorem monotone_universeList {n : ℕ} (p q : Fin n → ℝ) :
    Monotone (universeList p q) :=
  Optimization.monotone_sortedVec (universeVec p q)

/-- Universe Best $U_b$: minimum of all $2n$ solutions across `p` and `q`. -/
noncomputable def universeBest {n : ℕ} [NeZero n] (p q : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (Sum.elim p q)

/-- Unfolding lemma for `universeBest`. -/
lemma universeBest_def {n : ℕ} [NeZero n] (p q : Fin n → ℝ) :
    universeBest p q = Finset.univ.inf' Finset.univ_nonempty (Sum.elim p q) := by
  rfl

/-- Every coordinate of `p` is at least `universeBest p q`. -/
theorem universeBest_le_left {n : ℕ} [NeZero n] (p q : Fin n → ℝ) (i : Fin n) :
    universeBest p q ≤ p i :=
  Finset.inf'_le (Sum.elim p q) (Finset.mem_univ (Sum.inl i))

/-- Every coordinate of `q` is at least `universeBest p q`. -/
theorem universeBest_le_right {n : ℕ} [NeZero n] (p q : Fin n → ℝ) (i : Fin n) :
    universeBest p q ≤ q i :=
  Finset.inf'_le (Sum.elim p q) (Finset.mem_univ (Sum.inr i))

/-- Characterization of lower bounds on `universeBest p q`. -/
theorem le_universeBest_iff {n : ℕ} [NeZero n] (p q : Fin n → ℝ) (c : ℝ) :
    c ≤ universeBest p q ↔ (∀ i, c ≤ p i) ∧ (∀ i, c ≤ q i) := by
  simp only [universeBest_def, Finset.le_inf'_iff, Finset.mem_univ, true_implies, Sum.forall,
    Sum.elim_inl, Sum.elim_inr]

/-- If both `p` and `q` consist of evaluations of `f`, then `optima f ≤ universeBest p q`. -/
theorem optima_le_universeBest {S : Type*} [Fintype S] [Nonempty S] {n : ℕ} [NeZero n]
    (f : S → ℝ) (xp xq : Fin n → S) :
    optima f ≤ universeBest (f ∘ xp) (f ∘ xq) := by
  rw [le_universeBest_iff]
  exact ⟨fun i ↦ optima_le f (xp i), fun i ↦ optima_le f (xq i)⟩

/-- Universe Worst $U_w$: maximum of all $2n$ solutions across `p` and `q`. -/
noncomputable def universeWorst {n : ℕ} [NeZero n] (p q : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (Sum.elim p q)

/-- Unfolding lemma for `universeWorst`. -/
lemma universeWorst_def {n : ℕ} [NeZero n] (p q : Fin n → ℝ) :
    universeWorst p q = Finset.univ.sup' Finset.univ_nonempty (Sum.elim p q) := by
  rfl

/-- Every coordinate of `p` is at most `universeWorst p q`. -/
theorem left_le_universeWorst {n : ℕ} [NeZero n] (p q : Fin n → ℝ) (i : Fin n) :
    p i ≤ universeWorst p q :=
  Finset.le_sup' (Sum.elim p q) (Finset.mem_univ (Sum.inl i))

/-- Every coordinate of `q` is at most `universeWorst p q`. -/
theorem right_le_universeWorst {n : ℕ} [NeZero n] (p q : Fin n → ℝ) (i : Fin n) :
    q i ≤ universeWorst p q :=
  Finset.le_sup' (Sum.elim p q) (Finset.mem_univ (Sum.inr i))

/-- Characterization of upper bounds on `universeWorst p q`. -/
theorem universeWorst_le_iff {n : ℕ} [NeZero n] (p q : Fin n → ℝ) (c : ℝ) :
    universeWorst p q ≤ c ↔ (∀ i, p i ≤ c) ∧ (∀ i, q i ≤ c) := by
  simp only [universeWorst_def, Finset.sup'_le_iff, Finset.mem_univ, true_implies, Sum.forall,
    Sum.elim_inl, Sum.elim_inr]

/-- Universe Mean $U_\sigma$: arithmetic mean of all $2n$ best solutions in `p` and `q`,
defined via `ProbabilityTheory.sampleMean`. -/
noncomputable def universeMean {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean (Sum.elim p q)

/-- Unfolding lemma for `universeMean`. -/
lemma universeMean_def {n : ℕ} (p q : Fin n → ℝ) :
    universeMean p q = ProbabilityTheory.sampleMean (Sum.elim p q) := by
  rfl

/-- Explicit sum formula for `universeMean p q`. -/
lemma universeMean_eq_div {n : ℕ} (p q : Fin n → ℝ) :
    universeMean p q = (∑ i, p i + ∑ i, q i) / (2 * n : ℝ) := by
  rw [universeMean_def, ProbabilityTheory.sampleMean_apply, Fintype.sum_sum_type,
    Fintype.card_sum, Fintype.card_fin]
  simp only [Sum.elim_inl, Sum.elim_inr]
  push_cast
  ring

/-- The sample mean of the sorted universe list `universeList p q` equals `universeMean p q`. -/
theorem sampleMean_universeList_eq_universeMean {n : ℕ} (p q : Fin n → ℝ) :
    ProbabilityTheory.sampleMean (universeList p q) = universeMean p q := by
  rw [universeList_def, ProbabilityTheory.sampleMean_apply, Optimization.sortedVec_def,
    Fintype.card_fin]
  have hsort : (∑ i : Fin (n + n), (universeVec p q ∘ Tuple.sort (universeVec p q)) i) =
      ∑ i : Fin (n + n), universeVec p q i :=
    Equiv.sum_comp (Tuple.sort (universeVec p q)) (universeVec p q)
  rw [hsort, universeVec_def]
  have hsum : (∑ i : Fin (n + n), (Sum.elim p q ∘ finSumFinEquiv.symm) i) =
      ∑ x : Fin n ⊕ Fin n, Sum.elim p q x :=
    Equiv.sum_comp finSumFinEquiv.symm (Sum.elim p q)
  rw [hsum, universeMean_def, ProbabilityTheory.sampleMean_apply, Fintype.card_sum,
    Fintype.card_fin, ← two_mul]

/-- The first element of `universeList p q` equals `universeBest p q`. -/
theorem universeList_zero_eq_universeBest {n : ℕ} [NeZero n] (p q : Fin n → ℝ) :
    universeList p q ⟨0, Nat.add_pos_left (Nat.pos_of_ne_zero (NeZero.ne n)) n⟩ =
      universeBest p q := by
  have : NeZero (n + n) := ⟨Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero (NeZero.ne n)) n)⟩
  have h0 : (⟨0, Nat.add_pos_left (Nat.pos_of_ne_zero (NeZero.ne n)) n⟩ : Fin (n + n)) = 0 := rfl
  rw [h0, universeList_def, Optimization.sortedVec_zero_eq_inf']
  apply le_antisymm
  · rw [le_universeBest_iff]
    constructor
    · intro i
      have hi := Finset.inf'_le (universeVec p q) (Finset.mem_univ (finSumFinEquiv (Sum.inl i)))
      rwa [universeVec_inl] at hi
    · intro i
      have hi := Finset.inf'_le (universeVec p q) (Finset.mem_univ (finSumFinEquiv (Sum.inr i)))
      rwa [universeVec_inr] at hi
  · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
    rcases hk : finSumFinEquiv.symm k with i | i
    · have hk' : k = finSumFinEquiv (Sum.inl i) := ((Equiv.symm_apply_eq finSumFinEquiv).mp hk)
      rw [hk', universeVec_inl]
      exact universeBest_le_left p q i
    · have hk' : k = finSumFinEquiv (Sum.inr i) := ((Equiv.symm_apply_eq finSumFinEquiv).mp hk)
      rw [hk', universeVec_inr]
      exact universeBest_le_right p q i

/-- The last element of `universeList p q` equals `universeWorst p q`. -/
theorem universeList_last_eq_universeWorst {n : ℕ} [NeZero n] (p q : Fin n → ℝ) :
    universeList p q ⟨n + n - 1, Nat.sub_lt
      (Nat.add_pos_left (Nat.pos_of_ne_zero (NeZero.ne n)) n) Nat.one_pos⟩ =
      universeWorst p q := by
  have hpos : 0 < n + n := Nat.add_pos_left (Nat.pos_of_ne_zero (NeZero.ne n)) n
  let lastIdx : Fin (n + n) := ⟨n + n - 1, Nat.sub_lt hpos Nat.one_pos⟩
  have hlast : ∀ k : Fin (n + n), k ≤ lastIdx := fun k ↦ Nat.le_pred_of_lt k.isLt
  have hmax : ∀ k : Fin (n + n), universeList p q k ≤ universeList p q lastIdx :=
    fun k ↦ monotone_universeList p q (hlast k)
  apply le_antisymm
  · let i0 : Fin (n + n) := Tuple.sort (universeVec p q) lastIdx
    have heq : universeList p q lastIdx = universeVec p q i0 := by
      rw [universeList_def, Optimization.sortedVec_def, Function.comp_apply]
    rw [heq]
    rcases hi0 : finSumFinEquiv.symm i0 with i | i
    · have hi0' : i0 = finSumFinEquiv (Sum.inl i) := ((Equiv.symm_apply_eq finSumFinEquiv).mp hi0)
      rw [hi0', universeVec_inl]
      exact left_le_universeWorst p q i
    · have hi0' : i0 = finSumFinEquiv (Sum.inr i) := ((Equiv.symm_apply_eq finSumFinEquiv).mp hi0)
      rw [hi0', universeVec_inr]
      exact right_le_universeWorst p q i
  · rw [universeWorst_le_iff]
    constructor
    · intro i
      let idx := (Tuple.sort (universeVec p q)).symm (finSumFinEquiv (Sum.inl i))
      have hk := hmax idx
      have hid : universeList p q idx = p i := by
        rw [universeList_def, Optimization.sortedVec_def, Function.comp_apply,
          Equiv.apply_symm_apply, universeVec_inl]
      linarith
    · intro i
      let idx := (Tuple.sort (universeVec p q)).symm (finSumFinEquiv (Sum.inr i))
      have hk := hmax idx
      have hid : universeList p q idx = q i := by
        rw [universeList_def, Optimization.sortedVec_def, Function.comp_apply,
          Equiv.apply_symm_apply, universeVec_inr]
      linarith

/-- For any positive number of trials, `universeBest p q ≤ universeMean p q`. -/
theorem universeBest_le_universeMean {n : ℕ} [NeZero n] (p q : Fin n → ℝ) :
    universeBest p q ≤ universeMean p q := by
  have hcard : (0 : ℝ) < (Fintype.card (Fin n ⊕ Fin n) : ℝ) := by positivity
  rw [universeMean_def, ProbabilityTheory.sampleMean_apply, le_div_iff₀ hcard]
  calc
    universeBest p q * (Fintype.card (Fin n ⊕ Fin n) : ℝ)
      = ∑ _ : Fin n ⊕ Fin n, universeBest p q := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x : Fin n ⊕ Fin n, Sum.elim p q x := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rcases x with i | i
        · exact universeBest_le_left p q i
        · exact universeBest_le_right p q i

/-- For any positive number of trials, `universeMean p q ≤ universeWorst p q`. -/
theorem universeMean_le_universeWorst {n : ℕ} [NeZero n] (p q : Fin n → ℝ) :
    universeMean p q ≤ universeWorst p q := by
  have hcard : (0 : ℝ) < (Fintype.card (Fin n ⊕ Fin n) : ℝ) := by positivity
  rw [universeMean_def, ProbabilityTheory.sampleMean_apply, div_le_iff₀ hcard]
  calc
    ∑ x : Fin n ⊕ Fin n, Sum.elim p q x
      ≤ ∑ _ : Fin n ⊕ Fin n, universeWorst p q := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rcases x with i | i
        · exact left_le_universeWorst p q i
        · exact right_le_universeWorst p q i
    _ = universeWorst p q * (Fintype.card (Fin n ⊕ Fin n) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end PreliminaryDefs

/-! ### Comparability and Optimality Levels -/

section Levels

/-- Comparability Level 1 ($L_1^c$): trial indices where $p_i < q_i$ (primary algorithm wins). -/
noncomputable def comparabilityLevel1 {n : ℕ} (p q : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ p i < q i

/-- Comparability Level 2 ($L_2^c$): trial indices where $p_i = q_i$ (tie). -/
noncomputable def comparabilityLevel2 {n : ℕ} (p q : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ p i = q i

/-- Comparability Level 3 ($L_3^c$): trial indices where $p_i > q_i$ (primary algorithm loses). -/
noncomputable def comparabilityLevel3 {n : ℕ} (p q : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ q i < p i

/-- Membership characterization for `comparabilityLevel1`. -/
@[simp, grind =]
lemma mem_comparabilityLevel1 {n : ℕ} (p q : Fin n → ℝ) (i : Fin n) :
    i ∈ comparabilityLevel1 p q ↔ p i < q i := by
  classical
  simp [comparabilityLevel1]

/-- Membership characterization for `comparabilityLevel2`. -/
@[simp, grind =]
lemma mem_comparabilityLevel2 {n : ℕ} (p q : Fin n → ℝ) (i : Fin n) :
    i ∈ comparabilityLevel2 p q ↔ p i = q i := by
  classical
  simp [comparabilityLevel2]

/-- Membership characterization for `comparabilityLevel3`. -/
@[simp, grind =]
lemma mem_comparabilityLevel3 {n : ℕ} (p q : Fin n → ℝ) (i : Fin n) :
    i ∈ comparabilityLevel3 p q ↔ q i < p i := by
  classical
  simp [comparabilityLevel3]

/-- Indexed family of the three comparability levels (`0 ↦ Win`, `1 ↦ Tie`, `2 ↦ Lose`). -/
noncomputable def comparabilityLevel {n : ℕ} (p q : Fin n → ℝ) : Fin 3 → Finset (Fin n)
  | 0 => comparabilityLevel1 p q
  | 1 => comparabilityLevel2 p q
  | 2 => comparabilityLevel3 p q

/-- Unfolding lemma for `comparabilityLevel` at index `0`. -/
@[simp, grind =]
lemma comparabilityLevel_zero {n : ℕ} (p q : Fin n → ℝ) :
    comparabilityLevel p q 0 = comparabilityLevel1 p q := by
  rfl

/-- Unfolding lemma for `comparabilityLevel` at index `1`. -/
@[simp, grind =]
lemma comparabilityLevel_one {n : ℕ} (p q : Fin n → ℝ) :
    comparabilityLevel p q 1 = comparabilityLevel2 p q := by
  rfl

/-- Unfolding lemma for `comparabilityLevel` at index `2`. -/
@[simp, grind =]
lemma comparabilityLevel_two {n : ℕ} (p q : Fin n → ℝ) :
    comparabilityLevel p q 2 = comparabilityLevel3 p q := by
  rfl

/-- The three comparability levels are pairwise disjoint. -/
theorem pairwiseDisjoint_comparabilityLevel {n : ℕ} (p q : Fin n → ℝ) :
    ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint (comparabilityLevel p q) := by
  intro a _ b _ hab
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd rfl hab
    | exact (by
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp at hi1 hi2
        linarith)

/-- Every trial index belongs to one of the three comparability levels. -/
theorem biUnion_comparabilityLevel {n : ℕ} (p q : Fin n → ℝ) :
    (Finset.univ : Finset (Fin 3)).biUnion (comparabilityLevel p q) = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  rcases lt_trichotomy (p i) (q i) with hlt | heq | hgt
  · exact ⟨0, by simp [hlt]⟩
  · exact ⟨1, by simp [heq]⟩
  · exact ⟨2, by simp [hgt]⟩

/-- Optimality Level 1 ($L_1^o$): trial indices where $p_i \in [O, U_b]$ (Best). -/
noncomputable def optimalityLevel1 {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ O ≤ p i ∧ p i ≤ universeBest p q

/-- Optimality Level 2 ($L_2^o$): trial indices where $p_i \in (U_b, U_\sigma]$ (Average). -/
noncomputable def optimalityLevel2 {n : ℕ} [NeZero n] (p q : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ universeBest p q < p i ∧ p i ≤ universeMean p q

/-- Optimality Level 3 ($L_3^o$): trial indices where $p_i \in (U_\sigma, U_w]$ (Worst). -/
noncomputable def optimalityLevel3 {n : ℕ} [NeZero n] (p q : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ universeMean p q < p i ∧ p i ≤ universeWorst p q

/-- Membership characterization for `optimalityLevel1`. -/
@[simp, grind =]
lemma mem_optimalityLevel1 {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) (i : Fin n) :
    i ∈ optimalityLevel1 O p q ↔ O ≤ p i ∧ p i ≤ universeBest p q := by
  classical
  simp [optimalityLevel1]

/-- Membership characterization for `optimalityLevel2`. -/
@[simp, grind =]
lemma mem_optimalityLevel2 {n : ℕ} [NeZero n] (p q : Fin n → ℝ) (i : Fin n) :
    i ∈ optimalityLevel2 p q ↔ universeBest p q < p i ∧ p i ≤ universeMean p q := by
  classical
  simp [optimalityLevel2]

/-- Membership characterization for `optimalityLevel3`. -/
@[simp, grind =]
lemma mem_optimalityLevel3 {n : ℕ} [NeZero n] (p q : Fin n → ℝ) (i : Fin n) :
    i ∈ optimalityLevel3 p q ↔ universeMean p q < p i ∧ p i ≤ universeWorst p q := by
  classical
  simp [optimalityLevel3]

/-- When $O \le U_b$, membership in `optimalityLevel1` simplifies to $p_i \le U_b$. -/
theorem mem_optimalityLevel1_iff_le {n : ℕ} [NeZero n] {O : ℝ} {p q : Fin n → ℝ}
    (hO : O ≤ universeBest p q) (i : Fin n) :
    i ∈ optimalityLevel1 O p q ↔ p i ≤ universeBest p q := by
  simp only [mem_optimalityLevel1]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hO.trans (universeBest_le_left p q i), h⟩⟩

/-- Indexed family of the three optimality levels (`0 ↦ Best`, `1 ↦ Average`, `2 ↦ Worst`). -/
noncomputable def optimalityLevel {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) :
    Fin 3 → Finset (Fin n)
  | 0 => optimalityLevel1 O p q
  | 1 => optimalityLevel2 p q
  | 2 => optimalityLevel3 p q

/-- Unfolding lemma for `optimalityLevel` at index `0`. -/
@[simp, grind =]
lemma optimalityLevel_zero {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) :
    optimalityLevel O p q 0 = optimalityLevel1 O p q := by
  rfl

/-- Unfolding lemma for `optimalityLevel` at index `1`. -/
@[simp, grind =]
lemma optimalityLevel_one {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) :
    optimalityLevel O p q 1 = optimalityLevel2 p q := by
  rfl

/-- Unfolding lemma for `optimalityLevel` at index `2`. -/
@[simp, grind =]
lemma optimalityLevel_two {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) :
    optimalityLevel O p q 2 = optimalityLevel3 p q := by
  rfl

/-- The three optimality levels are pairwise disjoint. -/
theorem pairwiseDisjoint_optimalityLevel {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) :
    ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint (optimalityLevel O p q) := by
  intro a _ b _ hab
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd rfl hab
    | exact (by
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have hbm := universeBest_le_universeMean p q
        simp at hi1 hi2
        linarith)

/-- Whenever $O \le U_b$, every trial index belongs to one of the three optimality levels. -/
theorem biUnion_optimalityLevel {n : ℕ} [NeZero n] {O : ℝ} {p q : Fin n → ℝ}
    (hO : O ≤ universeBest p q) :
    (Finset.univ : Finset (Fin 3)).biUnion (optimalityLevel O p q) = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  have hlb : universeBest p q ≤ p i := universeBest_le_left p q i
  have hub : p i ≤ universeWorst p q := left_le_universeWorst p q i
  by_cases h1 : p i ≤ universeBest p q
  · exact ⟨0, by simp [hO.trans hlb, h1]⟩
  · push Not at h1
    by_cases h2 : p i ≤ universeMean p q
    · exact ⟨1, by simp [h1, h2]⟩
    · push Not at h2
      exact ⟨2, by simp [h2, hub]⟩

end Levels

/-! ### Prasatul Matrix and Partition Identities -/

section PrasatulMatrix

/-- Prasatul matrix $\mathcal{L}_{ij} = |L_i^c \cap L_j^o|$ comparing primary solution vector
`p` against alternative vector `q` relative to optima `O`. -/
noncomputable def prasatulMatrix {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) :
    Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦ (comparabilityLevel p q i ∩ optimalityLevel O p q j).card

/-- Unfolding lemma for `prasatulMatrix`. -/
lemma prasatulMatrix_def {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) :
    prasatulMatrix O p q =
      Matrix.of fun i j ↦ (comparabilityLevel p q i ∩ optimalityLevel O p q j).card := by
  rfl

/-- Entrywise evaluation of `prasatulMatrix`. -/
@[simp, grind =]
lemma prasatulMatrix_apply {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) (i j : Fin 3) :
    prasatulMatrix O p q i j = (comparabilityLevel p q i ∩ optimalityLevel O p q j).card := by
  rfl

/-- Row-wise sum across optimality levels gives the cardinality of the $i$-th comparability
level when $O \le U_b$. -/
theorem sum_row_prasatulMatrix {n : ℕ} [NeZero n] {O : ℝ} {p q : Fin n → ℝ}
    (hO : O ≤ universeBest p q) (i : Fin 3) :
    ∑ j : Fin 3, prasatulMatrix O p q i j = (comparabilityLevel p q i).card := by
  simp only [prasatulMatrix_apply]
  have hdisj :
      ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
        (fun j ↦ comparabilityLevel p q i ∩ optimalityLevel O p q j) := by
    intro j₁ hj₁ j₂ hj₂ hj
    exact (pairwiseDisjoint_optimalityLevel O p q hj₁ hj₂ hj).mono
      Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_biUnion hdisj, ← Finset.inter_biUnion, biUnion_optimalityLevel hO,
    Finset.inter_univ]

/-- Column-wise sum across comparability levels always equals the cardinality of the $j$-th
optimality level. -/
theorem sum_col_prasatulMatrix {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) (j : Fin 3) :
    ∑ i : Fin 3, prasatulMatrix O p q i j = (optimalityLevel O p q j).card := by
  simp only [prasatulMatrix_apply]
  have hdisj :
      ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
        (fun i ↦ comparabilityLevel p q i ∩ optimalityLevel O p q j) := by
    intro i₁ hi₁ i₂ hi₂ hi
    exact (pairwiseDisjoint_comparabilityLevel p q hi₁ hi₂ hi).mono
      Finset.inter_subset_left Finset.inter_subset_left
  rw [← Finset.card_biUnion hdisj, ← Finset.biUnion_inter, biUnion_comparabilityLevel,
    Finset.univ_inter]

/-- Total sum of all entries of `prasatulMatrix O p q` equals `n` whenever $O \le U_b$. -/
theorem sum_prasatulMatrix {n : ℕ} [NeZero n] {O : ℝ} {p q : Fin n → ℝ}
    (hO : O ≤ universeBest p q) :
    ∑ i : Fin 3, ∑ j : Fin 3, prasatulMatrix O p q i j = n := by
  simp_rw [sum_row_prasatulMatrix hO]
  rw [← Finset.card_biUnion (pairwiseDisjoint_comparabilityLevel p q),
    biUnion_comparabilityLevel, Finset.card_univ, Fintype.card_fin]

/-- Because $U_b \le q_k$ for all trials $k$, no trial can simultaneously satisfy $p_k > q_k$
(Lose) and $p_k \in [O, U_b]$ (Best). Thus $\mathcal{L}_{31} = 0$ unconditionally. -/
theorem prasatulMatrix_lose_best_eq_zero {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) :
    prasatulMatrix O p q 2 0 = 0 := by
  rw [prasatulMatrix_apply, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro k hk
  simp only [Finset.mem_inter, comparabilityLevel_two, mem_comparabilityLevel3,
    optimalityLevel_zero, mem_optimalityLevel1] at hk
  have hqb : universeBest p q ≤ q k := universeBest_le_right p q k
  linarith

end PrasatulMatrix

end Papers.arxiv_2212_00671
