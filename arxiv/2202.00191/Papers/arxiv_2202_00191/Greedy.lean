module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Underapproximation by
   Egyptian fractions", arXiv:2202.00191, https://arxiv.org/abs/2202.00191, DOI:
   https://doi.org/10.1016/j.jnt.2022.07.005. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.SylvesterEgyptian
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Greedy Underapproximation Algorithm and Criterion

Formalization of Sections 1 and 2 of Melvyn B. Nathanson, *Underapproximation by Egyptian
fractions* (`arXiv:2202.00191`, lines 215–497): Egyptian underapproximation sequences, the
greedy algorithm (`greedyDenom`, `greedyRem`, `greedySeq`), Sylvester's sequence (`sylvesterSeq`)
and rational generalizations (`pq_greedySeq_*`), and the interval criterion (`greedy_criterion`,
`isGreedySeq_fin_two_iff`, `converse_greedy_infinite`).

## Main declarations

* `Papers.arxiv_2202_00191.IsEgyptianSeq`
* `Papers.arxiv_2202_00191.IsUnderapproxSeq`
* `Papers.arxiv_2202_00191.IsInfiniteUnderapproxSeq`
* `Papers.arxiv_2202_00191.greedyDenom`
* `Papers.arxiv_2202_00191.greedyRem`
* `Papers.arxiv_2202_00191.greedySeq`
* `Papers.arxiv_2202_00191.greedySeqFin`
* `Papers.arxiv_2202_00191.IsGreedySeq`
* `Papers.arxiv_2202_00191.sylvesterSeq`
* `Papers.arxiv_2202_00191.isSylvesterEgyptian_sylvesterSeq`
* `Papers.arxiv_2202_00191.pq_greedySeq_zero`
* `Papers.arxiv_2202_00191.pq_greedySeq_succ`
* `Papers.arxiv_2202_00191.pq_greedySeq_sum_eq`
* `Papers.arxiv_2202_00191.pq_greedySeq_sum_eq_rat`
* `Papers.arxiv_2202_00191.greedySeq_one_eq_sylvesterSeq`
* `Papers.arxiv_2202_00191.greedy_criterion`
* `Papers.arxiv_2202_00191.isGreedySeq_fin_two_iff`
* `Papers.arxiv_2202_00191.converse_greedy_infinite`

## Source correspondence

* Section 1 (`lines 215–411`): `IsEgyptianSeq`, `IsUnderapproxSeq`, `IsInfiniteUnderapproxSeq`,
  `greedyDenom`, `greedyRem`, `greedySeq`, `sylvesterSeq`, Theorem 1
  (`Egyptian:theorem:pq-greedy-sequence`), Corollary 1 (`Egyptian:corollary:Sylvester`).
* Section 2 (`Egyptian:section:criterion`, lines 413–497): Theorem 2
  (`Egyptian:theorem:greedy-n-term-condition`), Corollary 2 (`Egyptian:corollary:GUAsequence-1`),
  Corollary 3 (`Egyptian:corollary:TheConverseAlgorithm`).
-/

public section

namespace Papers.arxiv_2202_00191

open Finset

/-! ### Egyptian sequences and underapproximations -/

/-- A tuple `x : Fin n → ℕ` is an Egyptian sequence if `2 ≤ x i` for all `i` and `Monotone x`. -/
def IsEgyptianSeq {n : ℕ} (x : Fin n → ℕ) : Prop := (∀ i : Fin n, 2 ≤ x i) ∧ Monotone x

/-- Definitional unfolding lemma for `IsEgyptianSeq`. -/
theorem isEgyptianSeq_def {n : ℕ} {x : Fin n → ℕ} :
    IsEgyptianSeq x ↔ (∀ i : Fin n, 2 ≤ x i) ∧ Monotone x := Iff.rfl

/-- Simplification characterization of `IsEgyptianSeq`. -/
@[simp, grind =] theorem isEgyptianSeq_iff {n : ℕ} {x : Fin n → ℕ} :
    IsEgyptianSeq x ↔ (∀ i : Fin n, 2 ≤ x i) ∧ Monotone x := Iff.rfl

/-- Every entry of an Egyptian sequence is at least `2`. -/
theorem IsEgyptianSeq.two_le {n : ℕ} {x : Fin n → ℕ} (hx : IsEgyptianSeq x) (i : Fin n) :
    2 ≤ x i := hx.1 i

/-- Every entry of an Egyptian sequence is strictly positive. -/
theorem IsEgyptianSeq.pos {n : ℕ} {x : Fin n → ℕ} (hx : IsEgyptianSeq x) (i : Fin n) :
    0 < x i := lt_of_lt_of_le (by decide) (hx.two_le i)

/-- An Egyptian sequence is nondecreasing. -/
theorem IsEgyptianSeq.monotone {n : ℕ} {x : Fin n → ℕ} (hx : IsEgyptianSeq x) : Monotone x := hx.2

/-- Characterization of `IsEgyptianSeq` for `2`-tuples `![a₁, a₂]`. -/
theorem isEgyptianSeq_fin_two_iff (a₁ a₂ : ℕ) :
    IsEgyptianSeq ![a₁, a₂] ↔ 2 ≤ a₁ ∧ a₁ ≤ a₂ := by
  rw [isEgyptianSeq_iff]
  refine ⟨fun ⟨h2, hm⟩ ↦ ⟨h2 0, hm (by decide : (0 : Fin 2) ≤ 1)⟩, fun ⟨h1, h12⟩ ↦ ⟨?_, ?_⟩⟩
  · intro i; fin_cases i <;> [exact h1; exact le_trans h1 h12]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- A tuple `x : Fin n → ℕ` is an `n`-term Egyptian underapproximation sequence of `θ` if it is
an Egyptian sequence and `∑ i : Fin n, 1 / (x i : ℝ) < θ`. -/
def IsUnderapproxSeq {n : ℕ} (θ : ℝ) (x : Fin n → ℕ) : Prop :=
  IsEgyptianSeq x ∧ ∑ i : Fin n, (1 : ℝ) / (x i : ℝ) < θ

/-- Definitional unfolding lemma for `IsUnderapproxSeq`. -/
theorem isUnderapproxSeq_def {n : ℕ} {θ : ℝ} {x : Fin n → ℕ} :
    IsUnderapproxSeq θ x ↔ IsEgyptianSeq x ∧ ∑ i : Fin n, (1 : ℝ) / (x i : ℝ) < θ := Iff.rfl

/-- Simplification characterization of `IsUnderapproxSeq`. -/
@[simp, grind =] theorem isUnderapproxSeq_iff {n : ℕ} {θ : ℝ} {x : Fin n → ℕ} :
    IsUnderapproxSeq θ x ↔ IsEgyptianSeq x ∧ ∑ i : Fin n, (1 : ℝ) / (x i : ℝ) < θ := Iff.rfl

/-- Underlying `IsEgyptianSeq` property of an underapproximation sequence. -/
theorem IsUnderapproxSeq.isEgyptianSeq {n : ℕ} {θ : ℝ} {x : Fin n → ℕ}
    (hx : IsUnderapproxSeq θ x) : IsEgyptianSeq x := hx.1

/-- Reciprocal sum bound of an underapproximation sequence. -/
theorem IsUnderapproxSeq.sum_lt {n : ℕ} {θ : ℝ} {x : Fin n → ℕ} (hx : IsUnderapproxSeq θ x) :
    ∑ i : Fin n, (1 : ℝ) / (x i : ℝ) < θ := hx.2

/-- Characterization of `IsUnderapproxSeq θ ![a₁, a₂]` for `2`-tuples. -/
theorem isUnderapproxSeq_fin_two_iff (θ : ℝ) (a₁ a₂ : ℕ) :
    IsUnderapproxSeq θ ![a₁, a₂] ↔ 2 ≤ a₁ ∧ a₁ ≤ a₂ ∧ (1 : ℝ) / a₁ + 1 / a₂ < θ := by
  rw [isUnderapproxSeq_iff, isEgyptianSeq_fin_two_iff, Fin.sum_univ_two]; simp [and_assoc]

/-- An infinite sequence `x : ℕ → ℕ` is an infinite Egyptian underapproximation sequence of `θ`
if every prefix `fun i : Fin n ↦ x i` (`1 ≤ n`) is an `n`-term underapproximation of `θ`. -/
def IsInfiniteUnderapproxSeq (θ : ℝ) (x : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsUnderapproxSeq θ (fun i : Fin n ↦ x i)

/-- Definitional unfolding lemma for `IsInfiniteUnderapproxSeq`. -/
theorem isInfiniteUnderapproxSeq_def {θ : ℝ} {x : ℕ → ℕ} :
    IsInfiniteUnderapproxSeq θ x ↔
      ∀ n : ℕ, 1 ≤ n → IsUnderapproxSeq θ (fun i : Fin n ↦ x i) := Iff.rfl

/-- Simplification characterization of `IsInfiniteUnderapproxSeq`. -/
@[simp, grind =] theorem isInfiniteUnderapproxSeq_iff {θ : ℝ} {x : ℕ → ℕ} :
    IsInfiniteUnderapproxSeq θ x ↔
      ∀ n : ℕ, 1 ≤ n → IsUnderapproxSeq θ (fun i : Fin n ↦ x i) := Iff.rfl

/-- `(2, 3, 7, 43)` is a `4`-term Egyptian underapproximation sequence of `1`. -/
theorem isUnderapproxSeq_one_two_three_seven_fortyThree :
    IsUnderapproxSeq 1 ![2, 3, 7, 43] := by
  rw [isUnderapproxSeq_iff, isEgyptianSeq_iff]
  refine ⟨⟨fun i ↦ by fin_cases i <;> decide,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩, by norm_num [Fin.sum_univ_four]⟩

/-- For `n ≥ 1`, `θ ∈ (0, 1]`, and `x : ℕ` with `n / θ < x`, `(x + i + 1)_{i=0}^{n-1}` is an
`n`-term Egyptian underapproximation sequence of `θ`. -/
theorem isUnderapproxSeq_shift_nat {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1)
    {x : ℕ} (hx : (n : ℝ) / θ < (x : ℝ)) :
    IsUnderapproxSeq θ (fun i : Fin n ↦ x + i.1 + 1) := by
  have h1_lt_x : (1 : ℝ) < (x : ℝ) := lt_of_le_of_lt
    ((le_div_iff₀ hθ.1).mpr (by linarith [(by exact_mod_cast hn : (1 : ℝ) ≤ n), hθ.2])) hx
  have hx_ge2 : 2 ≤ x := Nat.succ_le_of_lt (by exact_mod_cast h1_lt_x)
  have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
  rw [isUnderapproxSeq_iff, isEgyptianSeq_iff]
  refine ⟨⟨fun i ↦ by omega, fun i j hij ↦ by dsimp only; omega⟩, ?_⟩
  have hsum_lt := Finset.sum_lt_sum_of_nonempty
    (⟨⟨0, hn⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n)).Nonempty) fun i _ ↦
      one_div_lt_one_div_of_lt hx_pos (by push_cast; linarith : (x : ℝ) < ((x + i.1 + 1 : ℕ) : ℝ))
  have hdiv_lt : (n : ℝ) / (x : ℝ) < θ :=
    (div_lt_iff₀ hx_pos).mpr (((div_lt_iff₀ hθ.1).mp hx).trans_eq (mul_comm (x : ℝ) θ))
  exact (hsum_lt.trans_eq (by simp [div_eq_mul_inv])).trans hdiv_lt

/-- Integer-parameter version of `isUnderapproxSeq_shift_nat`: for `n ≥ 1`, `θ ∈ (0, 1]`, and
`x : ℤ` with `n / θ < x`, `(x + i + 1)_{i=0}^{n-1}` is an `n`-term underapproximation of `θ`. -/
theorem isUnderapproxSeq_shift_int {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1)
    {x : ℤ} (hx : (n : ℝ) / θ < (x : ℝ)) :
    IsUnderapproxSeq θ (fun i : Fin n ↦ (x + (i.1 : ℤ) + 1).toNat) := by
  have h1_lt_x : (1 : ℝ) < (x : ℝ) := lt_of_le_of_lt
    ((le_div_iff₀ hθ.1).mpr (by linarith [(by exact_mod_cast hn : (1 : ℝ) ≤ n), hθ.2])) hx
  have hx_nonneg : 0 ≤ x := Int.le_of_lt (lt_trans zero_lt_one (by exact_mod_cast h1_lt_x))
  have hnat : (n : ℝ) / θ < (x.toNat : ℝ) := by
    rwa [show (x.toNat : ℝ) = (x : ℝ) by exact_mod_cast Int.toNat_of_nonneg hx_nonneg]
  rw [show (fun i : Fin n ↦ (x + (i.1 : ℤ) + 1).toNat) = (fun i : Fin n ↦ x.toNat + i.1 + 1) by
    ext i; omega]
  exact isUnderapproxSeq_shift_nat hn hθ hnat

/-! ### The greedy denominator `G(θ)` -/

private lemma real_sub_one_pos {x : ℕ} (hx : 2 ≤ x) : (0 : ℝ) < (x : ℝ) - 1 := by
  have : (2 : ℝ) ≤ x := by exact_mod_cast hx
  linarith

/-- The greedy denominator `G(θ) = ⌊1 / θ⌋ + 1`. -/
noncomputable def greedyDenom (θ : ℝ) : ℕ := Nat.floor (1 / θ) + 1

/-- Definitional unfolding lemma for `greedyDenom`. -/
theorem greedyDenom_def (θ : ℝ) : greedyDenom θ = Nat.floor (1 / θ) + 1 := by rfl

/-- `greedyDenom θ` is always strictly positive. -/
theorem greedyDenom_pos (θ : ℝ) : 0 < greedyDenom θ := by rw [greedyDenom_def]; exact Nat.succ_pos _

/-- For `θ ∈ (0, 1]`, `2 ≤ greedyDenom θ`. -/
theorem greedyDenom_ge_two {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) : 2 ≤ greedyDenom θ := by
  rw [greedyDenom_def]
  have hfl : 1 ≤ Nat.floor (1 / θ) := Nat.le_floor (by simpa using (one_le_div hθ.1).mpr hθ.2)
  omega

/-- For `θ ∈ (0, 1]`, `1 / greedyDenom θ < θ`. -/
theorem inv_greedyDenom_lt {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) : (1 : ℝ) / greedyDenom θ < θ := by
  rw [greedyDenom_def, div_lt_iff₀ (by positivity : (0 : ℝ) < ((Nat.floor (1 / θ) + 1 : ℕ) : ℝ))]
  have hmul := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (1 / θ)) hθ.1
  rw [mul_one_div_cancel hθ.1.ne'] at hmul; push_cast; linarith

/-- For `θ ∈ (0, 1]`, `θ ≤ 1 / (greedyDenom θ - 1)`. -/
theorem le_inv_greedyDenom_sub_one {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) :
    θ ≤ (1 : ℝ) / ((greedyDenom θ : ℝ) - 1) := by
  have hsub_pos := real_sub_one_pos (greedyDenom_ge_two hθ)
  have hfl_eq : (greedyDenom θ : ℝ) - 1 = (Nat.floor (1 / θ) : ℝ) := by
    rw [greedyDenom_def]; push_cast; ring
  rw [hfl_eq] at hsub_pos ⊢; rw [le_div_iff₀ hsub_pos]
  have hfl := mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg zero_le_one hθ.1.le)) hθ.1.le
  rwa [mul_one_div_cancel hθ.1.ne'] at hfl

/-- Uniqueness of `greedyDenom`: if `a ≥ 2` and `1 / a < θ ≤ 1 / (a - 1)`, then
`greedyDenom θ = a`. -/
theorem greedyDenom_unique {θ : ℝ} {a : ℕ} (ha : 2 ≤ a) (hlt : (1 : ℝ) / a < θ)
    (hle : θ ≤ (1 : ℝ) / ((a : ℝ) - 1)) : greedyDenom θ = a := by
  have ha_pos : (0 : ℝ) < a := by positivity
  have hθ_pos : 0 < θ := lt_trans (one_div_pos.mpr ha_pos) hlt
  have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
  have hlow : ((a - 1 : ℕ) : ℝ) ≤ 1 / θ := by
    rw [hcast, le_div_iff₀ hθ_pos, mul_comm]; exact (le_div_iff₀ (real_sub_one_pos ha)).mp hle
  have hhi : 1 / θ < ((a - 1 : ℕ) : ℝ) + 1 := by
    rw [hcast, div_lt_iff₀ hθ_pos]; linarith [(div_lt_iff₀ ha_pos).mp hlt]
  rw [greedyDenom_def,
    (Nat.floor_eq_iff (div_nonneg zero_le_one hθ_pos.le)).mpr ⟨hlow, hhi⟩]; omega

/-- For `a ≥ 2` and `θ ∈ (0, 1]`, `greedyDenom θ = a ↔ 1 / a < θ ∧ θ ≤ 1 / (a - 1)`. -/
theorem greedyDenom_eq_iff {θ : ℝ} {a : ℕ} (ha : 2 ≤ a) (hθ : θ ∈ Set.Ioc 0 1) :
    greedyDenom θ = a ↔ (1 : ℝ) / a < θ ∧ θ ≤ (1 : ℝ) / ((a : ℝ) - 1) :=
  ⟨fun h ↦ h ▸ ⟨inv_greedyDenom_lt hθ, le_inv_greedyDenom_sub_one hθ⟩,
    fun ⟨hlt, hle⟩ ↦ greedyDenom_unique ha hlt hle⟩

/-! ### The infinite and finite greedy underapproximation sequences -/

/-- Recursive remainder `θ - ∑_{j < k} 1 / greedySeq θ j` of the greedy algorithm. -/
noncomputable def greedyRem (θ : ℝ) : ℕ → ℝ
  | 0 => θ
  | k + 1 => greedyRem θ k - 1 / (greedyDenom (greedyRem θ k) : ℝ)

/-- The `k`-th term (0-indexed) of the infinite greedy underapproximation sequence of `θ`. -/
noncomputable def greedySeq (θ : ℝ) (k : ℕ) : ℕ := greedyDenom (greedyRem θ k)

/-- The finite `n`-term greedy underapproximation sequence of `θ`. -/
noncomputable def greedySeqFin (n : ℕ) (θ : ℝ) : Fin n → ℕ := fun i : Fin n ↦ greedySeq θ i.1

/-- Base remainder value `greedyRem θ 0 = θ`. -/
@[simp, grind =] theorem greedyRem_zero (θ : ℝ) : greedyRem θ 0 = θ := by rfl

/-- Definitional unfolding of `greedySeq`. -/
theorem greedySeq_def (θ : ℝ) (k : ℕ) : greedySeq θ k = greedyDenom (greedyRem θ k) := by rfl

/-- Recurrence relation for `greedyRem`. -/
@[simp, grind =] theorem greedyRem_succ (θ : ℝ) (k : ℕ) :
    greedyRem θ (k + 1) = greedyRem θ k - 1 / (greedySeq θ k : ℝ) := by rfl

/-- Definitional specification of `greedyRem`. -/
theorem greedyRem_def (θ : ℝ) : greedyRem θ 0 = θ ∧
    ∀ k : ℕ, greedyRem θ (k + 1) = greedyRem θ k - 1 / (greedyDenom (greedyRem θ k) : ℝ) :=
  ⟨greedyRem_zero θ, fun _ ↦ by rfl⟩

/-- Definitional unfolding of `greedySeqFin`. -/
theorem greedySeqFin_def (n : ℕ) (θ : ℝ) :
    greedySeqFin n θ = fun i : Fin n ↦ greedySeq θ i.1 := by rfl

/-- Evaluation of `greedySeqFin`. -/
@[simp, grind =] theorem greedySeqFin_apply (n : ℕ) (θ : ℝ) (i : Fin n) :
    greedySeqFin n θ i = greedySeq θ i := by rfl

/-- Initial value `greedySeq θ 0 = greedyDenom θ`. -/
@[simp, grind =] theorem greedySeq_zero (θ : ℝ) : greedySeq θ 0 = greedyDenom θ := by rfl

/-- Every remainder `greedyRem θ k` stays in `(0, 1]` when `θ ∈ (0, 1]`. -/
theorem greedyRem_mem_Ioc {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) (k : ℕ) :
    greedyRem θ k ∈ Set.Ioc 0 1 := by
  induction k with
  | zero => exact hθ
  | succ k ih =>
    rw [greedyRem_succ, greedySeq_def]
    exact ⟨sub_pos.mpr (inv_greedyDenom_lt ih), le_trans (sub_le_self _ (by positivity)) ih.2⟩

/-- Explicit formula `greedyRem θ k = θ - ∑ j < k, 1 / greedySeq θ j`. -/
theorem greedyRem_eq_sub_sum (θ : ℝ) (k : ℕ) :
    greedyRem θ k = θ - ∑ j ∈ Finset.range k, (1 : ℝ) / (greedySeq θ j : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [greedyRem_succ, ih, Finset.sum_range_succ]; ring

/-- Recursive formula `greedySeq θ k = greedyDenom (θ - ∑ j < k, 1 / greedySeq θ j)`. -/
theorem greedySeq_eq_greedyDenom_sub_sum (θ : ℝ) (k : ℕ) :
    greedySeq θ k = greedyDenom (θ - ∑ j ∈ Finset.range k, (1 : ℝ) / (greedySeq θ j : ℝ)) := by
  rw [greedySeq_def, greedyRem_eq_sub_sum]

/-- Lower bound `1 / greedySeq θ k < θ - ∑ j < k, 1 / greedySeq θ j` for `θ ∈ (0, 1]`. -/
theorem inv_greedySeq_lt_sub_sum {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) (k : ℕ) :
    (1 : ℝ) / (greedySeq θ k : ℝ) < θ - ∑ j ∈ Finset.range k, (1 : ℝ) / (greedySeq θ j : ℝ) := by
  rw [← greedyRem_eq_sub_sum, greedySeq_def]; exact inv_greedyDenom_lt (greedyRem_mem_Ioc hθ k)

/-- Upper bound `θ - ∑ j < k, 1 / greedySeq θ j ≤ 1 / (greedySeq θ k - 1)` for `θ ∈ (0, 1]`. -/
theorem sub_sum_le_inv_greedySeq_sub_one {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) (k : ℕ) :
    θ - ∑ j ∈ Finset.range k, (1 : ℝ) / (greedySeq θ j : ℝ) ≤
      (1 : ℝ) / ((greedySeq θ k : ℝ) - 1) := by
  rw [← greedyRem_eq_sub_sum, greedySeq_def]
  exact le_inv_greedyDenom_sub_one (greedyRem_mem_Ioc hθ k)

/-- Every term of `greedySeq θ` is at least `2` for `θ ∈ (0, 1]`. -/
theorem greedySeq_ge_two {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) (k : ℕ) : 2 ≤ greedySeq θ k :=
  greedyDenom_ge_two (greedyRem_mem_Ioc hθ k)

private lemma nat_rec_ineq_of_inv_lt {a b : ℕ} (ha : 2 ≤ a) (hb : 0 < b)
    (hinv : (1 : ℝ) / (b : ℝ) < (1 : ℝ) / ((a : ℝ) - 1) - (1 : ℝ) / (a : ℝ)) :
    a ^ 2 - a + 1 ≤ b := by
  have ha1_pos := real_sub_one_pos ha
  have hdiff : (1 : ℝ) / ((a : ℝ) - 1) - 1 / a = 1 / ((a : ℝ) * ((a : ℝ) - 1)) := by
    field_simp; ring
  rw [hdiff] at hinv
  have hmul := (one_div_lt_one_div (by positivity) (mul_pos (by positivity) ha1_pos)).mp hinv
  have hcast : ((a ^ 2 - a : ℕ) : ℝ) < (b : ℝ) := by
    rw [Nat.cast_sub (by nlinarith : a ≤ a ^ 2), Nat.cast_pow]; linarith
  exact Nat.succ_le_of_lt (by exact_mod_cast hcast)

/-- Growth inequality `a_k^2 - a_k + 1 ≤ a_{k+1}` for the greedy underapproximation sequence. -/
theorem greedySeq_rec_ineq {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) (k : ℕ) :
    greedySeq θ k ^ 2 - greedySeq θ k + 1 ≤ greedySeq θ (k + 1) := by
  have hlt := inv_greedySeq_lt_sub_sum hθ (k + 1)
  have hle := sub_sum_le_inv_greedySeq_sub_one hθ k
  rw [Finset.sum_range_succ] at hlt
  exact nat_rec_ineq_of_inv_lt (greedySeq_ge_two hθ k)
    (lt_of_lt_of_le (by decide) (greedySeq_ge_two hθ (k + 1))) (by linarith)

private lemma nat_lt_rec_sq {x y : ℕ} (hx : 2 ≤ x) (hxy : x ^ 2 - x + 1 ≤ y) : x < y := by
  have : 2 * x ≤ x ^ 2 := by nlinarith
  omega

/-- For `θ ∈ (0, 1]`, `greedySeq θ` is strictly increasing. -/
theorem strictMono_greedySeq {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) : StrictMono (greedySeq θ) :=
  strictMono_nat_of_lt_succ fun k ↦ nat_lt_rec_sq (greedySeq_ge_two hθ k) (greedySeq_rec_ineq hθ k)

/-- For `θ ∈ (0, 1]`, `greedySeq θ` is an infinite Egyptian underapproximation sequence of `θ`. -/
theorem isInfiniteUnderapproxSeq_greedySeq {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) :
    IsInfiniteUnderapproxSeq θ (greedySeq θ) := by
  intro n hn; rw [isUnderapproxSeq_iff, isEgyptianSeq_iff]
  refine ⟨⟨fun i ↦ greedySeq_ge_two hθ i.1, fun i j hij ↦
    (strictMono_greedySeq hθ).monotone (Fin.val_le_of_le hij)⟩, ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (1 : ℝ) / (greedySeq θ j : ℝ)) n,
    show n = (n - 1) + 1 by omega, Finset.sum_range_succ]
  linarith [inv_greedySeq_lt_sub_sum hθ (n - 1)]

/-- For `n ≥ 1` and `θ ∈ (0, 1]`, `greedySeqFin n θ` is an `n`-term underapproximation of `θ`. -/
theorem isUnderapproxSeq_greedySeqFin {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) :
    IsUnderapproxSeq θ (greedySeqFin n θ) := isInfiniteUnderapproxSeq_greedySeq hθ n hn

private lemma add_two_le_of_strictMono {a : ℕ → ℕ} (ha0 : 2 ≤ a 0) (hmono : StrictMono a)
    (k : ℕ) : k + 2 ≤ a k := by
  induction k with
  | zero => simpa using ha0
  | succ k ih => have : a k < a (k + 1) := hmono (Nat.lt_add_one k); omega

/-- For `θ ∈ (0, 1]`, `∑ 1 / greedySeq θ k` has sum `θ`. -/
theorem hasSum_inv_greedySeq {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) :
    HasSum (fun k ↦ (1 : ℝ) / (greedySeq θ k : ℝ)) θ := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by positivity)]
  have hge := add_two_le_of_strictMono (greedySeq_ge_two hθ 0) (strictMono_greedySeq hθ)
  have hlow : ∀ k : ℕ,
      θ - 1 / ((k : ℝ) + 1) ≤ ∑ j ∈ Finset.range k, (1 : ℝ) / (greedySeq θ j : ℝ) := fun k ↦ by
    have hk : (k + 2 : ℝ) ≤ greedySeq θ k := by exact_mod_cast hge k
    have hinv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k : ℝ) + 1)
      (by linarith : (k : ℝ) + 1 ≤ (greedySeq θ k : ℝ) - 1)
    linarith [sub_sum_le_inv_greedySeq_sub_one hθ k]
  have hhi : ∀ k : ℕ, ∑ j ∈ Finset.range k, (1 : ℝ) / (greedySeq θ j : ℝ) ≤ θ := fun k ↦ by
    have hrem := (greedyRem_mem_Ioc hθ k).1; rw [greedyRem_eq_sub_sum] at hrem; linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    tendsto_const_nhds hlow hhi

/-- For `θ ∈ (0, 1]`, `∑' k, 1 / greedySeq θ k = θ`. -/
theorem tsum_inv_greedySeq {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) :
    ∑' k, (1 : ℝ) / (greedySeq θ k : ℝ) = θ := (hasSum_inv_greedySeq hθ).tsum_eq

/-- A tuple `a : Fin n → ℕ` is the `n`-term greedy underapproximation sequence of `θ` if
`θ ∈ (0, 1]` and `a i = greedySeq θ i` for all `i : Fin n`. -/
def IsGreedySeq {n : ℕ} (θ : ℝ) (a : Fin n → ℕ) : Prop :=
  θ ∈ Set.Ioc 0 1 ∧ ∀ i : Fin n, a i = greedySeq θ i

/-- Definitional unfolding lemma for `IsGreedySeq`. -/
theorem isGreedySeq_def {n : ℕ} {θ : ℝ} {a : Fin n → ℕ} :
    IsGreedySeq θ a ↔ θ ∈ Set.Ioc 0 1 ∧ ∀ i : Fin n, a i = greedySeq θ i := Iff.rfl

/-- Simplification characterization of `IsGreedySeq`. -/
@[simp, grind =] theorem isGreedySeq_iff {n : ℕ} {θ : ℝ} {a : Fin n → ℕ} :
    IsGreedySeq θ a ↔ θ ∈ Set.Ioc 0 1 ∧ ∀ i : Fin n, a i = greedySeq θ i := Iff.rfl

/-- The target `θ` of a greedy sequence lies in `(0, 1]`. -/
theorem IsGreedySeq.mem_Ioc {n : ℕ} {θ : ℝ} {a : Fin n → ℕ} (h : IsGreedySeq θ a) :
    θ ∈ Set.Ioc 0 1 := h.1

/-- Coordinate agreement of a greedy sequence with `greedySeq θ`. -/
theorem IsGreedySeq.apply {n : ℕ} {θ : ℝ} {a : Fin n → ℕ} (h : IsGreedySeq θ a) (i : Fin n) :
    a i = greedySeq θ i := h.2 i

/-- `greedySeqFin n θ` satisfies `IsGreedySeq θ` whenever `θ ∈ (0, 1]`. -/
theorem isGreedySeq_greedySeqFin {n : ℕ} {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) :
    IsGreedySeq θ (greedySeqFin n θ) := ⟨hθ, fun _ ↦ rfl⟩

/-! ### Sylvester's sequence and rational greedy sequences -/

private def sylvesterPair : ℕ → ℕ × ℕ
  | 0 => (2, 2)
  | k + 1 => let p := sylvesterPair k; (p.2 + 1, p.2 * (p.2 + 1))

/-- Sylvester's sequence `(s_k)_{k \ge 0}` with `s_0 = 2` and `s_{k+1} = ∏_{j \le k} s_j + 1`. -/
def sylvesterSeq (k : ℕ) : ℕ := (sylvesterPair k).1

private lemma sylvesterPair_snd_eq_prod (k : ℕ) :
    (sylvesterPair k).2 = ∏ j ∈ Finset.range (k + 1), sylvesterSeq j := by
  induction k with
  | zero => simp [sylvesterSeq, sylvesterPair]
  | succ k ih => rw [Finset.prod_range_succ, ← ih]; rfl

/-- Base value `sylvesterSeq 0 = 2`. -/
@[simp, grind =] theorem sylvesterSeq_zero : sylvesterSeq 0 = 2 := by rfl

/-- Product recurrence `sylvesterSeq (k + 1) = (∏ j ≤ k, sylvesterSeq j) + 1`. -/
theorem sylvesterSeq_succ (k : ℕ) :
    sylvesterSeq (k + 1) = (∏ j ∈ Finset.range (k + 1), sylvesterSeq j) + 1 := by
  rw [← sylvesterPair_snd_eq_prod]; rfl

private lemma sylvesterSeq_two_le (k : ℕ) : 2 ≤ sylvesterSeq k := by
  have hsnd : ∀ m : ℕ, 1 ≤ (sylvesterPair m).2 := fun m ↦ by
    induction m with
    | zero => decide
    | succ m ih => change 1 ≤ (sylvesterPair m).2 * ((sylvesterPair m).2 + 1); nlinarith
  cases k with
  | zero => decide
  | succ k => have h := hsnd k; rw [sylvesterSeq_succ, ← sylvesterPair_snd_eq_prod]; omega

/-- Quadratic recurrence `sylvesterSeq (k + 1) = sylvesterSeq k ^ 2 - sylvesterSeq k + 1`. -/
theorem sylvesterSeq_succ_sq (k : ℕ) :
    sylvesterSeq (k + 1) = sylvesterSeq k ^ 2 - sylvesterSeq k + 1 := by
  cases k with
  | zero => decide
  | succ k =>
    have hs : 2 ≤ sylvesterSeq (k + 1) := sylvesterSeq_two_le (k + 1)
    have hprod : ∏ j ∈ Finset.range (k + 1), sylvesterSeq j = sylvesterSeq (k + 1) - 1 := by
      have := sylvesterSeq_succ k; omega
    rw [sylvesterSeq_succ, Finset.prod_range_succ, hprod, Nat.sub_mul, one_mul, ← Nat.pow_two]

/-- Explicit values `sylvesterSeq 0` through `sylvesterSeq 8`. -/
theorem sylvesterSeq_values :
    sylvesterSeq 0 = 2 ∧ sylvesterSeq 1 = 3 ∧ sylvesterSeq 2 = 7 ∧ sylvesterSeq 3 = 43 ∧
      sylvesterSeq 4 = 1807 ∧ sylvesterSeq 5 = 3263443 ∧ sylvesterSeq 6 = 10650056950807 ∧
      sylvesterSeq 7 = 113423713055421844361000443 ∧
      sylvesterSeq 8 = 12864938683278671740537145998360961546653259485195807 := by decide

private lemma prod_fin_eq_prod_range {n : ℕ} (f : ℕ → ℕ) :
    ∏ i : Fin n, f i.1 = ∏ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.prod_univ_castSucc, Finset.prod_range_succ]; simp [ih]

/-- Every prefix `(sylvesterSeq i)_{i < n}` solves the Sylvester–Znám equation. -/
theorem isSylvesterEgyptian_sylvesterSeq (n : ℕ) :
    Nat.IsSylvesterEgyptian (fun i : Fin n ↦ sylvesterSeq i) := by
  induction n with
  | zero => exact Nat.isSylvesterEgyptian_fin_zero _
  | succ n ih =>
    have heq : (fun i : Fin (n + 1) ↦ sylvesterSeq i.1) =
        Fin.snoc (fun i : Fin n ↦ sylvesterSeq i.1) ((∏ i : Fin n, sylvesterSeq i.1) + 1) := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ by simp) i
      simp only [Fin.snoc_last, Fin.val_last]
      cases n with | zero => simp | succ m => rw [sylvesterSeq_succ, prod_fin_eq_prod_range]
    rw [heq]; exact ih.snoc_prod_add_one

private lemma greedyDenom_one_div {m : ℕ} (hm : 1 ≤ m) :
    greedyDenom (1 / (m : ℝ)) = m + 1 := by
  apply greedyDenom_unique (by omega)
  · exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
  · rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring]

private lemma pq_greedyRem_and_seq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ q)
    (hdvd : p ∣ q + 1) :
    greedySeq ((p : ℝ) / q) 0 = (q + 1) / p ∧
      ∀ k : ℕ,
        greedyRem ((p : ℝ) / q) (k + 1) =
          1 / ((q : ℝ) * ∏ i ∈ Finset.range (k + 1), greedySeq ((p : ℝ) / q) i) ∧
        greedySeq ((p : ℝ) / q) (k + 1) =
          q * (∏ i ∈ Finset.range (k + 1), greedySeq ((p : ℝ) / q) i) + 1 ∧
        1 ≤ ∏ i ∈ Finset.range (k + 1), greedySeq ((p : ℝ) / q) i := by
  obtain ⟨t, ht_eq⟩ := hdvd
  have ht_val : (q + 1) / p = t := by rw [ht_eq, Nat.mul_div_cancel_left t hp]
  have ht_ge2 : 2 ≤ t :=
    Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left (by rw [mul_one, ← ht_eq]; omega : p * 1 < p * t))
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpt_real : (p : ℝ) * (t : ℝ) = (q : ℝ) + 1 := by exact_mod_cast ht_eq.symm
  have ha0 : greedySeq ((p : ℝ) / q) 0 = (q + 1) / p := by
    rw [greedySeq_zero, ht_val]
    refine greedyDenom_unique ht_ge2 ((div_lt_div_iff₀ (by positivity) hq_pos).mpr (by linarith))
      ((div_le_div_iff₀ hq_pos (real_sub_one_pos ht_ge2)).mpr ?_)
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  refine ⟨ha0, fun k ↦ ?_⟩
  induction k with
  | zero =>
    have hrem1 : greedyRem ((p : ℝ) / q) 1 = 1 / ((q : ℝ) * ((q + 1) / p : ℕ)) := by
      rw [greedyRem_succ, greedyRem_zero, ha0, ht_val]; field_simp; linarith
    have hprod1 : ∏ i ∈ Finset.range 1, greedySeq ((p : ℝ) / q) i = (q + 1) / p := by simp [ha0]
    have ha1 : greedySeq ((p : ℝ) / q) 1 =
        q * (∏ i ∈ Finset.range 1, greedySeq ((p : ℝ) / q) i) + 1 := by
      rw [greedySeq_def, hrem1, hprod1, ht_val]
      simpa [Nat.cast_mul] using greedyDenom_one_div (by nlinarith : 1 ≤ q * t)
    exact ⟨by rw [hrem1, hprod1], ha1, by rw [hprod1, ht_val]; omega⟩
  | succ k ih =>
    obtain ⟨ih_rem, ih_seq, ih_prod⟩ := ih
    set P : ℕ := ∏ i ∈ Finset.range (k + 1), greedySeq ((p : ℝ) / q) i
    set P' : ℕ := ∏ i ∈ Finset.range (k + 2), greedySeq ((p : ℝ) / q) i
    have hP'_eq : P' = P * (q * P + 1) := by dsimp [P']; rw [Finset.prod_range_succ, ih_seq]
    have hrem' : greedyRem ((p : ℝ) / q) (k + 2) = 1 / ((q : ℝ) * (P' : ℝ)) := by
      rw [greedyRem_succ, ih_rem, ih_seq, hP'_eq]; push_cast
      have hqP : (0 : ℝ) < (q : ℝ) * (P : ℝ) := mul_pos hq_pos (Nat.cast_pos.mpr ih_prod)
      field_simp; ring
    have hprod' : 1 ≤ P' := by rw [hP'_eq]; nlinarith
    have ha' : greedySeq ((p : ℝ) / q) (k + 2) = q * P' + 1 := by
      rw [greedySeq_def, hrem']
      simpa [Nat.cast_mul] using greedyDenom_one_div (by nlinarith : 1 ≤ q * P')
    exact ⟨hrem', ha', hprod'⟩

/-- Initial term `(q + 1) / p` of the greedy sequence of `p / q` for `0 < p ≤ q`, `p ∣ q + 1`. -/
theorem pq_greedySeq_zero {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ q) (hdvd : p ∣ q + 1) :
    greedySeq ((p : ℝ) / q) 0 = (q + 1) / p := (pq_greedyRem_and_seq hp hq hpq hdvd).1

/-- Recurrence `a_{k+1} = q * (∏ i ≤ k, a_i) + 1` for the greedy sequence of `p / q`. -/
theorem pq_greedySeq_succ {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ q) (hdvd : p ∣ q + 1)
    (k : ℕ) :
    greedySeq ((p : ℝ) / q) (k + 1) =
      q * (∏ i ∈ Finset.range (k + 1), greedySeq ((p : ℝ) / q) i) + 1 :=
  ((pq_greedyRem_and_seq hp hq hpq hdvd).2 k).2.1

/-- Real identity `p / q = (∑ i < k, 1 / a_i) + 1 / (q * ∏ i < k, a_i)` for `k ≥ 1`. -/
theorem pq_greedySeq_sum_eq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ q) (hdvd : p ∣ q + 1)
    {k : ℕ} (hk : 1 ≤ k) :
    (p : ℝ) / q =
      (∑ i ∈ Finset.range k, (1 : ℝ) / greedySeq ((p : ℝ) / q) i) +
        1 / ((q : ℝ) * ∏ i ∈ Finset.range k, greedySeq ((p : ℝ) / q) i) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hrem := ((pq_greedyRem_and_seq hp hq hpq hdvd).2 m).1
  rw [greedyRem_eq_sub_sum] at hrem; linarith

/-- Rational identity `p / q = ∑_{i<k} 1/a_i + 1/(q ∏_{i<k} a_i)` in `ℚ` for `k ≥ 1`. -/
theorem pq_greedySeq_sum_eq_rat {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ q) (hdvd : p ∣ q + 1)
    {k : ℕ} (hk : 1 ≤ k) :
    (p : ℚ) / q =
      (∑ i ∈ Finset.range k, (1 : ℚ) / greedySeq ((p : ℝ) / q) i) +
        1 / ((q : ℚ) * ∏ i ∈ Finset.range k, greedySeq ((p : ℝ) / q) i) := by
  apply Rat.cast_injective (α := ℝ); push_cast
  simpa [Nat.cast_prod] using pq_greedySeq_sum_eq hp hq hpq hdvd hk

/-- Sylvester's sequence coincides pointwise with `greedySeq 1`. -/
theorem greedySeq_one_eq_sylvesterSeq (k : ℕ) : greedySeq 1 k = sylvesterSeq k := by
  rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) by norm_num]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [pq_greedySeq_zero Nat.one_pos Nat.one_pos le_rfl (one_dvd 2), sylvesterSeq_zero]
    | succ k =>
      rw [pq_greedySeq_succ Nat.one_pos Nat.one_pos le_rfl (one_dvd 2), one_mul, sylvesterSeq_succ]
      congr 1; exact Finset.prod_congr rfl fun j hj ↦ ih j (Finset.mem_range.mp hj)

/-- Functional equality `greedySeq 1 = sylvesterSeq`. -/
theorem greedySeq_one : greedySeq 1 = sylvesterSeq := funext greedySeq_one_eq_sylvesterSeq

/-! ### Interval criterion for greedy underapproximation sequences -/

private lemma two_le_of_rec_ineq {n : ℕ} {b : ℕ → ℕ} (hb0 : 2 ≤ b 0)
    (hstep : ∀ i : ℕ, i < n → b i ^ 2 - b i + 1 ≤ b (i + 1)) : ∀ i ≤ n, 2 ≤ b i := by
  intro i hi; induction i with
  | zero => exact hb0
  | succ i ih =>
    have := nat_lt_rec_sq (ih (Nat.le_of_succ_le hi)) (hstep i (Nat.lt_of_succ_le hi)); omega

private lemma upper_bound_step {x y : ℕ} (hx : 2 ≤ x) (hxy : x ^ 2 - x + 1 ≤ y) :
    (1 : ℝ) / (x : ℝ) + 1 / ((y : ℝ) - 1) ≤ 1 / ((x : ℝ) - 1) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
  have hx1_pos := real_sub_one_pos hx
  have hy1_pos := real_sub_one_pos (by have := nat_lt_rec_sq hx hxy; omega : 2 ≤ y)
  have hxy_real : (x : ℝ) * ((x : ℝ) - 1) ≤ (y : ℝ) - 1 := by
    have hcast : ((x ^ 2 - x + 1 : ℕ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy
    rw [Nat.cast_add, Nat.cast_sub (by nlinarith : x ≤ x ^ 2), Nat.cast_pow, Nat.cast_one] at hcast
    linarith
  have hinv := one_div_le_one_div_of_le (mul_pos hx_pos hx1_pos) hxy_real
  have hid : (1 : ℝ) / x + 1 / ((x : ℝ) * ((x : ℝ) - 1)) = 1 / ((x : ℝ) - 1) := by field_simp; ring
  linarith

private lemma upper_bound_telescope {b : ℕ → ℕ} {m k n : ℕ} (hb0 : 2 ≤ b 0)
    (hstep : ∀ i : ℕ, i < n → b i ^ 2 - b i + 1 ≤ b (i + 1)) (hmk : m ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Finset.range k, (1 : ℝ) / (b i : ℝ) + 1 / ((b k : ℝ) - 1) ≤
      ∑ i ∈ Finset.range m, (1 : ℝ) / (b i : ℝ) + 1 / ((b m : ℝ) - 1) := by
  induction k, hmk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk' ih =>
    have hkn' : k ≤ n := Nat.le_of_succ_le hkn
    have h1 := upper_bound_step
      (two_le_of_rec_ineq hb0 hstep k hkn') (hstep k (Nat.lt_of_succ_le hkn))
    rw [Finset.sum_range_succ]; linarith [ih hkn']

private lemma sum_range_mono_inv {b : ℕ → ℕ} {j k : ℕ} (hjk : j ≤ k) :
    ∑ i ∈ Finset.range j, (1 : ℝ) / (b i : ℝ) ≤ ∑ i ∈ Finset.range k, (1 : ℝ) / (b i : ℝ) :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk) fun _ _ _ ↦ by positivity

/-- An `n`-term sequence `(a_i)_{i=0}^{n-1}` (`n ≥ 1`) with `a_0 ≥ 2` and
`a_{i+1} ≥ a_i^2 - a_i + 1` for `i + 1 < n` is the `n`-term greedy sequence of `θ` iff
`θ ∈ (∑_{i=0}^{n-1} 1/a_i, ∑_{i=0}^{n-2} 1/a_i + 1/(a_{n-1} - 1)]`. -/
theorem greedy_criterion {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ} (ha0 : 2 ≤ a ⟨0, hn⟩)
    (hastep : ∀ i : ℕ, (hi : i + 1 < n) →
      a ⟨i, Nat.lt_of_succ_lt hi⟩ ^ 2 - a ⟨i, Nat.lt_of_succ_lt hi⟩ + 1 ≤ a ⟨i + 1, hi⟩)
    (θ : ℝ) :
    IsGreedySeq θ a ↔
      θ ∈ Set.Ioc (∑ i : Fin n, (1 : ℝ) / (a i : ℝ))
        ((∑ i : Fin (n - 1), (1 : ℝ) / (a ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ : ℝ)) +
          1 / ((a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) - 1)) := by
  let b : ℕ → ℕ := fun i ↦ if h : i < n then a ⟨i, h⟩ else 0
  have hb_eq : ∀ (i : ℕ) (hi : i < n), b i = a ⟨i, hi⟩ := fun i hi ↦ by simp [b, hi]
  have hsum_n : ∑ i : Fin n, (1 : ℝ) / (a i : ℝ) = ∑ i ∈ Finset.range n, (1 : ℝ) / (b i : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (1 : ℝ) / (b i : ℝ)) n]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hb_eq i.1 i.2]
  have hsum_nm1 :
      ∑ i : Fin (n - 1), (1 : ℝ) / (a ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ : ℝ) =
        ∑ i ∈ Finset.range (n - 1), (1 : ℝ) / (b i : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (1 : ℝ) / (b i : ℝ)) (n - 1)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hb_eq i.1 (lt_of_lt_of_le i.2 (Nat.sub_le n 1))]
  rw [hsum_n, hsum_nm1, ← hb_eq (n - 1) (Nat.sub_lt hn zero_lt_one)]
  constructor
  · intro ⟨hθ, ha_eq⟩
    have hgre_eq : ∀ i ∈ Finset.range n, greedySeq θ i = b i := fun i hi ↦ by
      rw [hb_eq i (Finset.mem_range.mp hi), ← ha_eq ⟨i, Finset.mem_range.mp hi⟩]
    have hinv_lt := inv_greedySeq_lt_sub_sum hθ (n - 1)
    have hsub_le := sub_sum_le_inv_greedySeq_sub_one hθ (n - 1)
    have hsum_rng : ∑ j ∈ Finset.range (n - 1), (1 : ℝ) / (greedySeq θ j : ℝ) =
        ∑ j ∈ Finset.range (n - 1), (1 : ℝ) / (b j : ℝ) := Finset.sum_congr rfl fun j hj ↦ by
      rw [hgre_eq j (Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.sub_le n 1)))]
    have hg_last := hgre_eq (n - 1) (Finset.mem_range.mpr (Nat.sub_lt hn zero_lt_one))
    rw [hsum_rng, hg_last] at hinv_lt hsub_le
    rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ, Nat.add_sub_cancel]
    exact ⟨by linarith, by linarith⟩
  · intro ⟨hlt_θ, hθ_le⟩
    have hb0 : 2 ≤ b 0 := by simpa [hb_eq 0 hn] using ha0
    have hstep_b : ∀ i : ℕ, i < n - 1 → b i ^ 2 - b i + 1 ≤ b (i + 1) := fun i hi ↦ by
      rw [hb_eq i (by omega), hb_eq (i + 1) (by omega)]; exact hastep i (by omega)
    have h2_b := two_le_of_rec_ineq hb0 hstep_b
    have hbound : ∀ k < n, ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / (b i : ℝ) < θ ∧
        θ ≤ ∑ i ∈ Finset.range k, (1 : ℝ) / (b i : ℝ) + 1 / ((b k : ℝ) - 1) := fun k hk ↦
      ⟨lt_of_le_of_lt (sum_range_mono_inv hk) hlt_θ,
        le_trans hθ_le (upper_bound_telescope hb0 hstep_b (Nat.le_sub_one_of_lt hk) le_rfl)⟩
    have hθ_mem : θ ∈ Set.Ioc 0 1 := by
      obtain ⟨h0_low, h0_hi⟩ := hbound 0 hn
      have h0_pos : 0 < ∑ i ∈ Finset.range 1, (1 : ℝ) / (b i : ℝ) := by
        simpa using one_div_pos.mpr
          (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hb0) : (0 : ℝ) < (b 0 : ℝ))
      have : (2 : ℝ) ≤ (b 0 : ℝ) := by exact_mod_cast hb0
      exact ⟨lt_trans h0_pos h0_low, le_trans h0_hi (by
        simp only [Finset.sum_range_zero, zero_add]
        exact div_le_one_of_le₀ (by linarith) (by linarith))⟩
    have hagree : ∀ k < n, b k = greedySeq θ k := fun k hk ↦ by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        obtain ⟨hk_low, hk_hi⟩ := hbound k hk
        have hsum_prev : ∑ j ∈ Finset.range k, (1 : ℝ) / (greedySeq θ j : ℝ) =
            ∑ j ∈ Finset.range k, (1 : ℝ) / (b j : ℝ) := Finset.sum_congr rfl fun j hj ↦ by
          rw [ih j (Finset.mem_range.mp hj) (lt_trans (Finset.mem_range.mp hj) hk)]
        rw [Finset.sum_range_succ] at hk_low
        rw [greedySeq_eq_greedyDenom_sub_sum, hsum_prev]
        exact (greedyDenom_unique
          (h2_b k (Nat.le_sub_one_of_lt hk)) (by linarith) (by linarith)).symm
    exact ⟨hθ_mem, fun i ↦ by rw [← hb_eq i.1 i.2]; exact hagree i.1 i.2⟩

/-- Two-term criterion: for `θ ∈ (0, 1]` and `2 ≤ a₁ ≤ a₂`, `![a₁, a₂]` is the `2`-term greedy
sequence of `θ` iff `a₁^2 - a₁ + 1 ≤ a₂` and `1/a₁ + 1/a₂ < θ ≤ 1/a₁ + 1/(a₂ - 1)`. -/
theorem isGreedySeq_fin_two_iff {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) {a₁ a₂ : ℕ}
    (ha1 : 2 ≤ a₁) (ha12 : a₁ ≤ a₂) :
    IsGreedySeq θ ![a₁, a₂] ↔
      a₁ ^ 2 - a₁ + 1 ≤ a₂ ∧ (1 : ℝ) / a₁ + 1 / a₂ < θ ∧ θ ≤ 1 / a₁ + 1 / ((a₂ : ℝ) - 1) := by
  have ha2 : 2 ≤ a₂ := le_trans ha1 ha12
  constructor
  · intro h
    have h0 : a₁ = greedySeq θ 0 := h.2 0; have h1 : a₂ = greedySeq θ 1 := h.2 1
    have hstep := greedySeq_rec_ineq hθ 0; rw [← h0, ← h1] at hstep
    have hlt := inv_greedySeq_lt_sub_sum hθ 1; have hle := sub_sum_le_inv_greedySeq_sub_one hθ 1
    rw [Finset.sum_range_one, ← h0, ← h1] at hlt hle; exact ⟨hstep, by linarith, by linarith⟩
  · intro ⟨hstep, hlt, hle⟩
    have ha2_pos : (0 : ℝ) < (a₂ : ℝ) := by positivity
    have hlow0 : (1 : ℝ) / a₁ < θ := lt_trans (lt_add_of_pos_right _ (one_div_pos.mpr ha2_pos)) hlt
    have hhi0 : θ ≤ 1 / ((a₁ : ℝ) - 1) := le_trans hle (by linarith [upper_bound_step ha1 hstep])
    have hg0 : greedySeq θ 0 = a₁ := greedyDenom_unique ha1 hlow0 hhi0
    have hg1 : greedySeq θ 1 = a₂ := by
      rw [greedySeq_def, greedyRem_succ, greedyRem_zero, hg0]
      exact greedyDenom_unique ha2 (by linarith) (by linarith)
    refine ⟨hθ, fun i ↦ ?_⟩; fin_cases i <;> [exact hg0.symm; exact hg1.symm]

/-- Converse of the greedy algorithm: if `2 ≤ a 0` and `a i ^ 2 - a i + 1 ≤ a (i + 1)` for all
`i`, then `∑ 1 / a i` converges to `θ ∈ (0, 1]` and `a i = greedySeq θ i` for all `i`. -/
theorem converse_greedy_infinite {a : ℕ → ℕ} (ha0 : 2 ≤ a 0)
    (hastep : ∀ i : ℕ, a i ^ 2 - a i + 1 ≤ a (i + 1)) :
    Summable (fun i ↦ (1 : ℝ) / (a i : ℝ)) ∧ (∑' i, (1 : ℝ) / (a i : ℝ)) ∈ Set.Ioc 0 1 ∧
      ∀ i : ℕ, a i = greedySeq (∑' j, (1 : ℝ) / (a j : ℝ)) i := by
  have h2 : ∀ i : ℕ, 2 ≤ a i := fun i ↦ two_le_of_rec_ineq ha0 (fun j _ ↦ hastep j) i le_rfl
  have hpart_le : ∀ k N : ℕ, ∑ i ∈ Finset.range N, (1 : ℝ) / (a i : ℝ) ≤
      ∑ i ∈ Finset.range k, (1 : ℝ) / (a i : ℝ) + 1 / ((a k : ℝ) - 1) := by
    intro k N; by_cases hNk : N ≤ k
    · linarith [sum_range_mono_inv (b := a) hNk, one_div_pos.mpr (real_sub_one_pos (h2 k))]
    · obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
      have hle_j := one_div_le_one_div_of_le (real_sub_one_pos (h2 j))
        (by linarith : (a j : ℝ) - 1 ≤ (a j : ℝ))
      have htele := upper_bound_telescope ha0 (fun m _ ↦ hastep m) (show k ≤ j by omega) le_rfl
      rw [Finset.sum_range_succ]; linarith
  have hpart_le1 : ∀ N : ℕ, ∑ i ∈ Finset.range N, (1 : ℝ) / (a i : ℝ) ≤ 1 := fun N ↦ by
    have h0 := hpart_le 0 N; simp only [Finset.sum_range_zero, zero_add] at h0
    have : (2 : ℝ) ≤ (a 0 : ℝ) := by exact_mod_cast ha0
    exact le_trans h0 (div_le_one_of_le₀ (by linarith) (by linarith))
  have hs : Summable (fun i ↦ (1 : ℝ) / (a i : ℝ)) :=
    summable_of_sum_range_le (fun i ↦ by positivity) hpart_le1
  set θ : ℝ := ∑' i, (1 : ℝ) / (a i : ℝ)
  have hθ_pos : 0 < θ := lt_of_lt_of_le
    (one_div_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) ha0)))
    (hs.le_tsum 0 (fun j _ ↦ by positivity))
  refine ⟨hs, ⟨hθ_pos, Real.tsum_le_of_sum_range_le (fun i ↦ by positivity) hpart_le1⟩, fun k ↦ ?_⟩
  have hlow : ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / (a i : ℝ) < θ := by
    have hsplit := hs.sum_le_tsum (Finset.range (k + 2)) (fun j _ ↦ by positivity)
    have ha_pos : (0 : ℝ) < (a (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (h2 (k + 1)))
    rw [Finset.sum_range_succ] at hsplit; linarith [one_div_pos.mpr ha_pos]
  have hcrit : IsGreedySeq θ (fun i : Fin (k + 1) ↦ a i.1) := by
    refine (greedy_criterion (n := k + 1) (Nat.succ_pos k) (by simpa using ha0)
      (fun i _ ↦ hastep i) θ).mpr ⟨?_, ?_⟩
    · rwa [Fin.sum_univ_eq_sum_range (fun i ↦ (1 : ℝ) / (a i : ℝ)) (k + 1)]
    · rw [show ∑ i : Fin ((k + 1) - 1), (1 : ℝ) / (a i.1 : ℝ) =
          ∑ i ∈ Finset.range k, (1 : ℝ) / (a i : ℝ) by
        simpa using Fin.sum_univ_eq_sum_range (fun i ↦ (1 : ℝ) / (a i : ℝ)) k]
      exact Real.tsum_le_of_sum_range_le (fun i ↦ by positivity) (hpart_le k)
  exact hcrit.2 ⟨k, Nat.lt_succ_self k⟩

end Papers.arxiv_2202_00191
