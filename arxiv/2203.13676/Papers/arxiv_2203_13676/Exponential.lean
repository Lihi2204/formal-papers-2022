module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Imai, "Differential and Integral
   Calculus of Sequence", arXiv:2203.13676 (v1), https://arxiv.org/abs/2203.13676. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13676.Defs
public import PaperLib.Combinatorics.Derangements.Excedance
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Order.OrderClosed

import PaperLib.Combinatorics.Derangements.EulerianSeries
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequence Exponential Functions (`Exponential`)

Sequence versions of $e^x$ and $e^{-x}$, left and right sequence versions of $x^k / k!$,
Eulerian/Worpitzky expansions relating $\{a_n[x^n]\}$ to $\{a_n[x^n/n!]\}_{L,R}$, Maclaurin
series, Abel summation for divergent right Maclaurin series of $\{a_n[e^{-x}]\}_L$, and the
natural exponential sequence $\{a_n[e^{-x}]\}^{\mathrm{nat}}$, formalizing Sections 5.1 and 5.2 of
Yusuke Imai, *Differential and Integral Calculus of Sequence* (`arXiv:2203.13676v1`).

## Main declarations

* `Papers.arxiv_2203_13676.seqExpR`, `rightDiff_seqExpR`, `seqExpR_unique`,
  `leftDiff_eq_self_eq_zero`: right sequence version $\{2^n\}$ of $e^x$, its defining differential
  equation $\mathcal{D}_R \{a_n\} = \{a_n\}$, uniqueness up to $a_0$, and the left-differential
  triviality remark.
* `Papers.arxiv_2203_13676.seqXDivFactL`, `seqXDivFactR`: left and right sequence versions of
  $x^k/k!$, closed-form binomial formulas, shift relation, and sample checks.
* `Papers.arxiv_2203_13676.seqExpR_eq_sum_seqXDivFactL`, `seqExpR_hasSum_seqXDivFactL`,
  `seqExpR_hasSum_seqXDivFactR`: left and right sequence Maclaurin series for $\{a_n[e^x]\}_R$.
* `Papers.arxiv_2203_13676.eulerianNumber_eq_alternating_sum`,
  `seqPowNat_eq_sum_eulerianNumber_shift`, `seqPowNat_eq_sum_eulerianNumber_insertZero`: Eulerian
  number alternating-sum formula and Worpitzky-type decompositions of $\{n^k\}$.
* `Papers.arxiv_2203_13676.seqExpNegL`, `leftDiff_seqExpNegL`, `seqExpNegL_unique`,
  `rightDiff_eq_neg_succ_eq_zero`, `seqExpR_inv_eq_seqExpNegL`: left sequence version $\{2^{-n}\}$
  of $e^{-x}$, left-differential characterization, right-differential remark, and inverse
  relation.
* `Papers.arxiv_2203_13676.seqExpNegL_hasSum_seqXDivFactL`, `HasAbelSum`,
  `neg_binomial_hasSum`, `seqExpNegL_abelSum_rightMaclaurin`, `grandi_abelSum`,
  `alternating_nat_abelSum`, `prop_exponential3_neg_counterexample`: left Maclaurin series for
  $\{a_n[e^{-x}]\}_L$, Abel summation for the repaired right Maclaurin series, Grandi's series,
  the alternating natural numbers, and disproof of the printed misprint in `Prop. exponential3-`.
* `Papers.arxiv_2203_13676.seqExpNegNat`, `seqExpNegNat_hasSum_seqXDivFactL`: natural sequence
  version $\{(1-1)^n\}$ of $e^{-x}$.

## Source correspondence

* Section 5.1 (`main.tex:776-965`):
  - Eq. `\ref{def_ex_DR}`, Def. `\ref{def_ex1}`: `seqExpR`, `rightDiff_seqExpR`, `seqExpR_unique`.
  - Props. `\ref{exponential}`, `\ref{exponential2}`, Eqs. 823-827: `seqXDivFactL`,
    `seqExpR_eq_sum_seqXDivFactL`, `seqExpR_hasSum_seqXDivFactL`, `seqXDivFactR_sample_values`.
  - Prop. `\ref{Eulerian_number}`, Eq. `\ref{relation_Euler}` (`main.tex:837-860`):
    `eulerianNumber_eq_alternating_sum`, `seqPowNat_eq_sum_eulerianNumber_shift`.
  - Props. `\ref{exponential3}`, `\ref{exponential4}`, Eqs. 898-910: `seqXDivFactR`,
    `seqExpR_hasSum_seqXDivFactR`, `seqExpR_rightMaclaurin_samples`.
  - Prop. `\ref{relation_Euler_2}`: `seqPowNat_eq_sum_eulerianNumber_insertZero`.
  - Remark `\ref{remark_L}` (`main.tex:943-954`): `leftDiff_eq_self_eq_zero`.
* Section 5.2 (`main.tex:983-1137`):
  - Def. `\ref{def_ex2}`, Prop. `\ref{inverse_ex}`: `seqExpNegL`, `leftDiff_seqExpNegL`,
    `seqExpNegL_unique`, `seqExpR_inv_eq_seqExpNegL`.
  - Props. `\ref{exponential1-}`, `\ref{exponential2-}`: `seqExpNegL_eq_sum_seqXDivFactL`,
    `seqExpNegL_hasSum_seqXDivFactL`.
  - Props. `\ref{exponential3-}`, `\ref{exponential4-}`, Eqs. 1070-1084: `HasAbelSum`,
    `seqExpNegL_abelSum_rightMaclaurin`, `grandi_abelSum`, `alternating_nat_abelSum`,
    `neg_binomial_hasSum`, `prop_exponential3_neg_counterexample`.
  - Remark `main.tex:1111-1123`: `rightDiff_eq_neg_succ_eq_zero`.
  - Remark `main.tex:1127-1136` (`\ref{ex-_natural}`): `seqExpNegNat`,
    `seqExpNegNat_hasSum_seqXDivFactL`.

## Formalization Notes

* `main.tex:1049-1056` (`Prop. exponential3-`): prints $\mathcal{I}_L^0$ and a stray factor
  $\frac{1}{2^2}$ on the quadratic term instead of $\mathcal{I}_R^0$ without $\frac{1}{2^2}$
  (cf. `Prop. exponential4-` and Figure `ex-_Pascal_2.pdf`, whose label is also swapped with
  Figure `ex-_Pascal.pdf` in `main.tex:1090`). At $m = 2$, the printed series evaluates to
  $-3/4 \neq 1/4 = \{a_n[e^{-x}]\}_L(2)$ (`prop_exponential3_neg_counterexample`). The repaired
  right Maclaurin series is proved via Abel summation in `seqExpNegL_abelSum_rightMaclaurin`.
-/

namespace Papers.arxiv_2203_13676

public section

open scoped Topology

private lemma hasSum_of_support_subset {R : Type*} [AddCommMonoid R] [TopologicalSpace R]
    {f : ℕ → R} {s₀ : Finset ℕ} (hzero : ∀ k, k ∉ s₀ → f k = 0) :
    HasSum f (∑ k ∈ s₀, f k) := by
  rw [HasSum]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop s₀] with s hs
  exact Finset.sum_subset hs fun k _ hk ↦ hzero k hk

private lemma hasSum_choose_add_mul_pow (d : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun m : ℕ ↦ ((m + d).choose m : ℝ) * x ^ m) ((1 - x)⁻¹ ^ (d + 1)) := by
  have hmem : x ∈ Metric.eball (0 : ℝ) ‖(1 : ℝ)‖ₑ := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_one, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact hx
  refine ((Real.one_div_sub_pow_hasFPowerSeriesOnBall_zero d one_ne_zero).hasSum_sub
    hmem).congr_fun (fun m ↦ by
      simp [FormalMultilinearSeries.coeff_ofScalars, Nat.add_comm d m, Nat.choose_symm_add,
        mul_comm]) |>.trans_eq (by simp [one_div, inv_pow])

/-! ### Section 5.1: Right Sequence Exponential and Factorial-Power Sequences -/

/-- Right sequence version $\{a_n[e^x]\}_R = \{2^n\}$ of the exponential function. -/
def seqExpR {R : Type*} [Semiring R] (n : ℕ) : R :=
  (2 : R) ^ n

/-- Definitional unfolding of `seqExpR`. -/
lemma seqExpR_def {R : Type*} [Semiring R] :
    seqExpR (R := R) = fun n : ℕ ↦ (2 : R) ^ n := by
  rfl

/-- Evaluation of `seqExpR` at index `n`. -/
@[simp]
lemma seqExpR_apply {R : Type*} [Semiring R] (n : ℕ) :
    seqExpR (R := R) n = (2 : R) ^ n := by
  rfl

/-- Defining differential relation $\mathcal{D}_R \{a_n[e^x]\}_R = \{a_n[e^x]\}_R$. -/
theorem rightDiff_seqExpR {R : Type*} [Ring R] :
    rightDiff (seqExpR (R := R)) = seqExpR (R := R) := by
  ext n
  rw [rightDiff_apply, seqExpR_apply, seqExpR_apply, pow_succ', two_mul, add_sub_cancel_right]

/-- Uniqueness up to the initial term $a_0$ of solutions to $\mathcal{D}_R \{a_n\} = \{a_n\}$. -/
theorem seqExpR_unique {R : Type*} [Ring R] {a : ℕ → R} (ha : rightDiff a = a) (n : ℕ) :
    a n = a 0 * seqExpR (R := R) n := by
  induction n with
  | zero => simp [seqExpR_apply]
  | succ n ih =>
    have hstep := congrFun ha n
    rw [rightDiff_apply, sub_eq_iff_eq_add] at hstep
    rw [hstep, ih, seqExpR_apply, seqExpR_apply, pow_succ, ← mul_assoc, mul_two]

/-- Left-differential triviality remark: any sequence satisfying $\mathcal{D}_L \{a_n\} = \{a_n\}$
vanishes identically for every index $n \in \mathbb{N}$. -/
theorem leftDiff_eq_self_eq_zero {R : Type*} [AddGroup R] {aNeg1 : R} {a : ℕ → R}
    (ha : leftDiff aNeg1 a = a) (n : ℕ) : a n = 0 := by
  have hstep := congrFun ha (n + 1)
  rw [leftDiff_succ, sub_eq_iff_eq_add] at hstep
  simpa using hstep.symm

private lemma sum_range_choose_succ (k m : ℕ) :
    ∑ i ∈ Finset.range m, i.choose k = m.choose (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, add_comm, ← Nat.choose_succ_succ]

private lemma leftIntegral_zero_seqOne {R : Type*} [Semiring R] :
    leftIntegral (0 : R) (seqOne (R := R)) = seqX (R := R) := by
  ext n
  simp [leftIntegral_apply, seqOne_apply, seqX_apply]

/-- Left sequence version $\{a_n[x^k/k!]\}_L$ defined via iterated left integrals of $\{a_n[x]\}$,
with base cases `seqOne` at `0` and `seqX` at `1`. -/
def seqXDivFactL {R : Type*} [Semiring R] : ℕ → ℕ → R
  | 0 => seqOne
  | 1 => seqX
  | k + 2 => (leftIntegral (0 : R))^[k + 1] seqX

/-- Definitional unfolding of `seqXDivFactL`. -/
lemma seqXDivFactL_def {R : Type*} [Semiring R] (k : ℕ) :
    seqXDivFactL (R := R) k = match k with
      | 0 => seqOne
      | 1 => seqX
      | m + 2 => (leftIntegral (0 : R))^[m + 1] seqX := by
  rcases k with _ | _ | m <;> rfl

/-- Evaluation of `seqXDivFactL` at `k = 0`. -/
lemma seqXDivFactL_zero {R : Type*} [Semiring R] :
    seqXDivFactL (R := R) 0 = seqOne (R := R) := by
  rfl

/-- Evaluation of `seqXDivFactL` at `k = 1`. -/
lemma seqXDivFactL_one {R : Type*} [Semiring R] :
    seqXDivFactL (R := R) 1 = seqX (R := R) := by
  rfl

/-- Evaluation of `seqXDivFactL` at `k + 2`. -/
lemma seqXDivFactL_add_two {R : Type*} [Semiring R] (k : ℕ) :
    seqXDivFactL (R := R) (k + 2) = (leftIntegral (0 : R))^[k + 1] (seqX (R := R)) := by
  rfl

/-- Unified iterated-integral characterization:
$\{a_n[x^k/k!]\}_L = (\mathcal{I}_L^0)^k \{a_n[1]\}$ for all $k \in \mathbb{N}$. -/
theorem seqXDivFactL_eq_iterate_seqOne {R : Type*} [Semiring R] (k : ℕ) :
    seqXDivFactL (R := R) k = (leftIntegral (0 : R))^[k] (seqOne (R := R)) := by
  rcases k with _ | _ | m
  · rfl
  · simp [seqXDivFactL_one, leftIntegral_zero_seqOne]
  · rw [seqXDivFactL_add_two, ← leftIntegral_zero_seqOne]
    exact (Function.iterate_succ_apply (leftIntegral (0 : R)) (m + 1) (seqOne (R := R))).symm

/-- Inductive left-integral step: $\mathcal{I}_L^0 \{a_n[x^k/k!]\}_L = \{a_n[x^{k+1}/(k+1)!]\}_L$.
-/
theorem leftIntegral_seqXDivFactL {R : Type*} [Semiring R] (k : ℕ) :
    leftIntegral (0 : R) (seqXDivFactL (R := R) k) = seqXDivFactL (R := R) (k + 1) := by
  rw [seqXDivFactL_eq_iterate_seqOne, seqXDivFactL_eq_iterate_seqOne]
  exact (Function.iterate_succ_apply' (leftIntegral (0 : R)) k (seqOne (R := R))).symm

/-- Closed-form binomial formula: the $m$-th entry of $\{a_n[x^k/k!]\}_L$ is $\binom{m}{k}$. -/
@[simp]
theorem seqXDivFactL_apply {R : Type*} [Semiring R] (k m : ℕ) :
    seqXDivFactL (R := R) k m = (m.choose k : R) := by
  rw [seqXDivFactL_eq_iterate_seqOne]
  induction k generalizing m with
  | zero => simp [seqOne_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply', leftIntegral_apply, add_zero]
    have hsum : ∑ i ∈ Finset.range m, ((leftIntegral (0 : R))^[k] (seqOne (R := R))) i =
        ((∑ i ∈ Finset.range m, i.choose k : ℕ) : R) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ih i
    rw [hsum, sum_range_choose_succ]

/-- Right sequence version $\{a_n[x^k/k!]\}_R$ defined via iterated right integrals of
$\{a_n[x]\}$, with base cases `seqOne` at `0` and `seqX` at `1`. -/
def seqXDivFactR {R : Type*} [Semiring R] : ℕ → ℕ → R
  | 0 => seqOne
  | 1 => seqX
  | k + 2 => (rightIntegral (0 : R))^[k + 1] seqX

/-- Definitional unfolding of `seqXDivFactR`. -/
lemma seqXDivFactR_def {R : Type*} [Semiring R] (k : ℕ) :
    seqXDivFactR (R := R) k = match k with
      | 0 => seqOne
      | 1 => seqX
      | m + 2 => (rightIntegral (0 : R))^[m + 1] seqX := by
  rcases k with _ | _ | m <;> rfl

/-- Evaluation of `seqXDivFactR` at `k = 0`. -/
lemma seqXDivFactR_zero {R : Type*} [Semiring R] :
    seqXDivFactR (R := R) 0 = seqOne (R := R) := by
  rfl

/-- Evaluation of `seqXDivFactR` at `k = 1`. -/
lemma seqXDivFactR_one {R : Type*} [Semiring R] :
    seqXDivFactR (R := R) 1 = seqX (R := R) := by
  rfl

/-- Evaluation of `seqXDivFactR` at `k + 2`. -/
lemma seqXDivFactR_add_two {R : Type*} [Semiring R] (k : ℕ) :
    seqXDivFactR (R := R) (k + 2) = (rightIntegral (0 : R))^[k + 1] (seqX (R := R)) := by
  rfl

private lemma rightIntegral_shift_eq_shift_leftIntegral {R : Type*} [AddCommMonoid R]
    {r : ℕ} {a : ℕ → R} (ha : ∀ i < r, a i = 0) :
    rightIntegral (0 : R) (shift r a) = shift (r + 1) (leftIntegral (0 : R) a) := by
  ext n
  rw [rightIntegral_apply, shift_apply, leftIntegral_apply, add_zero, add_zero]
  have hzero : ∑ i ∈ Finset.range r, a i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ ha i (Finset.mem_range.mp hi)
  have hsplit : ∑ i ∈ Finset.range (n + (r + 1)), a i =
      (∑ i ∈ Finset.range r, a i) + ∑ i ∈ Finset.range (n + 1), a (r + i) := by
    rw [show n + (r + 1) = r + (n + 1) by omega, Finset.sum_range_add]
  rw [hsplit, hzero, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [shift_apply, Nat.add_comm i r]

/-- Shift relation $\{a_n[x^k/k!]\}_R = \mathcal{S}_{k-1} \{a_n[x^k/k!]\}_L$ for all $k \ge 1$.
-/
theorem seqXDivFactR_eq_shift {R : Type*} [Semiring R] {k : ℕ} (hk : 1 ≤ k) :
    seqXDivFactR (R := R) k = shift (k - 1) (seqXDivFactL (R := R) k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  clear hk
  rw [Nat.add_sub_cancel]
  induction j with
  | zero => simp [seqXDivFactR_one, seqXDivFactL_one]
  | succ j ih =>
    have hj : seqXDivFactR (R := R) (j + 2) =
        rightIntegral (0 : R) (seqXDivFactR (R := R) (j + 1)) := by
      rcases j with _ | j
      · rfl
      · rw [seqXDivFactR_add_two, seqXDivFactR_add_two, Function.iterate_succ_apply']
    rw [hj, ih]
    have ha : ∀ i < j, seqXDivFactL (R := R) (j + 1) i = 0 := by
      intro i hi
      rw [seqXDivFactL_apply, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    rw [rightIntegral_shift_eq_shift_leftIntegral ha, leftIntegral_seqXDivFactL]

/-- Closed-form binomial formula for `1 ≤ k`:
$\{a_n[x^k/k!]\}_R(m) = \binom{m + k - 1}{k}$. -/
theorem seqXDivFactR_apply_pos {R : Type*} [Semiring R] {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    seqXDivFactR (R := R) k m = ((m + k - 1).choose k : R) := by
  rw [seqXDivFactR_eq_shift hk, shift_apply, seqXDivFactL_apply]
  congr 2
  omega

/-- Evaluation of `seqXDivFactR` at `k = 0`. -/
@[simp]
lemma seqXDivFactR_zero_apply {R : Type*} [Semiring R] (m : ℕ) :
    seqXDivFactR (R := R) 0 m = 1 := by
  simp [seqXDivFactR_zero, seqOne_apply]

/-- Evaluation of `seqXDivFactR` at `k = 1`. -/
@[simp]
lemma seqXDivFactR_one_apply {R : Type*} [Semiring R] (m : ℕ) :
    seqXDivFactR (R := R) 1 m = (m : R) := by
  simp [seqXDivFactR_one, seqX_apply]

/-- Numeric sample values of iterated left and right integrals of $\{a_n[x]\}$. -/
theorem seqXDivFactR_sample_values :
    (List.ofFn fun i : Fin 6 ↦ leftIntegral (0 : ℕ) seqX i.1) = [0, 0, 1, 3, 6, 10] ∧
    (List.ofFn fun i : Fin 7 ↦ (leftIntegral (0 : ℕ))^[2] seqX i.1) =
      [0, 0, 0, 1, 4, 10, 20] ∧
    (List.ofFn fun i : Fin 8 ↦ (leftIntegral (0 : ℕ))^[3] seqX i.1) =
      [0, 0, 0, 0, 1, 5, 15, 35] ∧
    (List.ofFn fun i : Fin 5 ↦ rightIntegral (0 : ℕ) seqX i.1) = [0, 1, 3, 6, 10] ∧
    (List.ofFn fun i : Fin 5 ↦ (rightIntegral (0 : ℕ))^[2] seqX i.1) = [0, 1, 4, 10, 20] ∧
    (List.ofFn fun i : Fin 5 ↦ (rightIntegral (0 : ℕ))^[3] seqX i.1) = [0, 1, 5, 15, 35] := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, leftIntegral_apply,
    rightIntegral_apply, seqX_apply, add_zero, Nat.cast_id]
  decide

/-- Left sequence Maclaurin finite-sum identity:
$\{a_n[e^x]\}_R(m) = \sum_{k=0}^{m} \{a_n[x^k/k!]\}_L(m)$. -/
theorem seqExpR_eq_sum_seqXDivFactL {R : Type*} [Semiring R] (m : ℕ) :
    seqExpR (R := R) m = ∑ k ∈ Finset.range (m + 1), seqXDivFactL (R := R) k m := by
  rw [seqExpR_apply]
  have hnat : ∑ k ∈ Finset.range (m + 1), m.choose k = 2 ^ m := Nat.sum_range_choose m
  have hcast : ((∑ k ∈ Finset.range (m + 1), m.choose k : ℕ) : R) = ((2 ^ m : ℕ) : R) :=
    congrArg Nat.cast hnat
  rw [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] at hcast
  rw [← hcast]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [seqXDivFactL_apply]

/-- Left sequence Maclaurin series for $\{a_n[e^x]\}_R$:
$\{a_n[e^x]\}_R = \sum_{k=0}^\infty \{a_n[x^k/k!]\}_L$. -/
theorem seqExpR_hasSum_seqXDivFactL {R : Type*} [Semiring R] [TopologicalSpace R] (m : ℕ) :
    HasSum (fun k : ℕ ↦ seqXDivFactL (R := R) k m) (seqExpR (R := R) m) := by
  rw [seqExpR_eq_sum_seqXDivFactL]
  refine hasSum_of_support_subset fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [seqXDivFactL_apply, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero]

/-- Right sequence Maclaurin series for $\{a_n[e^x]\}_R$:
$\{a_n[e^x]\}_R = \sum_{k=0}^\infty \frac{1}{2^k} \{a_n[x^k/k!]\}_R$. -/
theorem seqExpR_hasSum_seqXDivFactR (m : ℕ) :
    HasSum (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k * seqXDivFactR (R := ℝ) k m) (seqExpR (R := ℝ) m) := by
  rcases m with _ | d
  · rw [seqExpR_apply, pow_zero]
    have hzero : ∀ k, k ∉ ({0} : Finset ℕ) →
        (2 : ℝ)⁻¹ ^ k * seqXDivFactR (R := ℝ) k 0 = 0 := by
      intro k hk
      rw [Finset.mem_singleton] at hk
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      rw [seqXDivFactR_apply_pos hk1, Nat.zero_add,
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    simpa using hasSum_of_support_subset hzero
  · have hx : |(2 : ℝ)⁻¹| < 1 := by norm_num
    have hsum := hasSum_choose_add_mul_pow d hx
    have hrhs : (1 - (2 : ℝ)⁻¹)⁻¹ ^ (d + 1) = seqExpR (R := ℝ) (d + 1) := by
      rw [seqExpR_apply]
      norm_num
    rw [hrhs] at hsum
    refine hsum.congr_fun fun k ↦ ?_
    rcases k with _ | k
    · simp
    · rw [seqXDivFactR_apply_pos (Nat.succ_pos k) (d + 1)]
      have hidx : d + 1 + (k + 1) - 1 = k + 1 + d := by omega
      rw [hidx, mul_comm]

/-- Numeric verification of the initial right-Maclaurin series terms for $m = 0, 1, 2$. -/
theorem seqExpR_rightMaclaurin_samples :
    HasSum (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k * seqXDivFactR (R := ℝ) k 0) 1 ∧
    (List.ofFn fun k : Fin 3 ↦ (2 : ℝ)⁻¹ ^ k.1 * seqXDivFactR (R := ℝ) k.1 0) = [1, 0, 0] ∧
    HasSum (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k * seqXDivFactR (R := ℝ) k 1) 2 ∧
    (List.ofFn fun k : Fin 3 ↦ (2 : ℝ)⁻¹ ^ k.1 * seqXDivFactR (R := ℝ) k.1 1) =
      [1, 1 / 2, 1 / 4] ∧
    HasSum (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k * seqXDivFactR (R := ℝ) k 2) 4 ∧
    (List.ofFn fun k : Fin 3 ↦ (2 : ℝ)⁻¹ ^ k.1 * seqXDivFactR (R := ℝ) k.1 2) =
      [1, 2 / 2, 3 / 4] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [seqExpR_apply] using seqExpR_hasSum_seqXDivFactR 0
  · simp [seqXDivFactR_apply_pos]
  · simpa [seqExpR_apply] using seqExpR_hasSum_seqXDivFactR 1
  · simp [seqXDivFactR_apply_pos]
    norm_num
  · convert seqExpR_hasSum_seqXDivFactR 2
    rw [seqExpR_apply]
    norm_num
  · simp [seqXDivFactR_apply_pos]
    norm_num

/-- Explicit alternating-sum formula for Eulerian numbers $A(n, k)$ ($n \ge 1$):
$A(n, k) = \sum_{l=0}^{k+1} (-1)^l \binom{n+1}{l} (k + 1 - l)^n$. -/
theorem eulerianNumber_eq_alternating_sum {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) :
    (n.eulerianNumber k : R) =
      ∑ l ∈ Finset.range (k + 2),
        (-1 : R) ^ l * ((n + 1).choose l : R) * ((k + 1 - l : ℕ) : R) ^ n := by
  rw [Nat.cast_eulerianNumber_eq_sum hn k]
  conv_rhs => rw [Finset.sum_range_succ]
  simp [zero_pow (by omega : n ≠ 0)]

/-- Worpitzky-Eulerian decomposition via shifted left factorial-power sequences ($1 \le n$):
$\{a_n[x^n]\} = \sum_{k=0}^{n-1} A(n, k) \mathcal{S}_k \{a_n[x^n/n!]\}_L$. -/
theorem seqPowNat_eq_sum_eulerianNumber_shift {R : Type*} [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    seqPowNat (R := R) n =
      ∑ k ∈ Finset.range n,
        (n.eulerianNumber k : R) • shift k (seqXDivFactL (R := R) n) := by
  ext m
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, shift_apply, seqXDivFactL_apply,
    seqPowNat_apply]
  have hnat : ∑ k ∈ Finset.range n, n.eulerianNumber k * (m + k).choose n = m ^ n :=
    Nat.sum_eulerianNumber_mul_choose hn m
  have hcast : ((∑ k ∈ Finset.range n, n.eulerianNumber k * (m + k).choose n : ℕ) : R) =
      ((m ^ n : ℕ) : R) := congrArg Nat.cast hnat
  rw [Nat.cast_sum, Nat.cast_pow] at hcast
  rw [← hcast]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.cast_mul]

/-- Worpitzky-Eulerian decomposition via zero-inserted right factorial-power sequences
($1 \le n$): $\{a_n[x^n]\} = \sum_{k=0}^{n-1} A(n, k) I_0^{n-1-k} \{a_n[x^n/n!]\}_R$. -/
theorem seqPowNat_eq_sum_eulerianNumber_insertZero {R : Type*} [Semiring R] {n : ℕ}
    (hn : 1 ≤ n) :
    seqPowNat (R := R) n =
      ∑ k ∈ Finset.range n,
        (n.eulerianNumber k : R) • (insertZero^[n - 1 - k] (seqXDivFactR (R := R) n)) := by
  rw [seqPowNat_eq_sum_eulerianNumber_shift hn]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hk)
  have ha : ∀ i < n - 1, seqXDivFactL (R := R) n i = 0 := by
    intro i hi
    rw [seqXDivFactL_apply, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  rw [seqXDivFactR_eq_shift hn, shift_insertZero_iterate_of_zero hkn ha]

/-- Failure of naive doubling $\{a_n[x^2]\} = 2 \{a_n[x^2/2]\}_L$ and its shifted correction
$\{a_n[x^2]\} = \{a_n[x^2/2]\}_L + \mathcal{S}_1 \{a_n[x^2/2]\}_L$, plus $A(3, 2) = 1$. -/
theorem seqPowNat_two_and_eulerian_three_two {R : Type*} [Semiring R] :
    seqPowNat (R := ℕ) 2 ≠ seqXDivFactL (R := ℕ) 2 + seqXDivFactL (R := ℕ) 2 ∧
    seqPowNat (R := R) 2 = seqXDivFactL (R := R) 2 + shift 1 (seqXDivFactL (R := R) 2) ∧
    Nat.eulerianNumber 3 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := congrFun h 1
    simp [seqPowNat_apply, seqXDivFactL_apply] at h1
  · have h := seqPowNat_eq_sum_eulerianNumber_shift (R := R) (n := 2) (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    have h20 : (2 : ℕ).eulerianNumber 0 = 1 := Nat.eulerianNumber_zero_right 2
    have h21 : (2 : ℕ).eulerianNumber 1 = 1 := Nat.eulerianNumber_pred (by omega)
    simpa [h20, h21] using h
  · exact Nat.eulerianNumber_pred (by omega)

/-! ### Section 5.2: Left Sequence Negative Exponential and Abel Summation -/

/-- Left sequence version $\{a_n[e^{-x}]\}_L = \{2^{-n}\}$ of $e^{-x}$. -/
def seqExpNegL {R : Type*} [DivisionRing R] (n : ℕ) : R :=
  (2 : R)⁻¹ ^ n

/-- Definitional unfolding of `seqExpNegL`. -/
lemma seqExpNegL_def {R : Type*} [DivisionRing R] :
    seqExpNegL (R := R) = fun n : ℕ ↦ (2 : R)⁻¹ ^ n := by
  rfl

/-- Evaluation of `seqExpNegL` at index `n`. -/
@[simp]
lemma seqExpNegL_apply {R : Type*} [DivisionRing R] (n : ℕ) :
    seqExpNegL (R := R) n = (2 : R)⁻¹ ^ n := by
  rfl

/-- Defining left-differential equation $\mathcal{D}_L \{a_n[e^{-x}]\}_L = -\{a_n[e^{-x}]\}_L$
with boundary value $a_{-1} = 2$, assuming $2 \neq 0$ in `R`. -/
theorem leftDiff_seqExpNegL {R : Type*} [DivisionRing R] (h2 : (2 : R) ≠ 0) :
    leftDiff (2 : R) (seqExpNegL (R := R)) = -(seqExpNegL (R := R)) := by
  ext n
  cases n with
  | zero =>
    rw [Pi.neg_apply, leftDiff_zero, seqExpNegL_apply, pow_zero, ← one_add_one_eq_two,
      sub_add_eq_sub_sub, sub_self, zero_sub]
  | succ n =>
    rw [Pi.neg_apply, leftDiff_succ, seqExpNegL_apply, seqExpNegL_apply, pow_succ']
    have hmul : (2 : R) * (2 : R)⁻¹ = 1 := mul_inv_cancel₀ h2
    have hsplit : (2 : R)⁻¹ ^ n = (2 : R)⁻¹ * (2 : R)⁻¹ ^ n + (2 : R)⁻¹ * (2 : R)⁻¹ ^ n := by
      calc
        (2 : R)⁻¹ ^ n = 1 * (2 : R)⁻¹ ^ n := (one_mul _).symm
        _ = ((2 : R) * (2 : R)⁻¹) * (2 : R)⁻¹ ^ n := by rw [hmul]
        _ = ((1 + 1 : R) * (2 : R)⁻¹) * (2 : R)⁻¹ ^ n := by rw [one_add_one_eq_two]
        _ = ((2 : R)⁻¹ + (2 : R)⁻¹) * (2 : R)⁻¹ ^ n := by rw [add_mul, one_mul]
        _ = (2 : R)⁻¹ * (2 : R)⁻¹ ^ n + (2 : R)⁻¹ * (2 : R)⁻¹ ^ n := add_mul _ _ _
    calc
      (2 : R)⁻¹ * (2 : R)⁻¹ ^ n - (2 : R)⁻¹ ^ n
        = (2 : R)⁻¹ * (2 : R)⁻¹ ^ n -
            ((2 : R)⁻¹ * (2 : R)⁻¹ ^ n + (2 : R)⁻¹ * (2 : R)⁻¹ ^ n) := by
          conv_lhs => rhs; rw [hsplit]
      _ = -((2 : R)⁻¹ * (2 : R)⁻¹ ^ n) := by abel

/-- Uniqueness up to the initial term $a_0$ of solutions to $\mathcal{D}_L \{a_n\} = -\{a_n\}$
when $2 \neq 0$ in `R`. -/
theorem seqExpNegL_unique {R : Type*} [DivisionRing R] (h2 : (2 : R) ≠ 0) {aNeg1 : R}
    {a : ℕ → R} (ha : leftDiff aNeg1 a = -a) (n : ℕ) :
    a n = a 0 * seqExpNegL (R := R) n := by
  have hcomm : ∀ x : R, Commute (2 : R)⁻¹ x := by
    intro x
    have hc : Commute (2 : R) x := by simpa using (Nat.commute_cast x 2).symm
    exact hc.inv_left₀
  induction n with
  | zero => simp [seqExpNegL_apply]
  | succ n ih =>
    have hstep := congrFun ha (n + 1)
    rw [Pi.neg_apply, leftDiff_succ] at hstep
    have h2a : (2 : R) * a (n + 1) = a n := by
      have hadd : a (n + 1) + a (n + 1) = a n := by
        calc
          a (n + 1) + a (n + 1) = a (n + 1) - -a (n + 1) := by rw [sub_neg_eq_add]
          _ = a (n + 1) - (a (n + 1) - a n) := by rw [← hstep]
          _ = a n := sub_sub_cancel (a (n + 1)) (a n)
      rwa [← two_mul] at hadd
    have han1 : a (n + 1) = (2 : R)⁻¹ * a n := by
      calc
        a (n + 1) = (2 : R)⁻¹ * ((2 : R) * a (n + 1)) := by
          rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
        _ = (2 : R)⁻¹ * a n := by rw [h2a]
    rw [han1, ih, seqExpNegL_apply, seqExpNegL_apply, pow_succ', ← mul_assoc,
      (hcomm (a 0)).eq, mul_assoc]

/-- Boundary condition $a_{-1} = 2$ forces $a = \{a_n[e^{-x}]\}_L$ when $2 \neq 0$. -/
theorem seqExpNegL_eq_of_leftDiff_two {R : Type*} [DivisionRing R] (h2 : (2 : R) ≠ 0)
    {a : ℕ → R} (ha : leftDiff (2 : R) a = -a) : a = seqExpNegL (R := R) := by
  ext n
  have h0 := congrFun ha 0
  rw [Pi.neg_apply, leftDiff_zero] at h0
  have h2a0 : (2 : R) * a 0 = (2 : R) := by
    have hadd : a 0 + a 0 = 2 := by
      calc
        a 0 + a 0 = a 0 - -a 0 := by rw [sub_neg_eq_add]
        _ = a 0 - (a 0 - 2) := by rw [← h0]
        _ = 2 := sub_sub_cancel (a 0) 2
    rwa [← two_mul] at hadd
  have ha0 : a 0 = 1 := mul_left_cancel₀ h2 (by simpa using h2a0)
  rw [seqExpNegL_unique h2 ha n, ha0, one_mul]

/-- Right-differential remark for $e^{-x}$: any sequence satisfying
$\mathcal{D}_R \{a_n\} = -\{a_n\}$ vanishes at every positive index $n + 1$. -/
theorem rightDiff_eq_neg_succ_eq_zero {R : Type*} [AddGroup R] {a : ℕ → R}
    (ha : rightDiff a = -a) (n : ℕ) : a (n + 1) = 0 := by
  have hstep := congrFun ha n
  rw [Pi.neg_apply, rightDiff_apply, sub_eq_iff_eq_add] at hstep
  simpa [neg_add_cancel] using hstep

/-- Inverse relation $\{a_n[e^x]\}_R^{-1} = \{a_n[e^{-x}]\}_L$. -/
theorem seqExpR_inv_eq_seqExpNegL {R : Type*} [DivisionRing R] :
    (seqExpR (R := R))⁻¹ = seqExpNegL (R := R) := by
  ext n
  rw [Pi.inv_apply, seqExpR_apply, seqExpNegL_apply, inv_pow]

/-- Pointwise cancellation $\{a_n[e^x]\}_R \cdot \{a_n[e^{-x}]\}_L = 1$ when $2 \neq 0$. -/
theorem seqExpR_mul_seqExpNegL {R : Type*} [DivisionRing R] (h2 : (2 : R) ≠ 0) :
    seqExpR (R := R) * seqExpNegL (R := R) = 1 := by
  rw [← seqExpR_inv_eq_seqExpNegL]
  exact seq_mul_inv_self fun n ↦ by rw [seqExpR_apply]; exact pow_ne_zero n h2

/-- Left sequence Maclaurin finite-sum identity for $\{a_n[e^{-x}]\}_L$ when $2 \neq 0$:
$\{a_n[e^{-x}]\}_L(m) = \sum_{k=0}^m \frac{(-1)^k}{2^k} \{a_n[x^k/k!]\}_L(m)$. -/
theorem seqExpNegL_eq_sum_seqXDivFactL {R : Type*} [DivisionRing R] (h2 : (2 : R) ≠ 0) (m : ℕ) :
    seqExpNegL (R := R) m =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : R) ^ k / (2 : R) ^ k * seqXDivFactL (R := R) k m := by
  have hhalf : (1 : R) - (2 : R)⁻¹ = (2 : R)⁻¹ := by
    calc
      (1 : R) - (2 : R)⁻¹ = (2 : R) * (2 : R)⁻¹ - 1 * (2 : R)⁻¹ := by
        rw [mul_inv_cancel₀ h2, one_mul]
      _ = ((2 : R) - 1) * (2 : R)⁻¹ := (sub_mul (2 : R) 1 (2 : R)⁻¹).symm
      _ = (2 : R)⁻¹ := by rw [← one_add_one_eq_two, add_sub_cancel_right, one_mul]
  have hcomm : Commute (-(2 : R)⁻¹) (1 : R) := Commute.one_right _
  have hpow := hcomm.add_pow m
  rw [add_comm (-(2 : R)⁻¹) 1, ← sub_eq_add_neg, hhalf, ← seqExpNegL_apply] at hpow
  rw [hpow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, seqXDivFactL_apply, div_eq_mul_inv, ← inv_pow]
  have hneg : (-(2 : R)⁻¹) ^ k = (-1 : R) ^ k * (2 : R)⁻¹ ^ k := by
    rw [neg_eq_neg_one_mul]
    exact (Commute.neg_one_left (2 : R)⁻¹).mul_pow k
  rw [hneg]

/-- Left sequence Maclaurin series for $\{a_n[e^{-x}]\}_L$:
$\{a_n[e^{-x}]\}_L = \sum_{k=0}^\infty \frac{(-1)^k}{2^k} \{a_n[x^k/k!]\}_L$. -/
theorem seqExpNegL_hasSum_seqXDivFactL {R : Type*} [DivisionRing R] [TopologicalSpace R]
    (h2 : (2 : R) ≠ 0) (m : ℕ) :
    HasSum (fun k : ℕ ↦ (-1 : R) ^ k / (2 : R) ^ k * seqXDivFactL (R := R) k m)
      (seqExpNegL (R := R) m) := by
  rw [seqExpNegL_eq_sum_seqXDivFactL h2 m]
  refine hasSum_of_support_subset fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [seqXDivFactL_apply, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, mul_zero]

/-- Abel summability of a real series $\sum_{n=0}^\infty f(n)$ to sum $S$: $\sum_n f(n) r^n$
converges for every $r \in [0, 1)$ and $\lim_{r \to 1^-} \sum_{n=0}^\infty f(n) r^n = S$. -/
def HasAbelSum (f : ℕ → ℝ) (S : ℝ) : Prop :=
  (∀ r ∈ Set.Ico (0 : ℝ) 1, Summable (fun n ↦ f n * r ^ n)) ∧
    Filter.Tendsto (fun r ↦ ∑' n, f n * r ^ n) (𝓝[<] (1 : ℝ)) (𝓝 S)

/-- Definitional unfolding of `HasAbelSum`. -/
lemma hasAbelSum_def :
    HasAbelSum = fun f S ↦
      (∀ r ∈ Set.Ico (0 : ℝ) 1, Summable (fun n ↦ f n * r ^ n)) ∧
        Filter.Tendsto (fun r ↦ ∑' n, f n * r ^ n) (𝓝[<] (1 : ℝ)) (𝓝 S) := by
  rfl

/-- Characterization of `HasAbelSum`. -/
@[simp]
lemma hasAbelSum_iff (f : ℕ → ℝ) (S : ℝ) :
    HasAbelSum f S ↔
      (∀ r ∈ Set.Ico (0 : ℝ) 1, Summable (fun n ↦ f n * r ^ n)) ∧
        Filter.Tendsto (fun r ↦ ∑' n, f n * r ^ n) (𝓝[<] (1 : ℝ)) (𝓝 S) :=
  Iff.rfl

/-- Negative binomial power series expansion $(1 + x)^{-n} = \sum_{k=0}^\infty
\{a_n[x^k/k!]\}_R(n) (-x)^k$ for $|x| < 1$. -/
theorem neg_binomial_hasSum (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ seqXDivFactR (R := ℝ) k n * (-x) ^ k) ((1 + x)⁻¹ ^ n) := by
  rcases n with _ | d
  · rw [pow_zero]
    have hzero : ∀ k, k ∉ ({0} : Finset ℕ) →
        seqXDivFactR (R := ℝ) k 0 * (-x) ^ k = 0 := by
      intro k hk
      rw [Finset.mem_singleton] at hk
      rw [seqXDivFactR_apply_pos (Nat.pos_of_ne_zero hk), Nat.zero_add,
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    simpa using hasSum_of_support_subset hzero
  · have hnx : |-x| < 1 := by simpa [abs_neg] using hx
    have hsum := hasSum_choose_add_mul_pow d hnx
    rw [sub_neg_eq_add] at hsum
    refine hsum.congr_fun fun k ↦ ?_
    rcases k with _ | k
    · simp
    · rw [seqXDivFactR_apply_pos (Nat.succ_pos k) (d + 1)]
      have hidx : d + 1 + (k + 1) - 1 = k + 1 + d := by omega
      rw [hidx]

private lemma prod_nat_add_eq_choose_mul_factorial (n k : ℕ) (hn : 1 ≤ n) :
    (∏ i ∈ Finset.range k, ((n : ℝ) + i)) / (k.factorial : ℝ) =
      ((n + k - 1).choose k : ℝ) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  clear hn
  rw [div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  induction k with
  | zero => simp
  | succ k ih =>
    have hch : (k + 1) * (d + 1 + (k + 1) - 1).choose (k + 1) =
        (d + 1 + k) * (d + 1 + k - 1).choose k := by
      have h1 : d + 1 + (k + 1) - 1 = d + k + 1 := by omega
      have h2 : d + 1 + k - 1 = d + k := by omega
      rw [h1, h2]
      simpa [Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        (Nat.add_one_mul_choose_eq (d + k) k).symm
    have hcast : (((k + 1 : ℕ) : ℝ)) * ((d + 1 + (k + 1) - 1).choose (k + 1) : ℝ) =
        ((d + 1 + k : ℕ) : ℝ) * ((d + 1 + k - 1).choose k : ℝ) := by
      exact_mod_cast hch
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast at hcast ⊢
    linear_combination -(k.factorial : ℝ) * hcast

/-- Negative binomial power series expansion in rising-factorial form:
$(1 + x)^{-n} = \sum_{k=0}^\infty \frac{n(n+1)\cdots(n+k-1)}{k!} (-x)^k$ for $|x| < 1$. -/
theorem neg_binomial_pochhammer_hasSum (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ (∏ i ∈ Finset.range k, ((n : ℝ) + i)) / (k.factorial : ℝ) * (-x) ^ k)
      ((1 + x)⁻¹ ^ n) := by
  refine (neg_binomial_hasSum n hx).congr_fun fun k ↦ ?_
  rcases n with _ | d
  · rcases k with _ | k
    · simp
    · rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_zero, zero_div, zero_mul,
        seqXDivFactR_apply_pos (Nat.succ_pos k), Nat.zero_add,
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  · rcases k with _ | k
    · simp
    · rw [prod_nat_add_eq_choose_mul_factorial (d + 1) (k + 1) (Nat.succ_pos d),
        seqXDivFactR_apply_pos (Nat.succ_pos k) (d + 1)]

/-- Repaired right sequence Maclaurin series for $\{a_n[e^{-x}]\}_L$ in the sense of Abel
summation: $\{a_n[e^{-x}]\}_L = \sum_{k=0}^\infty (-1)^k \{a_n[x^k/k!]\}_R$. -/
theorem seqExpNegL_abelSum_rightMaclaurin (m : ℕ) :
    HasAbelSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * seqXDivFactR (R := ℝ) k m)
      (seqExpNegL (R := ℝ) m) := by
  rw [hasAbelSum_iff]
  have hsum : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      HasSum (fun k : ℕ ↦ ((-1 : ℝ) ^ k * seqXDivFactR (R := ℝ) k m) * r ^ k)
        ((1 + r)⁻¹ ^ m) := by
    intro r hr
    have hrabs : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩
    refine (neg_binomial_hasSum m hrabs).congr_fun fun k ↦ ?_
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  refine ⟨fun r hr ↦ (hsum r hr).summable, ?_⟩
  have hIco : Set.Ico (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, by norm_num, fun r ⟨h0, h1⟩ ↦ ⟨h0.le, h1⟩⟩
  have htend : Filter.Tendsto (fun r : ℝ ↦ (1 + r)⁻¹ ^ m) (𝓝[<] (1 : ℝ))
      (𝓝 (seqExpNegL (R := ℝ) m)) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ (1 + r)⁻¹ ^ m) 1 :=
      ((continuousAt_const.add continuousAt_id).inv₀ (by norm_num)).pow m
    have hval : (1 + (1 : ℝ))⁻¹ ^ m = seqExpNegL (R := ℝ) m := by
      rw [seqExpNegL_apply]
      norm_num
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [hIco] with r hr
  exact (hsum r hr).tsum_eq.symm

/-- Grandi's series $1 - 1 + 1 - 1 + \cdots = \frac{1}{2}$ in the sense of Abel summation. -/
theorem grandi_abelSum : HasAbelSum (fun k : ℕ ↦ (-1 : ℝ) ^ k) (1 / 2 : ℝ) := by
  have h := seqExpNegL_abelSum_rightMaclaurin 1
  have hfun : (fun k : ℕ ↦ (-1 : ℝ) ^ k * seqXDivFactR (R := ℝ) k 1) =
      fun k : ℕ ↦ (-1 : ℝ) ^ k := by
    ext k
    rcases k with _ | k
    · simp
    · rw [seqXDivFactR_apply_pos (Nat.succ_pos k) 1]
      simp
  have hval : seqExpNegL (R := ℝ) 1 = 1 / 2 := by
    rw [seqExpNegL_apply]
    norm_num
  simpa [hfun, hval] using h

/-- Abel sum of the alternating natural numbers $1 - 2 + 3 - 4 + \cdots = \frac{1}{4}$. -/
theorem alternating_nat_abelSum :
    HasAbelSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * ((k : ℝ) + 1)) (1 / 4 : ℝ) := by
  have h := seqExpNegL_abelSum_rightMaclaurin 2
  have hfun : (fun k : ℕ ↦ (-1 : ℝ) ^ k * seqXDivFactR (R := ℝ) k 2) =
      fun k : ℕ ↦ (-1 : ℝ) ^ k * ((k : ℝ) + 1) := by
    ext k
    rcases k with _ | k
    · simp
    · rw [seqXDivFactR_apply_pos (Nat.succ_pos k) 2]
      have hidx : 2 + (k + 1) - 1 = 1 + (k + 1) := by omega
      rw [hidx, ← Nat.choose_symm_add, Nat.choose_one_right]
      push_cast
      ring
  have hval : seqExpNegL (R := ℝ) 2 = 1 / 4 := by
    rw [seqExpNegL_apply]
    norm_num
  rw [hfun, hval] at h
  exact h

/-- Counterexample at index $m = 2$ showing that using $\mathcal{I}_L^0$ and the stray factor
$\frac{1}{2^2}$ on the quadratic term yields a finite-support series summing (both ordinarily
and via Abel summation) to $-3/4 \neq 1/4 = \{a_n[e^{-x}]\}_L(2)$. -/
theorem prop_exponential3_neg_counterexample :
    let printedTerm : ℕ → ℝ := fun k ↦ match k with
      | 0 => seqOne (R := ℝ) 2
      | 1 => -(seqX (R := ℝ) 2)
      | 2 => (2 : ℝ)⁻¹ ^ 2 * leftIntegral (0 : ℝ) (seqX (R := ℝ)) 2
      | k + 3 => (-1 : ℝ) ^ (k + 3) * ((leftIntegral (0 : ℝ))^[k + 2] (seqX (R := ℝ)) 2)
    HasSum printedTerm (-3 / 4 : ℝ) ∧
    HasAbelSum printedTerm (-3 / 4 : ℝ) ∧
    ¬ HasSum printedTerm (seqExpNegL (R := ℝ) 2) ∧
    ¬ HasAbelSum printedTerm (seqExpNegL (R := ℝ) 2) := by
  intro printedTerm
  have h0 : printedTerm 0 = 1 := by simp [printedTerm, seqOne_apply]
  have h1 : printedTerm 1 = -2 := by simp [printedTerm, seqX_apply]
  have h2 : printedTerm 2 = 1 / 4 := by
    simp only [printedTerm, leftIntegral_apply, seqX_apply, add_zero]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  have hge3 : ∀ k, 3 ≤ k → printedTerm k = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hL : (leftIntegral (0 : ℝ))^[j + 2] (seqX (R := ℝ)) =
        seqXDivFactL (R := ℝ) (j + 3) := by
      rw [seqXDivFactL_add_two]
    change (-1 : ℝ) ^ (j + 3) * ((leftIntegral (0 : ℝ))^[j + 2] (seqX (R := ℝ)) 2) = 0
    rw [hL, seqXDivFactL_apply, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  have hsum : HasSum printedTerm (-3 / 4 : ℝ) := by
    have hval : ∑ k ∈ Finset.range 3, printedTerm k = -3 / 4 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2]
      norm_num
    rw [← hval]
    refine hasSum_of_support_subset fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    exact hge3 k hk
  have habel : HasAbelSum printedTerm (-3 / 4 : ℝ) := by
    rw [hasAbelSum_iff]
    have hr : ∀ r : ℝ, HasSum (fun k ↦ printedTerm k * r ^ k) (1 - 2 * r + (1 / 4) * r ^ 2) := by
      intro r
      have hsupp : ∀ k, k ∉ Finset.range 3 → printedTerm k * r ^ k = 0 := by
        intro k hk
        rw [Finset.mem_range, not_lt] at hk
        rw [hge3 k hk, zero_mul]
      have hfin : ∑ k ∈ Finset.range 3, printedTerm k * r ^ k =
          1 - 2 * r + (1 / 4) * r ^ 2 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2]
        ring
      rw [← hfin]
      exact hasSum_of_support_subset hsupp
    refine ⟨fun r _ ↦ (hr r).summable, ?_⟩
    have hcont : ContinuousAt (fun r : ℝ ↦ 1 - 2 * r + (1 / 4 : ℝ) * r ^ 2) 1 := by
      fun_prop
    have hlim : Filter.Tendsto (fun r : ℝ ↦ 1 - 2 * r + (1 / 4 : ℝ) * r ^ 2)
        (𝓝[<] (1 : ℝ)) (𝓝 (-3 / 4 : ℝ)) := by
      have hval : (1 - 2 * (1 : ℝ) + (1 / 4 : ℝ) * (1 : ℝ) ^ 2) = -3 / 4 := by norm_num
      rw [← hval]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' (Filter.Eventually.of_forall fun r ↦ ?_)
    exact (hr r).tsum_eq.symm
  have hne : (-3 / 4 : ℝ) ≠ seqExpNegL (R := ℝ) 2 := by
    rw [seqExpNegL_apply]
    norm_num
  refine ⟨hsum, habel, ?_, ?_⟩
  · intro hbad
    exact hne (hsum.unique hbad)
  · intro hbad
    rw [hasAbelSum_iff] at habel hbad
    exact hne (tendsto_nhds_unique habel.2 hbad.2)

/-- Natural sequence version $\{a_n[e^{-x}]\}^{\mathrm{nat}} = \{(1-1)^n\}$ of $e^{-x}$, equal to
`1` at `n = 0` and `0` for `n ≥ 1`. -/
def seqExpNegNat {R : Type*} [Zero R] [One R] (n : ℕ) : R :=
  if n = 0 then 1 else 0

/-- Definitional unfolding of `seqExpNegNat`. -/
lemma seqExpNegNat_def {R : Type*} [Zero R] [One R] :
    seqExpNegNat (R := R) = fun n : ℕ ↦ if n = 0 then (1 : R) else 0 := by
  rfl

/-- Evaluation of `seqExpNegNat` at index `n`. -/
@[simp]
lemma seqExpNegNat_apply {R : Type*} [Zero R] [One R] (n : ℕ) :
    seqExpNegNat (R := R) n = if n = 0 then 1 else 0 := by
  rfl

/-- Finite alternating binomial sum identity for $\{a_n[e^{-x}]\}^{\mathrm{nat}}$:
$\{a_n[e^{-x}]\}^{\mathrm{nat}}(m) = \sum_{k=0}^m (-1)^k \{a_n[x^k/k!]\}_L(m)$. -/
theorem seqExpNegNat_eq_sum_seqXDivFactL {R : Type*} [Ring R] (m : ℕ) :
    seqExpNegNat (R := R) m =
      ∑ k ∈ Finset.range (m + 1), (-1 : R) ^ k * seqXDivFactL (R := R) k m := by
  have hcomm : Commute (-1 : R) (1 : R) := Commute.one_right _
  have hpow := hcomm.add_pow m
  rw [neg_add_cancel] at hpow
  have hlhs : (0 : R) ^ m = seqExpNegNat (R := R) m := by
    cases m <;> simp [seqExpNegNat_apply]
  rw [hlhs] at hpow
  rw [hpow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, seqXDivFactL_apply]

/-- Maclaurin series for $\{a_n[e^{-x}]\}^{\mathrm{nat}}$:
$\{a_n[e^{-x}]\}^{\mathrm{nat}} = \sum_{k=0}^\infty (-1)^k \{a_n[x^k/k!]\}_L$. -/
theorem seqExpNegNat_hasSum_seqXDivFactL {R : Type*} [Ring R] [TopologicalSpace R] (m : ℕ) :
    HasSum (fun k : ℕ ↦ (-1 : R) ^ k * seqXDivFactL (R := R) k m)
      (seqExpNegNat (R := R) m) := by
  rw [seqExpNegNat_eq_sum_seqXDivFactL m]
  refine hasSum_of_support_subset fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [seqXDivFactL_apply, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, mul_zero]

end

end Papers.arxiv_2203_13676
