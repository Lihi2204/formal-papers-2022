module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Imai, "Differential and Integral
   Calculus of Sequence", arXiv:2203.13676 (v4), https://arxiv.org/abs/2203.13676. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13676.Defs
public import Papers.arxiv_2203_13676.Exponential
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import PaperLib.NumberTheory.Diophantine.KBonacci.Basic
public import PaperLib.NumberTheory.LehmerSequence.LucasBridge
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fibonacci, $(P, Q)$-Fibonacci, and $k$-bonacci Sequences (`Fibonacci`)

Sequence calculus identities, Maclaurin series representations, negafibonacci and Cassini
relations, $(P, Q)$-Fibonacci generalizations (Pell and Jacobsthal sequences), deformed integrals,
$k$-bonacci Maclaurin series, and convergence to $\{a_n[e^x]\}_R$, formalizing Section 8
(`Sec:fibonacci`, `main.tex:1735-1924`) of Yusuke Imai, *Differential and Integral Calculus of
Sequence* (`arXiv:2203.13676v4`).

## Main declarations

* `fib_values`, `fib_ratio_tendsto_goldenRatio`, `rightDiff_fib_succ`, `rightDiff_shift_one_fib`,
  `fib_maclaurin_eq_sum`, `fib_maclaurin`: Fibonacci bridge (`Nat.fib`), golden-ratio limit, right
  differences, and Maclaurin series (Sec. 8.1, `main.tex:1741-1767`).
* `negaFib`, `negaFib_values`, `negaFib_eq_intFib_neg`, `rightDiff_negaFib`,
  `fib_mul_negaFib_ne_seqOne`, `fib_mul_shift_two_negaFib_add`, `fib_negaFib_cassini_sample`:
  negafibonacci (`Int.fib (-n)`), differential equation, and Cassini identity (`1784-1797`).
* `pqFib`, `pqFib_values`, `pqFib_one_one_eq_fib`, `pqFib_natCast`, `pqFib_int_eq_lucasSeqInt`,
  `pqFib_maclaurin_term_eq`, `pqFib_maclaurin_eq_sum`, `pqFib_maclaurin`,
  `pqFib_maclaurin_insertZero`, `pqFib_maclaurin_counterexample`: $(P, Q)$-Fibonacci, Lucas
  bridge (`lucasSeqInt`), repaired Maclaurin series, and disproof of `1817` (Sec. 8.2).
* `pqFib_pell_eq`, `pell_values`, `pell_ratio_tendsto_silverRatio`, `pqFib_jacobsthal_eq`,
  `pqFib_jacobsthal_closed_form`, `jacobsthal_values`: Pell and Jacobsthal specializations
  (`main.tex:1834-1862`).
* `kBonacci_add_eq_sum`, `shift_kBonacci_eq_sum`, `deformedIntegral`,
  `deformedIntegral_eq_leftIntegral_sum`, `kBonacci_eq_sum_deformedIntegral`,
  `kBonacci_maclaurin`, `kBonacci_shift_tendsto_seqExpR`, `tribonacci_values`,
  `deformedIntegral_three_tribonacci_values`, `deformedIntegral_two_tribonacci_misprint_eq`,
  `deformedIntegral_two_tribonacci_misprint_ne`: deformed integral, $k$-bonacci Maclaurin series,
  Tribonacci example, and limit to `seqExpR` (Sec. 8.3, `main.tex:1874-1924`).

## Formalization Notes

* `main.tex:1813-1819` (`Prop.`) prints $\sum_{k=0}^\infty I_0^{k+1} Q^k [\{a_n[x^k/k!]\} \times
  \{P^n\}]$, omitting the $k$-shift on $\{a_n[x^k/k!]\}_L$ (or equivalently $I_0^k$ on $\{P^n\}$);
  at $P = 2, Q = 1, n = 3$, the printed series sums to $6 \neq 5 = F_3(2, 1)$
  (`pqFib_maclaurin_counterexample`). The repaired identity uses
  $I_0^{2k+1} (Q^k (\mathcal{S}_k \{a_n[x^k/k!]\}_L \times \{P^n\}))$ (`pqFib_maclaurin`).
* `main.tex:1911` and Figure `tribonacci` print $\tilde{\mathcal{I}}_2 I_0^3 \{a_n[1]\}$ instead
  of $\tilde{\mathcal{I}}_3 I_0^3 \{a_n[1]\}$ for $k = 3$; at index $5$, $\tilde{\mathcal{I}}_2
  I_0^3 \{a_n[1]\}(5) = 2 \neq 3$ (`deformedIntegral_two_tribonacci_misprint_ne`).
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

private lemma tendsto_ratio_sub_pow {α β : ℝ} (hα : 0 < α) (hβ : |β| < α) :
    Filter.Tendsto (fun n : ℕ ↦ (α ^ (n + 1) - β ^ (n + 1)) / (α ^ n - β ^ n))
      Filter.atTop (𝓝 α) := by
  have hr : |β / α| < 1 := by
    rw [abs_div, abs_of_pos hα]
    exact (div_lt_one hα).mpr hβ
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (β / α) ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_iff.mpr hr
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (α - β * (β / α) ^ n) / (1 - (β / α) ^ n))
      Filter.atTop (𝓝 α) := by
    have hnum : Filter.Tendsto (fun n ↦ α - β * (β / α) ^ n) Filter.atTop (𝓝 α) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow)
    have hden : Filter.Tendsto (fun n ↦ 1 - (β / α) ^ n) Filter.atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hpow
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ (α - β * (β / α) ^ n) / (1 - (β / α) ^ n))
        Filter.atTop (𝓝 (α / 1)) :=
      Filter.Tendsto.congr (fun _ ↦ rfl) (hnum.div hden one_ne_zero)
    simpa only [div_one] using hdiv
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  have hαn : α ^ n ≠ 0 := pow_ne_zero n hα.ne'
  have h1 : α ^ (n + 1) - β ^ (n + 1) = α ^ n * (α - β * (β / α) ^ n) := by
    rw [div_pow, pow_succ']; field_simp [hαn]; ring
  have h2 : α ^ n - β ^ n = α ^ n * (1 - (β / α) ^ n) := by
    rw [div_pow]; field_simp [hαn]
  rw [h1, h2, mul_div_mul_left _ _ hαn]

/-! ### Section 8.1: Fibonacci Sequence, Negafibonacci, and Cassini Identity -/

/-- First seven Fibonacci numbers `0, 1, 1, 2, 3, 5, 8`. -/
theorem fib_values :
    (List.ofFn fun i : Fin 7 ↦ Nat.fib i.1) = [0, 1, 1, 2, 3, 5, 8] := by
  decide

/-- Ratio limit $\lim_{n \to \infty} F_{n+1} / F_n = \phi$ (`Real.goldenRatio`). -/
theorem fib_ratio_tendsto_goldenRatio :
    Filter.Tendsto (fun n : ℕ ↦ (Nat.fib (n + 1) : ℝ) / (Nat.fib n : ℝ))
      Filter.atTop (𝓝 Real.goldenRatio) := by
  have hβ : |Real.goldenConj| < Real.goldenRatio := by
    rw [abs_of_neg Real.goldenConj_neg]
    linarith [Real.neg_one_lt_goldenConj, Real.one_lt_goldenRatio]
  refine (tendsto_ratio_sub_pow Real.goldenRatio_pos hβ).congr fun n ↦ ?_
  rw [Real.coe_fib_eq, Real.coe_fib_eq]
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  field_simp [h5]

/-- Right-differential recurrence $\mathcal{D}_R \{F_{n+1}\} = \{F_n\}$. -/
theorem rightDiff_fib_succ {R : Type*} [Ring R] :
    rightDiff (fun n : ℕ ↦ (Nat.fib (n + 1) : R)) = fun n : ℕ ↦ (Nat.fib n : R) := by
  ext n
  rw [rightDiff_apply, show n + 1 + 1 = n + 2 by omega, Nat.fib_add_two, Nat.cast_add,
    add_sub_cancel_right]

/-- Shifted right-differential recurrence $\mathcal{D}_R \mathcal{S}_1 \{F_n\} = \{F_n\}$. -/
theorem rightDiff_shift_one_fib {R : Type*} [Ring R] :
    rightDiff (shift 1 (fun n : ℕ ↦ (Nat.fib n : R))) = fun n : ℕ ↦ (Nat.fib n : R) := by
  simpa [shift_def] using rightDiff_fib_succ (R := R)

/-- Finite-sum form of the Fibonacci Maclaurin identity:
$F_m = \sum_{k=0}^{m-1} I_0^{k+1} \{a_n[x^k/k!]\}_L(m)$. -/
theorem fib_maclaurin_eq_sum {R : Type*} [Semiring R] (m : ℕ) :
    (Nat.fib m : R) =
      ∑ k ∈ Finset.range m, insertZero^[k + 1] (seqXDivFactL (R := R) k) m := by
  cases m with
  | zero => simp
  | succ n =>
    have hfib : Nat.fib (n + 1) = ∑ k ∈ Finset.range (n + 1), (n - k).choose k := by
      rw [Nat.fib_succ_eq_sum_choose, Finset.Nat.antidiagonal_eq_map', Finset.sum_map]; rfl
    rw [congrArg (Nat.cast (R := R)) hfib, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < n + 1 := Finset.mem_range.mp hk
    rw [insertZero_iterate_apply, ite_eq_right_iff.mpr fun h ↦ by omega, seqXDivFactL_apply,
      show n + 1 - (k + 1) = n - k by omega]

/-- Sequence version of the Maclaurin series for the Fibonacci sequence:
$\{F_m\} = \sum_{k=0}^\infty I_0^{k+1} \{a_n[x^k/k!]\}_L$. -/
theorem fib_maclaurin {R : Type*} [Semiring R] [TopologicalSpace R] (m : ℕ) :
    HasSum (fun k : ℕ ↦ insertZero^[k + 1] (seqXDivFactL (R := R) k) m) (Nat.fib m : R) := by
  rw [fib_maclaurin_eq_sum]
  refine hasSum_of_support_subset fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [insertZero_iterate_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : m < k + 1) h]

/-- Negafibonacci sequence $\{F_n^-\} = \{F_n \cdot (-1)^{n+1}\}$. -/
def negaFib (n : ℕ) : ℤ :=
  (Nat.fib n : ℤ) * (-1) ^ (n + 1)

/-- Function-valued definitional unfolding of `negaFib`. -/
lemma negaFib_def : negaFib = fun n : ℕ ↦ (Nat.fib n : ℤ) * (-1) ^ (n + 1) := by
  rfl

/-- Pointwise evaluation of `negaFib`. -/
@[simp]
lemma negaFib_apply (n : ℕ) : negaFib n = (Nat.fib n : ℤ) * (-1) ^ (n + 1) := by
  rfl

/-- First seven negafibonacci numbers `0, 1, -1, 2, -3, 5, -8`. -/
theorem negaFib_values :
    (List.ofFn fun i : Fin 7 ↦ negaFib i.1) = [0, 1, -1, 2, -3, 5, -8] := by
  decide

/-- Bridge to Mathlib's two-sided integer Fibonacci sequence: `negaFib n = Int.fib (-n)`. -/
theorem negaFib_eq_intFib_neg (n : ℕ) : negaFib n = Int.fib (-(n : ℤ)) := by
  rw [negaFib_apply, Int.fib_neg_natCast, mul_comm]

/-- Right-differential equation for negafibonacci numbers:
$\mathcal{D}_R \{F_n^-\} = -\mathcal{S}_2 \{F_n^-\}$. -/
theorem rightDiff_negaFib : rightDiff negaFib = -shift 2 negaFib := by
  ext n
  simp only [rightDiff_apply, Pi.neg_apply, shift_apply, negaFib_apply, Nat.fib_add_two]
  push_cast
  have h1 : (-1 : ℤ) ^ (n + 1 + 1) = -((-1 : ℤ) ^ (n + 1)) := by rw [pow_succ]; ring
  have h2 : (-1 : ℤ) ^ (n + 2 + 1) = (-1 : ℤ) ^ (n + 1) := by
    rw [show n + 2 + 1 = (n + 1) + 2 by omega, pow_add]; ring
  rw [h1, h2]
  ring

/-- Unlike $e^x \cdot e^{-x} = 1$, the pointwise product $\{F_n\} \times \{F_n^-\}$ is not
constant $1$. -/
theorem fib_mul_negaFib_ne_seqOne :
    (fun n : ℕ ↦ (Nat.fib n : ℤ)) * negaFib ≠ seqOne (R := ℤ) := by
  intro h
  have h0 := congrFun h 0
  simp [seqOne_apply] at h0

/-- Cassini's Fibonacci identity in sequence-calculus form:
$\{F_n\} \times \mathcal{S}_2 \{F_n^-\} + \mathcal{S}_1 \{F_n\} \times \mathcal{S}_1 \{F_n^-\} =
\{a_n[1]\}$. -/
theorem fib_mul_shift_two_negaFib_add :
    (fun n : ℕ ↦ (Nat.fib n : ℤ)) * shift 2 negaFib +
        shift 1 (fun n : ℕ ↦ (Nat.fib n : ℤ)) * shift 1 negaFib = seqOne (R := ℤ) := by
  ext n
  simp only [Pi.add_apply, Pi.mul_apply, shift_apply, negaFib_apply, seqOne_apply]
  have hstep : (-1 : ℤ) ^ n * ((Nat.fib (n + 1) : ℤ) ^ 2 -
      (Nat.fib n : ℤ) * (Nat.fib (n + 2) : ℤ)) = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hfib : (Nat.fib (n + 3) : ℤ) = (Nat.fib (n + 1) : ℤ) + (Nat.fib (n + 2) : ℤ) := by
        exact_mod_cast Nat.fib_add_two
      have h2 : (Nat.fib n : ℤ) = (Nat.fib (n + 2) : ℤ) - (Nat.fib (n + 1) : ℤ) := by
        have := Nat.fib_add_two (n := n); omega
      rw [pow_succ', show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega, hfib]
      rw [h2] at ih
      linear_combination ih
  have hp2 : (-1 : ℤ) ^ (n + 1 + 1) = (-1 : ℤ) ^ n := by
    rw [show n + 1 + 1 = n + 2 by omega, pow_add]; ring
  have hp3 : (-1 : ℤ) ^ (n + 2 + 1) = -((-1 : ℤ) ^ n) := by
    rw [show n + 2 + 1 = n + 3 by omega, pow_add]; ring
  rw [hp2, hp3]
  linear_combination hstep

/-- Concrete Cassini check at $n = 1$: $F_1 F_3^- + F_2 F_2^- = 1 \cdot 2 + 1 \cdot (-1) = 1$. -/
theorem fib_negaFib_cassini_sample :
    (Nat.fib 1 : ℤ) * negaFib 3 + (Nat.fib 2 : ℤ) * negaFib 2 = 1 := by
  decide

/-! ### Section 8.2: $(P, Q)$-Fibonacci Sequence, Pell, and Jacobsthal -/

/-- Generalized $(P, Q)$-Fibonacci sequence $\{F_n(P, Q)\}$ over a semiring `R`, defined by
$F_0(P, Q) = 0$, $F_1(P, Q) = 1$, and $F_{n+2}(P, Q) = P F_{n+1}(P, Q) + Q F_n(P, Q)$. -/
def pqFib {R : Type*} [Semiring R] (P Q : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => P * pqFib P Q (n + 1) + Q * pqFib P Q n

/-- Explicit recursive unfolding equation for `pqFib`. -/
lemma pqFib_def {R : Type*} [Semiring R] (P Q : R) (n : ℕ) :
    pqFib P Q n = match n with
      | 0 => 0
      | 1 => 1
      | m + 2 => P * pqFib P Q (m + 1) + Q * pqFib P Q m := by
  rcases n with _ | _ | _ <;> rfl

/-- Evaluation of `pqFib` at `0`. -/
@[simp] lemma pqFib_zero {R : Type*} [Semiring R] (P Q : R) : pqFib P Q 0 = 0 := by rfl

/-- Evaluation of `pqFib` at `1`. -/
@[simp] lemma pqFib_one {R : Type*} [Semiring R] (P Q : R) : pqFib P Q 1 = 1 := by rfl

/-- Two-step recurrence $F_{n+2}(P, Q) = P F_{n+1}(P, Q) + Q F_n(P, Q)$. -/
@[simp]
lemma pqFib_add_two {R : Type*} [Semiring R] (P Q : R) (n : ℕ) :
    pqFib P Q (n + 2) = P * pqFib P Q (n + 1) + Q * pqFib P Q n := by rfl

/-- First six symbolic values of `pqFib P Q`: $0, 1, P, P^2 + Q, P^3 + 2 P Q,
P^4 + 3 P^2 Q + Q^2$. -/
theorem pqFib_values {R : Type*} [CommSemiring R] (P Q : R) :
    (List.ofFn fun i : Fin 6 ↦ pqFib P Q i.1) =
      [0, 1, P, P ^ 2 + Q, P ^ 3 + 2 * P * Q, P ^ 4 + 3 * P ^ 2 * Q + Q ^ 2] := by
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, zero_add,
    List.cons.injEq, and_true]
  refine ⟨rfl, rfl, by simp, by simp [sq], by simp; ring, by simp; ring⟩

/-- Specialization $(P, Q) = (1, 1)$ recovers `Nat.fib`. -/
theorem pqFib_one_one_eq_fib {R : Type*} [Semiring R] (n : ℕ) :
    pqFib (1 : R) 1 n = (Nat.fib n : R) := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n ih0 ih1 =>
    rw [pqFib_add_two, one_mul, one_mul, ih0, ih1, Nat.fib_add_two, Nat.cast_add, add_comm]

/-- Natural-cast compatibility of `pqFib`. -/
theorem pqFib_natCast {R : Type*} [Semiring R] (P Q : ℕ) (n : ℕ) :
    pqFib (P : R) (Q : R) n = ((pqFib P Q n : ℕ) : R) := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n ih0 ih1 =>
    rw [pqFib_add_two, pqFib_add_two (R := ℕ), Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      ih0, ih1]

/-- Bridge to canonical integer Lucas sequence: `pqFib P Q n = lucasSeqInt P (-Q) n`. -/
theorem pqFib_int_eq_lucasSeqInt (P Q : ℤ) (n : ℕ) :
    pqFib P Q n = lucasSeqInt P (-Q) n := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n ih0 ih1 => rw [pqFib_add_two, lucasSeqInt_add_two, ih0, ih1]; ring

/-- Equivalence between the two repaired forms of the $(P, Q)$-Fibonacci Maclaurin term:
$I_0^{2k+1} (Q^k (\mathcal{S}_k \{a_n[x^k/k!]\}_L \times \{P^n\})) =
I_0^{k+1} (Q^k (\{a_n[x^k/k!]\}_L \times I_0^k \{P^n\}))$. -/
theorem pqFib_maclaurin_term_eq {R : Type*} [CommSemiring R] (P Q : R) (k : ℕ) :
    insertZero^[2 * k + 1] (Q ^ k • (shift k (seqXDivFactL (R := R) k) * fun m ↦ P ^ m)) =
      insertZero^[k + 1]
        (Q ^ k • (seqXDivFactL (R := R) k * insertZero^[k] (fun m ↦ P ^ m))) := by
  ext n
  simp only [insertZero_iterate_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, shift_apply,
    seqXDivFactL_apply]
  by_cases h : n < 2 * k + 1
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']
    split_ifs with h1 h2
    · rfl
    · simp only [mul_zero]
    · exfalso; omega
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h,
      ite_eq_right_iff.mpr fun h' ↦ absurd h' (by omega : ¬ n < k + 1),
      ite_eq_right_iff.mpr fun h' ↦ absurd h' (by omega : ¬ n - (k + 1) < k),
      show n - (2 * k + 1) + k = n - (k + 1) by omega,
      show n - (k + 1) - k = n - (2 * k + 1) by omega]

private lemma pqFib_maclaurin_term_add_two {R : Type*} [CommSemiring R] (P Q : R) (j n : ℕ) :
    insertZero^[2 * (j + 1) + 1]
        (Q ^ (j + 1) • (shift (j + 1) (seqXDivFactL (R := R) (j + 1)) * fun m ↦ P ^ m))
        (n + 2) =
      P * insertZero^[2 * (j + 1) + 1]
          (Q ^ (j + 1) • (shift (j + 1) (seqXDivFactL (R := R) (j + 1)) * fun m ↦ P ^ m))
          (n + 1) +
        Q * insertZero^[2 * j + 1]
          (Q ^ j • (shift j (seqXDivFactL (R := R) j) * fun m ↦ P ^ m)) n := by
  simp only [insertZero_iterate_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, shift_apply,
    seqXDivFactL_apply]
  by_cases hlt : n + 1 < 2 * (j + 1)
  · simp [show n + 2 < 2 * (j + 1) + 1 by omega, show n + 1 < 2 * (j + 1) + 1 by omega,
      show n < 2 * j + 1 by omega]
  · push Not at hlt
    rcases eq_or_lt_of_le hlt with heq | hgt
    · rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega)]
      rw [show n + 2 - (2 * (j + 1) + 1) + (j + 1) = j + 1 by omega,
        show n - (2 * j + 1) + j = j by omega,
        show n + 2 - (2 * (j + 1) + 1) = 0 by omega, show n - (2 * j + 1) = 0 by omega,
        Nat.choose_self, Nat.choose_self, pow_zero, pow_succ]
      ring
    · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega)]
      rw [show n + 2 - (2 * (j + 1) + 1) + (j + 1) =
          (n + 1 - (2 * (j + 1) + 1) + (j + 1)) + 1 by omega,
        Nat.choose_succ_succ', Nat.cast_add,
        show n - (2 * j + 1) + j = n + 1 - (2 * (j + 1) + 1) + (j + 1) by omega,
        show n + 2 - (2 * (j + 1) + 1) = (n + 1 - (2 * (j + 1) + 1)) + 1 by omega,
        show n - (2 * j + 1) = (n + 1 - (2 * (j + 1) + 1)) + 1 by omega,
        pow_succ Q j, pow_succ P]
      ring

/-- Finite-sum form of the repaired Maclaurin series for $(P, Q)$-Fibonacci numbers:
$F_n(P, Q) = \sum_{k=0}^{n-1} I_0^{2k+1} (Q^k (\mathcal{S}_k \{a_m[x^k/k!]\}_L \times
\{P^m\}))(n)$. -/
theorem pqFib_maclaurin_eq_sum {R : Type*} [CommSemiring R] (P Q : R) (n : ℕ) :
    pqFib P Q n =
      ∑ k ∈ Finset.range n,
        insertZero^[2 * k + 1]
          (Q ^ k • (shift k (seqXDivFactL (R := R) k) * fun m ↦ P ^ m)) n := by
  let term : ℕ → ℕ → R := fun k m ↦
    insertZero^[2 * k + 1] (Q ^ k • (shift k (seqXDivFactL (R := R) k) * fun r ↦ P ^ r)) m
  change pqFib P Q n = ∑ k ∈ Finset.range n, term k n
  have hterm_ge : ∀ m k, m ≤ k → term k m = 0 := fun m k hmk ↦ by
    simp only [term, insertZero_iterate_apply]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : m < 2 * k + 1) h
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [pqFib_one, Finset.range_one, Finset.sum_singleton]
    simp [term, insertZero_iterate_apply, seqXDivFactL_apply]
  | more n ih0 ih1 =>
    rw [pqFib_add_two, ih0, ih1]
    conv_rhs => rw [Finset.sum_range_succ']
    have h0 : term 0 (n + 2) = P * term 0 (n + 1) := by
      simp [term, insertZero_iterate_apply, seqXDivFactL_apply, pow_succ']
    have hsplit : ∑ k ∈ Finset.range (n + 1), term (k + 1) (n + 2) =
        P * (∑ k ∈ Finset.range (n + 1), term (k + 1) (n + 1)) +
          Q * (∑ k ∈ Finset.range (n + 1), term k n) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ pqFib_maclaurin_term_add_two P Q j n
    have htop1 : ∑ k ∈ Finset.range (n + 1), term (k + 1) (n + 1) + term 0 (n + 1) =
        ∑ k ∈ Finset.range (n + 1), term k (n + 1) := by
      rw [← Finset.sum_range_succ' (fun k ↦ term k (n + 1)) (n + 1), Finset.sum_range_succ,
        hterm_ge (n + 1) (n + 1) le_rfl, add_zero]
    have htop0 : ∑ k ∈ Finset.range (n + 1), term k n = ∑ k ∈ Finset.range n, term k n := by
      rw [Finset.sum_range_succ, hterm_ge n n le_rfl, add_zero]
    rw [h0, hsplit, htop0, ← htop1]
    ring

/-- Repaired Maclaurin series for the $(P, Q)$-Fibonacci sequence:
$\{F_n(P, Q)\} = \sum_{k=0}^\infty I_0^{2k+1} (Q^k (\mathcal{S}_k \{a_m[x^k/k!]\}_L \times
\{P^m\}))$. -/
theorem pqFib_maclaurin {R : Type*} [CommSemiring R] [TopologicalSpace R] (P Q : R) (n : ℕ) :
    HasSum
      (fun k : ℕ ↦
        insertZero^[2 * k + 1]
          (Q ^ k • (shift k (seqXDivFactL (R := R) k) * fun m ↦ P ^ m)) n)
      (pqFib P Q n) := by
  rw [pqFib_maclaurin_eq_sum]
  refine hasSum_of_support_subset fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [insertZero_iterate_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : n < 2 * k + 1) h]

/-- Equivalent Maclaurin series for $(P, Q)$-Fibonacci using $I_0^{k+1}$ and $I_0^k \{P^m\}$:
$\{F_n(P, Q)\} = \sum_{k=0}^\infty I_0^{k+1} (Q^k (\{a_m[x^k/k!]\}_L \times I_0^k \{P^m\}))$. -/
theorem pqFib_maclaurin_insertZero {R : Type*} [CommSemiring R] [TopologicalSpace R]
    (P Q : R) (n : ℕ) :
    HasSum
      (fun k : ℕ ↦
        insertZero^[k + 1]
          (Q ^ k • (seqXDivFactL (R := R) k * insertZero^[k] (fun m ↦ P ^ m))) n)
      (pqFib P Q n) :=
  (pqFib_maclaurin P Q n).congr_fun fun k ↦ (congrFun (pqFib_maclaurin_term_eq P Q k) n).symm

/-- Disproof of the formula printed at `main.tex:1817` ($\sum_{k=0}^\infty I_0^{k+1} Q^k
[\{a_n[x^k/k!]\} \times \{P^n\}]$): at $P = 2$, $Q = 1$, and $n = 3$, the printed series sums to
$6 \neq 5 = F_3(2, 1)$. -/
theorem pqFib_maclaurin_counterexample :
    let printedTerm : ℕ → ℝ := fun k ↦
      insertZero^[k + 1] ((1 : ℝ) ^ k • (seqXDivFactL (R := ℝ) k * fun m ↦ (2 : ℝ) ^ m)) 3
    HasSum printedTerm (6 : ℝ) ∧ ¬ HasSum printedTerm (pqFib (2 : ℝ) 1 3) := by
  intro printedTerm
  have hge3 : ∀ k, k ∉ Finset.range 3 → printedTerm k = 0 := fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    simp only [printedTerm, insertZero_iterate_apply]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 3 < k + 1) h
  have hsum : HasSum printedTerm (6 : ℝ) := by
    have hfin : ∑ k ∈ Finset.range 3, printedTerm k = 6 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [printedTerm, insertZero_iterate_apply, seqXDivFactL_apply]
      norm_num
    rw [← hfin]
    exact hasSum_of_support_subset hge3
  have hval : pqFib (2 : ℝ) 1 3 = 5 := by simp [pqFib_add_two]; norm_num
  refine ⟨hsum, fun hbad ↦ ?_⟩
  have heq := hsum.unique hbad
  rw [hval] at heq
  norm_num at heq

/-- Specialization $(P, Q) = (2, 1)$ recovers `Nat.pell`. -/
theorem pqFib_pell_eq (n : ℕ) : pqFib 2 1 n = Nat.pell n := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n ih0 ih1 => rw [pqFib_add_two, Nat.pell_add_two, one_mul, ih0, ih1]

/-- First seven Pell numbers `0, 1, 2, 5, 12, 29, 70`. -/
theorem pell_values :
    (List.ofFn fun i : Fin 7 ↦ Nat.pell i.1) = [0, 1, 2, 5, 12, 29, 70] := by
  decide

/-- Silver-ratio limit for Pell numbers:
$\lim_{n \to \infty} P_{n+1} / P_n = 1 + \sqrt{2}$. -/
theorem pell_ratio_tendsto_silverRatio :
    Filter.Tendsto (fun n : ℕ ↦ (Nat.pell (n + 1) : ℝ) / (Nat.pell n : ℝ))
      Filter.atTop (𝓝 (1 + Real.sqrt 2)) := by
  have hs2_lt : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hα : 0 < 1 + Real.sqrt 2 := by positivity
  have hβ : |1 - Real.sqrt 2| < 1 + Real.sqrt 2 := by rw [abs_of_neg (by linarith)]; linarith
  have hlucas : ∀ n : ℕ, (Nat.pell n : ℝ) = LinearRecurrence.lucasU (2 : ℝ) (-1) n := fun n ↦
    (Polynomial.eval_two_fibonacciPoly ℝ n).symm.trans
      (Polynomial.eval_fibonacciPoly_eq_lucasU 2 n)
  have hbinet : ∀ n : ℕ,
      2 * Real.sqrt 2 * (Nat.pell n : ℝ) = (1 + Real.sqrt 2) ^ n - (1 - Real.sqrt 2) ^ n := by
    intro n
    have h := LinearRecurrence.sub_mul_lucasU_eq_sub_pow (1 + Real.sqrt 2) (1 - Real.sqrt 2) n
    rw [show (1 + Real.sqrt 2) + (1 - Real.sqrt 2) = 2 by ring,
      show (1 + Real.sqrt 2) * (1 - Real.sqrt 2) = -1 by linarith [hs2_sq],
      show (1 + Real.sqrt 2) - (1 - Real.sqrt 2) = 2 * Real.sqrt 2 by ring, ← hlucas] at h
    exact h
  refine (tendsto_ratio_sub_pow hα hβ).congr fun n ↦ ?_
  rw [← hbinet (n + 1), ← hbinet n]
  have h2s2 : 2 * Real.sqrt 2 ≠ 0 := by positivity
  field_simp [h2s2]

/-- Specialization $(P, Q) = (1, 2)$ recovers `Nat.jacobsthal`. -/
theorem pqFib_jacobsthal_eq (n : ℕ) : pqFib 1 2 n = Nat.jacobsthal n := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n ih0 ih1 => rw [pqFib_add_two, Nat.jacobsthal_add_two, one_mul, ih0, ih1, add_comm]

/-- Closed-form identity for Jacobsthal numbers:
$3 F_n(1, 2) = 2^n - (-1)^n$. -/
theorem pqFib_jacobsthal_closed_form (n : ℕ) :
    3 * (pqFib 1 2 n : ℤ) = 2 ^ n - (-1 : ℤ) ^ n := by
  have h12 : (pqFib 1 2 n : ℤ) = ((pqFib (1 : ℕ) 2 n : ℕ) : ℤ) := by
    simpa using pqFib_natCast (R := ℤ) 1 2 n
  rw [h12, pqFib_jacobsthal_eq, Nat.three_mul_cast_jacobsthal_eq ℤ n]

/-- First seven Jacobsthal numbers `0, 1, 1, 3, 5, 11, 21`. -/
theorem jacobsthal_values :
    (List.ofFn fun i : Fin 7 ↦ pqFib (1 : ℕ) 2 i.1) = [0, 1, 1, 3, 5, 11, 21] := by
  decide

/-! ### Section 8.3: $k$-bonacci Sequence, Deformed Integral, and Limit to $\{2^n\}$ -/

open PaperLib

/-- Order-$k$ recurrence bridge in `Finset.range k` form (`main.tex:1877`):
$F_{n+k}^{(k)} = \sum_{l=0}^{k-1} F_{n+l}^{(k)}$ for $1 \le k$. -/
theorem kBonacci_add_eq_sum {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    Nat.kBonacci k (n + k) = ∑ l ∈ Finset.range k, Nat.kBonacci k (n + l) := by
  rw [Nat.kBonacci_add_eq_sum hk n, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]

/-- Sequence-level shift form of the $k$-bonacci recurrence:
$\mathcal{S}_k \{F_n^{(k)}\} = \sum_{l=0}^{k-1} \mathcal{S}_l \{F_n^{(k)}\}$ for $1 \le k$. -/
theorem shift_kBonacci_eq_sum {k : ℕ} (hk : 1 ≤ k) :
    shift k (Nat.kBonacci k) = ∑ l ∈ Finset.range k, shift l (Nat.kBonacci k) := by
  ext n
  simp only [shift_apply, Finset.sum_apply]
  exact kBonacci_add_eq_sum hk n

/-- Deformed integral $\tilde{\mathcal{I}}_k = \sum_{l=0}^{k-2} I_0^l \mathcal{I}_L^0$. -/
def deformedIntegral {R : Type*} [AddCommMonoid R] (k : ℕ) (a : ℕ → R) (n : ℕ) : R :=
  ∑ l ∈ Finset.range (k - 1), insertZero^[l] (leftIntegral (0 : R) a) n

/-- Function-valued definitional unfolding of `deformedIntegral`. -/
lemma deformedIntegral_def {R : Type*} [AddCommMonoid R] (k : ℕ) (a : ℕ → R) :
    deformedIntegral k a =
      fun n ↦ ∑ l ∈ Finset.range (k - 1), insertZero^[l] (leftIntegral (0 : R) a) n := by
  rfl

/-- Pointwise evaluation of `deformedIntegral`. -/
@[simp]
lemma deformedIntegral_apply {R : Type*} [AddCommMonoid R] (k : ℕ) (a : ℕ → R) (n : ℕ) :
    deformedIntegral k a n =
      ∑ l ∈ Finset.range (k - 1), insertZero^[l] (leftIntegral (0 : R) a) n := by
  rfl

/-- Operator-sum representation $\tilde{\mathcal{I}}_k a =
\sum_{l=0}^{k-2} I_0^l \mathcal{I}_L^0 a$. -/
theorem deformedIntegral_eq_sum {R : Type*} [AddCommMonoid R] (k : ℕ) (a : ℕ → R) :
    deformedIntegral k a =
      ∑ l ∈ Finset.range (k - 1), insertZero^[l] (leftIntegral (0 : R) a) := by
  ext n; simp

private lemma insertZero_iterate_leftIntegral_zero {R : Type*} [AddCommMonoid R]
    (l : ℕ) (a : ℕ → R) :
    insertZero^[l] (leftIntegral (0 : R) a) = leftIntegral (0 : R) (insertZero^[l] a) := by
  induction l generalizing a with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      insertZero_leftIntegral_zero]

/-- Commutation of `deformedIntegral` with `leftIntegral 0`:
$\tilde{\mathcal{I}}_k a = \mathcal{I}_L^0 \left( \sum_{l=0}^{k-2} I_0^l a \right)$. -/
theorem deformedIntegral_eq_leftIntegral_sum {R : Type*} [AddCommMonoid R] (k : ℕ) (a : ℕ → R) :
    deformedIntegral k a =
      leftIntegral (0 : R) (∑ l ∈ Finset.range (k - 1), insertZero^[l] a) := by
  have hsum : leftIntegral (0 : R) (∑ l ∈ Finset.range (k - 1), insertZero^[l] a) =
      ∑ l ∈ Finset.range (k - 1), leftIntegral (0 : R) (insertZero^[l] a) := by
    ext n; simp only [leftIntegral_apply, add_zero, Finset.sum_apply]; exact Finset.sum_comm
  rw [deformedIntegral_eq_sum, hsum]
  exact Finset.sum_congr rfl fun l _ ↦ insertZero_iterate_leftIntegral_zero l a

private lemma deformedIntegral_insertZero {R : Type*} [AddCommMonoid R] (k : ℕ) (a : ℕ → R) :
    deformedIntegral k (insertZero a) = insertZero (deformedIntegral k a) := by
  ext n
  simp only [deformedIntegral_apply, ← insertZero_leftIntegral_zero]
  have hcomm : ∀ l, insertZero^[l] (insertZero (leftIntegral (0 : R) a)) =
      insertZero (insertZero^[l] (leftIntegral (0 : R) a)) := fun l ↦
    (Function.iterate_succ_apply (insertZero (R := R)) l (leftIntegral (0 : R) a)).symm.trans
      (Function.iterate_succ_apply' (insertZero (R := R)) l (leftIntegral (0 : R) a))
  cases n with
  | zero =>
    simp only [insertZero_zero]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [hcomm l, insertZero_zero]
  | succ n =>
    simp only [insertZero_succ]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hcomm l, insertZero_succ]

private lemma deformedIntegral_iterate_insertZero {R : Type*} [AddCommMonoid R]
    (k l : ℕ) (a : ℕ → R) :
    (deformedIntegral k)^[l] (insertZero a) = insertZero ((deformedIntegral k)^[l] a) := by
  induction l generalizing a with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, deformedIntegral_insertZero,
      Function.iterate_succ_apply']

private lemma insertZero_iterate_cast {R : Type*} [Semiring R] (r : ℕ) (a : ℕ → ℕ) :
    insertZero^[r] (fun m ↦ (a m : R)) = fun m ↦ ((insertZero (R := ℕ))^[r] a m : R) := by
  ext m; simp only [insertZero_iterate_apply]; split_ifs <;> simp

private lemma deformedIntegral_cast {R : Type*} [Semiring R] (k : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    deformedIntegral (R := R) k (fun m ↦ (a m : R)) n =
      (deformedIntegral (R := ℕ) k a n : R) := by
  simp only [deformedIntegral_apply, Nat.cast_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hli : leftIntegral (0 : R) (fun m ↦ (a m : R)) =
      fun m ↦ (leftIntegral (R := ℕ) 0 a m : R) := by ext m; simp [leftIntegral_apply]
  rw [hli, insertZero_iterate_cast]

private lemma deformedIntegral_iterate_cast {R : Type*} [Semiring R] (k l : ℕ) (a : ℕ → ℕ) :
    (deformedIntegral (R := R) k)^[l] (fun m ↦ (a m : R)) =
      fun m ↦ ((deformedIntegral (R := ℕ) k)^[l] a m : R) := by
  induction l generalizing a with
  | zero => rfl
  | succ l ih =>
    ext m
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact deformedIntegral_cast k ((deformedIntegral (R := ℕ) k)^[l] a) m

private lemma deformedIntegral_iterate_vanish_of_lt {R : Type*} [AddCommMonoid R]
    (k l r : ℕ) {a : ℕ → R} (ha : ∀ n < r, a n = 0) :
    ∀ n < r + l, (deformedIntegral k)^[l] a n = 0 := by
  induction l generalizing r a with
  | zero => simpa using ha
  | succ l ih =>
    intro n hn
    rw [Function.iterate_succ_apply', deformedIntegral_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [insertZero_iterate_apply]
    split_ifs with hlt
    · rfl
    · rw [leftIntegral_apply, add_zero]
      exact Finset.sum_eq_zero fun i hi ↦
        ih r ha i (by have := Finset.mem_range.mp hi; omega)

private noncomputable def oneSeqSeries : PowerSeries ℤ :=
  PowerSeries.mk (fun _ ↦ (1 : ℤ))

private lemma one_sub_X_mul_oneSeqSeries :
    (1 - PowerSeries.X : PowerSeries ℤ) * oneSeqSeries = 1 := by
  ext n; cases n <;> simp [oneSeqSeries, sub_mul]

private lemma mk_insertZero (a : ℕ → ℤ) :
    PowerSeries.mk (insertZero a) = PowerSeries.X * PowerSeries.mk a := by
  ext n; cases n <;> simp

private lemma mk_insertZero_iterate (r : ℕ) (a : ℕ → ℤ) :
    PowerSeries.mk (insertZero^[r] a) = PowerSeries.X ^ r * PowerSeries.mk a := by
  induction r with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply', mk_insertZero, ih, pow_succ', mul_assoc]

private lemma mk_leftIntegral_zero (a : ℕ → ℤ) :
    PowerSeries.mk (leftIntegral (0 : ℤ) a) =
      PowerSeries.X * oneSeqSeries * PowerSeries.mk a := by
  have hmul : (1 - PowerSeries.X : PowerSeries ℤ) * PowerSeries.mk (leftIntegral (0 : ℤ) a) =
      PowerSeries.X * PowerSeries.mk a := by
    ext n
    cases n with
    | zero => simp [sub_mul]
    | succ n =>
      rw [sub_mul, map_sub, one_mul, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        leftIntegral_apply, leftIntegral_apply, add_zero, add_zero, Finset.sum_range_succ,
        add_sub_cancel_left]
  calc
    PowerSeries.mk (leftIntegral (0 : ℤ) a)
        = (oneSeqSeries * (1 - PowerSeries.X)) * PowerSeries.mk (leftIntegral (0 : ℤ) a) := by
          rw [mul_comm oneSeqSeries, one_sub_X_mul_oneSeqSeries, one_mul]
    _ = oneSeqSeries * (PowerSeries.X * PowerSeries.mk a) := by rw [mul_assoc, hmul]
    _ = PowerSeries.X * oneSeqSeries * PowerSeries.mk a := by ring

private lemma mk_deformedIntegral (k : ℕ) (a : ℕ → ℤ) :
    PowerSeries.mk (deformedIntegral k a) =
      (∑ j ∈ Finset.range (k - 1), PowerSeries.X ^ j) *
        PowerSeries.X * oneSeqSeries * PowerSeries.mk a := by
  have hsum : PowerSeries.mk (deformedIntegral k a) =
      ∑ j ∈ Finset.range (k - 1),
        PowerSeries.X ^ j * PowerSeries.mk (leftIntegral (0 : ℤ) a) := by
    ext n
    simp only [PowerSeries.coeff_mk, deformedIntegral_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← mk_insertZero_iterate, PowerSeries.coeff_mk]
  rw [hsum, ← Finset.sum_mul, mk_leftIntegral_zero]
  ring

private lemma mk_kBonacci_eq {k : ℕ} (hk : 2 ≤ k) :
    (1 - ∑ j ∈ Finset.Icc 1 k, (PowerSeries.X : PowerSeries ℤ) ^ j) *
        PowerSeries.mk (fun n : ℕ ↦ (Nat.kBonacci k n : ℤ)) =
      PowerSeries.X ^ (k - 1) := by
  set K : PowerSeries ℤ := PowerSeries.mk (fun n : ℕ ↦ (Nat.kBonacci k n : ℤ))
  ext m
  rw [sub_mul, one_mul, map_sub, Finset.sum_mul, map_sum, PowerSeries.coeff_mk]
  have hcoeff : ∀ j ∈ Finset.Icc 1 k, PowerSeries.coeff m (PowerSeries.X ^ j * K) =
      if j ≤ m then (Nat.kBonacci k (m - j) : ℤ) else 0 := fun j _ ↦ by
    rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  rw [Finset.sum_congr rfl hcoeff]
  have hX : PowerSeries.coeff m ((PowerSeries.X : PowerSeries ℤ) ^ (k - 1)) =
      if m = k - 1 then 1 else 0 := by
    rw [← mul_one ((PowerSeries.X : PowerSeries ℤ) ^ (k - 1)), PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_one]
    split_ifs <;> simp_all; omega
  rw [hX]
  rcases lt_trichotomy m (k - 1) with hm | rfl | hm
  · rw [ite_eq_right_iff.mpr (by omega), Nat.kBonacci_eq_zero_of_lt hm, Nat.cast_zero, zero_sub]
    have hs : ∑ j ∈ Finset.Icc 1 k, (if j ≤ m then (Nat.kBonacci k (m - j) : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        split_ifs with hjm <;> [rw [Nat.kBonacci_eq_zero_of_lt (by omega), Nat.cast_zero]; rfl]
    rw [hs, neg_zero]
  · rw [ite_eq_left_iff.mpr (by intro h; contradiction), Nat.kBonacci_sub_one (by omega),
      Nat.cast_one]
    have hs : ∑ j ∈ Finset.Icc 1 k,
        (if j ≤ k - 1 then (Nat.kBonacci k (k - 1 - j) : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        split_ifs with hjm <;> [rw [Nat.kBonacci_eq_zero_of_lt (by omega), Nat.cast_zero]; rfl]
    rw [hs, sub_zero]
  · have hkm : k ≤ m := by omega
    rw [ite_eq_right_iff.mpr (by omega)]
    have hsum : ∑ j ∈ Finset.Icc 1 k, (if j ≤ m then (Nat.kBonacci k (m - j) : ℤ) else 0) =
        ∑ l ∈ Finset.Ico (m - k) m, (Nat.kBonacci k l : ℤ) := by
      have hite : ∑ j ∈ Finset.Icc 1 k, (if j ≤ m then (Nat.kBonacci k (m - j) : ℤ) else 0) =
          ∑ j ∈ Finset.Icc 1 k, (Nat.kBonacci k (m - j) : ℤ) :=
        Finset.sum_congr rfl fun j hj ↦
          ite_eq_left_iff.mpr fun h ↦ absurd ((Finset.mem_Icc.mp hj).2.trans hkm) h
      rw [hite]
      refine Finset.sum_bij (fun j _ ↦ m - j)
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨by have := Finset.mem_Icc.mp hj; omega,
          by have := Finset.mem_Icc.mp hj; omega⟩)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
        (fun l hl ↦ ⟨m - l, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Ico.mp hl; omega,
          by have := Finset.mem_Ico.mp hl; omega⟩, by have := Finset.mem_Ico.mp hl; omega⟩)
        (fun _ _ ↦ rfl)
    have hrec := congrArg (Nat.cast (R := ℤ)) (Nat.kBonacci_eq_sum (by omega) hkm)
    rw [Nat.cast_sum] at hrec
    rw [hsum, ← hrec, sub_self]

private lemma coeff_eq_zero_of_one_sub_sum_X_pow_mul {k m : ℕ} {D : PowerSeries ℤ}
    (hD : ∀ i ≤ m, PowerSeries.coeff i
      ((1 - ∑ j ∈ Finset.Icc 1 k, (PowerSeries.X : PowerSeries ℤ) ^ j) * D) = 0) :
    ∀ i ≤ m, PowerSeries.coeff i D = 0 := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hiD := hD i hi
    rw [sub_mul, one_mul, map_sub, Finset.sum_mul, map_sum] at hiD
    have hsum0 : ∑ j ∈ Finset.Icc 1 k, PowerSeries.coeff i (PowerSeries.X ^ j * D) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [PowerSeries.coeff_X_pow_mul']
        split_ifs with hji <;> [exact ih (i - j) (by omega) (by omega); rfl]
    rw [hsum0, sub_zero] at hiD
    exact hiD

/-- Finite-sum form of the $k$-bonacci Maclaurin identity ($k \ge 2$):
$F_m^{(k)} = \sum_{l=0}^{m} (\tilde{\mathcal{I}}_k)^l I_0^{k-1+l} \{a_n[1]\}(m)$. -/
theorem kBonacci_eq_sum_deformedIntegral {R : Type*} [Semiring R] {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    (Nat.kBonacci k m : R) =
      ∑ l ∈ Finset.range (m + 1),
        (deformedIntegral (R := R) k)^[l] (insertZero^[k - 1 + l] (seqOne (R := R))) m := by
  suffices hZ : (Nat.kBonacci k m : ℤ) = ∑ l ∈ Finset.range (m + 1),
      (deformedIntegral (R := ℤ) k)^[l]
        ((insertZero (R := ℤ))^[k - 1 + l] (seqOne (R := ℤ))) m by
    have hnat : Nat.kBonacci k m = ∑ l ∈ Finset.range (m + 1),
        (deformedIntegral (R := ℕ) k)^[l]
          ((insertZero (R := ℕ))^[k - 1 + l] (seqOne (R := ℕ))) m := by
      apply Nat.cast_injective (R := ℤ)
      rw [hZ, Nat.cast_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hseqZ : seqOne (R := ℤ) = fun n : ℕ ↦ (seqOne (R := ℕ) n : ℤ) := by ext n; simp
      rw [hseqZ, insertZero_iterate_cast, deformedIntegral_iterate_cast]
    rw [congrArg (Nat.cast (R := R)) hnat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hseq : seqOne (R := R) = fun n : ℕ ↦ (seqOne (R := ℕ) n : R) := by ext n; simp
    rw [hseq, insertZero_iterate_cast, deformedIntegral_iterate_cast]
  let Q : PowerSeries ℤ := ∑ j ∈ Finset.range (k - 1), PowerSeries.X ^ j
  let U : PowerSeries ℤ := Q * PowerSeries.X ^ 2 * oneSeqSeries
  let termZ : ℕ → PowerSeries ℤ := fun l ↦
    PowerSeries.mk ((deformedIntegral (R := ℤ) k)^[l]
      ((insertZero (R := ℤ))^[k - 1 + l] (seqOne (R := ℤ))))
  have htermZ_eq : ∀ l : ℕ, termZ l = U ^ l * PowerSeries.X ^ (k - 1) * oneSeqSeries := by
    intro l
    induction l with
    | zero =>
      simp only [termZ, Function.iterate_zero_apply, add_zero, pow_zero, one_mul,
        mk_insertZero_iterate, seqOne_def]
      rfl
    | succ l ih =>
      simp only [termZ, Function.iterate_succ_apply',
        show k - 1 + (l + 1) = (k - 1 + l) + 1 by omega]
      rw [deformedIntegral_iterate_insertZero, mk_deformedIntegral, mk_insertZero]
      change Q * PowerSeries.X * oneSeqSeries * (PowerSeries.X * termZ l) = _
      rw [ih, pow_succ']; dsimp only [U]; ring
  have hchar : (1 - ∑ j ∈ Finset.Icc 1 k, (PowerSeries.X : PowerSeries ℤ) ^ j) =
      (1 - PowerSeries.X) * (1 - U) := by
    have hIco : Finset.Icc 2 k = Finset.Ico 2 (k + 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have hQ : PowerSeries.X ^ 2 * Q =
        ∑ j ∈ Finset.Icc 2 k, (PowerSeries.X : PowerSeries ℤ) ^ j := by
      dsimp only [Q]
      rw [hIco, Finset.sum_Ico_eq_sum_range, Finset.mul_sum, show k + 1 - 2 = k - 1 by omega]
      exact Finset.sum_congr rfl fun j _ ↦ (pow_add _ 2 j).symm
    have hIcc : ∑ j ∈ Finset.Icc 1 k, (PowerSeries.X : PowerSeries ℤ) ^ j =
        PowerSeries.X + ∑ j ∈ Finset.Icc 2 k, (PowerSeries.X : PowerSeries ℤ) ^ j := by
      have hs : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert (by simp), pow_one]
    have hmulU : (1 - PowerSeries.X : PowerSeries ℤ) * U = Q * PowerSeries.X ^ 2 := by
      dsimp only [U]
      rw [show (1 - PowerSeries.X) * (Q * PowerSeries.X ^ 2 * oneSeqSeries) =
          Q * PowerSeries.X ^ 2 * ((1 - PowerSeries.X) * oneSeqSeries) by ring,
        one_sub_X_mul_oneSeqSeries, mul_one]
    rw [mul_sub, mul_one, hmulU, hIcc, ← hQ]; ring
  let K : PowerSeries ℤ := PowerSeries.mk (fun n : ℕ ↦ (Nat.kBonacci k n : ℤ))
  let S : PowerSeries ℤ := ∑ l ∈ Finset.range (m + 1), termZ l
  have hS_eq : S =
      (∑ l ∈ Finset.range (m + 1), U ^ l) * PowerSeries.X ^ (k - 1) * oneSeqSeries := by
    simp only [S, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ htermZ_eq l
  have hprod : (1 - ∑ j ∈ Finset.Icc 1 k, (PowerSeries.X : PowerSeries ℤ) ^ j) * (K - S) =
      U ^ (m + 1) * PowerSeries.X ^ (k - 1) := by
    have hKS : (1 - ∑ j ∈ Finset.Icc 1 k, (PowerSeries.X : PowerSeries ℤ) ^ j) * S =
        (1 - U ^ (m + 1)) * PowerSeries.X ^ (k - 1) := by
      rw [hS_eq, hchar, show (1 - PowerSeries.X) * (1 - U) *
          ((∑ l ∈ Finset.range (m + 1), U ^ l) * PowerSeries.X ^ (k - 1) * oneSeqSeries) =
          ((∑ l ∈ Finset.range (m + 1), U ^ l) * (1 - U)) * PowerSeries.X ^ (k - 1) *
            ((1 - PowerSeries.X) * oneSeqSeries) by ring,
        geom_sum_mul_neg, one_sub_X_mul_oneSeqSeries, mul_one]
    rw [mul_sub, mk_kBonacci_eq hk, hKS]; ring
  have hU_pow : U ^ (m + 1) * PowerSeries.X ^ (k - 1) =
      PowerSeries.X ^ (2 * (m + 1) + (k - 1)) * (Q * oneSeqSeries) ^ (m + 1) := by
    have hU : U = PowerSeries.X ^ 2 * (Q * oneSeqSeries) := by dsimp [U]; ring
    rw [hU, mul_pow, ← pow_mul, pow_add]; ring
  have hD : ∀ i ≤ m, PowerSeries.coeff i
      ((1 - ∑ j ∈ Finset.Icc 1 k, (PowerSeries.X : PowerSeries ℤ) ^ j) * (K - S)) = 0 := by
    intro i hi; rw [hprod, hU_pow, PowerSeries.coeff_X_pow_mul']
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hzero := coeff_eq_zero_of_one_sub_sum_X_pow_mul hD m le_rfl
  rw [map_sub, sub_eq_zero] at hzero
  simpa [K, S, termZ] using hzero

/-- Sequence version of the Maclaurin series for the $k$-bonacci sequence ($k \ge 2$):
$\{F_m^{(k)}\} = \sum_{l=0}^\infty (\tilde{\mathcal{I}}_k)^l I_0^{k-1+l} \{a_n[1]\}$. -/
theorem kBonacci_maclaurin {R : Type*} [Semiring R] [TopologicalSpace R]
    {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    HasSum
      (fun l : ℕ ↦
        (deformedIntegral (R := R) k)^[l] (insertZero^[k - 1 + l] (seqOne (R := R))) m)
      (Nat.kBonacci k m : R) := by
  rw [kBonacci_eq_sum_deformedIntegral hk m]
  refine hasSum_of_support_subset fun l hl ↦ ?_
  rw [Finset.mem_range, not_lt] at hl
  have h0 : ∀ n < k - 1 + l, insertZero^[k - 1 + l] (seqOne (R := R)) n = 0 := fun n hn ↦ by
    rw [insertZero_iterate_apply, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
  exact deformedIntegral_iterate_vanish_of_lt k l (k - 1 + l) h0 m (by omega)

/-- Limit of the shifted $k$-bonacci sequence (`main.tex:1904`):
$\lim_{k \to \infty} \mathcal{S}_k \{F_n^{(k)}\} = \{a_n[e^x]\}_R$. -/
theorem kBonacci_shift_tendsto_seqExpR (n : ℕ) :
    Filter.Tendsto (fun k : ℕ ↦ shift k (fun m ↦ (Nat.kBonacci k m : ℝ)) n)
      Filter.atTop (𝓝 (seqExpR (R := ℝ) n)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max 2 (n + 1))] with k hk
  have hk2 : 2 ≤ k := (le_max_left 2 (n + 1)).trans hk
  have hnk : n < k := Nat.lt_of_succ_le ((le_max_right 2 (n + 1)).trans hk)
  rw [shift_apply, Nat.add_comm n k, Nat.kBonacci_add_eq_two_pow hk2 hnk, seqExpR_apply]
  norm_cast

/-- First seven Tribonacci numbers `0, 0, 1, 1, 2, 4, 7`. -/
theorem tribonacci_values :
    (List.ofFn fun i : Fin 7 ↦ Nat.tribonacci i.1) = [0, 0, 1, 1, 2, 4, 7] := by
  decide

/-- Tribonacci example (`main.tex:1911` and Fig. `tribonacci`, repaired to $k = 3$):
$I_0^3 \{1\} + I_0^4 \{1\} = 0, 0, 0, 1, 2, 2, 2, \dots$ and
$\tilde{\mathcal{I}}_3 I_0^3 \{a_n[1]\} = 0, 0, 0, 0, 1, 3, 5, 7, \dots$. -/
theorem deformedIntegral_three_tribonacci_values :
    (List.ofFn fun i : Fin 7 ↦
      (∑ l ∈ Finset.range (3 - 1), insertZero^[l] (insertZero^[3] (seqOne (R := ℕ)))) i.1) =
      [0, 0, 0, 1, 2, 2, 2] ∧
    (List.ofFn fun i : Fin 8 ↦
      deformedIntegral (R := ℕ) 3 (insertZero^[3] (seqOne (R := ℕ))) i.1) =
      [0, 0, 0, 0, 1, 3, 5, 7] := by
  simp only [deformedIntegral_apply, Finset.sum_apply, insertZero_iterate_apply,
    leftIntegral_apply, seqOne_apply, add_zero, Finset.sum_range_succ]
  decide

/-- Concrete evaluation of the misprinted $\tilde{\mathcal{I}}_2 I_0^3 \{a_n[1]\}$ from
`main.tex:1911` at index $5$. -/
theorem deformedIntegral_two_tribonacci_misprint_eq :
    deformedIntegral (R := ℕ) 2 (insertZero^[3] (seqOne (R := ℕ))) 5 = 2 := by
  simp only [deformedIntegral_apply, insertZero_iterate_apply, leftIntegral_apply,
    seqOne_apply, add_zero]
  decide

/-- Disproof of the subscript misprint $\tilde{\mathcal{I}}_2 I_0^3 \{a_n[1]\}$ in `main.tex:1911`
and Figure `tribonacci` at index $5$ ($2 \neq 3$). -/
theorem deformedIntegral_two_tribonacci_misprint_ne :
    deformedIntegral (R := ℕ) 2 (insertZero^[3] (seqOne (R := ℕ))) 5 ≠ 3 := by
  rw [deformedIntegral_two_tribonacci_misprint_eq]
  decide

end

end Papers.arxiv_2203_13676
