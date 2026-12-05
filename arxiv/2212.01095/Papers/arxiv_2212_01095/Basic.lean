module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henri Cohen, "Elementary Continued
   Fractions for Linear Combinations of Zeta and L Values", arXiv:2212.01095,
   https://arxiv.org/abs/2212.01095v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.HurwitzDirichlet
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Basic

import PaperLib.NumberTheory.LSeries.DirichletEta.Basic
import PaperLib.NumberTheory.LSeries.DirichletEta.Series
import PaperLib.NumberTheory.LSeries.DirichletOrdered
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.Determinant
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.ComputeDegree
import Mathlib.Topology.Algebra.Polynomial

/-!
# Continued-Fraction Foundations, Special Zeta/$L$-Constants, and Rational Periods

Foundational continued-fraction constructors, continuant and determinant identities, special zeta
and Dirichlet $L$-constants, rational period definitions, and Section 1 continued fractions for
Henri Cohen, *Elementary Continued Fractions for Linear Combinations of Zeta and $L$ Values*
(`arXiv:2212.01095v1`), formalized under standard Lean axioms.

## Main declarations

- `cohenCF`, `seqCF`, `polyCF`, `polyCF2`, `ConvergesTo`, `HasBidegreeAtMost`: generalized
  continued-fraction constructors on `GenContFract`, continuant recurrences, determinant and
  consecutive-convergent formulas, head-shift lemmas, and polynomial bidegree bounds.
- `cohenZeta`, `cohenZetaStar`, `oddCharModFour`, `catalanConstant`, `g3Constant`: real zeta,
  alternating zeta, and conductor-$3$/$4$ Dirichlet $L$-values with series representations.
- `eulerSeriesCF`, `equivTransformCF`: Euler's series continued fraction, continuant scaling
  transformations, and the introductory CFs for $\zeta(2)$, $\zeta(k)$, and $\zeta(2) + \zeta(3)$.
- `IsRationalPeriod`, `IsRationalPeriodLe`, `rationalPeriodSpan`, `isRationalPeriodLe_of_series`:
  rational periods of degree $k$ and $\le k$, degree proofs for $\log 2$, $\pi$, $\zeta(k)$, $G$,
  and $G_3$, and prototypical bidegree $(k, 2k)$ continued fractions.

## Source correspondence

- `main.tex` lines 136–178 (Section 1.1, Lemmas 1.1–1.2, and examples): `cohenCF`, `seqCF`,
  `polyCF`, `polyCF2`, `ConvergesTo`, `eulerSeriesCF`, `equivTransformCF`,
  `convergesTo_intro_zeta_two`, `convergesTo_trivial_cohenZeta`,
  `convergesTo_zeta_two_add_zeta_three_seqCF`, `convergesTo_zeta_two_add_zeta_three_polyCF`.
- `main.tex` lines 185–210 (Definition 1.3 and bidegree $(k, 2k)$ prototypes): `IsRationalPeriod`,
  `IsRationalPeriodLe`, `rationalPeriodSpan`, `HasBidegreeAtMost`, `isRationalPeriod_one_log_two`,
  `isRationalPeriod_one_pi`, `isRationalPeriod_cohenZeta`, `isRationalPeriod_two_catalanConstant`,
  `isRationalPeriod_two_g3Constant`, `hasBidegreeAtMost_prototypical_pos`,
  `hasBidegreeAtMost_prototypical_alt`, `convergesTo_prototypical_polyCF2_pos`,
  `convergesTo_prototypical_polyCF2_alt`, `convergesTo_prototypical_pos`,
  `convergesTo_prototypical_alt`.
- `main.tex` lines 333–334, 383, 560–565: `cohenZeta`, `cohenZetaStar`, `oddCharModFour`,
  `catalanConstant`, `g3Constant`, `polyCF2`.

## Formalization Notes

- On `main.tex` lines 207–210, applying `[[0, P(n) + P(n - 1)], [1, -P(n)^2]]` literally sets
  $a(1) = P(1) + P(0)$ instead of Euler's convention $f(1) + z f(0) = P(1)$ (`f(0) = 0`), changing
  the limit from $S = \sum_{n \ge 1} 1 / P(n)$ to $S / (1 + P(0) S)$ when $P(0) S \neq 0$
  (`prototypical_polyCF_ne_tsum_example` at $P(x) = x^2 + 1$). Using `polyCF2` with $a(1) = P(1)$
  (`convergesTo_prototypical_polyCF2_pos`) or requiring $P(0) = 0$
  (`convergesTo_prototypical_pos_of_eval_zero`) yields $S$.
-/

public section

open Filter Finset Polynomial
open scoped Topology

namespace Papers.arxiv_2212_01095

/-! ### 1. Cohen Continued-Fraction Constructors, Continuants, Determinant & Bidegree -/

/-- Generalized continued fraction $a(0) + b(0)/(a(1) + b(1)/(a(2) + \cdots))$. -/
def cohenCF {K : Type*} (a b : ℕ → K) : GenContFract K :=
  ⟨a 0, ⟨fun k ↦ some ⟨b k, a (k + 1)⟩, fun h ↦ nomatch h⟩⟩

/-- Definitional unfolding of `cohenCF`. -/
theorem cohenCF_def {K : Type*} (a b : ℕ → K) :
    cohenCF a b = ⟨a 0, ⟨fun k ↦ some ⟨b k, a (k + 1)⟩, fun h ↦ nomatch h⟩⟩ := by rfl

/-- Generalized continued fraction with initial entries `(a₀, b₀)` and tails `(A n, B n)`. -/
def seqCF {K : Type*} (a₀ : K) (A : ℕ → K) (b₀ : K) (B : ℕ → K) : GenContFract K :=
  cohenCF (fun n ↦ if n = 0 then a₀ else A n) (fun n ↦ if n = 0 then b₀ else B n)

/-- Definitional unfolding of `seqCF`. -/
theorem seqCF_def {K : Type*} (a₀ : K) (A : ℕ → K) (b₀ : K) (B : ℕ → K) :
    seqCF a₀ A b₀ B =
      cohenCF (fun n ↦ if n = 0 then a₀ else A n) (fun n ↦ if n = 0 then b₀ else B n) := by rfl

/-- Polynomial continued fraction $[[a_0, A(n)], [b_0, B(n)]]$. -/
def polyCF {K : Type*} [Semiring K] (a₀ : K) (A : Polynomial K) (b₀ : K) (B : Polynomial K) :
    GenContFract K :=
  seqCF a₀ (fun n ↦ A.eval (n : K)) b₀ (fun n ↦ B.eval (n : K))

/-- Definitional unfolding of `polyCF`. -/
theorem polyCF_def {K : Type*} [Semiring K] (a₀ : K) (A : Polynomial K) (b₀ : K)
    (B : Polynomial K) :
    polyCF a₀ A b₀ B = seqCF a₀ (fun n ↦ A.eval (n : K)) b₀ (fun n ↦ B.eval (n : K)) := by rfl

/-- Polynomial continued fraction $[[a_0, a_1, A(n)], [b_0, B(n)]]$ with explicit $a(0), a(1)$. -/
def polyCF2 {K : Type*} [Semiring K] (a₀ a₁ : K) (A : Polynomial K) (b₀ : K)
    (B : Polynomial K) : GenContFract K :=
  cohenCF (fun n ↦ if n = 0 then a₀ else if n = 1 then a₁ else A.eval (n : K))
    (fun n ↦ if n = 0 then b₀ else B.eval (n : K))

/-- Definitional unfolding of `polyCF2`. -/
theorem polyCF2_def {K : Type*} [Semiring K] (a₀ a₁ : K) (A : Polynomial K) (b₀ : K)
    (B : Polynomial K) :
    polyCF2 a₀ a₁ A b₀ B =
      cohenCF (fun n ↦ if n = 0 then a₀ else if n = 1 then a₁ else A.eval (n : K))
        (fun n ↦ if n = 0 then b₀ else B.eval (n : K)) := by rfl

section Accessors
variable {K : Type*} (a b : ℕ → K) (a₀ : K) (fA : ℕ → K) (b₀ : K) (fB : ℕ → K) (k : ℕ)
/-- Head term of `cohenCF a b`. -/
@[simp, grind =] theorem cohenCF_h : (cohenCF a b).h = a 0 := by rfl
/-- The $k$-th numerator-denominator pair of `cohenCF a b` is `(b k, a (k + 1))`. -/
@[simp, grind =] theorem cohenCF_s_get? : (cohenCF a b).s.get? k = some ⟨b k, a (k + 1)⟩ := by rfl
/-- `cohenCF a b` never terminates at any index. -/
@[simp] theorem not_terminatedAt_cohenCF : ¬ (cohenCF a b).TerminatedAt k := by
  rw [GenContFract.terminatedAt_iff_s_none, cohenCF_s_get?]; exact Option.some_ne_none _
/-- The $k$-th partial numerator of `cohenCF a b` is `b k`. -/
@[simp, grind =] theorem cohenCF_partNums_get? : (cohenCF a b).partNums.get? k = some (b k) :=
  GenContFract.partNum_eq_s_a (cohenCF_s_get? a b k)
/-- The $k$-th partial denominator of `cohenCF a b` is `a (k + 1)`. -/
@[simp, grind =] theorem cohenCF_partDens_get? : (cohenCF a b).partDens.get? k = some (a (k + 1)) :=
  GenContFract.partDen_eq_s_b (cohenCF_s_get? a b k)
/-- Pointwise congruence for `cohenCF`. -/
theorem cohenCF_congr {a₁ a₂ b₁ b₂ : ℕ → K} (ha : ∀ n, a₁ n = a₂ n) (hb : ∀ n, b₁ n = b₂ n) :
    cohenCF a₁ b₁ = cohenCF a₂ b₂ := by rw [funext ha, funext hb]
/-- Head term of `seqCF`. -/
@[simp, grind =] theorem seqCF_h : (seqCF a₀ fA b₀ fB).h = a₀ := by rfl
/-- Zeroth pair of `seqCF`. -/
@[simp, grind =] theorem seqCF_s_get?_zero : (seqCF a₀ fA b₀ fB).s.get? 0 = some ⟨b₀, fA 1⟩ := by
  rfl
/-- Successor pair of `seqCF`. -/
@[simp, grind =] theorem seqCF_s_get?_succ :
    (seqCF a₀ fA b₀ fB).s.get? (k + 1) = some ⟨fB (k + 1), fA (k + 2)⟩ := by rfl
end Accessors

section SemiringAccessors
variable {K : Type*} [Semiring K] (a₀ a₁ : K) (A : Polynomial K) (b₀ : K) (B : Polynomial K) (k : ℕ)
/-- Head term of `polyCF`. -/
@[simp, grind =] theorem polyCF_h : (polyCF a₀ A b₀ B).h = a₀ := by rfl
/-- Zeroth pair of `polyCF`. -/
@[simp, grind =] theorem polyCF_s_get?_zero : (polyCF a₀ A b₀ B).s.get? 0 = some ⟨b₀, A.eval 1⟩ :=
  by simp [polyCF]
/-- Successor pair of `polyCF`. -/
@[simp, grind =] theorem polyCF_s_get?_succ :
    (polyCF a₀ A b₀ B).s.get? (k + 1) =
      some ⟨B.eval ((k + 1 : ℕ) : K), A.eval ((k + 2 : ℕ) : K)⟩ := by rfl
/-- Head term of `polyCF2`. -/
@[simp, grind =] theorem polyCF2_h : (polyCF2 a₀ a₁ A b₀ B).h = a₀ := by rfl
/-- Zeroth pair of `polyCF2`. -/
@[simp, grind =] theorem polyCF2_s_get?_zero : (polyCF2 a₀ a₁ A b₀ B).s.get? 0 = some ⟨b₀, a₁⟩ := by
  rfl
/-- Pairs of `polyCF2` at indices $k + 1 \ge 1$. -/
@[simp, grind =] theorem polyCF2_s_get?_succ :
    (polyCF2 a₀ a₁ A b₀ B).s.get? (k + 1) =
      some ⟨B.eval ((k + 1 : ℕ) : K), A.eval ((k + 2 : ℕ) : K)⟩ := by rfl
end SemiringAccessors

section DivisionRing
variable {K : Type*} [DivisionRing K] (a b : ℕ → K) (a₀ a₁ : K) (fA : ℕ → K) (A : Polynomial K)
  (b₀ : K) (fB : ℕ → K) (B : Polynomial K) (n : ℕ)
/-- Zeroth numerator of `cohenCF a b`. -/
@[grind =] theorem cohenCF_nums_zero : (cohenCF a b).nums 0 = a 0 := by rfl
/-- Zeroth denominator of `cohenCF a b`. -/
@[grind =] theorem cohenCF_dens_zero : (cohenCF a b).dens 0 = 1 := by rfl
/-- First numerator of `cohenCF a b`. -/
@[simp, grind =] theorem cohenCF_nums_one : (cohenCF a b).nums 1 = a 1 * a 0 + b 0 :=
  GenContFract.first_num_eq (cohenCF_s_get? a b 0)
/-- First denominator of `cohenCF a b`. -/
@[simp, grind =] theorem cohenCF_dens_one : (cohenCF a b).dens 1 = a 1 :=
  GenContFract.first_den_eq (cohenCF_s_get? a b 0)
/-- Two-term numerator recurrence for `cohenCF a b`. -/
@[simp, grind =] theorem cohenCF_nums_add_two :
    (cohenCF a b).nums (n + 2) =
      a (n + 2) * (cohenCF a b).nums (n + 1) + b (n + 1) * (cohenCF a b).nums n :=
  GenContFract.nums_recurrence (cohenCF_s_get? a b (n + 1)) rfl rfl
/-- Two-term denominator recurrence for `cohenCF a b`. -/
@[simp, grind =] theorem cohenCF_dens_add_two :
    (cohenCF a b).dens (n + 2) =
      a (n + 2) * (cohenCF a b).dens (n + 1) + b (n + 1) * (cohenCF a b).dens n :=
  GenContFract.dens_recurrence (cohenCF_s_get? a b (n + 1)) rfl rfl
/-- Ratio formula for the $n$-th convergent of `cohenCF a b`. -/
theorem cohenCF_convs : (cohenCF a b).convs n = (cohenCF a b).nums n / (cohenCF a b).dens n := by
  rfl
/-- Zeroth convergent of `cohenCF a b`. -/
@[grind =] theorem cohenCF_convs_zero : (cohenCF a b).convs 0 = a 0 := by simp
/-- First convergent of `cohenCF a b`. -/
@[simp, grind =] theorem cohenCF_convs_one : (cohenCF a b).convs 1 = (a 1 * a 0 + b 0) / a 1 := by
  rw [cohenCF_convs, cohenCF_nums_one, cohenCF_dens_one]
/-- Telescoping partial-sum representation of the $N$-th convergent of `cohenCF a b`. -/
theorem cohenCF_convs_eq_add_sum_range (N : ℕ) :
    (cohenCF a b).convs N =
      a 0 + ∑ m ∈ Finset.range N, ((cohenCF a b).convs (m + 1) - (cohenCF a b).convs m) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih, add_sub_cancel]
/-- First numerator of `seqCF`. -/
@[simp, grind =] theorem seqCF_nums_one : (seqCF a₀ fA b₀ fB).nums 1 = fA 1 * a₀ + b₀ := by
  simp [seqCF]
/-- First denominator of `seqCF`. -/
@[simp, grind =] theorem seqCF_dens_one : (seqCF a₀ fA b₀ fB).dens 1 = fA 1 := by simp [seqCF]
/-- Two-term numerator recurrence for `seqCF`. -/
@[simp, grind =] theorem seqCF_nums_add_two :
    (seqCF a₀ fA b₀ fB).nums (n + 2) =
      fA (n + 2) * (seqCF a₀ fA b₀ fB).nums (n + 1) + fB (n + 1) * (seqCF a₀ fA b₀ fB).nums n := by
  simp [seqCF]
/-- Two-term denominator recurrence for `seqCF`. -/
@[simp, grind =] theorem seqCF_dens_add_two :
    (seqCF a₀ fA b₀ fB).dens (n + 2) =
      fA (n + 2) * (seqCF a₀ fA b₀ fB).dens (n + 1) + fB (n + 1) * (seqCF a₀ fA b₀ fB).dens n := by
  simp [seqCF]
/-- First numerator of `polyCF`. -/
@[simp, grind =] theorem polyCF_nums_one : (polyCF a₀ A b₀ B).nums 1 = A.eval 1 * a₀ + b₀ := by
  simp [polyCF]
/-- First denominator of `polyCF`. -/
@[simp, grind =] theorem polyCF_dens_one : (polyCF a₀ A b₀ B).dens 1 = A.eval 1 := by simp [polyCF]
/-- Two-term numerator recurrence for `polyCF`. -/
@[simp, grind =] theorem polyCF_nums_add_two :
    (polyCF a₀ A b₀ B).nums (n + 2) =
      A.eval ((n + 2 : ℕ) : K) * (polyCF a₀ A b₀ B).nums (n + 1) +
        B.eval ((n + 1 : ℕ) : K) * (polyCF a₀ A b₀ B).nums n := by simp [polyCF]
/-- Two-term denominator recurrence for `polyCF`. -/
@[simp, grind =] theorem polyCF_dens_add_two :
    (polyCF a₀ A b₀ B).dens (n + 2) =
      A.eval ((n + 2 : ℕ) : K) * (polyCF a₀ A b₀ B).dens (n + 1) +
        B.eval ((n + 1 : ℕ) : K) * (polyCF a₀ A b₀ B).dens n := by simp [polyCF]
/-- First numerator of `polyCF2`. -/
@[simp, grind =] theorem polyCF2_nums_one : (polyCF2 a₀ a₁ A b₀ B).nums 1 = a₁ * a₀ + b₀ := by
  simp [polyCF2]
/-- First denominator of `polyCF2`. -/
@[simp, grind =] theorem polyCF2_dens_one : (polyCF2 a₀ a₁ A b₀ B).dens 1 = a₁ := by simp [polyCF2]
/-- Two-term numerator recurrence for `polyCF2`. -/
@[simp, grind =] theorem polyCF2_nums_add_two :
    (polyCF2 a₀ a₁ A b₀ B).nums (n + 2) =
      A.eval ((n + 2 : ℕ) : K) * (polyCF2 a₀ a₁ A b₀ B).nums (n + 1) +
        B.eval ((n + 1 : ℕ) : K) * (polyCF2 a₀ a₁ A b₀ B).nums n := by simp [polyCF2]
/-- Two-term denominator recurrence for `polyCF2`. -/
@[simp, grind =] theorem polyCF2_dens_add_two :
    (polyCF2 a₀ a₁ A b₀ B).dens (n + 2) =
      A.eval ((n + 2 : ℕ) : K) * (polyCF2 a₀ a₁ A b₀ B).dens (n + 1) +
        B.eval ((n + 1 : ℕ) : K) * (polyCF2 a₀ a₁ A b₀ B).dens n := by simp [polyCF2]
end DivisionRing

section Field
variable {K : Type*} [Field K]

/-- Determinant formula $p(n) q(n + 1) - q(n) p(n + 1) = \prod_{i = 0}^n (-b(i))$ for `cohenCF`. -/
theorem cohenCF_determinant (a b : ℕ → K) (n : ℕ) :
    (cohenCF a b).nums n * (cohenCF a b).dens (n + 1) -
        (cohenCF a b).dens n * (cohenCF a b).nums (n + 1) =
      ∏ i ∈ Finset.range (n + 1), -b i := by
  simpa using (cohenCF a b).determinant (n := n)

/-- Consecutive-convergent difference formula for `cohenCF a b` when adjacent denominators are
nonzero. -/
theorem cohenCF_convs_succ_sub_convs (a b : ℕ → K) {n : ℕ}
    (hd₀ : (cohenCF a b).dens n ≠ 0) (hd₁ : (cohenCF a b).dens (n + 1) ≠ 0) :
    (cohenCF a b).convs (n + 1) - (cohenCF a b).convs n =
      (-1) ^ n * (∏ i ∈ Finset.range (n + 1), b i) /
        ((cohenCF a b).dens n * (cohenCF a b).dens (n + 1)) := by
  have hdet := cohenCF_determinant a b n
  have hprod : (∏ i ∈ Finset.range (n + 1), -b i) =
      -((-1 : K) ^ n * ∏ i ∈ Finset.range (n + 1), b i) := by
    rw [Finset.prod_neg, Finset.card_range, pow_succ']; ring
  rw [cohenCF_convs, cohenCF_convs, div_sub_div _ _ hd₁ hd₀]
  have hnum : (cohenCF a b).nums (n + 1) * (cohenCF a b).dens n -
      (cohenCF a b).dens (n + 1) * (cohenCF a b).nums n =
        (-1 : K) ^ n * ∏ i ∈ Finset.range (n + 1), b i := by linear_combination -hdet - hprod
  rw [hnum, mul_comm ((cohenCF a b).dens (n + 1)) ((cohenCF a b).dens n)]

private lemma cohenCF_shift_aux (c : K) {a' a : ℕ → K} (b : ℕ → K) (ha0 : a' 0 = c + a 0)
    (ha : ∀ k ≥ 1, a' k = a k) (n : ℕ) :
    (cohenCF a' b).dens n = (cohenCF a b).dens n ∧
      (cohenCF a' b).nums n = c * (cohenCF a b).dens n + (cohenCF a b).nums n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · exact ⟨rfl, by simp [ha0]⟩
    · refine ⟨by simp [ha 1 le_rfl], ?_⟩
      rw [cohenCF_nums_one, cohenCF_nums_one, cohenCF_dens_one, ha0, ha 1 le_rfl]; ring
    · obtain ⟨hd1, hn1⟩ := ih (m + 1) (by omega)
      obtain ⟨hd0, hn0⟩ := ih m (by omega)
      refine ⟨?_, ?_⟩
      · rw [cohenCF_dens_add_two, cohenCF_dens_add_two, hd1, hd0, ha (m + 2) (by omega)]
      · rw [cohenCF_nums_add_two, hn1, hn0, cohenCF_nums_add_two, cohenCF_dens_add_two,
          ha (m + 2) (by omega)]; ring

/-- Shifting `a 0` by `c` leaves all denominators of `cohenCF` unchanged. -/
theorem cohenCF_head_shift_dens (c : K) (a b : ℕ → K) (n : ℕ) :
    (cohenCF (fun k ↦ if k = 0 then c + a 0 else a k) b).dens n = (cohenCF a b).dens n :=
  (cohenCF_shift_aux c b (by simp) (fun k hk ↦ by simp [Nat.ne_of_gt hk]) n).1
/-- Shifting `a 0` by `c` shifts the $n$-th numerator of `cohenCF` to `c * dens n + nums n`. -/
theorem cohenCF_head_shift_nums (c : K) (a b : ℕ → K) (n : ℕ) :
    (cohenCF (fun k ↦ if k = 0 then c + a 0 else a k) b).nums n =
      c * (cohenCF a b).dens n + (cohenCF a b).nums n :=
  (cohenCF_shift_aux c b (by simp) (fun k hk ↦ by simp [Nat.ne_of_gt hk]) n).2
/-- Shifting `a 0` by `c` shifts the $n$-th convergent of `cohenCF` by `c` when `dens n ≠ 0`. -/
theorem cohenCF_head_shift_convs (c : K) (a b : ℕ → K) {n : ℕ} (hd : (cohenCF a b).dens n ≠ 0) :
    (cohenCF (fun k ↦ if k = 0 then c + a 0 else a k) b).convs n = c + (cohenCF a b).convs n := by
  rw [cohenCF_convs, cohenCF_head_shift_nums, cohenCF_head_shift_dens, add_div,
    mul_div_cancel_right₀ c hd, cohenCF_convs]
/-- Shifting `a₀` by `c` leaves all denominators of `seqCF` unchanged. -/
@[simp, grind =] theorem seqCF_add_dens (c a₀ : K) (A : ℕ → K) (b₀ : K) (B : ℕ → K) (n : ℕ) :
    (seqCF (c + a₀) A b₀ B).dens n = (seqCF a₀ A b₀ B).dens n :=
  (cohenCF_shift_aux c _ (by simp) (fun k hk ↦ by simp [Nat.ne_of_gt hk]) n).1
/-- Shifting `a₀` by `c` shifts the $n$-th numerator of `seqCF` by `c * dens n`. -/
theorem seqCF_add_nums (c a₀ : K) (A : ℕ → K) (b₀ : K) (B : ℕ → K) (n : ℕ) :
    (seqCF (c + a₀) A b₀ B).nums n = c * (seqCF a₀ A b₀ B).dens n + (seqCF a₀ A b₀ B).nums n :=
  (cohenCF_shift_aux c _ (by simp) (fun k hk ↦ by simp [Nat.ne_of_gt hk]) n).2
/-- Shifting `a₀` by `c` shifts the $n$-th convergent of `seqCF` by `c` when `dens n ≠ 0`. -/
theorem seqCF_add_convs (c a₀ : K) (A : ℕ → K) (b₀ : K) (B : ℕ → K) {n : ℕ}
    (hd : (seqCF a₀ A b₀ B).dens n ≠ 0) :
    (seqCF (c + a₀) A b₀ B).convs n = c + (seqCF a₀ A b₀ B).convs n := by
  rw [GenContFract.conv_eq_num_div_den, seqCF_add_nums, seqCF_add_dens, add_div,
    mul_div_cancel_right₀ c hd, ← GenContFract.conv_eq_num_div_den]
/-- Shifting `a₀` by `c` leaves all denominators of `polyCF` unchanged. -/
@[simp, grind =]
theorem polyCF_add_dens (c a₀ : K) (A : Polynomial K) (b₀ : K) (B : Polynomial K) (n : ℕ) :
    (polyCF (c + a₀) A b₀ B).dens n = (polyCF a₀ A b₀ B).dens n := seqCF_add_dens c a₀ _ b₀ _ n
/-- Shifting `a₀` by `c` shifts the $n$-th convergent of `polyCF` by `c` when `dens n ≠ 0`. -/
theorem polyCF_add_convs (c a₀ : K) (A : Polynomial K) (b₀ : K) (B : Polynomial K) {n : ℕ}
    (hd : (polyCF a₀ A b₀ B).dens n ≠ 0) :
    (polyCF (c + a₀) A b₀ B).convs n = c + (polyCF a₀ A b₀ B).convs n :=
  seqCF_add_convs c a₀ _ b₀ _ hd
/-- Shifting `a₀` by `c` leaves all denominators of `polyCF2` unchanged. -/
@[simp, grind =]
theorem polyCF2_add_dens (c a₀ a₁ : K) (A : Polynomial K) (b₀ : K) (B : Polynomial K) (n : ℕ) :
    (polyCF2 (c + a₀) a₁ A b₀ B).dens n = (polyCF2 a₀ a₁ A b₀ B).dens n :=
  (cohenCF_shift_aux c _ (by simp) (fun k hk ↦ by simp [Nat.ne_of_gt hk]) n).1
/-- Shifting `a₀` by `c` shifts the $n$-th numerator of `polyCF2` by `c * dens n`. -/
theorem polyCF2_add_nums (c a₀ a₁ : K) (A : Polynomial K) (b₀ : K) (B : Polynomial K) (n : ℕ) :
    (polyCF2 (c + a₀) a₁ A b₀ B).nums n =
      c * (polyCF2 a₀ a₁ A b₀ B).dens n + (polyCF2 a₀ a₁ A b₀ B).nums n :=
  (cohenCF_shift_aux c _ (by simp) (fun k hk ↦ by simp [Nat.ne_of_gt hk]) n).2
/-- Shifting `a₀` by `c` shifts the $n$-th convergent of `polyCF2` by `c` when `dens n ≠ 0`. -/
theorem polyCF2_add_convs (c a₀ a₁ : K) (A : Polynomial K) (b₀ : K) (B : Polynomial K) {n : ℕ}
    (hd : (polyCF2 a₀ a₁ A b₀ B).dens n ≠ 0) :
    (polyCF2 (c + a₀) a₁ A b₀ B).convs n = c + (polyCF2 a₀ a₁ A b₀ B).convs n := by
  rw [GenContFract.conv_eq_num_div_den, polyCF2_add_nums, polyCF2_add_dens, add_div,
    mul_div_cancel_right₀ c hd, ← GenContFract.conv_eq_num_div_den]
end Field

/-- Convergence of the convergents `g.convs` of `g` to `S` along `Filter.atTop`. -/
def ConvergesTo {K : Type*} [DivisionRing K] [TopologicalSpace K] (g : GenContFract K) (S : K) :
    Prop := Filter.Tendsto g.convs Filter.atTop (nhds S)
/-- Definitional unfolding of `ConvergesTo`. -/
theorem convergesTo_def {K : Type*} [DivisionRing K] [TopologicalSpace K] (g : GenContFract K)
    (S : K) : ConvergesTo g S = Filter.Tendsto g.convs Filter.atTop (nhds S) := by rfl
/-- Characterization of `ConvergesTo` as `Tendsto g.convs atTop (nhds S)`. -/
@[simp, grind =] theorem convergesTo_iff {K : Type*} [DivisionRing K] [TopologicalSpace K]
    {g : GenContFract K} {S : K} :
    ConvergesTo g S ↔ Filter.Tendsto g.convs Filter.atTop (nhds S) := by rfl
/-- Uniqueness of limits for `ConvergesTo` in a Hausdorff space. -/
theorem ConvergesTo.unique {K : Type*} [DivisionRing K] [TopologicalSpace K] [T2Space K]
    {g : GenContFract K} {S₁ S₂ : K} (h₁ : ConvergesTo g S₁) (h₂ : ConvergesTo g S₂) : S₁ = S₂ :=
  tendsto_nhds_unique h₁ h₂
/-- `ConvergesTo` respects eventual equality of convergents. -/
theorem ConvergesTo.congr_convs {K : Type*} [DivisionRing K] [TopologicalSpace K]
    {g₁ g₂ : GenContFract K} {S : K} (h : g₁.convs =ᶠ[Filter.atTop] g₂.convs)
    (hg₁ : ConvergesTo g₁ S) : ConvergesTo g₂ S := hg₁.congr' h
/-- Nonzero `ConvergesTo` limit implies eventually nonzero denominators. -/
theorem ConvergesTo.eventually_dens_ne_zero {K : Type*} [DivisionRing K] [TopologicalSpace K]
    [T1Space K] {g : GenContFract K} {S : K} (hg : ConvergesTo g S) (hS : S ≠ 0) :
    ∀ᶠ n in Filter.atTop, g.dens n ≠ 0 := by
  filter_upwards [hg.eventually_ne hS] with n hn hd
  rw [GenContFract.conv_eq_num_div_den, hd, div_zero] at hn; exact hn rfl
/-- Head-shift convergence for `cohenCF` under eventual nonvanishing of denominators. -/
theorem ConvergesTo.cohenCF_head_shift {K : Type*} [Field K] [TopologicalSpace K] [ContinuousAdd K]
    (c : K) {a b : ℕ → K} {S : K} (hg : ConvergesTo (cohenCF a b) S)
    (hd : ∀ᶠ n in Filter.atTop, (cohenCF a b).dens n ≠ 0) :
    ConvergesTo (cohenCF (fun k ↦ if k = 0 then c + a 0 else a k) b) (c + S) := by
  refine (tendsto_const_nhds.add hg).congr' ?_
  filter_upwards [hd] with n hn using (cohenCF_head_shift_convs c a b hn).symm
/-- Head-shift convergence for `seqCF` under eventual nonvanishing of denominators. -/
theorem ConvergesTo.seqCF_add {K : Type*} [Field K] [TopologicalSpace K] [ContinuousAdd K]
    (c a₀ : K) {A : ℕ → K} {b₀ : K} {B : ℕ → K} {S : K} (hg : ConvergesTo (seqCF a₀ A b₀ B) S)
    (hd : ∀ᶠ n in Filter.atTop, (seqCF a₀ A b₀ B).dens n ≠ 0) :
    ConvergesTo (seqCF (c + a₀) A b₀ B) (c + S) := by
  refine (tendsto_const_nhds.add hg).congr' ?_
  filter_upwards [hd] with n hn using (seqCF_add_convs c a₀ A b₀ B hn).symm
/-- Head-shift convergence for `polyCF` under eventual nonvanishing of denominators. -/
theorem ConvergesTo.polyCF_add {K : Type*} [Field K] [TopologicalSpace K] [ContinuousAdd K]
    (c a₀ : K) {A : Polynomial K} {b₀ : K} {B : Polynomial K} {S : K}
    (hg : ConvergesTo (polyCF a₀ A b₀ B) S)
    (hd : ∀ᶠ n in Filter.atTop, (polyCF a₀ A b₀ B).dens n ≠ 0) :
    ConvergesTo (polyCF (c + a₀) A b₀ B) (c + S) := hg.seqCF_add c a₀ hd
/-- Head-shift convergence for `polyCF` when the unshifted limit `S` is nonzero. -/
theorem ConvergesTo.polyCF_add_of_ne_zero {K : Type*} [Field K] [TopologicalSpace K] [T1Space K]
    [ContinuousAdd K] (c a₀ : K) {A : Polynomial K} {b₀ : K} {B : Polynomial K} {S : K}
    (hg : ConvergesTo (polyCF a₀ A b₀ B) S) (hS : S ≠ 0) :
    ConvergesTo (polyCF (c + a₀) A b₀ B) (c + S) :=
  hg.polyCF_add c a₀ (hg.eventually_dens_ne_zero hS)
/-- Head-shift convergence for `polyCF2` under eventual nonvanishing of denominators. -/
theorem ConvergesTo.polyCF2_add {K : Type*} [Field K] [TopologicalSpace K] [ContinuousAdd K]
    (c a₀ a₁ : K) {A : Polynomial K} {b₀ : K} {B : Polynomial K} {S : K}
    (hg : ConvergesTo (polyCF2 a₀ a₁ A b₀ B) S)
    (hd : ∀ᶠ n in Filter.atTop, (polyCF2 a₀ a₁ A b₀ B).dens n ≠ 0) :
    ConvergesTo (polyCF2 (c + a₀) a₁ A b₀ B) (c + S) := by
  refine (tendsto_const_nhds.add hg).congr' ?_
  filter_upwards [hd] with n hn using (polyCF2_add_convs c a₀ a₁ A b₀ B hn).symm

/-- Polynomial bidegree bound `(d₁, d₂)` for generalized continued fractions: for $m \ge N \ge 1$,
the $m$-th pair is `(B(m), A(m + 1))` with $\deg A \le d_1$ and $\deg B \le d_2$. -/
def HasBidegreeAtMost {K : Type*} [CommRing K] (g : GenContFract K) (d₁ d₂ : ℕ) : Prop :=
  ∃ (N : ℕ) (A B : Polynomial K), 1 ≤ N ∧ A.natDegree ≤ d₁ ∧ B.natDegree ≤ d₂ ∧
    ∀ m : ℕ, N ≤ m → g.s.get? m = some ⟨B.eval (m : K), A.eval ((m + 1 : ℕ) : K)⟩
/-- Definitional unfolding of `HasBidegreeAtMost`. -/
theorem hasBidegreeAtMost_def {K : Type*} [CommRing K] (g : GenContFract K) (d₁ d₂ : ℕ) :
    HasBidegreeAtMost g d₁ d₂ =
      ∃ (N : ℕ) (A B : Polynomial K), 1 ≤ N ∧ A.natDegree ≤ d₁ ∧ B.natDegree ≤ d₂ ∧
        ∀ m : ℕ, N ≤ m → g.s.get? m = some ⟨B.eval (m : K), A.eval ((m + 1 : ℕ) : K)⟩ := by rfl
theorem hasBidegreeAtMost_iff {K : Type*} [CommRing K] {g : GenContFract K} {d₁ d₂ : ℕ} :
    HasBidegreeAtMost g d₁ d₂ ↔
      ∃ (N : ℕ) (A B : Polynomial K), 1 ≤ N ∧ A.natDegree ≤ d₁ ∧ B.natDegree ≤ d₂ ∧
        ∀ m : ℕ, N ≤ m → g.s.get? m = some ⟨B.eval (m : K), A.eval ((m + 1 : ℕ) : K)⟩ := by rfl
/-- Monotonicity of `HasBidegreeAtMost` in both degree bounds. -/
theorem HasBidegreeAtMost.mono {K : Type*} [CommRing K] {g : GenContFract K} {d₁ d₂ d₁' d₂' : ℕ}
    (h : HasBidegreeAtMost g d₁ d₂) (h₁ : d₁ ≤ d₁') (h₂ : d₂ ≤ d₂') :
    HasBidegreeAtMost g d₁' d₂' := by
  obtain ⟨N, A, B, hN, hA, hB, hm⟩ := h; exact ⟨N, A, B, hN, hA.trans h₁, hB.trans h₂, hm⟩
/-- `polyCF a₀ A b₀ B` has bidegree at most `(d₁, d₂)` when `A.natDegree ≤ d₁` and
`B.natDegree ≤ d₂` ($N = 1$). -/
theorem hasBidegreeAtMost_polyCF {K : Type*} [CommRing K] (a₀ : K) {A : Polynomial K} (b₀ : K)
    {B : Polynomial K} {d₁ d₂ : ℕ} (hA : A.natDegree ≤ d₁) (hB : B.natDegree ≤ d₂) :
    HasBidegreeAtMost (polyCF a₀ A b₀ B) d₁ d₂ := by
  refine ⟨1, A, B, le_rfl, hA, hB, fun m hm ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; exact polyCF_s_get?_succ a₀ A b₀ B k
/-- `polyCF2 a₀ a₁ A b₀ B` has bidegree at most `(d₁, d₂)` when `A.natDegree ≤ d₁` and
`B.natDegree ≤ d₂` ($N = 2$). -/
theorem hasBidegreeAtMost_polyCF2 {K : Type*} [CommRing K] (a₀ a₁ : K) {A : Polynomial K}
    (b₀ : K) {B : Polynomial K} {d₁ d₂ : ℕ} (hA : A.natDegree ≤ d₁) (hB : B.natDegree ≤ d₂) :
    HasBidegreeAtMost (polyCF2 a₀ a₁ A b₀ B) d₁ d₂ := by
  refine ⟨2, A, B, by omega, hA, hB, fun m hm ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; simp [Nat.add_comm 2 k, Nat.add_assoc]

/-! ### 2. Canonical Special Constants & Series Bridges -/

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, f n) = ∑ m ∈ Finset.range N, f (m + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih, Finset.sum_range_succ]

private lemma prod_Icc_one_succ {M : Type*} [CommMonoid M] (f : ℕ → M) (N : ℕ) :
    (∏ n ∈ Finset.Icc 1 (N + 1), f n) = (∏ n ∈ Finset.Icc 1 N, f n) * f (N + 1) :=
  Finset.prod_Icc_succ_top (by omega : 1 ≤ N + 1) f

private lemma pos_of_hasSum {f : ℕ → ℝ} {S : ℝ} (hf : HasSum f S) (h0 : ∀ n, 0 ≤ f n)
    (hpos : 0 < f 0) : 0 < S := by
  refine lt_of_lt_of_le hpos (ge_of_tendsto hf.tendsto_sum_nat ?_)
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact Finset.single_le_sum (fun n _ ↦ h0 n) (Finset.mem_range.mpr hN)

/-- Real Riemann zeta value $\zeta(k)$ with convention $\zeta(0) = \zeta(1) = 0$ and
$\zeta(k) = \mathrm{Re}\,\zeta(k)$ for $k \ge 2$. -/
noncomputable def cohenZeta (k : ℕ) : ℝ := if k ≤ 1 then 0 else (riemannZeta (k : ℂ)).re
/-- Definitional unfolding of `cohenZeta`. -/
theorem cohenZeta_def (k : ℕ) : cohenZeta k = if k ≤ 1 then 0 else (riemannZeta (k : ℂ)).re := by
  rfl
/-- By convention, `cohenZeta 0 = 0`. -/
@[simp, grind =] theorem cohenZeta_zero : cohenZeta 0 = 0 := by rfl
/-- At the unused index $k = 1$, `cohenZeta 1 = 0`. -/
@[simp, grind =] theorem cohenZeta_one : cohenZeta 1 = 0 := by rfl
/-- For $k \ge 2$, `cohenZeta k = (riemannZeta (k : ℂ)).re`. -/
theorem cohenZeta_eq_re_riemannZeta {k : ℕ} (hk : 2 ≤ k) :
    cohenZeta k = (riemannZeta (k : ℂ)).re := by
  rw [cohenZeta_def]; split_ifs <;> first | omega | rfl

/-- For $k \ge 2$, $\sum_{n = 0}^\infty 1 / (n + 1)^k = \zeta(k)$. -/
theorem hasSum_cohenZeta {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ k) (cohenZeta k) := by
  have hk1 : 1 < k := by omega
  have hsum : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ k) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hk1)
  have hc_re : 1 < ((k : ℂ)).re := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_re]; exact_mod_cast hk1
  have hzeta : riemannZeta (k : ℂ) = ((∑' n : ℕ, (1 / ((n + 1 : ℕ) : ℝ) ^ k) : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hc_re, Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ by rw [Complex.cpow_natCast]; push_cast; rfl
  rw [cohenZeta_eq_re_riemannZeta hk, hzeta, Complex.ofReal_re]; exact hsum.hasSum

/-- For $k \ge 2$, casting `cohenZeta k` to $\mathbb{C}$ recovers `riemannZeta (k : ℂ)`. -/
theorem ofReal_cohenZeta {k : ℕ} (hk : 2 ≤ k) : (cohenZeta k : ℂ) = riemannZeta (k : ℂ) := by
  have hc_re : 1 < ((k : ℂ)).re := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_re]; exact_mod_cast (by omega : 1 < k)
  rw [← (hasSum_cohenZeta hk).tsum_eq, zeta_eq_tsum_one_div_nat_add_one_cpow hc_re,
    Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by rw [Complex.cpow_natCast]; push_cast; rfl

/-- Partial-sum limit on `Finset.Icc 1 N` for `cohenZeta k` ($k \ge 2$). -/
theorem tendsto_sum_Icc_cohenZeta {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ^ k) Filter.atTop
      (nhds (cohenZeta k)) := by
  simp_rw [sum_Icc_one_eq_sum_range]; exact (hasSum_cohenZeta hk).tendsto_sum_nat

/-- Strict positivity of `cohenZeta k` for $k \ge 2$. -/
theorem cohenZeta_pos {k : ℕ} (hk : 2 ≤ k) : 0 < cohenZeta k :=
  pos_of_hasSum (hasSum_cohenZeta hk) (fun _ ↦ by positivity) (by simp)

/-- Evaluation $\zeta(2) = \pi^2 / 6$ for `cohenZeta`. -/
theorem cohenZeta_two : cohenZeta 2 = Real.pi ^ 2 / 6 := by
  have h := congrArg Complex.re (ofReal_cohenZeta (le_rfl : 2 ≤ 2))
  rwa [Complex.ofReal_re, Nat.cast_ofNat, riemannZeta_two,
    show ((Real.pi : ℂ) ^ 2 / 6) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re] at h

/-- Evaluation $\zeta(4) = \pi^4 / 90$ for `cohenZeta`. -/
theorem cohenZeta_four : cohenZeta 4 = Real.pi ^ 4 / 90 := by
  have h := congrArg Complex.re (ofReal_cohenZeta (by omega : 2 ≤ 4))
  rwa [Complex.ofReal_re, Nat.cast_ofNat, riemannZeta_four,
    show ((Real.pi : ℂ) ^ 4 / 90) = ((Real.pi ^ 4 / 90 : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re] at h

/-- Scaled alternating zeta value $\zeta^*(k)$: $\zeta^*(0) = 0$, $\zeta^*(1) = \log 2$, and
$\zeta^*(k) = (2^{k - 1} - 1)\zeta(k)$ for $k \ge 2$. -/
noncomputable def cohenZetaStar (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = 1 then Real.log 2 else ((2 : ℝ) ^ (k - 1) - 1) * cohenZeta k
/-- Definitional unfolding of `cohenZetaStar`. -/
theorem cohenZetaStar_def (k : ℕ) :
    cohenZetaStar k =
      if k = 0 then 0 else if k = 1 then Real.log 2 else ((2 : ℝ) ^ (k - 1) - 1) * cohenZeta k := by
  rfl
/-- At $k = 0$, `cohenZetaStar 0 = 0`. -/
@[simp, grind =] theorem cohenZetaStar_zero : cohenZetaStar 0 = 0 := by rfl
/-- At $k = 1$, `cohenZetaStar 1 = Real.log 2`. -/
@[simp, grind =] theorem cohenZetaStar_one : cohenZetaStar 1 = Real.log 2 := by rfl
/-- For $k \ge 2$, `cohenZetaStar k = (2 ^ (k - 1) - 1) * cohenZeta k`. -/
theorem cohenZetaStar_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    cohenZetaStar k = ((2 : ℝ) ^ (k - 1) - 1) * cohenZeta k := by
  rw [cohenZetaStar_def]; split_ifs <;> first | omega | rfl

/-- Unified alternating-sum limit $\sum_{n = 1}^\infty (-1)^{n - 1} / n^k = \zeta^*(k) / 2^{k - 1}$
for all $k \ge 1$. -/
theorem tendsto_alternating_sum_cohenZetaStar {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ k)
      Filter.atTop (nhds (cohenZetaStar k / (2 : ℝ) ^ (k - 1))) := by
  simp_rw [sum_Icc_one_eq_sum_range, Nat.add_sub_cancel]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simpa using PaperLib.DirichletEta.tendsto_sum_alternating_harmonic
  · have hs_pos : 0 < ((k : ℂ)).re := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_re]; exact_mod_cast (by omega : 0 < k)
    have hre := (Complex.continuous_re.tendsto _).comp
      (PaperLib.DirichletEta.tendsto_sum_dirichletEtaTerm_of_ne_one hs_pos
        (by exact_mod_cast (by omega : k ≠ 1)))
    have hpow : (1 : ℂ) - (2 : ℂ) ^ (1 - (k : ℂ)) =
        ((((2 : ℝ) ^ (k - 1) - 1) / (2 : ℝ) ^ (k - 1) : ℝ) : ℂ) := by
      rw [show (1 : ℂ) - (k : ℂ) = -(((k - 1 : ℕ) : ℂ)) by rw [Nat.cast_sub hk]; ring,
        Complex.cpow_neg, Complex.cpow_natCast,
        show (2 : ℂ) ^ (k - 1) = (((2 : ℝ) ^ (k - 1) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_inv]
      push_cast; field_simp
    have hrhs : (((1 - (2 : ℂ) ^ (1 - (k : ℂ))) * riemannZeta (k : ℂ))).re =
        cohenZetaStar k / (2 : ℝ) ^ (k - 1) := by
      rw [hpow, ← ofReal_cohenZeta hk2, ← Complex.ofReal_mul, Complex.ofReal_re,
        cohenZetaStar_of_two_le hk2, div_mul_eq_mul_div]
    rw [Function.comp_def, hrhs] at hre
    refine hre.congr fun N ↦ ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [show PaperLib.DirichletEta.dirichletEtaTerm (k : ℂ) m =
          (((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ) ^ k : ℝ) : ℂ) by
        rw [PaperLib.DirichletEta.dirichletEtaTerm_def, Complex.cpow_natCast]; push_cast; rfl,
        Complex.ofReal_re]

/-- The primitive odd quadratic complex Dirichlet character $\chi_{-4}$ modulo $4$. -/
noncomputable def oddCharModFour : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
/-- Definitional unfolding of `oddCharModFour`. -/
theorem oddCharModFour_def : oddCharModFour = ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) := by rfl
/-- Evaluation of `oddCharModFour` at $0 \bmod 4$. -/
theorem oddCharModFour_zero : oddCharModFour 0 = 0 := by simp [oddCharModFour]
/-- Evaluation of `oddCharModFour` at $1 \bmod 4$. -/
theorem oddCharModFour_one : oddCharModFour 1 = 1 := by simp [oddCharModFour]
/-- Evaluation of `oddCharModFour` at $2 \bmod 4$. -/
@[simp, grind =] theorem oddCharModFour_two : oddCharModFour 2 = 0 := by
  change (Int.castRingHom ℂ) (ZMod.χ₄ 2) = 0; rw [show ZMod.χ₄ 2 = 0 by decide, map_zero]
/-- Evaluation of `oddCharModFour` at $3 \bmod 4$. -/
@[simp, grind =] theorem oddCharModFour_three : oddCharModFour 3 = -1 := by
  change (Int.castRingHom ℂ) (ZMod.χ₄ 3) = -1; rw [show ZMod.χ₄ 3 = -1 by decide, map_neg, map_one]
/-- Evaluation of `oddCharModFour` on a natural number cast via `ZMod.χ₄`. -/
theorem oddCharModFour_natCast (n : ℕ) : oddCharModFour n = (ZMod.χ₄ n : ℂ) := by rfl
/-- `oddCharModFour` is an odd Dirichlet character. -/
theorem odd_oddCharModFour : oddCharModFour.Odd := by
  rw [DirichletCharacter.Odd, show (-1 : ZMod 4) = 3 by decide, oddCharModFour_three]
/-- `oddCharModFour` is non-principal. -/
theorem oddCharModFour_ne_one : oddCharModFour ≠ 1 := fun h ↦ by
  have h1 := congrArg (fun χ : DirichletCharacter ℂ 4 ↦ χ (-1)) h
  rw [odd_oddCharModFour, MulChar.one_apply isUnit_one.neg] at h1; norm_num at h1

/-- `oddCharModFour` is a primitive Dirichlet character of conductor $4$. -/
theorem isPrimitive_oddCharModFour : oddCharModFour.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : oddCharModFour.conductor ∣ 4 := oddCharModFour.conductor_dvd_level
  have hne0 : oddCharModFour.conductor ≠ 0 := oddCharModFour.conductor_ne_zero
  have hle : oddCharModFour.conductor ≤ 4 := Nat.le_of_dvd (by omega) hdvd
  have hne1 : oddCharModFour.conductor ≠ 1 :=
    mt oddCharModFour.eq_one_iff_conductor_eq_one.mpr oddCharModFour_ne_one
  have hne2 : oddCharModFour.conductor ≠ 2 := fun hc2 ↦ by
    obtain ⟨h24, χ₀, hχ⟩ := hc2 ▸ oddCharModFour.factorsThrough_conductor
    have heval := congrArg (fun ψ : DirichletCharacter ℂ 4 ↦ ψ (-1 : ℤ)) hχ
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₀ h24 isCoprime_one_left.neg_left] at heval
    change oddCharModFour ((-1 : ℤ) : ZMod 4) = χ₀ ((-1 : ℤ) : ZMod 2) at heval
    rw [show ((-1 : ℤ) : ZMod 4) = 3 by decide, oddCharModFour_three,
      show ((-1 : ℤ) : ZMod 2) = 1 by decide, map_one] at heval
    norm_num at heval
  have hne3 : oddCharModFour.conductor ≠ 3 := fun hc3 ↦ by rw [hc3] at hdvd; omega
  omega

/-- Catalan's constant $G = \mathrm{Re}\,L(\chi_{-4}, 2)$. -/
noncomputable def catalanConstant : ℝ := (oddCharModFour.LFunction 2).re
/-- Definitional unfolding of `catalanConstant`. -/
theorem catalanConstant_def : catalanConstant = (oddCharModFour.LFunction 2).re := by rfl
/-- Conductor-$3$ constant $G_3 = \mathrm{Re}\,L(\chi_{-3}, 2)$. -/
noncomputable def g3Constant : ℝ := (DirichletCharacter.oddCharModThree.LFunction 2).re
/-- Definitional unfolding of `g3Constant`. -/
theorem g3Constant_def : g3Constant = (DirichletCharacter.oddCharModThree.LFunction 2).re := by rfl

private lemma dirichlet_LFunction_two_real {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (c : ℕ → ℝ) (hc : ∀ n : ℕ, 1 ≤ n → χ n = (c n : ℂ)) :
    ((χ.LFunction 2).re : ℂ) = χ.LFunction 2 ∧
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, c n / (n : ℝ) ^ 2)
        Filter.atTop (nhds (χ.LFunction 2).re) := by
  have hL : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), LSeries.term (χ ·) 2 n)
      Filter.atTop (nhds (χ.LFunction 2)) := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by norm_num : 1 < (2 : ℂ).re)]
    exact (DirichletCharacter.LSeriesSummable_of_one_lt_re χ
      (by norm_num : 1 < (2 : ℂ).re)).LSeriesHasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hsum_eq : ∀ N : ℕ, (∑ n ∈ Finset.range (N + 1), LSeries.term (χ ·) 2 n) =
      (((∑ n ∈ Finset.Icc 1 N, c n / (n : ℝ) ^ 2) : ℝ) : ℂ) := fun N ↦ by
    rw [← LSeries.sum_Icc_one_term_eq_sum_range_succ, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [LSeries.term_of_ne_zero (by have := (Finset.mem_Icc.mp hn).1; omega),
      hc n (Finset.mem_Icc.mp hn).1, Complex.cpow_ofNat]; push_cast; rfl
  have him : (χ.LFunction 2).im = 0 := tendsto_nhds_unique
    ((Complex.continuous_im.tendsto _).comp hL) (tendsto_const_nhds.congr fun N ↦ by
      simp only [Function.comp_apply, hsum_eq N, Complex.ofReal_im])
  exact ⟨Complex.ext (by simp) (by simp [him]),
    ((Complex.continuous_re.tendsto _).comp hL).congr fun N ↦ by
      simp only [Function.comp_apply, hsum_eq N, Complex.ofReal_re]⟩

/-- Casting `catalanConstant` to $\mathbb{C}$ recovers $L(\chi_{-4}, 2)$. -/
theorem ofReal_catalanConstant : (catalanConstant : ℂ) = oddCharModFour.LFunction 2 :=
  (dirichlet_LFunction_two_real oddCharModFour (fun n ↦ (ZMod.χ₄ n : ℝ))
    fun n _ ↦ by simp [oddCharModFour_natCast]).1

private lemma sum_Icc_chi4_mul (g : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (ZMod.χ₄ n : ℝ) * g n) =
      ∑ i ∈ Finset.range ((N + 1) / 2), (-1 : ℝ) ^ i * g (2 * i + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih]
    rcases Nat.mod_two_eq_zero_or_one (N + 1) with hmod | hmod
    · rw [show (N + 2) / 2 = (N + 1) / 2 by omega, ZMod.χ₄_nat_eq_if_mod_four]; simp [hmod]
    · rw [show (N + 2) / 2 = (N + 1) / 2 + 1 by omega, Finset.sum_range_succ,
        ZMod.χ₄_eq_neg_one_pow hmod, Int.cast_pow, Int.cast_neg, Int.cast_one,
        ← (by omega : N + 1 = 2 * ((N + 1) / 2) + 1)]

/-- Series representation $G = \sum_{n = 0}^\infty (-1)^n / (2n + 1)^2$ for Catalan's constant. -/
theorem hasSum_catalanConstant :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2) catalanConstant := by
  have hsum : Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2) :=
    Summable.of_norm_bounded
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)) fun n ↦ by
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_of_nonneg (sq_nonneg _)]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2)
  have h2K : Filter.Tendsto (fun N : ℕ ↦ 2 * N) Filter.atTop Filter.atTop :=
    tendsto_atTop_mono (fun N ↦ Nat.le_mul_of_pos_left N two_pos) tendsto_id
  have h2N : ∀ N : ℕ, (∑ n ∈ Finset.Icc 1 (2 * N), (ZMod.χ₄ n : ℝ) / (n : ℝ) ^ 2) =
      ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1) ^ 2 := fun N ↦ by
    refine (Finset.sum_congr rfl fun n _ ↦ by ring).trans
      ((sum_Icc_chi4_mul (fun n ↦ 1 / (n : ℝ) ^ 2) (2 * N)).trans ?_)
    rw [show (2 * N + 1) / 2 = N by omega]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  have hlim := ((dirichlet_LFunction_two_real oddCharModFour (fun n ↦ (ZMod.χ₄ n : ℝ))
    fun n _ ↦ by simp [oddCharModFour_natCast]).2.comp h2K).congr h2N
  rw [catalanConstant_def, ← tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hlim]
  exact hsum.hasSum

/-- Partial-sum limit $\sum_{j = 1}^N (-1)^{j - 1} / (2j - 1)^2 \to G$ for Catalan's constant. -/
theorem tendsto_sum_Icc_catalanConstant :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (j - 1) / (2 * (j : ℝ) - 1) ^ 2)
      Filter.atTop (nhds catalanConstant) := by
  refine hasSum_catalanConstant.tendsto_sum_nat.congr fun N ↦ ?_
  rw [sum_Icc_one_eq_sum_range]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [Nat.add_sub_cancel]; push_cast; ring_nf

private def chi3Rat (n : ℕ) : ℚ := if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1

private lemma oddCharModThree_eq_chi3Rat (n : ℕ) :
    DirichletCharacter.oddCharModThree n = (chi3Rat n : ℂ) := by
  rw [← ZMod.natCast_mod n 3]
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
  · simp [chi3Rat, h0, DirichletCharacter.oddCharModThree.map_zero' (by decide)]
  · simp [chi3Rat, h1]
  · simp [chi3Rat, h2, DirichletCharacter.oddCharModThree_two]

/-- Casting `g3Constant` to $\mathbb{C}$ recovers $L(\chi_{-3}, 2)$. -/
theorem ofReal_g3Constant : (g3Constant : ℂ) = DirichletCharacter.oddCharModThree.LFunction 2 :=
  (dirichlet_LFunction_two_real DirichletCharacter.oddCharModThree (fun n ↦ (chi3Rat n : ℝ))
    fun n _ ↦ by simp [oddCharModThree_eq_chi3Rat]).1

/-- Paired series representation $G_3 = \sum_{n = 0}^\infty (1 / (3n + 1)^2 - 1 / (3n + 2)^2)$. -/
theorem hasSum_g3Constant :
    HasSum (fun n : ℕ ↦ 1 / (3 * (n : ℝ) + 1) ^ 2 - 1 / (3 * (n : ℝ) + 2) ^ 2) g3Constant := by
  have hmaj : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have hbd : ∀ c : ℝ, 1 ≤ c → Summable (fun n : ℕ ↦ 1 / (3 * (n : ℝ) + c) ^ 2) := fun c hc ↦
    Summable.of_norm_bounded hmaj fun n ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2)
  have hsum := (hbd 1 le_rfl).sub (hbd 2 (by linarith))
  have h3N : ∀ N : ℕ, (∑ n ∈ Finset.Icc 1 (3 * N), (chi3Rat n : ℝ) / (n : ℝ) ^ 2) =
      ∑ n ∈ Finset.range N, (1 / (3 * (n : ℝ) + 1) ^ 2 - 1 / (3 * (n : ℝ) + 2) ^ 2) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ,
        show chi3Rat (3 * N + 1) = 1 by simp [chi3Rat, show (3 * N + 1) % 3 = 1 by omega],
        show chi3Rat (3 * N + 2) = -1 by simp [chi3Rat, show (3 * N + 2) % 3 = 2 by omega],
        show chi3Rat (3 * N + 3) = 0 by simp [chi3Rat, show (3 * N + 3) % 3 = 0 by omega]]
      push_cast; ring
  have h3K : Filter.Tendsto (fun N : ℕ ↦ 3 * N) Filter.atTop Filter.atTop :=
    tendsto_atTop_mono (fun N ↦ Nat.le_mul_of_pos_left N (by omega : 0 < 3)) tendsto_id
  have hlim := ((dirichlet_LFunction_two_real DirichletCharacter.oddCharModThree
    (fun n ↦ (chi3Rat n : ℝ)) fun n _ ↦ by simp [oddCharModThree_eq_chi3Rat]).2.comp h3K).congr h3N
  rw [g3Constant_def, ← tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hlim]
  exact hsum.hasSum

/-! ### 3. Euler's Series Continued Fraction, Equivalence Transformations & Rational Periods -/

/-- Euler's continued fraction $[[0, f(n) + z f(n - 1)], [z, -z f(n)^2]]$ representing
$\sum_{n \ge 1} z^n / f(n)$ when $f(0) = 0$. -/
def eulerSeriesCF {K : Type*} [Ring K] (f : ℕ → K) (z : K) : GenContFract K :=
  seqCF 0 (fun n ↦ f n + z * f (n - 1)) z (fun n ↦ -z * (f n) ^ 2)
/-- Definitional unfolding of `eulerSeriesCF`. -/
theorem eulerSeriesCF_def {K : Type*} [Ring K] (f : ℕ → K) (z : K) :
    eulerSeriesCF f z = seqCF 0 (fun n ↦ f n + z * f (n - 1)) z (fun n ↦ -z * (f n) ^ 2) := by rfl

/-- Denominator formula $q(N) = \prod_{k = 1}^N f(k)$ for `eulerSeriesCF` when $f(0) = 0$. -/
theorem eulerSeriesCF_dens {K : Type*} [Field K] {f : ℕ → K} (hf0 : f 0 = 0) (z : K) (N : ℕ) :
    (eulerSeriesCF f z).dens N = ∏ k ∈ Finset.Icc 1 N, f k := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases N with _ | _ | m
    · simp [eulerSeriesCF]
    · simp [eulerSeriesCF, hf0]
    · rw [eulerSeriesCF, seqCF_dens_add_two]
      change (f (m + 2) + z * f (m + 1)) * (eulerSeriesCF f z).dens (m + 1) +
          (-z * (f (m + 1)) ^ 2) * (eulerSeriesCF f z).dens m = ∏ k ∈ Finset.Icc 1 (m + 2), f k
      rw [ih (m + 1) (by omega), ih m (by omega), prod_Icc_one_succ f (m + 1),
        prod_Icc_one_succ f m]; ring

/-- Numerator continuant formula $p(N) = (\prod_{k = 1}^N f(k)) \sum_{k = 1}^N z^k / f(k)$ for
`eulerSeriesCF` when $f(n) \neq 0$ for $n \ge 1$. -/
theorem eulerSeriesCF_nums {K : Type*} [Field K] {f : ℕ → K}
    (hfn : ∀ n : ℕ, 1 ≤ n → f n ≠ 0) (z : K) (N : ℕ) :
    (eulerSeriesCF f z).nums N =
      (∏ k ∈ Finset.Icc 1 N, f k) * ∑ k ∈ Finset.Icc 1 N, z ^ k / f k := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases N with _ | _ | m
    · simp [eulerSeriesCF]
    · simp [eulerSeriesCF, mul_div_cancel₀ _ (hfn 1 le_rfl)]
    · rw [eulerSeriesCF, seqCF_nums_add_two]
      change (f (m + 2) + z * f (m + 1)) * (eulerSeriesCF f z).nums (m + 1) +
          (-z * (f (m + 1)) ^ 2) * (eulerSeriesCF f z).nums m =
        (∏ k ∈ Finset.Icc 1 (m + 2), f k) * ∑ k ∈ Finset.Icc 1 (m + 2), z ^ k / f k
      rw [ih (m + 1) (by omega), ih m (by omega), prod_Icc_one_succ f (m + 1),
        prod_Icc_one_succ f m, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      field_simp [hfn (m + 1) (by omega), hfn (m + 2) (by omega)]; ring

/-- Exact partial-sum identity $(p(N) / q(N)) = \sum_{n = 1}^N z^n / f(n)$ for `eulerSeriesCF`. -/
theorem eulerSeriesCF_convs {K : Type*} [Field K] {f : ℕ → K} (hf0 : f 0 = 0)
    (hfn : ∀ n : ℕ, 1 ≤ n → f n ≠ 0) (z : K) (N : ℕ) :
    (eulerSeriesCF f z).convs N = ∑ n ∈ Finset.Icc 1 N, z ^ n / f n := by
  have hprod : (∏ k ∈ Finset.Icc 1 N, f k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ hfn k (Finset.mem_Icc.mp hk).1
  rw [GenContFract.conv_eq_num_div_den, eulerSeriesCF_nums hfn z N,
    eulerSeriesCF_dens hf0 z N, mul_div_cancel_left₀ _ hprod]

/-- Convergence of `eulerSeriesCF f z` from partial-sum convergence on `Finset.Icc 1 N`. -/
theorem convergesTo_eulerSeriesCF_of_tendsto {K : Type*} [Field K] [TopologicalSpace K]
    {f : ℕ → K} (hf0 : f 0 = 0) (hfn : ∀ n : ℕ, 1 ≤ n → f n ≠ 0) {z S : K}
    (hS : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, z ^ n / f n) Filter.atTop (nhds S)) :
    ConvergesTo (eulerSeriesCF f z) S := hS.congr fun N ↦ (eulerSeriesCF_convs hf0 hfn z N).symm

/-- Convergence of `eulerSeriesCF f z` from `HasSum (fun n ↦ z ^ (n + 1) / f (n + 1)) S`. -/
theorem convergesTo_eulerSeriesCF_of_hasSum {K : Type*} [Field K] [TopologicalSpace K]
    {f : ℕ → K} (hf0 : f 0 = 0) (hfn : ∀ n : ℕ, 1 ≤ n → f n ≠ 0) {z S : K}
    (hS : HasSum (fun n : ℕ ↦ z ^ (n + 1) / f (n + 1)) S) :
    ConvergesTo (eulerSeriesCF f z) S := by
  refine convergesTo_eulerSeriesCF_of_tendsto hf0 hfn ?_
  simp_rw [sum_Icc_one_eq_sum_range]; exact hS.tendsto_sum_nat

/-- Equivalence transformation scaling $a(n) \mapsto r(n) a(n)$ and
$b(n) \mapsto r(n) r(n + 1) b(n)$. -/
def equivTransformCF {K : Type*} [Mul K] (a b r : ℕ → K) : GenContFract K :=
  cohenCF (fun n ↦ r n * a n) (fun n ↦ r n * r (n + 1) * b n)
/-- Definitional unfolding of `equivTransformCF`. -/
theorem equivTransformCF_def {K : Type*} [Mul K] (a b r : ℕ → K) :
    equivTransformCF a b r = cohenCF (fun n ↦ r n * a n) (fun n ↦ r n * r (n + 1) * b n) := by rfl

/-- Scaling formula $p'(n) = (\prod_{k = 1}^n r(k)) p(n)$ for numerators of `equivTransformCF`. -/
theorem equivTransformCF_nums {K : Type*} [Field K] (a b : ℕ → K) {r : ℕ → K} (hr0 : r 0 = 1)
    (n : ℕ) :
    (equivTransformCF a b r).nums n = (∏ k ∈ Finset.Icc 1 n, r k) * (cohenCF a b).nums n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [equivTransformCF, hr0]
    · rw [equivTransformCF_def, cohenCF_nums_one, cohenCF_nums_one, Finset.Icc_self,
        Finset.prod_singleton, hr0]; ring
    · rw [equivTransformCF, cohenCF_nums_add_two]
      change (r (m + 2) * a (m + 2)) * (equivTransformCF a b r).nums (m + 1) +
          (r (m + 1) * r (m + 2) * b (m + 1)) * (equivTransformCF a b r).nums m =
        (∏ k ∈ Finset.Icc 1 (m + 2), r k) * (cohenCF a b).nums (m + 2)
      rw [ih (m + 1) (by omega), ih m (by omega), cohenCF_nums_add_two,
        prod_Icc_one_succ r (m + 1), prod_Icc_one_succ r m]; ring

/-- Scaling formula $q'(n) = (\prod_{k = 1}^n r(k)) q(n)$ for denominators of `equivTransformCF`. -/
theorem equivTransformCF_dens {K : Type*} [Field K] (a b r : ℕ → K) (n : ℕ) :
    (equivTransformCF a b r).dens n = (∏ k ∈ Finset.Icc 1 n, r k) * (cohenCF a b).dens n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [equivTransformCF]
    · simp [equivTransformCF]
    · rw [equivTransformCF, cohenCF_dens_add_two]
      change (r (m + 2) * a (m + 2)) * (equivTransformCF a b r).dens (m + 1) +
          (r (m + 1) * r (m + 2) * b (m + 1)) * (equivTransformCF a b r).dens m =
        (∏ k ∈ Finset.Icc 1 (m + 2), r k) * (cohenCF a b).dens (m + 2)
      rw [ih (m + 1) (by omega), ih m (by omega), cohenCF_dens_add_two,
        prod_Icc_one_succ r (m + 1), prod_Icc_one_succ r m]; ring

/-- Pointwise invariance of convergents under `equivTransformCF` when $r(0) = 1$ and $r(k) \neq 0$
for $1 \le k \le n$. -/
theorem equivTransformCF_convs_of_ne_zero {K : Type*} [Field K] (a b : ℕ → K) {r : ℕ → K}
    (hr0 : r 0 = 1) {n : ℕ} (hr : ∀ k : ℕ, 1 ≤ k → k ≤ n → r k ≠ 0) :
    (equivTransformCF a b r).convs n = (cohenCF a b).convs n := by
  have hprod : (∏ k ∈ Finset.Icc 1 n, r k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ hr k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  rw [GenContFract.conv_eq_num_div_den, equivTransformCF_nums a b hr0 n,
    equivTransformCF_dens a b r n, mul_div_mul_left _ _ hprod, ← GenContFract.conv_eq_num_div_den]

/-- Global invariance of convergents under `equivTransformCF` when $r(0) = 1$ and $r(n) \neq 0$
for $n \ge 1$. -/
theorem equivTransformCF_convs {K : Type*} [Field K] (a b : ℕ → K) {r : ℕ → K}
    (hr0 : r 0 = 1) (hr : ∀ n : ℕ, 1 ≤ n → r n ≠ 0) :
    (equivTransformCF a b r).convs = (cohenCF a b).convs :=
  funext fun _ ↦ equivTransformCF_convs_of_ne_zero a b hr0 fun k hk _ ↦ hr k hk

/-- Invariance of `ConvergesTo` under `equivTransformCF` when $r(0) = 1$ and $r(n) \neq 0$ for
$n \ge 1$. -/
theorem convergesTo_equivTransformCF_iff {K : Type*} [Field K] [TopologicalSpace K]
    (a b : ℕ → K) {r : ℕ → K} (hr0 : r 0 = 1) (hr : ∀ n : ℕ, 1 ≤ n → r n ≠ 0) {S : K} :
    ConvergesTo (equivTransformCF a b r) S ↔ ConvergesTo (cohenCF a b) S := by
  rw [convergesTo_iff, convergesTo_iff, equivTransformCF_convs a b hr0 hr]

/-! #### Introductory Continued Fractions -/

/-- Introductory continued fraction $\zeta(2) = [[0, 2n - 1], [2, n^4]]$. -/
theorem convergesTo_intro_zeta_two :
    ConvergesTo (polyCF (0 : ℝ) (2 * X - 1) 2 (X ^ 4)) (cohenZeta 2) := by
  let f : ℕ → ℝ := fun n ↦ -(n : ℝ) ^ 2 / 2
  have hfn : ∀ n : ℕ, 1 ≤ n → f n ≠ 0 := fun n hn ↦ by
    dsimp [f]; linarith [sq_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < n) : (0 : ℝ) < n)]
  have heuler : ConvergesTo (eulerSeriesCF f (-1)) (cohenZeta 2) := by
    refine convergesTo_eulerSeriesCF_of_tendsto (by simp [f]) hfn ?_
    have halt := (tendsto_alternating_sum_cohenZetaStar (by omega : 1 ≤ 2)).const_mul 2
    rw [cohenZetaStar_of_two_le le_rfl, show 2 * (((2 : ℝ) ^ (2 - 1) - 1) * cohenZeta 2 /
        (2 : ℝ) ^ (2 - 1)) = cohenZeta 2 by ring] at halt
    refine halt.congr fun N ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hn).1
    dsimp [f]; rw [pow_succ]; ring
  let r : ℕ → ℝ := fun n ↦ if n = 0 then 1 else -2
  have htrans : polyCF (0 : ℝ) (2 * X - 1) 2 (X ^ 4) =
      equivTransformCF (fun n ↦ if n = 0 then 0 else f n + (-1) * f (n - 1))
        (fun n ↦ if n = 0 then -1 else -(-1) * (f n) ^ 2) r := by
    rw [polyCF_def, seqCF_def, equivTransformCF_def]
    refine cohenCF_congr (fun n ↦ ?_) (fun n ↦ ?_)
    · rcases n with _ | _ | m
      · simp [r]
      · norm_num [r, f]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, r, f, eval_sub,
          eval_mul, eval_ofNat, eval_X, eval_one]; push_cast; ring
    · rcases n with _ | m
      · simp [r]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, r, f, eval_pow,
          eval_X]; ring
  rwa [htrans, convergesTo_equivTransformCF_iff _ _ rfl (fun n hn ↦ by simp [r, Nat.ne_of_gt hn])]

/-- Bidegree bound $(2, 4)$ for $\zeta(2) = [[0, 2n - 1], [2, n^4]]$. -/
theorem hasBidegreeAtMost_intro_zeta_two :
    HasBidegreeAtMost (polyCF (0 : ℝ) (2 * X - 1) 2 (X ^ 4)) 2 4 :=
  hasBidegreeAtMost_polyCF 0 2 (by compute_degree!) (by compute_degree!)

/-- Trivial continued fraction $\zeta(k) = [[0, n^k + (n - 1)^k], [1, -n^{2k}]]$ for $k \ge 2$. -/
theorem convergesTo_trivial_cohenZeta {k : ℕ} (hk : 2 ≤ k) :
    ConvergesTo (polyCF (0 : ℝ) (X ^ k + (X - 1) ^ k) 1 (-X ^ (2 * k))) (cohenZeta k) := by
  let f : ℕ → ℝ := fun n ↦ (n : ℝ) ^ k
  have hf0 : f 0 = 0 := by simp [f, zero_pow (by omega : k ≠ 0)]
  have hfn : ∀ n : ℕ, 1 ≤ n → f n ≠ 0 := fun n hn ↦ pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))
  have heq : polyCF (0 : ℝ) (X ^ k + (X - 1) ^ k) 1 (-X ^ (2 * k)) = eulerSeriesCF f 1 := by
    rw [polyCF_def, seqCF_def, eulerSeriesCF_def, seqCF_def]
    refine cohenCF_congr (fun n ↦ ?_) (fun n ↦ ?_)
    · rcases n with _ | m
      · rfl
      · simp [f]
    · rcases n with _ | m
      · rfl
      · simp [f, pow_mul, mul_comm 2 k]
  rw [heq]
  exact convergesTo_eulerSeriesCF_of_hasSum hf0 hfn (by simpa [f] using hasSum_cohenZeta hk)

/-- Bidegree $(k, 2k)$ bound for the trivial $\zeta(k)$ continued fraction. -/
theorem hasBidegreeAtMost_trivial_cohenZeta (k : ℕ) :
    HasBidegreeAtMost (polyCF (0 : ℝ) (X ^ k + (X - 1) ^ k) 1 (-X ^ (2 * k))) k (2 * k) := by
  refine hasBidegreeAtMost_polyCF 0 1 ?_ (by rw [natDegree_neg, natDegree_X_pow])
  refine (natDegree_add_le _ _).trans (max_le (natDegree_X_pow k).le ?_)
  have h1 : (X - 1 : Polynomial ℝ).natDegree ≤ 1 := by compute_degree!
  exact natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left k h1)

/-- Rational-entry continued fraction for $\zeta(2) + \zeta(3)$ from Euler's series transformation
applied to $f(n) = n^3 / (n + 1)$. -/
theorem convergesTo_zeta_two_add_zeta_three_seqCF :
    ConvergesTo
      (seqCF (0 : ℝ) (fun n : ℕ ↦ (n : ℝ) ^ 3 / ((n : ℝ) + 1) + ((n : ℝ) - 1) ^ 3 / (n : ℝ))
        1 (fun n : ℕ ↦ -(n : ℝ) ^ 6 / ((n : ℝ) + 1) ^ 2))
      (cohenZeta 2 + cohenZeta 3) := by
  let f : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 3 / ((n : ℝ) + 1)
  have hfn : ∀ n : ℕ, 1 ≤ n → f n ≠ 0 := fun n hn ↦
    div_ne_zero (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (by omega))) (by positivity)
  have heq : seqCF (0 : ℝ) (fun n : ℕ ↦ (n : ℝ) ^ 3 / ((n : ℝ) + 1) + ((n : ℝ) - 1) ^ 3 / (n : ℝ))
      1 (fun n : ℕ ↦ -(n : ℝ) ^ 6 / ((n : ℝ) + 1) ^ 2) = eulerSeriesCF f 1 := by
    rw [eulerSeriesCF_def, seqCF_def, seqCF_def]
    refine cohenCF_congr (fun n ↦ ?_) (fun n ↦ ?_)
    · rcases n with _ | _ | m
      · rfl
      · simp [f]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, f, one_mul]
        push_cast; ring
    · rcases n with _ | m
      · rfl
      · have hm1 : ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, f]
        field_simp [hm1]
  rw [heq]
  refine convergesTo_eulerSeriesCF_of_hasSum (by simp [f]) hfn ?_
  refine ((hasSum_cohenZeta (le_rfl : 2 ≤ 2)).add (hasSum_cohenZeta (by omega : 2 ≤ 3))).congr_fun
    fun m ↦ ?_
  have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  dsimp [f]; field_simp [hm0]; ring

/-- Polynomial continued fraction
$\zeta(2) + \zeta(3) = [[0, 2n^4 - 2n^3 + 2n - 1], [2, -(n^8 + 2n^7)]]$. -/
theorem convergesTo_zeta_two_add_zeta_three_polyCF :
    ConvergesTo (polyCF (0 : ℝ) (2 * X ^ 4 - 2 * X ^ 3 + 2 * X - 1) 2 (-(X ^ 8 + 2 * X ^ 7)))
      (cohenZeta 2 + cohenZeta 3) := by
  let r : ℕ → ℝ := fun n ↦ if n = 0 then 1 else (n : ℝ) ^ 2 + (n : ℝ)
  have htrans : polyCF (0 : ℝ) (2 * X ^ 4 - 2 * X ^ 3 + 2 * X - 1) 2 (-(X ^ 8 + 2 * X ^ 7)) =
      equivTransformCF
        (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else
          (n : ℝ) ^ 3 / ((n : ℝ) + 1) + ((n : ℝ) - 1) ^ 3 / (n : ℝ))
        (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else -(n : ℝ) ^ 6 / ((n : ℝ) + 1) ^ 2) r := by
    rw [polyCF_def, seqCF_def, equivTransformCF_def]
    refine cohenCF_congr (fun n ↦ ?_) (fun n ↦ ?_)
    · rcases n with _ | m
      · simp [r]
      · have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hm1 : ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, r, eval_sub,
          eval_add, eval_mul, eval_ofNat, eval_pow, eval_X, eval_one]; field_simp [hm0, hm1]; ring
    · rcases n with _ | m
      · norm_num [r]
      · have hm1 : ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, r, eval_neg,
          eval_add, eval_mul, eval_ofNat, eval_pow, eval_X]; field_simp [hm1]; push_cast; ring
  rw [htrans, convergesTo_equivTransformCF_iff _ _ rfl (fun n hn ↦ by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    dsimp [r]; split_ifs <;> first | omega | positivity)]
  exact convergesTo_zeta_two_add_zeta_three_seqCF

/-! #### Rational Periods and Prototypical Bidegree $(k, 2k)$ Continued Fractions -/

/-- A real number $S$ is a rational period of exact degree $k$ if $S$ is the ordered sum
$\sum_{n \ge 1} \chi(n) P(n) / Q(n)$ for a periodic $\chi : \mathbb{N} \to \mathbb{Q}$ of period
$M > 0$ and coprime $P, Q \in \mathbb{Q}[X]$ with $Q \neq 0$, $\deg Q = k$, and $Q(n) \neq 0$ for
$n \ge 1$. -/
def IsRationalPeriod (k : ℕ) (S : ℝ) : Prop :=
  ∃ (M : ℕ) (_ : 0 < M) (χ : ℕ → ℚ) (P Q : Polynomial ℚ),
    Function.Periodic χ M ∧ Q ≠ 0 ∧ IsCoprime P Q ∧ Q.natDegree = k ∧
      (∀ n : ℕ, 1 ≤ n → Q.eval (n : ℚ) ≠ 0) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, ((χ n * (P.eval (n : ℚ) / Q.eval (n : ℚ)) : ℚ) : ℝ))
        Filter.atTop (nhds S)
/-- Definitional unfolding of `IsRationalPeriod`. -/
theorem isRationalPeriod_def (k : ℕ) (S : ℝ) :
    IsRationalPeriod k S =
      ∃ (M : ℕ) (_ : 0 < M) (χ : ℕ → ℚ) (P Q : Polynomial ℚ),
        Function.Periodic χ M ∧ Q ≠ 0 ∧ IsCoprime P Q ∧ Q.natDegree = k ∧
          (∀ n : ℕ, 1 ≤ n → Q.eval (n : ℚ) ≠ 0) ∧
          Filter.Tendsto
            (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, ((χ n * (P.eval (n : ℚ) / Q.eval (n : ℚ)) : ℚ) : ℝ))
            Filter.atTop (nhds S) := by rfl
theorem isRationalPeriod_iff {k : ℕ} {S : ℝ} :
    IsRationalPeriod k S ↔
      ∃ (M : ℕ) (_ : 0 < M) (χ : ℕ → ℚ) (P Q : Polynomial ℚ),
        Function.Periodic χ M ∧ Q ≠ 0 ∧ IsCoprime P Q ∧ Q.natDegree = k ∧
          (∀ n : ℕ, 1 ≤ n → Q.eval (n : ℚ) ≠ 0) ∧
          Filter.Tendsto
            (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, ((χ n * (P.eval (n : ℚ) / Q.eval (n : ℚ)) : ℚ) : ℝ))
            Filter.atTop (nhds S) := by rfl

/-- A real number $S$ is a rational period of degree at most $k$ if $S$ is a rational period of
some degree $d \le k$. -/
def IsRationalPeriodLe (k : ℕ) (S : ℝ) : Prop := ∃ d ≤ k, IsRationalPeriod d S
/-- Definitional unfolding of `IsRationalPeriodLe`. -/
theorem isRationalPeriodLe_def (k : ℕ) (S : ℝ) :
    IsRationalPeriodLe k S = ∃ d ≤ k, IsRationalPeriod d S := by rfl
theorem isRationalPeriodLe_iff {k : ℕ} {S : ℝ} :
    IsRationalPeriodLe k S ↔ ∃ d ≤ k, IsRationalPeriod d S := by rfl
/-- Every rational period of degree $k$ is a rational period of degree at most $k$. -/
theorem IsRationalPeriod.isRationalPeriodLe {k : ℕ} {S : ℝ} (h : IsRationalPeriod k S) :
    IsRationalPeriodLe k S := ⟨k, le_rfl, h⟩
/-- Monotonicity of `IsRationalPeriodLe` in the degree bound. -/
theorem IsRationalPeriodLe.mono {k k' : ℕ} {S : ℝ} (h : IsRationalPeriodLe k S) (hk : k ≤ k') :
    IsRationalPeriodLe k' S := by obtain ⟨d, hd, hS⟩ := h; exact ⟨d, hd.trans hk, hS⟩

/-- Dividing out `EuclideanDomain.gcd P Q` in `Polynomial ℚ` shows that any convergent periodic
rational-function series with `Q ≠ 0`, `Q.natDegree ≤ k`, and `Q.eval n ≠ 0` for $n \ge 1$ defines
a rational period of degree at most $k$, without requiring `IsCoprime P Q` in advance. -/
theorem isRationalPeriodLe_of_series {k : ℕ} {S : ℝ} {M : ℕ} (hM : 0 < M) {χ : ℕ → ℚ}
    (hper : Function.Periodic χ M) {P Q : Polynomial ℚ} (hQ0 : Q ≠ 0) (hdeg : Q.natDegree ≤ k)
    (hQeval : ∀ n : ℕ, 1 ≤ n → Q.eval (n : ℚ) ≠ 0)
    (htend : Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, ((χ n * (P.eval (n : ℚ) / Q.eval (n : ℚ)) : ℚ) : ℝ))
      Filter.atTop (nhds S)) :
    IsRationalPeriodLe k S := by
  classical
  let g : Polynomial ℚ := EuclideanDomain.gcd P Q
  have hg0 : g ≠ 0 := fun hg ↦ hQ0 ((EuclideanDomain.gcd_eq_zero_iff.mp hg).2)
  let P' : Polynomial ℚ := P / g
  let Q' : Polynomial ℚ := Q / g
  have hP_eq : g * P' = P := EuclideanDomain.mul_div_cancel' hg0 (EuclideanDomain.gcd_dvd_left P Q)
  have hQ_eq : g * Q' = Q := EuclideanDomain.mul_div_cancel' hg0 (EuclideanDomain.gcd_dvd_right P Q)
  have hQ'0 : Q' ≠ 0 := fun h0 ↦ hQ0 (by rw [← hQ_eq, h0, mul_zero])
  have hcop : IsCoprime P' Q' := by
    refine ⟨EuclideanDomain.gcdA P Q, EuclideanDomain.gcdB P Q, mul_left_cancel₀ hg0 ?_⟩
    calc g * (EuclideanDomain.gcdA P Q * P' + EuclideanDomain.gcdB P Q * Q')
        = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q := by
          rw [← hP_eq, ← hQ_eq]; ring
      _ = g * 1 := by rw [← EuclideanDomain.gcd_eq_gcd_ab P Q, mul_one]
  have hdeg' : Q'.natDegree ≤ k := by
    have := Polynomial.natDegree_mul hg0 hQ'0; rw [hQ_eq] at this; omega
  refine ⟨Q'.natDegree, hdeg', M, hM, χ, P', Q', hper, hQ'0, hcop, rfl, fun n hn h0 ↦
    hQeval n hn (by rw [← hQ_eq, Polynomial.eval_mul, h0, mul_zero]), ?_⟩
  refine htend.congr fun N ↦ Finset.sum_congr rfl fun n hn ↦ ?_
  have hgn : g.eval (n : ℚ) ≠ 0 := fun h0 ↦
    hQeval n (Finset.mem_Icc.mp hn).1 (by rw [← hQ_eq, Polynomial.eval_mul, h0, zero_mul])
  rw [← hP_eq, ← hQ_eq, Polynomial.eval_mul, Polynomial.eval_mul, mul_div_mul_left _ _ hgn]

/-- The $\mathbb{Q}$-subspace of $\mathbb{R}$ spanned by rational periods of degree $\le k$. -/
noncomputable def rationalPeriodSpan (k : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ {S : ℝ | IsRationalPeriodLe k S}
/-- Definitional unfolding of `rationalPeriodSpan`. -/
theorem rationalPeriodSpan_def (k : ℕ) :
    rationalPeriodSpan k = Submodule.span ℚ {S : ℝ | IsRationalPeriodLe k S} := by rfl
/-- Every rational period of degree $\le k$ belongs to `rationalPeriodSpan k`. -/
theorem mem_rationalPeriodSpan_of_isRationalPeriodLe {k : ℕ} {S : ℝ}
    (h : IsRationalPeriodLe k S) : S ∈ rationalPeriodSpan k := Submodule.subset_span h

/-- $\log 2$ is a rational period of degree $1$. -/
theorem isRationalPeriod_one_log_two : IsRationalPeriod 1 (Real.log 2) := by
  refine ⟨2, zero_lt_two, fun n ↦ if n % 2 = 1 then 1 else -1, 1, X,
    fun n ↦ by simp [Nat.add_mod_right], X_ne_zero, isCoprime_one_left, natDegree_X,
    fun n hn ↦ by simpa using (by positivity : (n : ℚ) ≠ 0), ?_⟩
  simpa using (tendsto_alternating_sum_cohenZetaStar (le_rfl : 1 ≤ 1)).congr fun N ↦
    Finset.sum_congr rfl fun n hn ↦ by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
      · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
        have hodd : Odd (n - 1) := ⟨k - 1, by omega⟩
        simp [hmod, hodd.neg_one_pow, neg_div]
      · obtain ⟨k, hk⟩ := Nat.odd_iff.mpr hmod
        have heven : Even (n - 1) := ⟨k, by omega⟩
        simp [hmod, heven.neg_one_pow]

/-- $\pi$ is a rational period of degree $1$ via Leibniz's series
$\pi = \sum_{n \ge 1} 4\chi_{-4}(n) / n$. -/
theorem isRationalPeriod_one_pi : IsRationalPeriod 1 Real.pi := by
  refine ⟨4, by omega, fun n ↦ 4 * (ZMod.χ₄ n : ℚ), 1, X,
    fun n ↦ by dsimp; rw [ZMod.χ₄_nat_mod_four (n + 4), ZMod.χ₄_nat_mod_four n, Nat.add_mod_right],
    X_ne_zero, isCoprime_one_left, natDegree_X,
    fun n hn ↦ by simpa using (by positivity : (n : ℚ) ≠ 0), ?_⟩
  have hpi : Filter.Tendsto
      (fun k : ℕ ↦ ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * (4 / (2 * (i : ℝ) + 1)))
      Filter.atTop (nhds Real.pi) := by
    have h := Real.tendsto_sum_pi_div_four.const_mul 4
    rw [show 4 * (Real.pi / 4) = Real.pi by ring] at h
    exact h.congr fun k ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiv : Filter.Tendsto (fun N : ℕ ↦ (N + 1) / 2) Filter.atTop Filter.atTop :=
    (Nat.tendsto_div_const_atTop two_ne_zero).comp (tendsto_add_atTop_nat 1)
  refine (hpi.comp hdiv).congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  refine (Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl).trans
    ((sum_Icc_chi4_mul (fun n : ℕ ↦ 4 / (n : ℝ)) N).symm.trans ?_)
  exact Finset.sum_congr rfl fun n _ ↦ by simp only [eval_one, eval_X]; push_cast; ring

/-- For every integer $k \ge 2$, $\zeta(k)$ (`cohenZeta k`) is a rational period of degree $k$. -/
theorem isRationalPeriod_cohenZeta {k : ℕ} (hk : 2 ≤ k) :
    IsRationalPeriod k (cohenZeta k) :=
  ⟨1, Nat.one_pos, fun _ ↦ 1, 1, X ^ k, fun _ ↦ rfl, pow_ne_zero k X_ne_zero,
    isCoprime_one_left, natDegree_X_pow k,
    fun n hn ↦ by simpa using pow_ne_zero k (by positivity : (n : ℚ) ≠ 0),
    (tendsto_sum_Icc_cohenZeta hk).congr fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp⟩

/-- Catalan's constant $G = L(\chi_{-4}, 2)$ is a rational period of degree $2$. -/
theorem isRationalPeriod_two_catalanConstant : IsRationalPeriod 2 catalanConstant :=
  ⟨4, by omega, fun n ↦ (ZMod.χ₄ n : ℚ), 1, X ^ 2,
    fun n ↦ by dsimp; rw [ZMod.χ₄_nat_mod_four (n + 4), ZMod.χ₄_nat_mod_four n, Nat.add_mod_right],
    pow_ne_zero 2 X_ne_zero, isCoprime_one_left, natDegree_X_pow 2,
    fun n hn ↦ by simpa using pow_ne_zero 2 (by positivity : (n : ℚ) ≠ 0),
    (dirichlet_LFunction_two_real oddCharModFour (fun n ↦ (ZMod.χ₄ n : ℝ))
      fun n _ ↦ by simp [oddCharModFour_natCast]).2.congr fun _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by simp only [eval_one, eval_pow, eval_X]; push_cast; ring⟩

/-- $G_3 = L(\chi_{-3}, 2)$ is a rational period of degree $2$. -/
theorem isRationalPeriod_two_g3Constant : IsRationalPeriod 2 g3Constant :=
  ⟨3, by omega, chi3Rat, 1, X ^ 2, fun n ↦ by simp [chi3Rat, Nat.add_mod_right],
    pow_ne_zero 2 X_ne_zero, isCoprime_one_left, natDegree_X_pow 2,
    fun n hn ↦ by simpa using pow_ne_zero 2 (by positivity : (n : ℚ) ≠ 0),
    (dirichlet_LFunction_two_real DirichletCharacter.oddCharModThree (fun n ↦ (chi3Rat n : ℝ))
      fun n _ ↦ by simp [oddCharModThree_eq_chi3Rat]).2.congr fun _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by simp only [eval_one, eval_pow, eval_X]; push_cast; ring⟩

/-! #### Prototypical Bidegree $(k, 2k)$ Examples -/

/-- Unconditional absolute summability of $1 / P(n)$ for any $P \in \mathbb{R}[X]$ with
`2 ≤ P.natDegree`. -/
theorem summable_one_div_poly_eval {P : Polynomial ℝ} (hk : 2 ≤ P.natDegree) :
    Summable (fun n : ℕ ↦ 1 / P.eval (n : ℝ)) := by
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hk; omega
  let k := P.natDegree
  let c := P.leadingCoeff
  have hc : 0 < |c| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hP0)
  let B : ℝ := ∑ i ∈ Finset.range k, |P.coeff i|
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * B / |c|)
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 / |c|)) ?_
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_right hn
  have hnN : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_left hn
  have hBc : 2 * B ≤ (n : ℝ) * |c| := ((div_lt_iff₀ hc).mp (lt_of_lt_of_le hN₀ hnN)).le
  have hk_pow : (n : ℝ) ^ (k - 1) * (n : ℝ) = (n : ℝ) ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hn_abs : ∀ m : ℕ, |(n : ℝ) ^ m| = (n : ℝ) ^ m := fun m ↦
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n) m)
  have hrem : |P.eval (n : ℝ) - c * (n : ℝ) ^ k| ≤ B * (n : ℝ) ^ (k - 1) := by
    have heval : P.eval (n : ℝ) - c * (n : ℝ) ^ k =
        ∑ i ∈ Finset.range k, P.coeff i * (n : ℝ) ^ i := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree]; ring
    rw [heval, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [abs_mul, hn_abs]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hn1 (by have := Finset.mem_range.mp hi; omega)) (abs_nonneg _)
  have htri : |c| * (n : ℝ) ^ k ≤ |P.eval (n : ℝ)| + |P.eval (n : ℝ) - c * (n : ℝ) ^ k| := by
    have h := abs_sub_le (c * (n : ℝ) ^ k) (P.eval (n : ℝ)) 0
    rw [sub_zero, sub_zero, abs_mul, hn_abs, abs_sub_comm] at h
    linarith
  have hP_lb : (|c| / 2) * (n : ℝ) ^ 2 ≤ |P.eval (n : ℝ)| := by
    have h1 : B * (n : ℝ) ^ (k - 1) ≤ (|c| / 2) * (n : ℝ) ^ k := by
      calc B * (n : ℝ) ^ (k - 1) ≤ ((n : ℝ) * |c| / 2) * (n : ℝ) ^ (k - 1) :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (Nat.cast_nonneg n) _)
        _ = (|c| / 2) * (n : ℝ) ^ k := by rw [← hk_pow]; ring
    nlinarith [pow_le_pow_right₀ hn1 hk]
  rw [norm_div, norm_one, Real.norm_eq_abs]
  exact (one_div_le_one_div_of_le (by positivity) hP_lb).trans_eq (by ring)

private lemma summable_one_div_poly_eval_succ {P : Polynomial ℝ} (hk : 2 ≤ P.natDegree) :
    Summable (fun n : ℕ ↦ 1 / P.eval ((n + 1 : ℕ) : ℝ)) :=
  (summable_nat_add_iff 1).mpr (summable_one_div_poly_eval hk)

private lemma natDegree_comp_X_sub_one_le (P : Polynomial ℝ) :
    (P.comp (X - 1)).natDegree ≤ P.natDegree := by
  have h1 : (X - 1 : Polynomial ℝ).natDegree ≤ 1 := by compute_degree!
  exact natDegree_comp_le.trans (by simpa using Nat.mul_le_mul_left P.natDegree h1)

/-- Bidegree $(k, 2k)$ bound for `polyCF 0 (P + P.comp (X - 1)) 1 (-P ^ 2)` (`P.natDegree = k`). -/
theorem hasBidegreeAtMost_prototypical_pos {P : Polynomial ℝ} {k : ℕ} (hdeg : P.natDegree = k) :
    HasBidegreeAtMost (polyCF 0 (P + P.comp (X - 1)) 1 (-P ^ 2)) k (2 * k) :=
  hasBidegreeAtMost_polyCF 0 1
    ((natDegree_add_le _ _).trans (max_le hdeg.le ((natDegree_comp_X_sub_one_le P).trans hdeg.le)))
    (by rw [natDegree_neg]; exact natDegree_pow_le.trans (by rw [hdeg]))

/-- Bidegree $(k, 2k)$ bound for `polyCF 0 (P - P.comp (X - 1)) 1 (P ^ 2)` (`P.natDegree = k`). -/
theorem hasBidegreeAtMost_prototypical_alt {P : Polynomial ℝ} {k : ℕ} (hdeg : P.natDegree = k) :
    HasBidegreeAtMost (polyCF 0 (P - P.comp (X - 1)) 1 (P ^ 2)) k (2 * k) :=
  hasBidegreeAtMost_polyCF 0 1
    ((natDegree_sub_le _ _).trans (max_le hdeg.le ((natDegree_comp_X_sub_one_le P).trans hdeg.le)))
    (natDegree_pow_le.trans (by rw [hdeg]))

private lemma prototypical_gen_convs {P : Polynomial ℝ}
    (hP : ∀ n : ℕ, 1 ≤ n → P.eval (n : ℝ) ≠ 0) (ε c₀ : ℝ) {S : ℝ}
    (hS : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, ε ^ (n - 1) / P.eval (n : ℝ))
      Filter.atTop (nhds S))
    (hden : 1 + ε * c₀ * S ≠ 0) :
    ConvergesTo (polyCF2 0 (P.eval 1 + ε * c₀) (P + C ε * P.comp (X - 1)) 1 (-C ε * P ^ 2))
      (S / (1 + ε * c₀ * S)) := by
  let g := polyCF2 0 (P.eval 1 + ε * c₀) (P + C ε * P.comp (X - 1)) 1 (-C ε * P ^ 2)
  have hrec : ∀ N : ℕ,
      g.nums N = (∏ k ∈ Finset.Icc 1 N, P.eval (k : ℝ)) *
          (∑ k ∈ Finset.Icc 1 N, ε ^ (k - 1) / P.eval (k : ℝ)) ∧
        g.dens N = (∏ k ∈ Finset.Icc 1 N, P.eval (k : ℝ)) *
          (1 + ε * c₀ * ∑ k ∈ Finset.Icc 1 N, ε ^ (k - 1) / P.eval (k : ℝ)) := fun N ↦ by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      rcases N with _ | _ | m
      · simp [g]
      · have hP1 : P.eval 1 ≠ 0 := by simpa using hP 1 le_rfl
        have hIcc : Finset.Icc 1 1 = {1} := rfl
        refine ⟨?_, ?_⟩
        · rw [show g.nums 1 = _ from polyCF2_nums_one .., hIcc]
          simp only [mul_zero, zero_add, Finset.prod_singleton, Finset.sum_singleton, Nat.cast_one,
            tsub_self, pow_zero, one_div]
          exact (mul_inv_cancel₀ hP1).symm
        · rw [show g.dens 1 = P.eval 1 + ε * c₀ from polyCF2_dens_one .., hIcc]
          simp only [Finset.prod_singleton, Finset.sum_singleton, Nat.cast_one, tsub_self, pow_zero]
          field_simp [hP1]
      · obtain ⟨hn1, hd1⟩ := ih (m + 1) (by omega)
        obtain ⟨hn0, hd0⟩ := ih m (by omega)
        have hPm1 : P.eval ((m + 1 : ℕ) : ℝ) ≠ 0 := hP (m + 1) (by omega)
        have hPm2 : P.eval ((m + 2 : ℕ) : ℝ) ≠ 0 := hP (m + 2) (by omega)
        have hsub : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        have hpow : ε ^ (m + 2 - 1) = ε * ε ^ (m + 1 - 1) := by simp [pow_succ']
        constructor
        · rw [show g.nums (m + 2) = _ from polyCF2_nums_add_two .., hn1, hn0,
            prod_Icc_one_succ (fun k : ℕ ↦ P.eval (k : ℝ)) (m + 1),
            prod_Icc_one_succ (fun k : ℕ ↦ P.eval (k : ℝ)) m,
            Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2),
            Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), hpow]
          simp only [eval_add, eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_one, eval_neg,
            eval_pow, hsub]; field_simp [hPm1, hPm2]; ring
        · rw [show g.dens (m + 2) = _ from polyCF2_dens_add_two .., hd1, hd0,
            prod_Icc_one_succ (fun k : ℕ ↦ P.eval (k : ℝ)) (m + 1),
            prod_Icc_one_succ (fun k : ℕ ↦ P.eval (k : ℝ)) m,
            Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2),
            Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), hpow]
          simp only [eval_add, eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_one, eval_neg,
            eval_pow, hsub]; field_simp [hPm1, hPm2]; ring
  have hden_lim := (tendsto_const_nhds (x := (1 : ℝ))).add (hS.const_mul (ε * c₀))
  refine (hS.div hden_lim hden).congr fun N ↦ ?_
  obtain ⟨hnN, hdN⟩ := hrec N
  have hprod : (∏ k ∈ Finset.Icc 1 N, P.eval (k : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ hP k (Finset.mem_Icc.mp hk).1
  change (∑ n ∈ Finset.Icc 1 N, ε ^ (n - 1) / P.eval (n : ℝ)) /
      (1 + ε * c₀ * ∑ n ∈ Finset.Icc 1 N, ε ^ (n - 1) / P.eval (n : ℝ)) = _
  rw [GenContFract.conv_eq_num_div_den, hnN, hdN, mul_div_mul_left _ _ hprod]

private lemma polyCF_eq_polyCF2_prototypical (P : Polynomial ℝ) (ε : ℝ) :
    polyCF 0 (P + C ε * P.comp (X - 1)) 1 (-C ε * P ^ 2) =
      polyCF2 0 (P.eval 1 + ε * P.eval 0) (P + C ε * P.comp (X - 1)) 1 (-C ε * P ^ 2) := by
  rw [polyCF_def, seqCF_def, polyCF2_def]
  refine cohenCF_congr (fun n ↦ ?_) (fun _ ↦ rfl)
  rcases n with _ | _ | _ <;> simp [eval_comp]

/-- With $a(1) = P(1)$, `polyCF2 0 (P.eval 1) (P + P.comp (X - 1)) 1 (-P ^ 2)` converges to $S$
whenever $\sum_{n = 1}^N 1 / P(n) \to S$ and $P(n) \neq 0$ for $n \ge 1$. -/
theorem convergesTo_prototypical_polyCF2_pos {P : Polynomial ℝ}
    (hP : ∀ n : ℕ, 1 ≤ n → P.eval (n : ℝ) ≠ 0) {S : ℝ}
    (hS : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, 1 / P.eval (n : ℝ)) Filter.atTop
      (nhds S)) :
    ConvergesTo (polyCF2 0 (P.eval 1) (P + P.comp (X - 1)) 1 (-P ^ 2)) S := by
  simpa using prototypical_gen_convs hP 1 0 (by simpa using hS) (by simp)

/-- With $a(1) = P(1)$, `polyCF2 0 (P.eval 1) (P - P.comp (X - 1)) 1 (P ^ 2)` converges to $S$
whenever $\sum_{n = 1}^N (-1)^{n - 1} / P(n) \to S$ and $P(n) \neq 0$ for $n \ge 1$. -/
theorem convergesTo_prototypical_polyCF2_alt {P : Polynomial ℝ}
    (hP : ∀ n : ℕ, 1 ≤ n → P.eval (n : ℝ) ≠ 0) {S : ℝ}
    (hS : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) / P.eval (n : ℝ))
      Filter.atTop (nhds S)) :
    ConvergesTo (polyCF2 0 (P.eval 1) (P - P.comp (X - 1)) 1 (P ^ 2)) S := by
  simpa [sub_eq_add_neg] using prototypical_gen_convs hP (-1) 0 hS (by simp)

/-- Exact limit formula for `polyCF 0 (P + P.comp (X - 1)) 1 (-P ^ 2)` whenever
$1 + P(0) S \neq 0$. -/
theorem convergesTo_prototypical_pos {P : Polynomial ℝ}
    (hP : ∀ n : ℕ, 1 ≤ n → P.eval (n : ℝ) ≠ 0) {S : ℝ}
    (hS : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, 1 / P.eval (n : ℝ)) Filter.atTop
      (nhds S))
    (hden : 1 + P.eval 0 * S ≠ 0) :
    ConvergesTo (polyCF 0 (P + P.comp (X - 1)) 1 (-P ^ 2)) (S / (1 + P.eval 0 * S)) := by
  have h := prototypical_gen_convs hP 1 (P.eval 0) (by simpa using hS) (by simpa using hden)
  rw [← polyCF_eq_polyCF2_prototypical] at h; simpa using h

/-- When $P(0) = 0$, `polyCF 0 (P + P.comp (X - 1)) 1 (-P ^ 2)` converges to
$S = \sum_{n \ge 1} 1 / P(n)$. -/
theorem convergesTo_prototypical_pos_of_eval_zero {P : Polynomial ℝ} (hP0 : P.eval 0 = 0)
    (hP : ∀ n : ℕ, 1 ≤ n → P.eval (n : ℝ) ≠ 0) {S : ℝ}
    (hS : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, 1 / P.eval (n : ℝ)) Filter.atTop
      (nhds S)) :
    ConvergesTo (polyCF 0 (P + P.comp (X - 1)) 1 (-P ^ 2)) S := by
  simpa [hP0] using convergesTo_prototypical_pos hP hS (by simp [hP0])

/-- Exact limit formula for `polyCF 0 (P - P.comp (X - 1)) 1 (P ^ 2)` whenever
$1 - P(0) S \neq 0$. -/
theorem convergesTo_prototypical_alt {P : Polynomial ℝ}
    (hP : ∀ n : ℕ, 1 ≤ n → P.eval (n : ℝ) ≠ 0) {S : ℝ}
    (hS : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) / P.eval (n : ℝ))
      Filter.atTop (nhds S))
    (hden : 1 - P.eval 0 * S ≠ 0) :
    ConvergesTo (polyCF 0 (P - P.comp (X - 1)) 1 (P ^ 2)) (S / (1 - P.eval 0 * S)) := by
  have h := prototypical_gen_convs hP (-1) (P.eval 0) hS (by simpa [sub_eq_add_neg] using hden)
  rw [← polyCF_eq_polyCF2_prototypical] at h; simpa [sub_eq_add_neg] using h

/-- When $P(0) = 0$, `polyCF 0 (P - P.comp (X - 1)) 1 (P ^ 2)` converges to
$S = \sum_{n \ge 1} (-1)^{n - 1} / P(n)$. -/
theorem convergesTo_prototypical_alt_of_eval_zero {P : Polynomial ℝ} (hP0 : P.eval 0 = 0)
    (hP : ∀ n : ℕ, 1 ≤ n → P.eval (n : ℝ) ≠ 0) {S : ℝ}
    (hS : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) / P.eval (n : ℝ))
      Filter.atTop (nhds S)) :
    ConvergesTo (polyCF 0 (P - P.comp (X - 1)) 1 (P ^ 2)) S := by
  simpa [hP0] using convergesTo_prototypical_alt hP hS (by simp [hP0])

/-- Concrete witness at $P(X) = X^2 + 1$ ($\deg P = 2$, $P(n) \neq 0$ for $n \ge 1$,
$P(0) = 1 \neq 0$) showing `polyCF 0 (P + P.comp (X - 1)) 1 (-P ^ 2)` converges to
$S / (1 + S) \neq S$ while `polyCF2 0 (P.eval 1) (P + P.comp (X - 1)) 1 (-P ^ 2)` converges to
$S = \sum_{n \ge 1} 1 / (n^2 + 1)$. -/
theorem prototypical_polyCF_ne_tsum_example :
    ∃ (P : Polynomial ℝ) (S : ℝ),
      P = X ^ 2 + 1 ∧ P.natDegree = 2 ∧ (∀ n : ℕ, 1 ≤ n → P.eval (n : ℝ) ≠ 0) ∧
        HasSum (fun n : ℕ ↦ 1 / P.eval ((n + 1 : ℕ) : ℝ)) S ∧
        ConvergesTo (polyCF2 0 (P.eval 1) (P + P.comp (X - 1)) 1 (-P ^ 2)) S ∧
        ConvergesTo (polyCF 0 (P + P.comp (X - 1)) 1 (-P ^ 2)) (S / (1 + S)) ∧
        ¬ ConvergesTo (polyCF 0 (P + P.comp (X - 1)) 1 (-P ^ 2)) S := by
  let P : Polynomial ℝ := X ^ 2 + 1
  have hdeg : P.natDegree = 2 := by dsimp [P]; compute_degree!
  have hP : ∀ n : ℕ, 1 ≤ n → P.eval (n : ℝ) ≠ 0 := fun _ _ ↦ by
    dsimp [P]; simp only [eval_add, eval_pow, eval_X, eval_one]; positivity
  have hhas := (summable_one_div_poly_eval_succ (P := P) (by rw [hdeg])).hasSum
  set S : ℝ := ∑' n : ℕ, 1 / P.eval ((n + 1 : ℕ) : ℝ)
  have hS_pos : 0 < S := pos_of_hasSum hhas
    (fun _ ↦ by dsimp [P]; simp only [eval_add, eval_pow, eval_X, eval_one]; positivity)
    (by norm_num [P])
  have htend : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, 1 / P.eval (n : ℝ))
      Filter.atTop (nhds S) := by simp_rw [sum_Icc_one_eq_sum_range]; exact hhas.tendsto_sum_nat
  have hP0 : P.eval 0 = 1 := by simp [P]
  have hconv_poly : ConvergesTo (polyCF 0 (P + P.comp (X - 1)) 1 (-P ^ 2)) (S / (1 + S)) := by
    simpa [hP0] using convergesTo_prototypical_pos hP htend (by rw [hP0, one_mul]; linarith)
  refine ⟨P, S, rfl, hdeg, hP, hhas, convergesTo_prototypical_polyCF2_pos hP htend,
    hconv_poly, fun hbad ↦ ?_⟩
  have hmul : S = S * (1 + S) := (div_eq_iff (by linarith : (1 : ℝ) + S ≠ 0)).mp
    (hconv_poly.unique hbad)
  nlinarith [sq_pos_of_pos hS_pos]

end Papers.arxiv_2212_01095
