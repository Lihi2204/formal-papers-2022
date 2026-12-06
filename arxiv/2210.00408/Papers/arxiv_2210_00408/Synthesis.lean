module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luchen Shi, Will McCance, Hongjie Zeng,
   "Enumeration of Random Walk Positions in $L_1$-norm ball in $\mathbb{Z}^d$",
   arXiv:2210.00408, https://arxiv.org/abs/2210.00408v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00408.FaulhaberMatrix
public import Papers.arxiv_2210_00408.GeneratingFunction
public import Papers.arxiv_2210_00408.WalkBall

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified Generating-Function and Faulhaber-Matrix Synthesis for Lattice Walk Positions

This module synthesizes the combinatorial, generating-function, and Faulhaber-matrix analyses
of Luchen Shi, Will McCance, and Hongjie Zeng, "Enumeration of Random Walk Positions in
$L_1$-norm ball in $\mathbb{Z}^d$" (`arXiv:2210.00408`), under standard Lean axioms.

By instantiating the abstract recurrence frameworks of `GeneratingFunction` and `FaulhaberMatrix`
on the reachable position set `walkPosSet` from `WalkBall`, we obtain both the rational
generating function $(1 + x)^{d-1} (1 - x)^{-(d+1)}$, the binomial-sum formula, and the
matrix-recurrence representation $\mathbf{c}_d \cdot \mathbf{n}_d(n)$. Since the resulting
polynomials `walkMatrixPoly d` and `walkPosPoly d` agree at every $n \in \mathbb{N}$, polynomial
interpolation over $\mathbb{Q}$ proves `walkMatrixPoly d = walkPosPoly d` for all $d \ge 1$.
This resolves the paper's general coefficient-comparison open problem for every $d \ge 1$ and
$0 \le j \le d$, validates the conjectured closed forms for $c(d, d-3)$ (repaired) and
$c(d, d-4)$, confirms the $1 \le d \le 5$ checks, and provides Lean counterexamples to the
paper's errata.

## Main declarations

* `Papers.arxiv_2210_00408.walkPosGenFun`, `walkPosGenFun_one`, `walkPosGenFun_eq`:
  rational generating function for $|P_n^d|$.
* `Papers.arxiv_2210_00408.card_walkPosSet_eq_sum_choose`,
  `Papers.arxiv_2210_00408.card_walkPosSet_eq_eval_walkPosPoly`: binomial sum and polynomial
  evaluation formulas for $|P_n^d|$.
* `Papers.arxiv_2210_00408.card_walkPosSet_eq_dotProduct`,
  `Papers.arxiv_2210_00408.card_walkPosSet_eq_eval_walkMatrixPoly`,
  `Papers.arxiv_2210_00408.walkPosSet_matrix_representation`: Faulhaber matrix formula
  $|P_n^d| = \mathbf{c}_d \cdot \mathbf{n}_d$.
* `Papers.arxiv_2210_00408.walkMatrixPoly_eq_walkPosPoly`,
  `Papers.arxiv_2210_00408.coeff_walkMatrixPoly_eq_walkCoeffVec`,
  `Papers.arxiv_2210_00408.walkCoeffVec_eq_coeff_walkPosPoly`: global polynomial equality and
  coefficient bridge between the two methods.
* `Papers.arxiv_2210_00408.coeff_sub_zero_methods_agree`,
  `Papers.arxiv_2210_00408.coeff_sub_one_methods_agree`,
  `Papers.arxiv_2210_00408.coeff_sub_two_methods_agree`,
  `Papers.arxiv_2210_00408.coeff_sub_three_walkPosPoly`,
  `Papers.arxiv_2210_00408.coeff_sub_four_walkPosPoly`: unified coefficient identities for
  $c(d, d - j)$ ($0 \le j \le 4$) and the constant term $c(d, 0) = 1$.
* `Papers.arxiv_2210_00408.walkCoeffVec_five`, `card_walkPosSet_five`: explicit $d = 5$
  formulas and verification for $1 \le d \le 5$.
* `Papers.arxiv_2210_00408.OpenProblemGeneralCoeff`, `openProblemGeneralCoeff_holds`,
  `Papers.arxiv_2210_00408.walkCoeffVec_eq_walkCoeffClosedForm`,
  `Papers.arxiv_2210_00408.symmSum_eq_walkCoeffClosedForm`,
  `Papers.arxiv_2210_00408.openProblemGeneralCoeff_closedForm`: formalization, explicit
  $\min(j + 1, d)$-term Stirling closed form, and unconditional proof of the general
  coefficient-comparison problem.
* `Papers.arxiv_2210_00408.erratum_section5_coeff_d_sub_three_counterexample`,
  `Papers.arxiv_2210_00408.erratum_section5_coeff_d_sub_three_ne_forall`: formal counterexamples
  to the Section 5.4 source erratum.

## Source correspondence

* `main.tex`:
  * Section 2 (degree-$d$ polynomial observation): `natDegree_walkMatrixPoly`,
    `exists_poly_natDegree_eq_card_walkPosSet`.
  * Section 3 (Eq. (2) and Eq. (3)): `walkPosGenFun`, `walkPosGenFun_one`,
    `one_sub_X_mul_walkPosGenFun_succ`, `walkPosGenFun_succ_eq_mul_inv`, `walkPosGenFun_eq`,
    `card_walkPosSet_eq_sum_choose`, `card_walkPosSet_eq_eval_walkPosPoly`.
  * Section 4 (Theorem 1, Eq. (8)–(9)): `card_walkPosSet_eq_dotProduct`,
    `card_walkPosSet_eq_eval_walkMatrixPoly`, `walkPosSet_matrix_representation`.
  * Section 5 preamble ($1 \le d \le 5$ and method equivalence): `walkMatrixPoly_eq_walkPosPoly`,
    `coeff_walkMatrixPoly_eq_walkCoeffVec`, `walkCoeffVec_eq_coeff_walkPosPoly`,
    `walkCoeffVec_five`, `card_walkPosSet_five`, `walkMatrixPoly_eq_walkPosPoly_one_to_five`.
  * Section 5.1–5.3 (Eq. (10)–(13)): `coeff_sub_zero_methods_agree`,
    `coeff_sub_one_methods_agree`, `coeff_sub_two_methods_agree`.
  * Section 5.4 (Eq. (20)–(25) and Open Problem 1): `coeff_sub_three_walkPosPoly`,
    `coeff_sub_three_methods_agree`, `coeff_sub_three_eq_symmSum`, `coeff_sub_four_walkPosPoly`,
    `coeff_sub_four_methods_agree`, `coeff_sub_four_eq_symmSum`, `OpenProblemGeneralCoeff`,
    `openProblemGeneralCoeff_holds`, `walkCoeffVec_eq_walkCoeffClosedForm`,
    `symmSum_eq_walkCoeffClosedForm`, `openProblemGeneralCoeff_closedForm`.

## Formalization Notes

* Section 5.4, Eq. (20) (`main.tex` line 571, `arXiv:2210.00408v1`) states
  $c(d, d-3) = 2^{d-2} d / (d-3)!$, omitting a factor of $1/6$ relative to the matrix recurrence
  $M_d^{d+1}$. At $d = 3$, the true constant term of
  $|P_n^3| = \frac{2}{3}n^3 + 2n^2 + \frac{7}{3}n + 1$ is $1$, whereas Eq. (20) gives $6$
  (`erratum_section5_coeff_d_sub_three_counterexample`). The formula differs from the true value
  for all $d \ge 3$ (`erratum_section5_coeff_d_sub_three_ne_forall`); the repaired formula is
  $2^{d-3} d / (3 (d-3)!)$ (`walkCoeffVec_three_idx`, `coeff_sub_three_walkPosPoly`).
-/

public section

namespace Papers.arxiv_2210_00408

open scoped Nat

/-! ### Generating Function and Binomial Formula for $|P_n^d|$ -/

section GeneratingFunctionInstantiation

/-- The formal power series generating function $\sum_{n=0}^{\infty} |P_n^d| x^n$ over
$\mathbb{Q}$ for the reachable position counts of $n$-step nearest-neighbor walks in
$\mathbb{Z}^d$. -/
def walkPosGenFun (d : ℕ) : PowerSeries ℚ :=
  seqGenFun (fun k n ↦ (walkPosSet k n).card) d

/-- Definitional expansion of `walkPosGenFun`. -/
theorem walkPosGenFun_def (d : ℕ) :
    walkPosGenFun d = seqGenFun (fun k n ↦ (walkPosSet k n).card) d :=
  (rfl)

/-- The $n$th coefficient of `walkPosGenFun d` equals $|P_n^d|$. -/
@[simp, grind =]
theorem coeff_walkPosGenFun (d n : ℕ) :
    PowerSeries.coeff n (walkPosGenFun d) = ((walkPosSet d n).card : ℚ) :=
  coeff_seqGenFun (fun k n ↦ (walkPosSet k n).card) d n

/-- Base generating function in dimension $1$: $g^1(x) = ((1 - x)^2)^{-1}$. -/
theorem walkPosGenFun_one :
    walkPosGenFun 1 = ((1 - PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ :=
  seqGenFun_one_eq_inv card_walkPosSet_one

/-- Generating-function recurrence step $(1 - x) g^{d+1}(x) = (1 + x) g^d(x)$ for $d \ge 1$. -/
theorem one_sub_X_mul_walkPosGenFun_succ {d : ℕ} (hd : 1 ≤ d) :
    (1 - PowerSeries.X) * walkPosGenFun (d + 1) = (1 + PowerSeries.X) * walkPosGenFun d :=
  one_sub_X_mul_seqGenFun_succ (fun n ↦ card_walkPosSet_succ hd n)

/-- Multiplicative recurrence $g^{d+1}(x) = g^d(x) (1 + x) (1 - x)^{-1}$ for $d \ge 1$. -/
theorem walkPosGenFun_succ_eq_mul_inv {d : ℕ} (hd : 1 ≤ d) :
    walkPosGenFun (d + 1) =
      walkPosGenFun d * ((1 + PowerSeries.X) * (1 - PowerSeries.X : PowerSeries ℚ)⁻¹) := by
  have hne : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries ℚ) ≠ 0 := by simp
  rw [← mul_assoc, PowerSeries.eq_mul_inv_iff_mul_eq hne, mul_comm _ (1 - PowerSeries.X),
    one_sub_X_mul_walkPosGenFun_succ hd, mul_comm]

/-- Rational generating function formula for all $d \ge 1$:
$g^d(x) = (1 + x)^{d-1} ((1 - x)^{d+1})^{-1}$. -/
theorem walkPosGenFun_eq {d : ℕ} (hd : 1 ≤ d) :
    walkPosGenFun d =
      (1 + PowerSeries.X) ^ (d - 1) * ((1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1))⁻¹ :=
  seqGenFun_eq card_walkPosSet_one (fun _ hk n ↦ card_walkPosSet_succ hk n) hd

/-- Closed-form binomial sum formula for all $d \ge 1$ and $n \in \mathbb{N}$:
$|P_n^d| = \sum_{k=0}^{d-1} \binom{d-1}{k} \binom{d+n-k}{d}$. -/
theorem card_walkPosSet_eq_sum_choose {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (walkPosSet d n).card =
      ∑ k ∈ Finset.range d, (d - 1).choose k * (d + n - k).choose d :=
  seq_eq_sum_choose (a := fun k n ↦ (walkPosSet k n).card) card_walkPosSet_one
    (fun _ hk n ↦ card_walkPosSet_succ hk n) hd n

/-- For all $d \ge 1$ and $n \in \mathbb{N}$, $|P_n^d|$ equals the evaluation of `walkPosPoly d`
at $n$. -/
theorem card_walkPosSet_eq_eval_walkPosPoly {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ((walkPosSet d n).card : ℚ) = (walkPosPoly d).eval (n : ℚ) :=
  seq_eq_eval_walkPosPoly (a := fun k n ↦ (walkPosSet k n).card) card_walkPosSet_one
    (fun _ hk n ↦ card_walkPosSet_succ hk n) hd n

end GeneratingFunctionInstantiation

/-! ### Faulhaber Matrix Representation Theorem -/

section MatrixInstantiation

/-- Matrix representation formula for the cardinality of reachable positions: for all $d \ge 1$
and $n \in \mathbb{N}$, $|P_n^d| = \mathbf{c}_d \cdot \mathbf{n}_d(n)$. -/
theorem card_walkPosSet_eq_dotProduct {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ((walkPosSet d n).card : ℚ) = dotProduct (walkCoeffVec d) (powerVec d n) :=
  seq_eq_dotProduct_walkCoeffVec (fun k n ↦ (walkPosSet k n).card) card_walkPosSet_one
    (fun _ hk n ↦ card_walkPosSet_succ_alt hk n) hd n

/-- Polynomial evaluation form of the Faulhaber matrix formula: for all $d \ge 1$ and
$n \in \mathbb{N}$, $|P_n^d|$ equals `(walkMatrixPoly d).eval n`. -/
theorem card_walkPosSet_eq_eval_walkMatrixPoly {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ((walkPosSet d n).card : ℚ) = (walkMatrixPoly d).eval (n : ℚ) :=
  seq_eq_walkMatrixPoly_eval (fun k n ↦ (walkPosSet k n).card) card_walkPosSet_one
    (fun _ hk n ↦ card_walkPosSet_succ_alt hk n) hd n

/-- Bundled matrix representation theorem combining the dot-product evaluation with the initial
vector $\mathbf{c}_1 = (1, 1)^T$ and matrix recurrence $\mathbf{c}_{k+1} = M_k^{k+1}
\mathbf{c}_k$. -/
theorem walkPosSet_matrix_representation {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ((walkPosSet d n).card : ℚ) = dotProduct (walkCoeffVec d) (powerVec d n) ∧
      walkCoeffVec 1 = ![1, 1] ∧
      (∀ k, 1 ≤ k → walkCoeffVec (k + 1) = (faulhaberStepMatrix k).mulVec (walkCoeffVec k)) :=
  ⟨card_walkPosSet_eq_dotProduct hd n, walkCoeffVec_one, fun _ hk ↦ walkCoeffVec_succ hk⟩

end MatrixInstantiation

/-! ### Global Polynomial Equality and Coefficient Bridge -/

section PolynomialAndCoefficientBridge

/-- For every $d \ge 1$, the matrix polynomial `walkMatrixPoly d` and the generating-function
polynomial `walkPosPoly d` are identical as polynomials in $\mathbb{Q}[X]$, because both
evaluate to $|P_n^d|$ at every natural number $n$. -/
theorem walkMatrixPoly_eq_walkPosPoly {d : ℕ} (hd : 1 ≤ d) :
    walkMatrixPoly d = walkPosPoly d := by
  refine Polynomial.eq_of_infinite_eval_eq (walkMatrixPoly d) (walkPosPoly d) ?_
  refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
  rintro x ⟨n, rfl⟩
  rw [Set.mem_ofPred_eq, ← card_walkPosSet_eq_eval_walkMatrixPoly hd n,
    card_walkPosSet_eq_eval_walkPosPoly hd n]

/-- For every $d \ge 1$, `walkMatrixPoly d` has degree $d$. -/
theorem natDegree_walkMatrixPoly {d : ℕ} (hd : 1 ≤ d) :
    (walkMatrixPoly d).natDegree = d := by
  rw [walkMatrixPoly_eq_walkPosPoly hd, natDegree_walkPosPoly hd]

/-- For every $d \ge 1$, there exists a degree-$d$ polynomial in $\mathbb{Q}[X]$ whose evaluation
at every $n \in \mathbb{N}$ equals $|P_n^d|$. -/
theorem exists_poly_natDegree_eq_card_walkPosSet {d : ℕ} (hd : 1 ≤ d) :
    ∃ p : Polynomial ℚ, p.natDegree = d ∧ ∀ n : ℕ, ((walkPosSet d n).card : ℚ) = p.eval (n : ℚ) :=
  ⟨walkPosPoly d, natDegree_walkPosPoly hd, card_walkPosSet_eq_eval_walkPosPoly hd⟩

/-- Extracting the $(d - r)$-th coefficient of `walkMatrixPoly d` recovers `walkCoeffVec d r`. -/
theorem coeff_walkMatrixPoly_eq_walkCoeffVec (d : ℕ) (r : Fin (d + 1)) :
    (walkMatrixPoly d).coeff (d - r.val) = walkCoeffVec d r := by
  rw [walkMatrixPoly_def, Polynomial.finsetSum_coeff]
  have hterm :
      ∀ s : Fin (d + 1),
        (Polynomial.C (walkCoeffVec d s) * Polynomial.X ^ (d - s.val)).coeff (d - r.val) =
          if s = r then walkCoeffVec d r else 0 := by
    intro s
    rw [Polynomial.coeff_C_mul_X_pow]
    have hiff : d - r.val = d - s.val ↔ s = r := by
      constructor
      · intro h
        exact Fin.ext (by omega)
      · intro h
        subst h
        rfl
    split_ifs with h1 h2 h2
    · have hs : s = r := hiff.mp h1
      subst hs
      rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp

/-- Global coefficient bridge: for all $d \ge 1$ and $0 \le j \le d$, the matrix-derived
coefficient `walkCoeffVec d ⟨j, _⟩` equals `(walkPosPoly d).coeff (d - j)`. -/
theorem walkCoeffVec_eq_coeff_walkPosPoly {d : ℕ} (hd : 1 ≤ d) {j : ℕ} (hj : j ≤ d) :
    walkCoeffVec d ⟨j, Nat.lt_succ_of_le hj⟩ = (walkPosPoly d).coeff (d - j) := by
  rw [← walkMatrixPoly_eq_walkPosPoly hd,
    ← coeff_walkMatrixPoly_eq_walkCoeffVec d ⟨j, Nat.lt_succ_of_le hj⟩]

/-- Constant term coefficient: `(walkPosPoly d).coeff 0 = 1` for all $d \ge 1$. -/
theorem coeff_const_walkPosPoly {d : ℕ} (hd : 1 ≤ d) :
    (walkPosPoly d).coeff 0 = 1 := by
  have h := walkCoeffVec_eq_coeff_walkPosPoly hd (le_refl d)
  rw [Nat.sub_self, walkCoeffVec_last_idx d] at h
  exact h.symm

/-- Unified leading coefficient $c(d, d) = 2^{d-1} / d!$ for $d \ge 1$ from both methods. -/
theorem coeff_sub_zero_methods_agree {d : ℕ} (hd : 1 ≤ d) :
    walkCoeffVec d ⟨0, Nat.succ_pos d⟩ = (walkPosPoly d).coeff d ∧
      walkCoeffVec d ⟨0, Nat.succ_pos d⟩ = (2 : ℚ) ^ (d - 1) / (d ! : ℚ) ∧
      (walkPosPoly d).coeff d = (2 : ℚ) ^ (d - 1) / (d ! : ℚ) := by
  have heq : walkCoeffVec d ⟨0, Nat.succ_pos d⟩ = (walkPosPoly d).coeff d := by
    simpa using walkCoeffVec_eq_coeff_walkPosPoly hd (Nat.zero_le d)
  exact ⟨heq, walkCoeffVec_zero_idx hd, coeff_top_walkPosPoly hd⟩

/-- Unified subleading coefficient $c(d, d-1) = 2^{d-1} / (d-1)!$ for $d \ge 1$ from both
methods. -/
theorem coeff_sub_one_methods_agree {d : ℕ} (hd : 1 ≤ d) :
    walkCoeffVec d ⟨1, by omega⟩ = (walkPosPoly d).coeff (d - 1) ∧
      walkCoeffVec d ⟨1, by omega⟩ = (2 : ℚ) ^ (d - 1) / ((d - 1)! : ℚ) ∧
      (walkPosPoly d).coeff (d - 1) = (2 : ℚ) ^ (d - 1) / ((d - 1)! : ℚ) :=
  ⟨walkCoeffVec_eq_coeff_walkPosPoly hd hd, walkCoeffVec_one_idx hd, coeff_sub_one_walkPosPoly hd⟩

/-- Unified third-highest coefficient $c(d, d-2) = 2^{d-2} (d + 4) / (6 (d-2)!)$ for $d \ge 2$
from both methods. -/
theorem coeff_sub_two_methods_agree {d : ℕ} (hd : 2 ≤ d) :
    walkCoeffVec d ⟨2, by omega⟩ = (walkPosPoly d).coeff (d - 2) ∧
      walkCoeffVec d ⟨2, by omega⟩ =
        (2 : ℚ) ^ (d - 2) * ((d : ℚ) + 4) / (6 * ((d - 2)! : ℚ)) ∧
      (walkPosPoly d).coeff (d - 2) =
        (2 : ℚ) ^ (d - 2) * ((d : ℚ) + 4) / (6 * ((d - 2)! : ℚ)) :=
  ⟨walkCoeffVec_eq_coeff_walkPosPoly (by omega) hd, walkCoeffVec_two_idx hd,
    coeff_sub_two_walkPosPoly hd⟩

end PolynomialAndCoefficientBridge

/-! ### Dimensions $1 \le d \le 5$, Higher Coefficients, and Open Problem Resolution -/

section HigherCoefficientsAndOpenProblem

/-- Explicit coefficient vector in dimension $5$:
$\mathbf{c}_5 = (2/15, 2/3, 2, 10/3, 43/15, 1)$. -/
theorem walkCoeffVec_five :
    walkCoeffVec 5 = ![2 / 15, 2 / 3, 2, 10 / 3, 43 / 15, 1] := by
  ext i
  fin_cases i
  · change walkCoeffVec 5 ⟨0, by omega⟩ = 2 / 15
    rw [walkCoeffVec_zero_idx (by omega)]
    norm_num [Nat.factorial]
  · change walkCoeffVec 5 ⟨1, by omega⟩ = 2 / 3
    rw [walkCoeffVec_one_idx (by omega)]
    norm_num [Nat.factorial]
  · change walkCoeffVec 5 ⟨2, by omega⟩ = 2
    rw [walkCoeffVec_two_idx (by omega)]
    norm_num [Nat.factorial]
  · change walkCoeffVec 5 ⟨3, by omega⟩ = 10 / 3
    rw [walkCoeffVec_three_idx (by omega)]
    norm_num [Nat.factorial]
  · change walkCoeffVec 5 ⟨4, by omega⟩ = 43 / 15
    rw [walkCoeffVec_four_idx (by omega)]
    norm_num [Nat.factorial]
  · change walkCoeffVec 5 ⟨5, by omega⟩ = 1
    exact walkCoeffVec_last_idx 5

/-- Explicit closed-form cardinality formula in dimension $5$:
$|P_n^5| = \frac{2}{15}n^5 + \frac{2}{3}n^4 + 2n^3 + \frac{10}{3}n^2 + \frac{43}{15}n + 1$. -/
theorem card_walkPosSet_five (n : ℕ) :
    ((walkPosSet 5 n).card : ℚ) =
      2 / 15 * (n : ℚ) ^ 5 + 2 / 3 * (n : ℚ) ^ 4 + 2 * (n : ℚ) ^ 3 +
        10 / 3 * (n : ℚ) ^ 2 + 43 / 15 * (n : ℚ) + 1 := by
  rw [card_walkPosSet_eq_dotProduct (by omega : 1 ≤ 5) n, walkCoeffVec_five]
  simp [dotProduct, Fin.sum_univ_six]

/-- Explicit agreement of `walkMatrixPoly` and `walkPosPoly` for $1 \le d \le 5$, together with
the explicit evaluations at every $n \in \mathbb{N}$. -/
theorem walkMatrixPoly_eq_walkPosPoly_one_to_five :
    (∀ d : ℕ, 1 ≤ d → d ≤ 5 → walkMatrixPoly d = walkPosPoly d) ∧
      (∀ n : ℕ, ((walkPosSet 1 n).card : ℚ) = dotProduct (walkCoeffVec 1) (powerVec 1 n)) ∧
      (∀ n : ℕ, ((walkPosSet 2 n).card : ℚ) = dotProduct (walkCoeffVec 2) (powerVec 2 n)) ∧
      (∀ n : ℕ, ((walkPosSet 3 n).card : ℚ) = dotProduct (walkCoeffVec 3) (powerVec 3 n)) ∧
      (∀ n : ℕ, ((walkPosSet 4 n).card : ℚ) = dotProduct (walkCoeffVec 4) (powerVec 4 n)) ∧
      (∀ n : ℕ, ((walkPosSet 5 n).card : ℚ) = dotProduct (walkCoeffVec 5) (powerVec 5 n)) :=
  ⟨fun _ hd _ ↦ walkMatrixPoly_eq_walkPosPoly hd,
    fun n ↦ card_walkPosSet_eq_dotProduct (by omega) n,
    fun n ↦ card_walkPosSet_eq_dotProduct (by omega) n,
    fun n ↦ card_walkPosSet_eq_dotProduct (by omega) n,
    fun n ↦ card_walkPosSet_eq_dotProduct (by omega) n,
    fun n ↦ card_walkPosSet_eq_dotProduct (by omega) n⟩

/-- Repaired closed-form formula for $(d - 3)$-th coefficient of `walkPosPoly d`:
for all $d \ge 3$, `(walkPosPoly d).coeff (d - 3) = 2^(d-3) * d / (3 * (d - 3)!)`. -/
theorem coeff_sub_three_walkPosPoly {d : ℕ} (hd : 3 ≤ d) :
    (walkPosPoly d).coeff (d - 3) =
      (2 : ℚ) ^ (d - 3) * (d : ℚ) / (3 * ((d - 3)! : ℚ)) := by
  rw [← walkCoeffVec_eq_coeff_walkPosPoly (by omega) hd, walkCoeffVec_three_idx hd]

/-- Unified $(d - 3)$-th coefficient identity from both methods for all $d \ge 3$. -/
theorem coeff_sub_three_methods_agree {d : ℕ} (hd : 3 ≤ d) :
    walkCoeffVec d ⟨3, by omega⟩ = (walkPosPoly d).coeff (d - 3) ∧
      walkCoeffVec d ⟨3, by omega⟩ =
        (2 : ℚ) ^ (d - 3) * (d : ℚ) / (3 * ((d - 3)! : ℚ)) ∧
      (walkPosPoly d).coeff (d - 3) =
        (2 : ℚ) ^ (d - 3) * (d : ℚ) / (3 * ((d - 3)! : ℚ)) :=
  ⟨walkCoeffVec_eq_coeff_walkPosPoly (by omega) hd, walkCoeffVec_three_idx hd,
    coeff_sub_three_walkPosPoly hd⟩

/-- Direct evaluation of the degree-$3$ elementary symmetric binomial sum to the repaired closed
form $2^{d-3} d / (3 (d-3)!)$ for all $d \ge 3$. -/
theorem coeff_sub_three_eq_symmSum {d : ℕ} (hd : 3 ≤ d) :
    ((1 : ℚ) / (d ! : ℚ)) *
      ∑ k ∈ Finset.range d, ((d - 1).choose k : ℚ) * (-1) ^ 3 *
        ∑ s ∈ Finset.powersetCard 3 (Finset.Icc 1 d), ∏ i ∈ s, ((k : ℚ) - i) =
      (2 : ℚ) ^ (d - 3) * (d : ℚ) / (3 * ((d - 3)! : ℚ)) := by
  rw [← coeff_sub_walkPosPoly hd, coeff_sub_three_walkPosPoly hd]

/-- Closed-form formula for the $(d - 4)$-th coefficient of `walkPosPoly d`:
for all $d \ge 4$, `(walkPosPoly d).coeff (d - 4) = 2^(d-6) * (5d^2 + 33d - 32) / (45 * (d-4)!)`.
-/
theorem coeff_sub_four_walkPosPoly {d : ℕ} (hd : 4 ≤ d) :
    (walkPosPoly d).coeff (d - 4) =
      (2 : ℚ) ^ ((d : ℤ) - 6) * (5 * (d : ℚ) ^ 2 + 33 * (d : ℚ) - 32) /
        (45 * ((d - 4)! : ℚ)) := by
  rw [← walkCoeffVec_eq_coeff_walkPosPoly (by omega) hd, walkCoeffVec_four_idx hd]

/-- Unified $(d - 4)$-th coefficient identity from both methods for all $d \ge 4$. -/
theorem coeff_sub_four_methods_agree {d : ℕ} (hd : 4 ≤ d) :
    walkCoeffVec d ⟨4, by omega⟩ = (walkPosPoly d).coeff (d - 4) ∧
      walkCoeffVec d ⟨4, by omega⟩ =
        (2 : ℚ) ^ ((d : ℤ) - 6) * (5 * (d : ℚ) ^ 2 + 33 * (d : ℚ) - 32) /
          (45 * ((d - 4)! : ℚ)) ∧
      (walkPosPoly d).coeff (d - 4) =
        (2 : ℚ) ^ ((d : ℤ) - 6) * (5 * (d : ℚ) ^ 2 + 33 * (d : ℚ) - 32) /
          (45 * ((d - 4)! : ℚ)) :=
  ⟨walkCoeffVec_eq_coeff_walkPosPoly (by omega) hd, walkCoeffVec_four_idx hd,
    coeff_sub_four_walkPosPoly hd⟩

/-- Direct evaluation of the degree-$4$ elementary symmetric binomial sum to
$2^{d-6}(5d^2 + 33d - 32) / (45 (d-4)!)$ for all $d \ge 4$. -/
theorem coeff_sub_four_eq_symmSum {d : ℕ} (hd : 4 ≤ d) :
    ((1 : ℚ) / (d ! : ℚ)) *
      ∑ k ∈ Finset.range d, ((d - 1).choose k : ℚ) * (-1) ^ 4 *
        ∑ s ∈ Finset.powersetCard 4 (Finset.Icc 1 d), ∏ i ∈ s, ((k : ℚ) - i) =
      (2 : ℚ) ^ ((d : ℤ) - 6) * (5 * (d : ℚ) ^ 2 + 33 * (d : ℚ) - 32) /
        (45 * ((d - 4)! : ℚ)) := by
  rw [← coeff_sub_walkPosPoly hd, coeff_sub_four_walkPosPoly hd]

/-- The general coefficient-comparison open problem: for $d \ge 1$ and $0 \le j \le d$, the
matrix-recurrence coefficient `walkCoeffVec d ⟨j, _⟩` agrees with the generating-function
elementary-symmetric binomial sum for `(walkPosPoly d).coeff (d - j)`. -/
def OpenProblemGeneralCoeff (d j : ℕ) : Prop :=
  1 ≤ d → ∀ hj : j ≤ d,
    walkCoeffVec d ⟨j, Nat.lt_succ_of_le hj⟩ =
      ((1 : ℚ) / (d ! : ℚ)) * ∑ k ∈ Finset.range d, ((d - 1).choose k : ℚ) * (-1) ^ j *
        ∑ s ∈ Finset.powersetCard j (Finset.Icc 1 d), ∏ i ∈ s, ((k : ℚ) - i)

/-- Definitional unfolding of `OpenProblemGeneralCoeff`. -/
theorem openProblemGeneralCoeff_def (d j : ℕ) :
    OpenProblemGeneralCoeff d j ↔
      (1 ≤ d → ∀ hj : j ≤ d,
        walkCoeffVec d ⟨j, Nat.lt_succ_of_le hj⟩ =
          ((1 : ℚ) / (d ! : ℚ)) * ∑ k ∈ Finset.range d, ((d - 1).choose k : ℚ) * (-1) ^ j *
            ∑ s ∈ Finset.powersetCard j (Finset.Icc 1 d), ∏ i ∈ s, ((k : ℚ) - i)) :=
  (Iff.rfl)

/-- Characterization of `OpenProblemGeneralCoeff d j` as equality with
`(walkPosPoly d).coeff (d - j)`. -/
theorem openProblemGeneralCoeff_iff (d j : ℕ) :
    OpenProblemGeneralCoeff d j ↔
      (1 ≤ d → ∀ hj : j ≤ d,
        walkCoeffVec d ⟨j, Nat.lt_succ_of_le hj⟩ = (walkPosPoly d).coeff (d - j)) := by
  constructor
  · intro h hd hj
    rw [h hd hj, coeff_sub_walkPosPoly hj]
  · intro h hd hj
    rw [h hd hj, coeff_sub_walkPosPoly hj]

/-- Unconditional resolution of the general coefficient-comparison open problem for all
$d, j \in \mathbb{N}$ via polynomial interpolation over $\mathbb{Q}$. -/
theorem openProblemGeneralCoeff_holds (d j : ℕ) : OpenProblemGeneralCoeff d j := by
  rw [openProblemGeneralCoeff_iff]
  intro hd hj
  exact walkCoeffVec_eq_coeff_walkPosPoly hd hj

/-- Explicit Stirling closed form for the Faulhaber-matrix coefficients: for all $d \ge 1$ and
$0 \le j \le d$, `walkCoeffVec d ⟨j, _⟩ = walkCoeffClosedForm d j`. -/
theorem walkCoeffVec_eq_walkCoeffClosedForm {d j : ℕ} (hd : 1 ≤ d) (hj : j ≤ d) :
    walkCoeffVec d ⟨j, Nat.lt_succ_of_le hj⟩ = walkCoeffClosedForm d j := by
  rw [walkCoeffVec_eq_coeff_walkPosPoly hd hj, coeff_sub_walkPosPoly_eq_walkCoeffClosedForm hd hj]

/-- Explicit Stirling closed form for the generating-function binomial/elementary-symmetric sum
expression (Eq. (25)): for all $d \ge 1$ and $0 \le j \le d$, it equals
`walkCoeffClosedForm d j`. -/
theorem symmSum_eq_walkCoeffClosedForm {d j : ℕ} (hd : 1 ≤ d) (hj : j ≤ d) :
    ((1 : ℚ) / (d ! : ℚ)) * ∑ k ∈ Finset.range d, ((d - 1).choose k : ℚ) * (-1) ^ j *
      ∑ s ∈ Finset.powersetCard j (Finset.Icc 1 d), ∏ i ∈ s, ((k : ℚ) - i) =
      walkCoeffClosedForm d j := by
  rw [← coeff_sub_walkPosPoly hj, coeff_sub_walkPosPoly_eq_walkCoeffClosedForm hd hj]

/-- Complete closed-form resolution of Open Problem 1: for every $d \ge 1$ and $0 \le j \le d$,
both the Faulhaber-matrix coefficient `walkCoeffVec d ⟨j, _⟩` and the generating-function
elementary-symmetric binomial sum (Eq. (25)) equal the explicit $\min(j + 1, d)$-term Stirling
closed form `walkCoeffClosedForm d j`, and hence agree with each other. -/
theorem openProblemGeneralCoeff_closedForm {d j : ℕ} (hd : 1 ≤ d) (hj : j ≤ d) :
    walkCoeffVec d ⟨j, Nat.lt_succ_of_le hj⟩ = walkCoeffClosedForm d j ∧
      ((1 : ℚ) / (d ! : ℚ)) * ∑ k ∈ Finset.range d, ((d - 1).choose k : ℚ) * (-1) ^ j *
        ∑ s ∈ Finset.powersetCard j (Finset.Icc 1 d), ∏ i ∈ s, ((k : ℚ) - i) =
        walkCoeffClosedForm d j ∧
      walkCoeffVec d ⟨j, Nat.lt_succ_of_le hj⟩ =
        ((1 : ℚ) / (d ! : ℚ)) * ∑ k ∈ Finset.range d, ((d - 1).choose k : ℚ) * (-1) ^ j *
          ∑ s ∈ Finset.powersetCard j (Finset.Icc 1 d), ∏ i ∈ s, ((k : ℚ) - i) :=
  ⟨walkCoeffVec_eq_walkCoeffClosedForm hd hj, symmSum_eq_walkCoeffClosedForm hd hj,
    openProblemGeneralCoeff_holds d j hd hj⟩

end HigherCoefficientsAndOpenProblem

/-! ### Source Erratum Counterexamples -/

section ErrataCounterexamples

/-- Concrete counterexample at $d = 3$ refuting the unscaled closed form
$2^{d-2} d / (d-3)!$ for $c(d, d-3)$: the true constant term of $|P_n^3|$ is $1$, whereas
the stated formula evaluates to $6$. -/
theorem erratum_section5_coeff_d_sub_three_counterexample :
    walkCoeffVec 3 ⟨3, by omega⟩ = 1 ∧
      (walkPosPoly 3).coeff (3 - 3) = 1 ∧
      (2 : ℚ) ^ (3 - 2) * (3 : ℚ) / ((3 - 3)! : ℚ) = 6 ∧
      walkCoeffVec 3 ⟨3, by omega⟩ ≠ (2 : ℚ) ^ (3 - 2) * (3 : ℚ) / ((3 - 3)! : ℚ) ∧
      (walkPosPoly 3).coeff (3 - 3) ≠ (2 : ℚ) ^ (3 - 2) * (3 : ℚ) / ((3 - 3)! : ℚ) := by
  have h1 : walkCoeffVec 3 ⟨3, by omega⟩ = 1 := by
    simp [walkCoeffVec_three]
  have h2 : (walkPosPoly 3).coeff (3 - 3) = 1 := by
    rw [← walkCoeffVec_eq_coeff_walkPosPoly (by omega : 1 ≤ 3) (by omega : 3 ≤ 3)]
    exact h1
  have h3 : (2 : ℚ) ^ (3 - 2) * (3 : ℚ) / ((3 - 3)! : ℚ) = 6 := by
    norm_num
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · rw [h1, h3]
    norm_num
  · rw [h2, h3]
    norm_num

/-- Universal refutation of $2^{d-2} d / (d - 3)!$ for all $d \ge 3$: both the matrix
coefficient and the generating-function polynomial coefficient differ from it by a factor of
$1/6$. -/
theorem erratum_section5_coeff_d_sub_three_ne_forall {d : ℕ} (hd : 3 ≤ d) :
    walkCoeffVec d ⟨3, by omega⟩ ≠ (2 : ℚ) ^ (d - 2) * (d : ℚ) / ((d - 3)! : ℚ) ∧
      (walkPosPoly d).coeff (d - 3) ≠ (2 : ℚ) ^ (d - 2) * (d : ℚ) / ((d - 3)! : ℚ) := by
  have htrue : walkCoeffVec d ⟨3, by omega⟩ =
      (2 : ℚ) ^ (d - 3) * (d : ℚ) / (3 * ((d - 3)! : ℚ)) := walkCoeffVec_three_idx hd
  have hpoly : (walkPosPoly d).coeff (d - 3) =
      (2 : ℚ) ^ (d - 3) * (d : ℚ) / (3 * ((d - 3)! : ℚ)) := coeff_sub_three_walkPosPoly hd
  have hratio : (2 : ℚ) ^ (d - 2) * (d : ℚ) / ((d - 3)! : ℚ) =
      6 * ((2 : ℚ) ^ (d - 3) * (d : ℚ) / (3 * ((d - 3)! : ℚ))) := by
    rw [show d - 2 = (d - 3) + 1 by omega, pow_succ]
    have hfac : ((d - 3)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    ring
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (d - 3) * (d : ℚ) / (3 * ((d - 3)! : ℚ)) := by
    have hdpos : (0 : ℚ) < d := by positivity
    have hfpos : (0 : ℚ) < ((d - 3)! : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  refine ⟨?_, ?_⟩
  · rw [htrue, hratio]
    linarith
  · rw [hpoly, hratio]
    linarith

end ErrataCounterexamples

/-! ### Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Explicit intended-domain witness at $d = 4, n = 3$: verifies that $|P_3^4| = 96$ across the
combinatorial set, binomial sum, generating-function polynomial, and Faulhaber matrix formula,
and exhibits both a reachable point `![1, 1, 1, 0]` and an unreachable parity-excluded point
`0`. -/
theorem intended_domain_witness_four_three :
    (walkPosSet 4 3).card = 96 ∧
      (∑ k ∈ Finset.range 4, (4 - 1).choose k * (4 + 3 - k).choose 4) = 96 ∧
      (walkPosPoly 4).eval (3 : ℚ) = 96 ∧
      dotProduct (walkCoeffVec 4) (powerVec 4 3) = 96 ∧
      ![1, 1, 1, 0] ∈ walkPosSet 4 3 ∧
      (0 : Fin 4 → ℤ) ∉ walkPosSet 4 3 := by
  have hcard : (walkPosSet 4 3).card = 96 := by
    have hmul := card_walkPosSet_four_mul 3
    omega
  have hsum : (∑ k ∈ Finset.range 4, (4 - 1).choose k * (4 + 3 - k).choose 4) = 96 := by
    decide
  have hpoly : (walkPosPoly 4).eval (3 : ℚ) = 96 := by
    have h := card_walkPosSet_eq_eval_walkPosPoly (by omega : 1 ≤ 4) 3
    norm_num [hcard] at h
    exact h.symm
  have hdot : dotProduct (walkCoeffVec 4) (powerVec 4 3) = 96 := by
    rw [← card_walkPosSet_eq_dotProduct (by omega : 1 ≤ 4) 3, hcard]
    norm_num
  have hmem : ![1, 1, 1, 0] ∈ walkPosSet 4 3 := by
    rw [mem_walkPosSet_iff (by omega : 1 ≤ 4) 3]
    have hl1 : l1Norm ![1, 1, 1, 0] = 3 := by
      rw [l1Norm_def]
      simp [Fin.sum_univ_four]
    rw [hl1]
    exact ⟨le_rfl, by simp⟩
  have hnot : (0 : Fin 4 → ℤ) ∉ walkPosSet 4 3 := by
    rw [mem_walkPosSet_iff (by omega : 1 ≤ 4) 3, l1Norm_zero]
    decide
  exact ⟨hcard, hsum, hpoly, hdot, hmem, hnot⟩

end NonVacuityWitness

end Papers.arxiv_2210_00408
