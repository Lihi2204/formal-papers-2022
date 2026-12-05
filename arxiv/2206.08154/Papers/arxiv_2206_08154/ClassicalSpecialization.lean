module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: K. Mahesh Krishna, "C*-algebraic Smale Mean Value
Conjecture and Dubinin-Sugawa Dual Mean Value Conjecture", arXiv:2206.08154
(2022-06-16; Vestnik KRAUNC 54(2), 2026, pp. 38-47, DOI:
10.26117/2079-6641-2026-54-2-38-47), https://arxiv.org/abs/2206.08154.
Original paper copyright (c) 2022 K. Mahesh Krishna, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
README.md. -/

public import PaperLib.Analysis.Complex.SmaleMeanValue.Conjectures
public import PaperLib.Analysis.Complex.SmaleMeanValue.DualMeanValue
public import PaperLib.Analysis.Complex.SmaleMeanValue.MeanValue
public import Mathlib.Analysis.Complex.Order
public import Papers.arxiv_2206_08154.Conjectures

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Classical Specialization and Non-Vacuity Witnesses

This module connects the classical complex-polynomial theorems and conjectures in Section 1 of
K. Mahesh Krishna, *C\*-algebraic Smale Mean Value Conjecture and Dubinin-Sugawa Dual Mean Value
Conjecture* (`arXiv:2206.08154`, `SMALE.tex`) with their
C⋆-algebraic generalizations in Sections 2 and 3 when specialized to $\mathcal{A} = \mathbb{C}$,
and provides concrete intended-domain inhabitation witnesses over $\mathbb{C}$ and
$\mathbb{C} \times \mathbb{C}$.

## Main declarations

* **Section 1 recalls (`PaperLib.Analysis.Complex.SmaleMeanValue`)**:
  `Papers.arxiv_2206_08154.smaleMeanValueTheorem_min`,
  `Papers.arxiv_2206_08154.smaleMeanValueTheorem`,
  `Papers.arxiv_2206_08154.higherOrderSmaleMeanValueTheorem`,
  `Papers.arxiv_2206_08154.dubininSugawaDualMeanValueTheorem`,
  `Papers.arxiv_2206_08154.dubininSugawaDualMeanValueTheorem_sup`,
  `Papers.arxiv_2206_08154.smaleMeanValueSharp_degTwo`,
  `Papers.arxiv_2206_08154.smaleMeanValueSharp_min_degTwo`,
  `Papers.arxiv_2206_08154.dubininSugawaDual_degTwo`,
  `Papers.arxiv_2206_08154.dubininSugawaDual_sup_degTwo`, together with
  `smaleRatio`, `smaleConst`, `SmaleMeanValueConjectureWeak`, `SmaleMeanValueConjectureSharp`,
  `SmaleMeanValueConjecture`, `smaleNormalizedVal`, `SmaleNormalizedMeanValueConjecture`,
  `SmaleNormalizedMeanValueConjectureLiteral`, `MilesLeightonPilgrimConjecture`,
  `dubininSugawaRatio`, `dubininSugawaConst`, `DubininSugawaDualConjecture`,
  `dubininSugawaNormalizedVal`, `DubininSugawaNormalizedDualConjecture`, and
  `DubininSugawaNormalizedDualConjectureLiteral`.
* **Section 1 supremum constants and extremal polynomials**:
  `Papers.arxiv_2206_08154.smaleSupConst`,
  `Papers.arxiv_2206_08154.smaleNormalizedSupConst`,
  `Papers.arxiv_2206_08154.SmaleNormalizedMeanValueConjectureLiteralDisj`,
  `Papers.arxiv_2206_08154.SmaleNormalizedMeanValueConjectureDisj`,
  `Papers.arxiv_2206_08154.smaleNormalizedMeanValueConjectureDisj_iff_supConst_eq_one`,
  `Papers.arxiv_2206_08154.smaleNormalizedVal_extremal_poly`,
  `Papers.arxiv_2206_08154.smaleNormalizedSupConst_eq_one_of_smaleWeak`,
  `Papers.arxiv_2206_08154.smaleNormalizedSupConst_eq_one_of_smaleNormalized`,
  `Papers.arxiv_2206_08154.smaleSupConst_eq_one_of_smaleWeak`,
  `Papers.arxiv_2206_08154.smaleSupConst_eq_one_iff_smaleWeak`,
  `Papers.arxiv_2206_08154.forall_smaleConst_le_iff_smaleSharp`,
  `Papers.arxiv_2206_08154.forall_dubininSugawaConst_ge_iff`,
  `Papers.arxiv_2206_08154.smaleConst_cubic_monomial`, and
  `Papers.arxiv_2206_08154.not_forall_smaleConst_eq_sharp`.
* **Factored complex polynomials and specialization**:
  `Papers.arxiv_2206_08154.natDegree_factoredAsPoly`,
  `Papers.arxiv_2206_08154.monic_factoredAsPoly`,
  `Papers.arxiv_2206_08154.cstarStrongSmaleWeak_complex_iff`,
  `Papers.arxiv_2206_08154.cstarStrongSmaleSharp_complex_iff`,
  `Papers.arxiv_2206_08154.cstarStrongDubininSugawa_complex_iff`,
  `Papers.arxiv_2206_08154.smaleMeanValueWeak_implies_cstarSmaleWeak_complex`,
  `Papers.arxiv_2206_08154.smaleMeanValueSharp_implies_cstarSmaleSharp_complex`,
  `Papers.arxiv_2206_08154.smaleMeanValue_implies_cstarSmale_complex`,
  `Papers.arxiv_2206_08154.milesLeightonPilgrim_implies_cstarMLP_complex`,
  `Papers.arxiv_2206_08154.dubininSugawaDual_implies_cstarDS_complex`,
  `Papers.arxiv_2206_08154.cstarSmaleMVT_complex`,
  `Papers.arxiv_2206_08154.cstarHigherOrderSmale_complex`,
  `Papers.arxiv_2206_08154.cstarSmaleMVT_inf_complex`,
  `Papers.arxiv_2206_08154.cstarDubininSugawaMVT_complex`, and
  `Papers.arxiv_2206_08154.cstarDubininSugawaMVT_sup_complex`.
* **Non-vacuity witnesses**:
  `Papers.arxiv_2206_08154.classical_normalized_cubic_witness`,
  `Papers.arxiv_2206_08154.cstar_prod_nondegenerate_witness`, and
  `Papers.arxiv_2206_08154.cstar_prod_normalized_degTwo_witness`.

## Source correspondence

Corresponds to `SMALE.tex` (Section 1, lines 108–220, and its
specialization from Sections 2–3, lines 224–350).

## Formalization notes

See `Papers/arxiv_2206_08154/README.md` (`## Formalization Notes`) and the formalization notes
module regarding the literal equalities in Conjecture 1.4 (`\label{SMALENORMAL}`,
`SMALE.tex:152`) and Conjecture 1.9 (`SMALE.tex:215`).
-/

public section

open Filter Polynomial
open scoped ComplexOrder Topology

namespace Papers.arxiv_2206_08154

section SectionOneRecalls

/-- **Theorem 1.1 (`\label{SMALEMEANTHEOREM}`, minimum/infimum form)**: Smale's Mean Value
Theorem for complex polynomials of degree $n \ge 2$. -/
theorem smaleMeanValueTheorem_min {P : ℂ[X]} (hP : 2 ≤ P.natDegree) {z : ℂ}
    (hz : P.derivative.eval z ≠ 0) :
    sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
      {w : ℂ | P.derivative.eval w = 0}) ≤ 4 * ‖P.derivative.eval z‖ :=
  Polynomial.sInf_crit_norm_sub_div_le_four_mul hP hz

/-- **Theorem 1.2 (`\label{SMALETHEOREM}`, existential form)**: Smale's Mean Value Theorem for
complex polynomials of degree $n \ge 2$. -/
theorem smaleMeanValueTheorem {P : ℂ[X]} (hP : 2 ≤ P.natDegree) {z : ℂ}
    (hz : P.derivative.eval z ≠ 0) :
    ∃ w : ℂ, P.derivative.eval w = 0 ∧
      ‖P.eval z - P.eval w‖ / ‖z - w‖ ≤ 4 * ‖P.derivative.eval z‖ :=
  let ⟨w, hw, h1, _⟩ := Polynomial.exists_crit_norm_sub_div_le_four_mul hP hz
  ⟨w, hw, h1⟩

/-- **Theorem 1.5**: Higher Order Smale Mean Value Theorem for complex
polynomials of degree $n \ge 2$. -/
theorem higherOrderSmaleMeanValueTheorem {P : ℂ[X]} (hP : 2 ≤ P.natDegree) {z : ℂ}
    (hz : P.derivative.eval z ≠ 0) :
    ∃ w : ℂ, P.derivative.eval w = 0 ∧
      ∀ k : ℕ, 2 ≤ k → k ≤ P.natDegree →
        (‖(Polynomial.derivative^[k] P).eval z‖ / (k.factorial : ℝ)) *
          (‖P.eval z - P.eval w‖ ^ (k - 1) / ‖P.derivative.eval z‖ ^ k) ≤
          (4 : ℝ) ^ (k - 1) :=
  let ⟨w, hw, _, h2⟩ := Polynomial.exists_crit_norm_sub_div_le_four_mul hP hz
  ⟨w, hw, h2⟩

/-- **Theorem 1.7 (existential form)**: Dubinin–Sugawa Dual Mean Value Theorem for complex
polynomials of degree $n \ge 2$. -/
theorem dubininSugawaDualMeanValueTheorem {P : ℂ[X]} (hP : 2 ≤ P.natDegree) {z : ℂ}
    (hz : P.derivative.eval z ≠ 0) :
    ∃ w : ℂ, P.derivative.eval w = 0 ∧
      ‖P.derivative.eval z‖ / ((P.natDegree : ℝ) * (4 : ℝ) ^ P.natDegree) ≤
        ‖P.eval z - P.eval w‖ / ‖z - w‖ :=
  Polynomial.exists_crit_norm_div_le_norm_sub_div hP hz

/-- **Theorem 1.7 (supremum form)**: Dubinin–Sugawa Dual Mean Value Theorem for complex
polynomials of degree $n \ge 2$. -/
theorem dubininSugawaDualMeanValueTheorem_sup {P : ℂ[X]} (hP : 2 ≤ P.natDegree) {z : ℂ}
    (hz : P.derivative.eval z ≠ 0) :
    ‖P.derivative.eval z‖ / ((P.natDegree : ℝ) * (4 : ℝ) ^ P.natDegree) ≤
      sSup ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
        {w : ℂ | P.derivative.eval w = 0}) :=
  Polynomial.le_sSup_crit_norm_sub_div hP hz

/-- Smale's critical difference-quotient ratio $S(P, z)$ (`SMALE.tex`, line 140). -/
noncomputable abbrev smaleRatio : ℂ[X] → ℂ → ℝ := Polynomial.smaleRatio

/-- Smale's polynomial constant $S(P)$ (`SMALE.tex`, line 140). -/
noncomputable abbrev smaleConst : ℂ[X] → ℝ := Polynomial.smaleConst

/-- Weak form ($K = 1$) of Conjecture 1.3. -/
abbrev SmaleMeanValueConjectureWeak : Prop := Polynomial.SmaleMeanValueConjectureWeak

/-- Sharp form ($K = (n - 1)/n$) of Conjecture 1.3. -/
abbrev SmaleMeanValueConjectureSharp : Prop := Polynomial.SmaleMeanValueConjectureSharp

/-- Disjunctive Conjecture 1.3. -/
abbrev SmaleMeanValueConjecture : Prop := Polynomial.SmaleMeanValueConjecture

/-- Normalized Smale critical value functional $S_0(P)$ (`SMALE.tex`, line 152). -/
noncomputable abbrev smaleNormalizedVal : ℂ[X] → ℝ := Polynomial.smaleNormalizedVal

/-- Inequality form $S_0(P) \le (n - 1)/n$ of Conjecture 1.4. -/
abbrev SmaleNormalizedMeanValueConjecture : Prop := Polynomial.SmaleNormalizedMeanValueConjecture

/-- Literal equality form $S_0(P) = (n - 1)/n$ of Conjecture 1.4. -/
abbrev SmaleNormalizedMeanValueConjectureLiteral : Prop :=
  Polynomial.SmaleNormalizedMeanValueConjectureLiteral

/-- Conjecture 1.6: Miles–Leighton–Pilgrim Dynamics Conjecture. -/
abbrev MilesLeightonPilgrimConjecture : Prop := Polynomial.MilesLeightonPilgrimConjecture

/-- Dubinin–Sugawa dual critical ratio (`SMALE.tex`, line 205). -/
noncomputable abbrev dubininSugawaRatio : ℂ[X] → ℂ → ℝ := Polynomial.dubininSugawaRatio

/-- Dubinin–Sugawa polynomial constant $DS(P)$ (`SMALE.tex`, line 205). -/
noncomputable abbrev dubininSugawaConst : ℂ[X] → ℝ := Polynomial.dubininSugawaConst

/-- Conjecture 1.8: Dubinin–Sugawa Dual Mean Value
Conjecture. -/
abbrev DubininSugawaDualConjecture : Prop := Polynomial.DubininSugawaDualConjecture

/-- Normalized Dubinin–Sugawa dual critical value functional $DS_0(P)$ (`SMALE.tex`,
line 215). -/
noncomputable abbrev dubininSugawaNormalizedVal : ℂ[X] → ℝ := Polynomial.dubininSugawaNormalizedVal

/-- Inequality form $DS_0(P) \ge 1/n$ of Conjecture 1.9 (`SMALE.tex`, lines 212–217). -/
abbrev DubininSugawaNormalizedDualConjecture : Prop :=
  Polynomial.DubininSugawaNormalizedDualConjecture

/-- Literal equality form $DS_0(P) = 1/n$ of Conjecture 1.9 (`SMALE.tex`, line 215). -/
abbrev DubininSugawaNormalizedDualConjectureLiteral : Prop :=
  Polynomial.DubininSugawaNormalizedDualConjectureLiteral

/-- **Degree-2 case of Conjecture 1.3 (`SMALE.tex`, line 146, existential sharp form)**:
every quadratic complex polynomial satisfies the sharp Smale Mean Value inequality. -/
theorem smaleMeanValueSharp_degTwo {P : ℂ[X]} (hP : P.natDegree = 2) {z : ℂ}
    (hz : P.derivative.eval z ≠ 0) :
    ∃ w : ℂ, P.derivative.eval w = 0 ∧
      ‖P.eval z - P.eval w‖ / ‖z - w‖ ≤ ((2 : ℝ) - 1) / (2 : ℝ) * ‖P.derivative.eval z‖ :=
  Polynomial.exists_crit_norm_sub_div_le_half_of_natDegree_eq_two hP hz

/-- **Degree-2 case of Conjecture 1.3 (`SMALE.tex`, line 146, infimum sharp form)**:
every quadratic complex polynomial satisfies the infimum sharp Smale Mean Value inequality. -/
theorem smaleMeanValueSharp_min_degTwo {P : ℂ[X]} (hP : P.natDegree = 2) {z : ℂ}
    (hz : P.derivative.eval z ≠ 0) :
    sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
      {w : ℂ | P.derivative.eval w = 0}) ≤ ((2 : ℝ) - 1) / (2 : ℝ) * ‖P.derivative.eval z‖ :=
  Polynomial.sInf_crit_norm_sub_div_le_half_of_natDegree_eq_two hP hz

/-- **Degree-2 case of Conjecture 1.8 (existential form)**: every quadratic complex polynomial
satisfies the sharp Dubinin–Sugawa dual inequality with constant $1/2$. -/
theorem dubininSugawaDual_degTwo {P : ℂ[X]} (hP : P.natDegree = 2) {z : ℂ}
    (hz : P.derivative.eval z ≠ 0) :
    ∃ w : ℂ, P.derivative.eval w = 0 ∧
      ‖P.derivative.eval z‖ / 2 ≤ ‖P.eval z - P.eval w‖ / ‖z - w‖ :=
  Polynomial.exists_crit_norm_div_two_le_of_natDegree_eq_two hP hz

/-- **Degree-2 case of Conjecture 1.8 (supremum form)**: every quadratic complex polynomial
satisfies the supremum Dubinin–Sugawa dual inequality with constant $1/2$. -/
theorem dubininSugawaDual_sup_degTwo {P : ℂ[X]} (hP : P.natDegree = 2) {z : ℂ}
    (hz : P.derivative.eval z ≠ 0) :
    ‖P.derivative.eval z‖ / 2 ≤
      sSup ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
        {w : ℂ | P.derivative.eval w = 0}) :=
  Polynomial.norm_div_two_le_sSup_crit_of_natDegree_eq_two hP hz

end SectionOneRecalls

section SectionOneSuprema

/-- **Smale's universal supremum constant $M$** (`SMALE.tex`, line 144):
$M := \sup \{ S(P) : P \in \mathbb{C}[z],\; \deg P \ge 2 \}$. -/
noncomputable def smaleSupConst : ℝ :=
  sSup (Polynomial.smaleConst '' {P : ℂ[X] | 2 ≤ P.natDegree})

/-- Definitional unfolding of `Papers.arxiv_2206_08154.smaleSupConst`. -/
theorem smaleSupConst_def :
    smaleSupConst = sSup (Polynomial.smaleConst '' {P : ℂ[X] | 2 ≤ P.natDegree}) := by
  rw [smaleSupConst]

/-- **Normalized Smale universal supremum constant $M_0$** (`SMALE.tex`, line 156):
$M_0 := \sup \{ S_0(P) : P \in \mathbb{C}[z],\; \deg P \ge 2,\; P(0) = 0,\; P'(0) = 1 \}$. -/
noncomputable def smaleNormalizedSupConst : ℝ :=
  sSup (Polynomial.smaleNormalizedVal ''
    {P : ℂ[X] | 2 ≤ P.natDegree ∧ P.eval 0 = 0 ∧ P.derivative.eval 0 = 1})

/-- Definitional unfolding of `Papers.arxiv_2206_08154.smaleNormalizedSupConst`. -/
theorem smaleNormalizedSupConst_def :
    smaleNormalizedSupConst =
      sSup (Polynomial.smaleNormalizedVal ''
        {P : ℂ[X] | 2 ≤ P.natDegree ∧ P.eval 0 = 0 ∧ P.derivative.eval 0 = 1}) := by
  rw [smaleNormalizedSupConst]

/-- **Disjunctive literal Conjecture 1.4 (`\label{SMALENORMAL}`, lines 151–157)**: either
$S_0(P) = (n - 1)/n$ for every normalized polynomial $P$ of degree $n \ge 2$, or $M_0 = 1$. -/
def SmaleNormalizedMeanValueConjectureLiteralDisj : Prop :=
  Polynomial.SmaleNormalizedMeanValueConjectureLiteral ∨ smaleNormalizedSupConst = 1

/-- Definitional unfolding of
`Papers.arxiv_2206_08154.SmaleNormalizedMeanValueConjectureLiteralDisj`. -/
theorem SmaleNormalizedMeanValueConjectureLiteralDisj_def :
    SmaleNormalizedMeanValueConjectureLiteralDisj =
      (Polynomial.SmaleNormalizedMeanValueConjectureLiteral ∨ smaleNormalizedSupConst = 1) := by
  rfl

/-- Logical equivalence for
`Papers.arxiv_2206_08154.SmaleNormalizedMeanValueConjectureLiteralDisj`. -/
@[simp]
theorem smaleNormalizedMeanValueConjectureLiteralDisj_iff :
    SmaleNormalizedMeanValueConjectureLiteralDisj ↔
      Polynomial.SmaleNormalizedMeanValueConjectureLiteral ∨ smaleNormalizedSupConst = 1 := by
  exact Iff.rfl

/-- **Repaired disjunctive Conjecture 1.4 (`\label{SMALENORMAL}`, lines 151–157)**: either
$S_0(P) \le (n - 1)/n$ for every normalized polynomial $P$ of degree $n \ge 2$, or $M_0 = 1$. -/
def SmaleNormalizedMeanValueConjectureDisj : Prop :=
  Polynomial.SmaleNormalizedMeanValueConjecture ∨ smaleNormalizedSupConst = 1

/-- Definitional unfolding of
`Papers.arxiv_2206_08154.SmaleNormalizedMeanValueConjectureDisj`. -/
theorem SmaleNormalizedMeanValueConjectureDisj_def :
    SmaleNormalizedMeanValueConjectureDisj =
      (Polynomial.SmaleNormalizedMeanValueConjecture ∨ smaleNormalizedSupConst = 1) := by
  rfl

/-- Logical equivalence for
`Papers.arxiv_2206_08154.SmaleNormalizedMeanValueConjectureDisj`. -/
@[simp]
theorem smaleNormalizedMeanValueConjectureDisj_iff :
    SmaleNormalizedMeanValueConjectureDisj ↔
      Polynomial.SmaleNormalizedMeanValueConjecture ∨ smaleNormalizedSupConst = 1 := by
  exact Iff.rfl

/-- For every $n \ge 2$, the normalized extremal polynomial $P(z) = z + \frac{1}{n}z^n$ satisfies
$\deg P = n$, $P(0) = 0$, $P'(0) = 1$, and $S_0(P) = \frac{n - 1}{n}$. -/
theorem smaleNormalizedVal_extremal_poly (n : ℕ) (hn : 2 ≤ n) :
    let P : ℂ[X] := X + C ((1 : ℂ) / n) * X ^ n
    P.natDegree = n ∧ P.eval 0 = 0 ∧ P.derivative.eval 0 = 1 ∧
      Polynomial.smaleNormalizedVal P = ((n : ℝ) - 1) / (n : ℝ) := by
  intro P
  have hn_ne : n ≠ 0 := by omega
  have hnm1_ne : n - 1 ≠ 0 := by omega
  have hnC_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
  have hcoeff_ne : (1 : ℂ) / n ≠ 0 := div_ne_zero one_ne_zero hnC_ne
  have hP_deg : P.natDegree = n := by
    dsimp [P]
    have hdeg_term : (C ((1 : ℂ) / n) * X ^ n).natDegree = n :=
      natDegree_C_mul_X_pow n ((1 : ℂ) / n) hcoeff_ne
    have hdeg_lt : (X : ℂ[X]).natDegree < (C ((1 : ℂ) / n) * X ^ n).natDegree := by
      rw [natDegree_X, hdeg_term]
      omega
    rw [natDegree_add_eq_right_of_natDegree_lt hdeg_lt, hdeg_term]
  have hP0 : P.eval 0 = 0 := by
    simp [P, zero_pow hn_ne]
  have hP'_eq : P.derivative = 1 + X ^ (n - 1) := by
    dsimp [P]
    simp only [derivative_add, derivative_X, derivative_C_mul, derivative_pow]
    rw [mul_one, ← mul_assoc, ← C_mul, one_div_mul_cancel hnC_ne, C_1, one_mul]
  have hP'0 : P.derivative.eval 0 = 1 := by
    simp [hP'_eq, zero_pow hnm1_ne]
  have hcrit_val : ∀ w : ℂ, P.derivative.eval w = 0 →
      ‖P.eval w / w‖ = ((n : ℝ) - 1) / (n : ℝ) := by
    intro w hw
    have hw' : 1 + w ^ (n - 1) = 0 := by simpa [hP'_eq] using hw
    have hw_pow : w ^ (n - 1) = -1 := by linear_combination hw'
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow hnm1_ne] at hw_pow
      norm_num at hw_pow
    have hw_pown : w ^ n = -w := by
      calc w ^ n = w ^ (n - 1 + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
        _ = w ^ (n - 1) * w := pow_succ w (n - 1)
        _ = -w := by rw [hw_pow, neg_one_mul]
    have hPw : P.eval w = (((n : ℂ) - 1) / n) * w := by
      dsimp [P]
      simp only [eval_add, eval_X, eval_mul, eval_C, eval_pow, hw_pown]
      field_simp [hnC_ne]
      ring
    rw [hPw, mul_div_cancel_right₀ _ hw_ne]
    have hcast : (((n : ℂ) - 1) / n : ℂ) = ((((n : ℝ) - 1) / (n : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by positivity))]
  let w₀ : ℂ := Complex.exp (Complex.I * Real.pi / ((n : ℂ) - 1))
  have hnm1C_ne : (n : ℂ) - 1 ≠ 0 := by
    intro h0
    have hn1 : (n : ℂ) = 1 := sub_eq_zero.mp h0
    have hn1' : n = 1 := by exact_mod_cast hn1
    omega
  have hw₀_pow : w₀ ^ (n - 1) = -1 := by
    dsimp [w₀]
    rw [← Complex.exp_nat_mul]
    have hcast_sub : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hcast_sub, mul_div_cancel₀ _ hnm1C_ne, mul_comm, Complex.exp_pi_mul_I]
  have hw₀ : P.derivative.eval w₀ = 0 := by
    simp [hP'_eq, hw₀_pow]
  refine ⟨hP_deg, hP0, hP'0, ?_⟩
  rw [Polynomial.smaleNormalizedVal_def]
  refine le_antisymm ?_ ?_
  · have hbdd : BddBelow ((fun w : ℂ ↦ ‖P.eval w / w‖) '' {w : ℂ | P.derivative.eval w = 0}) :=
      ⟨0, by rintro _ ⟨v, _, rfl⟩; positivity⟩
    exact (csInf_le hbdd ⟨w₀, hw₀, rfl⟩).trans (le_of_eq (hcrit_val w₀ hw₀))
  · refine le_csInf ⟨_, w₀, hw₀, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    exact le_of_eq (hcrit_val w hw).symm

/-- Assuming the weak Smale Mean Value Conjecture (`Polynomial.SmaleMeanValueConjectureWeak`),
the normalized supremum constant $M_0$ equals $1$ (so the second disjunct of Conjecture 1.4
holds). -/
theorem smaleNormalizedSupConst_eq_one_of_smaleWeak
    (h : Polynomial.SmaleMeanValueConjectureWeak) :
    smaleNormalizedSupConst = 1 := by
  rw [smaleNormalizedSupConst_def]
  let S : Set ℝ := Polynomial.smaleNormalizedVal ''
    {P : ℂ[X] | 2 ≤ P.natDegree ∧ P.eval 0 = 0 ∧ P.derivative.eval 0 = 1}
  change sSup S = 1
  have h_le_one : ∀ P : ℂ[X],
      2 ≤ P.natDegree → P.eval 0 = 0 → P.derivative.eval 0 = 1 →
      Polynomial.smaleNormalizedVal P ≤ 1 := by
    intro P hP2 hP0 hP'0
    have hz0 : P.derivative.eval 0 ≠ 0 := by rw [hP'0]; exact one_ne_zero
    have h1 := (Polynomial.smaleMeanValueConjectureWeak_iff.mp h) P hP2 0 hz0
    rw [hP'0, norm_one] at h1
    have heq : (fun w : ℂ ↦ ‖P.eval 0 - P.eval w‖ / ‖0 - w‖) =
        (fun w : ℂ ↦ ‖P.eval w / w‖) := by
      ext w
      rw [hP0, zero_sub, zero_sub, norm_neg, norm_neg, norm_div]
    rw [Polynomial.smaleNormalizedVal_def, ← heq]
    exact h1
  have hBdd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro _ ⟨P, ⟨hP2, hP0, hP'0⟩, rfl⟩
    exact h_le_one P hP2 hP0 hP'0
  have hNonempty : S.Nonempty := by
    obtain ⟨hdeg, h0, h'0, _⟩ := smaleNormalizedVal_extremal_poly 2 le_rfl
    exact ⟨_, ⟨_, ⟨by omega, h0, h'0⟩, rfl⟩⟩
  refine le_antisymm (csSup_le hNonempty ?_) ?_
  · rintro _ ⟨P, ⟨hP2, hP0, hP'0⟩, rfl⟩
    exact h_le_one P hP2 hP0 hP'0
  · by_contra! hlt
    have hpos : 0 < 1 - sSup S := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - sSup S))
    let n : ℕ := k + 2
    obtain ⟨hdeg, h0, h'0, hval⟩ := smaleNormalizedVal_extremal_poly n (by omega)
    have hmem : ((n : ℝ) - 1) / (n : ℝ) ∈ S := by
      rw [← hval]
      exact ⟨_, ⟨by omega, h0, h'0⟩, rfl⟩
    have hle : ((n : ℝ) - 1) / (n : ℝ) ≤ sSup S := le_csSup hBdd hmem
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hkn : (k : ℝ) < (n : ℝ) := by
      dsimp [n]
      push_cast
      linarith
    have hk_lt : 1 / (1 - sSup S) < (n : ℝ) := hk.trans hkn
    have hmul1 : 1 < (n : ℝ) * (1 - sSup S) := (div_lt_iff₀ hpos).mp hk_lt
    have hmul2 : (n : ℝ) - 1 ≤ sSup S * (n : ℝ) := (div_le_iff₀ hn_pos).mp hle
    linarith

private lemma one_le_sSup_of_nat_ratio {S : Set ℝ} (hBdd : BddAbove S)
    (hmem : ∀ n : ℕ, 2 ≤ n → ((n : ℝ) - 1) / (n : ℝ) ∈ S) :
    1 ≤ sSup S := by
  by_contra! hlt
  have hpos : 0 < 1 - sSup S := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - sSup S))
  have hle : (((k + 2 : ℕ) : ℝ) - 1) / ((k + 2 : ℕ) : ℝ) ≤ sSup S :=
    le_csSup hBdd (hmem (k + 2) (by omega))
  have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hkn : (k : ℝ) < ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
  have hk_lt : 1 / (1 - sSup S) < ((k + 2 : ℕ) : ℝ) := hk.trans hkn
  have hmul1 : 1 < ((k + 2 : ℕ) : ℝ) * (1 - sSup S) := (div_lt_iff₀ hpos).mp hk_lt
  have hmul2 : ((k + 2 : ℕ) : ℝ) - 1 ≤ sSup S * ((k + 2 : ℕ) : ℝ) :=
    (div_le_iff₀ hn_pos).mp hle
  linarith

/-- Assuming the repaired inequality form of Conjecture 1.4
(`Polynomial.SmaleNormalizedMeanValueConjecture`), the normalized supremum constant $M_0$ equals
$1$ (so the second disjunct of Conjecture 1.4 holds). -/
theorem smaleNormalizedSupConst_eq_one_of_smaleNormalized
    (h : Polynomial.SmaleNormalizedMeanValueConjecture) :
    smaleNormalizedSupConst = 1 := by
  rw [smaleNormalizedSupConst_def]
  let S : Set ℝ := Polynomial.smaleNormalizedVal ''
    {P : ℂ[X] | 2 ≤ P.natDegree ∧ P.eval 0 = 0 ∧ P.derivative.eval 0 = 1}
  change sSup S = 1
  have h_le_one : ∀ P : ℂ[X],
      2 ≤ P.natDegree → P.eval 0 = 0 → P.derivative.eval 0 = 1 →
      Polynomial.smaleNormalizedVal P ≤ 1 := by
    intro P hP2 hP0 hP'0
    have h1 := (Polynomial.smaleNormalizedMeanValueConjecture_iff.mp h) P hP2 hP0 hP'0
    have hn_pos : (0 : ℝ) < (P.natDegree : ℝ) := by exact_mod_cast (by omega : 0 < P.natDegree)
    have hcoeff : ((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      linarith
    exact h1.trans hcoeff
  have hBdd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro _ ⟨P, ⟨hP2, hP0, hP'0⟩, rfl⟩
    exact h_le_one P hP2 hP0 hP'0
  have hNonempty : S.Nonempty := by
    obtain ⟨hdeg, h0, h'0, _⟩ := smaleNormalizedVal_extremal_poly 2 le_rfl
    exact ⟨_, ⟨_, ⟨by omega, h0, h'0⟩, rfl⟩⟩
  refine le_antisymm (csSup_le hNonempty ?_) (one_le_sSup_of_nat_ratio hBdd fun n hn ↦ ?_)
  · rintro _ ⟨P, ⟨hP2, hP0, hP'0⟩, rfl⟩
    exact h_le_one P hP2 hP0 hP'0
  · obtain ⟨hdeg, h0, h'0, hval⟩ := smaleNormalizedVal_extremal_poly n hn
    rw [← hval]
    exact ⟨_, ⟨by omega, h0, h'0⟩, rfl⟩

/-- The repaired disjunctive Conjecture 1.4 (`SmaleNormalizedMeanValueConjectureDisj`) is
equivalent to $M_0 = 1$, since the inequality $S_0(P) \le (n - 1)/n$ already implies $M_0 = 1$. -/
theorem smaleNormalizedMeanValueConjectureDisj_iff_supConst_eq_one :
    SmaleNormalizedMeanValueConjectureDisj ↔ smaleNormalizedSupConst = 1 := by
  rw [smaleNormalizedMeanValueConjectureDisj_iff]
  exact ⟨fun h ↦ h.elim smaleNormalizedSupConst_eq_one_of_smaleNormalized id, Or.inr⟩

private lemma smaleRatio_le_one_of_smaleWeak
    (h : Polynomial.SmaleMeanValueConjectureWeak) {P : ℂ[X]} (hP2 : 2 ≤ P.natDegree)
    {z : ℂ} (hz : P.derivative.eval z ≠ 0) :
    Polynomial.smaleRatio P z ≤ 1 := by
  rw [Polynomial.smaleRatio_def]
  have h1 := (Polynomial.smaleMeanValueConjectureWeak_iff.mp h) P hP2 z hz
  have hpos : 0 < ‖P.derivative.eval z‖ := norm_pos_iff.mpr hz
  calc (‖P.derivative.eval z‖)⁻¹ *
        sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
          {w : ℂ | P.derivative.eval w = 0})
      ≤ (‖P.derivative.eval z‖)⁻¹ * ‖P.derivative.eval z‖ := by gcongr
    _ = 1 := inv_mul_cancel₀ hpos.ne'

private lemma exists_deriv_eval_ne_zero {P : ℂ[X]} (hP2 : 2 ≤ P.natDegree) :
    ∃ z : ℂ, P.derivative.eval z ≠ 0 := by
  have hP'_deg : 1 ≤ P.derivative.natDegree := by
    rw [natDegree_derivative]
    omega
  have hP'_ne : P.derivative ≠ 0 := fun h0 ↦ by simp [h0] at hP'_deg
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset P.derivative.roots.toFinset
  refine ⟨z, fun h0 ↦ hz ?_⟩
  exact Multiset.mem_toFinset.mpr ((mem_roots hP'_ne).mpr h0)

/-- Assuming the weak Smale Mean Value Conjecture (`Polynomial.SmaleMeanValueConjectureWeak`),
the unnormalized universal supremum constant $M$ equals $1$. -/
theorem smaleSupConst_eq_one_of_smaleWeak
    (h : Polynomial.SmaleMeanValueConjectureWeak) :
    smaleSupConst = 1 := by
  rw [smaleSupConst_def]
  let S : Set ℝ := Polynomial.smaleConst '' {P : ℂ[X] | 2 ≤ P.natDegree}
  change sSup S = 1
  have h_le_one : ∀ P : ℂ[X], 2 ≤ P.natDegree → Polynomial.smaleConst P ≤ 1 := by
    intro P hP2
    rw [Polynomial.smaleConst_def]
    obtain ⟨z₀, hz₀⟩ := exists_deriv_eval_ne_zero hP2
    refine csSup_le ⟨_, z₀, hz₀, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact smaleRatio_le_one_of_smaleWeak h hP2 hz
  have hBdd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro _ ⟨P, hP2, rfl⟩
    exact h_le_one P hP2
  have hNonempty : S.Nonempty :=
    ⟨_, ⟨(X ^ 2 : ℂ[X]), by rw [Set.mem_ofPred_eq, natDegree_X_pow], rfl⟩⟩
  refine le_antisymm (csSup_le hNonempty ?_) ?_
  · rintro _ ⟨P, hP2, rfl⟩
    exact h_le_one P hP2
  · by_contra! hlt
    have hpos : 0 < 1 - sSup S := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - sSup S))
    let n : ℕ := k + 2
    let P : ℂ[X] := X + C ((1 : ℂ) / n) * X ^ n
    obtain ⟨hdeg, h0, h'0, hval⟩ := smaleNormalizedVal_extremal_poly n (by omega)
    have hP2 : 2 ≤ P.natDegree := by
      dsimp [P]
      omega
    have hz0 : P.derivative.eval 0 ≠ 0 := by rw [h'0]; exact one_ne_zero
    have hratio0 : Polynomial.smaleRatio P 0 = ((n : ℝ) - 1) / (n : ℝ) := by
      rw [Polynomial.smaleRatio_def, h'0, norm_one, inv_one, one_mul]
      have heq : (fun w : ℂ ↦ ‖P.eval 0 - P.eval w‖ / ‖0 - w‖) =
          (fun w : ℂ ↦ ‖P.eval w / w‖) := by
        ext w
        rw [h0, zero_sub, zero_sub, norm_neg, norm_neg, norm_div]
      rw [heq, ← Polynomial.smaleNormalizedVal_def, hval]
    have hBddP : BddAbove (Polynomial.smaleRatio P '' {z : ℂ | P.derivative.eval z ≠ 0}) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact smaleRatio_le_one_of_smaleWeak h hP2 hz
    have hle_const : ((n : ℝ) - 1) / (n : ℝ) ≤ Polynomial.smaleConst P := by
      rw [← hratio0, Polynomial.smaleConst_def]
      exact le_csSup hBddP ⟨0, hz0, rfl⟩
    have hmem : Polynomial.smaleConst P ∈ S := ⟨P, hP2, rfl⟩
    have hle : ((n : ℝ) - 1) / (n : ℝ) ≤ sSup S := hle_const.trans (le_csSup hBdd hmem)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hkn : (k : ℝ) < (n : ℝ) := by
      dsimp [n]
      push_cast
      linarith
    have hk_lt : 1 / (1 - sSup S) < (n : ℝ) := hk.trans hkn
    have hmul1 : 1 < (n : ℝ) * (1 - sSup S) := (div_lt_iff₀ hpos).mp hk_lt
    have hmul2 : (n : ℝ) - 1 ≤ sSup S * (n : ℝ) := (div_le_iff₀ hn_pos).mp hle
    linarith

/-- The condition $M = 1$ (`SMALE.tex`, line 146) is equivalent to the weak Smale Mean Value
Conjecture (`Polynomial.SmaleMeanValueConjectureWeak`). -/
theorem smaleSupConst_eq_one_iff_smaleWeak :
    smaleSupConst = 1 ↔ Polynomial.SmaleMeanValueConjectureWeak := by
  refine ⟨fun hM ↦ Polynomial.smaleMeanValueConjectureWeak_iff.mpr ?_,
    smaleSupConst_eq_one_of_smaleWeak⟩
  intro P hP2 z hz
  have hratio_le_four : ∀ {Q : ℂ[X]}, 2 ≤ Q.natDegree → ∀ {u : ℂ},
      Q.derivative.eval u ≠ 0 → Polynomial.smaleRatio Q u ≤ 4 := by
    intro Q hQ2 u hu
    rw [Polynomial.smaleRatio_def]
    have h1 := Polynomial.sInf_crit_norm_sub_div_le_four_mul hQ2 hu
    have hpos : 0 < ‖Q.derivative.eval u‖ := norm_pos_iff.mpr hu
    calc (‖Q.derivative.eval u‖)⁻¹ *
          sInf ((fun w : ℂ ↦ ‖Q.eval u - Q.eval w‖ / ‖u - w‖) ''
            {w : ℂ | Q.derivative.eval w = 0})
        ≤ (‖Q.derivative.eval u‖)⁻¹ * (4 * ‖Q.derivative.eval u‖) := by gcongr
      _ = 4 := by rw [mul_comm (4 : ℝ), ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  have hBddP : ∀ {Q : ℂ[X]}, 2 ≤ Q.natDegree →
      BddAbove (Polynomial.smaleRatio Q '' {u : ℂ | Q.derivative.eval u ≠ 0}) := by
    intro Q hQ2
    refine ⟨4, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hratio_le_four hQ2 hu
  have hconst_le_four : ∀ {Q : ℂ[X]}, 2 ≤ Q.natDegree → Polynomial.smaleConst Q ≤ 4 := by
    intro Q hQ2
    rw [Polynomial.smaleConst_def]
    obtain ⟨u₀, hu₀⟩ := exists_deriv_eval_ne_zero hQ2
    refine csSup_le ⟨_, u₀, hu₀, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hratio_le_four hQ2 hu
  have hBddS : BddAbove (Polynomial.smaleConst '' {Q : ℂ[X] | 2 ≤ Q.natDegree}) := by
    refine ⟨4, ?_⟩
    rintro _ ⟨Q, hQ2, rfl⟩
    exact hconst_le_four hQ2
  have hratio_le_one : Polynomial.smaleRatio P z ≤ 1 := by
    have h1 : Polynomial.smaleRatio P z ≤ Polynomial.smaleConst P := by
      rw [Polynomial.smaleConst_def]
      exact le_csSup (hBddP hP2) ⟨z, hz, rfl⟩
    have h2 : Polynomial.smaleConst P ≤ smaleSupConst := by
      rw [smaleSupConst_def]
      exact le_csSup hBddS ⟨P, hP2, rfl⟩
    linarith
  rw [Polynomial.smaleRatio_def] at hratio_le_one
  have hpos : 0 < ‖P.derivative.eval z‖ := norm_pos_iff.mpr hz
  calc sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
          {w : ℂ | P.derivative.eval w = 0})
      = ‖P.derivative.eval z‖ *
          ((‖P.derivative.eval z‖)⁻¹ *
            sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
              {w : ℂ | P.derivative.eval w = 0})) := by
        rw [mul_inv_cancel_left₀ hpos.ne']
    _ ≤ ‖P.derivative.eval z‖ * 1 := by gcongr
    _ = ‖P.derivative.eval z‖ := mul_one _

/-- The cubic monomial $P(z) = z^3$ satisfies $S(z^3) = 1/3$. -/
theorem smaleConst_cubic_monomial : Polynomial.smaleConst (X ^ 3) = 1 / 3 := by
  let P : ℂ[X] := X ^ 3
  change Polynomial.smaleConst P = 1 / 3
  have hP' : P.derivative = C (3 : ℂ) * X ^ 2 := by
    dsimp [P]
    simp [derivative_pow, C_ofNat]
  have hcrit_iff : ∀ w : ℂ, P.derivative.eval w = 0 ↔ w = 0 := by
    intro w
    rw [hP']
    simp [pow_eq_zero_iff]
  have hcrit_set : {w : ℂ | P.derivative.eval w = 0} = {0} := by
    ext w
    exact hcrit_iff w
  have hnoncrit_iff : ∀ z : ℂ, P.derivative.eval z ≠ 0 ↔ z ≠ 0 := fun z ↦
    not_congr (hcrit_iff z)
  have hratio : ∀ z : ℂ, P.derivative.eval z ≠ 0 → Polynomial.smaleRatio P z = 1 / 3 := by
    intro z hz
    have hz0 : z ≠ 0 := (hnoncrit_iff z).mp hz
    have hznorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    rw [Polynomial.smaleRatio_def, hcrit_set, Set.image_singleton, csInf_singleton]
    have hnum : ‖P.eval z - P.eval 0‖ / ‖z - 0‖ = ‖z‖ ^ 2 := by
      dsimp [P]
      simp only [eval_pow, eval_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, norm_pow]
      field_simp [hznorm]
    have hden : ‖P.derivative.eval z‖ = 3 * ‖z‖ ^ 2 := by
      rw [hP']
      simp [norm_pow]
    rw [hnum, hden]
    field_simp [hznorm]
  have himg : Polynomial.smaleRatio P '' {z : ℂ | P.derivative.eval z ≠ 0} = {1 / 3} := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hratio z hz
    · rintro rfl
      have h1 : P.derivative.eval 1 ≠ 0 := (hnoncrit_iff 1).mpr one_ne_zero
      exact ⟨1, h1, hratio 1 h1⟩
  rw [Polynomial.smaleConst_def, himg, csSup_singleton]

/-- The literal equality $S(P) = (\deg P - 1)/\deg P$ fails across polynomials of degree
$n \ge 2$, as witnessed by $P(z) = z^3$ where $S(z^3) = 1/3 \ne 2/3$. -/
theorem not_forall_smaleConst_eq_sharp :
    ¬ ∀ P : ℂ[X], 2 ≤ P.natDegree →
      Polynomial.smaleConst P = ((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ) := by
  intro h
  have hdeg : (X ^ 3 : ℂ[X]).natDegree = 3 := natDegree_X_pow 3
  have h3 := h (X ^ 3) (by omega)
  rw [smaleConst_cubic_monomial, hdeg] at h3
  norm_num at h3

/-- The repaired sharp $S(P)$ condition
$\forall P,\, \deg P \ge 2 \implies S(P) \le (\deg P - 1)/\deg P$ (`SMALE.tex`, line 146) is
equivalent to `Polynomial.SmaleMeanValueConjectureSharp`. -/
theorem forall_smaleConst_le_iff_smaleSharp :
    (∀ P : ℂ[X], 2 ≤ P.natDegree →
      Polynomial.smaleConst P ≤ ((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ)) ↔
      Polynomial.SmaleMeanValueConjectureSharp := by
  have hBdd : ∀ {P : ℂ[X]}, 2 ≤ P.natDegree →
      BddAbove (Polynomial.smaleRatio P '' {z : ℂ | P.derivative.eval z ≠ 0}) := by
    intro P hP2
    refine ⟨4, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [Polynomial.smaleRatio_def]
    have h1 := Polynomial.sInf_crit_norm_sub_div_le_four_mul hP2 hz
    have hpos : 0 < ‖P.derivative.eval z‖ := norm_pos_iff.mpr hz
    calc (‖P.derivative.eval z‖)⁻¹ *
          sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
            {w : ℂ | P.derivative.eval w = 0})
        ≤ (‖P.derivative.eval z‖)⁻¹ * (4 * ‖P.derivative.eval z‖) := by gcongr
      _ = 4 := by rw [mul_comm (4 : ℝ), ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  constructor
  · intro hS
    rw [Polynomial.smaleMeanValueConjectureSharp_iff]
    intro P hP2 z hz
    have h1 : Polynomial.smaleRatio P z ≤ Polynomial.smaleConst P := by
      rw [Polynomial.smaleConst_def]
      exact le_csSup (hBdd hP2) ⟨z, hz, rfl⟩
    have h2 : Polynomial.smaleRatio P z ≤ ((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ) :=
      h1.trans (hS P hP2)
    rw [Polynomial.smaleRatio_def] at h2
    have hpos : 0 < ‖P.derivative.eval z‖ := norm_pos_iff.mpr hz
    calc sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
            {w : ℂ | P.derivative.eval w = 0})
        = ‖P.derivative.eval z‖ *
            ((‖P.derivative.eval z‖)⁻¹ *
              sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
                {w : ℂ | P.derivative.eval w = 0})) := by
          rw [mul_inv_cancel_left₀ hpos.ne']
      _ ≤ ‖P.derivative.eval z‖ * (((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ)) := by gcongr
      _ = ((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ) * ‖P.derivative.eval z‖ := mul_comm _ _
  · intro hSharp P hP2
    rw [Polynomial.smaleConst_def]
    obtain ⟨z₀, hz₀⟩ := exists_deriv_eval_ne_zero hP2
    refine csSup_le ⟨_, z₀, hz₀, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [Polynomial.smaleRatio_def]
    have h1 := (Polynomial.smaleMeanValueConjectureSharp_iff.mp hSharp) P hP2 z hz
    have hpos : 0 < ‖P.derivative.eval z‖ := norm_pos_iff.mpr hz
    calc (‖P.derivative.eval z‖)⁻¹ *
          sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
            {w : ℂ | P.derivative.eval w = 0})
        ≤ (‖P.derivative.eval z‖)⁻¹ *
            (((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ) * ‖P.derivative.eval z‖) := by gcongr
      _ = ((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ) := by
          rw [mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one]

private lemma exists_crit_point {P : ℂ[X]} (hP : 2 ≤ P.natDegree) :
    ∃ w : ℂ, P.derivative.eval w = 0 := by
  have hP'_deg : 1 ≤ P.derivative.natDegree := by
    rw [natDegree_derivative]
    omega
  have hP'_ne : P.derivative ≠ 0 := fun h ↦ by simp [h] at hP'_deg
  have hsplits : P.derivative.Splits := IsAlgClosed.splits P.derivative
  obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero (hsplits.roots_ne_zero (by omega))
  exact ⟨w, (mem_roots hP'_ne).mp hw⟩

private lemma dubininSugawaRatio_nonneg {P : ℂ[X]} (hP2 : 2 ≤ P.natDegree) (z : ℂ) :
    0 ≤ Polynomial.dubininSugawaRatio P z := by
  rw [Polynomial.dubininSugawaRatio_def]
  obtain ⟨w₀, hw₀_eval⟩ := exists_crit_point hP2
  have hP'_ne : P.derivative ≠ 0 := fun h ↦ by
    have hdeg := natDegree_derivative (p := P)
    rw [h, natDegree_zero] at hdeg
    omega
  have hfin_crit : ({w : ℂ | P.derivative.eval w = 0} : Set ℂ).Finite :=
    P.derivative.roots.toFinset.finite_toSet.subset fun v hv ↦
      Multiset.mem_toFinset.mpr ((mem_roots hP'_ne).mpr hv)
  have hsSup_nonneg : 0 ≤ sSup
      ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) '' {w : ℂ | P.derivative.eval w = 0}) :=
    le_trans (by positivity) (le_csSup (hfin_crit.image _).bddAbove ⟨w₀, hw₀_eval, rfl⟩)
  exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hsSup_nonneg

/-- The Dubinin–Sugawa polynomial constant condition
$\forall P,\, \deg P \ge 2 \implies (\deg P)^{-1} \le DS(P)$ (`SMALE.tex`, line 205) is
equivalent to `Polynomial.DubininSugawaDualConjecture`. -/
theorem forall_dubininSugawaConst_ge_iff :
    (∀ P : ℂ[X], 2 ≤ P.natDegree →
      ((P.natDegree : ℝ))⁻¹ ≤ Polynomial.dubininSugawaConst P) ↔
      Polynomial.DubininSugawaDualConjecture := by
  have hBdd : ∀ {P : ℂ[X]}, 2 ≤ P.natDegree →
      BddBelow (Polynomial.dubininSugawaRatio P '' {z : ℂ | P.derivative.eval z ≠ 0}) := by
    intro P hP2
    refine ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact dubininSugawaRatio_nonneg hP2 z
  constructor
  · intro hDS
    rw [Polynomial.dubininSugawaDualConjecture_iff]
    intro P hP2 z hz
    have h1 : Polynomial.dubininSugawaConst P ≤ Polynomial.dubininSugawaRatio P z := by
      rw [Polynomial.dubininSugawaConst_def]
      exact csInf_le (hBdd hP2) ⟨z, hz, rfl⟩
    have h2 : ((P.natDegree : ℝ))⁻¹ ≤ Polynomial.dubininSugawaRatio P z :=
      (hDS P hP2).trans h1
    rw [Polynomial.dubininSugawaRatio_def] at h2
    have hpos : 0 < ‖P.derivative.eval z‖ := norm_pos_iff.mpr hz
    calc ‖P.derivative.eval z‖ / (P.natDegree : ℝ)
        = ‖P.derivative.eval z‖ * ((P.natDegree : ℝ))⁻¹ := div_eq_mul_inv _ _
      _ ≤ ‖P.derivative.eval z‖ *
            ((‖P.derivative.eval z‖)⁻¹ *
              sSup ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
                {w : ℂ | P.derivative.eval w = 0})) := by gcongr
      _ = sSup ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
            {w : ℂ | P.derivative.eval w = 0}) := by
          rw [mul_inv_cancel_left₀ hpos.ne']
  · intro hConj P hP2
    rw [Polynomial.dubininSugawaConst_def]
    obtain ⟨z₀, hz₀⟩ := exists_deriv_eval_ne_zero hP2
    refine le_csInf ⟨_, z₀, hz₀, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [Polynomial.dubininSugawaRatio_def]
    have h1 := (Polynomial.dubininSugawaDualConjecture_iff.mp hConj) P hP2 z hz
    have hpos : 0 < ‖P.derivative.eval z‖ := norm_pos_iff.mpr hz
    calc ((P.natDegree : ℝ))⁻¹
        = (‖P.derivative.eval z‖)⁻¹ * (‖P.derivative.eval z‖ / (P.natDegree : ℝ)) := by
          rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ (‖P.derivative.eval z‖)⁻¹ *
            sSup ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
              {w : ℂ | P.derivative.eval w = 0}) := by gcongr

end SectionOneSuprema

section FactoredComplexPoly

/-- The polynomial-ring representative `factoredAsPoly a` of a degree-`n` factored polynomial over
$\mathbb{C}$ is monic. -/
theorem monic_factoredAsPoly {n : ℕ} (a : Fin n → ℂ) : (factoredAsPoly a).Monic := by
  rw [factoredAsPoly_def]
  exact monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (a i)

/-- The polynomial-ring representative `factoredAsPoly a` of a degree-`n` factored polynomial over
$\mathbb{C}$ has natural degree `n`. -/
theorem natDegree_factoredAsPoly {n : ℕ} (a : Fin n → ℂ) : (factoredAsPoly a).natDegree = n := by
  rw [factoredAsPoly_def, natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (a i)]
  simp

private lemma complex_mul_star_le_iff (c : ℝ) (p q : ℂ) :
    p * star p ≤ ((c ^ 2 : ℝ) : ℂ) • (q * star q) ↔ ‖p‖ ^ 2 ≤ c ^ 2 * ‖q‖ ^ 2 := by
  have h1 : p * star p = (((‖p‖ ^ 2 : ℝ)) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have h2 : ((c ^ 2 : ℝ) : ℂ) • (q * star q) = (((c ^ 2 * ‖q‖ ^ 2 : ℝ)) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, smul_eq_mul,
      ← Complex.ofReal_mul]
  rw [h1, h2, Complex.real_le_real]

private lemma complex_smul_mul_star_le_iff (c : ℝ) (q p : ℂ) :
    ((c ^ 2 : ℝ) : ℂ) • (q * star q) ≤ p * star p ↔ c ^ 2 * ‖q‖ ^ 2 ≤ ‖p‖ ^ 2 := by
  have h1 : p * star p = (((‖p‖ ^ 2 : ℝ)) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have h2 : ((c ^ 2 : ℝ) : ℂ) • (q * star q) = (((c ^ 2 * ‖q‖ ^ 2 : ℝ)) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, smul_eq_mul,
      ← Complex.ofReal_mul]
  rw [h1, h2, Complex.real_le_real]

private lemma complex_div_le_mul_iff {c x y z : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 < y)
    (hz : 0 ≤ z) :
    x / y ≤ c * z ↔ x ^ 2 ≤ c ^ 2 * (y * z) ^ 2 := by
  rw [div_le_iff₀ hy]
  have hrhs : c ^ 2 * (y * z) ^ 2 = (c * z * y) ^ 2 := by ring
  rw [hrhs]
  have hnonneg : 0 ≤ c * z * y := by positivity
  constructor
  · intro h
    exact pow_le_pow_left₀ hx h 2
  · intro h
    nlinarith

private lemma complex_mul_le_div_iff {c x y z : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 < y)
    (hz : 0 ≤ z) :
    c * z ≤ x / y ↔ c ^ 2 * (y * z) ^ 2 ≤ x ^ 2 := by
  rw [le_div_iff₀ hy]
  have hlhs : c ^ 2 * (y * z) ^ 2 = (c * z * y) ^ 2 := by ring
  rw [hlhs]
  have hnonneg : 0 ≤ c * z * y := by positivity
  constructor
  · intro h
    exact pow_le_pow_left₀ hnonneg h 2
  · intro h
    nlinarith

end FactoredComplexPoly

section StrongEquivalenceOverComplex

/-- Over $\mathcal{A} = \mathbb{C}$, `CStarStrongSmaleConjectureWeak ℂ n` is equivalent to
`CStarSmaleConjectureWeak ℂ n`. -/
theorem cstarStrongSmaleWeak_complex_iff (n : ℕ) :
    CStarStrongSmaleConjectureWeak ℂ n ↔ CStarSmaleConjectureWeak ℂ n := by
  refine ⟨cstarStrongSmaleWeak_implies_cstarSmaleWeak, fun h ↦ ?_⟩
  rw [cstarStrongSmaleConjectureWeak_iff_of_starOrderedRing]
  intro hn a z hz
  obtain ⟨w, hw, hle⟩ := (cstarSmaleConjectureWeak_def ℂ n).mp h hn a z hz
  refine ⟨w, hw, ?_⟩
  have hzw : z - w ≠ 0 := fun h0 ↦ hz ((sub_eq_zero.mp h0).symm ▸ hw)
  have hy : 0 < ‖z - w‖ := norm_pos_iff.mpr hzw
  have hsq : ‖factoredPoly a z - factoredPoly a w‖ ^ 2 ≤
      1 ^ 2 * (‖z - w‖ * ‖factoredPolyDeriv a z‖) ^ 2 := by
    have := (complex_div_le_mul_iff zero_le_one (norm_nonneg _) hy (norm_nonneg _)).mp
      (by simpa using hle)
    simpa using this
  have hord := (complex_mul_star_le_iff 1 (factoredPoly a z - factoredPoly a w)
    ((z - w) * factoredPolyDeriv a z)).mpr (by simpa [norm_mul, mul_pow] using hsq)
  simpa [star_mul, mul_assoc, mul_left_comm, mul_comm] using hord

/-- Over $\mathcal{A} = \mathbb{C}$, `CStarStrongSmaleConjectureSharp ℂ n` is equivalent to
`CStarSmaleConjectureSharp ℂ n`. -/
theorem cstarStrongSmaleSharp_complex_iff (n : ℕ) :
    CStarStrongSmaleConjectureSharp ℂ n ↔ CStarSmaleConjectureSharp ℂ n := by
  refine ⟨cstarStrongSmaleSharp_implies_cstarSmaleSharp, fun h ↦ ?_⟩
  rw [cstarStrongSmaleConjectureSharp_iff_of_starOrderedRing]
  intro hn a z hz
  obtain ⟨w, hw, hle⟩ := (cstarSmaleConjectureSharp_def ℂ n).mp h hn a z hz
  refine ⟨w, hw, ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hc : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := div_nonneg (by linarith) (by linarith)
  have hzw : z - w ≠ 0 := fun h0 ↦ hz ((sub_eq_zero.mp h0).symm ▸ hw)
  have hy : 0 < ‖z - w‖ := norm_pos_iff.mpr hzw
  have hsq := (complex_div_le_mul_iff hc (norm_nonneg _) hy (norm_nonneg _)).mp hle
  have hord := (complex_mul_star_le_iff (((n : ℝ) - 1) / (n : ℝ))
    (factoredPoly a z - factoredPoly a w) ((z - w) * factoredPolyDeriv a z)).mpr
    (by simpa [norm_mul, mul_pow] using hsq)
  simpa [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_natCast, star_mul, mul_assoc, mul_left_comm, mul_comm] using hord

/-- Over $\mathcal{A} = \mathbb{C}$, `CStarStrongDubininSugawaConjecture ℂ n` is equivalent to
`CStarDubininSugawaConjecture ℂ n`. -/
theorem cstarStrongDubininSugawa_complex_iff (n : ℕ) :
    CStarStrongDubininSugawaConjecture ℂ n ↔ CStarDubininSugawaConjecture ℂ n := by
  rw [cstarStrongDubininSugawaConjecture_iff_of_starOrderedRing,
    cstarDubininSugawaConjecture_def]
  constructor
  · intro h hn a z hz
    obtain ⟨w, hw, hle⟩ := h hn a z hz
    refine ⟨w, hw, ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hc : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_pos.le
    have hzw : z - w ≠ 0 := fun h0 ↦ hz ((sub_eq_zero.mp h0).symm ▸ hw)
    have hy : 0 < ‖z - w‖ := norm_pos_iff.mpr hzw
    have hle' : (((n : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) •
        (((z - w) * factoredPolyDeriv a z) * star ((z - w) * factoredPolyDeriv a z)) ≤
        (factoredPoly a z - factoredPoly a w) * star (factoredPoly a z - factoredPoly a w) := by
      simpa [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, star_mul,
        mul_assoc, mul_left_comm, mul_comm] using hle
    have hsq := (complex_smul_mul_star_le_iff (n : ℝ)⁻¹ ((z - w) * factoredPolyDeriv a z)
      (factoredPoly a z - factoredPoly a w)).mp hle'
    have hdiv := (complex_mul_le_div_iff hc (norm_nonneg _) hy (norm_nonneg _)).mpr
      (by simpa [norm_mul, mul_pow] using hsq)
    simpa [div_eq_inv_mul] using hdiv
  · intro h hn a z hz
    obtain ⟨w, hw, hle⟩ := h hn a z hz
    refine ⟨w, hw, ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hc : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_pos.le
    have hzw : z - w ≠ 0 := fun h0 ↦ hz ((sub_eq_zero.mp h0).symm ▸ hw)
    have hy : 0 < ‖z - w‖ := norm_pos_iff.mpr hzw
    have hsq := (complex_mul_le_div_iff hc (norm_nonneg _) hy (norm_nonneg _)).mp
      (by simpa [div_eq_inv_mul] using hle)
    have hord := (complex_smul_mul_star_le_iff (n : ℝ)⁻¹ ((z - w) * factoredPolyDeriv a z)
      (factoredPoly a z - factoredPoly a w)).mpr (by simpa [norm_mul, mul_pow] using hsq)
    simpa [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, star_mul,
      mul_assoc, mul_left_comm, mul_comm] using hord

end StrongEquivalenceOverComplex

section ClassicalImplications

private lemma exists_crit_attaining_sInf {P : ℂ[X]} (hP : 2 ≤ P.natDegree) (z : ℂ) :
    ∃ w : ℂ, P.derivative.eval w = 0 ∧
      ‖P.eval z - P.eval w‖ / ‖z - w‖ =
        sInf ((fun v : ℂ ↦ ‖P.eval z - P.eval v‖ / ‖z - v‖) ''
          {v : ℂ | P.derivative.eval v = 0}) := by
  have hP'_deg : 1 ≤ P.derivative.natDegree := by
    rw [natDegree_derivative]
    omega
  have hP'_ne : P.derivative ≠ 0 := fun h ↦ by simp [h] at hP'_deg
  have hsplits : P.derivative.Splits := IsAlgClosed.splits P.derivative
  have hroots_ne : P.derivative.roots ≠ 0 := hsplits.roots_ne_zero (by omega)
  obtain ⟨w0, hw0⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
  let S : Finset ℂ := P.derivative.roots.toFinset
  have hS_ne : S.Nonempty := ⟨w0, Multiset.mem_toFinset.mpr hw0⟩
  let f : ℂ → ℝ := fun v ↦ ‖P.eval z - P.eval v‖ / ‖z - v‖
  obtain ⟨w, hwS, hw_min⟩ := Finset.exists_min_image S f hS_ne
  have hw : P.derivative.eval w = 0 := (mem_roots hP'_ne).mp (Multiset.mem_toFinset.mp hwS)
  refine ⟨w, hw, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨f w0, w0, (mem_roots hP'_ne).mp hw0, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hw_min v (Multiset.mem_toFinset.mpr ((mem_roots hP'_ne).mpr hv))
  · exact csInf_le ⟨0, by rintro _ ⟨v, _, rfl⟩; positivity⟩ ⟨w, hw, rfl⟩

private lemma exists_crit_attaining_sSup {P : ℂ[X]} (hP : 2 ≤ P.natDegree) (z : ℂ) :
    ∃ w : ℂ, P.derivative.eval w = 0 ∧
      ‖P.eval z - P.eval w‖ / ‖z - w‖ =
        sSup ((fun v : ℂ ↦ ‖P.eval z - P.eval v‖ / ‖z - v‖) ''
          {v : ℂ | P.derivative.eval v = 0}) := by
  have hP'_deg : 1 ≤ P.derivative.natDegree := by
    rw [natDegree_derivative]
    omega
  have hP'_ne : P.derivative ≠ 0 := fun h ↦ by simp [h] at hP'_deg
  have hsplits : P.derivative.Splits := IsAlgClosed.splits P.derivative
  have hroots_ne : P.derivative.roots ≠ 0 := hsplits.roots_ne_zero (by omega)
  obtain ⟨w0, hw0⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
  let S : Finset ℂ := P.derivative.roots.toFinset
  have hS_ne : S.Nonempty := ⟨w0, Multiset.mem_toFinset.mpr hw0⟩
  let f : ℂ → ℝ := fun v ↦ ‖P.eval z - P.eval v‖ / ‖z - v‖
  obtain ⟨w, hwS, hw_max⟩ := Finset.exists_max_image S f hS_ne
  have hw : P.derivative.eval w = 0 := (mem_roots hP'_ne).mp (Multiset.mem_toFinset.mp hwS)
  refine ⟨w, hw, le_antisymm ?_ ?_⟩
  · have hbdd : BddAbove (f '' {v : ℂ | P.derivative.eval v = 0}) := by
      refine (S.image f).bddAbove.mono ?_
      rintro _ ⟨v, hv, rfl⟩
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨v, Multiset.mem_toFinset.mpr ((mem_roots hP'_ne).mpr hv), rfl⟩
    exact le_csSup hbdd ⟨w, hw, rfl⟩
  · refine csSup_le ⟨f w0, w0, (mem_roots hP'_ne).mp hw0, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hw_max v (Multiset.mem_toFinset.mpr ((mem_roots hP'_ne).mpr hv))

private lemma factoredAsPoly_setup {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℂ) {z : ℂ}
    (hz : factoredPolyDeriv a z ≠ 0) :
    2 ≤ (factoredAsPoly a).natDegree ∧
      (factoredAsPoly a).natDegree = n ∧
      (factoredAsPoly a).derivative.eval z ≠ 0 := by
  have hP_deg : (factoredAsPoly a).natDegree = n := natDegree_factoredAsPoly a
  exact ⟨by omega, hP_deg, by simpa using hz⟩

/-- Classical Weak Smale Mean Value Conjecture implies `CStarSmaleConjectureWeak ℂ n`. -/
theorem smaleMeanValueWeak_implies_cstarSmaleWeak_complex (n : ℕ)
    (h : Polynomial.SmaleMeanValueConjectureWeak) :
    CStarSmaleConjectureWeak ℂ n := by
  rw [cstarSmaleConjectureWeak_def]
  intro hn a z hz
  obtain ⟨hP2, _, hzP⟩ := factoredAsPoly_setup hn a hz
  obtain ⟨w, hwP, hw_eq⟩ := exists_crit_attaining_sInf hP2 z
  refine ⟨w, by simpa using hwP, ?_⟩
  have h1 := (Polynomial.smaleMeanValueConjectureWeak_iff.mp h) (factoredAsPoly a) hP2 z hzP
  rw [← hw_eq] at h1
  simpa using h1

/-- Classical Sharp Smale Mean Value Conjecture implies `CStarSmaleConjectureSharp ℂ n`. -/
theorem smaleMeanValueSharp_implies_cstarSmaleSharp_complex (n : ℕ)
    (h : Polynomial.SmaleMeanValueConjectureSharp) :
    CStarSmaleConjectureSharp ℂ n := by
  rw [cstarSmaleConjectureSharp_def]
  intro hn a z hz
  obtain ⟨hP2, hP_deg, hzP⟩ := factoredAsPoly_setup hn a hz
  obtain ⟨w, hwP, hw_eq⟩ := exists_crit_attaining_sInf hP2 z
  refine ⟨w, by simpa using hwP, ?_⟩
  have h1 := (Polynomial.smaleMeanValueConjectureSharp_iff.mp h) (factoredAsPoly a) hP2 z hzP
  rw [← hw_eq] at h1
  simpa [hP_deg] using h1

/-- Classical Smale Mean Value Conjecture implies `CStarSmaleConjecture ℂ n`. -/
theorem smaleMeanValue_implies_cstarSmale_complex (n : ℕ)
    (h : Polynomial.SmaleMeanValueConjecture) :
    CStarSmaleConjecture ℂ n :=
  (Polynomial.smaleMeanValueConjecture_iff.mp h).elim
    (fun hw ↦ (cstarSmaleConjecture_def ℂ n).mpr
      (Or.inl (smaleMeanValueWeak_implies_cstarSmaleWeak_complex n hw)))
    (fun hs ↦ (cstarSmaleConjecture_def ℂ n).mpr
      (Or.inr (smaleMeanValueSharp_implies_cstarSmaleSharp_complex n hs)))

/-- Classical Miles–Leighton–Pilgrim Dynamics Conjecture implies
`CStarMilesLeightonPilgrimConjecture ℂ n`. -/
theorem milesLeightonPilgrim_implies_cstarMLP_complex (n : ℕ)
    (h : Polynomial.MilesLeightonPilgrimConjecture) :
    CStarMilesLeightonPilgrimConjecture ℂ n := by
  rw [cstarMilesLeightonPilgrimConjecture_def]
  intro hn a hp0 hp1
  let P : ℂ[X] := factoredAsPoly a
  have hP_deg : P.natDegree = n := natDegree_factoredAsPoly a
  have hP2 : 2 ≤ P.natDegree := by omega
  obtain ⟨w, hwP, hnorm, htend⟩ := (Polynomial.milesLeightonPilgrimConjecture_iff.mp h) P hP2
    (by simpa [P] using hp0) (by simpa [P] using hp1)
  refine ⟨w, by simpa [P] using hwP, ?_, ?_⟩
  · simpa [P] using hnorm
  · have hev : (fun u : ℂ ↦ P.eval u) = factoredPoly a := by
      ext u
      exact eval_factoredAsPoly a u
    simpa [hev] using htend

/-- Classical Dubinin–Sugawa Dual Mean Value Conjecture implies
`CStarDubininSugawaConjecture ℂ n`. -/
theorem dubininSugawaDual_implies_cstarDS_complex (n : ℕ)
    (h : Polynomial.DubininSugawaDualConjecture) :
    CStarDubininSugawaConjecture ℂ n := by
  rw [cstarDubininSugawaConjecture_def]
  intro hn a z hz
  obtain ⟨hP2, hP_deg, hzP⟩ := factoredAsPoly_setup hn a hz
  obtain ⟨w, hwP, hw_eq⟩ := exists_crit_attaining_sSup hP2 z
  refine ⟨w, by simpa using hwP, ?_⟩
  have h1 := (Polynomial.dubininSugawaDualConjecture_iff.mp h) (factoredAsPoly a) hP2 z hzP
  rw [← hw_eq] at h1
  simpa [hP_deg] using h1

/-- **Theorems 1.2 and 1.5 over $\mathbb{C}$ in factored C⋆-algebraic form**: unconditional Smale
Mean Value Theorem and higher-order inequalities for degree-$n$ factored polynomials over
$\mathbb{C}$. -/
theorem cstarSmaleMVT_complex {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℂ) {z : ℂ}
    (hz : factoredPolyDeriv a z ≠ 0) :
    ∃ w : ℂ, factoredPolyDeriv a w = 0 ∧
      ‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖ ≤ 4 * ‖factoredPolyDeriv a z‖ ∧
      ∀ k : ℕ, 2 ≤ k → k ≤ n →
        (‖factoredPolyIterDeriv k a z‖ / (k.factorial : ℝ)) *
          (‖factoredPoly a z - factoredPoly a w‖ ^ (k - 1) /
            ‖factoredPolyDeriv a z‖ ^ k) ≤ (4 : ℝ) ^ (k - 1) := by
  let P : ℂ[X] := factoredAsPoly a
  have hP_deg : P.natDegree = n := natDegree_factoredAsPoly a
  obtain ⟨w, hwP, h1, h2⟩ := Polynomial.exists_crit_norm_sub_div_le_four_mul
    (by omega : 2 ≤ P.natDegree) (by simpa [P] using hz)
  refine ⟨w, by simpa [P] using hwP, by simpa [P] using h1, fun k hk2 hkn ↦ ?_⟩
  simpa [P, factoredPolyIterDeriv_def] using h2 k hk2 (by omega : k ≤ P.natDegree)

/-- **Theorem 1.5 over $\mathbb{C}$ in C⋆-algebraic form**:
`CStarHigherOrderSmaleConjecture ℂ n` holds unconditionally for every degree $n \ge 2$. -/
theorem cstarHigherOrderSmale_complex (n : ℕ) : CStarHigherOrderSmaleConjecture ℂ n := by
  rw [cstarHigherOrderSmaleConjecture_def]
  intro hn a z hz
  obtain ⟨w, hw, _, h2⟩ := cstarSmaleMVT_complex hn a hz
  exact ⟨w, hw, h2⟩

/-- **Theorem 1.1 over $\mathbb{C}$ in factored C⋆-algebraic form (minimum/infimum form)**:
unconditional Smale Mean Value Theorem in infimum form for degree-$n$ factored polynomials
over $\mathbb{C}$. -/
theorem cstarSmaleMVT_inf_complex {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℂ) {z : ℂ}
    (hz : factoredPolyDeriv a z ≠ 0) :
    sInf ((fun w : ℂ ↦ ‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖) ''
      {w : ℂ | factoredPolyDeriv a w = 0}) ≤ 4 * ‖factoredPolyDeriv a z‖ := by
  let P : ℂ[X] := factoredAsPoly a
  have hP_deg : P.natDegree = n := natDegree_factoredAsPoly a
  have h1 := Polynomial.sInf_crit_norm_sub_div_le_four_mul
    (by omega : 2 ≤ P.natDegree) (by simpa [P] using hz)
  simpa [P] using h1

/-- **Theorem 1.7 over $\mathbb{C}$ in factored C⋆-algebraic form**: unconditional
Dubinin–Sugawa Dual Mean Value Theorem for degree-$n$ factored polynomials over $\mathbb{C}$. -/
theorem cstarDubininSugawaMVT_complex {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℂ) {z : ℂ}
    (hz : factoredPolyDeriv a z ≠ 0) :
    ∃ w : ℂ, factoredPolyDeriv a w = 0 ∧
      ‖factoredPolyDeriv a z‖ / ((n : ℝ) * (4 : ℝ) ^ n) ≤
        ‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖ := by
  let P : ℂ[X] := factoredAsPoly a
  have hP_deg : P.natDegree = n := natDegree_factoredAsPoly a
  obtain ⟨w, hwP, h1⟩ := Polynomial.exists_crit_norm_div_le_norm_sub_div
    (by omega : 2 ≤ P.natDegree) (by simpa [P] using hz)
  refine ⟨w, by simpa [P] using hwP, ?_⟩
  simpa [P, hP_deg] using h1

/-- **Theorem 1.7 over $\mathbb{C}$ in factored C⋆-algebraic form (maximum/supremum form)**:
unconditional Dubinin–Sugawa Dual Mean Value Theorem in supremum form for degree-$n$ factored
polynomials over $\mathbb{C}$. -/
theorem cstarDubininSugawaMVT_sup_complex {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℂ) {z : ℂ}
    (hz : factoredPolyDeriv a z ≠ 0) :
    ‖factoredPolyDeriv a z‖ / ((n : ℝ) * (4 : ℝ) ^ n) ≤
      sSup ((fun w : ℂ ↦ ‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖) ''
        {w : ℂ | factoredPolyDeriv a w = 0}) := by
  let P : ℂ[X] := factoredAsPoly a
  have hP_deg : P.natDegree = n := natDegree_factoredAsPoly a
  have h1 := Polynomial.le_sSup_crit_norm_sub_div
    (by omega : 2 ≤ P.natDegree) (by simpa [P] using hz)
  simpa [P, hP_deg] using h1

end ClassicalImplications

section NonVacuityWitnesses

/-- Concrete intended-domain witness for normalized classical polynomials: $P(z) = z(1 - z)^2$
has degree $3 \ge 2$, $P(0) = 0$, $P'(0) = 1$, and critical point $w = 1$. -/
theorem classical_normalized_cubic_witness :
    let P : ℂ[X] := X * (1 - X) ^ 2
    2 ≤ P.natDegree ∧ P.eval 0 = 0 ∧ P.derivative.eval 0 = 1 ∧ P.derivative.eval 1 = 0 := by
  intro P
  have hP_eq : P = X - C (2 : ℂ) * X ^ 2 + X ^ 3 := by
    dsimp [P]
    rw [C_ofNat]
    ring
  have hP_deg : P.natDegree = 3 := by
    rw [hP_eq]
    compute_degree!
  refine ⟨by omega, by simp [P], ?_, ?_⟩
  · rw [hP_eq]
    simp [derivative_add, derivative_sub, derivative_mul, derivative_pow]
  · rw [hP_eq]
    simp only [derivative_add, derivative_sub, derivative_X, derivative_C_mul, derivative_pow,
      Nat.cast_ofNat, eval_add, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow]
    norm_num

/-- Concrete non-scalar commutative C⋆-algebraic witness over $\mathbb{C} \times \mathbb{C}$:
$P(z) = (z - (0, 0))(z - (1, 2))$ is a non-degenerate quadratic polynomial with distinct roots
$a_0 \ne a_1$, unique critical point $c = (1/2, 1)$, and non-critical point $z = (2, 0)$ with
$P'(z) = (3, -3) \ne 0$. -/
theorem cstar_prod_nondegenerate_witness :
    let a : Fin 2 → ℂ × ℂ := ![(0, 0), (1, 2)]
    let c : ℂ × ℂ := ((1 / 2 : ℂ)) • (a 0 + a 1)
    let z : ℂ × ℂ := (2, 0)
    a 0 ≠ a 1 ∧ factoredPolyDeriv a c = 0 ∧ factoredPolyDeriv a z ≠ 0 := by
  intro a c z
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hfst := congrArg Prod.fst h0
    simp [a] at hfst
  · rw [factoredPolyDeriv_two]
    ext <;> simp [a, c]
  · rw [factoredPolyDeriv_two]
    intro h0
    have hfst := congrArg Prod.fst h0
    simp [z] at hfst
    norm_num at hfst

private lemma quad_iter_tendsto_zero :
    Tendsto (fun m : ℕ ↦ (fun x : ℝ ↦ x ^ 2 + x)^[m] (-1 / 2 : ℝ)) atTop (𝓝 0) := by
  have hbound : ∀ m : ℕ,
      -1 / ((m : ℝ) + 2) ≤ (fun x : ℝ ↦ x ^ 2 + x)^[m] (-1 / 2 : ℝ) ∧
      (fun x : ℝ ↦ x ^ 2 + x)^[m] (-1 / 2 : ℝ) ≤ 0 := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      set x := (fun x : ℝ ↦ x ^ 2 + x)^[m] (-1 / 2 : ℝ)
      obtain ⟨hlo, hhi⟩ := ih
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hm3 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
      have hlo2 : -1 / (2 : ℝ) ≤ x := by
        have h1 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have h2 : 1 / ((m : ℝ) + 2) ≤ 1 / 2 := by gcongr
        have h3 : -1 / (2 : ℝ) ≤ -1 / ((m : ℝ) + 2) := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact h2
        linarith
      have hlo_m : -1 / (2 : ℝ) ≤ -1 / ((m : ℝ) + 2) := by
        have h1 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have h2 : 1 / ((m : ℝ) + 2) ≤ 1 / 2 := by gcongr
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact h2
      refine ⟨?_, ?_⟩
      · have hmono : (-1 / ((m : ℝ) + 2)) ^ 2 + (-1 / ((m : ℝ) + 2)) ≤ x ^ 2 + x := by
          have h1 : x - (-1 / ((m : ℝ) + 2)) ≥ 0 := by linarith
          have h2 : x + (-1 / ((m : ℝ) + 2)) + 1 ≥ 0 := by linarith
          nlinarith
        have hcmp : -1 / (((m + 1 : ℕ) : ℝ) + 2) ≤
            (-1 / ((m : ℝ) + 2)) ^ 2 + (-1 / ((m : ℝ) + 2)) := by
          push_cast
          rw [show (m : ℝ) + 1 + 2 = (m : ℝ) + 3 by ring]
          have hlhs : (-1 / ((m : ℝ) + 2)) ^ 2 + (-1 / ((m : ℝ) + 2)) =
              -(((m : ℝ) + 1) / ((m : ℝ) + 2) ^ 2) := by
            field_simp [hm2.ne']; ring
          rw [hlhs, neg_div, neg_le_neg_iff, div_le_div_iff₀ (sq_pos_of_pos hm2) hm3]
          nlinarith
        exact hcmp.trans hmono
      · nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun m ↦ (hbound m).1) (fun m ↦ (hbound m).2)
  have hdiv : Tendsto (fun m : ℕ ↦ (-1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (-1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [neg_div] using hdiv

/-- Concrete non-scalar normalized quadratic witness over $\mathbb{C} \times \mathbb{C}$:
for $a = ((-1, 0), (0, -1))$, the roots $a_0, a_1$ are distinct and nonzero,
$P(z) = (z - a_0)(z - a_1) = z^2 + z$ satisfies $P(0) = 0$ and $P'(0) = 1$,
$w = (-1/2, -1/2)$ is a critical point with $\|P(w)\| / \|w\| = 1/2 \le 1$, and
$P^{[m]}(w) \to 0$ as $m \to \infty$. -/
theorem cstar_prod_normalized_degTwo_witness :
    let a : Fin 2 → ℂ × ℂ := ![(-1, 0), (0, -1)]
    let w : ℂ × ℂ := (-1 / 2, -1 / 2)
    a 0 ≠ 0 ∧ a 1 ≠ 0 ∧ a 0 ≠ a 1 ∧
      factoredPoly a 0 = 0 ∧ factoredPolyDeriv a 0 = 1 ∧
      factoredPolyDeriv a w = 0 ∧
      ‖factoredPoly a w‖ / ‖w‖ = 1 / 2 ∧ ‖factoredPoly a w‖ / ‖w‖ ≤ 1 ∧
      Tendsto (fun m : ℕ ↦ (factoredPoly a)^[m] w) atTop (𝓝 0) := by
  intro a w
  have ha0_ne : a 0 ≠ 0 := by
    intro h0
    have hfst := congrArg Prod.fst h0
    simp [a] at hfst
  have ha1_ne : a 1 ≠ 0 := by
    intro h0
    have hsnd := congrArg Prod.snd h0
    simp [a] at hsnd
  have ha_ne : a 0 ≠ a 1 := by
    intro h0
    have hfst := congrArg Prod.fst h0
    simp [a] at hfst
  have hpoly : ∀ z : ℂ × ℂ, factoredPoly a z = z ^ 2 + z := by
    intro z
    dsimp [a]
    rw [factoredPoly_two]
    ext <;> simp <;> ring
  have hp0 : factoredPoly a 0 = 0 := by
    rw [hpoly]
    simp
  have hp'0 : factoredPolyDeriv a 0 = 1 := by
    dsimp [a]
    rw [factoredPolyDeriv_two]
    ext <;> simp
  have hpw' : factoredPolyDeriv a w = 0 := by
    dsimp [a, w]
    rw [factoredPolyDeriv_two]
    ext <;> simp <;> norm_num
  have hw_smul : w = (-1 / 2 : ℂ) • (1 : ℂ × ℂ) := by
    ext <;> simp [w]
  have hpw_smul : factoredPoly a w = (-1 / 4 : ℂ) • (1 : ℂ × ℂ) := by
    rw [hpoly]
    ext <;> simp [w] <;> norm_num
  have hnorm_w : ‖w‖ = 1 / 2 := by
    rw [hw_smul, norm_smul, norm_one, mul_one]
    norm_num
  have hnorm_pw : ‖factoredPoly a w‖ = 1 / 4 := by
    rw [hpw_smul, norm_smul, norm_one, mul_one]
    norm_num
  have hratio : ‖factoredPoly a w‖ / ‖w‖ = 1 / 2 := by
    rw [hnorm_pw, hnorm_w]
    norm_num
  refine ⟨ha0_ne, ha1_ne, ha_ne, hp0, hp'0, hpw', hratio, by linarith, ?_⟩
  have hiter : ∀ m : ℕ, (factoredPoly a)^[m] w =
      (((fun x : ℝ ↦ x ^ 2 + x)^[m] (-1 / 2 : ℝ) : ℝ) : ℂ) • (1 : ℂ × ℂ) := by
    intro m
    induction m with
    | zero =>
      ext <;> simp [w]
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, hpoly, Function.iterate_succ_apply']
      simp only [smul_pow, one_pow, Complex.ofReal_add, Complex.ofReal_pow, ← add_smul]
  have htend_c : Tendsto (fun m : ℕ ↦
      ((((fun x : ℝ ↦ x ^ 2 + x)^[m] (-1 / 2 : ℝ) : ℝ) : ℂ) • (1 : ℂ × ℂ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦
        (((fun x : ℝ ↦ x ^ 2 + x)^[m] (-1 / 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp quad_iter_tendsto_zero
    simpa using h1.smul_const (1 : ℂ × ℂ)
  exact htend_c.congr fun m ↦ (hiter m).symm

end NonVacuityWitnesses

end Papers.arxiv_2206_08154
