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
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Complex.Order
public import Papers.arxiv_2206_08154.Conjectures

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2206_08154.ClassicalSpecialization

/-!
# Counterexamples and Repairs for Source Statement and Proof Notes

This module formalizes counterexamples and sharp repairs for four of the statement and proof
notes identified in K. Mahesh Krishna, *C\*-algebraic Smale Mean Value Conjecture and
Dubinin-Sugawa Dual Mean Value Conjecture* (`arXiv:2206.08154`,
`SMALE.tex`):
1. **Conjecture 1.4 (`\label{SMALENORMAL}`, line 152)**: `SMALE.tex` states $S_0(P) = (n - 1)/n$
   with equality rather than $S_0(P) \le (n - 1)/n$. For the normalized cubic
   $P(z) = z(1 - z)^2$, $S_0(P) = 0 \ne 2/3$
   (`Papers.arxiv_2206_08154.conjecture_1_4_literal_equality_false`).
2. **Conjecture 1.9 (unlabelled, line 215)**: `SMALE.tex` states $DS_0(P) = 1/n$ with equality
   rather than $DS_0(P) \ge 1/n$. For the normalized cubic $P(z) = z + \frac{1}{3}z^3$,
   $DS_0(P) = 2/3 \ne 1/3$
   (`Papers.arxiv_2206_08154.conjecture_1_9_literal_equality_false`).
3. **Proof of Theorem 2.6 (line 308)**: `SMALE.tex` writes `1/4 = 4^{2-1}` instead of
   `1/4 ≤ 4^{2-1}` (`Papers.arxiv_2206_08154.theorem_2_6_arithmetic_identity_false`).
4. **Proof of Theorem 3.3 (lines 344–350)**: `SMALE.tex` deduces Conjecture `\label{DUALSMALE}`
   solely from Conjecture `\label{STRONGERDUALSMALE}`, implicitly assuming that the strong-order
   form implies the norm form. Over the commutative unital C⋆-algebra
   $\mathcal{A} = \mathbb{C} \times \mathbb{C}$ at degree $n = 3$, the polynomial
   $P(z_1, z_2) = (z_1^3, z_2^3 - 3z_2)$ satisfies the strong-order condition at every
   non-critical point (`Papers.arxiv_2206_08154.strong_dual_holds_for_cubic_prod`) yet violates
   the norm inequality at $z_0 = (3/2, 2)$
   (`Papers.arxiv_2206_08154.norm_dual_fails_for_cubic_prod`), refuting both
   `CStarDubininSugawaConjecture (ℂ × ℂ) 3` and `BanachDubininSugawaConjecture (ℂ × ℂ) 3`.
   Moreover, every complex cubic satisfies the Dubinin–Sugawa dual inequality, so
   `CStarStrongDubininSugawaConjecture (ℂ × ℂ) 3` holds globally
   (`Papers.arxiv_2206_08154.cstarStrongDubininSugawa_cubic_prod_holds`), refuting the
   conjecture-level implication `CStarStrongDubininSugawaConjecture → CStarDubininSugawaConjecture`
   (`Papers.arxiv_2206_08154.cstarStrongDubininSugawa_conjecture_not_implies_cstarDubininSugawa`).

## Main declarations

* `Papers.arxiv_2206_08154.conjecture_1_4_literal_equality_false`: refutation of literal
  equality in Conjecture 1.4.
* `Papers.arxiv_2206_08154.conjecture_1_9_literal_equality_false`: refutation of literal
  equality in Conjecture 1.9.
* `Papers.arxiv_2206_08154.theorem_2_6_arithmetic_identity_false`: refutation of `1/4 = 4^{2-1}`
  and sharp inequality `1/4 ≤ 4^{2-1}`.
* `Papers.arxiv_2206_08154.strong_dual_holds_for_cubic_prod`,
  `Papers.arxiv_2206_08154.norm_dual_fails_for_cubic_prod`,
  `Papers.arxiv_2206_08154.cstarDubininSugawa_cubic_prod_false`,
  `Papers.arxiv_2206_08154.banachDubininSugawa_cubic_prod_false`,
  `Papers.arxiv_2206_08154.cstarStrongDubininSugawa_not_implies_cstarDubininSugawa`,
  `Papers.arxiv_2206_08154.cstarStrongDubininSugawa_cubic_prod_holds`,
  `Papers.arxiv_2206_08154.cstarStrongDubininSugawa_conjecture_not_implies_cstarDubininSugawa`:
  counterexample showing that Conjecture `\label{STRONGERDUALSMALE}` does not imply Conjecture
  `\label{DUALSMALE}` at either the per-polynomial or the conjecture level.

## Source correspondence

Corresponds to `SMALE.tex` lines 152, 215, 308, and 344–350.

## Formalization notes

All four items above are documented in `Papers/arxiv_2206_08154/README.md`
(`## Formalization Notes`).
-/

public section

open Polynomial
open scoped ComplexOrder

namespace Papers.arxiv_2206_08154

section NormalizedEqualityNotes

/-- **Note 1 (Conjecture 1.4, line 152)**: the literal equality
$S_0(P) = (n - 1)/n$ fails for the normalized cubic $P(z) = z(1 - z)^2$, where $S_0(P) = 0 \ne 2/3$.
Hence `Polynomial.SmaleNormalizedMeanValueConjectureLiteral` is false. -/
theorem conjecture_1_4_literal_equality_false :
    ¬ Polynomial.SmaleNormalizedMeanValueConjectureLiteral := by
  intro hLit
  let P : ℂ[X] := X * (1 - X) ^ 2
  have hP_eq : P = X - C (2 : ℂ) * X ^ 2 + X ^ 3 := by
    dsimp [P]
    rw [C_ofNat]
    ring
  have hP_deg : P.natDegree = 3 := by
    rw [hP_eq]
    compute_degree!
  have hP0 : P.eval 0 = 0 := by simp [P]
  have hP'0 : P.derivative.eval 0 = 1 := by
    rw [hP_eq]
    simp [derivative_add, derivative_sub, derivative_mul, derivative_pow]
  have hP'1 : P.derivative.eval 1 = 0 := by
    rw [hP_eq]
    simp only [derivative_add, derivative_sub, derivative_X, derivative_C_mul, derivative_pow,
      Nat.cast_ofNat, eval_add, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow]
    norm_num
  have hS0_le : Polynomial.smaleNormalizedVal P ≤ 0 := by
    rw [Polynomial.smaleNormalizedVal_def]
    have hbdd : BddBelow ((fun w : ℂ ↦ ‖P.eval w / w‖) '' {w : ℂ | P.derivative.eval w = 0}) :=
      ⟨0, by rintro _ ⟨v, _, rfl⟩; positivity⟩
    have hmem : (0 : ℝ) ∈ (fun w : ℂ ↦ ‖P.eval w / w‖) '' {w : ℂ | P.derivative.eval w = 0} :=
      ⟨1, hP'1, by simp [P]⟩
    exact csInf_le hbdd hmem
  have hS0_nonneg : 0 ≤ Polynomial.smaleNormalizedVal P := by
    rw [Polynomial.smaleNormalizedVal_def]
    refine Real.sInf_nonneg ?_
    rintro _ ⟨v, _, rfl⟩
    positivity
  have hS0_eq : Polynomial.smaleNormalizedVal P = 0 := le_antisymm hS0_le hS0_nonneg
  have hclaim := (Polynomial.smaleNormalizedMeanValueConjectureLiteral_iff.mp hLit) P
    (by omega) hP0 hP'0
  rw [hS0_eq, hP_deg] at hclaim
  norm_num at hclaim

/-- **Note 2 (Conjecture 1.9, line 215)**: the literal equality $DS_0(P) = 1/n$ fails for the
normalized cubic $P(z) = z + \frac{1}{3}z^3$, whose critical points are $\pm i$ with
$|P(\pm i)/(\pm i)| = 2/3 \ne 1/3$. Hence `Polynomial.DubininSugawaNormalizedDualConjectureLiteral`
is false. -/
theorem conjecture_1_9_literal_equality_false :
    ¬ Polynomial.DubininSugawaNormalizedDualConjectureLiteral := by
  intro hLit
  let P : ℂ[X] := X + C (1 / 3 : ℂ) * X ^ 3
  have hP_deg : P.natDegree = 3 := by
    dsimp [P]
    compute_degree!
  have hP0 : P.eval 0 = 0 := by simp [P]
  have hP'_eq : P.derivative = 1 + X ^ 2 := by
    dsimp [P]
    simp only [derivative_add, derivative_X, derivative_C_mul, derivative_pow, Nat.cast_ofNat]
    have h3 : C (1 / 3 : ℂ) * (C 3 * X ^ (3 - 1) * 1) = X ^ 2 := by
      rw [mul_one, ← mul_assoc, ← C_mul]
      norm_num
    rw [h3]
  have hP'0 : P.derivative.eval 0 = 1 := by simp [hP'_eq]
  have hP'I : P.derivative.eval Complex.I = 0 := by simp [hP'_eq]
  have hval_I : ‖P.eval Complex.I / Complex.I‖ = 2 / 3 := by
    have hev : P.eval Complex.I = (2 / 3 : ℂ) * Complex.I := by
      simp only [P, eval_add, eval_X, eval_mul, eval_C, eval_pow]
      have hI3 : Complex.I ^ 3 = -Complex.I := by
        calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
          _ = -Complex.I := by rw [Complex.I_sq]; ring
      rw [hI3]
      ring
    rw [hev, mul_div_cancel_right₀ _ Complex.I_ne_zero]
    norm_num
  have hDS0_ge : 2 / 3 ≤ Polynomial.dubininSugawaNormalizedVal P := by
    rw [Polynomial.dubininSugawaNormalizedVal_def]
    have hP'_ne : P.derivative ≠ 0 := by
      intro h0
      rw [h0, eval_zero] at hP'0
      exact zero_ne_one hP'0
    have hfin : ({w : ℂ | P.derivative.eval w = 0} : Set ℂ).Finite := by
      refine P.derivative.roots.toFinset.finite_toSet.subset fun v hv ↦ ?_
      exact Multiset.mem_toFinset.mpr ((mem_roots hP'_ne).mpr hv)
    have hbdd : BddAbove ((fun w : ℂ ↦ ‖P.eval w / w‖) '' {w : ℂ | P.derivative.eval w = 0}) :=
      (hfin.image _).bddAbove
    rw [← hval_I]
    exact le_csSup hbdd ⟨Complex.I, hP'I, rfl⟩
  have hclaim := (Polynomial.dubininSugawaNormalizedDualConjectureLiteral_iff.mp hLit) P
    (by omega) hP0 hP'0
  rw [hP_deg] at hclaim
  norm_num at hclaim
  linarith

end NormalizedEqualityNotes

section ProofStepNotes

/-- **Note 3 (Proof of Theorem 2.6, line 308)**: the equality `1/4 = 4^{2-1}` in `SMALE.tex`
is false (`1/4 ≠ 4`), whereas the inequality `1/4 ≤ 4^{2-1}` holds. -/
theorem theorem_2_6_arithmetic_identity_false :
    (1 / 4 : ℝ) ≠ (4 : ℝ) ^ (2 - 1) ∧ (1 / 4 : ℝ) ≤ (4 : ℝ) ^ (2 - 1) := by
  constructor <;> norm_num

/-- Root triple over $\mathbb{C} \times \mathbb{C}$ defining the cubic
$P(z_1, z_2) = (z_1^3, z_2^3 - 3z_2)$ used to separate Conjecture `\label{STRONGERDUALSMALE}`
from Conjecture `\label{DUALSMALE}`. -/
noncomputable def cubicProdRoots : Fin 3 → ℂ × ℂ
  | 0 => (0, 0)
  | 1 => (0, Real.sqrt 3)
  | 2 => (0, -Real.sqrt 3)

private lemma cubicProdRoots_eval (z : ℂ × ℂ) :
    factoredPoly cubicProdRoots z = (z.1 ^ 3, z.2 ^ 3 - 3 * z.2) := by
  rw [factoredPoly_def, Fin.prod_univ_three]
  ext
  · change (z.1 - 0) * (z.1 - 0) * (z.1 - 0) = z.1 ^ 3
    ring
  · change (z.2 - 0) * (z.2 - (Real.sqrt 3 : ℂ)) * (z.2 - -(Real.sqrt 3 : ℂ)) =
      z.2 ^ 3 - 3 * z.2
    have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    calc (z.2 - 0) * (z.2 - (Real.sqrt 3 : ℂ)) * (z.2 - -(Real.sqrt 3 : ℂ))
        = z.2 ^ 3 - ((Real.sqrt 3 : ℂ)) ^ 2 * z.2 := by ring
      _ = z.2 ^ 3 - 3 * z.2 := by rw [hsq]

private lemma cubicProdRoots_deriv (z : ℂ × ℂ) :
    factoredPolyDeriv cubicProdRoots z = (3 * z.1 ^ 2, 3 * (z.2 ^ 2 - 1)) := by
  have hr : cubicProdRoots =
      ![((0 : ℂ), (0 : ℂ)), (0, (Real.sqrt 3 : ℂ)), (0, -(Real.sqrt 3 : ℂ))] := by
    funext i; fin_cases i <;> rfl
  rw [hr, factoredPolyDeriv_three]
  ext
  · dsimp; ring
  · dsimp
    have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    calc (z.2 - (Real.sqrt 3 : ℂ)) * (z.2 - -(Real.sqrt 3 : ℂ)) +
          (z.2 - 0) * (z.2 - -(Real.sqrt 3 : ℂ)) +
          (z.2 - 0) * (z.2 - (Real.sqrt 3 : ℂ))
        = 3 * z.2 ^ 2 - ((Real.sqrt 3 : ℂ)) ^ 2 := by ring
      _ = 3 * (z.2 ^ 2 - 1) := by rw [hsq]; ring

private lemma complex_mul_conj_eq_ofReal_sq (w : ℂ) :
    w * star w = (((‖w‖ ^ 2 : ℝ)) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma complex_cubic_strong_dual_coord (u : ℂ) :
    ∃ w₂ : ℂ, 3 * (w₂ ^ 2 - 1) = 0 ∧
      ((1 / 9 : ℝ) : ℂ) * ((u - w₂) * (3 * (u ^ 2 - 1)) * star (3 * (u ^ 2 - 1)) *
        star (u - w₂)) ≤
        ((u ^ 3 - 3 * u) - (w₂ ^ 3 - 3 * w₂)) *
          star ((u ^ 3 - 3 * u) - (w₂ ^ 3 - 3 * w₂)) := by
  have hstar3 : star (3 : ℂ) = 3 := by simp
  have h9 : ((1 / 9 : ℝ) : ℂ) * (9 : ℂ) = 1 := by norm_num
  by_cases hre : 0 ≤ u.re
  · refine ⟨1, by norm_num, ?_⟩
    have hlhs : ((1 / 9 : ℝ) : ℂ) * ((u - 1) * (3 * (u ^ 2 - 1)) * star (3 * (u ^ 2 - 1)) *
        star (u - 1)) =
        (((‖u - 1‖ ^ 4 * ‖u + 1‖ ^ 2 : ℝ)) : ℂ) := by
      have hfac : (u - 1) * (3 * (u ^ 2 - 1)) = 3 * (u - 1) ^ 2 * (u + 1) := by ring
      calc ((1 / 9 : ℝ) : ℂ) * ((u - 1) * (3 * (u ^ 2 - 1)) * star (3 * (u ^ 2 - 1)) *
              star (u - 1))
          = ((1 / 9 : ℝ) : ℂ) * (((u - 1) * (3 * (u ^ 2 - 1))) *
              star ((u - 1) * (3 * (u ^ 2 - 1)))) := by
              simp only [star_mul]; ring
        _ = ((1 / 9 : ℝ) : ℂ) * ((3 * (u - 1) ^ 2 * (u + 1)) *
              star (3 * (u - 1) ^ 2 * (u + 1))) := by rw [hfac]
        _ = (((1 / 9 : ℝ) : ℂ) * 9) *
              (((u - 1) * star (u - 1)) ^ 2 * ((u + 1) * star (u + 1))) := by
              simp only [star_mul, star_pow, hstar3]; ring
        _ = ((u - 1) * star (u - 1)) ^ 2 * ((u + 1) * star (u + 1)) := by rw [h9, one_mul]
        _ = (((‖u - 1‖ ^ 4 * ‖u + 1‖ ^ 2 : ℝ)) : ℂ) := by
              rw [complex_mul_conj_eq_ofReal_sq, complex_mul_conj_eq_ofReal_sq]
              push_cast; ring
    have hrhs : ((u ^ 3 - 3 * u) - ((1 : ℂ) ^ 3 - 3 * 1)) *
        star ((u ^ 3 - 3 * u) - ((1 : ℂ) ^ 3 - 3 * 1)) =
        (((‖u - 1‖ ^ 4 * ‖u + 2‖ ^ 2 : ℝ)) : ℂ) := by
      have hfac : (u ^ 3 - 3 * u) - ((1 : ℂ) ^ 3 - 3 * 1) = (u - 1) ^ 2 * (u + 2) := by ring
      rw [hfac]
      calc ((u - 1) ^ 2 * (u + 2)) * star ((u - 1) ^ 2 * (u + 2))
          = ((u - 1) * star (u - 1)) ^ 2 * ((u + 2) * star (u + 2)) := by
              simp only [star_mul, star_pow]; ring
        _ = (((‖u - 1‖ ^ 4 * ‖u + 2‖ ^ 2 : ℝ)) : ℂ) := by
              rw [complex_mul_conj_eq_ofReal_sq, complex_mul_conj_eq_ofReal_sq]
              push_cast; ring
    rw [hlhs, hrhs, Complex.real_le_real]
    have hnorm_le : ‖u + 1‖ ^ 2 ≤ ‖u + 2‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, add_zero, Complex.re_ofNat, Complex.im_ofNat]
      nlinarith
    exact mul_le_mul_of_nonneg_left hnorm_le (by positivity)
  · push Not at hre
    refine ⟨-1, by norm_num, ?_⟩
    have hlhs : ((1 / 9 : ℝ) : ℂ) * ((u - -1) * (3 * (u ^ 2 - 1)) * star (3 * (u ^ 2 - 1)) *
        star (u - -1)) =
        (((‖u + 1‖ ^ 4 * ‖u - 1‖ ^ 2 : ℝ)) : ℂ) := by
      have hfac : (u - -1) * (3 * (u ^ 2 - 1)) = 3 * (u + 1) ^ 2 * (u - 1) := by ring
      calc ((1 / 9 : ℝ) : ℂ) * ((u - -1) * (3 * (u ^ 2 - 1)) * star (3 * (u ^ 2 - 1)) *
              star (u - -1))
          = ((1 / 9 : ℝ) : ℂ) * (((u - -1) * (3 * (u ^ 2 - 1))) *
              star ((u - -1) * (3 * (u ^ 2 - 1)))) := by
              simp only [star_mul]; ring
        _ = ((1 / 9 : ℝ) : ℂ) * ((3 * (u + 1) ^ 2 * (u - 1)) *
              star (3 * (u + 1) ^ 2 * (u - 1))) := by rw [hfac]
        _ = (((1 / 9 : ℝ) : ℂ) * 9) *
              (((u + 1) * star (u + 1)) ^ 2 * ((u - 1) * star (u - 1))) := by
              simp only [star_mul, star_pow, hstar3]; ring
        _ = ((u + 1) * star (u + 1)) ^ 2 * ((u - 1) * star (u - 1)) := by rw [h9, one_mul]
        _ = (((‖u + 1‖ ^ 4 * ‖u - 1‖ ^ 2 : ℝ)) : ℂ) := by
              rw [complex_mul_conj_eq_ofReal_sq, complex_mul_conj_eq_ofReal_sq]
              push_cast; ring
    have hrhs : ((u ^ 3 - 3 * u) - ((-1 : ℂ) ^ 3 - 3 * (-1))) *
        star ((u ^ 3 - 3 * u) - ((-1 : ℂ) ^ 3 - 3 * (-1))) =
        (((‖u + 1‖ ^ 4 * ‖u - 2‖ ^ 2 : ℝ)) : ℂ) := by
      have hfac : (u ^ 3 - 3 * u) - ((-1 : ℂ) ^ 3 - 3 * (-1)) = (u + 1) ^ 2 * (u - 2) := by ring
      rw [hfac]
      calc ((u + 1) ^ 2 * (u - 2)) * star ((u + 1) ^ 2 * (u - 2))
          = ((u + 1) * star (u + 1)) ^ 2 * ((u - 2) * star (u - 2)) := by
              simp only [star_mul, star_pow]; ring
        _ = (((‖u + 1‖ ^ 4 * ‖u - 2‖ ^ 2 : ℝ)) : ℂ) := by
              rw [complex_mul_conj_eq_ofReal_sq, complex_mul_conj_eq_ofReal_sq]
              push_cast; ring
    rw [hlhs, hrhs, Complex.real_le_real]
    have hnorm_le : ‖u - 1‖ ^ 2 ≤ ‖u - 2‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
        Complex.one_im, sub_zero, Complex.re_ofNat, Complex.im_ofNat]
      nlinarith
    exact mul_le_mul_of_nonneg_left hnorm_le (by positivity)

/-- For `cubicProdRoots` over $\mathbb{C} \times \mathbb{C}$, the strong-order inequality of
Conjecture `\label{STRONGERDUALSMALE}` holds at every $z \in \mathbb{C} \times \mathbb{C}$. -/
theorem strong_dual_holds_for_cubic_prod (z : ℂ × ℂ) :
    ∃ w : ℂ × ℂ, factoredPolyDeriv cubicProdRoots w = 0 ∧
      ((((3 : ℕ) : ℝ) ^ 2 : ℂ)⁻¹) •
          ((z - w) * factoredPolyDeriv cubicProdRoots z *
            star (factoredPolyDeriv cubicProdRoots z) * star (z - w)) ≤
        (factoredPoly cubicProdRoots z - factoredPoly cubicProdRoots w) *
          star (factoredPoly cubicProdRoots z - factoredPoly cubicProdRoots w) := by
  obtain ⟨w₂, hw₂, hcoord2⟩ := complex_cubic_strong_dual_coord z.2
  have hcoeff : ((((3 : ℕ) : ℝ) ^ 2 : ℂ)⁻¹) = ((1 / 9 : ℝ) : ℂ) := by norm_num
  rw [hcoeff]
  refine ⟨(0, w₂), ?_, ?_⟩
  · rw [cubicProdRoots_deriv]
    ext <;> simp [hw₂]
  · rw [cubicProdRoots_eval, cubicProdRoots_eval, cubicProdRoots_deriv, Prod.le_def]
    refine ⟨?_, ?_⟩
    · dsimp only [Prod.fst_smul, Prod.fst_mul, Prod.fst_sub, Prod.fst_star]
      have hstar3 : star (3 : ℂ) = 3 := by simp
      have h9 : ((1 / 9 : ℝ) : ℂ) * 9 = 1 := by norm_num
      have heq : ((1 / 9 : ℝ) : ℂ) *
          ((z.1 - 0) * (3 * z.1 ^ 2) * star (3 * z.1 ^ 2) * star (z.1 - 0)) =
          (z.1 ^ 3 - 0 ^ 3) * star (z.1 ^ 3 - 0 ^ 3) := by
        calc ((1 / 9 : ℝ) : ℂ) * ((z.1 - 0) * (3 * z.1 ^ 2) * star (3 * z.1 ^ 2) * star (z.1 - 0))
            = (((1 / 9 : ℝ) : ℂ) * 9) * (z.1 ^ 3 * star z.1 ^ 3) := by
                simp only [sub_zero, star_mul, star_pow, hstar3]; ring
          _ = (z.1 ^ 3 - 0 ^ 3) * star (z.1 ^ 3 - 0 ^ 3) := by
                rw [h9, one_mul]
                simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
                  star_pow]
      exact le_of_eq heq
    · simpa [smul_eq_mul] using hcoord2

/-- For `cubicProdRoots` over $\mathbb{C} \times \mathbb{C}$, the norm inequality of Conjecture
`\label{DUALSMALE}` fails at $z_0 = (3/2, 2)$, where $\|P'(z_0)\|/3 = 3$ while the two critical
points $w = (0, 1)$ and $w = (0, -1)$ yield difference-quotient ratios $8/3 < 3$ and $9/8 < 3$. -/
theorem norm_dual_fails_for_cubic_prod :
    let z₀ : ℂ × ℂ := (3 / 2, 2)
    factoredPolyDeriv cubicProdRoots z₀ ≠ 0 ∧
      ∀ w : ℂ × ℂ, factoredPolyDeriv cubicProdRoots w = 0 →
        ‖factoredPoly cubicProdRoots z₀ - factoredPoly cubicProdRoots w‖ / ‖z₀ - w‖ <
          ‖factoredPolyDeriv cubicProdRoots z₀‖ / (3 : ℝ) := by
  intro z₀
  have hderiv_z₀ : factoredPolyDeriv cubicProdRoots z₀ = (27 / 4, 9) := by
    rw [cubicProdRoots_deriv]
    ext <;> simp [z₀] <;> norm_num
  have hnorm_deriv : ‖factoredPolyDeriv cubicProdRoots z₀‖ = 9 := by
    rw [hderiv_z₀, Prod.norm_def]
    have h1 : ‖(27 / 4 : ℂ)‖ = 27 / 4 := by norm_num
    have h2 : ‖(9 : ℂ)‖ = 9 := by norm_num
    rw [h1, h2]
    norm_num
  refine ⟨?_, fun w hw ↦ ?_⟩
  · intro h0
    rw [h0, norm_zero] at hnorm_deriv
    norm_num at hnorm_deriv
  · rw [hnorm_deriv]
    rw [cubicProdRoots_deriv, Prod.mk_eq_zero] at hw
    obtain ⟨hw1, hw2⟩ := hw
    have hw1_0 : w.1 = 0 := by
      have hsq : w.1 ^ 2 = 0 := (mul_eq_zero.mp hw1).resolve_left (by norm_num)
      exact sq_eq_zero_iff.mp hsq
    have hw2_cases : w.2 = 1 ∨ w.2 = -1 := by
      have hsub : w.2 ^ 2 - 1 = 0 := (mul_eq_zero.mp hw2).resolve_left (by norm_num)
      have hsq : w.2 ^ 2 = 1 ^ 2 := by linear_combination hsub
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    rcases hw2_cases with hw2_1 | hw2_neg1
    · have hw_eq : w = (0, 1) := Prod.ext hw1_0 hw2_1
      rw [hw_eq]
      have hnum : ‖factoredPoly cubicProdRoots z₀ - factoredPoly cubicProdRoots (0, 1)‖ = 4 := by
        rw [cubicProdRoots_eval, cubicProdRoots_eval, Prod.norm_def]
        simp only [z₀, Prod.fst_sub, Prod.snd_sub]
        have h1 : ‖((3 / 2 : ℂ) ^ 3 - (0 : ℂ) ^ 3)‖ = 27 / 8 := by norm_num
        have h2 : ‖((2 : ℂ) ^ 3 - 3 * 2 - ((1 : ℂ) ^ 3 - 3 * 1))‖ = 4 := by norm_num
        rw [h1, h2]
        norm_num
      have hden : ‖z₀ - (0, 1)‖ = 3 / 2 := by
        rw [Prod.norm_def]
        simp only [z₀, Prod.fst_sub, Prod.snd_sub]
        have h1 : ‖(3 / 2 : ℂ) - 0‖ = 3 / 2 := by norm_num
        have h2 : ‖(2 : ℂ) - 1‖ = 1 := by norm_num
        rw [h1, h2]
        norm_num
      rw [hnum, hden]
      norm_num
    · have hw_eq : w = (0, -1) := Prod.ext hw1_0 hw2_neg1
      rw [hw_eq]
      have hnum : ‖factoredPoly cubicProdRoots z₀ - factoredPoly cubicProdRoots (0, -1)‖ =
          27 / 8 := by
        rw [cubicProdRoots_eval, cubicProdRoots_eval, Prod.norm_def]
        simp only [z₀, Prod.fst_sub, Prod.snd_sub]
        have h1 : ‖((3 / 2 : ℂ) ^ 3 - (0 : ℂ) ^ 3)‖ = 27 / 8 := by norm_num
        have h2 : ‖((2 : ℂ) ^ 3 - 3 * 2 - ((-1 : ℂ) ^ 3 - 3 * (-1)))‖ = 0 := by norm_num
        rw [h1, h2]
        norm_num
      have hden : ‖z₀ - (0, -1)‖ = 3 := by
        rw [Prod.norm_def]
        simp only [z₀, Prod.fst_sub, Prod.snd_sub]
        have h1 : ‖(3 / 2 : ℂ) - 0‖ = 3 / 2 := by norm_num
        have h2 : ‖(2 : ℂ) - (-1)‖ = 3 := by norm_num
        rw [h1, h2]
        norm_num
      rw [hnum, hden]
      norm_num

/-- Direct corollary of `norm_dual_fails_for_cubic_prod`: Conjecture `\label{DUALSMALE}`
(`CStarDubininSugawaConjecture`) fails over $\mathcal{A} = \mathbb{C} \times \mathbb{C}$ at
degree $n = 3$. -/
theorem cstarDubininSugawa_cubic_prod_false : ¬ CStarDubininSugawaConjecture (ℂ × ℂ) 3 := by
  intro hConj
  obtain ⟨hz₀, hfail⟩ := norm_dual_fails_for_cubic_prod
  obtain ⟨w, hw, hle⟩ := (cstarDubininSugawaConjecture_def (ℂ × ℂ) 3).mp hConj
    (by decide) cubicProdRoots (3 / 2, 2) hz₀
  exact not_lt_of_ge hle (hfail w hw)

/-- Direct corollary of `norm_dual_fails_for_cubic_prod`: the Banach-algebraic Dubinin–Sugawa
Dual Conjecture (`BanachDubininSugawaConjecture`, Remark 3.4(i)) fails over
$\mathcal{A} = \mathbb{C} \times \mathbb{C}$ at degree $n = 3$. -/
theorem banachDubininSugawa_cubic_prod_false : ¬ BanachDubininSugawaConjecture (ℂ × ℂ) 3 := by
  intro hConj
  obtain ⟨hz₀, hfail⟩ := norm_dual_fails_for_cubic_prod
  obtain ⟨w, hw, hle⟩ := (banachDubininSugawaConjecture_def (ℂ × ℂ) 3).mp hConj
    (by decide) cubicProdRoots (3 / 2, 2) hz₀
  exact not_lt_of_ge hle (hfail w hw)

private lemma complex_cubic_eval_sub_and_deriv (a : Fin 3 → ℂ) (z₀ ζ : ℂ) :
    let y₀ := z₀ - a 0
    let y₁ := z₀ - a 1
    let y₂ := z₀ - a 2
    let s₁ := y₀ + y₁ + y₂
    let s₂ := y₀ * y₁ + y₁ * y₂ + y₂ * y₀
    factoredPolyDeriv a z₀ = s₂ ∧
      factoredPolyDeriv a (z₀ - ζ) = 3 * ζ ^ 2 - 2 * s₁ * ζ + s₂ ∧
      factoredPoly a z₀ - factoredPoly a (z₀ - ζ) = ζ * (s₂ - s₁ * ζ + ζ ^ 2) := by
  dsimp only
  have ha : a = ![a 0, a 1, a 2] := by ext i; fin_cases i <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [ha]
    rw [factoredPolyDeriv_three]
    ring
  · conv_lhs => rw [ha]
    rw [factoredPolyDeriv_three]
    ring
  · conv_lhs => rw [ha]
    rw [factoredPoly_three, factoredPoly_three]
    ring

private lemma exists_quadratic_root_pair (s₁ s₂ : ℂ) :
    ∃ ζ₁ ζ₂ : ℂ,
      3 * ζ₁ ^ 2 - 2 * s₁ * ζ₁ + s₂ = 0 ∧
      3 * ζ₂ ^ 2 - 2 * s₁ * ζ₂ + s₂ = 0 ∧
      ζ₁ + ζ₂ = 2 * s₁ / 3 ∧
      ζ₁ * ζ₂ = s₂ / 3 := by
  let Q : ℂ[X] := C 3 * X ^ 2 - C (2 * s₁) * X + C s₂
  have hQ_deg : Q.natDegree = 2 := by
    dsimp [Q]
    compute_degree!
  have hQ_ne : Q ≠ 0 := fun h ↦ by simp [h] at hQ_deg
  have hQ_deg0 : Q.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hQ_ne, hQ_deg]
    decide
  obtain ⟨ζ₁, hζ₁⟩ := (IsAlgClosed.splits Q).exists_eval_eq_zero hQ_deg0
  have h1 : 3 * ζ₁ ^ 2 - 2 * s₁ * ζ₁ + s₂ = 0 := by
    simpa [Q] using hζ₁
  let ζ₂ : ℂ := 2 * s₁ / 3 - ζ₁
  refine ⟨ζ₁, ζ₂, h1, ?_, ?_, ?_⟩
  · dsimp [ζ₂]
    linear_combination h1
  · dsimp [ζ₂]
    ring
  · dsimp [ζ₂]
    linear_combination -(1 / 3 : ℂ) * h1

private lemma norm_ge_third_of_two_mul_sub_one_le {x : ℂ} (h : ‖2 * x - 1‖ ≤ 1 / 3) :
    1 / 3 ≤ ‖x‖ := by
  have htri : (1 : ℝ) ≤ ‖2 * x - 1‖ + 2 * ‖x‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by norm_num
      _ = ‖(1 - 2 * x) + 2 * x‖ := by ring_nf
      _ ≤ ‖1 - 2 * x‖ + ‖2 * x‖ := norm_add_le _ _
      _ = ‖2 * x - 1‖ + 2 * ‖x‖ := by
          rw [norm_sub_rev, norm_mul, Complex.norm_ofNat]
  linarith

private lemma max_norm_ge_third_of_prod_eq_ninth {x₁ x₂ : ℂ}
    (hprod : (2 * x₁ - 1) * (2 * x₂ - 1) = 1 / 9) :
    1 / 3 ≤ ‖x₁‖ ∨ 1 / 3 ≤ ‖x₂‖ := by
  have hnorm_prod : ‖2 * x₁ - 1‖ * ‖2 * x₂ - 1‖ = 1 / 9 := by
    calc ‖2 * x₁ - 1‖ * ‖2 * x₂ - 1‖
        = ‖(2 * x₁ - 1) * (2 * x₂ - 1)‖ := (norm_mul _ _).symm
      _ = ‖(1 / 9 : ℂ)‖ := by rw [hprod]
      _ = 1 / 9 := by norm_num
  have hle : ‖2 * x₁ - 1‖ ≤ 1 / 3 ∨ ‖2 * x₂ - 1‖ ≤ 1 / 3 := by
    by_contra! hgt
    have h1 : 0 ≤ ‖2 * x₁ - 1‖ := norm_nonneg _
    nlinarith [hgt.1, hgt.2]
  exact hle.elim
    (fun h ↦ Or.inl (norm_ge_third_of_two_mul_sub_one_le h))
    (fun h ↦ Or.inr (norm_ge_third_of_two_mul_sub_one_le h))

private lemma complex_cubic_strong_dual_holds (a : Fin 3 → ℂ) (z₀ : ℂ)
    (hz₀ : factoredPolyDeriv a z₀ ≠ 0) :
    ∃ w : ℂ, factoredPolyDeriv a w = 0 ∧
      ‖factoredPolyDeriv a z₀‖ / 3 ≤
        ‖factoredPoly a z₀ - factoredPoly a w‖ / ‖z₀ - w‖ := by
  let y₀ := z₀ - a 0
  let y₁ := z₀ - a 1
  let y₂ := z₀ - a 2
  let s₁ := y₀ + y₁ + y₂
  let s₂ := y₀ * y₁ + y₁ * y₂ + y₂ * y₀
  have hs₂_eq : factoredPolyDeriv a z₀ = s₂ := (complex_cubic_eval_sub_and_deriv a z₀ 0).1
  have hs₂_ne : s₂ ≠ 0 := hs₂_eq ▸ hz₀
  obtain ⟨ζ₁, ζ₂, hq₁, hq₂, hsum, hprod⟩ := exists_quadratic_root_pair s₁ s₂
  have hζ_prod_ne : ζ₁ * ζ₂ ≠ 0 := by
    rw [hprod]
    exact div_ne_zero hs₂_ne (by norm_num)
  have hζ₁_ne : ζ₁ ≠ 0 := left_ne_zero_of_mul hζ_prod_ne
  have hζ₂_ne : ζ₂ ≠ 0 := right_ne_zero_of_mul hζ_prod_ne
  let w₁ : ℂ := z₀ - ζ₁
  let w₂ : ℂ := z₀ - ζ₂
  have hw₁_deriv : factoredPolyDeriv a w₁ = 0 := by
    rw [(complex_cubic_eval_sub_and_deriv a z₀ ζ₁).2.1]
    exact hq₁
  have hw₂_deriv : factoredPolyDeriv a w₂ = 0 := by
    rw [(complex_cubic_eval_sub_and_deriv a z₀ ζ₂).2.1]
    exact hq₂
  let x₁ : ℂ := (factoredPoly a z₀ - factoredPoly a w₁) / ((z₀ - w₁) * factoredPolyDeriv a z₀)
  let x₂ : ℂ := (factoredPoly a z₀ - factoredPoly a w₂) / ((z₀ - w₂) * factoredPolyDeriv a z₀)
  have hx₁_lin : 2 * x₁ - 1 = (s₂ - 2 * s₁ * ζ₁) / (3 * s₂) := by
    have hzw : z₀ - w₁ = ζ₁ := by dsimp [w₁]; ring
    have hdiff : factoredPoly a z₀ - factoredPoly a w₁ = ζ₁ * (s₂ - s₁ * ζ₁ + ζ₁ ^ 2) :=
      (complex_cubic_eval_sub_and_deriv a z₀ ζ₁).2.2
    dsimp [x₁]
    rw [hzw, hdiff, hs₂_eq]
    field_simp [hζ₁_ne, hs₂_ne]
    linear_combination 2 * hq₁
  have hx₂_lin : 2 * x₂ - 1 = (s₂ - 2 * s₁ * ζ₂) / (3 * s₂) := by
    have hzw : z₀ - w₂ = ζ₂ := by dsimp [w₂]; ring
    have hdiff : factoredPoly a z₀ - factoredPoly a w₂ = ζ₂ * (s₂ - s₁ * ζ₂ + ζ₂ ^ 2) :=
      (complex_cubic_eval_sub_and_deriv a z₀ ζ₂).2.2
    dsimp [x₂]
    rw [hzw, hdiff, hs₂_eq]
    field_simp [hζ₂_ne, hs₂_ne]
    linear_combination 2 * hq₂
  have hx_prod : (2 * x₁ - 1) * (2 * x₂ - 1) = 1 / 9 := by
    have hid : (s₂ - 2 * s₁ * ζ₁) * (s₂ - 2 * s₁ * ζ₂) = s₂ ^ 2 := by
      linear_combination -2 * s₁ * s₂ * hsum + 4 * s₁ ^ 2 * hprod
    calc (2 * x₁ - 1) * (2 * x₂ - 1)
        = ((s₂ - 2 * s₁ * ζ₁) * (s₂ - 2 * s₁ * ζ₂)) / (9 * s₂ ^ 2) := by
            rw [hx₁_lin, hx₂_lin]
            ring
      _ = s₂ ^ 2 / (9 * s₂ ^ 2) := by rw [hid]
      _ = 1 / 9 := by field_simp [hs₂_ne]
  have hnorm_ge : ∀ (w ζ x : ℂ), z₀ - w = ζ → ζ ≠ 0 →
      x = (factoredPoly a z₀ - factoredPoly a w) / ((z₀ - w) * factoredPolyDeriv a z₀) →
      1 / 3 ≤ ‖x‖ →
      ‖factoredPolyDeriv a z₀‖ / 3 ≤ ‖factoredPoly a z₀ - factoredPoly a w‖ / ‖z₀ - w‖ := by
    intro w ζ x hzw hζ_ne hx hx_ge
    have hzw_norm_pos : 0 < ‖z₀ - w‖ := by
      rw [hzw]
      exact norm_pos_iff.mpr hζ_ne
    have hderiv_norm_pos : 0 < ‖factoredPolyDeriv a z₀‖ := norm_pos_iff.mpr hz₀
    have hx_norm : ‖x‖ =
        ‖factoredPoly a z₀ - factoredPoly a w‖ / (‖z₀ - w‖ * ‖factoredPolyDeriv a z₀‖) := by
      rw [hx, norm_div, norm_mul]
    rw [hx_norm, le_div_iff₀ (mul_pos hzw_norm_pos hderiv_norm_pos)] at hx_ge
    rw [le_div_iff₀ hzw_norm_pos]
    linarith
  rcases max_norm_ge_third_of_prod_eq_ninth hx_prod with hx₁_ge | hx₂_ge
  · exact ⟨w₁, hw₁_deriv, hnorm_ge w₁ ζ₁ x₁ (by dsimp [w₁]; ring) hζ₁_ne rfl hx₁_ge⟩
  · exact ⟨w₂, hw₂_deriv, hnorm_ge w₂ ζ₂ x₂ (by dsimp [w₂]; ring) hζ₂_ne rfl hx₂_ge⟩

private lemma cstarStrongDubininSugawa_complex_three :
    CStarStrongDubininSugawaConjecture ℂ 3 := by
  refine (cstarStrongDubininSugawa_complex_iff 3).mpr ?_
  rw [cstarDubininSugawaConjecture_def]
  intro _ a z hz
  exact complex_cubic_strong_dual_holds a z hz

/-- Over $\mathcal{A} = \mathbb{C} \times \mathbb{C}$ at degree $n = 3$, the strong-order
C⋆-algebraic Dubinin–Sugawa Dual Mean Value Conjecture holds for
**every** factored cubic polynomial. -/
theorem cstarStrongDubininSugawa_cubic_prod_holds :
    CStarStrongDubininSugawaConjecture (ℂ × ℂ) 3 := by
  rw [cstarStrongDubininSugawaConjecture_iff_of_starOrderedRing]
  intro _ a z _
  let a₁ : Fin 3 → ℂ := fun i ↦ (a i).1
  let a₂ : Fin 3 → ℂ := fun i ↦ (a i).2
  have hpoly_fst : ∀ u : ℂ × ℂ, (factoredPoly a u).1 = factoredPoly a₁ u.1 := fun u ↦ by
    rw [factoredPoly_def, factoredPoly_def]
    exact map_prod (RingHom.fst ℂ ℂ) (fun i : Fin 3 ↦ u - a i) Finset.univ
  have hpoly_snd : ∀ u : ℂ × ℂ, (factoredPoly a u).2 = factoredPoly a₂ u.2 := fun u ↦ by
    rw [factoredPoly_def, factoredPoly_def]
    exact map_prod (RingHom.snd ℂ ℂ) (fun i : Fin 3 ↦ u - a i) Finset.univ
  have hderiv_fst : ∀ u : ℂ × ℂ, (factoredPolyDeriv a u).1 = factoredPolyDeriv a₁ u.1 :=
    fun u ↦ by
      rw [factoredPolyDeriv_def, factoredPolyDeriv_def]
      exact (map_sum (RingHom.fst ℂ ℂ)
        (fun j : Fin 3 ↦ ∏ i ∈ Finset.univ.erase j, (u - a i)) Finset.univ).trans
        (Finset.sum_congr rfl fun j _ ↦
          map_prod (RingHom.fst ℂ ℂ) (fun i : Fin 3 ↦ u - a i) (Finset.univ.erase j))
  have hderiv_snd : ∀ u : ℂ × ℂ, (factoredPolyDeriv a u).2 = factoredPolyDeriv a₂ u.2 :=
    fun u ↦ by
      rw [factoredPolyDeriv_def, factoredPolyDeriv_def]
      exact (map_sum (RingHom.snd ℂ ℂ)
        (fun j : Fin 3 ↦ ∏ i ∈ Finset.univ.erase j, (u - a i)) Finset.univ).trans
        (Finset.sum_congr rfl fun j _ ↦
          map_prod (RingHom.snd ℂ ℂ) (fun i : Fin 3 ↦ u - a i) (Finset.univ.erase j))
  have hcoord1 : ∃ w₁ : ℂ, factoredPolyDeriv a₁ w₁ = 0 ∧
      (((3 : ℝ) ^ 2 : ℂ)⁻¹) •
          ((z.1 - w₁) * factoredPolyDeriv a₁ z.1 *
            star (factoredPolyDeriv a₁ z.1) * star (z.1 - w₁)) ≤
        (factoredPoly a₁ z.1 - factoredPoly a₁ w₁) *
          star (factoredPoly a₁ z.1 - factoredPoly a₁ w₁) := by
    by_cases h1 : factoredPolyDeriv a₁ z.1 = 0
    · exact ⟨z.1, h1, by simp⟩
    · exact (cstarStrongDubininSugawaConjecture_iff_of_starOrderedRing ℂ 3).mp
        cstarStrongDubininSugawa_complex_three (by decide) a₁ z.1 h1
  have hcoord2 : ∃ w₂ : ℂ, factoredPolyDeriv a₂ w₂ = 0 ∧
      (((3 : ℝ) ^ 2 : ℂ)⁻¹) •
          ((z.2 - w₂) * factoredPolyDeriv a₂ z.2 *
            star (factoredPolyDeriv a₂ z.2) * star (z.2 - w₂)) ≤
        (factoredPoly a₂ z.2 - factoredPoly a₂ w₂) *
          star (factoredPoly a₂ z.2 - factoredPoly a₂ w₂) := by
    by_cases h2 : factoredPolyDeriv a₂ z.2 = 0
    · exact ⟨z.2, h2, by simp⟩
    · exact (cstarStrongDubininSugawaConjecture_iff_of_starOrderedRing ℂ 3).mp
        cstarStrongDubininSugawa_complex_three (by decide) a₂ z.2 h2
  obtain ⟨w₁, hw₁, hle₁⟩ := hcoord1
  obtain ⟨w₂, hw₂, hle₂⟩ := hcoord2
  refine ⟨(w₁, w₂), ?_, ?_⟩
  · ext
    · simpa [hderiv_fst] using hw₁
    · simpa [hderiv_snd] using hw₂
  · rw [Prod.le_def]
    refine ⟨?_, ?_⟩
    · simpa [hpoly_fst, hderiv_fst] using hle₁
    · simpa [hpoly_snd, hderiv_snd] using hle₂

/-- **Note 4 (Proof of Theorem 3.3, lines 344–350)**: the strong-order property of Conjecture
`\label{STRONGERDUALSMALE}` does **not** imply the norm inequality of Conjecture
`\label{DUALSMALE}` even for a fixed polynomial over $\mathbb{C} \times \mathbb{C}$. -/
theorem cstarStrongDubininSugawa_not_implies_cstarDubininSugawa :
    ¬ ∀ (A : Type) [CommCStarAlgebra A] (n : ℕ) (a : Fin n → A),
      (2 ≤ n → ∀ z : A, factoredPolyDeriv a z ≠ 0 →
        ∃ w : A, factoredPolyDeriv a w = 0 ∧
          @LE.le A (CStarAlgebra.spectralOrder A).toLE
            ((((n : ℝ) ^ 2 : ℂ)⁻¹) •
              ((z - w) * factoredPolyDeriv a z * star (factoredPolyDeriv a z) * star (z - w)))
            ((factoredPoly a z - factoredPoly a w) *
              star (factoredPoly a z - factoredPoly a w))) →
      (2 ≤ n → ∀ z : A, factoredPolyDeriv a z ≠ 0 →
        ∃ w : A, factoredPolyDeriv a w = 0 ∧
          ‖factoredPolyDeriv a z‖ / (n : ℝ) ≤
            ‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖) := by
  intro hImp
  obtain ⟨hz₀, hfail⟩ := norm_dual_fails_for_cubic_prod
  obtain ⟨w, hw, hle⟩ := hImp (ℂ × ℂ) 3 cubicProdRoots
    (fun hn z hz ↦ (cstarStrongDubininSugawaConjecture_def (ℂ × ℂ) 3).mp
      cstarStrongDubininSugawa_cubic_prod_holds hn cubicProdRoots z hz)
    (by decide) (3 / 2, 2) hz₀
  exact not_lt_of_ge hle (hfail w hw)

/-- **Note 4 (Proof of Theorem 3.3, lines 344–350, conjecture-level refutation)**: the
strong-order C⋆-algebraic Dubinin–Sugawa Conjecture (`CStarStrongDubininSugawaConjecture`) holds
for $\mathcal{A} = \mathbb{C} \times \mathbb{C}$ and $n = 3$, whereas the norm conjecture
(`CStarDubininSugawaConjecture`) fails for the same algebra and degree. Hence the global
conjecture-level implication `CStarStrongDubininSugawaConjecture → CStarDubininSugawaConjecture`
is false. -/
theorem cstarStrongDubininSugawa_conjecture_not_implies_cstarDubininSugawa :
    ¬ ∀ (A : Type) [CommCStarAlgebra A] (n : ℕ),
      CStarStrongDubininSugawaConjecture A n → CStarDubininSugawaConjecture A n := by
  intro hImp
  exact cstarDubininSugawa_cubic_prod_false
    (hImp (ℂ × ℂ) 3 cstarStrongDubininSugawa_cubic_prod_holds)

end ProofStepNotes

end Papers.arxiv_2206_08154
