module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luana L. Silva Ribeiro, Alagacone Sri
   Ranga, Yen Chi Lun, "Complementary Romanovski-Routh polynomials and their zeros",
   arXiv:2212.02260, https://arxiv.org/abs/2212.02260. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Complementary Romanovski–Routh Polynomials: Definitions and Core Properties

This module formalizes the foundational definitions and algebraic/differential properties of the
complementary Romanovski–Routh (CRR) polynomials $\mathcal{P}_n(b; x)$ and their $k$-th
associated counterparts $\mathcal{P}_n^{(k)}(b; x)$ for $b = \lambda + i\eta$ ($\lambda > 0$,
$\eta \in \mathbb{R}$):

1. **Recurrence coefficients**: $c_n^{(b)} = \eta / (\lambda + n - 1)$ and
   $d_{n+1}^{(\lambda)} = n(n + 2\lambda - 1) / (4(n + \lambda - 1)(n + \lambda))$, including
   positivity of $d_{n+1}^{(\lambda)}$ for $\lambda > 0$ and the $1/4$ threshold across
   $\lambda > 1$, $\lambda = 1$, and $0 < \lambda < 1$.
2. **Associated, CRR, and monic CRR polynomials**: $R_{II}$-type three-term recurrence, exact
   degree $n$, positivity and closed-form Pochhammer expression for leading coefficients, Gauss
   hypergeometric representation ${}_2F_1(-n, \lambda + i\eta; 2\lambda; -2i / (x - i))$, and
   $\eta \mapsto -\eta$ parity symmetry.
3. **Generalized eigenvalue problem**: Hermitian tridiagonal matrices $\mathbf{A}_n^{(b)}$ and
   $\mathbf{B}_n^{(b)}$ satisfying
   $\det(x \mathbf{B}_n^{(b)} - \mathbf{A}_n^{(b)}) = \mathcal{P}_n(b; x)$ and yielding
   eigenvectors at every zero of $\mathcal{P}_n(b; x)$.
4. **Second-order differential equation**: polynomial and pointwise second-order linear ODE
   satisfied by $\mathcal{P}_n(b; x)$.

## Main declarations

* `crrCoeffC`, `crrCoeffC_def`, `crrCoeffC_succ`, `crrCoeffD`, `crrCoeffD_def`, `crrCoeffD_succ`,
  `crrCoeffD_pos`, `crrCoeffD_lt_quarter`, `crrCoeffD_one`, `quarter_lt_crrCoeffD`,
  `crrCoeffD_lt_half`.
* `assocCrrPoly`, `assocCrrPoly_zero`, `assocCrrPoly_one`, `assocCrrPoly_succ_succ`, `crrPoly`,
  `crrPoly_def`, `monicCrrPoly`, `monicCrrPoly_def`, `natDegree_assocCrrPoly`,
  `degree_assocCrrPoly`, `leadingCoeff_assocCrrPoly_pos`, `assocCrrPoly_ne_zero`,
  `leadingCoeff_crrPoly`, `monic_monicCrrPoly`.
* `monicCrrPoly_eval_eq_ordinaryHypergeometric`, `assocCrrPoly_neg_eta`, `eval_crrPoly_neg_eta`.
* `crrMatrixA`, `crrMatrixB`, `isHermitian_crrMatrixA`, `isHermitian_crrMatrixB`,
  `det_smul_crrMatrixB_sub_crrMatrixA`, `exists_ne_zero_mulVec_eq_of_eval_crrPoly_eq_zero`.
* `crrPoly_ode_poly`, `crrPoly_ode`.

## Source correspondence

* `OnZerosOfRomanovski_correcao_DEPOIS.tex` (`arXiv:2212.02260v1`):
  - Section 1 (unnumbered displays): `monicCrrPoly`, `monicCrrPoly_eval_eq_ordinaryHypergeometric`.
  - Section 2, Eqs. (2.1)–(2.2): `crrCoeffC`, `crrCoeffD`, `crrPoly`.
  - Section 2, Eq. (2.3): `crrMatrixA`, `crrMatrixB`, `det_smul_crrMatrixB_sub_crrMatrixA`,
    `exists_ne_zero_mulVec_eq_of_eval_crrPoly_eq_zero`.
  - Section 2, Eq. (2.4): `crrPoly_ode_poly`, `crrPoly_ode`.
  - Section 3, Eq. (3.4): `assocCrrPoly`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02260

open Finset Matrix Polynomial
open scoped ComplexConjugate Nat Topology

/-! ### 1. Recurrence Coefficients -/

section RecurrenceCoefficients

/-- First $R_{II}$-recurrence coefficient $c_n^{(b)} = \eta / (\lambda + n - 1)$ for $n \ge 1$. -/
def crrCoeffC (lam eta : ℝ) (n : ℕ) : ℝ := eta / (lam + n - 1)

/-- Definitional unfolding of `crrCoeffC`. -/
theorem crrCoeffC_def (lam eta : ℝ) (n : ℕ) :
    crrCoeffC lam eta n = eta / (lam + n - 1) := rfl

@[simp, grind =]
theorem crrCoeffC_succ (lam eta : ℝ) (m : ℕ) :
    crrCoeffC lam eta (m + 1) = eta / (lam + m) := by rw [crrCoeffC_def]; push_cast; ring_nf

@[simp]
theorem crrCoeffC_neg_eta (lam eta : ℝ) (n : ℕ) :
    crrCoeffC lam (-eta) n = -crrCoeffC lam eta n := by simp [crrCoeffC_def, neg_div]

/-- Second $R_{II}$-recurrence coefficient
$d_{n+1}^{(\lambda)} = n(n + 2\lambda - 1) / (4(n + \lambda - 1)(n + \lambda))$ for $n \ge 1$. -/
def crrCoeffD (lam : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * (n + 2 * lam - 1) / (4 * (n + lam - 1) * (n + lam))

/-- Definitional unfolding of `crrCoeffD`. -/
theorem crrCoeffD_def (lam : ℝ) (n : ℕ) :
    crrCoeffD lam n = (n : ℝ) * (n + 2 * lam - 1) / (4 * (n + lam - 1) * (n + lam)) := rfl

@[simp, grind =]
theorem crrCoeffD_succ (lam : ℝ) (m : ℕ) :
    crrCoeffD lam (m + 1) =
      ((m : ℝ) + 1) * ((m : ℝ) + 2 * lam) / (4 * ((m : ℝ) + lam) * ((m : ℝ) + lam + 1)) := by
  rw [crrCoeffD_def]; push_cast; ring_nf

/-- Positivity of $d_{n+1}^{(\lambda)}$ for $\lambda > 0$ and $n \ge 1$. -/
theorem crrCoeffD_pos {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    0 < crrCoeffD lam n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [crrCoeffD_succ]; positivity

/-- Sharp upper bound $d_{n+1}^{(\lambda)} < 1/4$ for $\lambda > 1$ and $n \ge 1$. -/
theorem crrCoeffD_lt_quarter {lam : ℝ} (hlam : 1 < lam) {n : ℕ} (hn : 1 ≤ n) :
    crrCoeffD lam n < 1 / 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [crrCoeffD_succ, div_lt_div_iff₀ (by positivity) zero_lt_four]
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- Exact constant value $d_{n+1}^{(1)} = 1/4$ at $\lambda = 1$ for $n \ge 1$. -/
theorem crrCoeffD_one {n : ℕ} (hn : 1 ≤ n) : crrCoeffD 1 n = 1 / 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [crrCoeffD_succ]; have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

/-- Reverse inequality $1/4 < d_{n+1}^{(\lambda)}$ for $0 < \lambda < 1$ and $n \ge 1$. -/
theorem quarter_lt_crrCoeffD {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ}
    (hn : 1 ≤ n) : 1 / 4 < crrCoeffD lam n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [crrCoeffD_succ, div_lt_div_iff₀ zero_lt_four (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- Universal chain-sequence upper bound $d_{n+1}^{(\lambda)} < 1/2$ for all $\lambda > 0$ and
$n \ge 1$. -/
theorem crrCoeffD_lt_half {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    crrCoeffD lam n < 1 / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [crrCoeffD_succ, div_lt_div_iff₀ (by positivity) zero_lt_two]
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

end RecurrenceCoefficients

/-! ### 2. Associated, CRR, and Monic CRR Polynomials -/

section PolynomialDefinitions

/-- The $k$-th associated complementary Romanovski–Routh polynomial $\mathcal{P}_n^{(k)}(b; x)$
defined by the $R_{II}$-type three-term recurrence with parameters $b = \lambda + i\eta$. -/
def assocCrrPoly (k : ℕ) (lam eta : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X - C (crrCoeffC lam eta (k + 1))
  | n + 2 =>
      (X - C (crrCoeffC lam eta (k + n + 2))) * assocCrrPoly k lam eta (n + 1) -
        C (crrCoeffD lam (k + n + 1)) * (X ^ 2 + 1) * assocCrrPoly k lam eta n

@[simp, grind =]
theorem assocCrrPoly_zero (k : ℕ) (lam eta : ℝ) : assocCrrPoly k lam eta 0 = 1 := rfl

@[simp, grind =]
theorem assocCrrPoly_one (k : ℕ) (lam eta : ℝ) :
    assocCrrPoly k lam eta 1 = X - C (crrCoeffC lam eta (k + 1)) := rfl

@[simp, grind =]
theorem assocCrrPoly_succ_succ (k : ℕ) (lam eta : ℝ) (n : ℕ) :
    assocCrrPoly k lam eta (n + 2) =
      (X - C (crrCoeffC lam eta (k + n + 2))) * assocCrrPoly k lam eta (n + 1) -
        C (crrCoeffD lam (k + n + 1)) * (X ^ 2 + 1) * assocCrrPoly k lam eta n := rfl

/-- The $n$-th complementary Romanovski–Routh polynomial $\mathcal{P}_n(b; x) =
\mathcal{P}_n^{(0)}(b; x)$ for $b = \lambda + i\eta$. -/
def crrPoly (lam eta : ℝ) (n : ℕ) : ℝ[X] := assocCrrPoly 0 lam eta n

/-- Definitional unfolding of `crrPoly`. -/
theorem crrPoly_def (lam eta : ℝ) (n : ℕ) : crrPoly lam eta n = assocCrrPoly 0 lam eta n := rfl

@[simp]
theorem crrPoly_zero (lam eta : ℝ) : crrPoly lam eta 0 = 1 := rfl

@[simp]
theorem crrPoly_one (lam eta : ℝ) :
    crrPoly lam eta 1 = X - C (crrCoeffC lam eta 1) := by simp [crrPoly_def]

/-- Three-term $R_{II}$-recurrence for `crrPoly`. -/
theorem crrPoly_succ_succ (lam eta : ℝ) (n : ℕ) :
    crrPoly lam eta (n + 2) =
      (X - C (crrCoeffC lam eta (n + 2))) * crrPoly lam eta (n + 1) -
        C (crrCoeffD lam (n + 1)) * (X ^ 2 + 1) * crrPoly lam eta n := by simp [crrPoly_def]

/-- The monic complementary Romanovski–Routh polynomial
$\widehat{\mathcal{P}}_n(b; x) = \frac{2^n (\lambda)_n}{(2\lambda)_n} \mathcal{P}_n(b; x)$. -/
def monicCrrPoly (lam eta : ℝ) (n : ℕ) : ℝ[X] :=
  C ((2 : ℝ) ^ n * (ascPochhammer ℝ n).eval lam / (ascPochhammer ℝ n).eval (2 * lam)) *
    crrPoly lam eta n

/-- Definitional unfolding of `monicCrrPoly`. -/
theorem monicCrrPoly_def (lam eta : ℝ) (n : ℕ) :
    monicCrrPoly lam eta n =
      C ((2 : ℝ) ^ n * (ascPochhammer ℝ n).eval lam / (ascPochhammer ℝ n).eval (2 * lam)) *
        crrPoly lam eta n := rfl

private def crrChainParam (k : ℕ) (lam : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => crrCoeffD lam (k + n + 1) / (1 - crrChainParam k lam n)

private lemma crrCoeffD_succ_eq_chain (lam : ℝ) (m : ℕ) (hlam : 0 < lam) :
    crrCoeffD lam (m + 1) =
      (1 - (m : ℝ) / (2 * (lam + m))) * (((m : ℝ) + 1) / (2 * (lam + m + 1))) := by
  rw [crrCoeffD_succ]; have h1 : lam + m ≠ 0 := by positivity
  have h2 : lam + m + 1 ≠ 0 := by positivity
  field_simp; ring

private lemma crrChainParam_bounds (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 ≤ crrChainParam k lam n ∧
      crrChainParam k lam n ≤ ((k + n : ℕ) : ℝ) / (2 * (lam + ((k + n : ℕ) : ℝ))) := by
  induction n with
  | zero => rw [crrChainParam, Nat.add_zero]; exact ⟨le_rfl, by positivity⟩
  | succ m ih =>
    rcases ih with ⟨_, hm_le⟩
    have hm_lt : crrChainParam k lam m < 1 / 2 :=
      lt_of_le_of_lt hm_le ((div_lt_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith))
    have hden_pos : 0 < 1 - crrChainParam k lam m := by linarith
    have hmin_pos : 0 < 1 - ((k + m : ℕ) : ℝ) / (2 * (lam + ((k + m : ℕ) : ℝ))) :=
      sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
    have hnext : 0 ≤ (((k + m : ℕ) : ℝ) + 1) / (2 * (lam + ((k + m : ℕ) : ℝ) + 1)) := by
      positivity
    rw [crrChainParam, crrCoeffD_succ_eq_chain lam (k + m) hlam]
    refine ⟨div_nonneg (mul_nonneg hmin_pos.le hnext) hden_pos.le, ?_⟩
    have hquot : (1 - ((k + m : ℕ) : ℝ) / (2 * (lam + ((k + m : ℕ) : ℝ)))) /
        (1 - crrChainParam k lam m) ≤ 1 := (div_le_one hden_pos).mpr (sub_le_sub_left hm_le 1)
    have hmul := mul_le_mul_of_nonneg_right hquot hnext
    rw [one_mul] at hmul
    convert hmul using 1 <;> push_cast <;> ring

private lemma one_sub_crrChainParam_pos (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 < 1 - crrChainParam k lam n := by
  have hlt : ((k + n : ℕ) : ℝ) / (2 * (lam + ((k + n : ℕ) : ℝ))) < 1 / 2 :=
    (div_lt_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith)
  linarith [(crrChainParam_bounds k hlam n).2]

private def assocCrrLead (k : ℕ) (lam : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (1 - crrChainParam k lam n) * assocCrrLead k lam n

private lemma assocCrrLead_pos (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 < assocCrrLead k lam n := by
  induction n with
  | zero => simp [assocCrrLead]
  | succ m ih => exact mul_pos (one_sub_crrChainParam_pos k hlam m) ih

private lemma assocCrrLead_succ_succ (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    assocCrrLead k lam (n + 2) =
      assocCrrLead k lam (n + 1) - crrCoeffD lam (k + n + 1) * assocCrrLead k lam n := by
  have hne : 1 - crrChainParam k lam n ≠ 0 := (one_sub_crrChainParam_pos k hlam n).ne'
  simp only [assocCrrLead, crrChainParam]; field_simp [hne]

private lemma crrChainParam_zero_eq {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    crrChainParam 0 lam n = (n : ℝ) / (2 * (lam + n)) := by
  induction n with
  | zero => simp [crrChainParam]
  | succ m ih =>
    rw [crrChainParam, ih, Nat.zero_add, crrCoeffD_succ_eq_chain lam m hlam]
    have hlt : (m : ℝ) / (2 * (lam + m)) < 1 / 2 :=
      (div_lt_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith)
    have h1 : 1 - (m : ℝ) / (2 * (lam + m)) ≠ 0 := by linarith
    push_cast; rw [mul_div_cancel_left₀ _ h1]; ring

private lemma assocCrrLead_zero_eq {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    assocCrrLead 0 lam n =
      (ascPochhammer ℝ n).eval (2 * lam) / ((2 : ℝ) ^ n * (ascPochhammer ℝ n).eval lam) := by
  induction n with
  | zero => simp [assocCrrLead]
  | succ m ih =>
    rw [assocCrrLead, ih, crrChainParam_zero_eq hlam m,
      ascPochhammer_succ_eval m (2 * lam), ascPochhammer_succ_eval m lam]
    have hlam_m : lam + m ≠ 0 := by positivity
    have hp1 : (ascPochhammer ℝ m).eval lam ≠ 0 := (ascPochhammer_pos m lam hlam).ne'
    have hp2 : (ascPochhammer ℝ m).eval (2 * lam) ≠ 0 :=
      (ascPochhammer_pos m (2 * lam) (by positivity)).ne'
    rw [pow_succ']; field_simp; ring

private lemma natDegree_and_leadingCoeff_assocCrrPoly (k : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (eta : ℝ) (n : ℕ) :
    (assocCrrPoly k lam eta n).natDegree = n ∧
      (assocCrrPoly k lam eta n).leadingCoeff = assocCrrLead k lam n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [assocCrrLead]
  | one => simp [assocCrrLead, crrChainParam]
  | more m ih0 ih1 =>
    obtain ⟨hdeg0, hlead0⟩ := ih0
    obtain ⟨hdeg1, hlead1⟩ := ih1
    have hp1 : assocCrrPoly k lam eta (m + 1) ≠ 0 :=
      leadingCoeff_ne_zero.mp (hlead1 ▸ (assocCrrLead_pos k hlam (m + 1)).ne')
    have hp0 : assocCrrPoly k lam eta m ≠ 0 :=
      leadingCoeff_ne_zero.mp (hlead0 ▸ (assocCrrLead_pos k hlam m).ne')
    set c := crrCoeffC lam eta (k + m + 2)
    set d := crrCoeffD lam (k + m + 1)
    have hd_pos : 0 < d := crrCoeffD_pos hlam (by omega)
    set A : ℝ[X] := (X - C c) * assocCrrPoly k lam eta (m + 1)
    set B : ℝ[X] := C d * (X ^ 2 + 1) * assocCrrPoly k lam eta m
    have hA_deg : A.natDegree = m + 2 := by
      rw [natDegree_mul (X_sub_C_ne_zero c) hp1, natDegree_X_sub_C, hdeg1]; ring
    have hA_lead : A.leadingCoeff = assocCrrLead k lam (m + 1) := by
      rw [leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul, hlead1]
    have hquad_monic : (X ^ 2 + (1 : ℝ[X])).Monic := by
      simpa only [map_one] using monic_X_pow_add_C (1 : ℝ) (by decide : 2 ≠ 0)
    have hquad_deg : (X ^ 2 + (1 : ℝ[X])).natDegree = 2 := by
      simpa only [map_one] using natDegree_X_pow_add_C (R := ℝ) (n := 2) (r := 1)
    have hCd_ne : C d * (X ^ 2 + (1 : ℝ[X])) ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr hd_pos.ne') hquad_monic.ne_zero
    have hB_deg : B.natDegree = m + 2 := by
      rw [natDegree_mul hCd_ne hp0, natDegree_mul (C_ne_zero.mpr hd_pos.ne') hquad_monic.ne_zero,
        natDegree_C, zero_add, hquad_deg, hdeg0]; ring
    have hB_lead : B.leadingCoeff = d * assocCrrLead k lam m := by
      rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, hquad_monic.leadingCoeff, mul_one,
        hlead0]
    have hcoeff_top : (A - B).coeff (m + 2) = assocCrrLead k lam (m + 2) := by
      rw [coeff_sub]
      conv_lhs => arg 1; rw [← hA_deg, coeff_natDegree, hA_lead]
      conv_lhs => arg 2; rw [← hB_deg, coeff_natDegree, hB_lead]
      exact (assocCrrLead_succ_succ k hlam m).symm
    have hsub_deg : (A - B).natDegree = m + 2 :=
      le_antisymm (natDegree_sub_le A B |>.trans (by rw [hA_deg, hB_deg, max_self]))
        (le_natDegree_of_ne_zero (hcoeff_top ▸ (assocCrrLead_pos k hlam (m + 2)).ne'))
    rw [assocCrrPoly_succ_succ]
    change (A - B).natDegree = m + 2 ∧ (A - B).leadingCoeff = assocCrrLead k lam (m + 2)
    exact ⟨hsub_deg, by rw [leadingCoeff, hsub_deg, hcoeff_top]⟩

/-- Exact natural degree of `assocCrrPoly k lam eta n` for `0 < lam`. -/
theorem natDegree_assocCrrPoly (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    (assocCrrPoly k lam eta n).natDegree = n :=
  (natDegree_and_leadingCoeff_assocCrrPoly k hlam eta n).1

/-- Exact degree of `assocCrrPoly k lam eta n` for `0 < lam`. -/
theorem degree_assocCrrPoly (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    (assocCrrPoly k lam eta n).degree = n := by
  have hne : assocCrrPoly k lam eta n ≠ 0 := leadingCoeff_ne_zero.mp
    ((natDegree_and_leadingCoeff_assocCrrPoly k hlam eta n).2 ▸ (assocCrrLead_pos k hlam n).ne')
  rw [degree_eq_natDegree hne, natDegree_assocCrrPoly k hlam eta n]

/-- Strict positivity of the leading coefficient of `assocCrrPoly k lam eta n` for `0 < lam`. -/
theorem leadingCoeff_assocCrrPoly_pos (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    0 < (assocCrrPoly k lam eta n).leadingCoeff := by
  rw [(natDegree_and_leadingCoeff_assocCrrPoly k hlam eta n).2]; exact assocCrrLead_pos k hlam n

/-- Nonvanishing of `assocCrrPoly k lam eta n` for `0 < lam`. -/
theorem assocCrrPoly_ne_zero (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    assocCrrPoly k lam eta n ≠ 0 :=
  leadingCoeff_ne_zero.mp (leadingCoeff_assocCrrPoly_pos k hlam eta n).ne'

/-- Exact natural degree of `crrPoly lam eta n` for `0 < lam`. -/
theorem natDegree_crrPoly {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    (crrPoly lam eta n).natDegree = n := natDegree_assocCrrPoly 0 hlam eta n

/-- Exact degree of `crrPoly lam eta n` for `0 < lam`. -/
theorem degree_crrPoly {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    (crrPoly lam eta n).degree = n := degree_assocCrrPoly 0 hlam eta n

/-- Strict positivity of the leading coefficient of `crrPoly lam eta n` for `0 < lam`. -/
theorem leadingCoeff_crrPoly_pos {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    0 < (crrPoly lam eta n).leadingCoeff := leadingCoeff_assocCrrPoly_pos 0 hlam eta n

/-- Nonvanishing of `crrPoly lam eta n` for `0 < lam`. -/
theorem crrPoly_ne_zero {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    crrPoly lam eta n ≠ 0 := assocCrrPoly_ne_zero 0 hlam eta n

/-- Closed-form Pochhammer expression for the leading coefficient of `crrPoly lam eta n`:
$\frac{(2\lambda)_n}{2^n (\lambda)_n}$. -/
theorem leadingCoeff_crrPoly {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    (crrPoly lam eta n).leadingCoeff =
      (ascPochhammer ℝ n).eval (2 * lam) / ((2 : ℝ) ^ n * (ascPochhammer ℝ n).eval lam) := by
  rw [crrPoly_def, (natDegree_and_leadingCoeff_assocCrrPoly 0 hlam eta n).2,
    assocCrrLead_zero_eq hlam n]

/-- Monicity of `monicCrrPoly lam eta n` for `0 < lam`. -/
theorem monic_monicCrrPoly {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    (monicCrrPoly lam eta n).Monic := by
  rw [monicCrrPoly_def, Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_crrPoly hlam eta n]
  have hp1 : (ascPochhammer ℝ n).eval lam ≠ 0 := (ascPochhammer_pos n lam hlam).ne'
  have hp2 : (ascPochhammer ℝ n).eval (2 * lam) ≠ 0 :=
    (ascPochhammer_pos n (2 * lam) (by positivity)).ne'
  field_simp

/-- Exact natural degree of `monicCrrPoly lam eta n` for `0 < lam`. -/
theorem natDegree_monicCrrPoly {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    (monicCrrPoly lam eta n).natDegree = n := by
  have hp1 : (ascPochhammer ℝ n).eval lam ≠ 0 := (ascPochhammer_pos n lam hlam).ne'
  have hp2 : (ascPochhammer ℝ n).eval (2 * lam) ≠ 0 :=
    (ascPochhammer_pos n (2 * lam) (by positivity)).ne'
  have hc :
      (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval lam / (ascPochhammer ℝ n).eval (2 * lam) ≠ 0 := by
    positivity
  rw [monicCrrPoly_def, natDegree_mul (C_ne_zero.mpr hc) (crrPoly_ne_zero hlam eta n),
    natDegree_C, zero_add, natDegree_crrPoly hlam eta n]

end PolynomialDefinitions

/-! ### 3. Gauss Hypergeometric Bridge and Parity Symmetry -/

section HypergeometricAndSymmetry

private def hyperCoeff (b c : ℂ) (r k : ℕ) : ℂ :=
  ((r.choose k : ℂ) * (ascPochhammer ℂ k).eval b / (ascPochhammer ℂ k).eval c) *
    (2 * Complex.I) ^ k

private def hyperPoly (b c : ℂ) (n : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (hyperCoeff b c n k) * (X - C Complex.I) ^ (n - k)

private lemma eval_hyperPoly_eq_ordinaryHypergeometric (b c : ℂ) (n : ℕ) {x : ℂ}
    (hx : x ≠ Complex.I) :
    (hyperPoly b c n).eval x =
      (x - Complex.I) ^ n *
        ordinaryHypergeometric (-n : ℂ) b c (-2 * Complex.I / (x - Complex.I)) := by
  rw [show (-n : ℂ) = -(n : ℂ) from rfl,
    Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose,
    hyperPoly, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hne : x - Complex.I ≠ 0 := sub_ne_zero.mpr hx
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, hyperCoeff]
  have hpow : (-2 * Complex.I / (x - Complex.I)) ^ k * (x - Complex.I) ^ n =
      (-1 : ℂ) ^ k * (2 * Complex.I) ^ k * (x - Complex.I) ^ (n - k) := by
    rw [show (-2 * Complex.I / (x - Complex.I) : ℂ) =
        (-1 : ℂ) * (2 * Complex.I) / (x - Complex.I) by ring,
      div_pow, mul_pow, mul_div_assoc, pow_sub₀ _ hne hkn]
    ring
  have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
  calc
    (n.choose k : ℂ) * (ascPochhammer ℂ k).eval b / (ascPochhammer ℂ k).eval c *
        (2 * Complex.I) ^ k * (x - Complex.I) ^ (n - k)
      = (n.choose k : ℂ) * (ascPochhammer ℂ k).eval b / (ascPochhammer ℂ k).eval c *
          ((-1 : ℂ) ^ k * (2 * Complex.I) ^ k * (x - Complex.I) ^ (n - k)) * (-1 : ℂ) ^ k := by
            linear_combination
              ((n.choose k : ℂ) * (ascPochhammer ℂ k).eval b / (ascPochhammer ℂ k).eval c *
                (2 * Complex.I) ^ k * (x - Complex.I) ^ (n - k)) * hsq.symm
    _ = (x - Complex.I) ^ n * ((-1 : ℂ) ^ k * (n.choose k : ℂ) *
          ((ascPochhammer ℂ k).eval b / (ascPochhammer ℂ k).eval c) *
          (-2 * Complex.I / (x - Complex.I)) ^ k) := by rw [← hpow]; ring

private lemma ascPochhammer_two_mul_real_ne_zero {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    (ascPochhammer ℂ k).eval (2 * (lam : ℂ)) ≠ 0 := by
  have h : (ascPochhammer ℂ k).eval (2 * (lam : ℂ)) =
      (((ascPochhammer ℝ k).eval (2 * lam) : ℝ) : ℂ) := by
    induction k with
    | zero => simp
    | succ m ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; ring
  rw [h]; exact Complex.ofReal_ne_zero.mpr (ascPochhammer_pos k (2 * lam) (by positivity)).ne'

private lemma add_one_mul_choose_eq_sub_mul (p j : ℕ) :
    (p + 1) * p.choose j = (p + 1 - j) * (p + 1).choose j := by
  by_cases hjp : j ≤ p
  · have hs : p - j + 1 = p + 1 - j := by omega
    rw [← Nat.choose_symm hjp, Nat.add_one_mul_choose_eq p (p - j), hs,
      ← Nat.choose_symm (by omega : p + 1 - j ≤ p + 1), show p + 1 - (p + 1 - j) = j by omega,
      mul_comm]
  · by_cases hEq : j = p + 1
    · subst hEq; simp
    · simp [Nat.choose_eq_zero_of_lt (by omega : p < j),
        Nat.choose_eq_zero_of_lt (by omega : p + 1 < j)]

private lemma hyperCoeff_step {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (p j : ℕ) :
    (2 * (lam : ℂ) + ((p + 1 : ℕ) : ℂ)) *
        hyperCoeff ((lam : ℂ) + Complex.I * eta) (2 * lam) (p + 2) (j + 1) =
      (2 * ((lam : ℂ) + ((p + 1 : ℕ) : ℂ))) *
          hyperCoeff ((lam : ℂ) + Complex.I * eta) (2 * lam) (p + 1) (j + 1) +
        (2 * Complex.I * (((lam : ℂ) + Complex.I * eta) + ((p + 1 : ℕ) : ℂ))) *
          hyperCoeff ((lam : ℂ) + Complex.I * eta) (2 * lam) (p + 1) j -
        ((p + 1 : ℕ) : ℂ) *
          hyperCoeff ((lam : ℂ) + Complex.I * eta) (2 * lam) p (j + 1) -
        (2 * Complex.I * ((p + 1 : ℕ) : ℂ)) *
          hyperCoeff ((lam : ℂ) + Complex.I * eta) (2 * lam) p j := by
  set b : ℂ := (lam : ℂ) + Complex.I * eta
  set c : ℂ := 2 * lam
  by_cases hjp1 : j ≤ p + 1
  · have hc1 : ((p + 2).choose (j + 1) : ℂ) =
        ((p + 1).choose (j + 1) : ℂ) + ((p + 1).choose j : ℂ) := by
      push_cast [Nat.choose_succ_succ (p + 1) j]; ring
    have hc2 : ((p + 1).choose (j + 1) : ℂ) = (p.choose (j + 1) : ℂ) + (p.choose j : ℂ) := by
      push_cast [Nat.choose_succ_succ p j]; ring
    have hc3 : ((p : ℂ) + 1) * (p.choose j : ℂ) =
        ((p : ℂ) + 1 - j) * ((p + 1).choose j : ℂ) := by
      have h := congrArg (Nat.cast : ℕ → ℂ) (add_one_mul_choose_eq_sub_mul p j)
      push_cast [Nat.cast_sub hjp1] at h; exact h
    have hcj : (ascPochhammer ℂ j).eval c ≠ 0 := ascPochhammer_two_mul_real_ne_zero hlam j
    have hcj1 : c + (j : ℂ) ≠ 0 := by
      simp only [c]; exact_mod_cast (by positivity : 0 < 2 * lam + (j : ℝ)).ne'
    simp only [hyperCoeff, ascPochhammer_succ_eval, pow_succ]
    push_cast; rw [← sub_eq_zero]; field_simp [hcj, hcj1]
    linear_combination
      (2 * Complex.I) ^ (j + 1) * (ascPochhammer ℂ j).eval b * (b + j) *
          (2 * (lam : ℂ) + p + 1) * hc1 -
        (2 * Complex.I) ^ (j + 1) * (ascPochhammer ℂ j).eval b * (b + j) * (p + 1) * hc2 +
        (2 * Complex.I) ^ (j + 1) * (ascPochhammer ℂ j).eval b * ((c + j) - (b + j)) * hc3
  · simp [hyperCoeff, Nat.choose_eq_zero_of_lt (by omega : p + 2 < j + 1),
      Nat.choose_eq_zero_of_lt (by omega : p + 1 < j + 1),
      Nat.choose_eq_zero_of_lt (by omega : p + 1 < j),
      Nat.choose_eq_zero_of_lt (by omega : p < j + 1),
      Nat.choose_eq_zero_of_lt (by omega : p < j)]

private lemma sum_hyper_pad_top (U : ℂ[X]) (f : ℕ → ℂ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), C (f k) * U ^ (m + 1 - k) =
      ∑ k ∈ Finset.range (m + 2), C (if k = m + 1 then 0 else f k) * U ^ (m + 1 - k) := by
  rw [Finset.sum_range_succ _ (m + 1)]; simp only [↓reduceIte, C_0, zero_mul, add_zero]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [ite_eq_right fun h ↦ absurd h (Finset.mem_range.mp hk).ne]

private lemma sum_hyper_pad_two (U : ℂ[X]) (f : ℕ → ℂ) (p : ℕ) :
    ∑ k ∈ Finset.range (p + 1), C (f k) * U ^ (p + 2 - k) =
      ∑ k ∈ Finset.range (p + 3),
        C (if k = p + 2 then 0 else if k = p + 1 then 0 else f k) * U ^ (p + 2 - k) := by
  rw [Finset.sum_range_succ _ (p + 2), Finset.sum_range_succ _ (p + 1)]
  simp only [↓reduceIte, C_0, zero_mul, add_zero, show p + 1 ≠ p + 2 by omega]
  exact Finset.sum_congr rfl fun k hk ↦ by
    have hlt : k < p + 1 := Finset.mem_range.mp hk
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma sum_hyper_shift (U : ℂ[X]) (f : ℕ → ℂ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), C (f k) * U ^ (m - k) =
      ∑ k ∈ Finset.range (m + 2),
        C (match k with | 0 => 0 | j + 1 => f j) * U ^ (m + 1 - k) := by
  rw [Finset.sum_range_succ' _ (m + 1)]; simp only [C_0, zero_mul, add_zero, Nat.succ_sub_succ]

private lemma hyperPoly_recurrence {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (p : ℕ) :
    C (2 * (lam : ℂ) + ((p + 1 : ℕ) : ℂ)) *
        hyperPoly ((lam : ℂ) + Complex.I * eta) (2 * lam) (p + 2) =
      (C (2 * ((lam : ℂ) + ((p + 1 : ℕ) : ℂ))) * X - C (2 * (eta : ℂ))) *
          hyperPoly ((lam : ℂ) + Complex.I * eta) (2 * lam) (p + 1) -
        C ((p + 1 : ℕ) : ℂ) * (X ^ 2 + 1) *
          hyperPoly ((lam : ℂ) + Complex.I * eta) (2 * lam) p := by
  set b : ℂ := (lam : ℂ) + Complex.I * eta
  set c : ℂ := 2 * lam
  let U : ℂ[X] := X - C Complex.I
  have hX : C (2 * ((lam : ℂ) + ((p + 1 : ℕ) : ℂ))) * X - C (2 * (eta : ℂ)) =
      C (2 * ((lam : ℂ) + ((p + 1 : ℕ) : ℂ))) * U +
        C (2 * Complex.I * (b + ((p + 1 : ℕ) : ℂ))) := by
    apply Polynomial.funext; intro z
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_add, U, b]
    linear_combination -2 * (eta : ℂ) * Complex.I_sq
  have hX2 : (X : ℂ[X]) ^ 2 + 1 = U ^ 2 + C (2 * Complex.I) * U := by
    apply Polynomial.funext; intro z
    simp only [eval_add, eval_pow, eval_X, eval_one, eval_mul, eval_C, eval_sub, U]
    linear_combination Complex.I_sq
  have hU2 : C ((p + 1 : ℕ) : ℂ) * (U ^ 2 + C (2 * Complex.I) * U) =
      C ((p + 1 : ℕ) : ℂ) * U ^ 2 + C ((p + 1 : ℕ) : ℂ) * (C (2 * Complex.I) * U) :=
    mul_add _ _ _
  change C (2 * (lam : ℂ) + ((p + 1 : ℕ) : ℂ)) *
      (∑ k ∈ Finset.range (p + 3), C (hyperCoeff b c (p + 2) k) * U ^ (p + 2 - k)) =
    (C (2 * ((lam : ℂ) + ((p + 1 : ℕ) : ℂ))) * X - C (2 * (eta : ℂ))) *
        (∑ k ∈ Finset.range (p + 2), C (hyperCoeff b c (p + 1) k) * U ^ (p + 1 - k)) -
      C ((p + 1 : ℕ) : ℂ) * (X ^ 2 + 1) *
        (∑ k ∈ Finset.range (p + 1), C (hyperCoeff b c p k) * U ^ (p - k))
  rw [hX, hX2, hU2, add_mul, add_mul]; simp only [Finset.mul_sum]
  have hT1 : (∑ k ∈ Finset.range (p + 2),
      C (2 * ((lam : ℂ) + ((p + 1 : ℕ) : ℂ))) * U *
        (C (hyperCoeff b c (p + 1) k) * U ^ (p + 1 - k))) =
      ∑ k ∈ Finset.range (p + 3),
        C (if k = p + 2 then 0 else
          2 * ((lam : ℂ) + ((p + 1 : ℕ) : ℂ)) * hyperCoeff b c (p + 1) k) * U ^ (p + 2 - k) := by
    rw [← sum_hyper_pad_top U _ (p + 1)]
    exact Finset.sum_congr rfl fun k hk ↦ by
      have hkp : k ≤ p + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      apply Polynomial.funext; intro z; rw [show p + 2 - k = (p + 1 - k) + 1 by omega]; simp; ring
  have hT2 : (∑ k ∈ Finset.range (p + 2),
      C (2 * Complex.I * (b + ((p + 1 : ℕ) : ℂ))) *
        (C (hyperCoeff b c (p + 1) k) * U ^ (p + 1 - k))) =
      ∑ k ∈ Finset.range (p + 3),
        C (match k with
          | 0 => 0
          | j + 1 => 2 * Complex.I * (b + ((p + 1 : ℕ) : ℂ)) * hyperCoeff b c (p + 1) j) *
          U ^ (p + 2 - k) := by
    rw [← sum_hyper_shift U _ (p + 1)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← C_mul]
  have hT3 : (∑ k ∈ Finset.range (p + 1),
      C ((p + 1 : ℕ) : ℂ) * U ^ 2 * (C (hyperCoeff b c p k) * U ^ (p - k))) =
      ∑ k ∈ Finset.range (p + 3),
        C (if k = p + 2 then 0 else if k = p + 1 then 0 else
          ((p + 1 : ℕ) : ℂ) * hyperCoeff b c p k) * U ^ (p + 2 - k) := by
    rw [← sum_hyper_pad_two U _ p]
    exact Finset.sum_congr rfl fun k hk ↦ by
      have hkp : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      apply Polynomial.funext; intro z; rw [show p + 2 - k = (p - k) + 2 by omega]; simp; ring
  have hT4 : (∑ k ∈ Finset.range (p + 1),
      C ((p + 1 : ℕ) : ℂ) * (C (2 * Complex.I) * U) *
        (C (hyperCoeff b c p k) * U ^ (p - k))) =
      ∑ k ∈ Finset.range (p + 3),
        C (match k with
          | 0 => 0
          | j + 1 => if j = p + 1 then 0 else
              2 * Complex.I * ((p + 1 : ℕ) : ℂ) * hyperCoeff b c p j) * U ^ (p + 2 - k) := by
    have h1 : (∑ k ∈ Finset.range (p + 1),
        C ((p + 1 : ℕ) : ℂ) * (C (2 * Complex.I) * U) * (C (hyperCoeff b c p k) * U ^ (p - k))) =
        ∑ k ∈ Finset.range (p + 2),
          C (if k = p + 1 then 0 else
            2 * Complex.I * ((p + 1 : ℕ) : ℂ) * hyperCoeff b c p k) * U ^ (p + 1 - k) := by
      rw [← sum_hyper_pad_top U _ p]
      exact Finset.sum_congr rfl fun k hk ↦ by
        have hkp : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        apply Polynomial.funext; intro z; rw [show p + 1 - k = (p - k) + 1 by omega]; simp; ring
    rw [h1, sum_hyper_shift U _ (p + 1)]
  rw [hT1, hT2, hT3, hT4]
  simp only [sub_eq_add_neg, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkp2 : k ≤ p + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← mul_assoc, ← C_mul]
  simp only [← neg_mul, ← C_neg, ← add_mul, ← C_add]
  congr 2
  rcases k with _ | j
  · simp [hyperCoeff]; ring
  · have hjp1 : j ≤ p + 1 := Nat.succ_le_succ_iff.mp hkp2
    have hstep :
        (2 * (lam : ℂ) + ((p + 1 : ℕ) : ℂ)) * hyperCoeff b c (p + 2) (j + 1) =
          2 * ((lam : ℂ) + ((p + 1 : ℕ) : ℂ)) * hyperCoeff b c (p + 1) (j + 1) +
            2 * Complex.I * (b + ((p + 1 : ℕ) : ℂ)) * hyperCoeff b c (p + 1) j -
          ((p + 1 : ℕ) : ℂ) * hyperCoeff b c p (j + 1) -
          2 * Complex.I * ((p + 1 : ℕ) : ℂ) * hyperCoeff b c p j :=
      hyperCoeff_step hlam eta p j
    dsimp only
    rcases eq_or_lt_of_le hjp1 with rfl | hjp
    · have hz1 : hyperCoeff b c (p + 1) (p + 2) = 0 := by simp [hyperCoeff]
      have hz2 : hyperCoeff b c p (p + 2) = 0 := by
        simp [hyperCoeff, Nat.choose_eq_zero_of_lt (by omega : p < p + 2)]
      have hz3 : hyperCoeff b c p (p + 1) = 0 := by simp [hyperCoeff]
      rw [hz1, hz2, hz3] at hstep ⊢
      simp only [↓reduceIte, show p + 1 + 1 = p + 2 by omega]
      linear_combination hstep
    · have hj_ne1 : j + 1 ≠ p + 2 := by omega
      have hj_ne2 : j ≠ p + 1 := by omega
      rw [ite_eq_right (fun h ↦ absurd h hj_ne1), ite_eq_right (fun h ↦ absurd h hj_ne1),
        ite_eq_right (fun h ↦ absurd h hj_ne2)]
      by_cases hj_eq : j + 1 = p + 1
      · have hz : hyperCoeff b c p (j + 1) = 0 := by
          rw [hj_eq]; simp [hyperCoeff]
        rw [hz, hj_eq] at hstep ⊢
        rw [ite_eq_left rfl]
        linear_combination hstep
      · rw [ite_eq_right (fun h ↦ absurd h hj_eq)]
        linear_combination hstep

private lemma map_monicCrrPoly_eq_hyperPoly {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    (monicCrrPoly lam eta n).map (algebraMap ℝ ℂ) =
      hyperPoly ((lam : ℂ) + Complex.I * eta) (2 * lam) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [monicCrrPoly, hyperPoly, hyperCoeff]
  | one =>
    apply Polynomial.funext; intro z
    have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    have h2 : (2 : ℝ) * lam ≠ 0 := by positivity
    simp [monicCrrPoly, hyperPoly, hyperCoeff, div_self h2, Finset.sum_range_succ]
    field_simp; linear_combination -(eta : ℂ) * Complex.I_sq
  | more p ih0 ih1 =>
    have hrec_real :
        C (2 * lam + ((p + 1 : ℕ) : ℝ)) * monicCrrPoly lam eta (p + 2) =
          (C (2 * (lam + ((p + 1 : ℕ) : ℝ))) * X - C (2 * eta)) *
              monicCrrPoly lam eta (p + 1) -
            C ((p + 1 : ℕ) : ℝ) * (X ^ 2 + 1) * monicCrrPoly lam eta p := by
      apply Polynomial.funext; intro z
      simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C, eval_one,
        monicCrrPoly_def, crrPoly_succ_succ, crrCoeffC_succ, crrCoeffD_succ]
      have hp1 : (ascPochhammer ℝ p).eval lam ≠ 0 := (ascPochhammer_pos p lam hlam).ne'
      have hp2 : (ascPochhammer ℝ p).eval (2 * lam) ≠ 0 :=
        (ascPochhammer_pos p (2 * lam) (by positivity)).ne'
      have hlam_p : lam + p ≠ 0 := by positivity
      have hlam_p1 : lam + p + 1 ≠ 0 := by positivity
      have h2lam_p : 2 * lam + p ≠ 0 := by positivity
      have h2lam_p1 : 2 * lam + p + 1 ≠ 0 := by positivity
      rw [ascPochhammer_succ_eval (p + 1) lam, ascPochhammer_succ_eval p lam,
        ascPochhammer_succ_eval (p + 1) (2 * lam), ascPochhammer_succ_eval p (2 * lam)]
      push_cast; rw [pow_succ _ (p + 1), pow_succ _ p]; field_simp; ring
    have hmap := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hrec_real
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      map_C, map_X, Polynomial.map_one, Complex.coe_algebraMap, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast, ih1, ih0] at hmap
    have hC_ne : C (2 * (lam : ℂ) + ((p + 1 : ℕ) : ℂ)) ≠ 0 := by
      rw [Ne, C_eq_zero]; exact_mod_cast (by positivity : 0 < 2 * lam + ((p + 1 : ℕ) : ℝ)).ne'
    exact mul_left_cancel₀ hC_ne (hmap.trans (hyperPoly_recurrence hlam eta p).symm)

/-- Gauss hypergeometric evaluation of the monic CRR polynomial for $x \neq i$:
$\widehat{\mathcal{P}}_n(\lambda + i\eta; x) =
(x - i)^n \, {}_2F_1\!\left(-n, \lambda + i\eta; 2\lambda; \frac{-2i}{x - i}\right)$. -/
theorem monicCrrPoly_eval_eq_ordinaryHypergeometric {lam : ℝ} (hlam : 0 < lam) (eta : ℝ)
    (n : ℕ) {x : ℂ} (hx : x ≠ Complex.I) :
    ((monicCrrPoly lam eta n).map (algebraMap ℝ ℂ)).eval x =
      (x - Complex.I) ^ n *
        ordinaryHypergeometric (-n : ℂ) (lam + Complex.I * eta) (2 * lam)
          (-2 * Complex.I / (x - Complex.I)) := by
  rw [map_monicCrrPoly_eq_hyperPoly hlam eta n]
  exact eval_hyperPoly_eq_ordinaryHypergeometric ((lam : ℂ) + Complex.I * eta) (2 * lam) n hx

/-- Parity reflection of `assocCrrPoly` under $\eta \mapsto -\eta$:
$\mathcal{P}_n^{(k)}(\lambda - i\eta; x) = (-1)^n \mathcal{P}_n^{(k)}(\lambda + i\eta; -x)$. -/
theorem assocCrrPoly_neg_eta (k : ℕ) (lam eta : ℝ) (n : ℕ) :
    assocCrrPoly k lam (-eta) n = (-1 : ℝ) ^ n • (assocCrrPoly k lam eta n).comp (-X) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => apply Polynomial.funext; intro z; simp; ring
  | more m ih0 ih1 =>
    apply Polynomial.funext; intro z
    rw [assocCrrPoly_succ_succ, assocCrrPoly_succ_succ, ih1, ih0]
    simp only [eval_sub, eval_mul, eval_X, eval_C, eval_add, eval_pow, eval_one, eval_smul,
      eval_comp, eval_neg, crrCoeffC_neg_eta, smul_eq_mul, neg_sq]
    ring

/-- Pointwise parity symmetry of `crrPoly` under $\eta \mapsto -\eta$:
$\mathcal{P}_n(\lambda - i\eta; -x) = (-1)^n \mathcal{P}_n(\lambda + i\eta; x)$. -/
theorem eval_crrPoly_neg_eta (lam eta : ℝ) (n : ℕ) (x : ℝ) :
    (crrPoly lam (-eta) n).eval (-x) = (-1 : ℝ) ^ n * (crrPoly lam eta n).eval x := by
  rw [crrPoly_def, assocCrrPoly_neg_eta, eval_smul, eval_comp, eval_neg, eval_X, neg_neg,
    smul_eq_mul, ← crrPoly_def]

end HypergeometricAndSymmetry

/-! ### 4. Generalized Eigenvalue Problem -/

section GeneralizedEigenvalue

/-- Hermitian tridiagonal matrix $\mathbf{A}_n^{(b)}$ with diagonal entries $c_j^{(b)}$,
superdiagonal entries $i\sqrt{d_{j+1}^{(\lambda)}}$, and subdiagonal entries
$-i\sqrt{d_{j+1}^{(\lambda)}}$ (for 1-based $j$). -/
def crrMatrixA (lam eta : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if i.val = j.val then (crrCoeffC lam eta (i.val + 1) : ℂ)
    else if i.val + 1 = j.val then Complex.I * (Real.sqrt (crrCoeffD lam (i.val + 1)) : ℂ)
    else if j.val + 1 = i.val then -Complex.I * (Real.sqrt (crrCoeffD lam (j.val + 1)) : ℂ)
    else 0

/-- Real symmetric tridiagonal matrix $\mathbf{B}_n^{(b)}$ with unit diagonal and off-diagonal
entries $\sqrt{d_{j+1}^{(\lambda)}}$. -/
def crrMatrixB (lam : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if i.val = j.val then 1
    else if i.val + 1 = j.val then (Real.sqrt (crrCoeffD lam (i.val + 1)) : ℂ)
    else if j.val + 1 = i.val then (Real.sqrt (crrCoeffD lam (j.val + 1)) : ℂ)
    else 0

private def tridiagEntry (d : ℕ → ℝ) (u : ℕ → ℂ) (i j : ℕ) : ℂ :=
  if i = j then (d i : ℂ) else if i + 1 = j then u i
  else if j + 1 = i then star (u j) else 0

private lemma tridiagEntry_conj (d : ℕ → ℝ) (u : ℕ → ℂ) (i j : ℕ) :
    star (tridiagEntry d u j i) = tridiagEntry d u i j := by
  by_cases h1 : i = j
  · subst h1; simp [tridiagEntry]
  · by_cases h2 : i + 1 = j
    · subst h2; simp [tridiagEntry, show i + 1 + 1 ≠ i by omega]
    · by_cases h3 : j + 1 = i
      · subst h3; simp [tridiagEntry, show j + 1 + 1 ≠ j by omega]
      · simp [tridiagEntry, h1, Ne.symm h1, h2, h3]

/-- `crrMatrixA lam eta n` is Hermitian for all $\lambda, \eta \in \mathbb{R}$ and
$n \in \mathbb{N}$. -/
theorem isHermitian_crrMatrixA (lam eta : ℝ) (n : ℕ) : (crrMatrixA lam eta n).IsHermitian := by
  ext i j
  simpa [crrMatrixA, tridiagEntry, neg_mul] using tridiagEntry_conj
    (fun m ↦ crrCoeffC lam eta (m + 1))
    (fun m ↦ Complex.I * (Real.sqrt (crrCoeffD lam (m + 1)) : ℂ)) i.val j.val

/-- `crrMatrixB lam n` is Hermitian for all $\lambda \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem isHermitian_crrMatrixB (lam : ℝ) (n : ℕ) : (crrMatrixB lam n).IsHermitian := by
  ext i j
  simpa [crrMatrixB, tridiagEntry] using tridiagEntry_conj
    (fun _ ↦ 1) (fun m ↦ (Real.sqrt (crrCoeffD lam (m + 1)) : ℂ)) i.val j.val

private lemma smul_crrMatrixB_sub_crrMatrixA_apply (lam eta : ℝ) (n : ℕ) (x : ℂ) (i j : Fin n) :
    (x • crrMatrixB lam n - crrMatrixA lam eta n) i j =
      if i.val = j.val then x - (crrCoeffC lam eta (i.val + 1) : ℂ)
      else if i.val + 1 = j.val then
        (x - Complex.I) * (Real.sqrt (crrCoeffD lam (i.val + 1)) : ℂ)
      else if j.val + 1 = i.val then
        (x + Complex.I) * (Real.sqrt (crrCoeffD lam (j.val + 1)) : ℂ)
      else 0 := by
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, crrMatrixB, crrMatrixA,
    Matrix.of_apply]
  split_ifs <;> ring

private lemma smul_crrMatrixB_sub_crrMatrixA_super (lam eta : ℝ) (n : ℕ) (x : ℂ)
    {i j : Fin n} (h : i.val + 1 = j.val) :
    (x • crrMatrixB lam n - crrMatrixA lam eta n) i j =
      (x - Complex.I) * (Real.sqrt (crrCoeffD lam (i.val + 1)) : ℂ) := by
  rw [smul_crrMatrixB_sub_crrMatrixA_apply, ite_eq_right (by omega), ite_eq_left h]

private lemma smul_crrMatrixB_sub_crrMatrixA_sub (lam eta : ℝ) (n : ℕ) (x : ℂ)
    {i j : Fin n} (h : j.val + 1 = i.val) :
    (x • crrMatrixB lam n - crrMatrixA lam eta n) i j =
      (x + Complex.I) * (Real.sqrt (crrCoeffD lam (j.val + 1)) : ℂ) := by
  rw [smul_crrMatrixB_sub_crrMatrixA_apply, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left h]

private lemma smul_crrMatrixB_sub_crrMatrixA_zero (lam eta : ℝ) (n : ℕ) (x : ℂ)
    {i j : Fin n} (h1 : i.val ≠ j.val) (h2 : i.val + 1 ≠ j.val) (h3 : j.val + 1 ≠ i.val) :
    (x • crrMatrixB lam n - crrMatrixA lam eta n) i j = 0 := by
  rw [smul_crrMatrixB_sub_crrMatrixA_apply, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

private lemma smul_crrMatrixB_sub_crrMatrixA_castSucc (lam eta : ℝ) (n : ℕ) (x : ℂ)
    (i j : Fin n) :
    (x • crrMatrixB lam (n + 1) - crrMatrixA lam eta (n + 1)) i.castSucc j.castSucc =
      (x • crrMatrixB lam n - crrMatrixA lam eta n) i j := by
  simp only [smul_crrMatrixB_sub_crrMatrixA_apply, Fin.val_castSucc]

private lemma succAbove_castSucc_last_last (n : ℕ) :
    (Fin.last n).castSucc.succAbove (Fin.last n) = Fin.last (n + 1) := by
  ext; simp [Fin.succAbove]

private lemma succAbove_castSucc_last_castSucc (n : ℕ) (i : Fin n) :
    (Fin.last n).castSucc.succAbove i.castSucc = i.castSucc.castSucc := by
  ext
  have hi : i.castSucc.castSucc < (Fin.last n).castSucc :=
    Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last i)
  rw [Fin.succAbove]; split_ifs; rfl

/-- Generalized characteristic polynomial identity:
$\det(x \mathbf{B}_n^{(b)} - \mathbf{A}_n^{(b)}) = \mathcal{P}_n(b; x)$ for $\lambda > 0$. -/
theorem det_smul_crrMatrixB_sub_crrMatrixA {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ)
    (x : ℂ) :
    (x • crrMatrixB lam n - crrMatrixA lam eta n).det =
      ((crrPoly lam eta n).map (algebraMap ℝ ℂ)).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [Matrix.det_fin_one, smul_crrMatrixB_sub_crrMatrixA_apply]; simp
  | more m ih0 ih1 =>
    let M := x • crrMatrixB lam (m + 2) - crrMatrixA lam eta (m + 2)
    change M.det = _
    rw [Matrix.det_succ_row M (Fin.last (m + 1))]
    have hzero : ∀ j : Fin (m + 2),
        j ≠ Fin.last (m + 1) → j ≠ (Fin.last m).castSucc →
        (-1 : ℂ) ^ ((Fin.last (m + 1) : ℕ) + (j : ℕ)) * M (Fin.last (m + 1)) j *
          (M.submatrix (Fin.last (m + 1)).succAbove j.succAbove).det = 0 := by
      intro j hj1 hj2
      have h1 : (Fin.last (m + 1)).val ≠ j.val := fun h ↦ hj1 (Fin.ext h.symm)
      have h2 : j.val ≠ m := fun h ↦ hj2 (Fin.ext h)
      have hlt : j.val < m + 2 := j.isLt
      have hM0 : M (Fin.last (m + 1)) j = 0 :=
        smul_crrMatrixB_sub_crrMatrixA_zero lam eta (m + 2) x h1
          (by simp [Fin.val_last]; omega) (by simp [Fin.val_last]; omega)
      simp [hM0]
    have hne_last : Fin.last (m + 1) ≠ (Fin.last m).castSucc :=
      fun h ↦ by have h' := congrArg Fin.val h; simp at h'
    rw [Finset.sum_eq_add (Fin.last (m + 1)) (Fin.last m).castSucc hne_last
      (fun j _ hj ↦ hzero j hj.1 hj.2) (fun h ↦ absurd (Finset.mem_univ _) h)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hterm1 :
        (-1 : ℂ) ^ ((Fin.last (m + 1) : ℕ) + (Fin.last (m + 1) : ℕ)) *
          M (Fin.last (m + 1)) (Fin.last (m + 1)) *
          (M.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove).det =
        (x - (crrCoeffC lam eta (m + 2) : ℂ)) *
          ((crrPoly lam eta (m + 1)).map (algebraMap ℝ ℂ)).eval x := by
      have hsign : (-1 : ℂ) ^ ((Fin.last (m + 1) : ℕ) + (Fin.last (m + 1) : ℕ)) = 1 := by
        simp only [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hment : M (Fin.last (m + 1)) (Fin.last (m + 1)) =
          x - (crrCoeffC lam eta (m + 2) : ℂ) := by
        dsimp only [M]; rw [smul_crrMatrixB_sub_crrMatrixA_apply]
        simp [show m + 1 + 1 = m + 2 by omega]
      have hsub : M.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove =
          x • crrMatrixB lam (m + 1) - crrMatrixA lam eta (m + 1) := by
        ext i j; simp only [M, Matrix.submatrix_apply, Fin.succAbove_last]
        exact smul_crrMatrixB_sub_crrMatrixA_castSucc lam eta (m + 1) x i j
      rw [hsign, one_mul, hment, hsub, ih1]
    have hterm2 :
        (-1 : ℂ) ^ ((Fin.last (m + 1) : ℕ) + ((Fin.last m).castSucc : ℕ)) *
          M (Fin.last (m + 1)) (Fin.last m).castSucc *
          (M.submatrix (Fin.last (m + 1)).succAbove (Fin.last m).castSucc.succAbove).det =
        -((crrCoeffD lam (m + 1) : ℂ) * (x ^ 2 + 1) *
          ((crrPoly lam eta m).map (algebraMap ℝ ℂ)).eval x) := by
      have hsign :
          (-1 : ℂ) ^ ((Fin.last (m + 1) : ℕ) + ((Fin.last m).castSucc : ℕ)) = -1 := by
        simp only [Fin.val_last, Fin.val_castSucc, show m + 1 + m = 2 * m + 1 by omega,
          pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      have hment : M (Fin.last (m + 1)) (Fin.last m).castSucc =
          (x + Complex.I) * (Real.sqrt (crrCoeffD lam (m + 1)) : ℂ) := by
        have h := smul_crrMatrixB_sub_crrMatrixA_sub lam eta (m + 2) x
          (by simp : (Fin.last m).castSucc.val + 1 = (Fin.last (m + 1)).val)
        simpa [M, Fin.val_castSucc] using h
      let N := M.submatrix (Fin.last (m + 1)).succAbove (Fin.last m).castSucc.succAbove
      have hN_det : N.det =
          (x - Complex.I) * (Real.sqrt (crrCoeffD lam (m + 1)) : ℂ) *
            ((crrPoly lam eta m).map (algebraMap ℝ ℂ)).eval x := by
        rw [Matrix.det_succ_column N (Fin.last m)]
        have hN_zero : ∀ i : Fin (m + 1), i ≠ Fin.last m →
            (-1 : ℂ) ^ ((i : ℕ) + (Fin.last m : ℕ)) * N i (Fin.last m) *
              (N.submatrix i.succAbove (Fin.last m).succAbove).det = 0 := by
          intro i hi
          have hi_val : i.val ≠ m := fun h ↦ hi (Fin.ext h)
          have hi_lt : i.val < m + 1 := i.isLt
          have hNi : N i (Fin.last m) = 0 := by
            simp only [N, M, Matrix.submatrix_apply, Fin.succAbove_last,
              succAbove_castSucc_last_last]
            exact smul_crrMatrixB_sub_crrMatrixA_zero lam eta (m + 2) x
              (by simp [Fin.val_castSucc]; omega) (by simp [Fin.val_castSucc]; omega)
              (by simp [Fin.val_castSucc]; omega)
          simp [hNi]
        rw [Finset.sum_eq_single (Fin.last m) (fun i _ hi ↦ hN_zero i hi)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        have hN_sign : (-1 : ℂ) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
          simp only [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
        have hN_ent : N (Fin.last m) (Fin.last m) =
            (x - Complex.I) * (Real.sqrt (crrCoeffD lam (m + 1)) : ℂ) := by
          simp only [N, M, Matrix.submatrix_apply, Fin.succAbove_last,
            succAbove_castSucc_last_last]
          have h := smul_crrMatrixB_sub_crrMatrixA_super lam eta (m + 2) x
            (by simp : (Fin.last m).castSucc.val + 1 = (Fin.last (m + 1)).val)
          simpa [Fin.val_castSucc] using h
        have hN_sub : N.submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
            x • crrMatrixB lam m - crrMatrixA lam eta m := by
          ext p q
          simp only [N, M, Matrix.submatrix_apply, Fin.succAbove_last,
            succAbove_castSucc_last_castSucc]
          rw [smul_crrMatrixB_sub_crrMatrixA_castSucc, smul_crrMatrixB_sub_crrMatrixA_castSucc]
        rw [hN_sign, one_mul, hN_ent, hN_sub, ih0]
      have hsqrt : (Real.sqrt (crrCoeffD lam (m + 1)) : ℂ) *
          (Real.sqrt (crrCoeffD lam (m + 1)) : ℂ) = (crrCoeffD lam (m + 1) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (crrCoeffD_pos hlam (by omega)).le]
      have hxI : (x + Complex.I) * (x - Complex.I) = x ^ 2 + 1 := by
        linear_combination -Complex.I_sq
      change (-1 : ℂ) ^ ((Fin.last (m + 1) : ℕ) + ((Fin.last m).castSucc : ℕ)) *
          M (Fin.last (m + 1)) (Fin.last m).castSucc * N.det = _
      rw [hsign, hment, hN_det]
      linear_combination
        -((x + Complex.I) * (x - Complex.I) * ((crrPoly lam eta m).map (algebraMap ℝ ℂ)).eval x) *
            hsqrt -
          ((crrCoeffD lam (m + 1) : ℂ) * ((crrPoly lam eta m).map (algebraMap ℝ ℂ)).eval x) * hxI
    rw [hterm1, hterm2, crrPoly_succ_succ]
    simp [← sub_eq_add_neg]

/-- Every real zero $x$ of $\mathcal{P}_n(b; x)$ ($n \ge 1$) is a generalized eigenvalue of
$\mathbf{A}_n^{(b)} \mathbf{u} = x \mathbf{B}_n^{(b)} \mathbf{u}$ with nonzero eigenvector
$\mathbf{u} \in \mathbb{C}^n$. -/
theorem exists_ne_zero_mulVec_eq_of_eval_crrPoly_eq_zero {lam : ℝ} (hlam : 0 < lam) (eta : ℝ)
    {n : ℕ} (_hn : 1 ≤ n) {x : ℝ} (hx : (crrPoly lam eta n).eval x = 0) :
    ∃ u : Fin n → ℂ, u ≠ 0 ∧ crrMatrixA lam eta n *ᵥ u = (x : ℂ) • (crrMatrixB lam n *ᵥ u) := by
  have hdet : ((x : ℂ) • crrMatrixB lam n - crrMatrixA lam eta n).det = 0 := by
    rw [det_smul_crrMatrixB_sub_crrMatrixA hlam eta n (x : ℂ), eval_map]
    have h := Polynomial.hom_eval₂ (crrPoly lam eta n) (RingHom.id ℝ) (algebraMap ℝ ℂ) x
    simpa [hx] using h.symm
  obtain ⟨u, hu_ne, hu_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨u, hu_ne, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] at hu_mul
  exact hu_mul.symm

/-- Full characterization of generalized eigenvalues of $\mathbf{A}_n^{(b)} \mathbf{u} =
x \mathbf{B}_n^{(b)} \mathbf{u}$ ($x \in \mathbb{C}$) as complex roots of
$\mathcal{P}_n(b; x)$ for $\lambda > 0$. -/
theorem exists_ne_zero_mulVec_eq_iff {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) (x : ℂ) :
    (∃ u : Fin n → ℂ, u ≠ 0 ∧ crrMatrixA lam eta n *ᵥ u = x • (crrMatrixB lam n *ᵥ u)) ↔
      ((crrPoly lam eta n).map (algebraMap ℝ ℂ)).eval x = 0 := by
  rw [← det_smul_crrMatrixB_sub_crrMatrixA hlam eta n x, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero, eq_comm]

end GeneralizedEigenvalue

/-! ### 5. Second-Order Differential Equation -/

section DifferentialEquation

private lemma ode_monomial_step (U : ℂ[X]) (α A B D : ℂ) (m : ℕ) :
    (U ^ 2 + C (2 * Complex.I) * U) *
        (C (α * (m : ℂ) * ((m - 1 : ℕ) : ℂ)) * U ^ (m - 2)) -
      (C A * U + C B) * (C (α * (m : ℂ)) * U ^ (m - 1)) +
      C D * (C α * U ^ m) =
    C (α * ((m : ℂ) * ((m : ℂ) - 1) - A * m + D)) * U ^ m +
      C (α * (2 * Complex.I * ((m : ℂ) * ((m : ℂ) - 1)) - B * m)) * U ^ (m - 1) := by
  rcases m with _ | _ | m'
  · simp; ring
  · simp; ring
  · have h2 : m' + 2 - 2 = m' := by omega
    have h1 : m' + 2 - 1 = m' + 1 := by omega
    rw [h2, h1, show m' + 2 = 2 + m' by omega, show m' + 1 = 1 + m' by omega,
      pow_add, pow_add, pow_one]
    apply Polynomial.funext; intro z
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C]; push_cast; ring

private lemma hyperPoly_ode {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    (X ^ 2 + 1) * derivative (derivative (hyperPoly ((lam : ℂ) + Complex.I * eta) (2 * lam) n)) -
      2 * (C ((n : ℂ) + lam - 1) * X - C (eta : ℂ)) *
        derivative (hyperPoly ((lam : ℂ) + Complex.I * eta) (2 * lam) n) +
      C ((n : ℂ) * ((n : ℂ) + 2 * lam - 1)) *
        hyperPoly ((lam : ℂ) + Complex.I * eta) (2 * lam) n = 0 := by
  set b : ℂ := (lam : ℂ) + Complex.I * eta
  set c : ℂ := 2 * lam
  let U : ℂ[X] := X - C Complex.I
  have hU_deriv : derivative U = 1 := by simp [U]
  have hX2 : (X : ℂ[X]) ^ 2 + 1 = U ^ 2 + C (2 * Complex.I) * U := by
    apply Polynomial.funext; intro z
    simp only [eval_add, eval_pow, eval_X, eval_one, eval_mul, eval_C, eval_sub, U]
    linear_combination Complex.I_sq
  have hB : 2 * (C ((n : ℂ) + lam - 1) * X - C (eta : ℂ)) =
      C (2 * ((n : ℂ) + lam - 1)) * U + C (2 * Complex.I * ((n : ℂ) + b - 1)) := by
    apply Polynomial.funext; intro z
    simp only [eval_mul, eval_ofNat, eval_sub, eval_C, eval_X, eval_add, U, b]
    linear_combination -2 * (eta : ℂ) * Complex.I_sq
  have hderiv1 : derivative (hyperPoly b c n) =
      ∑ k ∈ Finset.range (n + 1),
        C (hyperCoeff b c n k * ((n - k : ℕ) : ℂ)) * U ^ (n - k - 1) := by
    simp only [hyperPoly, derivative_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [derivative_C_mul, derivative_pow, hU_deriv, mul_one, ← mul_assoc, ← C_mul]
  have hderiv2 : derivative (derivative (hyperPoly b c n)) =
      ∑ k ∈ Finset.range (n + 1),
        C (hyperCoeff b c n k * ((n - k : ℕ) : ℂ) * ((n - k - 1 : ℕ) : ℂ)) *
          U ^ (n - k - 2) := by
    rw [hderiv1, derivative_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [derivative_C_mul, derivative_pow, hU_deriv, mul_one, ← mul_assoc, ← C_mul,
        show n - k - 1 - 1 = n - k - 2 by omega]
  rw [hX2, hB, hderiv2, hderiv1]
  change (U ^ 2 + C (2 * Complex.I) * U) * _ -
      (C (2 * ((n : ℂ) + lam - 1)) * U + C (2 * Complex.I * ((n : ℂ) + b - 1))) * _ +
      C ((n : ℂ) * ((n : ℂ) + 2 * lam - 1)) *
        (∑ k ∈ Finset.range (n + 1), C (hyperCoeff b c n k) * U ^ (n - k)) = 0
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (U ^ 2 + C (2 * Complex.I) * U) *
          (C (hyperCoeff b c n k * ((n - k : ℕ) : ℂ) * ((n - k - 1 : ℕ) : ℂ)) *
            U ^ (n - k - 2)) -
        (C (2 * ((n : ℂ) + lam - 1)) * U + C (2 * Complex.I * ((n : ℂ) + b - 1))) *
          (C (hyperCoeff b c n k * ((n - k : ℕ) : ℂ)) * U ^ (n - k - 1)) +
        C ((n : ℂ) * ((n : ℂ) + 2 * lam - 1)) * (C (hyperCoeff b c n k) * U ^ (n - k)) =
      C (hyperCoeff b c n k * (k : ℂ) * (c + k - 1)) * U ^ (n - k) -
        C (hyperCoeff b c n k * (2 * Complex.I) * ((n - k : ℕ) : ℂ) * (b + k)) *
          U ^ (n - k - 1) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [ode_monomial_step U (hyperCoeff b c n k) (2 * ((n : ℂ) + lam - 1))
      (2 * Complex.I * ((n : ℂ) + b - 1)) ((n : ℂ) * ((n : ℂ) + 2 * lam - 1)) (n - k),
      Nat.cast_sub hkn]
    have h1 : hyperCoeff b c n k * (((n : ℂ) - k) * ((n : ℂ) - k - 1) -
        2 * ((n : ℂ) + lam - 1) * ((n : ℂ) - k) + (n : ℂ) * ((n : ℂ) + 2 * lam - 1)) =
        hyperCoeff b c n k * (k : ℂ) * (c + k - 1) := by simp only [c]; ring
    have h2 : hyperCoeff b c n k * (2 * Complex.I * (((n : ℂ) - k) * ((n : ℂ) - k - 1)) -
        2 * Complex.I * ((n : ℂ) + b - 1) * ((n : ℂ) - k)) =
        -(hyperCoeff b c n k * (2 * Complex.I) * ((n : ℂ) - k) * (b + k)) := by ring
    rw [h1, h2]
    apply Polynomial.funext; intro z; simp; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  cases n with
  | zero => simp
  | succ p =>
    rw [Finset.sum_range_succ' _ (p + 1), Nat.cast_zero, mul_zero, zero_mul, C_0, zero_mul,
      add_zero, Finset.sum_range_succ _ (p + 1), Nat.sub_self, Nat.cast_zero, mul_zero,
      zero_mul, C_0, zero_mul, add_zero, sub_eq_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.succ_sub_succ, show p + 1 - j - 1 = p - j by omega]
    congr 2
    have hbin_c : ((j + 1 : ℕ) : ℂ) * ((p + 1).choose (j + 1) : ℂ) =
        ((p + 1 - j : ℕ) : ℂ) * ((p + 1).choose j : ℂ) := by
      exact_mod_cast (show (j + 1) * (p + 1).choose (j + 1) = (p + 1 - j) * (p + 1).choose j by
        rw [mul_comm (j + 1), ← Nat.add_one_mul_choose_eq p j]
        exact add_one_mul_choose_eq_sub_mul p j)
    have hcj : (ascPochhammer ℂ j).eval c ≠ 0 := ascPochhammer_two_mul_real_ne_zero hlam j
    have hcj1 : 2 * (lam : ℂ) + (j : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : 0 < 2 * lam + (j : ℝ)).ne'
    simp only [hyperCoeff, ascPochhammer_succ_eval, pow_succ]
    change _ = _
    push_cast [Nat.cast_sub (by omega : j ≤ p + 1)] at hbin_c ⊢
    rw [← sub_eq_zero]
    simp only [c] at hcj ⊢
    field_simp [hcj, hcj1]
    linear_combination
      (2 * Complex.I) ^ (j + 1) * (ascPochhammer ℂ j).eval b * (b + j) * (2 * (lam : ℂ) + j) *
        hbin_c

/-- Polynomial second-order differential equation satisfied by `crrPoly lam eta n` for `0 < lam`:
$(x^2 + 1)\mathcal{P}_n''(b; x) - 2((n + \lambda - 1)x - \eta)\mathcal{P}_n'(b; x) +
n(n + 2\lambda - 1)\mathcal{P}_n(b; x) = 0$. -/
theorem crrPoly_ode_poly {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    (X ^ 2 + 1) * derivative (derivative (crrPoly lam eta n)) -
      2 * (C ((n : ℝ) + lam - 1) * X - C eta) * derivative (crrPoly lam eta n) +
      C ((n : ℝ) * ((n : ℝ) + 2 * lam - 1)) * crrPoly lam eta n = 0 := by
  have hp1 : (ascPochhammer ℝ n).eval lam ≠ 0 := (ascPochhammer_pos n lam hlam).ne'
  have hp2 : (ascPochhammer ℝ n).eval (2 * lam) ≠ 0 :=
    (ascPochhammer_pos n (2 * lam) (by positivity)).ne'
  set k0 : ℝ := (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval lam / (ascPochhammer ℝ n).eval (2 * lam)
  have hk0_ne : k0 ≠ 0 := by positivity
  have hode_c := hyperPoly_ode hlam eta n
  rw [← map_monicCrrPoly_eq_hyperPoly hlam eta n] at hode_c
  have hmap_eq :
      (X ^ 2 + 1) * derivative (derivative ((monicCrrPoly lam eta n).map (algebraMap ℝ ℂ))) -
        2 * (C ((n : ℂ) + lam - 1) * X - C (eta : ℂ)) *
          derivative ((monicCrrPoly lam eta n).map (algebraMap ℝ ℂ)) +
        C ((n : ℂ) * ((n : ℂ) + 2 * lam - 1)) *
          (monicCrrPoly lam eta n).map (algebraMap ℝ ℂ) =
      ((X ^ 2 + 1) * derivative (derivative (monicCrrPoly lam eta n)) -
        2 * (C ((n : ℝ) + lam - 1) * X - C eta) * derivative (monicCrrPoly lam eta n) +
        C ((n : ℝ) * ((n : ℝ) + 2 * lam - 1)) * monicCrrPoly lam eta n).map
          (algebraMap ℝ ℂ) := by
    apply Polynomial.funext; intro z; simp [derivative_map]
  rw [hmap_eq, ← Polynomial.map_zero (algebraMap ℝ ℂ)] at hode_c
  have hode_monic := Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective hode_c
  have hscale :
      (X ^ 2 + 1) * derivative (derivative (monicCrrPoly lam eta n)) -
        2 * (C ((n : ℝ) + lam - 1) * X - C eta) * derivative (monicCrrPoly lam eta n) +
        C ((n : ℝ) * ((n : ℝ) + 2 * lam - 1)) * monicCrrPoly lam eta n =
      C k0 * ((X ^ 2 + 1) * derivative (derivative (crrPoly lam eta n)) -
        2 * (C ((n : ℝ) + lam - 1) * X - C eta) * derivative (crrPoly lam eta n) +
        C ((n : ℝ) * ((n : ℝ) + 2 * lam - 1)) * crrPoly lam eta n) := by
    change (X ^ 2 + 1) * derivative (derivative (C k0 * crrPoly lam eta n)) -
        2 * (C ((n : ℝ) + lam - 1) * X - C eta) * derivative (C k0 * crrPoly lam eta n) +
        C ((n : ℝ) * ((n : ℝ) + 2 * lam - 1)) * (C k0 * crrPoly lam eta n) = _
    rw [derivative_C_mul, derivative_C_mul]; ring
  rw [hscale] at hode_monic
  exact mul_left_cancel₀ (C_ne_zero.mpr hk0_ne) (hode_monic.trans (mul_zero _).symm)

/-- Pointwise second-order differential equation satisfied by `crrPoly lam eta n` for `0 < lam`:
$(x^2 + 1)\mathcal{P}_n''(b; x) - 2((n + \lambda - 1)x - \eta)\mathcal{P}_n'(b; x) +
n(n + 2\lambda - 1)\mathcal{P}_n(b; x) = 0$. -/
theorem crrPoly_ode {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) (x : ℝ) :
    (x ^ 2 + 1) * (derivative (derivative (crrPoly lam eta n))).eval x -
      2 * ((n + lam - 1) * x - eta) * (derivative (crrPoly lam eta n)).eval x +
      n * (n + 2 * lam - 1) * (crrPoly lam eta n).eval x = 0 := by
  have h := congrArg (Polynomial.eval x) (crrPoly_ode_poly hlam eta n)
  simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one,
    eval_ofNat, eval_zero] using h

end DifferentialEquation

end Papers.arxiv_2212_02260

end
