module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Sinha, K. G. Bakshi, "On Zero-Sum Two
   Person Perfect Information Semi-Markov Games", arXiv:2201.00179 (v1),
   https://arxiv.org/abs/2201.00179. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Cesàro Limiting Matrices of Finite Stochastic Matrices and the Lazari–Lozovanu Algorithm

This module formalizes the Cesàro limiting matrix theory of Section 2 (lines 205–221) and the
four-step characteristic-polynomial quotient algorithm of Section 4 (lines 390–401, after
A. Lazari and D. Lozovanu, *Buletinul Academiei de Științe a Republicii Moldova. Matematica*, 2020)
from Sagnik Sinha and Kushal Guha Bakshi, *On Zero-Sum Two Person Perfect Information Semi-Markov
Games* (`arXiv:2201.00179v1`, `main.tex`):

1. **Step 1 & Step 2 — Characteristic polynomial and $(z - 1)^{m(1)}$ quotient
   (`Papers.arxiv_2201_00179.lazariOneMultiplicity`,
   `Papers.arxiv_2201_00179.lazariQuotientPoly`,
   `Papers.arxiv_2201_00179.lazariSignedCharpoly`,
   `Papers.arxiv_2201_00179.lazariSignedQuotientPoly`)**:
   for any finite matrix $Q \in M_S(\mathbb{R})$, $m(1)$ is the algebraic root multiplicity of
   $z_0 = 1$ in the characteristic polynomial, and $T_Q(z)$ is the quotient of the characteristic
   polynomial by $(z - 1)^{m(1)}$, satisfying $(z - 1)^{m(1)} T_Q(z) = \chi_Q(z)$ and
   $T_Q(1) \ne 0$.
2. **Step 3 — Quotient matrix $W = T(Q)$ and constant nonzero row sums
   (`Papers.arxiv_2201_00179.lazariQuotientMatrix`, `Papers.arxiv_2201_00179.lazariRowSum`)**:
   for any row-stochastic matrix $Q$, every row sum of $W_Q = T_Q(Q)$ equals $T_Q(1) \ne 0$, and
   $Q W_Q = W_Q Q = W_Q$.
3. **Step 4 & Section 2 — Cesàro limiting matrix $Q^*$ and Kemeny–Snell convergence
   (`Papers.arxiv_2201_00179.cesaroLimitMatrix`,
   `Papers.arxiv_2201_00179.cesaroPartialMatrix`,
   `Papers.arxiv_2201_00179.cesaroPartialMatrixZero`)**:
   dividing $W_Q$ by the sum of the elements of any arbitrary row yields $Q^*$, which satisfies
   $Q Q^* = Q^* Q = Q^* = (Q^*)^2$, is row-stochastic
   (`Papers.arxiv_2201_00179.isStochasticMatrix_cesaroLimitMatrix`),
   and is the entrywise limit as $n \to \infty$ of both $\frac{1}{n} \sum_{m=1}^n Q^m$ (line 207)
   and $\frac{1}{n} \sum_{m=1}^n Q^{m-1}$ (lines 211, 215).
4. **Limiting ratio average evaluation and algebraic uniqueness certificate
   (`Papers.arxiv_2201_00179.tendsto_cesaro_mulVec`,
   `Papers.arxiv_2201_00179.tendsto_cesaro_ratio`,
   `Papers.arxiv_2201_00179.liminf_cesaro_ratio_eq`,
   `Papers.arxiv_2201_00179.cesaroLimitMatrix_eq_of_mul_eq_of_sub_eq`)**:
   vector Cesàro limits $\lim_{n \to \infty} \frac{1}{n} \sum_{m=1}^n [Q^{m-1} r](s) = [Q^* r](s)$,
   strict positivity $[Q^* \bar{\tau}](s) > 0$ when $\bar{\tau} > 0$, convergence and `liminf`
   evaluation of the undiscounted ratio $\frac{\sum_{m=1}^n [Q^{m-1} r](s)}
   {\sum_{m=1}^n [Q^{m-1} \bar{\tau}](s)} \to \frac{[Q^* r](s)}{[Q^* \bar{\tau}](s)}$ (line 219),
   and an algebraic verification criterion $M Q = M \wedge B (I - Q) = I - M \implies Q^* = M$.

## Main declarations

* `Papers.arxiv_2201_00179.lazariOneMultiplicity`,
  `Papers.arxiv_2201_00179.lazariQuotientPoly`,
  `Papers.arxiv_2201_00179.lazariSignedCharpoly`,
  `Papers.arxiv_2201_00179.lazariSignedQuotientPoly`,
  `Papers.arxiv_2201_00179.mul_lazariQuotientPoly_eq_charpoly`,
  `Papers.arxiv_2201_00179.lazariQuotientPoly_eval_one_ne_zero`.
* `Papers.arxiv_2201_00179.lazariQuotientMatrix`, `Papers.arxiv_2201_00179.lazariRowSum`,
  `Papers.arxiv_2201_00179.lazariRowSum_eq_eval_one`,
  `Papers.arxiv_2201_00179.lazariRowSum_ne_zero`,
  `Papers.arxiv_2201_00179.mul_lazariQuotientMatrix`,
  `Papers.arxiv_2201_00179.lazariQuotientMatrix_mul`.
* `Papers.arxiv_2201_00179.cesaroLimitMatrix`,
  `Papers.arxiv_2201_00179.cesaroLimitMatrix_eq_div_lazariRowSum`,
  `Papers.arxiv_2201_00179.mul_cesaroLimitMatrix`,
  `Papers.arxiv_2201_00179.cesaroLimitMatrix_mul`,
  `Papers.arxiv_2201_00179.cesaroLimitMatrix_mul_self`,
  `Papers.arxiv_2201_00179.isStochasticMatrix_cesaroLimitMatrix`.
* `Papers.arxiv_2201_00179.cesaroPartialMatrix`,
  `Papers.arxiv_2201_00179.cesaroPartialMatrixZero`,
  `Papers.arxiv_2201_00179.tendsto_cesaroPartialMatrix`,
  `Papers.arxiv_2201_00179.tendsto_cesaroPartialMatrixZero`,
  `Papers.arxiv_2201_00179.tendsto_cesaro_mulVec`,
  `Papers.arxiv_2201_00179.cesaroLimitMatrix_mulVec_pos`,
  `Papers.arxiv_2201_00179.tendsto_cesaro_ratio`,
  `Papers.arxiv_2201_00179.liminf_cesaro_ratio_eq`,
  `Papers.arxiv_2201_00179.cesaroLimitMatrix_eq_of_mul_eq_of_sub_eq`.

## Source correspondence

* `main.tex`:
  * Section 2.2, Kemeny–Snell Cesàro limit existence and ratio limit (lines 205–221):
    `Papers.arxiv_2201_00179.cesaroPartialMatrix`,
    `Papers.arxiv_2201_00179.cesaroPartialMatrixZero`,
    `Papers.arxiv_2201_00179.tendsto_cesaroPartialMatrix`,
    `Papers.arxiv_2201_00179.tendsto_cesaroPartialMatrixZero`,
    `Papers.arxiv_2201_00179.tendsto_cesaro_mulVec`,
    `Papers.arxiv_2201_00179.tendsto_cesaro_ratio`,
    `Papers.arxiv_2201_00179.liminf_cesaro_ratio_eq`.
  * Section 4, Lazari–Lozovanu four-step algorithm for $Q^*$ (lines 390–401):
    * Step 1 (line 397): `Matrix.charpoly`, `Papers.arxiv_2201_00179.lazariSignedCharpoly`,
      `Papers.arxiv_2201_00179.lazariOneMultiplicity`.
    * Step 2 (line 398): `Papers.arxiv_2201_00179.lazariQuotientPoly`,
      `Papers.arxiv_2201_00179.lazariSignedQuotientPoly`,
      `Papers.arxiv_2201_00179.mul_lazariQuotientPoly_eq_charpoly`,
      `Papers.arxiv_2201_00179.lazariQuotientPoly_eval_one_ne_zero`.
    * Step 3 (line 399): `Papers.arxiv_2201_00179.lazariQuotientMatrix`,
      `Papers.arxiv_2201_00179.lazariRowSum`,
      `Papers.arxiv_2201_00179.lazariRowSum_eq_eval_one`.
    * Step 4 (line 400): `Papers.arxiv_2201_00179.cesaroLimitMatrix`,
      `Papers.arxiv_2201_00179.cesaroLimitMatrix_eq_div_lazariRowSum`,
      `Papers.arxiv_2201_00179.cesaroLimitMatrix_eq_div_lazariSignedQuotientMatrix`.

## Formalization Notes

None in Section 2.2 or Section 4.
-/

public section

namespace Papers.arxiv_2201_00179

open Filter Finset Matrix Polynomial ProbabilityTheory
open scoped BigOperators Matrix Topology

/-! ### 1. Lazari–Lozovanu Steps 1 & 2: Characteristic Polynomial and $(z - 1)^{m(1)}$ Quotient -/

section LazariPolynomials

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Step 1 (algebraic multiplicity $m(1)$)**: the algebraic multiplicity of the eigenvalue
$z_0 = 1$ in the characteristic polynomial of $Q \in M_S(\mathbb{R})$. -/
noncomputable def lazariOneMultiplicity (Q : Matrix S S ℝ) : ℕ :=
  Q.charpoly.rootMultiplicity 1

theorem lazariOneMultiplicity_def (Q : Matrix S S ℝ) :
    lazariOneMultiplicity Q = Q.charpoly.rootMultiplicity 1 := by
  rfl

/-- **Step 1 (signed characteristic polynomial $C_Q(z) = \det(Q - z I)$)**: matching line 397 of
`main.tex`, $C_Q(z) = (-1)^{|S|} \chi_Q(z)$. -/
noncomputable def lazariSignedCharpoly (Q : Matrix S S ℝ) : ℝ[X] :=
  (-1 : ℝ[X]) ^ Fintype.card S * Q.charpoly

theorem lazariSignedCharpoly_def (Q : Matrix S S ℝ) :
    lazariSignedCharpoly Q = (-1 : ℝ[X]) ^ Fintype.card S * Q.charpoly := by
  rfl

/-- **Step 2 (monic quotient polynomial $T(z)$)**: the quotient of $\chi_Q(z)$ by
$(z - 1)^{m(1)}$. -/
noncomputable def lazariQuotientPoly (Q : Matrix S S ℝ) : ℝ[X] :=
  Q.charpoly /ₘ (X - C 1) ^ lazariOneMultiplicity Q

theorem lazariQuotientPoly_def (Q : Matrix S S ℝ) :
    lazariQuotientPoly Q = Q.charpoly /ₘ (X - C 1) ^ lazariOneMultiplicity Q := by
  rfl

/-- **Step 2 (signed quotient polynomial $T_{\mathrm{signed}}(z) = C_Q(z) / (z - 1)^{m(1)}$)**:
matching Step 2 on line 398 of `main.tex`. -/
noncomputable def lazariSignedQuotientPoly (Q : Matrix S S ℝ) : ℝ[X] :=
  (-1 : ℝ[X]) ^ Fintype.card S * lazariQuotientPoly Q

theorem lazariSignedQuotientPoly_def (Q : Matrix S S ℝ) :
    lazariSignedQuotientPoly Q = (-1 : ℝ[X]) ^ Fintype.card S * lazariQuotientPoly Q := by
  rfl

private lemma monic_X_sub_one_pow (m : ℕ) : ((X - C (1 : ℝ)) ^ m).Monic :=
  (monic_X_sub_C (1 : ℝ)).pow m

/-- Exact polynomial factorization $(z - 1)^{m(1)} T(z) = \chi_Q(z)$ (Step 2, line 398). -/
theorem mul_lazariQuotientPoly_eq_charpoly (Q : Matrix S S ℝ) :
    (X - C 1) ^ lazariOneMultiplicity Q * lazariQuotientPoly Q = Q.charpoly := by
  have hdvd : (X - C 1) ^ lazariOneMultiplicity Q ∣ Q.charpoly :=
    pow_rootMultiplicity_dvd Q.charpoly 1
  have hmonic := monic_X_sub_one_pow (lazariOneMultiplicity Q)
  have hmod : Q.charpoly %ₘ (X - C 1) ^ lazariOneMultiplicity Q = 0 :=
    (modByMonic_eq_zero_iff_dvd hmonic).mpr hdvd
  have hdiv := modByMonic_add_div Q.charpoly ((X - C 1) ^ lazariOneMultiplicity Q)
  rw [hmod, zero_add] at hdiv
  exact hdiv

/-- Exact signed polynomial factorization $(z - 1)^{m(1)} T_{\mathrm{signed}}(z) = C_Q(z)$
(Steps 1–2, lines 397–398). -/
theorem mul_lazariSignedQuotientPoly_eq_lazariSignedCharpoly (Q : Matrix S S ℝ) :
    (X - C 1) ^ lazariOneMultiplicity Q * lazariSignedQuotientPoly Q = lazariSignedCharpoly Q := by
  rw [lazariSignedQuotientPoly_def, lazariSignedCharpoly_def, ← mul_assoc,
    mul_comm ((X - C 1) ^ lazariOneMultiplicity Q), mul_assoc,
    mul_lazariQuotientPoly_eq_charpoly]

/-- Evaluating the quotient polynomial $T_Q(z)$ at $z = 1$ yields a nonzero real number
$T_Q(1) \ne 0$. -/
theorem lazariQuotientPoly_eval_one_ne_zero (Q : Matrix S S ℝ) :
    (lazariQuotientPoly Q).eval 1 ≠ 0 := by
  intro hzero
  have hdvd1 : X - C 1 ∣ lazariQuotientPoly Q := dvd_iff_isRoot.mpr hzero
  have hdvd_succ : (X - C 1) ^ (lazariOneMultiplicity Q + 1) ∣ Q.charpoly := by
    rw [← mul_lazariQuotientPoly_eq_charpoly Q, pow_succ]
    exact mul_dvd_mul_left ((X - C 1) ^ lazariOneMultiplicity Q) hdvd1
  exact pow_rootMultiplicity_not_dvd (Q.charpoly_monic.ne_zero) 1 hdvd_succ

/-- Evaluating the signed quotient polynomial $T_{\mathrm{signed}}(z)$ at $z = 1$ yields a nonzero
real number. -/
theorem lazariSignedQuotientPoly_eval_one_ne_zero (Q : Matrix S S ℝ) :
    (lazariSignedQuotientPoly Q).eval 1 ≠ 0 := by
  rw [lazariSignedQuotientPoly_def, eval_mul, eval_pow, eval_neg, eval_one]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (lazariQuotientPoly_eval_one_ne_zero Q)

end LazariPolynomials

/-! ### 2. Lazari–Lozovanu Step 3: Quotient Matrix $W = T(Q)$ and Stationary Annihilation -/

section LazariQuotientMatrix

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Step 3 (quotient matrix $W = T(Q)$)**: evaluation of `lazariQuotientPoly Q` at $Q$. -/
noncomputable def lazariQuotientMatrix (Q : Matrix S S ℝ) : Matrix S S ℝ :=
  aeval Q (lazariQuotientPoly Q)

theorem lazariQuotientMatrix_def (Q : Matrix S S ℝ) :
    lazariQuotientMatrix Q = aeval Q (lazariQuotientPoly Q) := by
  rfl

theorem lazariQuotientMatrix_apply (Q : Matrix S S ℝ) (s s' : S) :
    lazariQuotientMatrix Q s s' = aeval Q (lazariQuotientPoly Q) s s' := by
  rfl

/-- **Step 3 (signed quotient matrix $W_{\mathrm{signed}} = T_{\mathrm{signed}}(Q)$)**: evaluation
of `lazariSignedQuotientPoly Q` at $Q$ (line 399). -/
noncomputable def lazariSignedQuotientMatrix (Q : Matrix S S ℝ) : Matrix S S ℝ :=
  aeval Q (lazariSignedQuotientPoly Q)

theorem lazariSignedQuotientMatrix_def (Q : Matrix S S ℝ) :
    lazariSignedQuotientMatrix Q = aeval Q (lazariSignedQuotientPoly Q) := by
  rfl

/-- Row sum $\sum_{s' \in S} W_{s, s'}$ of the $s$-th row of `lazariQuotientMatrix Q`
(Step 4, line 400). -/
noncomputable def lazariRowSum (Q : Matrix S S ℝ) (s : S) : ℝ :=
  ∑ s' : S, lazariQuotientMatrix Q s s'

theorem lazariRowSum_def (Q : Matrix S S ℝ) (s : S) :
    lazariRowSum Q s = ∑ s' : S, lazariQuotientMatrix Q s s' := by
  rfl

@[simp, grind =]
theorem lazariRowSum_apply (Q : Matrix S S ℝ) (s : S) :
    lazariRowSum Q s = ∑ s' : S, lazariQuotientMatrix Q s s' := by
  rfl

private lemma stochastic_pow_mulVec_one {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) (n : ℕ) :
    (Q ^ n) *ᵥ (fun _ : S ↦ (1 : ℝ)) = fun _ : S ↦ (1 : ℝ) := by
  ext s
  simp only [mulVec, dotProduct, mul_one]
  exact (hQ.pow n).row_sum s

private lemma aeval_stochastic_mulVec_one {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    (p : ℝ[X]) :
    (aeval Q p) *ᵥ (fun _ : S ↦ (1 : ℝ)) = fun _ : S ↦ p.eval 1 := by
  induction p using Polynomial.induction_on with
  | C a =>
    ext s
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  | add p q hp hq =>
    ext s
    simp only [map_add, Matrix.add_mulVec, Pi.add_apply, hp, hq, eval_add]
  | monomial n a _ =>
    ext s
    have hpow : aeval Q (C a * X ^ (n + 1)) = a • (Q ^ (n + 1)) := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hpow, Matrix.smul_mulVec, stochastic_pow_mulVec_one hQ (n + 1)]
    simp

/-- For any row-stochastic matrix $Q$, the sum of the elements of every row $s \in S$ of
`lazariQuotientMatrix Q` equals `(lazariQuotientPoly Q).eval 1`. -/
theorem lazariRowSum_eq_eval_one {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) (s : S) :
    lazariRowSum Q s = (lazariQuotientPoly Q).eval 1 := by
  have h := congr_fun (aeval_stochastic_mulVec_one hQ (lazariQuotientPoly Q)) s
  simpa only [lazariRowSum_apply, lazariQuotientMatrix_def, mulVec, dotProduct, mul_one] using h

/-- All rows of `lazariQuotientMatrix Q` have the same row sum (justifying Step 4, line 400:
"dividing the matrix $W$ by the sum of its elements of any arbitrary row"). -/
theorem lazariRowSum_eq_lazariRowSum {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) (s₁ s₂ : S) :
    lazariRowSum Q s₁ = lazariRowSum Q s₂ := by
  rw [lazariRowSum_eq_eval_one hQ s₁, lazariRowSum_eq_eval_one hQ s₂]

/-- Every row sum of `lazariQuotientMatrix Q` is nonzero for a row-stochastic matrix $Q$. -/
theorem lazariRowSum_ne_zero {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) (s : S) :
    lazariRowSum Q s ≠ 0 := by
  rw [lazariRowSum_eq_eval_one hQ s]
  exact lazariQuotientPoly_eval_one_ne_zero Q

omit [DecidableEq S] in
private lemma abs_stochastic_mulVec_le_norm {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    (v : S → ℝ) (s : S) :
    |(Q *ᵥ v) s| ≤ ‖v‖ := by
  simp only [mulVec, dotProduct]
  calc
    |∑ s', Q s s' * v s'| ≤ ∑ s', |Q s s' * v s'| := abs_sum_le_sum_abs _ _
    _ = ∑ s', Q s s' * |v s'| := sum_congr rfl fun s' _ ↦ by
      rw [abs_mul, abs_of_nonneg (hQ.nonneg s s')]
    _ ≤ ∑ s', Q s s' * ‖v‖ := sum_le_sum fun s' _ ↦
      mul_le_mul_of_nonneg_left (Real.norm_eq_abs (v s') ▸ norm_le_pi_norm v s') (hQ.nonneg s s')
    _ = ‖v‖ := by rw [← sum_mul, hQ.row_sum s, one_mul]

private lemma sub_one_mulVec_eq_zero_of_sq {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    {v : S → ℝ} (hv : ((Q - 1) ^ 2) *ᵥ v = 0) :
    (Q - 1) *ᵥ v = 0 := by
  set u := (Q - 1) *ᵥ v
  have hQu : Q *ᵥ u = u := by
    have h1 : (Q - 1) *ᵥ u = 0 := by
      simpa only [u, sq, Matrix.mulVec_mulVec] using hv
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
    exact h1
  have hpow_u : ∀ n : ℕ, (Q ^ n) *ᵥ u = u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hQu]
  have htel : ∀ n : ℕ, ((Q ^ n - 1) *ᵥ v) = (n : ℝ) • u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : (Q ^ (n + 1) - 1) *ᵥ v = (Q ^ n) *ᵥ u + (Q ^ n - 1) *ᵥ v := by
        simp only [u, pow_succ, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
          Matrix.mulVec_mulVec]
        abel
      rw [hsplit, hpow_u n, ih, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm]
  ext s
  simp only [Pi.zero_apply]
  by_contra hus
  have habs_pos : 0 < |u s| := abs_pos.mpr hus
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖v‖ / |u s|)
  have hlt : 2 * ‖v‖ < (n : ℝ) * |u s| := (div_lt_iff₀ habs_pos).mp hn
  have hle : (n : ℝ) * |u s| ≤ 2 * ‖v‖ := by
    have hns := congr_fun (htel n) s
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec, Matrix.one_mulVec,
      Pi.sub_apply] at hns
    have habs_n : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    have habs_eq : (n : ℝ) * |u s| = |((Q ^ n) *ᵥ v) s - v s| := by
      rw [← habs_n, ← abs_mul, ← hns]
    rw [habs_eq]
    calc
      |((Q ^ n) *ᵥ v) s - v s| ≤ |((Q ^ n) *ᵥ v) s| + |v s| := abs_sub _ _
      _ ≤ ‖v‖ + ‖v‖ := add_le_add (abs_stochastic_mulVec_le_norm (hQ.pow n) v s)
        (Real.norm_eq_abs (v s) ▸ norm_le_pi_norm v s)
      _ = 2 * ‖v‖ := by ring
  linarith

private lemma sub_one_mulVec_eq_zero_of_pow {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    ∀ k : ℕ, ∀ {v : S → ℝ}, ((Q - 1) ^ k) *ᵥ v = 0 → (Q - 1) *ᵥ v = 0
  | 0, v, hv => by
    rw [pow_zero, Matrix.one_mulVec] at hv
    rw [hv, Matrix.mulVec_zero]
  | 1, _, hv => by simpa only [pow_one] using hv
  | k + 2, v, hv => by
    have hstep : ((Q - 1) ^ 2) *ᵥ (((Q - 1) ^ k) *ᵥ v) = 0 := by
      rw [Matrix.mulVec_mulVec, ← pow_add, add_comm 2 k]
      exact hv
    have hred : (Q - 1) *ᵥ (((Q - 1) ^ k) *ᵥ v) = 0 :=
      sub_one_mulVec_eq_zero_of_sq hQ hstep
    rw [Matrix.mulVec_mulVec, ← pow_succ'] at hred
    exact sub_one_mulVec_eq_zero_of_pow hQ (k + 1) hred

/-- Left invariance $Q W_Q = W_Q$ of `lazariQuotientMatrix Q` for any row-stochastic matrix $Q$. -/
theorem mul_lazariQuotientMatrix {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    Q * lazariQuotientMatrix Q = lazariQuotientMatrix Q := by
  have hch : (Q - 1) ^ lazariOneMultiplicity Q * lazariQuotientMatrix Q = 0 := by
    have hpoly := congr_arg (aeval Q) (mul_lazariQuotientPoly_eq_charpoly Q)
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      one_smul, aeval_self_charpoly] at hpoly
    exact hpoly
  have hvec : ∀ v : S → ℝ, ((Q - 1) * lazariQuotientMatrix Q) *ᵥ v = 0 := by
    intro v
    rw [← Matrix.mulVec_mulVec]
    refine sub_one_mulVec_eq_zero_of_pow hQ (lazariOneMultiplicity Q) ?_
    rw [Matrix.mulVec_mulVec, hch, Matrix.zero_mulVec]
  have hsub : (Q - 1) * lazariQuotientMatrix Q = 0 := by
    ext i j
    have := congr_fun (hvec (Pi.single j 1)) i
    simpa using this
  rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hsub

/-- Right invariance $W_Q Q = W_Q$ of `lazariQuotientMatrix Q` for any row-stochastic matrix $Q$. -/
theorem lazariQuotientMatrix_mul {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    lazariQuotientMatrix Q * Q = lazariQuotientMatrix Q := by
  have hcomm : Q * lazariQuotientMatrix Q = lazariQuotientMatrix Q * Q := by
    simpa only [lazariQuotientMatrix_def, aeval_X] using
      ((Commute.all X (lazariQuotientPoly Q)).map (aeval Q)).eq
  rw [← hcomm, mul_lazariQuotientMatrix hQ]

end LazariQuotientMatrix

/-! ### 3. Step 4 & Section 2: Cesàro Limiting Matrix $Q^*$ and Kemeny–Snell Convergence -/

section CesaroLimitMatrix

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Step 4 (Cesàro limiting matrix $Q^*$)** (Section 2, line 207 and Section 4, line 400):
$Q^* = T_Q(1)^{-1} W_Q$. -/
noncomputable def cesaroLimitMatrix (Q : Matrix S S ℝ) : Matrix S S ℝ :=
  ((lazariQuotientPoly Q).eval 1)⁻¹ • lazariQuotientMatrix Q

theorem cesaroLimitMatrix_def (Q : Matrix S S ℝ) :
    cesaroLimitMatrix Q = ((lazariQuotientPoly Q).eval 1)⁻¹ • lazariQuotientMatrix Q := by
  rfl

@[simp, grind =]
theorem cesaroLimitMatrix_apply (Q : Matrix S S ℝ) (s s' : S) :
    cesaroLimitMatrix Q s s' =
      ((lazariQuotientPoly Q).eval 1)⁻¹ * lazariQuotientMatrix Q s s' := by
  rfl

/-- **Lazari–Lozovanu Step 4 formula (line 400)**: for any row-stochastic matrix $Q$ and any
arbitrary row $s_0 \in S$, $Q^*$ is obtained by dividing `lazariQuotientMatrix Q` by the sum of the
elements of row $s_0$. -/
theorem cesaroLimitMatrix_eq_div_lazariRowSum {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    (s₀ s s' : S) :
    cesaroLimitMatrix Q s s' = lazariQuotientMatrix Q s s' / lazariRowSum Q s₀ := by
  rw [cesaroLimitMatrix_apply, lazariRowSum_eq_eval_one hQ s₀, div_eq_inv_mul]

/-- Step 4 formula holds identically using the signed quotient matrix $W_{\mathrm{signed}} =
T_{\mathrm{signed}}(Q)$ from Steps 1–3 (lines 397–400). -/
theorem cesaroLimitMatrix_eq_div_lazariSignedQuotientMatrix {Q : Matrix S S ℝ}
    (hQ : IsStochasticMatrix Q) (s₀ s s' : S) :
    cesaroLimitMatrix Q s s' =
      lazariSignedQuotientMatrix Q s s' / ∑ k : S, lazariSignedQuotientMatrix Q s₀ k := by
  have hsign : ∀ i j : S, lazariSignedQuotientMatrix Q i j =
      (-1 : ℝ) ^ Fintype.card S * lazariQuotientMatrix Q i j := by
    intro i j
    have hpoly : lazariSignedQuotientPoly Q =
        C ((-1 : ℝ) ^ Fintype.card S) * lazariQuotientPoly Q := by
      simp [lazariSignedQuotientPoly_def]
    rw [lazariSignedQuotientMatrix_def, hpoly, map_mul, aeval_C,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, ← lazariQuotientMatrix_def,
      Matrix.smul_apply, smul_eq_mul]
  simp_rw [hsign, ← mul_sum]
  have hne : (-1 : ℝ) ^ Fintype.card S ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [mul_div_mul_left _ _ hne, ← lazariRowSum_apply,
    cesaroLimitMatrix_eq_div_lazariRowSum hQ s₀ s s']

/-- Left stationary equation $Q Q^* = Q^*$ for a row-stochastic matrix $Q$. -/
theorem mul_cesaroLimitMatrix {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    Q * cesaroLimitMatrix Q = cesaroLimitMatrix Q := by
  rw [cesaroLimitMatrix_def, Matrix.mul_smul, mul_lazariQuotientMatrix hQ]

/-- Right stationary equation $Q^* Q = Q^*$ for a row-stochastic matrix $Q$. -/
theorem cesaroLimitMatrix_mul {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    cesaroLimitMatrix Q * Q = cesaroLimitMatrix Q := by
  rw [cesaroLimitMatrix_def, Matrix.smul_mul, lazariQuotientMatrix_mul hQ]

/-- Power-left invariance $Q^m Q^* = Q^*$ for all $m \in \mathbb{N}$. -/
theorem pow_mul_cesaroLimitMatrix {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) (m : ℕ) :
    Q ^ m * cesaroLimitMatrix Q = cesaroLimitMatrix Q := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, Matrix.mul_assoc, mul_cesaroLimitMatrix hQ, ih]

/-- Power-right invariance $Q^* Q^m = Q^*$ for all $m \in \mathbb{N}$. -/
theorem cesaroLimitMatrix_mul_pow {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) (m : ℕ) :
    cesaroLimitMatrix Q * Q ^ m = cesaroLimitMatrix Q := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', ← Matrix.mul_assoc, cesaroLimitMatrix_mul hQ, ih]

private lemma aeval_mul_cesaroLimitMatrix {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    (p : ℝ[X]) :
    aeval Q p * cesaroLimitMatrix Q = p.eval 1 • cesaroLimitMatrix Q := by
  induction p using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => simp [map_add, Matrix.add_mul, hp, hq, add_smul]
  | monomial n a _ =>
    have hpow : aeval Q (C a * X ^ (n + 1)) = a • (Q ^ (n + 1)) := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hpow, Matrix.smul_mul, pow_mul_cesaroLimitMatrix hQ (n + 1)]
    simp

private lemma cesaroLimitMatrix_mul_aeval {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    (p : ℝ[X]) :
    cesaroLimitMatrix Q * aeval Q p = p.eval 1 • cesaroLimitMatrix Q := by
  induction p using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => simp [map_add, Matrix.mul_add, hp, hq, add_smul]
  | monomial n a _ =>
    have hpow : aeval Q (C a * X ^ (n + 1)) = a • (Q ^ (n + 1)) := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hpow, Matrix.mul_smul, cesaroLimitMatrix_mul_pow hQ (n + 1)]
    simp

/-- Idempotence $(Q^*)^2 = Q^*$ of the Cesàro limiting matrix. -/
theorem cesaroLimitMatrix_mul_self {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    cesaroLimitMatrix Q * cesaroLimitMatrix Q = cesaroLimitMatrix Q := by
  nth_rw 1 [cesaroLimitMatrix_def]
  rw [Matrix.smul_mul, lazariQuotientMatrix_def, aeval_mul_cesaroLimitMatrix hQ, smul_smul,
    inv_mul_cancel₀ (lazariQuotientPoly_eval_one_ne_zero Q), one_smul]

/-- Every row of `cesaroLimitMatrix Q` sums to $1$ for a row-stochastic matrix $Q$. -/
theorem cesaroLimitMatrix_row_sum {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) (s : S) :
    ∑ s' : S, cesaroLimitMatrix Q s s' = 1 := by
  simp only [cesaroLimitMatrix_apply, ← mul_sum, ← lazariRowSum_apply,
    lazariRowSum_eq_eval_one hQ s]
  exact inv_mul_cancel₀ (lazariQuotientPoly_eval_one_ne_zero Q)

private lemma exists_one_sub_cesaroLimitMatrix_eq_mul_one_sub {Q : Matrix S S ℝ} :
    ∃ B : Matrix S S ℝ, 1 - cesaroLimitMatrix Q = (1 - Q) * B := by
  let T := lazariQuotientPoly Q
  let c := T.eval 1
  have hc : c ≠ 0 := lazariQuotientPoly_eval_one_ne_zero Q
  have hdvd : X - C (1 : ℝ) ∣ T - C c := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C]
    exact sub_self c
  have hmod : (T - C c) %ₘ (X - C (1 : ℝ)) = 0 :=
    (modByMonic_eq_zero_iff_dvd (monic_X_sub_C (1 : ℝ))).mpr hdvd
  have hdiv := modByMonic_add_div (T - C c) (X - C (1 : ℝ))
  rw [hmod, zero_add] at hdiv
  let R := (T - C c) /ₘ (X - C (1 : ℝ))
  refine ⟨c⁻¹ • aeval Q R, ?_⟩
  have haeval := congr_arg (aeval Q) hdiv
  simp only [map_mul, map_sub, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, one_smul] at haeval
  have hscale := congr_arg (fun M : Matrix S S ℝ ↦ c⁻¹ • M) haeval
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul] at hscale
  have hW : c⁻¹ • aeval Q T = cesaroLimitMatrix Q := rfl
  rw [hW] at hscale
  calc
    1 - cesaroLimitMatrix Q = -(cesaroLimitMatrix Q - 1) := by abel
    _ = -(c⁻¹ • ((Q - 1) * aeval Q R)) := by rw [← hscale]
    _ = (1 - Q) * (c⁻¹ • aeval Q R) := by
      rw [Matrix.mul_smul, ← smul_neg, ← Matrix.neg_mul, neg_sub]

/-- **1-indexed Cesàro partial average** $\frac{1}{n} \sum_{m=1}^n Q^m$
(`main.tex`, Section 2.2, line 207). -/
noncomputable def cesaroPartialMatrix (Q : Matrix S S ℝ) (n : ℕ) : Matrix S S ℝ :=
  (n : ℝ)⁻¹ • ∑ m ∈ Finset.Icc 1 n, Q ^ m

theorem cesaroPartialMatrix_def (Q : Matrix S S ℝ) (n : ℕ) :
    cesaroPartialMatrix Q n = (n : ℝ)⁻¹ • ∑ m ∈ Finset.Icc 1 n, Q ^ m := by
  rfl

@[simp, grind =]
theorem cesaroPartialMatrix_apply (Q : Matrix S S ℝ) (n : ℕ) (s s' : S) :
    cesaroPartialMatrix Q n s s' = (n : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 n, (Q ^ m) s s' := by
  simp only [cesaroPartialMatrix_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

/-- **0-indexed Cesàro partial average** $\frac{1}{n} \sum_{m=0}^{n-1} Q^m =
\frac{1}{n} \sum_{m=1}^n Q^{m-1}$ (`main.tex`, lines 197, 203, 211,
215). -/
noncomputable def cesaroPartialMatrixZero (Q : Matrix S S ℝ) (n : ℕ) : Matrix S S ℝ :=
  (n : ℝ)⁻¹ • ∑ m ∈ Finset.range n, Q ^ m

theorem cesaroPartialMatrixZero_def (Q : Matrix S S ℝ) (n : ℕ) :
    cesaroPartialMatrixZero Q n = (n : ℝ)⁻¹ • ∑ m ∈ Finset.range n, Q ^ m := by
  rfl

@[simp, grind =]
theorem cesaroPartialMatrixZero_apply (Q : Matrix S S ℝ) (n : ℕ) (s s' : S) :
    cesaroPartialMatrixZero Q n s s' = (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, (Q ^ m) s s' := by
  simp only [cesaroPartialMatrixZero_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

private lemma sum_range_pow_mul_one_sub (Q : Matrix S S ℝ) (n : ℕ) :
    (∑ m ∈ Finset.range n, Q ^ m) * (1 - Q) = 1 - Q ^ n := by
  rw [Matrix.sum_mul]
  have hterm : ∀ m : ℕ, Q ^ m * (1 - Q) = Q ^ m - Q ^ (m + 1) := fun m ↦ by
    rw [Matrix.mul_sub, Matrix.mul_one, pow_succ]
  simp_rw [hterm]
  exact Finset.sum_range_sub' (fun m ↦ Q ^ m) n

private lemma cesaroPartialMatrixZero_sub_cesaroLimitMatrix {Q : Matrix S S ℝ}
    (hQ : IsStochasticMatrix Q) {B : Matrix S S ℝ} (hB : 1 - cesaroLimitMatrix Q = (1 - Q) * B)
    {n : ℕ} (hn : 1 ≤ n) :
    cesaroPartialMatrixZero Q n - cesaroLimitMatrix Q =
      (n : ℝ)⁻¹ • ((1 - Q ^ n) * B) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hconst : (n : ℝ)⁻¹ • ∑ _m ∈ Finset.range n, cesaroLimitMatrix Q = cesaroLimitMatrix Q := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ n, smul_smul,
      inv_mul_cancel₀ hn0, one_smul]
  have hterm : ∀ m : ℕ, Q ^ m - cesaroLimitMatrix Q = Q ^ m * (1 - cesaroLimitMatrix Q) := by
    intro m
    rw [Matrix.mul_sub, Matrix.mul_one, pow_mul_cesaroLimitMatrix hQ m]
  calc
    cesaroPartialMatrixZero Q n - cesaroLimitMatrix Q
        = (n : ℝ)⁻¹ • ∑ m ∈ Finset.range n, (Q ^ m - cesaroLimitMatrix Q) := by
          rw [Finset.sum_sub_distrib, smul_sub, hconst, cesaroPartialMatrixZero_def]
    _ = (n : ℝ)⁻¹ • ((∑ m ∈ Finset.range n, Q ^ m) * (1 - cesaroLimitMatrix Q)) := by
          simp_rw [hterm, ← Matrix.sum_mul]
    _ = (n : ℝ)⁻¹ • ((1 - Q ^ n) * B) := by
          rw [hB, ← Matrix.mul_assoc, sum_range_pow_mul_one_sub]

private lemma tendsto_inv_nat_smul_one_sub_pow_mul {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    (B : Matrix S S ℝ) (s s' : S) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ • ((1 - Q ^ n) * B)) s s') atTop (𝓝 0) := by
  let C : ℝ := ∑ k : S, (1 + 1) * |B k s'|
  have hbound : ∀ n : ℕ, |(((n : ℝ)⁻¹ • ((1 - Q ^ n) * B)) s s')| ≤ (n : ℝ)⁻¹ * C := by
    intro n
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [Matrix.mul_apply]
    calc
      |∑ k : S, (1 - Q ^ n) s k * B k s'|
          ≤ ∑ k : S, |(1 - Q ^ n) s k * B k s'| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : S, (1 + 1) * |B k s'| := by
          refine sum_le_sum fun k _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [Matrix.sub_apply]
          have hQn := hQ.pow n
          have hle1 : (Q ^ n) s k ≤ 1 := by
            rw [← hQn.row_sum s]
            exact single_le_sum (fun j _ ↦ hQn.nonneg s j) (mem_univ k)
          have h1 : |(1 : Matrix S S ℝ) s k| ≤ 1 := by
            by_cases hsk : s = k <;> simp [Matrix.one_apply, hsk]
          calc
            |(1 : Matrix S S ℝ) s k - (Q ^ n) s k|
                ≤ |(1 : Matrix S S ℝ) s k| + |(Q ^ n) s k| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add h1 (by rw [abs_of_nonneg (hQn.nonneg s k)]; exact hle1)
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * C) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * C) atTop (𝓝 (0 * C)) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const C
    simpa only [zero_mul] using h0
  exact squeeze_zero_norm' (Eventually.of_forall fun n ↦ by
    simpa only [Real.norm_eq_abs] using hbound n) hlim

/-- **Kemeny–Snell 0-indexed Cesàro Convergence Theorem**
(`main.tex`, lines 207, 211, 215):
for every finite-state row-stochastic matrix $Q$,
$\lim_{n \to \infty} \frac{1}{n} \sum_{m=0}^{n-1} Q^m = Q^*$. -/
theorem tendsto_cesaroPartialMatrixZero {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    Tendsto (cesaroPartialMatrixZero Q) atTop (𝓝 (cesaroLimitMatrix Q)) := by
  obtain ⟨B, hB⟩ := exists_one_sub_cesaroLimitMatrix_eq_mul_one_sub (Q := Q)
  refine tendsto_pi_nhds.mpr fun s ↦ tendsto_pi_nhds.mpr fun s' ↦ ?_
  rw [← tendsto_sub_nhds_zero_iff]
  have hlim := tendsto_inv_nat_smul_one_sub_pow_mul hQ B s s'
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hEq := congr_fun (congr_fun (cesaroPartialMatrixZero_sub_cesaroLimitMatrix hQ hB hn) s) s'
  simpa only [Matrix.sub_apply] using hEq.symm

/-- **Kemeny–Snell 1-indexed Cesàro Convergence Theorem**
(`main.tex`, line 207):
for every finite-state row-stochastic matrix $Q$,
$\lim_{n \to \infty} \frac{1}{n} \sum_{m=1}^n Q^m = Q^*$. -/
theorem tendsto_cesaroPartialMatrix {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    Tendsto (cesaroPartialMatrix Q) atTop (𝓝 (cesaroLimitMatrix Q)) := by
  have hrel : cesaroPartialMatrix Q = fun n : ℕ ↦ cesaroPartialMatrixZero Q n * Q := by
    ext n s s'
    have hmat : cesaroPartialMatrix Q n = cesaroPartialMatrixZero Q n * Q := by
      rw [cesaroPartialMatrix_def, cesaroPartialMatrixZero_def, Matrix.smul_mul, Matrix.sum_mul]
      congr 1
      have hbij : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, hm⟩
          exact ⟨m - 1, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩
          omega
      rw [hbij, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
      exact Finset.sum_congr rfl fun m _ ↦ pow_succ Q m
    rw [hmat]
  rw [hrel]
  refine tendsto_pi_nhds.mpr fun s ↦ tendsto_pi_nhds.mpr fun s' ↦ ?_
  have htarget : cesaroLimitMatrix Q s s' = (cesaroLimitMatrix Q * Q) s s' := by
    rw [cesaroLimitMatrix_mul hQ]
  rw [htarget, Matrix.mul_apply]
  refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
  exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_cesaroPartialMatrixZero hQ) s) k).mul_const
    (Q k s')

/-- The Cesàro limiting matrix $Q^*$ of any row-stochastic matrix $Q$ is row-stochastic. -/
theorem isStochasticMatrix_cesaroLimitMatrix {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    IsStochasticMatrix (cesaroLimitMatrix Q) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s s' ↦ ?_, cesaroLimitMatrix_row_sum hQ⟩
  have hlim := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_cesaroPartialMatrixZero hQ) s) s'
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  simp only [cesaroPartialMatrixZero_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (sum_nonneg fun m _ ↦ (hQ.pow m).nonneg s s')

end CesaroLimitMatrix

/-! ### 4. Vector & Ratio Cesàro Limits (Section 2.2, lines 210–221) and Algebraic Certificate -/

section RatioLimitsAndCertificate

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Vector Cesàro convergence** (`main.tex`, lines 211 and 215):
for any row-stochastic matrix $Q$ and vector $r : S \to \mathbb{R}$,
$\lim_{n \to \infty} \frac{1}{n} \sum_{m=0}^{n-1} [Q^m r](s) = [Q^* r](s)$. -/
theorem tendsto_cesaro_mulVec {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) (r : S → ℝ)
    (s : S) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, ((Q ^ m) *ᵥ r) s)
      atTop (𝓝 ((cesaroLimitMatrix Q *ᵥ r) s)) := by
  have heq : (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, ((Q ^ m) *ᵥ r) s) =
      fun n : ℕ ↦ (cesaroPartialMatrixZero Q n *ᵥ r) s := by
    ext n
    simp only [cesaroPartialMatrixZero_def, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply]
  rw [heq]
  simp only [mulVec, dotProduct]
  refine tendsto_finsetSum Finset.univ fun s' _ ↦ ?_
  exact (tendsto_pi_nhds.mp
    (tendsto_pi_nhds.mp (tendsto_cesaroPartialMatrixZero hQ) s) s').mul_const (r s')

/-- If $Q$ is row-stochastic and $\tau : S \to \mathbb{R}$ is strictly positive ($\forall s',
0 < \tau(s')$), then $[Q^* \tau](s) > 0$ for every state $s \in S$. -/
theorem cesaroLimitMatrix_mulVec_pos {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    {τ : S → ℝ} (hτ : ∀ s', 0 < τ s') (s : S) :
    0 < (cesaroLimitMatrix Q *ᵥ τ) s := by
  have hQst := isStochasticMatrix_cesaroLimitMatrix hQ
  have : Nonempty S := ⟨s⟩
  obtain ⟨s₀, _, hs₀⟩ := exists_mem_eq_inf' univ_nonempty τ
  have hmin_pos : 0 < univ.inf' univ_nonempty τ := hs₀ ▸ hτ s₀
  calc
    0 < univ.inf' univ_nonempty τ := hmin_pos
    _ = (∑ s' : S, cesaroLimitMatrix Q s s') * univ.inf' univ_nonempty τ := by
        rw [hQst.row_sum s, one_mul]
    _ = ∑ s' : S, cesaroLimitMatrix Q s s' * univ.inf' univ_nonempty τ := sum_mul _ _ _
    _ ≤ ∑ s' : S, cesaroLimitMatrix Q s s' * τ s' := sum_le_sum fun s' _ ↦
        mul_le_mul_of_nonneg_left (inf'_le τ (mem_univ s')) (hQst.nonneg s s')
    _ = (cesaroLimitMatrix Q *ᵥ τ) s := rfl

/-- **Ratio Cesàro convergence** (`main.tex`, lines 189–220):
for any row-stochastic matrix $Q$, reward vector $r : S \to \mathbb{R}$, and strictly positive
expected sojourn time vector $\tau : S \to \mathbb{R}$,
$$\lim_{n \to \infty} \frac{\sum_{m=0}^{n-1} [Q^m r](s)}{\sum_{m=0}^{n-1} [Q^m \tau](s)} =
  \frac{[Q^* r](s)}{[Q^* \tau](s)}.$$ -/
theorem tendsto_cesaro_ratio {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    (r : S → ℝ) {τ : S → ℝ} (hτ : ∀ s', 0 < τ s') (s : S) :
    Tendsto
      (fun n : ℕ ↦
        (∑ m ∈ Finset.range n, ((Q ^ m) *ᵥ r) s) /
          (∑ m ∈ Finset.range n, ((Q ^ m) *ᵥ τ) s))
      atTop
      (𝓝 (((cesaroLimitMatrix Q *ᵥ r) s) / ((cesaroLimitMatrix Q *ᵥ τ) s))) := by
  have hdiv : Tendsto
      (fun n : ℕ ↦
        ((n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, ((Q ^ m) *ᵥ r) s) /
          ((n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, ((Q ^ m) *ᵥ τ) s))
      atTop
      (𝓝 (((cesaroLimitMatrix Q *ᵥ r) s) / ((cesaroLimitMatrix Q *ᵥ τ) s))) :=
    (tendsto_cesaro_mulVec hQ r s).div (tendsto_cesaro_mulVec hQ τ s)
      (cesaroLimitMatrix_mulVec_pos hQ hτ s).ne'
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  exact mul_div_mul_left _ _ hn0

/-- **Limiting ratio average `liminf` identity** (`main.tex`,
lines 189 and 219): under strictly positive expected sojourn times $\tau > 0$, the `Filter.liminf`
of the cumulative reward-to-time ratio equals $\frac{[Q^* r](s)}{[Q^* \tau](s)}$. -/
theorem liminf_cesaro_ratio_eq {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    (r : S → ℝ) {τ : S → ℝ} (hτ : ∀ s', 0 < τ s') (s : S) :
    liminf
      (fun n : ℕ ↦
        (∑ m ∈ Finset.range n, ((Q ^ m) *ᵥ r) s) /
          (∑ m ∈ Finset.range n, ((Q ^ m) *ᵥ τ) s))
      atTop =
      ((cesaroLimitMatrix Q *ᵥ r) s) / ((cesaroLimitMatrix Q *ᵥ τ) s) :=
  (tendsto_cesaro_ratio hQ r hτ s).liminf_eq

/-- **Algebraic verification certificate for $Q^*$**: if $Q$ is row-stochastic, $M Q = M$, and
$B (1 - Q) = 1 - M$ for some matrix $B$, then `cesaroLimitMatrix Q = M`. -/
theorem cesaroLimitMatrix_eq_of_mul_eq_of_sub_eq {Q M B : Matrix S S ℝ}
    (hQ : IsStochasticMatrix Q) (hMQ : M * Q = M) (hB : B * (1 - Q) = 1 - M) :
    cesaroLimitMatrix Q = M := by
  have hM_pow : ∀ k : ℕ, M * Q ^ k = M := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mul_assoc, ih, hMQ]
  have hM_aeval : ∀ p : ℝ[X], M * aeval Q p = p.eval 1 • M := by
    intro p
    induction p using Polynomial.induction_on with
    | C a => simp [Algebra.algebraMap_eq_smul_one]
    | add p q hp hq => simp [map_add, Matrix.mul_add, hp, hq, add_smul]
    | monomial n a _ =>
      have hpow : aeval Q (C a * X ^ (n + 1)) = a • (Q ^ (n + 1)) := by
        simp [Algebra.algebraMap_eq_smul_one]
      rw [hpow, Matrix.mul_smul, hM_pow (n + 1)]
      simp
  have hMQst : M * cesaroLimitMatrix Q = M := by
    rw [cesaroLimitMatrix_def, Matrix.mul_smul, lazariQuotientMatrix_def, hM_aeval, smul_smul,
      inv_mul_cancel₀ (lazariQuotientPoly_eval_one_ne_zero Q), one_smul]
  have h1Qst : (1 - Q) * cesaroLimitMatrix Q = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, mul_cesaroLimitMatrix hQ, sub_self]
  have h1M : (1 - M) * cesaroLimitMatrix Q = 0 := by
    rw [← hB, Matrix.mul_assoc, h1Qst, Matrix.mul_zero]
  rw [Matrix.sub_mul, Matrix.one_mul, hMQst, sub_eq_zero] at h1M
  exact h1M

end RatioLimitsAndCertificate

end Papers.arxiv_2201_00179
