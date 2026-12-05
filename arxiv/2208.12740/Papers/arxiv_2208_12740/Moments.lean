module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadeem Rao, Mamta Rani, Adem Kiliçman,
   Pradeep Malik, Mohammad Ayman-Mursaleen, "Blending type Approximations by Kantorovich variant
   of $\alpha$-Schurer operators", arXiv:2208.12740 (v1), https://arxiv.org/abs/2208.12740.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12740.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Basic Moment Estimates for $\alpha$-Bernstein–Schurer and Kantorovich Operators

Exact raw moments of orders $0, 1, 2$ for the $\lambda$-Bernstein–Schurer operators
$\Psi_{n,\nu,\lambda}$ (Lemma 2.1), their classical Kantorovich variant
$\Psi_{n,\nu,\lambda}^*$ (Lemma 2.2), and the $\rho$-Kantorovich operators
$K_{n,q,\lambda}^\rho$ (Lemma 2.3, repaired), together with exact central moments of orders
$1$ and $2$ (Lemma 2.4, repaired), a sum-of-squares decomposition yielding strict positivity of
the second central moment on $[0, 1]$, uniform $O(n^{-1})$ upper bounds on $[0, 1]$, and
endpoint evaluations at $u = 0$ and $u = 1$.

## Main declarations
- `schurerOp_e0`, `schurerOp_e1`, `schurerOp_e2`: exact moments of $\Psi_{n,\nu,\lambda}$
  (Lemma 2.1).
- `schurerKantorovichClassicOp_e0`, `schurerKantorovichClassicOp_e1`,
  `schurerKantorovichClassicOp_e2`: exact moments of $\Psi_{n,\nu,\lambda}^*$
  (Lemma 2.2, first `\label{lem1.2}`).
- `schurerKantorovichOp_e0`, `schurerKantorovichOp_e1`, `schurerKantorovichOp_e2`:
  exact raw moments of $K_{n,q,\lambda}^\rho$ (repaired Lemma 2.3, second `\label{lem1.2}`).
- `schurerKantorovichPosMap_one`: $K_{n,q,\lambda}^\rho(1) = 1$ in $C([0, 1], \mathbb{R})$.
- `schurerKantorovichOp_centralMoment_one`, `schurerKantorovichOp_centralMoment_two`:
  exact central moments of $K_{n,q,\lambda}^\rho$ (repaired Lemma 2.4).
- `schurerKantorovichOp_centralMoment_two_eq_sos`,
  `schurerKantorovichOp_centralMoment_two_pos`,
  `schurerKantorovichOp_centralMoment_two_le`: sum-of-squares decomposition, strict positivity,
  and uniform $O(n^{-1})$ bound on $[0, 1]$.

## Source correspondence
- `Schurer_stancu_operators.tex` (`arXiv:2208.12740v1`):
  Section 2, Lemmas `\label{lem1.1}` (L218–225), `\label{lem1.2}` (L227–235),
  second `\label{lem1.2}` (L237–249), and `\label{lem1.3}` (L250–262).

## Formalization Notes
- The paper's formulas for $K_{n,\lambda}^\rho(e_1; u)$, $K_{n,\lambda}^\rho(e_2; u)$
  (second `\label{lem1.2}`, L241–244) and the corresponding central moments (`\label{lem1.3}`,
  L253–256) omit the dependence on the Schurer shift $q$ and have discrepant coefficients;
  this module proves the exact repaired formulas, while `Papers/arxiv_2208_12740/Errata.lean`
  provides formal counterexamples to the printed formulas.
-/

public section

open Filter Set Finset BigOperators MeasureTheory

namespace Papers.arxiv_2208_12740

/-! ### Moments of $\Psi_{n,\nu,\lambda}$ -/

/-- Zeroth moment of the $\lambda$-Bernstein–Schurer operator $\Psi_{n,\nu,\lambda}$. -/
theorem schurerOp_e0 {n ν : ℕ} (hN : 2 ≤ n + ν) (lam u : ℝ) :
    schurerOp n ν lam (fun _ ↦ 1) u = 1 := by
  rw [schurerOp_def]
  simp [sum_alphaSchurerBasis hN lam u]

/-- First moment of the $\lambda$-Bernstein–Schurer operator:
$\Psi_{n,\nu,\lambda}(e_1; u) = u + \frac{\nu}{n} u$. -/
theorem schurerOp_e1 {n ν : ℕ} (hn : n ≠ 0) (hN : 2 ≤ n + ν) (lam u : ℝ) :
    schurerOp n ν lam (fun s ↦ s) u = u + ((ν : ℝ) / n) * u := by
  rw [schurerOp_def]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  calc
    ∑ k ∈ range (n + ν + 1), (k : ℝ) / n * alphaSchurerBasis n ν k lam u
        = (1 / (n : ℝ)) * ∑ k ∈ range (n + ν + 1), (k : ℝ) * alphaSchurerBasis n ν k lam u := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (1 / (n : ℝ)) * (((n + ν : ℕ) : ℝ) * u) := by
          rw [sum_mul_alphaSchurerBasis hN lam u]
    _ = u + ((ν : ℝ) / n) * u := by
          push_cast
          field_simp [hn']

/-- Second moment of the $\lambda$-Bernstein–Schurer operator:
$\Psi_{n,\nu,\lambda}(e_2; u) = u^2 + \frac{(n + \nu + 2(1 - \lambda))(u - u^2)}{n^2} +
\frac{\nu(\nu + 2n) u^2}{n^2}$. -/
theorem schurerOp_e2 {n ν : ℕ} (hn : n ≠ 0) (hN : 2 ≤ n + ν) (lam u : ℝ) :
    schurerOp n ν lam (fun s ↦ s ^ 2) u =
      u ^ 2 + (((n : ℝ) + ν + 2 * (1 - lam)) * (u - u ^ 2)) / (n : ℝ) ^ 2 +
        (ν : ℝ) * ((ν : ℝ) + 2 * n) * u ^ 2 / (n : ℝ) ^ 2 := by
  rw [schurerOp_def]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  calc
    ∑ k ∈ range (n + ν + 1), ((k : ℝ) / n) ^ 2 * alphaSchurerBasis n ν k lam u
        = (1 / (n : ℝ) ^ 2) *
            ∑ k ∈ range (n + ν + 1), (k : ℝ) ^ 2 * alphaSchurerBasis n ν k lam u := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (1 / (n : ℝ) ^ 2) *
          (((n + ν : ℕ) : ℝ) ^ 2 * u ^ 2 +
            (((n + ν : ℕ) : ℝ) + 2 * (1 - lam)) * u * (1 - u)) := by
          rw [sum_sq_mul_alphaSchurerBasis hN lam u]
    _ = u ^ 2 + (((n : ℝ) + ν + 2 * (1 - lam)) * (u - u ^ 2)) / (n : ℝ) ^ 2 +
          (ν : ℝ) * ((ν : ℝ) + 2 * n) * u ^ 2 / (n : ℝ) ^ 2 := by
          push_cast
          field_simp [hn']
          ring

/-! ### Moments of $\Psi_{n,\nu,\lambda}^*$ -/

/-- Zeroth moment of the classical Kantorovich $\lambda$-Bernstein–Schurer operator
$\Psi_{n,\nu,\lambda}^*$. -/
theorem schurerKantorovichClassicOp_e0 {n ν : ℕ} (hN : 2 ≤ n + ν) (lam u : ℝ) :
    schurerKantorovichClassicOp n ν lam (fun _ ↦ 1) u = 1 := by
  rw [schurerKantorovichClassicOp_def]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hint : ∀ k : ℕ,
      ∫ _ in ((k : ℝ) / ((n : ℝ) + 1))..(((k : ℝ) + 1) / ((n : ℝ) + 1)), (1 : ℝ) =
        1 / ((n : ℝ) + 1) := fun k ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    field_simp [hn1]
    ring
  simp_rw [hint]
  calc
    ((n : ℝ) + 1) * ∑ k ∈ range (n + ν + 1), alphaSchurerBasis n ν k lam u * (1 / ((n : ℝ) + 1))
        = ∑ k ∈ range (n + ν + 1), alphaSchurerBasis n ν k lam u := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by field_simp [hn1]
    _ = 1 := sum_alphaSchurerBasis hN lam u

/-- First moment of the classical Kantorovich $\lambda$-Bernstein–Schurer operator:
$\Psi_{n,\nu,\lambda}^*(e_1; u) = \frac{n + \nu}{n + 1} u + \frac{1}{2(n + 1)}$. -/
theorem schurerKantorovichClassicOp_e1 {n ν : ℕ} (hN : 2 ≤ n + ν) (lam u : ℝ) :
    schurerKantorovichClassicOp n ν lam (fun s ↦ s) u =
      (((n : ℝ) + ν) / ((n : ℝ) + 1)) * u + 1 / (2 * ((n : ℝ) + 1)) := by
  rw [schurerKantorovichClassicOp_def]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hint : ∀ k : ℕ,
      ((n : ℝ) + 1) *
        ∫ s in ((k : ℝ) / ((n : ℝ) + 1))..(((k : ℝ) + 1) / ((n : ℝ) + 1)), s =
        ((k : ℝ) + 1 / 2) / ((n : ℝ) + 1) := fun k ↦ by
    rw [integral_id]
    field_simp [hn1]
    ring
  calc
    ((n : ℝ) + 1) *
        ∑ k ∈ range (n + ν + 1),
          alphaSchurerBasis n ν k lam u *
            ∫ s in ((k : ℝ) / ((n : ℝ) + 1))..(((k : ℝ) + 1) / ((n : ℝ) + 1)), s
        = ∑ k ∈ range (n + ν + 1),
            alphaSchurerBasis n ν k lam u * (((k : ℝ) + 1 / 2) / ((n : ℝ) + 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← mul_assoc, mul_comm ((n : ℝ) + 1), mul_assoc, hint k]
    _ = (1 / ((n : ℝ) + 1)) *
          (∑ k ∈ range (n + ν + 1), (k : ℝ) * alphaSchurerBasis n ν k lam u) +
        (1 / (2 * ((n : ℝ) + 1))) *
          (∑ k ∈ range (n + ν + 1), alphaSchurerBasis n ν k lam u) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by field_simp [hn1]
    _ = (((n : ℝ) + ν) / ((n : ℝ) + 1)) * u + 1 / (2 * ((n : ℝ) + 1)) := by
          rw [sum_mul_alphaSchurerBasis hN lam u, sum_alphaSchurerBasis hN lam u]
          push_cast
          field_simp [hn1]

/-- Second moment of the classical Kantorovich $\lambda$-Bernstein–Schurer operator
$\Psi_{n,\nu,\lambda}^*$. -/
theorem schurerKantorovichClassicOp_e2 {n ν : ℕ} (hN : 2 ≤ n + ν) (lam u : ℝ) :
    schurerKantorovichClassicOp n ν lam (fun s ↦ s ^ 2) u =
      ((n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2 -
          ((n : ℝ) + ν + 2 * (1 - lam)) / ((n : ℝ) + 1) ^ 2 +
          (ν : ℝ) * ((ν : ℝ) + 2 * n) / ((n : ℝ) + 1) ^ 2) * u ^ 2 +
        (((n : ℝ) + ν + 2 * (1 - lam)) / ((n : ℝ) + 1) ^ 2 +
          ((n : ℝ) + ν) / ((n : ℝ) + 1) ^ 2) * u +
        1 / (3 * ((n : ℝ) + 1) ^ 2) := by
  rw [schurerKantorovichClassicOp_def]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hint : ∀ k : ℕ,
      ((n : ℝ) + 1) *
        ∫ s in ((k : ℝ) / ((n : ℝ) + 1))..(((k : ℝ) + 1) / ((n : ℝ) + 1)), s ^ 2 =
        ((k : ℝ) ^ 2 + (k : ℝ) + 1 / 3) / ((n : ℝ) + 1) ^ 2 := fun k ↦ by
    rw [integral_pow]
    have hcube : (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ 3 - ((k : ℝ) / ((n : ℝ) + 1)) ^ 3 =
        (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) / ((n : ℝ) + 1) ^ 3 := by
      field_simp [hn1]; ring
    rw [show (2 + 1 : ℕ) = 3 by rfl]
    push_cast
    rw [hcube]
    field_simp [hn1]
    ring
  calc
    ((n : ℝ) + 1) *
        ∑ k ∈ range (n + ν + 1),
          alphaSchurerBasis n ν k lam u *
            ∫ s in ((k : ℝ) / ((n : ℝ) + 1))..(((k : ℝ) + 1) / ((n : ℝ) + 1)), s ^ 2
        = ∑ k ∈ range (n + ν + 1),
            alphaSchurerBasis n ν k lam u *
              (((k : ℝ) ^ 2 + (k : ℝ) + 1 / 3) / ((n : ℝ) + 1) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← mul_assoc, mul_comm ((n : ℝ) + 1), mul_assoc, hint k]
    _ = (1 / ((n : ℝ) + 1) ^ 2) *
          (∑ k ∈ range (n + ν + 1), (k : ℝ) ^ 2 * alphaSchurerBasis n ν k lam u) +
        (1 / ((n : ℝ) + 1) ^ 2) *
          (∑ k ∈ range (n + ν + 1), (k : ℝ) * alphaSchurerBasis n ν k lam u) +
        (1 / (3 * ((n : ℝ) + 1) ^ 2)) *
          (∑ k ∈ range (n + ν + 1), alphaSchurerBasis n ν k lam u) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by field_simp [hn1]
    _ = ((n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2 -
            ((n : ℝ) + ν + 2 * (1 - lam)) / ((n : ℝ) + 1) ^ 2 +
            (ν : ℝ) * ((ν : ℝ) + 2 * n) / ((n : ℝ) + 1) ^ 2) * u ^ 2 +
          (((n : ℝ) + ν + 2 * (1 - lam)) / ((n : ℝ) + 1) ^ 2 +
            ((n : ℝ) + ν) / ((n : ℝ) + 1) ^ 2) * u +
          1 / (3 * ((n : ℝ) + 1) ^ 2) := by
          rw [sum_sq_mul_alphaSchurerBasis hN lam u, sum_mul_alphaSchurerBasis hN lam u,
            sum_alphaSchurerBasis hN lam u]
          push_cast
          field_simp [hn1]
          ring

/-! ### Auxiliary Power Integrals for $K_{n,q,\lambda}^\rho$ -/

private lemma integral_kantorovich_node_one (n i : ℕ) {rho : ℝ} (hrho : 0 < rho) :
    ∫ t in (0 : ℝ)..1, (((i : ℝ) + t ^ rho) / ((n : ℝ) + 1)) =
      ((i : ℝ) + 1 / (rho + 1)) / ((n : ℝ) + 1) := by
  have hc : ContinuousOn (fun t : ℝ ↦ t ^ rho) (Set.Icc 0 1) := fun t _ ↦
    (Real.continuousAt_rpow_const t rho (Or.inr hrho.le)).continuousWithinAt
  have hpow : IntervalIntegrable (fun t : ℝ ↦ t ^ rho) volume 0 1 :=
    hc.intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add intervalIntegrable_const hpow,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
    integral_rpow_unit hrho.le]

private lemma integral_kantorovich_node_two (n i : ℕ) {rho : ℝ} (hrho : 0 < rho) :
    ∫ t in (0 : ℝ)..1, (((i : ℝ) + t ^ rho) / ((n : ℝ) + 1)) ^ 2 =
      ((i : ℝ) ^ 2 + 2 * (i : ℝ) / (rho + 1) + 1 / (2 * rho + 1)) / ((n : ℝ) + 1) ^ 2 := by
  have hc1 : ContinuousOn (fun t : ℝ ↦ t ^ rho) (Set.Icc 0 1) := fun t _ ↦
    (Real.continuousAt_rpow_const t rho (Or.inr hrho.le)).continuousWithinAt
  have hc2 : ContinuousOn (fun t : ℝ ↦ t ^ (2 * rho)) (Set.Icc 0 1) := fun t _ ↦
    (Real.continuousAt_rpow_const t (2 * rho) (Or.inr (by linarith))).continuousWithinAt
  have hpow1 : IntervalIntegrable (fun t : ℝ ↦ t ^ rho) volume 0 1 :=
    hc1.intervalIntegrable_of_Icc zero_le_one
  have hpow2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (2 * rho)) volume 0 1 :=
    hc2.intervalIntegrable_of_Icc zero_le_one
  have hexpand : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      (((i : ℝ) + t ^ rho) / ((n : ℝ) + 1)) ^ 2 =
        ((i : ℝ) ^ 2 + (2 * (i : ℝ)) * t ^ rho + t ^ (2 * rho)) / ((n : ℝ) + 1) ^ 2 := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hsq : (t ^ rho) ^ 2 = t ^ (2 * rho) := by
      rw [← Real.rpow_natCast (t ^ rho) 2, ← Real.rpow_mul ht.1, mul_comm]
      norm_num
    rw [div_pow, add_sq, hsq]
  rw [intervalIntegral.integral_congr hexpand, intervalIntegral.integral_div,
    intervalIntegral.integral_add
      (intervalIntegrable_const.add (hpow1.const_mul (2 * (i : ℝ)))) hpow2,
    intervalIntegral.integral_add intervalIntegrable_const (hpow1.const_mul (2 * (i : ℝ))),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
    intervalIntegral.integral_const_mul, integral_rpow_unit hrho.le,
    integral_rpow_unit (by linarith : 0 ≤ 2 * rho)]
  ring

/-! ### Raw Moments of $K_{n,q,\lambda}^\rho$ -/

/-- Zeroth raw moment of the Kantorovich $\alpha$-Schurer operator $K_{n,q,\lambda}^\rho$. -/
theorem schurerKantorovichOp_e0 {n q : ℕ} (hN : 2 ≤ n + q) (lam rho u : ℝ) :
    schurerKantorovichOp n q lam rho (fun _ ↦ 1) u = 1 := by
  rw [schurerKantorovichOp_def]
  simp [sum_alphaSchurerBasis hN lam u]

/-- The bundled positive linear operator $K_{n,q,\lambda}^\rho$ preserves the constant function
$1$ on $[0, 1]$ whenever $n + q \ge 2$. -/
@[simp]
theorem schurerKantorovichPosMap_one {n q : ℕ} (hN : 2 ≤ n + q) {lam rho : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho) :
    schurerKantorovichPosMap n q lam rho hlam hrho 1 = 1 := by
  ext y
  rw [schurerKantorovichPosMap_apply]
  exact schurerKantorovichOp_e0 hN lam rho (y : ℝ)

/-- Exact first raw moment of $K_{n,q,\lambda}^\rho$:
$K_{n,q,\lambda}^\rho(e_1; u) = \frac{n + q}{n + 1} u + \frac{1}{(\rho + 1)(n + 1)}$. -/
theorem schurerKantorovichOp_e1 {n q : ℕ} (hN : 2 ≤ n + q) {rho : ℝ} (hrho : 0 < rho)
    (lam u : ℝ) :
    schurerKantorovichOp n q lam rho (fun s ↦ s) u =
      (((n : ℝ) + q) / ((n : ℝ) + 1)) * u + 1 / ((rho + 1) * ((n : ℝ) + 1)) := by
  rw [schurerKantorovichOp_def]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hr1 : rho + 1 ≠ 0 := by linarith
  simp_rw [integral_kantorovich_node_one n _ hrho]
  calc
    ∑ i ∈ range (n + q + 1),
        alphaSchurerBasis n q i lam u * (((i : ℝ) + 1 / (rho + 1)) / ((n : ℝ) + 1))
        = (1 / ((n : ℝ) + 1)) *
            (∑ i ∈ range (n + q + 1), (i : ℝ) * alphaSchurerBasis n q i lam u) +
          (1 / ((rho + 1) * ((n : ℝ) + 1))) *
            (∑ i ∈ range (n + q + 1), alphaSchurerBasis n q i lam u) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by field_simp [hn1, hr1]
    _ = (((n : ℝ) + q) / ((n : ℝ) + 1)) * u + 1 / ((rho + 1) * ((n : ℝ) + 1)) := by
          rw [sum_mul_alphaSchurerBasis hN lam u, sum_alphaSchurerBasis hN lam u]
          push_cast
          field_simp [hn1, hr1]

/-- Exact second raw moment of $K_{n,q,\lambda}^\rho$. -/
theorem schurerKantorovichOp_e2 {n q : ℕ} (hN : 2 ≤ n + q) {rho : ℝ} (hrho : 0 < rho)
    (lam u : ℝ) :
    schurerKantorovichOp n q lam rho (fun s ↦ s ^ 2) u =
      (((n : ℝ) + q) ^ 2 - ((n : ℝ) + q) - 2 * (1 - lam)) / ((n : ℝ) + 1) ^ 2 * u ^ 2 +
        ((((n : ℝ) + q) + 2 * (1 - lam)) / ((n : ℝ) + 1) ^ 2 +
          2 * ((n : ℝ) + q) / ((rho + 1) * ((n : ℝ) + 1) ^ 2)) * u +
        1 / ((2 * rho + 1) * ((n : ℝ) + 1) ^ 2) := by
  rw [schurerKantorovichOp_def]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hr1 : rho + 1 ≠ 0 := by linarith
  have hr2 : 2 * rho + 1 ≠ 0 := by linarith
  simp_rw [integral_kantorovich_node_two n _ hrho]
  calc
    ∑ i ∈ range (n + q + 1),
        alphaSchurerBasis n q i lam u *
          (((i : ℝ) ^ 2 + 2 * (i : ℝ) / (rho + 1) + 1 / (2 * rho + 1)) / ((n : ℝ) + 1) ^ 2)
        = (1 / ((n : ℝ) + 1) ^ 2) *
            (∑ i ∈ range (n + q + 1), (i : ℝ) ^ 2 * alphaSchurerBasis n q i lam u) +
          (2 / ((rho + 1) * ((n : ℝ) + 1) ^ 2)) *
            (∑ i ∈ range (n + q + 1), (i : ℝ) * alphaSchurerBasis n q i lam u) +
          (1 / ((2 * rho + 1) * ((n : ℝ) + 1) ^ 2)) *
            (∑ i ∈ range (n + q + 1), alphaSchurerBasis n q i lam u) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by field_simp [hn1, hr1, hr2]
    _ = (((n : ℝ) + q) ^ 2 - ((n : ℝ) + q) - 2 * (1 - lam)) / ((n : ℝ) + 1) ^ 2 * u ^ 2 +
          ((((n : ℝ) + q) + 2 * (1 - lam)) / ((n : ℝ) + 1) ^ 2 +
            2 * ((n : ℝ) + q) / ((rho + 1) * ((n : ℝ) + 1) ^ 2)) * u +
          1 / ((2 * rho + 1) * ((n : ℝ) + 1) ^ 2) := by
          rw [sum_sq_mul_alphaSchurerBasis hN lam u, sum_mul_alphaSchurerBasis hN lam u,
            sum_alphaSchurerBasis hN lam u]
          push_cast
          field_simp [hn1, hr1, hr2]
          ring

/-! ### Central Moments of $K_{n,q,\lambda}^\rho$ -/

/-- Exact first central moment of $K_{n,q,\lambda}^\rho$:
$K_{n,q,\lambda}^\rho((s - u); u) = \frac{q - 1}{n + 1} u + \frac{1}{(\rho + 1)(n + 1)}$. -/
theorem schurerKantorovichOp_centralMoment_one {n q : ℕ} (hN : 2 ≤ n + q) {rho : ℝ}
    (hrho : 0 < rho) (lam u : ℝ) :
    schurerKantorovichOp n q lam rho (fun s ↦ s - u) u =
      ((q : ℝ) - 1) / ((n : ℝ) + 1) * u + 1 / ((rho + 1) * ((n : ℝ) + 1)) := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hr1 : rho + 1 ≠ 0 := by linarith
  have hlin : schurerKantorovichOp n q lam rho (fun s ↦ s - u) u =
      schurerKantorovichOp n q lam rho (fun s ↦ s) u -
        u * schurerKantorovichOp n q lam rho (fun _ ↦ 1) u := by
    rw [schurerKantorovichOp_def, schurerKantorovichOp_def, schurerKantorovichOp_def,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpow : IntervalIntegrable (fun t : ℝ ↦ ((i : ℝ) + t ^ rho) / ((n : ℝ) + 1)) volume 0 1 :=
      ((continuousOn_const.add fun t _ ↦
        (Real.continuousAt_rpow_const t rho (Or.inr hrho.le)).continuousWithinAt).div_const
        _).intervalIntegrable_of_Icc zero_le_one
    rw [intervalIntegral.integral_sub hpow intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_zero, one_mul]
    ring
  rw [hlin, schurerKantorovichOp_e1 hN hrho lam u, schurerKantorovichOp_e0 hN lam rho u]
  field_simp [hn1, hr1]
  ring

/-- Exact second central moment of $K_{n,q,\lambda}^\rho$. -/
theorem schurerKantorovichOp_centralMoment_two {n q : ℕ} (hN : 2 ≤ n + q) {rho : ℝ}
    (hrho : 0 < rho) (lam u : ℝ) :
    schurerKantorovichOp n q lam rho (fun s ↦ (s - u) ^ 2) u =
      (((q : ℝ) - 1) ^ 2 - ((n : ℝ) + q) - 2 * (1 - lam)) / ((n : ℝ) + 1) ^ 2 * u ^ 2 +
        ((((n : ℝ) + q) + 2 * (1 - lam)) / ((n : ℝ) + 1) ^ 2 +
          2 * ((q : ℝ) - 1) / ((rho + 1) * ((n : ℝ) + 1) ^ 2)) * u +
        1 / ((2 * rho + 1) * ((n : ℝ) + 1) ^ 2) := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hr1 : rho + 1 ≠ 0 := by linarith
  have hr2 : 2 * rho + 1 ≠ 0 := by linarith
  have hlin : schurerKantorovichOp n q lam rho (fun s ↦ (s - u) ^ 2) u =
      schurerKantorovichOp n q lam rho (fun s ↦ s ^ 2) u -
        2 * u * schurerKantorovichOp n q lam rho (fun s ↦ s) u +
        u ^ 2 * schurerKantorovichOp n q lam rho (fun _ ↦ 1) u := by
    rw [schurerKantorovichOp_def, schurerKantorovichOp_def, schurerKantorovichOp_def,
      schurerKantorovichOp_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : IntervalIntegrable (fun t : ℝ ↦ ((i : ℝ) + t ^ rho) / ((n : ℝ) + 1)) volume 0 1 :=
      ((continuousOn_const.add fun t _ ↦
        (Real.continuousAt_rpow_const t rho (Or.inr hrho.le)).continuousWithinAt).div_const
        _).intervalIntegrable_of_Icc zero_le_one
    have h2 : IntervalIntegrable
        (fun t : ℝ ↦ (((i : ℝ) + t ^ rho) / ((n : ℝ) + 1)) ^ 2) volume 0 1 :=
      (((continuousOn_const.add fun t _ ↦
        (Real.continuousAt_rpow_const t rho (Or.inr hrho.le)).continuousWithinAt).div_const
        _).pow 2).intervalIntegrable_of_Icc zero_le_one
    have hexp :
        (fun t : ℝ ↦ (((i : ℝ) + t ^ rho) / ((n : ℝ) + 1) - u) ^ 2) =
        fun t : ℝ ↦ (((i : ℝ) + t ^ rho) / ((n : ℝ) + 1)) ^ 2 -
          (2 * u) * (((i : ℝ) + t ^ rho) / ((n : ℝ) + 1)) + u ^ 2 := by
      ext t; ring
    rw [hexp, intervalIntegral.integral_add (h2.sub (h1.const_mul (2 * u)))
        intervalIntegrable_const,
      intervalIntegral.integral_sub h2 (h1.const_mul (2 * u)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_zero, one_mul]
    ring
  rw [hlin, schurerKantorovichOp_e2 hN hrho lam u, schurerKantorovichOp_e1 hN hrho lam u,
    schurerKantorovichOp_e0 hN lam rho u]
  field_simp [hn1, hr1, hr2]
  ring

/-- Sum-of-squares decomposition of the second central moment of $K_{n,q,\lambda}^\rho$. -/
theorem schurerKantorovichOp_centralMoment_two_eq_sos {n q : ℕ} (hN : 2 ≤ n + q) {rho : ℝ}
    (hrho : 0 < rho) (lam u : ℝ) :
    schurerKantorovichOp n q lam rho (fun s ↦ (s - u) ^ 2) u =
      (((n : ℝ) + q) + 2 * (1 - lam)) / ((n : ℝ) + 1) ^ 2 * (u * (1 - u)) +
        (((q : ℝ) - 1) * u / ((n : ℝ) + 1) + 1 / ((rho + 1) * ((n : ℝ) + 1))) ^ 2 +
        rho ^ 2 / ((2 * rho + 1) * (rho + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) := by
  rw [schurerKantorovichOp_centralMoment_two hN hrho lam u]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hr1 : rho + 1 ≠ 0 := by linarith
  have hr2 : 2 * rho + 1 ≠ 0 := by linarith
  field_simp [hn1, hr1, hr2]
  ring

/-- Strict positivity of the second central moment $K_{n,q,\lambda}^\rho(\psi_u^2; u) > 0$
for every $u \in [0, 1]$, $\lambda \in [0, 1]$, $\rho > 0$, and $n + q \ge 2$. -/
theorem schurerKantorovichOp_centralMoment_two_pos {n q : ℕ} (hN : 2 ≤ n + q) {lam rho u : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 < schurerKantorovichOp n q lam rho (fun s ↦ (s - u) ^ 2) u := by
  rw [schurerKantorovichOp_centralMoment_two_eq_sos hN hrho lam u]
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  have hu0 : 0 ≤ u := hu.1
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have ht1 : 0 ≤ (((n : ℝ) + q) + 2 * (1 - lam)) / ((n : ℝ) + 1) ^ 2 * (u * (1 - u)) :=
    mul_nonneg (div_nonneg (by positivity) (sq_nonneg _)) (mul_nonneg hu0 h1u)
  have ht2 : 0 ≤ (((q : ℝ) - 1) * u / ((n : ℝ) + 1) + 1 / ((rho + 1) * ((n : ℝ) + 1))) ^ 2 :=
    sq_nonneg _
  have ht3 : 0 < rho ^ 2 / ((2 * rho + 1) * (rho + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) := by
    positivity
  linarith

/-- Uniform $O(n^{-1})$ upper bound on the second central moment over $u \in [0, 1]$. -/
theorem schurerKantorovichOp_centralMoment_two_le {n q : ℕ} (hN : 2 ≤ n + q) {lam rho u : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    schurerKantorovichOp n q lam rho (fun s ↦ (s - u) ^ 2) u ≤
      (((n : ℝ) + q + 2) / 4 + ((q : ℝ) + 2) ^ 2 + 1) / ((n : ℝ) + 1) ^ 2 := by
  rw [schurerKantorovichOp_centralMoment_two_eq_sos hN hrho lam u]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hu1 : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have h1lam : 1 - lam ≤ 1 := by linarith [hlam.1]
  have ht1 : (((n : ℝ) + q) + 2 * (1 - lam)) / ((n : ℝ) + 1) ^ 2 * (u * (1 - u)) ≤
      ((n : ℝ) + q + 2) / 4 / ((n : ℝ) + 1) ^ 2 := by
    have hnum : ((n : ℝ) + q) + 2 * (1 - lam) ≤ (n : ℝ) + q + 2 := by linarith
    have hmul : (((n : ℝ) + q) + 2 * (1 - lam)) * (u * (1 - u)) ≤
        ((n : ℝ) + q + 2) * (1 / 4) := by
      have hnn1 : 0 ≤ u * (1 - u) := mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
      have hnn2 : 0 ≤ (n : ℝ) + q + 2 := by positivity
      exact mul_le_mul hnum hu1 hnn1 hnn2
    have hdiv := div_le_div_of_nonneg_right hmul (sq_nonneg ((n : ℝ) + 1))
    linarith [show (((n : ℝ) + q) + 2 * (1 - lam)) / ((n : ℝ) + 1) ^ 2 * (u * (1 - u)) =
      (((n : ℝ) + q) + 2 * (1 - lam)) * (u * (1 - u)) / ((n : ℝ) + 1) ^ 2 by ring,
      show ((n : ℝ) + q + 2) * (1 / 4) / ((n : ℝ) + 1) ^ 2 =
        ((n : ℝ) + q + 2) / 4 / ((n : ℝ) + 1) ^ 2 by ring]
  have ht2 : (((q : ℝ) - 1) * u / ((n : ℝ) + 1) + 1 / ((rho + 1) * ((n : ℝ) + 1))) ^ 2 ≤
      ((q : ℝ) + 2) ^ 2 / ((n : ℝ) + 1) ^ 2 := by
    have habs : |((q : ℝ) - 1) * u + 1 / (rho + 1)| ≤ (q : ℝ) + 2 := by
      have hq1 : |((q : ℝ) - 1)| ≤ (q : ℝ) + 1 := by
        rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) q]
      have hqu : |((q : ℝ) - 1) * u| ≤ (q : ℝ) + 1 := by
        rw [abs_mul, abs_of_nonneg hu.1]
        exact (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)).trans (by linarith)
      have hinv : |1 / (rho + 1)| ≤ 1 := by
        rw [abs_of_pos (by positivity : 0 < 1 / (rho + 1)), div_le_one (by linarith)]
        linarith
      exact (abs_add_le _ _).trans (by linarith)
    have hsq : (((q : ℝ) - 1) * u + 1 / (rho + 1)) ^ 2 ≤ ((q : ℝ) + 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have heq : (((q : ℝ) - 1) * u / ((n : ℝ) + 1) + 1 / ((rho + 1) * ((n : ℝ) + 1))) ^ 2 =
        (((q : ℝ) - 1) * u + 1 / (rho + 1)) ^ 2 / ((n : ℝ) + 1) ^ 2 := by
      field_simp [hn1.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right hsq (sq_nonneg ((n : ℝ) + 1))
  have ht3 : rho ^ 2 / ((2 * rho + 1) * (rho + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) ≤
      1 / ((n : ℝ) + 1) ^ 2 := by
    have hrat : rho ^ 2 / ((2 * rho + 1) * (rho + 1) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have hmul := div_le_div_of_nonneg_right hrat (sq_nonneg ((n : ℝ) + 1))
    rw [div_div] at hmul
    exact hmul
  linarith [show (((n : ℝ) + q + 2) / 4 + ((q : ℝ) + 2) ^ 2 + 1) / ((n : ℝ) + 1) ^ 2 =
    ((n : ℝ) + q + 2) / 4 / ((n : ℝ) + 1) ^ 2 + ((q : ℝ) + 2) ^ 2 / ((n : ℝ) + 1) ^ 2 +
      1 / ((n : ℝ) + 1) ^ 2 by ring]

/-! ### Endpoint Evaluations of $K_{n,q,\lambda}^\rho$ -/

/-- Endpoint evaluation at $y = 0$: only the $i = 0$ term contributes. -/
theorem schurerKantorovichOp_at_zero (m q : ℕ) (lam rho : ℝ) (f : ℝ → ℝ) :
    schurerKantorovichOp m q lam rho f 0 =
      ∫ t in (0 : ℝ)..1, f (t ^ rho / ((m : ℝ) + 1)) := by
  rw [schurerKantorovichOp_def]
  simp_rw [alphaSchurerBasis_at_zero]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

/-- Endpoint evaluation at $y = 1$: only the $i = m + q$ term contributes. -/
theorem schurerKantorovichOp_at_one {m q : ℕ} (hN : 2 ≤ m + q) (lam rho : ℝ) (f : ℝ → ℝ) :
    schurerKantorovichOp m q lam rho f 1 =
      ∫ t in (0 : ℝ)..1, f ((((m + q : ℕ) : ℝ) + t ^ rho) / ((m : ℝ) + 1)) := by
  rw [schurerKantorovichOp_def]
  rw [Finset.sum_eq_single (m + q)]
  · simp [alphaSchurerBasis_at_one hN le_rfl lam]
  · intro i hi hne
    have hle : i ≤ m + q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp [alphaSchurerBasis_at_one hN hle lam, hne]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

end Papers.arxiv_2208_12740
