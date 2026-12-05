module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Raymond Cheng and Christopher Felder,
"On Interpolation by Functions in \ell_A^p", arXiv:2210.05823 (v1),
https://arxiv.org/abs/2210.05823. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2210_05823.NonlinearGramian

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Erratum Counterexamples, Fixed-Point Converses, and Truncation Norm Limits in $\ell^p_A$

Section 5B (`\label{matrix-analysis}`, lines 857--1085: counterexamples to printed Lemma 5.2,
Theorem 5.6, and Proposition 5.7 `\label{tomatosoup}`) of Raymond Cheng and Christopher Felder,
*On Interpolation by Functions in $\ell_A^p$* (`arXiv:2210.05823v1`), formalized under standard
Lean axioms.

## Main declarations

* `LpAnalytic.exists_not_mem_ball_pairing_eq_opNorm_finPsiOp`,
  `LpAnalytic.finPsiTranspose_qNorm_ne_opNorm_of_extremal`,
  `LpAnalytic.exists_finPsiTranspose_qNorm_ne_opNorm`: explicit counterexamples showing both errors
  in printed Lemma 5.2 (`arXiv:2210.05823v1`, lines 857--865).
* `LpAnalytic.extremal_of_fixedPointA`, `LpAnalytic.extremal_of_fixedPointB`: Theorem 5.6
  (fixed-point converses for `\eqref{fixpta}` and `\eqref{fixptb}`).
* `LpAnalytic.kernelSynthOp`, `LpAnalytic.monotone_norm_finPsiOp`,
  `LpAnalytic.tendsto_norm_finPsiOp_of_isUpperKernelBounded`,
  `LpAnalytic.tendsto_norm_finPsiOp_atTop_of_not_isUpperKernelBounded`: Proposition 5.7.

## Source correspondence

* `Cheng_Felder_Interpolation.tex`, Section 5B (`\label{previouslemma}`, Theorem 5.6,
  Proposition 5.7 `\label{tomatosoup}`, lines 857--1085).

## Formalization Notes

* **Lemma 5.2 (`\label{previouslemma}`, `arXiv:2210.05823v1`, lines 857--865)**: Printed Lemma
  5.2 claims $\tilde{b} \in \ell^q_A$ and $\|\Psi^T \tilde{b}\|_q = \|\Psi\|$, both false for
  $p \neq 2$ (`exists_not_mem_ball_pairing_eq_opNorm_finPsiOp`,
  `exists_finPsiTranspose_qNorm_ne_opNorm`).
-/

public section

namespace Papers.arxiv_2210_05823

open Complex Filter Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

namespace LpAnalytic

private lemma piLp_norm_eq_sum_tr {r : ℝ} (hr : 0 < r) {n : ℕ}
    (a : PiLp (ENNReal.ofReal r) (fun _ : Fin (n + 1) ↦ ℂ)) :
    ‖a‖ = (∑ k : Fin (n + 1), ‖a k‖ ^ r) ^ (1 / r) := by
  have ht : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr.le
  have h := PiLp.norm_eq_sum (ht.symm ▸ hr) a; rwa [ht] at h

private lemma piLp_norm_rpow_eq_sum_tr {r : ℝ} (hr : 0 < r) {n : ℕ}
    (a : PiLp (ENNReal.ofReal r) (fun _ : Fin (n + 1) ↦ ℂ)) :
    ‖a‖ ^ r = ∑ k : Fin (n + 1), ‖a k‖ ^ r := by
  rw [piLp_norm_eq_sum_tr hr a, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg (norm_nonneg _) r), one_div_mul_cancel hr.ne', Real.rpow_one]

private lemma weight_pos_tr {q : ℝ} (hq : 0 < q) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    0 < (1 - ‖ζ‖ ^ q) ^ (1 / q) :=
  Real.rpow_pos_of_pos (sub_pos.mpr (Real.rpow_lt_one (norm_nonneg ζ)
    (mem_ball_zero_iff.mp hζ) hq)) _

private lemma rpow_eq_one_of_nonneg {x r : ℝ} (hx : 0 ≤ x) (hr : r ≠ 0) (h : x ^ r = 1) :
    x = 1 :=
  (Real.rpow_left_inj hx zero_le_one hr).mp (h.trans (Real.one_rpow r).symm)

section Lemma52Counterexamples

/-- **Counterexample 1 to printed Lemma 5.2 (`arXiv:2210.05823v1`, lines 857--865)**:
for every $2 < p < \infty$ (so $1 < q < 2$), taking $n = 0$ and $z_0 = 1 / 2$ gives
$\|\Psi\| = 1$, yet for every unit vector $a \in \ell^q(\mathrm{Fin}\,1)$ and every unit vector
$b \in \ell^q_A$ (in place of $\ell^p_A$), both $|\langle b, \Psi a \rangle| < \|\Psi\|$ and
$\|(1 - |z_0|^q)^{1/q} b(z_0)\|_q < \|\Psi\|$ hold strictly. -/
theorem exists_not_mem_ball_pairing_eq_opNorm_finPsiOp {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (hp2 : 2 < p) :
    ∃ (n : ℕ) (z : ℕ → ℂ) (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1),
      ‖finPsiOp q n z hz‖ = 1 ∧
        ∀ (a : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ)) (b : LpAnalytic q),
          ‖a‖ = 1 → ‖b‖ = 1 →
            ‖pairing b (finPsiOp q n z hz a)‖ < ‖finPsiOp q n z hz‖ ∧
              ‖(WithLp.equiv (ENNReal.ofReal q) (Fin (n + 1) → ℂ)).symm
                (fun k ↦ (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * b (z k))‖ <
                ‖finPsiOp q n z hz‖ := by
  let z : ℕ → ℂ := fun _ ↦ (1 / 2 : ℂ)
  have hz : ∀ k ≤ 0, z k ∈ ball (0 : ℂ) 1 := fun _ _ ↦ by
    rw [mem_ball_zero_iff]; simp [z]; norm_num
  have hnorm1 : ‖finPsiOp q 0 z hz‖ = 1 := le_antisymm
    (by simpa using norm_finPsiOp_le hpq 0 z hz) (one_le_norm_finPsiOp q 0 z hz)
  refine ⟨0, z, hz, hnorm1, fun a b ha hb ↦ ?_⟩
  have hqp : q < p := by
    have h1 : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
    have h2 : (2 : ℝ)⁻¹ < q⁻¹ := by have := inv_strictAnti₀ zero_lt_two hp2; linarith
    have hq2 : q < 2 := (inv_lt_inv₀ zero_lt_two hpq.symm.pos).mp h2
    linarith
  have hw_lt : (1 - (1 / 2 : ℝ) ^ q) ^ (1 / q) < (1 - (1 / 2 : ℝ) ^ p) ^ (1 / p) := by
    have hrpow : (1 / 2 : ℝ) ^ p < (1 / 2 : ℝ) ^ q :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hqp
    have hpos_q : 0 < 1 - (1 / 2 : ℝ) ^ q :=
      sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hpq.symm.pos)
    have hlt_one : 1 - (1 / 2 : ℝ) ^ q < 1 := by
      linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) q]
    exact (Real.rpow_lt_rpow_of_exponent_gt hpos_q hlt_one
      (one_div_lt_one_div_of_lt hpq.symm.pos hqp)).trans
      (Real.rpow_lt_rpow hpos_q.le (by linarith) (one_div_pos.mpr hpq.pos))
  have hwt_pos : 0 < (1 - ‖z 0‖ ^ q) ^ (1 / q) := weight_pos_tr hpq.symm.pos (hz 0 le_rfl)
  have hbz_le : ‖b (z 0)‖ ≤ 1 / (1 - (1 / 2 : ℝ) ^ p) ^ (1 / p) := by
    calc ‖b (z 0)‖ = ‖pairing b (evalKernel p (z 0) (hz 0 le_rfl))‖ := by rw [pairing_evalKernel]
      _ ≤ ‖b‖ * ‖evalKernel p (z 0) (hz 0 le_rfl)‖ := norm_pairing_le hpq.symm b _
      _ = 1 / (1 - (1 / 2 : ℝ) ^ p) ^ (1 / p) := by
          rw [hb, one_mul, norm_evalKernel, show ‖z 0‖ = 1 / 2 by simp [z]]
  have hprod_lt : (1 - ‖z 0‖ ^ q) ^ (1 / q) * ‖b (z 0)‖ < 1 := by
    have hpos_p : 0 < (1 - (1 / 2 : ℝ) ^ p) ^ (1 / p) :=
      Real.rpow_pos_of_pos (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hpq.pos)) _
    have hz0n : ‖z 0‖ = 1 / 2 := by simp [z]
    calc (1 - ‖z 0‖ ^ q) ^ (1 / q) * ‖b (z 0)‖
        ≤ (1 - (1 / 2 : ℝ) ^ q) ^ (1 / q) * (1 / (1 - (1 / 2 : ℝ) ^ p) ^ (1 / p)) := by
            rw [hz0n]; exact mul_le_mul_of_nonneg_left hbz_le (hz0n ▸ hwt_pos.le)
      _ = (1 - (1 / 2 : ℝ) ^ q) ^ (1 / q) / (1 - (1 / 2 : ℝ) ^ p) ^ (1 / p) := mul_one_div _ _
      _ < 1 := (div_lt_one hpos_p).mpr hw_lt
  have ha0 : ‖a 0‖ = 1 := rpow_eq_one_of_nonneg (norm_nonneg _) hpq.symm.pos.ne' <| by
    have h := piLp_norm_rpow_eq_sum_tr hpq.symm.pos a
    rw [ha, Real.one_rpow, Fin.sum_univ_one] at h; exact h.symm
  have hcol_norm : ‖(((1 - ‖z 0‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * b (z 0)‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg hwt_pos.le]; exact hprod_lt
  refine ⟨?_, ?_⟩
  · have hpsi_eq : finPsiOp q 0 z hz a = a 0 • (((1 - ‖z 0‖ ^ q) ^ (1 / q) : ℝ) •
        evalKernel q (z 0) (hz 0 le_rfl)) := by rw [finPsiOp_def, Fin.sum_univ_one]
    rw [hpsi_eq, pairing_smul_right, show (((1 - ‖z 0‖ ^ q) ^ (1 / q) : ℝ) •
      evalKernel q (z 0) (hz 0 le_rfl)) = ((((1 - ‖z 0‖ ^ q) ^ (1 / q) : ℝ) : ℂ) •
      evalKernel q (z 0) (hz 0 le_rfl)) from rfl, pairing_smul_right, pairing_evalKernel,
      norm_mul, ha0, one_mul, hnorm1]
    exact hcol_norm
  · let v : PiLp (ENNReal.ofReal q) (fun _ : Fin 1 ↦ ℂ) :=
      (WithLp.equiv (ENNReal.ofReal q) (Fin 1 → ℂ)).symm
        fun k ↦ (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * b (z k)
    have hv_norm : ‖v‖ = ‖(((1 - ‖z 0‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * b (z 0)‖ := by
      have hv0 : v 0 = (((1 - ‖z 0‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * b (z 0) := rfl
      rw [piLp_norm_eq_sum_tr hpq.symm.pos, Fin.sum_univ_one, hv0,
        ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hpq.symm.pos.ne', Real.rpow_one]
    rw [hnorm1]; exact hv_norm ▸ hcol_norm

private lemma twoTerm_rpow_lt_of_lt {x y r s : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r)
    (hrs : r < s) : (x ^ s + y ^ s) ^ (1 / s) < (x ^ r + y ^ r) ^ (1 / r) := by
  have hs : 0 < s := hr.trans hrs
  let S : ℝ := (x ^ s + y ^ s) ^ (1 / s)
  have hS : 0 < S := Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos hx s)
    (Real.rpow_pos_of_pos hy s)) _
  let u := x / S; let w := y / S
  have hu : 0 < u := div_pos hx hS; have hw : 0 < w := div_pos hy hS
  have hus_ws : u ^ s + w ^ s = 1 := by
    dsimp [u, w]; rw [Real.div_rpow hx.le hS.le, Real.div_rpow hy.le hS.le, ← add_div,
      show S ^ s = x ^ s + y ^ s by
        dsimp [S]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne', Real.rpow_one]]
    exact div_self (by positivity)
  have hu1 : u < 1 := by
    by_contra! hle
    exact absurd (Real.one_le_rpow hle hs.le)
      (not_le_of_gt (by linarith [Real.rpow_pos_of_pos hw s]))
  have hw1 : w < 1 := by
    by_contra! hle
    exact absurd (Real.one_le_rpow hle hs.le)
      (not_le_of_gt (by linarith [Real.rpow_pos_of_pos hu s]))
  have h1_lt : 1 < (u ^ r + w ^ r) ^ (1 / r) := by
    have hus := Real.rpow_lt_rpow_of_exponent_gt hu hu1 hrs
    have hws := Real.rpow_lt_rpow_of_exponent_gt hw hw1 hrs
    exact Real.one_lt_rpow (by linarith) (one_div_pos.mpr hr)
  have hrhs : (u ^ r + w ^ r) ^ (1 / r) = (x ^ r + y ^ r) ^ (1 / r) / S := by
    dsimp [u, w]; rw [Real.div_rpow hx.le hS.le, Real.div_rpow hy.le hS.le, ← add_div,
      Real.div_rpow (by positivity) (Real.rpow_nonneg hS.le r),
      ← Real.rpow_mul hS.le, mul_one_div_cancel hr.ne', Real.rpow_one]
  rwa [hrhs, one_lt_div hS] at h1_lt

/-- **Counterexample 2 to printed Lemma 5.2 (`arXiv:2210.05823v1`, lines 857--865)**:
for every $1 < p < \infty$ with $p \neq 2$, at $n = 1$ and $z_0 = 0, z_1 = 1 / 2$, **every** unit
extremal pair $(\tilde{a}, \tilde{b}) \in \ell^q(\mathrm{Fin}\,2) \times \ell^p_A$ satisfies
$\|\Psi^T \tilde{b}\|_q \neq \|\Psi\|$. -/
theorem finPsiTranspose_qNorm_ne_opNorm_of_extremal {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (hp2 : p ≠ 2) {z : ℕ → ℂ} (hz0 : z 0 = 0) (_hz1 : z 1 = 1 / 2)
    (hz : ∀ k ≤ 1, z k ∈ ball (0 : ℂ) 1)
    {aTilde : PiLp (ENNReal.ofReal q) (fun _ : Fin 2 ↦ ℂ)} {bTilde : LpAnalytic p}
    (ha : ‖aTilde‖ = 1) (hb : ‖bTilde‖ = 1)
    (hpair : pairing bTilde (finPsiOp q 1 z hz aTilde) = (‖finPsiOp q 1 z hz‖ : ℂ)) :
    ‖(WithLp.equiv (ENNReal.ofReal q) (Fin 2 → ℂ)).symm
      (fun k ↦ finPsiTranspose p q hpq 1 z hz bTilde k)‖ ≠ ‖finPsiOp q 1 z hz‖ := by
  let β : ℝ := (1 - ‖z 1‖ ^ q) ^ (1 / q)
  have hβ_pos : 0 < β := weight_pos_tr hpq.symm.pos (hz 1 le_rfl)
  let a₀ : PiLp (ENNReal.ofReal q) (fun _ : Fin 2 ↦ ℂ) :=
    (WithLp.equiv (ENNReal.ofReal q) (Fin 2 → ℂ)).symm
      fun k ↦ if k = 0 then 1 else ((β ^ (p - 1) : ℝ) : ℂ)
  have ha₀_rpow : ‖a₀‖ ^ q = 1 + β ^ p := by
    rw [piLp_norm_rpow_eq_sum_tr hpq.symm.pos, Fin.sum_univ_two]
    have h0 : ‖a₀ 0‖ ^ q = 1 := by simp [a₀]
    have h1 : ‖a₀ 1‖ ^ q = β ^ p := by
      have ha1 : a₀ 1 = ((β ^ (p - 1) : ℝ) : ℂ) := rfl
      rw [ha1, Complex.norm_of_nonneg (Real.rpow_nonneg hβ_pos.le _),
        ← Real.rpow_mul hβ_pos.le, hpq.sub_one_mul_conj]
    rw [h0, h1]
  have ha₀_gt1 : 1 < ‖a₀‖ := by
    have h1 : (1 : ℝ) < ‖a₀‖ ^ q := by rw [ha₀_rpow]; linarith [Real.rpow_pos_of_pos hβ_pos p]
    by_contra! hle
    exact absurd (Real.rpow_le_one (norm_nonneg _) hle hpq.symm.pos.le) (not_le_of_gt h1)
  have hcoeff0 : (finPsiOp q 1 z hz a₀).coeff 0 = ((1 + β ^ p : ℝ) : ℂ) := by
    rw [finPsiOp_coeff, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, hz0, pow_zero, mul_one, norm_zero,
      Real.zero_rpow hpq.symm.ne_zero, sub_zero, Real.one_rpow, Complex.ofReal_one]
    have ha00 : a₀ 0 = 1 := rfl; have ha01 : a₀ 1 = ((β ^ (p - 1) : ℝ) : ℂ) := rfl
    rw [ha00, ha01]; dsimp [β]; push_cast
    rw [← Complex.ofReal_mul, ← Real.rpow_add_one hβ_pos.ne', sub_add_cancel]
  have hpsi_gt1 : 1 < ‖finPsiOp q 1 z hz‖ := by
    have hle1 : ‖a₀‖ ^ q ≤ ‖finPsiOp q 1 z hz‖ * ‖a₀‖ := by
      calc ‖a₀‖ ^ q = 1 + β ^ p := ha₀_rpow
        _ = ‖((1 + β ^ p : ℝ) : ℂ)‖ := (Complex.norm_of_nonneg (by positivity)).symm
        _ = ‖(finPsiOp q 1 z hz a₀).coeff 0‖ := by rw [hcoeff0]
        _ ≤ ‖finPsiOp q 1 z hz a₀‖ := norm_coeff_le_norm _ 0
        _ ≤ ‖finPsiOp q 1 z hz‖ * ‖a₀‖ := (finPsiOp q 1 z hz).le_opNorm a₀
    have ha0q_gt : ‖a₀‖ < ‖a₀‖ ^ q := by
      have h1 : 1 < ‖a₀‖ ^ (q - 1) := Real.one_lt_rpow ha₀_gt1 (sub_pos.mpr hpq.symm.lt)
      calc ‖a₀‖ = ‖a₀‖ * 1 := (mul_one _).symm
        _ < ‖a₀‖ * ‖a₀‖ ^ (q - 1) := mul_lt_mul_of_pos_left h1 (zero_lt_one.trans ha₀_gt1)
        _ = ‖a₀‖ ^ q := by
            rw [mul_comm, ← Real.rpow_add_one (zero_lt_one.trans ha₀_gt1).ne', sub_add_cancel]
    exact lt_of_mul_lt_mul_right (by linarith : 1 * ‖a₀‖ < ‖finPsiOp q 1 z hz‖ * ‖a₀‖)
      (norm_nonneg a₀)
  have hpsi_a_norm : ‖finPsiOp q 1 z hz aTilde‖ = ‖finPsiOp q 1 z hz‖ := by
    have hs := congrArg (fun f : LpAnalytic q ↦ ‖f‖)
      (finPsiOp_div_opNorm_eq_dualSignedPow hpq hz ha hb hpair)
    rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr (norm_finPsiOp_pos q 1 z hz).le),
      norm_dualSignedPow, hb, Real.one_rpow,
      inv_mul_eq_one₀ (norm_finPsiOp_pos q 1 z hz).ne'] at hs
    exact hs.symm
  have ha_ne : ∀ i : Fin 2, aTilde i ≠ 0 := fun i hi0 ↦ by
    let j : Fin 2 := if i = 0 then 1 else 0
    have hother : ∀ k : Fin 2, k ≠ j → aTilde k = 0 := fun k hkj ↦ by
      have hki : k = i := by fin_cases i <;> fin_cases k <;> simp_all [j]
      rw [hki, hi0]
    have hnorm_j : ‖aTilde j‖ = 1 := rpow_eq_one_of_nonneg (norm_nonneg _) hpq.symm.pos.ne' <| by
      have hsum := piLp_norm_rpow_eq_sum_tr hpq.symm.pos aTilde
      rw [ha, Real.one_rpow, Finset.sum_eq_single j (fun k _ hkj ↦ by
        rw [hother k hkj, norm_zero, Real.zero_rpow hpq.symm.ne_zero])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)] at hsum
      exact hsum.symm
    have hpsi_j : finPsiOp q 1 z hz aTilde = aTilde j • (((1 - ‖z j‖ ^ q) ^ (1 / q) : ℝ) •
        evalKernel q (z j) (hz j (Nat.lt_succ_iff.mp j.isLt))) := by
      rw [finPsiOp_def, Finset.sum_eq_single j (fun k _ hkj ↦ by rw [hother k hkj, zero_smul])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    have hwt_pos := weight_pos_tr hpq.symm.pos (hz j (Nat.lt_succ_iff.mp j.isLt))
    have h1 : ‖finPsiOp q 1 z hz aTilde‖ = 1 := by
      rw [hpsi_j, norm_smul, norm_smul, Real.norm_of_nonneg hwt_pos.le, norm_evalKernel,
        mul_one_div_cancel hwt_pos.ne', hnorm_j, mul_one]
    linarith [hpsi_a_norm, h1, hpsi_gt1]
  let v := finPsiTranspose p q hpq 1 z hz bTilde
  have hv_eq : v = ((‖finPsiOp q 1 z hz‖ : ℂ)) • finSignedPow hpq.symm aTilde := by
    have hs := congrArg ((‖finPsiOp q 1 z hz‖ : ℂ) • ·)
      (finPsiTranspose_div_opNorm_eq_finSignedPow hpq hz ha hb hpair)
    rwa [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_finPsiOp_pos q 1 z hz).ne',
      Complex.ofReal_one, one_smul] at hs
  have hv_norm : ‖v‖ = ‖finPsiOp q 1 z hz‖ := by
    rw [hv_eq, norm_smul, Complex.norm_of_nonneg (norm_nonneg _), norm_finSignedPow, ha,
      Real.one_rpow, mul_one]
  have hv_pos (i : Fin 2) : 0 < ‖v i‖ := by
    rw [hv_eq, PiLp.smul_apply, smul_eq_mul, finSignedPow_apply, norm_mul,
      Complex.norm_of_nonneg (norm_nonneg _), norm_signedPow (sub_pos.mpr hpq.symm.lt)]
    exact mul_pos (norm_finPsiOp_pos q 1 z hz)
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr (ha_ne i)) _)
  let vq : PiLp (ENNReal.ofReal q) (fun _ : Fin 2 ↦ ℂ) :=
    (WithLp.equiv (ENNReal.ofReal q) (Fin 2 → ℂ)).symm fun k ↦ v k
  have hv_sum : ‖v‖ = (‖v 0‖ ^ p + ‖v 1‖ ^ p) ^ (1 / p) := by
    rw [piLp_norm_eq_sum_tr hpq.pos v, Fin.sum_univ_two]
  have hvq_sum : ‖vq‖ = (‖v 0‖ ^ q + ‖v 1‖ ^ q) ^ (1 / q) := by
    rw [piLp_norm_eq_sum_tr hpq.symm.pos vq, Fin.sum_univ_two]; rfl
  rw [← hv_norm]; change ‖vq‖ ≠ ‖v‖
  have hpq_ne : p ≠ q := fun h ↦ by
    have h2 : p⁻¹ + p⁻¹ = 1 := h ▸ hpq.inv_add_inv_eq_one
    have h3 : p⁻¹ = (2 : ℝ)⁻¹ := by linarith
    exact hp2 (inv_injective h3)
  rcases hpq_ne.lt_or_gt with hlt | hgt
  · rw [hvq_sum, hv_sum]; exact (twoTerm_rpow_lt_of_lt (hv_pos 0) (hv_pos 1) hpq.pos hlt).ne
  · rw [hvq_sum, hv_sum]; exact (twoTerm_rpow_lt_of_lt (hv_pos 0) (hv_pos 1) hpq.symm.pos hgt).ne'

/-- **Existential form of Counterexample 2 to printed Lemma 5.2**: for every $1 < p < \infty$ with
$p \neq 2$, there exist distinct points $z_0, \dots, z_n \in B(0, 1)$ (specifically $n = 1$,
$z_0 = 0, z_1 = 1/2$) such that **every** unit extremal pair $(\tilde{a}, \tilde{b})$ satisfies
$\|\Psi^T \tilde{b}\|_q \neq \|\Psi\|$. -/
theorem exists_finPsiTranspose_qNorm_ne_opNorm {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (hp2 : p ≠ 2) :
    ∃ (n : ℕ) (z : ℕ → ℂ) (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1),
      Function.Injective (fun k : Fin (n + 1) ↦ z k.1) ∧
        ∀ (aTilde : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ)) (bTilde : LpAnalytic p),
          ‖aTilde‖ = 1 → ‖bTilde‖ = 1 →
            pairing bTilde (finPsiOp q n z hz aTilde) = (‖finPsiOp q n z hz‖ : ℂ) →
              ‖(WithLp.equiv (ENNReal.ofReal q) (Fin (n + 1) → ℂ)).symm
                (fun k ↦ finPsiTranspose p q hpq n z hz bTilde k)‖ ≠
                ‖finPsiOp q n z hz‖ := by
  let z : ℕ → ℂ := fun k ↦ if k = 0 then 0 else (1 / 2 : ℂ)
  have hz : ∀ k ≤ 1, z k ∈ ball (0 : ℂ) 1 := fun k _ ↦ by
    rw [mem_ball_zero_iff]; by_cases hk : k = 0 <;> simp [z, hk]; norm_num
  have hinj : Function.Injective (fun k : Fin 2 ↦ z k.1) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [z] at hij ⊢
  exact ⟨1, z, hz, hinj, fun aTilde bTilde ha hb hpair ↦
    finPsiTranspose_qNorm_ne_opNorm_of_extremal hpq hp2 (by simp [z]) (by simp [z]) hz ha hb hpair⟩

end Lemma52Counterexamples

/-! ### Theorem 5.6: Fixed-Point Converses for `\eqref{fixpta}` and `\eqref{fixptb}` -/

section Theorem56

private lemma rpow_inv_cancel_step {x r s : ℝ} (hx : 0 < x) (hrs : r.HolderConjugate s) :
    (x ^ r)⁻¹ * (x ^ (s - 1)) ^ (r - 1) = (x ^ (r - 1))⁻¹ := by
  rw [← Real.rpow_mul hx.le,
    show (s - 1) * (r - 1) = 1 by linear_combination hrs.sub_one_mul_conj,
    Real.rpow_one, ← Real.rpow_neg hx.le, ← Real.rpow_add_one hx.ne', ← Real.rpow_neg hx.le]
  congr 1; ring

private lemma rpow_inv_pow_cancel {x r s : ℝ} (hx : 0 < x) (hrs : r.HolderConjugate s) :
    ((x ^ (r - 1))⁻¹) ^ (s - 1) = x⁻¹ := by
  rw [Real.inv_rpow (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
    show (r - 1) * (s - 1) = 1 by linear_combination hrs.sub_one_mul_conj, Real.rpow_one]

private lemma extremal_of_dual_eqs {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {n : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1)
    {aTilde : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ)} {bTilde : LpAnalytic p}
    (ha : ‖aTilde‖ = 1) (hb : ‖bTilde‖ = 1)
    (h1 : (((‖finPsiOp q n z hz‖⁻¹ : ℝ) : ℂ) • finPsiOp q n z hz aTilde) =
      bTilde.dualSignedPow hpq)
    (h2 : (((‖finPsiOp q n z hz‖⁻¹ : ℝ) : ℂ) • finPsiTranspose p q hpq n z hz bTilde) =
      finSignedPow hpq.symm aTilde) :
    ‖finPsiOp q n z hz aTilde‖ = ‖finPsiOp q n z hz‖ ∧
      ‖finPsiTranspose p q hpq n z hz bTilde‖ = ‖finPsiOp q n z hz‖ ∧
      pairing bTilde (finPsiOp q n z hz aTilde) = (‖finPsiOp q n z hz‖ : ℂ) := by
  have hpsi_pos : 0 < ‖finPsiOp q n z hz‖ := norm_finPsiOp_pos q n z hz
  have hpsi_a :
      finPsiOp q n z hz aTilde = (‖finPsiOp q n z hz‖ : ℂ) • bTilde.dualSignedPow hpq := by
    have hs := congrArg ((‖finPsiOp q n z hz‖ : ℂ) • ·) h1
    rwa [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpsi_pos.ne', Complex.ofReal_one,
      one_smul] at hs
  have htrans_b : finPsiTranspose p q hpq n z hz bTilde =
      (‖finPsiOp q n z hz‖ : ℂ) • finSignedPow hpq.symm aTilde := by
    have hs := congrArg ((‖finPsiOp q n z hz‖ : ℂ) • ·) h2
    rwa [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpsi_pos.ne', Complex.ofReal_one,
      one_smul] at hs
  refine ⟨?_, ?_, ?_⟩
  · rw [hpsi_a, norm_smul, Complex.norm_of_nonneg hpsi_pos.le, norm_dualSignedPow, hb,
      Real.one_rpow, mul_one]
  · rw [htrans_b, norm_smul, Complex.norm_of_nonneg hpsi_pos.le, norm_finSignedPow, ha,
      Real.one_rpow, mul_one]
  · rw [hpsi_a, pairing_smul_right, pairing_self_dualSignedPow, hb, Real.one_rpow,
      Complex.ofReal_one, mul_one]

/-- **Theorem 5.6 (converse for `\eqref{fixpta}`)** of `Cheng_Felder_Interpolation.tex`
(lines 987--1035): if a unit vector $\tilde{a} \in \ell^q(\{0, \dots, n\})$ satisfies
`nonlinearGramianA p q hpq n z hz aTilde = aTilde` and
$\tilde{b} := (\Psi \tilde{a} / \|\Psi\|)^{\langle q - 1 \rangle}$ is a unit vector in $\ell^p_A$,
then $(\tilde{a}, \tilde{b})$ is extremal, satisfies both Theorem 5.3 equations, and $\tilde{b}$
satisfies `\eqref{fixptb}`. -/
theorem extremal_of_fixedPointA {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {n : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1)
    {aTilde : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ)} (ha : ‖aTilde‖ = 1)
    (hfix : nonlinearGramianA p q hpq n z hz aTilde = aTilde)
    (bTilde : LpAnalytic p)
    (hb_eq : bTilde = ((((‖finPsiOp q n z hz‖⁻¹ : ℝ) : ℂ)) •
      finPsiOp q n z hz aTilde).dualSignedPow hpq.symm)
    (hb : ‖bTilde‖ = 1) :
    ‖finPsiOp q n z hz aTilde‖ = ‖finPsiOp q n z hz‖ ∧
      ‖finPsiTranspose p q hpq n z hz bTilde‖ = ‖finPsiOp q n z hz‖ ∧
      pairing bTilde (finPsiOp q n z hz aTilde) = (‖finPsiOp q n z hz‖ : ℂ) ∧
      (((‖finPsiOp q n z hz‖⁻¹ : ℝ) : ℂ) • finPsiOp q n z hz aTilde) =
        bTilde.dualSignedPow hpq ∧
      (((‖finPsiOp q n z hz‖⁻¹ : ℝ) : ℂ) • finPsiTranspose p q hpq n z hz bTilde) =
        finSignedPow hpq.symm aTilde ∧
      nonlinearGramianB p q hpq n z hz bTilde = bTilde := by
  have hpsi_pos : 0 < ‖finPsiOp q n z hz‖ := norm_finPsiOp_pos q n z hz
  have h1 : (((‖finPsiOp q n z hz‖⁻¹ : ℝ) : ℂ) • finPsiOp q n z hz aTilde) =
      bTilde.dualSignedPow hpq := by rw [hb_eq, dualSignedPow_dualSignedPow]
  have hpsi_a :
      finPsiOp q n z hz aTilde = (‖finPsiOp q n z hz‖ : ℂ) • bTilde.dualSignedPow hpq := by
    have hs := congrArg ((‖finPsiOp q n z hz‖ : ℂ) • ·) h1
    rwa [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpsi_pos.ne', Complex.ofReal_one,
      one_smul] at hs
  have h2_step : aTilde = (((‖finPsiOp q n z hz‖ ^ (p - 1))⁻¹ : ℝ) : ℂ) •
      finSignedPow hpq (finPsiTranspose p q hpq n z hz bTilde) := by
    calc aTilde = nonlinearGramianA p q hpq n z hz aTilde := hfix.symm
      _ = (((‖finPsiOp q n z hz‖ ^ p)⁻¹ : ℝ) : ℂ) • finSignedPow hpq
            (finPsiTranspose p q hpq n z hz
              ((finPsiOp q n z hz aTilde).dualSignedPow hpq.symm)) :=
          nonlinearGramianA_def p q hpq n z hz aTilde
      _ = (((‖finPsiOp q n z hz‖ ^ p)⁻¹ : ℝ) : ℂ) • finSignedPow hpq
            ((((‖finPsiOp q n z hz‖ ^ (q - 1)) : ℝ) : ℂ) •
              finPsiTranspose p q hpq n z hz bTilde) := by
          rw [hpsi_a, dualSignedPow_smul, dualSignedPow_dualSignedPow,
            signedPow_ofReal_nonneg hpsi_pos.le (sub_pos.mpr hpq.symm.lt), map_smul]
      _ = (((‖finPsiOp q n z hz‖ ^ (p - 1))⁻¹ : ℝ) : ℂ) •
            finSignedPow hpq (finPsiTranspose p q hpq n z hz bTilde) := by
          rw [finSignedPow_smul, signedPow_ofReal_nonneg (Real.rpow_nonneg hpsi_pos.le _)
            (sub_pos.mpr hpq.lt), smul_smul, ← Complex.ofReal_mul,
            rpow_inv_cancel_step hpsi_pos hpq]
  have h2 : (((‖finPsiOp q n z hz‖⁻¹ : ℝ) : ℂ) • finPsiTranspose p q hpq n z hz bTilde) =
      finSignedPow hpq.symm aTilde := by
    have hs := congrArg (finSignedPow hpq.symm) h2_step
    rw [finSignedPow_smul, finSignedPow_finSignedPow,
      signedPow_ofReal_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hpsi_pos.le _))
        (sub_pos.mpr hpq.symm.lt), rpow_inv_pow_cancel hpsi_pos hpq] at hs
    exact hs.symm
  obtain ⟨ha_norm, htrans_norm, hpair⟩ := extremal_of_dual_eqs hpq hz ha hb h1 h2
  exact ⟨ha_norm, htrans_norm, hpair, h1, h2, nonlinearGramianB_eq_self hpq hz ha hb hpair⟩

/-- **Theorem 5.6 (dual converse for `\eqref{fixptb}`)** of `Cheng_Felder_Interpolation.tex`
(line 1037): if a unit vector $\tilde{b} \in \ell^p_A$ satisfies
`nonlinearGramianB p q hpq n z hz bTilde = bTilde` and
$\tilde{a} := (\Psi^T \tilde{b} / \|\Psi\|)^{\langle p - 1 \rangle}$ is a unit vector in
$\ell^q(\{0, \dots, n\})$, then $(\tilde{a}, \tilde{b})$ is extremal, satisfies both Theorem 5.3
equations, and $\tilde{a}$ satisfies `\eqref{fixpta}`. -/
theorem extremal_of_fixedPointB {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {n : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1)
    {bTilde : LpAnalytic p} (hb : ‖bTilde‖ = 1)
    (hfix : nonlinearGramianB p q hpq n z hz bTilde = bTilde)
    (aTilde : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ))
    (ha_eq : aTilde = finSignedPow hpq
      ((((‖finPsiOp q n z hz‖⁻¹ : ℝ) : ℂ)) • finPsiTranspose p q hpq n z hz bTilde))
    (ha : ‖aTilde‖ = 1) :
    ‖finPsiOp q n z hz aTilde‖ = ‖finPsiOp q n z hz‖ ∧
      ‖finPsiTranspose p q hpq n z hz bTilde‖ = ‖finPsiOp q n z hz‖ ∧
      pairing bTilde (finPsiOp q n z hz aTilde) = (‖finPsiOp q n z hz‖ : ℂ) ∧
      (((‖finPsiOp q n z hz‖⁻¹ : ℝ) : ℂ) • finPsiOp q n z hz aTilde) =
        bTilde.dualSignedPow hpq ∧
      (((‖finPsiOp q n z hz‖⁻¹ : ℝ) : ℂ) • finPsiTranspose p q hpq n z hz bTilde) =
        finSignedPow hpq.symm aTilde ∧
      nonlinearGramianA p q hpq n z hz aTilde = aTilde := by
  have hpsi_pos : 0 < ‖finPsiOp q n z hz‖ := norm_finPsiOp_pos q n z hz
  have h2 : (((‖finPsiOp q n z hz‖⁻¹ : ℝ) : ℂ) • finPsiTranspose p q hpq n z hz bTilde) =
      finSignedPow hpq.symm aTilde := by rw [ha_eq, finSignedPow_finSignedPow]
  have htrans_b : finPsiTranspose p q hpq n z hz bTilde =
      (‖finPsiOp q n z hz‖ : ℂ) • finSignedPow hpq.symm aTilde := by
    have hs := congrArg ((‖finPsiOp q n z hz‖ : ℂ) • ·) h2
    rwa [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpsi_pos.ne', Complex.ofReal_one,
      one_smul] at hs
  have h1_step : bTilde = (((‖finPsiOp q n z hz‖ ^ (q - 1))⁻¹ : ℝ) : ℂ) •
      (finPsiOp q n z hz aTilde).dualSignedPow hpq.symm := by
    calc bTilde = nonlinearGramianB p q hpq n z hz bTilde := hfix.symm
      _ = (((‖finPsiOp q n z hz‖ ^ q)⁻¹ : ℝ) : ℂ) • (finPsiOp q n z hz
            (finSignedPow hpq (finPsiTranspose p q hpq n z hz bTilde))).dualSignedPow hpq.symm :=
          nonlinearGramianB_def p q hpq n z hz bTilde
      _ = (((‖finPsiOp q n z hz‖ ^ q)⁻¹ : ℝ) : ℂ) •
            ((((‖finPsiOp q n z hz‖ ^ (p - 1)) : ℝ) : ℂ) •
              finPsiOp q n z hz aTilde).dualSignedPow hpq.symm := by
          rw [htrans_b, finSignedPow_smul, finSignedPow_finSignedPow,
            signedPow_ofReal_nonneg hpsi_pos.le (sub_pos.mpr hpq.lt), map_smul]
      _ = (((‖finPsiOp q n z hz‖ ^ (q - 1))⁻¹ : ℝ) : ℂ) •
            (finPsiOp q n z hz aTilde).dualSignedPow hpq.symm := by
          rw [dualSignedPow_smul, signedPow_ofReal_nonneg (Real.rpow_nonneg hpsi_pos.le _)
            (sub_pos.mpr hpq.symm.lt), smul_smul, ← Complex.ofReal_mul,
            rpow_inv_cancel_step hpsi_pos hpq.symm]
  have h1 : (((‖finPsiOp q n z hz‖⁻¹ : ℝ) : ℂ) • finPsiOp q n z hz aTilde) =
      bTilde.dualSignedPow hpq := by
    have hs := congrArg (dualSignedPow hpq) h1_step
    rw [dualSignedPow_smul, dualSignedPow_dualSignedPow,
      signedPow_ofReal_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hpsi_pos.le _))
        (sub_pos.mpr hpq.lt), rpow_inv_pow_cancel hpsi_pos hpq.symm] at hs
    exact hs.symm
  obtain ⟨ha_norm, htrans_norm, hpair⟩ := extremal_of_dual_eqs hpq hz ha hb h1 h2
  exact ⟨ha_norm, htrans_norm, hpair, h1, h2, nonlinearGramianA_eq_self hpq hz ha hb hpair⟩

end Theorem56

/-! ### Proposition 5.7: Finite Truncation Norm Limit -/

section Proposition57

private def extendFin {n : ℕ} (a : Fin (n + 1) → ℂ) (k : ℕ) : ℂ :=
  if hk : k < n + 1 then a ⟨k, hk⟩ else 0

private lemma extendFin_of_lt {n : ℕ} (a : Fin (n + 1) → ℂ) {k : ℕ} (hk : k < n + 1) :
    extendFin a k = a ⟨k, hk⟩ := by
  simp [extendFin, hk]

private lemma lp_summable_rpow {q : ℝ} [Fact (1 ≤ q)]
    (x : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q)) : Summable (fun k : ℕ ↦ ‖x k‖ ^ q) := by
  have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
  have hq_toReal : 0 < (ENNReal.ofReal q).toReal := by
    rw [ENNReal.toReal_ofReal hq0.le]; exact hq0
  have h := (lp.memℓp x).summable hq_toReal; rwa [ENNReal.toReal_ofReal hq0.le] at h

private lemma lp_norm_rpow_eq_tsum' {q : ℝ} [Fact (1 ≤ q)]
    (x : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q)) : ‖x‖ ^ q = ∑' k : ℕ, ‖x k‖ ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
  have hq_toReal : 0 < (ENNReal.ofReal q).toReal := by
    rw [ENNReal.toReal_ofReal hq0.le]; exact hq0
  have h := lp.norm_rpow_eq_tsum hq_toReal x; rwa [ENNReal.toReal_ofReal hq0.le] at h

private lemma exists_finsupp_of_finset_sum {q : ℝ} [Fact (1 ≤ q)] (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (s : Finset ℕ) (f : ℕ → ℂ)
    (hne : ∃ k ∈ s, f k ≠ 0) :
    ∃ c : ℕ →₀ ℂ, c ≠ 0 ∧
      (c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)) =
        ∑ k ∈ s, f k • (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) • evalKernel q (z k) (hz k)) ∧
      (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q) =
        (∑ k ∈ s, ‖f k‖ ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
  obtain ⟨k₀, hk₀, hfk₀⟩ := hne
  let wt : ℕ → ℝ := fun k ↦ (1 - ‖z k‖ ^ q) ^ (1 / q)
  have hwt_pos (k : ℕ) : 0 < wt k := weight_pos_tr hq0 (hz k)
  have hwt_ker (k : ℕ) : wt k * ‖evalKernel q (z k) (hz k)‖ = 1 := by
    dsimp [wt]; rw [norm_evalKernel, mul_one_div_cancel (hwt_pos k).ne']
  let g : ℕ → ℂ := fun k ↦ if k ∈ s then f k * (wt k : ℂ) else 0
  let c : ℕ →₀ ℂ := Finsupp.onFinset s g fun k hk ↦
    by_contra fun hnot ↦ hk (by dsimp [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot])
  have hc_apply (k : ℕ) : c k = if k ∈ s then f k * (wt k : ℂ) else 0 := rfl
  have hc_ne : c ≠ 0 := fun h0 ↦ by
    have hk := congrArg (fun u : ℕ →₀ ℂ ↦ u k₀) h0
    rw [Finsupp.coe_zero, Pi.zero_apply, hc_apply, ite_eq_left_iff.mpr fun h ↦ absurd hk₀ h] at hk
    exact mul_ne_zero hfk₀ (Complex.ofReal_ne_zero.mpr (hwt_pos k₀).ne') hk
  have hsum_eq : (c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)) =
      ∑ k ∈ s, f k • ((wt k : ℝ) • evalKernel q (z k) (hz k)) := by
    change ∑ k ∈ c.support, c k • evalKernel q (z k) (hz k) = _
    rw [Finset.sum_subset Finsupp.support_onFinset_subset fun k _ hk ↦ by
      rw [show c k = 0 from Finsupp.notMem_support_iff.mp hk, zero_smul]]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hc_apply, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    exact (smul_smul (f k) ((wt k : ℝ) : ℂ) (evalKernel q (z k) (hz k))).symm
  have hden_eq : (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) =
      ∑ k ∈ s, ‖f k‖ ^ q := by
    change ∑ k ∈ c.support, ‖c k‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q = _
    rw [Finset.sum_subset Finsupp.support_onFinset_subset fun k _ hk ↦ by
      rw [show c k = 0 from Finsupp.notMem_support_iff.mp hk, norm_zero,
        Real.zero_rpow hq0.ne', zero_mul]]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hc_apply, ite_eq_left_iff.mpr fun h ↦ absurd hk h, norm_mul,
      Complex.norm_of_nonneg (hwt_pos k).le, Real.mul_rpow (norm_nonneg _) (hwt_pos k).le,
      mul_assoc, ← Real.mul_rpow (hwt_pos k).le (norm_nonneg _), hwt_ker k, Real.one_rpow, mul_one]
  exact ⟨c, hc_ne, hsum_eq, congrArg (· ^ (1 / q)) hden_eq⟩

private lemma norm_sum_normalizedEvalKernel_le {q : ℝ} [Fact (1 ≤ q)] {z : ℕ → ℂ}
    {hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1} {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hbound : ∀ c : ℕ →₀ ℂ, c ≠ 0 →
      ‖c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)‖ /
        (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q) ≤ C₂)
    (s : Finset ℕ) (f : ℕ → ℂ) :
    ‖∑ k ∈ s, f k • (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) • evalKernel q (z k) (hz k))‖ ≤
      C₂ * (∑ k ∈ s, ‖f k‖ ^ q) ^ (1 / q) := by
  by_cases h0 : ∀ k ∈ s, f k = 0
  · rw [Finset.sum_eq_zero fun k hk ↦ by rw [h0 k hk, zero_smul], norm_zero]
    exact mul_nonneg hC₂ (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) q) _)
  push Not at h0; obtain ⟨k₀, hk₀, hfk₀⟩ := h0
  obtain ⟨c, hc_ne, hsum_eq, hden_eq⟩ :=
    exists_finsupp_of_finset_sum (q := q) z hz s f ⟨k₀, hk₀, hfk₀⟩
  have hden_pos : 0 < (∑ k ∈ s, ‖f k‖ ^ q) ^ (1 / q) :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos (norm_pos_iff.mpr hfk₀) q)
      (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q) hk₀)) _
  have hle := (div_le_iff₀ (by rwa [hden_eq])).mp (hbound c hc_ne)
  rwa [hsum_eq, hden_eq] at hle

private lemma kernelSynthOp_summable {q : ℝ} [Fact (1 ≤ q)] {z : ℕ → ℂ}
    {hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1} (hUB : IsUpperKernelBounded q z hz)
    (x : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q)) :
    Summable (fun k : ℕ ↦
      x k • (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) • evalKernel q (z k) (hz k))) := by
  have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
  rcases isUpperKernelBounded_iff.mp hUB with ⟨_, C₂, hC₂, hbound⟩
  rw [summable_iff_cauchySeq_finset, cauchySeq_finset_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs⟩ := cauchySeq_finset_iff_vanishing_norm.mp
    (summable_iff_cauchySeq_finset.mp (lp_summable_rpow x)) ((ε / C₂) ^ q)
    (Real.rpow_pos_of_pos (div_pos hε hC₂) q)
  refine ⟨s, fun t htd ↦ ?_⟩
  have ht_lt : ∑ k ∈ t, ‖x k‖ ^ q < (ε / C₂) ^ q := by
    have h := hs t htd
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q)] at h
  have ht_rpow : (∑ k ∈ t, ‖x k‖ ^ q) ^ (1 / q) < ε / C₂ := calc
    (∑ k ∈ t, ‖x k‖ ^ q) ^ (1 / q) < ((ε / C₂) ^ q) ^ (1 / q) :=
      Real.rpow_lt_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
        ht_lt (one_div_pos.mpr hq0)
    _ = ε / C₂ := by
        rw [← Real.rpow_mul (div_pos hε hC₂).le, mul_one_div_cancel hq0.ne', Real.rpow_one]
  calc ‖∑ k ∈ t, x k • (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) • evalKernel q (z k) (hz k))‖
      ≤ C₂ * (∑ k ∈ t, ‖x k‖ ^ q) ^ (1 / q) :=
        norm_sum_normalizedEvalKernel_le hC₂.le hbound t (fun k ↦ x k)
    _ < C₂ * (ε / C₂) := mul_lt_mul_of_pos_left ht_rpow hC₂
    _ = ε := mul_div_cancel₀ _ hC₂.ne'

/-- Infinite normalized-kernel synthesis operator
$\Psi : \ell^q(\mathbb{N}, \mathbb{C}) \to \ell^q_A$ when `(UB)` holds. -/
noncomputable def kernelSynthOp (q : ℝ) [Fact (1 ≤ q)] (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hUB : IsUpperKernelBounded q z hz) :
    lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) →L[ℂ] LpAnalytic q :=
  let C₂ := (isUpperKernelBounded_iff.mp hUB).2.choose
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' k : ℕ,
        x k • (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) • evalKernel q (z k) (hz k))
      map_add' := fun x y ↦ by
        have hsum : (fun k : ℕ ↦ (x + y) k • (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) •
            evalKernel q (z k) (hz k))) = fun k ↦
            x k • (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) • evalKernel q (z k) (hz k)) +
            y k • (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) • evalKernel q (z k) (hz k)) :=
          funext fun k ↦ by rw [lp.coeFn_add, Pi.add_apply, add_smul]
        rw [hsum, (kernelSynthOp_summable hUB x).tsum_add (kernelSynthOp_summable hUB y)]
      map_smul' := fun c x ↦ by
        have hsum : (fun k : ℕ ↦ (c • x) k • (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) •
            evalKernel q (z k) (hz k))) = fun k ↦
            c • (x k • (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) • evalKernel q (z k) (hz k))) :=
          funext fun k ↦ by rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_smul]
        rw [hsum, (kernelSynthOp_summable hUB x).tsum_const_smul c, RingHom.id_apply] }
    C₂ fun x ↦ by
      have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
      have hC₂_spec := (isUpperKernelBounded_iff.mp hUB).2.choose_spec
      refine le_of_tendsto (kernelSynthOp_summable hUB x).hasSum.norm
        (Eventually.of_forall fun s ↦ ?_)
      refine (norm_sum_normalizedEvalKernel_le hC₂_spec.1.le hC₂_spec.2 s (fun k ↦ x k)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hC₂_spec.1.le
      have hs_le : ∑ k ∈ s, ‖x k‖ ^ q ≤ ‖x‖ ^ q := (lp_norm_rpow_eq_tsum' x) ▸
        (lp_summable_rpow x).sum_le_tsum s fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q
      calc (∑ k ∈ s, ‖x k‖ ^ q) ^ (1 / q) ≤ (‖x‖ ^ q) ^ (1 / q) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
              hs_le (one_div_pos.mpr hq0).le
        _ = ‖x‖ := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one]

theorem kernelSynthOp_def (q : ℝ) [Fact (1 ≤ q)] (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hUB : IsUpperKernelBounded q z hz)
    (x : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q)) :
    kernelSynthOp q z hz hUB x = ∑' k : ℕ,
      x k • (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) • evalKernel q (z k) (hz k)) := by rfl

@[simp] theorem kernelSynthOp_apply (q : ℝ) [Fact (1 ≤ q)] (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hUB : IsUpperKernelBounded q z hz)
    (x : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q)) :
    kernelSynthOp q z hz hUB x = ∑' k : ℕ,
      x k • (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) • evalKernel q (z k) (hz k)) := by rfl

private lemma kernelSynthOp_single {q : ℝ} [Fact (1 ≤ q)] {z : ℕ → ℂ}
    {hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1} (hUB : IsUpperKernelBounded q z hz) (k : ℕ) (c : ℂ) :
    kernelSynthOp q z hz hUB (lp.single (ENNReal.ofReal q) k c) =
      c • (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) • evalKernel q (z k) (hz k)) := by
  rw [kernelSynthOp_def, tsum_eq_single k]; · simp [lp.single_apply]
  · intro j hj; simp [lp.single_apply, hj]

private lemma finPsiOp_eq_finsupp_sum {q : ℝ} [Fact (1 ≤ q)] (n : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (a : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ)) (ha : a ≠ 0) :
    ∃ c : ℕ →₀ ℂ, c ≠ 0 ∧
      (c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)) = finPsiOp q n z (fun k _ ↦ hz k) a ∧
      (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q) = ‖a‖ := by
  have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
  let f : ℕ → ℂ := extendFin (fun k ↦ a k)
  have hne : ∃ k ∈ Finset.range (n + 1), f k ≠ 0 := by
    by_contra! h0; apply ha; ext k
    exact (extendFin_of_lt _ k.isLt).symm.trans (h0 k.1 (Finset.mem_range.mpr k.isLt))
  obtain ⟨c, hc_ne, hsum, hden⟩ :=
    exists_finsupp_of_finset_sum (q := q) z hz (Finset.range (n + 1)) f hne
  refine ⟨c, hc_ne, hsum.trans ?_, hden.trans ?_⟩
  · rw [← Fin.sum_univ_eq_sum_range (fun k ↦ f k • (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) •
      evalKernel q (z k) (hz k))) (n + 1), finPsiOp_def]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [f]; rw [extendFin_of_lt _ k.isLt]
  · rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ‖f k‖ ^ q) (n + 1)]
    have hpow : ∑ k : Fin (n + 1), ‖f k.1‖ ^ q = ‖a‖ ^ q := by
      rw [piLp_norm_rpow_eq_sum_tr hq0 a]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp [f]; rw [extendFin_of_lt _ k.isLt]
    rw [hpow, ← Real.rpow_mul (norm_nonneg a), mul_one_div_cancel hq0.ne', Real.rpow_one]

private lemma finsupp_ratio_le_norm_finPsiOp {q : ℝ} [Fact (1 ≤ q)] (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (c : ℕ →₀ ℂ) (hc : c ≠ 0) :
    ‖c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)‖ /
      (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q) ≤
      ‖finPsiOp q (c.support.sup id) z (fun k _ ↦ hz k)‖ := by
  have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
  let N := c.support.sup id
  have hwt_pos (k : ℕ) : 0 < (1 - ‖z k‖ ^ q) ^ (1 / q) := weight_pos_tr hq0 (hz k)
  have hwt_ker (k : ℕ) : (1 - ‖z k‖ ^ q) ^ (1 / q) * ‖evalKernel q (z k) (hz k)‖ = 1 := by
    rw [norm_evalKernel, mul_one_div_cancel (hwt_pos k).ne']
  let a : PiLp (ENNReal.ofReal q) (fun _ : Fin (N + 1) ↦ ℂ) :=
    (WithLp.equiv (ENNReal.ofReal q) (Fin (N + 1) → ℂ)).symm
      fun k ↦ c k.1 * (‖evalKernel q (z k.1) (hz k.1)‖ : ℂ)
  have hsub : c.support ⊆ Finset.range (N + 1) := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have ha_psi : finPsiOp q N z (fun k _ ↦ hz k) a =
      c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k) := by
    have hterm (k : Fin (N + 1)) : a k • (((1 - ‖z k.1‖ ^ q) ^ (1 / q) : ℝ) •
        evalKernel q (z k.1) (hz k.1)) = c k.1 • evalKernel q (z k.1) (hz k.1) := by
      change (c k.1 * (‖evalKernel q (z k.1) (hz k.1)‖ : ℂ)) •
        ((((1 - ‖z k.1‖ ^ q) ^ (1 / q) : ℝ) : ℂ) • evalKernel q (z k.1) (hz k.1)) = _
      rw [smul_smul, mul_assoc, ← Complex.ofReal_mul, mul_comm (‖evalKernel q (z k.1) (hz k.1)‖),
        hwt_ker k.1, Complex.ofReal_one, mul_one]
    rw [finPsiOp_def]; simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ c k • evalKernel q (z k) (hz k)) (N + 1)]
    exact (Finset.sum_subset hsub fun k _ hk ↦ by
      rw [Finsupp.notMem_support_iff.mp hk, zero_smul]).symm
  have ha_norm : ‖a‖ = (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q) := by
    have hpow : ‖a‖ ^ q = c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q := by
      rw [piLp_norm_rpow_eq_sum_tr hq0 a]
      change ∑ k : Fin (N + 1), ‖c k.1 * (‖evalKernel q (z k.1) (hz k.1)‖ : ℂ)‖ ^ q =
        ∑ k ∈ c.support, ‖c k‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q
      rw [Fin.sum_univ_eq_sum_range
        (fun k ↦ ‖c k * (‖evalKernel q (z k) (hz k)‖ : ℂ)‖ ^ q) (N + 1),
        ← Finset.sum_subset hsub fun k _ hk ↦ by
          rw [Finsupp.notMem_support_iff.mp hk, zero_mul, norm_zero, Real.zero_rpow hq0.ne']]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [norm_mul, Complex.norm_of_nonneg (norm_nonneg _),
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    rw [← hpow, ← Real.rpow_mul (norm_nonneg a), mul_one_div_cancel hq0.ne', Real.rpow_one]
  have ha_ne : a ≠ 0 := fun h0 ↦ hc <| Finsupp.ext fun k ↦ by
    by_cases hk : k ∈ c.support
    · have h := congrArg (fun u : PiLp (ENNReal.ofReal q) (fun _ : Fin (N + 1) ↦ ℂ) ↦
        u ⟨k, Finset.mem_range.mp (hsub hk)⟩) h0
      change c k * (‖evalKernel q (z k) (hz k)‖ : ℂ) = 0 at h
      exact (mul_eq_zero.mp h).resolve_right
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (evalKernel_ne_zero q _ _)))
    · exact Finsupp.notMem_support_iff.mp hk
  rw [← ha_psi, ← ha_norm]
  exact (div_le_iff₀ (norm_pos_iff.mpr ha_ne)).mpr ((finPsiOp q N z (fun k _ ↦ hz k)).le_opNorm a)

/-- Monotonicity $n \mapsto \|\Psi_n\|$ of the finite-truncation operator norms. -/
theorem monotone_norm_finPsiOp (q : ℝ) [Fact (1 ≤ q)] (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) :
    Monotone (fun n : ℕ ↦ ‖finPsiOp q n z (fun k _ ↦ hz k)‖) := by
  intro m n hmn
  have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a ↦ ?_
  let emb := Fin.castLEEmb (Nat.succ_le_succ hmn)
  let a' : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ) :=
    (WithLp.equiv (ENNReal.ofReal q) (Fin (n + 1) → ℂ)).symm
      fun k ↦ extendFin (fun j ↦ a j) k.1
  have ha'_emb (k : Fin (m + 1)) : a' (emb k) = a k := extendFin_of_lt _ k.isLt
  have ha'_out (k : Fin (n + 1)) (hk : k ∉ Finset.univ.map emb) : a' k = 0 := by
    change extendFin (fun j ↦ a j) k.1 = 0; dsimp [extendFin]; split_ifs with h
    · exact absurd
        (Finset.mem_map.mpr ⟨(⟨k.1, h⟩ : Fin (m + 1)), Finset.mem_univ _, Fin.ext rfl⟩) hk
    · rfl
  have ha'_norm : ‖a'‖ = ‖a‖ := by
    rw [← Real.rpow_left_inj (norm_nonneg a') (norm_nonneg a) hq0.ne',
      piLp_norm_rpow_eq_sum_tr hq0, piLp_norm_rpow_eq_sum_tr hq0,
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) fun k _ hk ↦ by
        rw [ha'_out k hk, norm_zero, Real.zero_rpow hq0.ne'], Finset.sum_map]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [ha'_emb k]
  have hpsi_eq : finPsiOp q n z (fun k _ ↦ hz k) a' = finPsiOp q m z (fun k _ ↦ hz k) a := by
    rw [finPsiOp_def, finPsiOp_def,
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) fun k _ hk ↦ by
        rw [ha'_out k hk, zero_smul], Finset.sum_map]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [ha'_emb k]; rfl
  calc ‖finPsiOp q m z (fun k _ ↦ hz k) a‖ = ‖finPsiOp q n z (fun k _ ↦ hz k) a'‖ := by
        rw [hpsi_eq]
    _ ≤ ‖finPsiOp q n z (fun k _ ↦ hz k)‖ * ‖a'‖ := (finPsiOp q n z (fun k _ ↦ hz k)).le_opNorm a'
    _ = ‖finPsiOp q n z (fun k _ ↦ hz k)‖ * ‖a‖ := by rw [ha'_norm]

private noncomputable def finToSeqLp {q : ℝ} {n : ℕ}
    (a : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ)) :
    lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) :=
  ∑ k ∈ Finset.range (n + 1), lp.single (ENNReal.ofReal q) k (extendFin (fun j ↦ a j) k)

private lemma norm_finToSeqLp {q : ℝ} [Fact (1 ≤ q)] {n : ℕ}
    (a : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ)) :
    ‖finToSeqLp a‖ = ‖a‖ := by
  have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
  have hq_toReal : 0 < (ENNReal.ofReal q).toReal := by
    rw [ENNReal.toReal_ofReal hq0.le]; exact hq0
  rw [← Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hq0.ne', piLp_norm_rpow_eq_sum_tr hq0]
  have hns := lp.norm_sum_single hq_toReal (extendFin (fun j ↦ a j)) (Finset.range (n + 1))
  rw [ENNReal.toReal_ofReal hq0.le] at hns
  change ‖finToSeqLp a‖ ^ q = _
  rw [finToSeqLp, hns, ← Fin.sum_univ_eq_sum_range _ (n + 1)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [extendFin_of_lt _ k.isLt]

private lemma kernelSynthOp_finToSeqLp {q : ℝ} [Fact (1 ≤ q)] (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hUB : IsUpperKernelBounded q z hz) {n : ℕ}
    (a : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ)) :
    kernelSynthOp q z hz hUB (finToSeqLp a) = finPsiOp q n z (fun k _ ↦ hz k) a := by
  dsimp [finToSeqLp]; rw [map_sum]; simp_rw [kernelSynthOp_single hUB]
  rw [finPsiOp_def, ← Fin.sum_univ_eq_sum_range _ (n + 1)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [extendFin_of_lt _ k.isLt]

private lemma norm_finPsiOp_le_kernelSynthOp (q : ℝ) [Fact (1 ≤ q)] (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hUB : IsUpperKernelBounded q z hz) (n : ℕ) :
    ‖finPsiOp q n z (fun k _ ↦ hz k)‖ ≤ ‖kernelSynthOp q z hz hUB‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a ↦ ?_
  calc ‖finPsiOp q n z (fun k _ ↦ hz k) a‖
      = ‖kernelSynthOp q z hz hUB (finToSeqLp a)‖ := by rw [kernelSynthOp_finToSeqLp]
    _ ≤ ‖kernelSynthOp q z hz hUB‖ * ‖finToSeqLp a‖ := (kernelSynthOp q z hz hUB).le_opNorm _
    _ = ‖kernelSynthOp q z hz hUB‖ * ‖a‖ := by rw [norm_finToSeqLp]

/-- **Proposition 5.7 (`\label{tomatosoup}`, bounded case)** of
`Cheng_Felder_Interpolation.tex` (lines 1043--1077): when `(UB)` holds, the finite truncation
operator norms $\|\Psi_n\|$ converge monotonically to $\|\Psi\|$, which also equals the supremum of
the `(UB)` kernel-combination ratios over all nonzero finitely supported sequences. -/
theorem tendsto_norm_finPsiOp_of_isUpperKernelBounded (q : ℝ) [Fact (1 ≤ q)] (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hUB : IsUpperKernelBounded q z hz) :
    Tendsto (fun n : ℕ ↦ ‖finPsiOp q n z (fun k _ ↦ hz k)‖) atTop
      (𝓝 ‖kernelSynthOp q z hz hUB‖) ∧
      ‖kernelSynthOp q z hz hUB‖ = sSup {r : ℝ | ∃ c : ℕ →₀ ℂ, c ≠ 0 ∧
        r = ‖c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)‖ /
          (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q)} := by
  have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
  have hq_toReal : 0 < (ENNReal.ofReal q).toReal := by
    rw [ENNReal.toReal_ofReal hq0.le]; exact hq0
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ ‖finPsiOp q n z (fun k _ ↦ hz k)‖) :=
    ⟨‖kernelSynthOp q z hz hUB‖, fun _ ⟨n, hn⟩ ↦ hn ▸ norm_finPsiOp_le_kernelSynthOp q z hz hUB n⟩
  let L : ℝ := ⨆ n : ℕ, ‖finPsiOp q n z (fun k _ ↦ hz k)‖
  have hlim_L : Tendsto (fun n : ℕ ↦ ‖finPsiOp q n z (fun k _ ↦ hz k)‖) atTop (𝓝 L) :=
    tendsto_atTop_ciSup (monotone_norm_finPsiOp q z hz) hbdd
  have hnorm_le_L : ‖kernelSynthOp q z hz hUB‖ ≤ L := by
    refine ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg _)
      (le_ciSup hbdd 0)) fun x ↦ ?_
    let xN (N : ℕ) : PiLp (ENNReal.ofReal q) (fun _ : Fin (N + 1) ↦ ℂ) :=
      (WithLp.equiv (ENNReal.ofReal q) (Fin (N + 1) → ℂ)).symm fun k ↦ x k.1
    let P (N : ℕ) : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) := finToSeqLp (xN N)
    have hP_eq (N : ℕ) : P N = ∑ k ∈ Finset.range (N + 1), lp.single (ENNReal.ofReal q) k (x k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        dsimp [P, xN]; rw [extendFin_of_lt _ (Finset.mem_range.mp hk)]
    have hP_norm (N : ℕ) : ‖P N‖ ≤ ‖x‖ := by
      rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hq0, hP_eq]
      have hs := lp.norm_sum_single hq_toReal (fun k ↦ x k) (Finset.range (N + 1))
      have hc := lp.norm_compl_sum_single hq_toReal x (Finset.range (N + 1))
      rw [ENNReal.toReal_ofReal hq0.le] at hs hc
      have h0 : 0 ≤ ‖x - ∑ k ∈ Finset.range (N + 1), lp.single (ENNReal.ofReal q) k (x k)‖ ^ q :=
        Real.rpow_nonneg (norm_nonneg _) q
      linarith
    have hP_tendsto : Tendsto P atTop (𝓝 x) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsub_rpow : Tendsto (fun N : ℕ ↦ ‖P N - x‖ ^ q) atTop (𝓝 0) := by
        have hsum_nat : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), ‖x k‖ ^ q) atTop
            (𝓝 (‖x‖ ^ q)) := (lp_norm_rpow_eq_tsum' x).symm ▸
          ((lp_summable_rpow x).tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1))
        refine ((by simpa [sub_self] using (tendsto_const_nhds (x := ‖x‖ ^ q)).sub hsum_nat :
          Tendsto (fun N : ℕ ↦ ‖x‖ ^ q - ∑ k ∈ Finset.range (N + 1), ‖x k‖ ^ q)
            atTop (𝓝 0))).congr fun N ↦ ?_
        have hc := lp.norm_compl_sum_single hq_toReal x (Finset.range (N + 1))
        rw [ENNReal.toReal_ofReal hq0.le] at hc; rw [hP_eq, norm_sub_rev]; exact hc.symm
      have hcont := (Real.continuous_rpow_const (one_div_pos.mpr hq0).le).tendsto 0
      rw [Real.zero_rpow (one_div_ne_zero hq0.ne')] at hcont
      refine (hcont.comp hsub_rpow).congr fun N ↦ ?_
      dsimp [Function.comp_def]
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one]
    have hPsi_le (N : ℕ) : ‖kernelSynthOp q z hz hUB (P N)‖ ≤ L * ‖x‖ := calc
      ‖kernelSynthOp q z hz hUB (P N)‖ = ‖finPsiOp q N z (fun k _ ↦ hz k) (xN N)‖ := by
        dsimp [P]; rw [kernelSynthOp_finToSeqLp]
      _ ≤ ‖finPsiOp q N z (fun k _ ↦ hz k)‖ * ‖xN N‖ := (finPsiOp q N z _).le_opNorm _
      _ ≤ L * ‖P N‖ := by
          dsimp [P]; rw [norm_finToSeqLp]
          exact mul_le_mul_of_nonneg_right (le_ciSup hbdd N) (norm_nonneg _)
      _ ≤ L * ‖x‖ :=
          mul_le_mul_of_nonneg_left (hP_norm N) (le_trans (norm_nonneg _) (le_ciSup hbdd 0))
    exact le_of_tendsto (((kernelSynthOp q z hz hUB).continuous.norm.tendsto x).comp hP_tendsto)
      (Eventually.of_forall hPsi_le)
  have hL_eq : L = ‖kernelSynthOp q z hz hUB‖ :=
    le_antisymm (ciSup_le fun n ↦ norm_finPsiOp_le_kernelSynthOp q z hz hUB n) hnorm_le_L
  refine ⟨hL_eq ▸ hlim_L, ?_⟩
  let S : Set ℝ := {r : ℝ | ∃ c : ℕ →₀ ℂ, c ≠ 0 ∧
    r = ‖c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)‖ /
      (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q)}
  have hS_ne : S.Nonempty :=
    ⟨_, Finsupp.single 0 (1 : ℂ), Finsupp.single_ne_zero.mpr one_ne_zero, rfl⟩
  have hS_le : ∀ r ∈ S, r ≤ ‖kernelSynthOp q z hz hUB‖ := fun r ⟨c, hc, hr⟩ ↦ hr ▸
    (finsupp_ratio_le_norm_finPsiOp z hz c hc).trans
      (norm_finPsiOp_le_kernelSynthOp q z hz hUB (c.support.sup id))
  have hbdd_S : BddAbove S := ⟨‖kernelSynthOp q z hz hUB‖, hS_le⟩
  refine le_antisymm ?_ (csSup_le hS_ne hS_le)
  have hS_nn : 0 ≤ sSup S := Real.sSup_nonneg fun r ⟨c, _, hr⟩ ↦ by
    rw [hr]
    exact div_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity) _)
  rw [← hL_eq]; refine ciSup_le fun n ↦ ContinuousLinearMap.opNorm_le_bound _ hS_nn fun a ↦ ?_
  rcases eq_or_ne a 0 with rfl | ha; · simp
  obtain ⟨c, hc_ne, hc_sum, hc_norm⟩ := finPsiOp_eq_finsupp_sum n z hz a ha
  exact (div_le_iff₀ (norm_pos_iff.mpr ha)).mp (le_csSup hbdd_S ⟨c, hc_ne, by rw [hc_sum, hc_norm]⟩)

/-- **Proposition 5.7 (`\label{tomatosoup}`, unbounded case)** of
`Cheng_Felder_Interpolation.tex` (lines 1049, 1079): when distinct points $z_k \in B(0, 1)$
fail `(UB)`, the finite truncation operator norms $\|\Psi_n\|$ diverge to $+\infty$ and the
`(UB)` kernel-combination ratios are unbounded above. -/
theorem tendsto_norm_finPsiOp_atTop_of_not_isUpperKernelBounded (q : ℝ) [Fact (1 ≤ q)]
    (z : ℕ → ℂ) (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hinj : Function.Injective z)
    (hnot : ¬ IsUpperKernelBounded q z hz) :
    Tendsto (fun n : ℕ ↦ ‖finPsiOp q n z (fun k _ ↦ hz k)‖) atTop atTop ∧
      ¬ BddAbove {r : ℝ | ∃ c : ℕ →₀ ℂ, c ≠ 0 ∧
        r = ‖c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)‖ /
          (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q)} := by
  have h_unbdd : ∀ M : ℝ, ∃ c : ℕ →₀ ℂ, c ≠ 0 ∧
      M < ‖c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)‖ /
        (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q) := fun M ↦ by
    have hex : ¬ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ c : ℕ →₀ ℂ, c ≠ 0 →
        ‖c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)‖ /
          (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q) ≤ C₂ :=
      fun h ↦ hnot (isUpperKernelBounded_iff.mpr ⟨hinj, h⟩)
    push Not at hex
    obtain ⟨c, hc, hgt⟩ := hex (max M 1) (by positivity)
    exact ⟨c, hc, (le_max_left M 1).trans_lt hgt⟩
  refine ⟨Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_, fun ⟨B, hB⟩ ↦ ?_⟩
  · obtain ⟨c, hc, hgt⟩ := h_unbdd B
    exact ⟨c.support.sup id, fun n hn ↦ hgt.le.trans
      ((finsupp_ratio_le_norm_finPsiOp z hz c hc).trans (monotone_norm_finPsiOp q z hz hn))⟩
  · obtain ⟨c, hc, hgt⟩ := h_unbdd B
    exact absurd (hB ⟨c, hc, rfl⟩) (not_le_of_gt hgt)

end Proposition57

end LpAnalytic

end Papers.arxiv_2210_05823

end
