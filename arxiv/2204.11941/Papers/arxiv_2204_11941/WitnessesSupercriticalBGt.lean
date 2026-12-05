module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam H Nguyen, Marek Kimmel, "Stochastic
   Models of Stem Cells and Their Descendants under Different Criticality Assumptions",
   arXiv:2204.11941 (v1), https://arxiv.org/abs/2204.11941v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11941.AsymptoticExtinction

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Supercritical-B (-1 < theta1 < 0) Interior Witness (`arXiv:2204.11941v1`)

Constructs an explicit interior parameter bundle `P : StemCellParams` satisfying
`0 < P.lamA ∧ 0 < P.lamB ∧ 0 < P.alpha ∧ P.alpha < 1 ∧ 0 < P.p ∧ P.p < 1` in the supercritical
$B$-cell regime $-1 < \theta_1 < 0$ and verifies all hypotheses on `S = Ici (0 : ℝ)` at
`x = 0, y = 0` for Theorems 1(c) and 2(c) (both closed-form PGF and ODE-coupled backward-system
forms) of Nam H. Nguyen and Marek Kimmel, *Stochastic Models of Stem Cells and Their Descendants
under Different Criticality Assumptions* (`arXiv:2204.11941v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_11941.witness_theorem1c_and_2c_gt_neg_one_interior`: joint-hypothesis
  witness for Theorems 1(c) and 2(c) with $-1 < \theta_1 < 0$.

## Source correspondence

- `arxiv.tex`:
  - Section 4.2–4.3, Theorems 1(c) and 2(c) (`witness_theorem1c_and_2c_gt_neg_one_interior`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology

namespace Papers.arxiv_2204_11941

private lemma ordinaryHypergeometric_ofReal_eq (a b c w : ℝ) :
    ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (w : ℂ) =
      ((ordinaryHypergeometric a b c w : ℝ) : ℂ) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  have hpoch : ∀ r : ℝ, (ascPochhammer ℂ n).eval (r : ℂ) =
      (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) := fun r ↦ by
    induction n with
    | zero => simp
    | succ k ih => simp [ascPochhammer_succ_eval, ih]
  simp only [smul_eq_mul, hpoch]
  push_cast
  rfl

private lemma one_le_ordinaryHypergeometric_of_pos {a b c w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hw0 : 0 ≤ w) (hw1 : w < 1) :
    1 ≤ ordinaryHypergeometric a b c w := by
  have hnorm : ‖w‖ < 1 := by rwa [Real.norm_of_nonneg hw0]
  have hs := hasSum_ordinaryHypergeometric a b c hnorm
  have hnonneg : ∀ n : ℕ, 0 ≤ ordinaryHypergeometricCoefficient a b c n * w ^ n := fun n ↦ by
    have hpa : 0 < (ascPochhammer ℝ n).eval a := ascPochhammer_pos n a ha
    have hpb : 0 < (ascPochhammer ℝ n).eval b := ascPochhammer_pos n b hb
    have hpc : 0 < (ascPochhammer ℝ n).eval c := ascPochhammer_pos n c hc
    have hfac : (0 : ℝ) < n ! := Nat.cast_pos.mpr n.factorial_pos
    have hwn : 0 ≤ w ^ n := pow_nonneg hw0 n
    dsimp only [ordinaryHypergeometricCoefficient]
    positivity
  have hle := le_hasSum hs 0 fun n _ ↦ hnonneg n
  simpa [ordinaryHypergeometricCoefficient] using hle

private lemma ordinaryHypergeometric_le_geom_of_coeff_le {a b c w K : ℝ}
    (hK0 : 0 ≤ K) (hKw : K * w < 1) (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hcoeff : ∀ n : ℕ, ordinaryHypergeometricCoefficient a b c n ≤ K ^ n) :
    ordinaryHypergeometric a b c w ≤ (1 - K * w)⁻¹ := by
  have hnorm : ‖w‖ < 1 := by rwa [Real.norm_of_nonneg hw0]
  have hs := hasSum_ordinaryHypergeometric a b c hnorm
  have hgeom := (hasSum_geometric_of_lt_one (mul_nonneg hK0 hw0) hKw).congr_fun
    fun n : ℕ ↦ (mul_pow K w n).symm
  refine hasSum_le (fun n ↦ ?_) hs hgeom
  rw [mul_comm (K ^ n) (w ^ n), mul_comm _ (w ^ n)]
  exact mul_le_mul_of_nonneg_left (hcoeff n) (pow_nonneg hw0 n)

private lemma coeff_le_pow_of_step {a b c K : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hstep : ∀ n : ℕ, (a + n) * (b + n) ≤ K * ((c + n) * (1 + n))) :
    ∀ n : ℕ, ordinaryHypergeometricCoefficient a b c n ≤ K ^ n := by
  intro n
  induction n with
  | zero => simp [ordinaryHypergeometricCoefficient]
  | succ n ih =>
    have hcn : (0 : ℝ) < c + n := by positivity
    have h1n : (0 : ℝ) < 1 + n := by positivity
    have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hpc : (ascPochhammer ℝ n).eval c ≠ 0 := (ascPochhammer_pos n c hc).ne'
    have hnext : ordinaryHypergeometricCoefficient a b c (n + 1) =
        ((a + n) * (b + n) / ((c + n) * (1 + n))) *
          ordinaryHypergeometricCoefficient a b c n := by
      dsimp only [ordinaryHypergeometricCoefficient]
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
        Nat.factorial_succ]
      push_cast
      field_simp [hcn.ne', h1n.ne', hfac, hpc]
      ring
    have hratio_le : (a + n) * (b + n) / ((c + n) * (1 + n)) ≤ K :=
      (div_le_iff₀ (mul_pos hcn h1n)).mpr (hstep n)
    have hratio_nn : 0 ≤ (a + n) * (b + n) / ((c + n) * (1 + n)) := by positivity
    have hpa : 0 ≤ (ascPochhammer ℝ n).eval a := (ascPochhammer_pos n a ha).le
    have hpb : 0 ≤ (ascPochhammer ℝ n).eval b := (ascPochhammer_pos n b hb).le
    have hpc_nn : 0 ≤ (ascPochhammer ℝ n).eval c := (ascPochhammer_pos n c hc).le
    have hc_nn : 0 ≤ ordinaryHypergeometricCoefficient a b c n := by
      dsimp only [ordinaryHypergeometricCoefficient]
      positivity
    rw [hnext, pow_succ']
    exact mul_le_mul hratio_le ih hc_nn (hratio_nn.trans hratio_le)

private lemma gt_f0p_bounds :
    (1 : ℝ) ≤ ordinaryHypergeometric (4 / 25 : ℝ) (4 / 25) (1 / 25) (49 / 625 : ℝ) ∧
    ordinaryHypergeometric (4 / 25 : ℝ) (4 / 25) (1 / 25) (49 / 625 : ℝ) ≤ 12 / 11 := by
  have hge : (1 : ℝ) ≤ ordinaryHypergeometric (4 / 25 : ℝ) (4 / 25) (1 / 25) (49 / 625 : ℝ) :=
    one_le_ordinaryHypergeometric_of_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hle : ordinaryHypergeometric (4 / 25 : ℝ) (4 / 25) (1 / 25) (49 / 625 : ℝ) ≤
      (1 - (1 : ℝ) * (49 / 625 : ℝ))⁻¹ :=
    ordinaryHypergeometric_le_geom_of_coeff_le zero_le_one (by norm_num)
      (by norm_num) (by norm_num)
      (coeff_le_pow_of_step (by norm_num) (by norm_num) (by norm_num) fun n ↦ by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith only [hn])
  exact ⟨hge, hle.trans (by norm_num)⟩

private lemma gt_f1p_bounds :
    (1 : ℝ) ≤ ordinaryHypergeometric (29 / 25 : ℝ) (29 / 25) (26 / 25) (49 / 625 : ℝ) ∧
    ordinaryHypergeometric (29 / 25 : ℝ) (29 / 25) (26 / 25) (49 / 625 : ℝ) ≤ 3 / 2 := by
  have hge : (1 : ℝ) ≤ ordinaryHypergeometric (29 / 25 : ℝ) (29 / 25) (26 / 25) (49 / 625 : ℝ) :=
    one_le_ordinaryHypergeometric_of_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hle : ordinaryHypergeometric (29 / 25 : ℝ) (29 / 25) (26 / 25) (49 / 625 : ℝ) ≤
      (1 - (4 : ℝ) * (49 / 625 : ℝ))⁻¹ :=
    ordinaryHypergeometric_le_geom_of_coeff_le (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (coeff_le_pow_of_step (by norm_num) (by norm_num) (by norm_num) fun n ↦ by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith only [hn])
  exact ⟨hge, hle.trans (by norm_num)⟩

private lemma gt_f0m_bounds {w : ℝ} (hw0 : 0 ≤ w) (hw_le : w ≤ 49 / 625) :
    (1 : ℝ) ≤ ordinaryHypergeometric (28 / 25 : ℝ) (28 / 25) (49 / 25) w ∧
    ordinaryHypergeometric (28 / 25 : ℝ) (28 / 25) (49 / 25) w ≤ 6 / 5 := by
  have hw_lt : w < 1 := by linarith only [hw_le]
  have hge : (1 : ℝ) ≤ ordinaryHypergeometric (28 / 25 : ℝ) (28 / 25) (49 / 25) w :=
    one_le_ordinaryHypergeometric_of_pos (by norm_num) (by norm_num) (by norm_num) hw0 hw_lt
  have hKw : (1 : ℝ) * w < 1 := by linarith only [hw_le]
  have hle : ordinaryHypergeometric (28 / 25 : ℝ) (28 / 25) (49 / 25) w ≤
      (1 - (1 : ℝ) * w)⁻¹ :=
    ordinaryHypergeometric_le_geom_of_coeff_le zero_le_one hKw hw0 hw_lt
      (coeff_le_pow_of_step (by norm_num) (by norm_num) (by norm_num) fun n ↦ by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith only [hn])
  have hinv : (1 - (1 : ℝ) * w)⁻¹ ≤ 6 / 5 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith only [hw_le])]
    linarith only [hw_le]
  exact ⟨hge, hle.trans hinv⟩

private lemma gt_f1m_ge :
    (1 : ℝ) ≤ ordinaryHypergeometric (53 / 25 : ℝ) (53 / 25) (74 / 25) (49 / 625) :=
  one_le_ordinaryHypergeometric_of_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private def witnessParamsGt : StemCellParams :=
  StemCellParams.ofStrict 9 16 (1 / 2) (7 / 32)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma witnessParamsGt_q : witnessParamsGt.q = 25 / 32 := by
  dsimp only [witnessParamsGt]; rw [StemCellParams.ofStrict_q]; norm_num

private lemma witnessParamsGt_p : witnessParamsGt.p = 7 / 32 := by
  dsimp only [witnessParamsGt]; rw [StemCellParams.ofStrict_p]

private lemma witnessParamsGt_alpha : witnessParamsGt.alpha = 1 / 2 := by
  dsimp only [witnessParamsGt]; rw [StemCellParams.ofStrict_alpha]

private lemma witnessParamsGt_lamA : witnessParamsGt.lamA = 9 := by
  dsimp only [witnessParamsGt]; rw [StemCellParams.ofStrict_lamA]

private lemma witnessParamsGt_lamB : witnessParamsGt.lamB = 16 := by
  dsimp only [witnessParamsGt]; rw [StemCellParams.ofStrict_lamB]

private lemma witnessParamsGt_isSupercriticalB : witnessParamsGt.IsSupercriticalB := by
  rw [StemCellParams.isSupercriticalB_iff, witnessParamsGt_q, witnessParamsGt_p]; norm_num

private lemma witnessParamsGt_interior :
    0 < witnessParamsGt.lamA ∧ 0 < witnessParamsGt.lamB ∧ 0 < witnessParamsGt.alpha ∧
    witnessParamsGt.alpha < 1 ∧ 0 < witnessParamsGt.p ∧ witnessParamsGt.p < 1 := by
  rw [witnessParamsGt_lamA, witnessParamsGt_lamB, witnessParamsGt_alpha, witnessParamsGt_p]
  norm_num

private lemma witnessParamsGt_mu : noncriticalBMu witnessParamsGt = -1 := by
  rw [noncriticalBMu_def, witnessParamsGt_q, witnessParamsGt_p, witnessParamsGt_lamA,
    witnessParamsGt_lamB]
  norm_num

private lemma witnessParamsGt_theta1Real : noncriticalBTheta1Real witnessParamsGt = -24 / 25 := by
  rw [noncriticalBTheta1Real_def, witnessParamsGt_mu, witnessParamsGt_q,
    witnessParamsGt_alpha, witnessParamsGt_p]
  have hdisc : (25 / 32 : ℝ) ^ 2 - 4 * (1 / 2) * (1 - 1 / 2) * (7 / 32) ^ 2 = (24 / 32) ^ 2 := by
    norm_num
  rw [hdisc, Real.sqrt_sq (by norm_num)]
  norm_num

private lemma witnessParamsGt_theta1 : noncriticalBTheta1 witnessParamsGt = -24 / 25 := by
  rw [noncriticalBTheta1_def, witnessParamsGt_mu, witnessParamsGt_q,
    witnessParamsGt_alpha, witnessParamsGt_p]
  push_cast
  have hdisc : ((25 / 32 : ℂ) ^ 2 - 4 * (1 / 2 : ℂ) * (1 - 1 / 2) * (7 / 32) ^ 2) =
      ((576 / 1024 : ℝ) : ℂ) := by norm_num
  rw [hdisc, show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by norm_num)]
  have hsqrt : (576 / 1024 : ℝ) ^ (1 / 2 : ℝ) = 24 / 32 := by
    rw [← Real.sqrt_eq_rpow, show (576 / 1024 : ℝ) = (24 / 32) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

private lemma witnessParamsGt_theta2 : noncriticalBTheta2 witnessParamsGt = 7 / 25 := by
  rw [noncriticalBTheta2_def, witnessParamsGt_mu, witnessParamsGt_q,
    witnessParamsGt_alpha, witnessParamsGt_p]
  push_cast
  have hdisc : ((25 / 32 : ℂ) ^ 2 -
      4 * (1 / 2 : ℂ) * (1 - 1 / 2) * (-1 : ℂ) * (7 / 32 - 25 / 32)) =
      ((49 / 1024 : ℝ) : ℂ) := by norm_num
  rw [hdisc, show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by norm_num)]
  have hsqrt : (49 / 1024 : ℝ) ^ (1 / 2 : ℝ) = 7 / 32 := by
    rw [← Real.sqrt_eq_rpow, show (49 / 1024 : ℝ) = (7 / 32) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

private lemma witnessParamsGt_theta3 : noncriticalBTheta3 witnessParamsGt = 0 := by
  rw [noncriticalBTheta3_def, witnessParamsGt_mu, witnessParamsGt_alpha]; norm_num

private lemma witnessParamsGt_zBar : noncriticalBP witnessParamsGt 0 = ((49 / 1024 : ℝ) : ℂ) := by
  rw [noncriticalBP_def, witnessParamsGt_p]; norm_num

private lemma witnessParamsGt_q2 : (witnessParamsGt.q : ℂ) ^ 2 = ((625 / 1024 : ℝ) : ℂ) := by
  rw [witnessParamsGt_q]; norm_num

private lemma witnessParamsGt_kappa : noncriticalBKappa witnessParamsGt 0 0 = 256 / 225 := by
  rw [noncriticalBKappa_def, witnessParamsGt_zBar, witnessParamsGt_mu, witnessParamsGt_q,
    witnessParamsGt_theta2, witnessParamsGt_alpha]
  norm_num

private lemma witnessParamsGt_c_plus (n : ℕ) :
    1 + noncriticalBTheta1 witnessParamsGt + n ≠ 0 := by
  rw [witnessParamsGt_theta1]
  have hpos : (0 : ℝ) < 1 + (-24 / 25 : ℝ) + n := by positivity
  have hcast : (1 : ℂ) + (-24 / 25) + n = (((1 + (-24 / 25 : ℝ) + n : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hcast]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

private lemma witnessParamsGt_c_minus (n : ℕ) :
    1 - noncriticalBTheta1 witnessParamsGt + n ≠ 0 := by
  rw [witnessParamsGt_theta1]
  have hpos : (0 : ℝ) < 1 - (-24 / 25 : ℝ) + n := by positivity
  have hcast : (1 : ℂ) - (-24 / 25) + n = (((1 - (-24 / 25 : ℝ) + n : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hcast]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

private lemma witnessParamsGt_z (t : ℝ) :
    noncriticalBZ witnessParamsGt 0 t = ((49 / 1024 * Real.exp (-9 * t) : ℝ) : ℂ) := by
  rw [noncriticalBZ_def, witnessParamsGt_zBar, witnessParamsGt_lamB, witnessParamsGt_p,
    witnessParamsGt_q]
  rw [show ((16 : ℝ) : ℂ) * (((7 / 32 : ℝ) : ℂ) - ((25 / 32 : ℝ) : ℂ)) * (t : ℂ) =
      ((-9 * t : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul]

private lemma zBarGt_cpow_p :
    (noncriticalBP witnessParamsGt 0) ^ ((1 + noncriticalBTheta1 witnessParamsGt) / 2) =
      (((49 / 1024 : ℝ) ^ (1 / 50 : ℝ) : ℝ) : ℂ) := by
  rw [witnessParamsGt_zBar, witnessParamsGt_theta1,
    show ((1 : ℂ) + (-24 / 25)) / 2 = ((1 / 50 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by norm_num)]

private lemma zBarGt_cpow_np :
    (noncriticalBP witnessParamsGt 0) ^ (-(1 + noncriticalBTheta1 witnessParamsGt) / 2) =
      (((49 / 1024 : ℝ) ^ (-1 / 50 : ℝ) : ℝ) : ℂ) := by
  rw [witnessParamsGt_zBar, witnessParamsGt_theta1,
    show -((1 : ℂ) + (-24 / 25)) / 2 = ((-1 / 50 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by norm_num)]

private lemma zBarGt_cpow_m :
    (noncriticalBP witnessParamsGt 0) ^ ((1 - noncriticalBTheta1 witnessParamsGt) / 2) =
      (((49 / 1024 : ℝ) ^ (49 / 50 : ℝ) : ℝ) : ℂ) := by
  rw [witnessParamsGt_zBar, witnessParamsGt_theta1,
    show ((1 : ℂ) - (-24 / 25)) / 2 = ((49 / 50 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by norm_num)]

private lemma zBarGt_cpow_nm :
    (noncriticalBP witnessParamsGt 0) ^ (-(1 - noncriticalBTheta1 witnessParamsGt) / 2) =
      (((49 / 1024 : ℝ) ^ (-49 / 50 : ℝ) : ℝ) : ℂ) := by
  rw [witnessParamsGt_zBar, witnessParamsGt_theta1,
    show -((1 : ℂ) - (-24 / 25)) / 2 = ((-49 / 50 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by norm_num)]

private lemma zBarGt_inv50 :
    (49 / 1024 : ℝ) ^ (-1 / 50 : ℝ) = (49 / 1024 : ℝ) ^ (49 / 50 : ℝ) * (1024 / 49 : ℝ) := by
  have hdiv : (49 / 1024 : ℝ) ^ (49 / 50 : ℝ) / (49 / 1024 : ℝ) ^ (1 : ℝ) =
      (49 / 1024 : ℝ) ^ (49 / 50 - 1 : ℝ) :=
    (Real.rpow_sub (by norm_num) (49 / 50) 1).symm
  have hexp : (49 / 50 : ℝ) - 1 = -1 / 50 := by norm_num
  have h1 : (49 / 1024 : ℝ) ^ (1 : ℝ) = 49 / 1024 := Real.rpow_one _
  rw [hexp, h1] at hdiv
  rw [← hdiv]
  ring

private lemma zBarGt_inv4950 :
    (49 / 1024 : ℝ) ^ (-49 / 50 : ℝ) = (49 / 1024 : ℝ) ^ (1 / 50 : ℝ) * (1024 / 49 : ℝ) := by
  have hdiv : (49 / 1024 : ℝ) ^ (1 / 50 : ℝ) / (49 / 1024 : ℝ) ^ (1 : ℝ) =
      (49 / 1024 : ℝ) ^ (1 / 50 - 1 : ℝ) :=
    (Real.rpow_sub (by norm_num) (1 / 50) 1).symm
  have hexp : (1 / 50 : ℝ) - 1 = -49 / 50 := by norm_num
  have h1 : (49 / 1024 : ℝ) ^ (1 : ℝ) = 49 / 1024 := Real.rpow_one _
  rw [hexp, h1] at hdiv
  rw [← hdiv]
  ring

private lemma zBarGt_prod_pow :
    (49 / 1024 : ℝ) ^ (1 / 50 : ℝ) * (49 / 1024 : ℝ) ^ (49 / 50 : ℝ) = 49 / 1024 := by
  rw [← Real.rpow_add (by norm_num), show (1 / 50 : ℝ) + 49 / 50 = 1 by norm_num, Real.rpow_one]

private lemma gt_f0p_eq :
    noncriticalBF0Plus witnessParamsGt (noncriticalBP witnessParamsGt 0) =
      ((ordinaryHypergeometric (4 / 25 : ℝ) (4 / 25) (1 / 25) (49 / 625) : ℝ) : ℂ) := by
  rw [noncriticalBF0Plus_def, witnessParamsGt_theta1, witnessParamsGt_theta2,
    witnessParamsGt_theta3, witnessParamsGt_zBar, witnessParamsGt_q2]
  have h1 : ((1 : ℂ) + (-24 / 25) + 7 / 25 + 0) / 2 = ((4 / 25 : ℝ) : ℂ) := by norm_num
  have h2 : ((1 : ℂ) + (-24 / 25) + 7 / 25 - 0) / 2 = ((4 / 25 : ℝ) : ℂ) := by norm_num
  have h3 : (1 : ℂ) + (-24 / 25) = ((1 / 25 : ℝ) : ℂ) := by norm_num
  have h4 : ((49 / 1024 : ℝ) : ℂ) / ((625 / 1024 : ℝ) : ℂ) = ((49 / 625 : ℝ) : ℂ) := by norm_num
  rw [h1, h2, h3, h4, ordinaryHypergeometric_ofReal_eq]

private lemma gt_f1p_eq :
    noncriticalBF1Plus witnessParamsGt (noncriticalBP witnessParamsGt 0) =
      ((ordinaryHypergeometric (29 / 25 : ℝ) (29 / 25) (26 / 25) (49 / 625) : ℝ) : ℂ) := by
  rw [noncriticalBF1Plus_def, witnessParamsGt_theta1, witnessParamsGt_theta2,
    witnessParamsGt_theta3, witnessParamsGt_zBar, witnessParamsGt_q2]
  have h1 : 1 + ((1 : ℂ) + (-24 / 25) + 7 / 25 + 0) / 2 = ((29 / 25 : ℝ) : ℂ) := by norm_num
  have h2 : 1 + ((1 : ℂ) + (-24 / 25) + 7 / 25 - 0) / 2 = ((29 / 25 : ℝ) : ℂ) := by norm_num
  have h3 : (2 : ℂ) + (-24 / 25) = ((26 / 25 : ℝ) : ℂ) := by norm_num
  have h4 : ((49 / 1024 : ℝ) : ℂ) / ((625 / 1024 : ℝ) : ℂ) = ((49 / 625 : ℝ) : ℂ) := by norm_num
  rw [h1, h2, h3, h4, ordinaryHypergeometric_ofReal_eq]

private lemma gt_f0m_eq :
    noncriticalBF0Minus witnessParamsGt (noncriticalBP witnessParamsGt 0) =
      ((ordinaryHypergeometric (28 / 25 : ℝ) (28 / 25) (49 / 25) (49 / 625) : ℝ) : ℂ) := by
  rw [noncriticalBF0Minus_def, witnessParamsGt_theta1, witnessParamsGt_theta2,
    witnessParamsGt_theta3, witnessParamsGt_zBar, witnessParamsGt_q2]
  have h1 : ((1 : ℂ) - (-24 / 25) + 7 / 25 + 0) / 2 = ((28 / 25 : ℝ) : ℂ) := by norm_num
  have h2 : ((1 : ℂ) - (-24 / 25) + 7 / 25 - 0) / 2 = ((28 / 25 : ℝ) : ℂ) := by norm_num
  have h3 : (1 : ℂ) - (-24 / 25) = ((49 / 25 : ℝ) : ℂ) := by norm_num
  have h4 : ((49 / 1024 : ℝ) : ℂ) / ((625 / 1024 : ℝ) : ℂ) = ((49 / 625 : ℝ) : ℂ) := by norm_num
  rw [h1, h2, h3, h4, ordinaryHypergeometric_ofReal_eq]

private lemma gt_f1m_eq :
    noncriticalBF1Minus witnessParamsGt (noncriticalBP witnessParamsGt 0) =
      ((ordinaryHypergeometric (53 / 25 : ℝ) (53 / 25) (74 / 25) (49 / 625) : ℝ) : ℂ) := by
  rw [noncriticalBF1Minus_def, witnessParamsGt_theta1, witnessParamsGt_theta2,
    witnessParamsGt_theta3, witnessParamsGt_zBar, witnessParamsGt_q2]
  have h1 : 1 + ((1 : ℂ) - (-24 / 25) + 7 / 25 + 0) / 2 = ((53 / 25 : ℝ) : ℂ) := by norm_num
  have h2 : 1 + ((1 : ℂ) - (-24 / 25) + 7 / 25 - 0) / 2 = ((53 / 25 : ℝ) : ℂ) := by norm_num
  have h3 : (2 : ℂ) - (-24 / 25) = ((74 / 25 : ℝ) : ℂ) := by norm_num
  have h4 : ((49 / 1024 : ℝ) : ℂ) / ((625 / 1024 : ℝ) : ℂ) = ((49 / 625 : ℝ) : ℂ) := by norm_num
  rw [h1, h2, h3, h4, ordinaryHypergeometric_ofReal_eq]

private lemma gt_den_eq (f0m f1m : ℝ)
    (hf0m_eq : noncriticalBF0Minus witnessParamsGt (noncriticalBP witnessParamsGt 0) = (f0m : ℂ))
    (hf1m_eq : noncriticalBF1Minus witnessParamsGt (noncriticalBP witnessParamsGt 0) = (f1m : ℂ)) :
    ((1 - noncriticalBTheta1 witnessParamsGt) / 2 *
        (noncriticalBP witnessParamsGt 0) ^ (-(1 + noncriticalBTheta1 witnessParamsGt) / 2) *
        noncriticalBF0Minus witnessParamsGt (noncriticalBP witnessParamsGt 0) +
      ((1 - noncriticalBTheta1 witnessParamsGt + noncriticalBTheta2 witnessParamsGt) ^ 2 -
        (noncriticalBTheta3 witnessParamsGt) ^ 2) /
        (4 * (witnessParamsGt.q : ℂ) ^ 2 * (1 - noncriticalBTheta1 witnessParamsGt)) *
        (noncriticalBP witnessParamsGt 0) ^ ((1 - noncriticalBTheta1 witnessParamsGt) / 2) *
        noncriticalBF1Minus witnessParamsGt (noncriticalBP witnessParamsGt 0)) -
    (noncriticalBP witnessParamsGt 0) ^ ((1 - noncriticalBTheta1 witnessParamsGt) / 2) *
      noncriticalBF0Minus witnessParamsGt (noncriticalBP witnessParamsGt 0) *
      noncriticalBKappa witnessParamsGt 0 0 =
    ((((49 / 1024 : ℝ) ^ (49 / 50 : ℝ) *
      ((4352 / 225 : ℝ) * f0m + (16384 / 15625 : ℝ) * f1m)) : ℝ) : ℂ) := by
  rw [zBarGt_cpow_np, zBarGt_cpow_m, hf0m_eq, hf1m_eq, witnessParamsGt_kappa,
    witnessParamsGt_theta1, witnessParamsGt_theta2, witnessParamsGt_theta3, witnessParamsGt_q,
    zBarGt_inv50]
  push_cast
  have hcoeff : ((1 - (-24 / 25 : ℂ) + 7 / 25) ^ 2 - (0 : ℂ) ^ 2) /
      (4 * (25 / 32 : ℂ) ^ 2 * (1 - (-24 / 25 : ℂ))) = (16384 / 15625 : ℂ) := by norm_num
  rw [hcoeff]
  ring

private lemma gt_C_denom_aux (f0m f1m : ℝ) (hf0m : 1 ≤ f0m) (hf1m : 1 ≤ f1m)
    (hf0m_eq : noncriticalBF0Minus witnessParamsGt (noncriticalBP witnessParamsGt 0) = (f0m : ℂ))
    (hf1m_eq : noncriticalBF1Minus witnessParamsGt (noncriticalBP witnessParamsGt 0) = (f1m : ℂ)) :
    ((1 - noncriticalBTheta1 witnessParamsGt) / 2 *
        (noncriticalBP witnessParamsGt 0) ^ (-(1 + noncriticalBTheta1 witnessParamsGt) / 2) *
        noncriticalBF0Minus witnessParamsGt (noncriticalBP witnessParamsGt 0) +
      ((1 - noncriticalBTheta1 witnessParamsGt + noncriticalBTheta2 witnessParamsGt) ^ 2 -
        (noncriticalBTheta3 witnessParamsGt) ^ 2) /
        (4 * (witnessParamsGt.q : ℂ) ^ 2 * (1 - noncriticalBTheta1 witnessParamsGt)) *
        (noncriticalBP witnessParamsGt 0) ^ ((1 - noncriticalBTheta1 witnessParamsGt) / 2) *
        noncriticalBF1Minus witnessParamsGt (noncriticalBP witnessParamsGt 0)) -
    (noncriticalBP witnessParamsGt 0) ^ ((1 - noncriticalBTheta1 witnessParamsGt) / 2) *
      noncriticalBF0Minus witnessParamsGt (noncriticalBP witnessParamsGt 0) *
      noncriticalBKappa witnessParamsGt 0 0 ≠ 0 := by
  have hz49 : 0 < (49 / 1024 : ℝ) ^ (49 / 50 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hinner : 0 < (4352 / 225 : ℝ) * f0m + (16384 / 15625 : ℝ) * f1m := by
    linarith only [hf0m, hf1m]
  have hpos : 0 < (49 / 1024 : ℝ) ^ (49 / 50 : ℝ) *
      ((4352 / 225 : ℝ) * f0m + (16384 / 15625 : ℝ) * f1m) := mul_pos hz49 hinner
  rw [gt_den_eq f0m f1m hf0m_eq hf1m_eq]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

private lemma gt_wronsk_pos (f0p f1p f0m f1m : ℝ)
    (hf0p : 1 ≤ f0p) (hf1p_le : f1p ≤ 3 / 2) (hf0m : 1 ≤ f0m) (hf1m : 1 ≤ f1m) :
    0 < (49 / 1024 : ℝ) *
      ((512 / 25 : ℝ) * f0p * f0m + (16384 / 15625 : ℝ) * f0p * f1m -
        ((512 / 1225 : ℝ) * f0p * f0m + (16384 / 15625 : ℝ) * f1p * f0m)) := by
  have hpoly :
      (512 / 25 : ℝ) * f0p * f0m + (16384 / 15625 : ℝ) * f0p * f1m -
        ((512 / 1225 : ℝ) * f0p * f0m + (16384 / 15625 : ℝ) * f1p * f0m) =
      f0m * ((24576 / 1225 : ℝ) * f0p - (16384 / 15625 : ℝ) * f1p) +
        (16384 / 15625 : ℝ) * f0p * f1m := by ring
  rw [hpoly]
  have ht1 : 18 ≤ (24576 / 1225 : ℝ) * f0p - (16384 / 15625 : ℝ) * f1p := by
    linarith only [hf0p, hf1p_le]
  have ht2 : 18 ≤ f0m * ((24576 / 1225 : ℝ) * f0p - (16384 / 15625 : ℝ) * f1p) := by
    nlinarith only [hf0m, ht1]
  have ht3 : 0 ≤ (16384 / 15625 : ℝ) * f0p * f1m := by nlinarith only [hf0p, hf1m]
  exact mul_pos (by norm_num) (by linarith only [ht2, ht3])

private lemma gt_wronsk_aux (f0p f1p f0m f1m : ℝ)
    (hf0p : 1 ≤ f0p) (hf1p_le : f1p ≤ 3 / 2) (hf0m : 1 ≤ f0m) (hf1m : 1 ≤ f1m)
    (hf0p_eq : noncriticalBF0Plus witnessParamsGt (noncriticalBP witnessParamsGt 0) = (f0p : ℂ))
    (hf1p_eq : noncriticalBF1Plus witnessParamsGt (noncriticalBP witnessParamsGt 0) = (f1p : ℂ))
    (hf0m_eq : noncriticalBF0Minus witnessParamsGt (noncriticalBP witnessParamsGt 0) = (f0m : ℂ))
    (hf1m_eq : noncriticalBF1Minus witnessParamsGt (noncriticalBP witnessParamsGt 0) = (f1m : ℂ)) :
    (noncriticalBP witnessParamsGt 0) ^ ((1 + noncriticalBTheta1 witnessParamsGt) / 2) *
      noncriticalBF0Plus witnessParamsGt (noncriticalBP witnessParamsGt 0) *
      ((1 - noncriticalBTheta1 witnessParamsGt) / 2 *
        (noncriticalBP witnessParamsGt 0) ^ (-(1 + noncriticalBTheta1 witnessParamsGt) / 2) *
        noncriticalBF0Minus witnessParamsGt (noncriticalBP witnessParamsGt 0) +
        ((1 - noncriticalBTheta1 witnessParamsGt + noncriticalBTheta2 witnessParamsGt) ^ 2 -
          (noncriticalBTheta3 witnessParamsGt) ^ 2) /
          (4 * (witnessParamsGt.q : ℂ) ^ 2 * (1 - noncriticalBTheta1 witnessParamsGt)) *
          (noncriticalBP witnessParamsGt 0) ^ ((1 - noncriticalBTheta1 witnessParamsGt) / 2) *
          noncriticalBF1Minus witnessParamsGt (noncriticalBP witnessParamsGt 0)) -
    ((1 + noncriticalBTheta1 witnessParamsGt) / 2 *
        (noncriticalBP witnessParamsGt 0) ^ (-(1 - noncriticalBTheta1 witnessParamsGt) / 2) *
        noncriticalBF0Plus witnessParamsGt (noncriticalBP witnessParamsGt 0) +
      ((1 + noncriticalBTheta1 witnessParamsGt + noncriticalBTheta2 witnessParamsGt) ^ 2 -
        (noncriticalBTheta3 witnessParamsGt) ^ 2) /
        (4 * (witnessParamsGt.q : ℂ) ^ 2 * (1 + noncriticalBTheta1 witnessParamsGt)) *
        (noncriticalBP witnessParamsGt 0) ^ ((1 + noncriticalBTheta1 witnessParamsGt) / 2) *
        noncriticalBF1Plus witnessParamsGt (noncriticalBP witnessParamsGt 0)) *
      ((noncriticalBP witnessParamsGt 0) ^ ((1 - noncriticalBTheta1 witnessParamsGt) / 2) *
        noncriticalBF0Minus witnessParamsGt (noncriticalBP witnessParamsGt 0)) ≠ 0 := by
  have hpos := gt_wronsk_pos f0p f1p f0m f1m hf0p hf1p_le hf0m hf1m
  rw [zBarGt_cpow_p, zBarGt_cpow_np, zBarGt_cpow_m, zBarGt_cpow_nm,
    hf0p_eq, hf1p_eq, hf0m_eq, hf1m_eq, witnessParamsGt_theta1, witnessParamsGt_theta2,
    witnessParamsGt_theta3, witnessParamsGt_q, zBarGt_inv50, zBarGt_inv4950]
  push_cast
  have hc1 : ((1 - (-24 / 25 : ℂ) + 7 / 25) ^ 2 - (0 : ℂ) ^ 2) /
      (4 * (25 / 32 : ℂ) ^ 2 * (1 - (-24 / 25 : ℂ))) = (16384 / 15625 : ℂ) := by norm_num
  have hc2 : ((1 + (-24 / 25 : ℂ) + 7 / 25) ^ 2 - (0 : ℂ) ^ 2) /
      (4 * (25 / 32 : ℂ) ^ 2 * (1 + (-24 / 25 : ℂ))) = (16384 / 15625 : ℂ) := by norm_num
  have hpowC : (((49 / 1024 : ℝ) ^ (1 / 50 : ℝ) : ℝ) : ℂ) *
      (((49 / 1024 : ℝ) ^ (49 / 50 : ℝ) : ℝ) : ℂ) = (49 / 1024 : ℂ) := by
    rw [← Complex.ofReal_mul, zBarGt_prod_pow]; norm_num
  have heq :
      (((49 / 1024 : ℝ) ^ (1 / 50 : ℝ) : ℝ) : ℂ) * (f0p : ℂ) *
        ((1 - (-24 / 25 : ℂ)) / 2 *
          ((((49 / 1024 : ℝ) ^ (49 / 50 : ℝ) : ℝ) : ℂ) * (1024 / 49)) * (f0m : ℂ) +
          ((1 - (-24 / 25 : ℂ) + 7 / 25) ^ 2 - (0 : ℂ) ^ 2) /
            (4 * (25 / 32 : ℂ) ^ 2 * (1 - (-24 / 25 : ℂ))) *
            (((49 / 1024 : ℝ) ^ (49 / 50 : ℝ) : ℝ) : ℂ) * (f1m : ℂ)) -
      ((1 + (-24 / 25 : ℂ)) / 2 *
          ((((49 / 1024 : ℝ) ^ (1 / 50 : ℝ) : ℝ) : ℂ) * (1024 / 49)) * (f0p : ℂ) +
        ((1 + (-24 / 25 : ℂ) + 7 / 25) ^ 2 - (0 : ℂ) ^ 2) /
          (4 * (25 / 32 : ℂ) ^ 2 * (1 + (-24 / 25 : ℂ))) *
          (((49 / 1024 : ℝ) ^ (1 / 50 : ℝ) : ℝ) : ℂ) * (f1p : ℂ)) *
        ((((49 / 1024 : ℝ) ^ (49 / 50 : ℝ) : ℝ) : ℂ) * (f0m : ℂ)) =
      (((49 / 1024 : ℝ) *
        ((512 / 25 : ℝ) * f0p * f0m + (16384 / 15625 : ℝ) * f0p * f1m -
          ((512 / 1225 : ℝ) * f0p * f0m + (16384 / 15625 : ℝ) * f1p * f0m)) : ℝ) : ℂ) := by
    rw [hc1, hc2]
    push_cast
    calc _ = ((((49 / 1024 : ℝ) ^ (1 / 50 : ℝ) : ℝ) : ℂ) *
            (((49 / 1024 : ℝ) ^ (49 / 50 : ℝ) : ℝ) : ℂ)) *
            ((512 / 25 : ℂ) * (f0p : ℂ) * (f0m : ℂ) +
              (16384 / 15625 : ℂ) * (f0p : ℂ) * (f1m : ℂ) -
              ((512 / 1225 : ℂ) * (f0p : ℂ) * (f0m : ℂ) +
                (16384 / 15625 : ℂ) * (f1p : ℂ) * (f0m : ℂ))) := by ring
      _ = _ := by rw [hpowC]
  rw [heq]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

private def gtC0 (f0p f1p f0m f1m : ℝ) : ℝ :=
  ((49 / 1024 : ℝ) ^ (1 / 50 : ℝ) *
      ((7936 / 11025 : ℝ) * f0p - (16384 / 15625 : ℝ) * f1p)) /
    ((49 / 1024 : ℝ) ^ (49 / 50 : ℝ) *
      ((4352 / 225 : ℝ) * f0m + (16384 / 15625 : ℝ) * f1m))

private lemma gt_c0_eq_aux (f0p f1p f0m f1m : ℝ)
    (hf0p_eq : noncriticalBF0Plus witnessParamsGt (noncriticalBP witnessParamsGt 0) = (f0p : ℂ))
    (hf1p_eq : noncriticalBF1Plus witnessParamsGt (noncriticalBP witnessParamsGt 0) = (f1p : ℂ))
    (hf0m_eq : noncriticalBF0Minus witnessParamsGt (noncriticalBP witnessParamsGt 0) = (f0m : ℂ))
    (hf1m_eq : noncriticalBF1Minus witnessParamsGt (noncriticalBP witnessParamsGt 0) = (f1m : ℂ)) :
    noncriticalBConstC witnessParamsGt 0 0 = (gtC0 f0p f1p f0m f1m : ℂ) := by
  rw [noncriticalBConstC_def]
  dsimp only
  have hden := gt_den_eq f0m f1m hf0m_eq hf1m_eq
  have hnum :
      (noncriticalBP witnessParamsGt 0) ^ ((1 + noncriticalBTheta1 witnessParamsGt) / 2) *
        noncriticalBF0Plus witnessParamsGt (noncriticalBP witnessParamsGt 0) *
        noncriticalBKappa witnessParamsGt 0 0 -
      ((1 + noncriticalBTheta1 witnessParamsGt) / 2 *
          (noncriticalBP witnessParamsGt 0) ^ (-(1 - noncriticalBTheta1 witnessParamsGt) / 2) *
          noncriticalBF0Plus witnessParamsGt (noncriticalBP witnessParamsGt 0) +
        ((1 + noncriticalBTheta1 witnessParamsGt + noncriticalBTheta2 witnessParamsGt) ^ 2 -
          (noncriticalBTheta3 witnessParamsGt) ^ 2) /
          (4 * (witnessParamsGt.q : ℂ) ^ 2 * (1 + noncriticalBTheta1 witnessParamsGt)) *
          (noncriticalBP witnessParamsGt 0) ^ ((1 + noncriticalBTheta1 witnessParamsGt) / 2) *
          noncriticalBF1Plus witnessParamsGt (noncriticalBP witnessParamsGt 0)) =
      ((((49 / 1024 : ℝ) ^ (1 / 50 : ℝ) *
        ((7936 / 11025 : ℝ) * f0p - (16384 / 15625 : ℝ) * f1p)) : ℝ) : ℂ) := by
    rw [zBarGt_cpow_p, zBarGt_cpow_nm, hf0p_eq, hf1p_eq, witnessParamsGt_kappa,
      witnessParamsGt_theta1, witnessParamsGt_theta2, witnessParamsGt_theta3, witnessParamsGt_q,
      zBarGt_inv4950]
    push_cast
    have hc2 : ((1 + (-24 / 25 : ℂ) + 7 / 25) ^ 2 - (0 : ℂ) ^ 2) /
        (4 * (25 / 32 : ℂ) ^ 2 * (1 + (-24 / 25 : ℂ))) = (16384 / 15625 : ℂ) := by norm_num
    rw [hc2]
    ring
  rw [hnum, hden, ← Complex.ofReal_div]
  rfl

private lemma gt_c0_num_abs_le (f0p f1p : ℝ)
    (hf0p : 1 ≤ f0p) (hf0p_le : f0p ≤ 12 / 11) (hf1p : 1 ≤ f1p) (hf1p_le : f1p ≤ 3 / 2) :
    |(49 / 1024 : ℝ) ^ (1 / 50 : ℝ) *
        ((7936 / 11025 : ℝ) * f0p - (16384 / 15625 : ℝ) * f1p)| ≤
      (49 / 1024 : ℝ) ^ (1 / 50 : ℝ) * 3 := by
  have hz1 : 0 < (49 / 1024 : ℝ) ^ (1 / 50 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hf0p_nn : 0 ≤ (7936 / 11025 : ℝ) * f0p := by linarith only [hf0p]
  have hf1p_nn : 0 ≤ (16384 / 15625 : ℝ) * f1p := by linarith only [hf1p]
  have hsub_le : |(7936 / 11025 : ℝ) * f0p - (16384 / 15625 : ℝ) * f1p| ≤ 3 := by
    calc |(7936 / 11025 : ℝ) * f0p - (16384 / 15625 : ℝ) * f1p|
        ≤ |(7936 / 11025 : ℝ) * f0p| + |(16384 / 15625 : ℝ) * f1p| := abs_sub _ _
      _ = (7936 / 11025 : ℝ) * f0p + (16384 / 15625 : ℝ) * f1p := by
        rw [abs_of_nonneg hf0p_nn, abs_of_nonneg hf1p_nn]
      _ ≤ 3 := by linarith only [hf0p_le, hf1p_le]
  rw [abs_mul, abs_of_pos hz1]
  exact mul_le_mul_of_nonneg_left hsub_le hz1.le

private lemma gt_c0_abs_le (f0p f1p f0m f1m : ℝ)
    (hf0p : 1 ≤ f0p) (hf0p_le : f0p ≤ 12 / 11)
    (hf1p : 1 ≤ f1p) (hf1p_le : f1p ≤ 3 / 2)
    (hf0m : 1 ≤ f0m) (hf1m : 1 ≤ f1m) :
    |gtC0 f0p f1p f0m f1m| ≤ (3 / 19 : ℝ) * (49 / 1024 : ℝ) ^ (-24 / 25 : ℝ) := by
  have hz_pos : (0 : ℝ) < 49 / 1024 := by norm_num
  have hz49 : 0 < (49 / 1024 : ℝ) ^ (49 / 50 : ℝ) := Real.rpow_pos_of_pos hz_pos _
  have hden_ge : (49 / 1024 : ℝ) ^ (49 / 50 : ℝ) * 19 ≤
      (49 / 1024 : ℝ) ^ (49 / 50 : ℝ) *
        ((4352 / 225 : ℝ) * f0m + (16384 / 15625 : ℝ) * f1m) :=
    mul_le_mul_of_nonneg_left (by linarith only [hf0m, hf1m]) hz49.le
  have hden_pos : 0 < (49 / 1024 : ℝ) ^ (49 / 50 : ℝ) *
      ((4352 / 225 : ℝ) * f0m + (16384 / 15625 : ℝ) * f1m) :=
    lt_of_lt_of_le (mul_pos hz49 (by norm_num)) hden_ge
  have hnum_abs := gt_c0_num_abs_le f0p f1p hf0p hf0p_le hf1p hf1p_le
  dsimp only [gtC0]
  rw [abs_div, abs_of_pos hden_pos]
  have hdiv_le :
      |(49 / 1024 : ℝ) ^ (1 / 50 : ℝ) *
          ((7936 / 11025 : ℝ) * f0p - (16384 / 15625 : ℝ) * f1p)| /
        ((49 / 1024 : ℝ) ^ (49 / 50 : ℝ) *
          ((4352 / 225 : ℝ) * f0m + (16384 / 15625 : ℝ) * f1m)) ≤
        ((49 / 1024 : ℝ) ^ (1 / 50 : ℝ) * 3) / ((49 / 1024 : ℝ) ^ (49 / 50 : ℝ) * 19) :=
    div_le_div₀ (by positivity) hnum_abs (by positivity) hden_ge
  have hpow_div : (49 / 1024 : ℝ) ^ (1 / 50 : ℝ) / (49 / 1024 : ℝ) ^ (49 / 50 : ℝ) =
      (49 / 1024 : ℝ) ^ (-24 / 25 : ℝ) := by
    rw [← Real.rpow_sub hz_pos]
    norm_num
  refine hdiv_le.trans_eq ?_
  calc ((49 / 1024 : ℝ) ^ (1 / 50 : ℝ) * 3) / ((49 / 1024 : ℝ) ^ (49 / 50 : ℝ) * 19)
      = (3 / 19 : ℝ) * ((49 / 1024 : ℝ) ^ (1 / 50 : ℝ) / (49 / 1024 : ℝ) ^ (49 / 50 : ℝ)) := by
        ring
    _ = (3 / 19 : ℝ) * (49 / 1024 : ℝ) ^ (-24 / 25 : ℝ) := by rw [hpow_div]

private lemma gt_S_denom_real {c0 z gp gm : ℝ} (hz_pos : 0 < z) (hz_le : z ≤ 49 / 1024)
    (hc0 : |c0| ≤ (3 / 19 : ℝ) * (49 / 1024 : ℝ) ^ (-24 / 25 : ℝ))
    (hgp : 1 ≤ gp) (hgm_nn : 0 ≤ gm) (hgm_le : gm ≤ 6 / 5) :
    0 < z ^ (1 / 50 : ℝ) * gp + c0 * z ^ (49 / 50 : ℝ) * gm := by
  have hpow_le : z ^ (24 / 25 : ℝ) ≤ (49 / 1024 : ℝ) ^ (24 / 25 : ℝ) :=
    Real.rpow_le_rpow hz_pos.le hz_le (by norm_num)
  have hz24_eq : z ^ (49 / 50 : ℝ) = z ^ (1 / 50 : ℝ) * z ^ (24 / 25 : ℝ) := by
    rw [← Real.rpow_add hz_pos]
    norm_num
  have hprod_z : (49 / 1024 : ℝ) ^ (-24 / 25 : ℝ) * z ^ (24 / 25 : ℝ) ≤ 1 := by
    have h1 : (49 / 1024 : ℝ) ^ (-24 / 25 : ℝ) * z ^ (24 / 25 : ℝ) ≤
        (49 / 1024 : ℝ) ^ (-24 / 25 : ℝ) * (49 / 1024 : ℝ) ^ (24 / 25 : ℝ) :=
      mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (by norm_num) _)
    have h2 : (49 / 1024 : ℝ) ^ (-24 / 25 : ℝ) * (49 / 1024 : ℝ) ^ (24 / 25 : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num), show (-24 / 25 : ℝ) + 24 / 25 = 0 by norm_num,
        Real.rpow_zero]
    exact h1.trans_eq h2
  have hz24_nn : 0 ≤ z ^ (24 / 25 : ℝ) := Real.rpow_nonneg hz_pos.le _
  have h1 : |c0| * z ^ (24 / 25 : ℝ) ≤ 3 / 19 := by
    calc |c0| * z ^ (24 / 25 : ℝ)
        ≤ ((3 / 19 : ℝ) * (49 / 1024 : ℝ) ^ (-24 / 25 : ℝ)) * z ^ (24 / 25 : ℝ) :=
          mul_le_mul_of_nonneg_right hc0 hz24_nn
      _ = (3 / 19 : ℝ) * ((49 / 1024 : ℝ) ^ (-24 / 25 : ℝ) * z ^ (24 / 25 : ℝ)) := by ring
      _ ≤ (3 / 19 : ℝ) * 1 := mul_le_mul_of_nonneg_left hprod_z (by norm_num)
      _ = 3 / 19 := mul_one _
  have hrem_le : |c0 * z ^ (24 / 25 : ℝ) * gm| ≤ 18 / 95 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hz24_nn, abs_of_nonneg hgm_nn]
    calc |c0| * z ^ (24 / 25 : ℝ) * gm ≤ (3 / 19 : ℝ) * (6 / 5) :=
          mul_le_mul h1 hgm_le hgm_nn (by norm_num)
      _ = 18 / 95 := by norm_num
  have hmin : -(18 / 95 : ℝ) ≤ c0 * z ^ (24 / 25 : ℝ) * gm := (abs_le.mp hrem_le).1
  have hfac_pos : 0 < gp + c0 * z ^ (24 / 25 : ℝ) * gm := by linarith only [hgp, hmin]
  have heq : z ^ (1 / 50 : ℝ) * gp + c0 * z ^ (49 / 50 : ℝ) * gm =
      z ^ (1 / 50 : ℝ) * (gp + c0 * z ^ (24 / 25 : ℝ) * gm) := by
    rw [hz24_eq]; ring
  rw [heq]
  exact mul_pos (Real.rpow_pos_of_pos hz_pos _) hfac_pos

private lemma gt_F0p_z_eq (t : ℝ) :
    noncriticalBF0Plus witnessParamsGt (noncriticalBZ witnessParamsGt 0 t) =
      ((ordinaryHypergeometric (4 / 25 : ℝ) (4 / 25) (1 / 25)
        (((49 / 1024 : ℝ) * Real.exp (-9 * t)) / (625 / 1024 : ℝ)) : ℝ) : ℂ) := by
  have hw_div_eq :
      noncriticalBZ witnessParamsGt 0 t / (witnessParamsGt.q : ℂ) ^ 2 =
        ((((49 / 1024 : ℝ) * Real.exp (-9 * t)) / (625 / 1024 : ℝ) : ℝ) : ℂ) := by
    rw [witnessParamsGt_z, witnessParamsGt_q2]; push_cast; rfl
  rw [noncriticalBF0Plus_def, hw_div_eq, witnessParamsGt_theta1, witnessParamsGt_theta2,
    witnessParamsGt_theta3,
    show ((1 : ℂ) + (-24 / 25) + 7 / 25 + 0) / 2 = ((4 / 25 : ℝ) : ℂ) by norm_num,
    show ((1 : ℂ) + (-24 / 25) + 7 / 25 - 0) / 2 = ((4 / 25 : ℝ) : ℂ) by norm_num,
    show (1 : ℂ) + (-24 / 25) = ((1 / 25 : ℝ) : ℂ) by norm_num,
    ordinaryHypergeometric_ofReal_eq]

private lemma gt_F0m_z_eq (t : ℝ) :
    noncriticalBF0Minus witnessParamsGt (noncriticalBZ witnessParamsGt 0 t) =
      ((ordinaryHypergeometric (28 / 25 : ℝ) (28 / 25) (49 / 25)
        (((49 / 1024 : ℝ) * Real.exp (-9 * t)) / (625 / 1024 : ℝ)) : ℝ) : ℂ) := by
  have hw_div_eq :
      noncriticalBZ witnessParamsGt 0 t / (witnessParamsGt.q : ℂ) ^ 2 =
        ((((49 / 1024 : ℝ) * Real.exp (-9 * t)) / (625 / 1024 : ℝ) : ℝ) : ℂ) := by
    rw [witnessParamsGt_z, witnessParamsGt_q2]; push_cast; rfl
  rw [noncriticalBF0Minus_def, hw_div_eq, witnessParamsGt_theta1, witnessParamsGt_theta2,
    witnessParamsGt_theta3,
    show ((1 : ℂ) - (-24 / 25) + 7 / 25 + 0) / 2 = ((28 / 25 : ℝ) : ℂ) by norm_num,
    show ((1 : ℂ) - (-24 / 25) + 7 / 25 - 0) / 2 = ((28 / 25 : ℝ) : ℂ) by norm_num,
    show (1 : ℂ) - (-24 / 25) = ((49 / 25 : ℝ) : ℂ) by norm_num,
    ordinaryHypergeometric_ofReal_eq]

private lemma gt_S_denom_aux (c0 : ℝ)
    (hc0_eq : noncriticalBConstC witnessParamsGt 0 0 = (c0 : ℂ))
    (hc0_abs : |c0| ≤ (3 / 19 : ℝ) * (49 / 1024 : ℝ) ^ (-24 / 25 : ℝ))
    (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
    (noncriticalBZ witnessParamsGt 0 t) ^ ((1 + noncriticalBTheta1 witnessParamsGt) / 2) *
      noncriticalBF0Plus witnessParamsGt (noncriticalBZ witnessParamsGt 0 t) +
    noncriticalBConstC witnessParamsGt 0 0 *
      (noncriticalBZ witnessParamsGt 0 t) ^ ((1 - noncriticalBTheta1 witnessParamsGt) / 2) *
      noncriticalBF0Minus witnessParamsGt (noncriticalBZ witnessParamsGt 0 t) ≠ 0 := by
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  have hz_pos : 0 < (49 / 1024 : ℝ) * Real.exp (-9 * t) := by positivity
  have hexp_le : Real.exp (-9 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht0])
  have hz_le : (49 / 1024 : ℝ) * Real.exp (-9 * t) ≤ 49 / 1024 :=
    mul_le_of_le_one_right (by norm_num) hexp_le
  have hw0 : 0 ≤ ((49 / 1024 : ℝ) * Real.exp (-9 * t)) / (625 / 1024 : ℝ) :=
    div_nonneg hz_pos.le (by norm_num)
  have hw_le : ((49 / 1024 : ℝ) * Real.exp (-9 * t)) / (625 / 1024 : ℝ) ≤ 49 / 625 := by
    linarith only [hz_le]
  have hw_lt : ((49 / 1024 : ℝ) * Real.exp (-9 * t)) / (625 / 1024 : ℝ) < 1 := by
    linarith only [hw_le]
  have hgp_ge := one_le_ordinaryHypergeometric_of_pos (a := (4 / 25 : ℝ)) (b := 4 / 25)
    (c := 1 / 25) (by norm_num) (by norm_num) (by norm_num) hw0 hw_lt
  have hgm_bounds := gt_f0m_bounds hw0 hw_le
  have hcomb_pos := gt_S_denom_real hz_pos hz_le hc0_abs hgp_ge (by linarith only [hgm_bounds.1])
    hgm_bounds.2
  have hz_cpow_p :
      (noncriticalBZ witnessParamsGt 0 t) ^ ((1 + noncriticalBTheta1 witnessParamsGt) / 2) =
        ((((49 / 1024 * Real.exp (-9 * t)) ^ (1 / 50 : ℝ) : ℝ) : ℂ)) := by
    rw [witnessParamsGt_z, witnessParamsGt_theta1,
      show ((1 : ℂ) + (-24 / 25)) / 2 = ((1 / 50 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hz_pos.le]
  have hz_cpow_m :
      (noncriticalBZ witnessParamsGt 0 t) ^ ((1 - noncriticalBTheta1 witnessParamsGt) / 2) =
        ((((49 / 1024 * Real.exp (-9 * t)) ^ (49 / 50 : ℝ) : ℝ) : ℂ)) := by
    rw [witnessParamsGt_z, witnessParamsGt_theta1,
      show ((1 : ℂ) - (-24 / 25)) / 2 = ((49 / 50 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hz_pos.le]
  rw [hz_cpow_p, gt_F0p_z_eq, hc0_eq, hz_cpow_m, gt_F0m_z_eq]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr hcomb_pos.ne'

private lemma gt_S_cond (c0 : ℝ)
    (hc0_eq : noncriticalBConstC witnessParamsGt 0 0 = (c0 : ℂ))
    (hc0_abs : |c0| ≤ (3 / 19 : ℝ) * (49 / 1024 : ℝ) ^ (-24 / 25 : ℝ)) :
    ∀ t ∈ Ici (0 : ℝ),
      ‖noncriticalBZ witnessParamsGt 0 t / (witnessParamsGt.q : ℂ) ^ 2‖ < 1 ∧
      noncriticalBZ witnessParamsGt 0 t ∈ Complex.slitPlane ∧
      (noncriticalBZ witnessParamsGt 0 t) ^ ((1 + noncriticalBTheta1 witnessParamsGt) / 2) *
        noncriticalBF0Plus witnessParamsGt (noncriticalBZ witnessParamsGt 0 t) +
      noncriticalBConstC witnessParamsGt 0 0 *
        (noncriticalBZ witnessParamsGt 0 t) ^ ((1 - noncriticalBTheta1 witnessParamsGt) / 2) *
        noncriticalBF0Minus witnessParamsGt (noncriticalBZ witnessParamsGt 0 t) ≠ 0 := by
  intro t ht
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  have hz_pos : 0 < 49 / 1024 * Real.exp (-9 * t) := by positivity
  have hexp_le : Real.exp (-9 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht0])
  refine ⟨?_, ?_, gt_S_denom_aux c0 hc0_eq hc0_abs t ht⟩
  · rw [witnessParamsGt_z, witnessParamsGt_q2]
    have hdiv : ((49 / 1024 * Real.exp (-9 * t) : ℝ) : ℂ) / ((625 / 1024 : ℝ) : ℂ) =
        ((49 / 625 * Real.exp (-9 * t) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hdiv, Complex.norm_of_nonneg (by positivity)]
    linarith only [hexp_le]
  · rw [witnessParamsGt_z]
    exact Complex.ofReal_mem_slitPlane.mpr hz_pos

/-- Interior joint-hypothesis witness for Theorems 1(c) and 2(c) in the regime
$-1 < \theta_1 < 0$ ($0 < p < q$, $\alpha = 1/2$) on `S = Ici (0 : ℝ)` at `x = 0, y = 0`,
with $\lambda_A = 9$, $\lambda_B = 16$, $p = 7/32$ ($q = 25/32$, $\mu = -1$,
$\theta_1 = -24/25$, $\theta_2 = 7/25$, $\theta_3 = 0$). -/
theorem witness_theorem1c_and_2c_gt_neg_one_interior :
    ∃ P : StemCellParams,
      P.IsSupercriticalB ∧ -1 < noncriticalBTheta1Real P ∧
      (0 < P.lamA ∧ 0 < P.lamB ∧ 0 < P.alpha ∧ P.alpha < 1 ∧ 0 < P.p ∧ P.p < 1) ∧
      SatisfiesBackwardSystem P 0 0 (Ici 0) (noncriticalBFA P 0 0) (noncriticalBFB P 0 0) ∧
      Tendsto (supercriticalBExtinctionProb P) atTop
        (𝓝 ((supercriticalBExtinctionLimit P : ℝ) : ℂ)) ∧
      Tendsto (fun t : ℝ ↦
          (Real.exp (P.lamB * (P.p - P.q) * noncriticalBTheta1Real P * t) : ℂ) *
            (supercriticalBExtinctionProb P t - ((supercriticalBExtinctionLimit P : ℝ) : ℂ)))
        atTop
        (𝓝 (noncriticalBConstC P 0 0 * (noncriticalBTheta1Real P : ℂ) *
          ((P.p ^ 2 : ℝ) : ℂ) ^ (-(noncriticalBTheta1Real P : ℂ)) /
          ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2))) := by
  refine ⟨witnessParamsGt, ?_⟩
  have hθ1_gt : -1 < noncriticalBTheta1Real witnessParamsGt := by
    rw [witnessParamsGt_theta1Real]; norm_num
  have hzBar_ne : noncriticalBP witnessParamsGt 0 ≠ 0 := by
    rw [witnessParamsGt_zBar]; norm_num
  have hF0m_bounds := gt_f0m_bounds (w := 49 / 625) (by norm_num) (le_refl _)
  have hC_denom := gt_C_denom_aux _ _ hF0m_bounds.1 gt_f1m_ge gt_f0m_eq gt_f1m_eq
  have hwronsk := gt_wronsk_aux _ _ _ _ gt_f0p_bounds.1 gt_f1p_bounds.2 hF0m_bounds.1
    gt_f1m_ge gt_f0p_eq gt_f1p_eq gt_f0m_eq gt_f1m_eq
  have hc0_eq := gt_c0_eq_aux _ _ _ _ gt_f0p_eq gt_f1p_eq gt_f0m_eq gt_f1m_eq
  have hc0_abs := gt_c0_abs_le _ _ _ _ gt_f0p_bounds.1 gt_f0p_bounds.2 gt_f1p_bounds.1
    gt_f1p_bounds.2 hF0m_bounds.1 gt_f1m_ge
  have hS_denom := gt_S_denom_aux _ hc0_eq hc0_abs
  have hS := gt_S_cond _ hc0_eq hc0_abs
  have hsys := theorem1c_noncriticalB_pgf witnessParamsGt_isSupercriticalB.ne
    witnessParamsGt_isSupercriticalB.q_pos.ne'
    (by rw [witnessParamsGt_alpha]; norm_num) zero_ne_one hzBar_ne
    witnessParamsGt_c_plus witnessParamsGt_c_minus hC_denom hwronsk hS
  have h2c := theorem2c_supercriticalB_backward_asymptotics witnessParamsGt_isSupercriticalB
    (by rw [witnessParamsGt_p]; norm_num)
    (by rw [witnessParamsGt_alpha]; norm_num) hθ1_gt.ne'
    witnessParamsGt_c_plus hC_denom hwronsk hS_denom hsys
  have hprob : supercriticalBExtinctionProb witnessParamsGt = noncriticalBFA witnessParamsGt 0 0 :=
    funext fun t ↦ supercriticalBExtinctionProb_def witnessParamsGt t
  rw [hprob]
  rcases h2c with ⟨hlim1, ⟨_, hlim2⟩ | ⟨hlt, _⟩⟩
  · exact ⟨witnessParamsGt_isSupercriticalB, hθ1_gt, witnessParamsGt_interior, hsys, hlim1, hlim2⟩
  · linarith only [hθ1_gt, hlt]

end Papers.arxiv_2204_11941
