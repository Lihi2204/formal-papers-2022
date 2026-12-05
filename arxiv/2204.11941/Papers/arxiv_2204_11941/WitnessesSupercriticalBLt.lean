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
# Supercritical-B (theta1 < -1) Interior Witness (`arXiv:2204.11941v1`)

Constructs an explicit interior parameter bundle `P : StemCellParams` satisfying
`0 < P.lamA ∧ 0 < P.lamB ∧ 0 < P.alpha ∧ P.alpha < 1 ∧ 0 < P.p ∧ P.p < 1` in the
supercritical-$B$ regime with $\theta_1 < -1$, and verifies all hypotheses on `S = Ici (0 : ℝ)` at
`x = 0, y = 0` for Theorems 1(c) and 2(c) (both closed-form PGF and ODE-coupled backward-system
forms) of Nam H. Nguyen and Marek Kimmel, *Stochastic Models of Stem Cells and Their Descendants
under Different Criticality Assumptions* (`arXiv:2204.11941v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_11941.witness_theorem1c_and_2c_lt_neg_one_interior`

## Source correspondence

- `arxiv.tex`:
  - Section 4.2–4.3, Theorems 1(c) and 2(c) (`witness_theorem1c_and_2c_lt_neg_one_interior`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology

namespace Papers.arxiv_2204_11941

private lemma ordinaryHypergeometric_zero_right (a c z : ℂ) :
    ordinaryHypergeometric a 0 c z = 1 := by
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [ascPochhammer_ne_zero_eval_zero ℂ hn]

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

/-- Interior joint-hypothesis witness for Theorems 1(c) and 2(c) in the regime
$\theta_1 < -1$ ($0 < p < q$, $\alpha = 1/2$) on `S = Ici (0 : ℝ)` at `x = 0, y = 0`,
with $\lambda_A = 3$, $\lambda_B = 8$, $p = 3/8$ ($q = 5/8$, $\mu = -3/2$,
$\theta_1 = -6/5$, $\theta_2 = 1/5$, $\theta_3 = 0$), where $F_0^+(z) = 1$ identically. -/
theorem witness_theorem1c_and_2c_lt_neg_one_interior :
    ∃ P : StemCellParams,
      P.IsSupercriticalB ∧ noncriticalBTheta1Real P < -1 ∧
      (0 < P.lamA ∧ 0 < P.lamB ∧ 0 < P.alpha ∧ P.alpha < 1 ∧ 0 < P.p ∧ P.p < 1) ∧
      SatisfiesBackwardSystem P 0 0 (Ici 0) (noncriticalBFA P 0 0) (noncriticalBFB P 0 0) ∧
      Tendsto (supercriticalBExtinctionProb P) atTop
        (𝓝 ((supercriticalBExtinctionLimit P : ℝ) : ℂ)) ∧
      Tendsto (fun t : ℝ ↦
          (Real.exp (-P.lamB * (P.p - P.q) * t) : ℂ) *
            (supercriticalBExtinctionProb P t - ((supercriticalBExtinctionLimit P : ℝ) : ℂ)))
        atTop
        (𝓝 (-((P.p ^ 2 : ℝ) : ℂ) / ((noncriticalBMu P : ℂ) * (1 - (P.alpha : ℂ)) ^ 2) *
          (((1 + noncriticalBTheta1 P + noncriticalBTheta2 P) ^ 2 - noncriticalBTheta3 P ^ 2) /
              (4 * (P.q : ℂ) ^ 2 * (1 + noncriticalBTheta1 P)) -
            (1 + noncriticalBTheta2 P) / (2 * (P.q : ℂ) ^ 2) -
            (noncriticalBMu P : ℂ) * (P.alpha : ℂ) * (1 - (P.alpha : ℂ)) *
              ((P.q : ℂ) ^ 2 - (P.p : ℂ) ^ 2) / (P.q : ℂ) ^ 4))) := by
  let P : StemCellParams :=
    StemCellParams.ofStrict 3 8 (1 / 2) (3 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨P, ?_⟩
  have hq : P.q = 5 / 8 := by
    dsimp only [P]; rw [StemCellParams.ofStrict_q]; norm_num
  have hP_sup : P.IsSupercriticalB := by
    rw [StemCellParams.isSupercriticalB_iff, hq]
    dsimp only [P]; rw [StemCellParams.ofStrict_p]
    norm_num
  have hint : 0 < P.lamA ∧ 0 < P.lamB ∧ 0 < P.alpha ∧ P.alpha < 1 ∧ 0 < P.p ∧ P.p < 1 := by
    dsimp only [P]
    rw [StemCellParams.ofStrict_lamA, StemCellParams.ofStrict_lamB,
      StemCellParams.ofStrict_alpha, StemCellParams.ofStrict_p]
    norm_num
  have hμ : noncriticalBMu P = -3 / 2 := by
    rw [noncriticalBMu_def, hq]; dsimp only [P]
    rw [StemCellParams.ofStrict_lamA, StemCellParams.ofStrict_lamB, StemCellParams.ofStrict_p]
    norm_num
  have hθ1_real : noncriticalBTheta1Real P = -6 / 5 := by
    rw [noncriticalBTheta1Real_def, hμ, hq]
    have hdisc : (5 / 8 : ℝ) ^ 2 - 4 * (1 / 2) * (1 - 1 / 2) * (3 / 8) ^ 2 = (4 / 8) ^ 2 := by
      norm_num
    dsimp only [P]
    rw [StemCellParams.ofStrict_alpha, StemCellParams.ofStrict_p]
    rw [hdisc, Real.sqrt_sq (by norm_num)]
    norm_num
  have hθ1_lt : noncriticalBTheta1Real P < -1 := by rw [hθ1_real]; norm_num
  have hθ1 : noncriticalBTheta1 P = -6 / 5 := by
    rw [noncriticalBTheta1_def, hμ, hq]
    dsimp only [P]
    rw [StemCellParams.ofStrict_alpha, StemCellParams.ofStrict_p]
    have hdisc : (((5 / 8 : ℝ) : ℂ) ^ 2 -
        4 * ((1 / 2 : ℝ) : ℂ) * (1 - ((1 / 2 : ℝ) : ℂ)) * ((3 / 8 : ℝ) : ℂ) ^ 2) =
        ((16 / 64 : ℝ) : ℂ) := by
      push_cast; norm_num
    rw [hdisc, show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num)]
    have hsqrt : (16 / 64 : ℝ) ^ (1 / 2 : ℝ) = 4 / 8 := by
      rw [← Real.sqrt_eq_rpow, show (16 / 64 : ℝ) = (4 / 8) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    push_cast; norm_num
  have hθ2 : noncriticalBTheta2 P = 1 / 5 := by
    rw [noncriticalBTheta2_def, hμ, hq]
    dsimp only [P]
    rw [StemCellParams.ofStrict_alpha, StemCellParams.ofStrict_p]
    have hdisc : (((5 / 8 : ℝ) : ℂ) ^ 2 -
        4 * ((1 / 2 : ℝ) : ℂ) * (1 - ((1 / 2 : ℝ) : ℂ)) * ((-3 / 2 : ℝ) : ℂ) *
          (((3 / 8 : ℝ) : ℂ) - ((5 / 8 : ℝ) : ℂ))) =
        ((1 / 64 : ℝ) : ℂ) := by
      push_cast; norm_num
    rw [hdisc, show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num)]
    have hsqrt : (1 / 64 : ℝ) ^ (1 / 2 : ℝ) = 1 / 8 := by
      rw [← Real.sqrt_eq_rpow, show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    push_cast; norm_num
  have hθ3 : noncriticalBTheta3 P = 0 := by
    rw [noncriticalBTheta3_def, hμ]
    dsimp only [P]; rw [StemCellParams.ofStrict_alpha]
    push_cast; norm_num
  have hc_plus : ∀ n : ℕ, 1 + noncriticalBTheta1 P + n ≠ 0 := fun n ↦ by
    rw [hθ1]
    have hne : (n : ℝ) - 1 / 5 ≠ 0 := by
      rcases eq_or_ne n 0 with rfl | hn
      · norm_num
      · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
        linarith
    have hcast : (1 : ℂ) + (-6 / 5) + n = (((n : ℝ) - 1 / 5 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr hne
  have hF0p_one : ∀ z : ℂ, noncriticalBF0Plus P z = 1 := fun z ↦ by
    rw [noncriticalBF0Plus_def, hθ1, hθ2, hθ3,
      show ((1 : ℂ) + (-6 / 5) + 1 / 5 - 0) / 2 = 0 by norm_num]
    exact ordinaryHypergeometric_zero_right _ _ _
  have hzBar_eq : noncriticalBP P 0 = ((9 / 64 : ℝ) : ℂ) := by
    rw [noncriticalBP_def]
    dsimp only [P]
    rw [StemCellParams.ofStrict_p]
    push_cast; norm_num
  have hq2_eq : (P.q : ℂ) ^ 2 = ((25 / 64 : ℝ) : ℂ) := by
    rw [hq]; push_cast; norm_num
  have hκ_eq : noncriticalBKappa P 0 0 = 28 / 45 := by
    rw [noncriticalBKappa_def, hzBar_eq, hμ, hq, hθ2]
    dsimp only [P]; rw [StemCellParams.ofStrict_alpha]
    push_cast; norm_num
  have hwBar_lt : (9 / 25 : ℝ) < 1 := by norm_num
  have hwBar_nn : (0 : ℝ) ≤ 9 / 25 := by norm_num
  have hF0m_ge : 1 ≤ ordinaryHypergeometric (6 / 5 : ℝ) (6 / 5 : ℝ) (11 / 5 : ℝ) (9 / 25 : ℝ) :=
    one_le_ordinaryHypergeometric_of_pos (a := (6 / 5 : ℝ)) (b := (6 / 5 : ℝ))
      (c := (11 / 5 : ℝ)) (w := (9 / 25 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hwBar_nn hwBar_lt
  have hF1m_ge :
      1 ≤ ordinaryHypergeometric (11 / 5 : ℝ) (11 / 5 : ℝ) (16 / 5 : ℝ) (9 / 25 : ℝ) :=
    one_le_ordinaryHypergeometric_of_pos (a := (11 / 5 : ℝ)) (b := (11 / 5 : ℝ))
      (c := (16 / 5 : ℝ)) (w := (9 / 25 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hwBar_nn hwBar_lt
  set f0m : ℝ := ordinaryHypergeometric (6 / 5 : ℝ) (6 / 5 : ℝ) (11 / 5 : ℝ) (9 / 25 : ℝ)
  set f1m : ℝ := ordinaryHypergeometric (11 / 5 : ℝ) (11 / 5 : ℝ) (16 / 5 : ℝ) (9 / 25 : ℝ)
  have hf0m_ge : 1 ≤ f0m := hF0m_ge
  have hf1m_ge : 1 ≤ f1m := hF1m_ge
  have hf0m_eq : noncriticalBF0Minus P (noncriticalBP P 0) = (f0m : ℂ) := by
    rw [noncriticalBF0Minus_def, hθ1, hθ2, hθ3, hzBar_eq, hq2_eq]
    have h1 : ((1 : ℂ) - (-6 / 5) + 1 / 5 + 0) / 2 = ((6 / 5 : ℝ) : ℂ) := by norm_num
    have h2 : ((1 : ℂ) - (-6 / 5) + 1 / 5 - 0) / 2 = ((6 / 5 : ℝ) : ℂ) := by norm_num
    have h3 : (1 : ℂ) - (-6 / 5) = ((11 / 5 : ℝ) : ℂ) := by norm_num
    have h4 : ((9 / 64 : ℝ) : ℂ) / ((25 / 64 : ℝ) : ℂ) = ((9 / 25 : ℝ) : ℂ) := by
      push_cast; norm_num
    rw [h1, h2, h3, h4, ordinaryHypergeometric_ofReal_eq]
  have hf1m_eq : noncriticalBF1Minus P (noncriticalBP P 0) = (f1m : ℂ) := by
    rw [noncriticalBF1Minus_def, hθ1, hθ2, hθ3, hzBar_eq, hq2_eq]
    have h1 : 1 + ((1 : ℂ) - (-6 / 5) + 1 / 5 + 0) / 2 = ((11 / 5 : ℝ) : ℂ) := by norm_num
    have h2 : 1 + ((1 : ℂ) - (-6 / 5) + 1 / 5 - 0) / 2 = ((11 / 5 : ℝ) : ℂ) := by norm_num
    have h3 : (2 : ℂ) - (-6 / 5) = ((16 / 5 : ℝ) : ℂ) := by norm_num
    have h4 : ((9 / 64 : ℝ) : ℂ) / ((25 / 64 : ℝ) : ℂ) = ((9 / 25 : ℝ) : ℂ) := by
      push_cast; norm_num
    rw [h1, h2, h3, h4, ordinaryHypergeometric_ofReal_eq]
  have hzBar_pos : (0 : ℝ) < 9 / 64 := by norm_num
  set zBarR : ℝ := 9 / 64
  have hzBar_cpow_p : (noncriticalBP P 0) ^ ((1 + noncriticalBTheta1 P) / 2) =
      ((zBarR ^ (-1 / 10 : ℝ) : ℝ) : ℂ) := by
    rw [hzBar_eq, hθ1, show ((1 : ℂ) + (-6 / 5)) / 2 = ((-1 / 10 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hzBar_pos.le]
  have hzBar_cpow_np : (noncriticalBP P 0) ^ (-(1 + noncriticalBTheta1 P) / 2) =
      ((zBarR ^ (1 / 10 : ℝ) : ℝ) : ℂ) := by
    rw [hzBar_eq, hθ1, show -((1 : ℂ) + (-6 / 5)) / 2 = ((1 / 10 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hzBar_pos.le]
  have hzBar_cpow_m : (noncriticalBP P 0) ^ ((1 - noncriticalBTheta1 P) / 2) =
      ((zBarR ^ (11 / 10 : ℝ) : ℝ) : ℂ) := by
    rw [hzBar_eq, hθ1, show ((1 : ℂ) - (-6 / 5)) / 2 = ((11 / 10 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hzBar_pos.le]
  have hzBar_cpow_nm : (noncriticalBP P 0) ^ (-(1 - noncriticalBTheta1 P) / 2) =
      ((zBarR ^ (-11 / 10 : ℝ) : ℝ) : ℂ) := by
    rw [hzBar_eq, hθ1, show -((1 : ℂ) - (-6 / 5)) / 2 = ((-11 / 10 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hzBar_pos.le]
  have hzBar_inv10 : zBarR ^ (1 / 10 : ℝ) = zBarR ^ (11 / 10 : ℝ) * (64 / 9 : ℝ) := by
    have hdiv : zBarR ^ (11 / 10 : ℝ) / zBarR ^ (1 : ℝ) = zBarR ^ (11 / 10 - 1 : ℝ) :=
      (Real.rpow_sub hzBar_pos (11 / 10) 1).symm
    have hexp : (11 / 10 : ℝ) - 1 = 1 / 10 := by norm_num
    have h1 : zBarR ^ (1 : ℝ) = zBarR := Real.rpow_one zBarR
    rw [hexp] at hdiv
    rw [← hdiv, h1]
    dsimp only [zBarR]
    ring
  have hzBar_inv1110 : zBarR ^ (-11 / 10 : ℝ) = zBarR ^ (-1 / 10 : ℝ) * (64 / 9 : ℝ) := by
    have hdiv : zBarR ^ (-1 / 10 : ℝ) / zBarR ^ (1 : ℝ) = zBarR ^ (-1 / 10 - 1 : ℝ) :=
      (Real.rpow_sub hzBar_pos (-1 / 10) 1).symm
    have hexp : (-1 / 10 : ℝ) - 1 = -11 / 10 := by norm_num
    have h1 : zBarR ^ (1 : ℝ) = zBarR := Real.rpow_one zBarR
    rw [hexp] at hdiv
    rw [← hdiv, h1]
    dsimp only [zBarR]
    ring
  have hzBar_prod_pow : zBarR ^ (-1 / 10 : ℝ) * zBarR ^ (11 / 10 : ℝ) = zBarR := by
    rw [← Real.rpow_add hzBar_pos, show (-1 / 10 : ℝ) + 11 / 10 = 1 by norm_num, Real.rpow_one]
  set denR : ℝ :=
    zBarR ^ (11 / 10 : ℝ) * ((36 / 5 : ℝ) * f0m + (2304 / 1375 : ℝ) * f1m)
  have hdenR_pos : 0 < denR := by
    have hz11 : 0 < zBarR ^ (11 / 10 : ℝ) := Real.rpow_pos_of_pos hzBar_pos _
    have hinner : 0 < (36 / 5 : ℝ) * f0m + (2304 / 1375 : ℝ) * f1m := by nlinarith
    exact mul_pos hz11 hinner
  have hC_denom_eq :
      ((1 - (-6 / 5 : ℂ)) / 2 * ((zBarR ^ (1 / 10 : ℝ) : ℝ) : ℂ) * (f0m : ℂ) +
        ((1 - (-6 / 5 : ℂ) + 1 / 5) ^ 2 - (0 : ℂ) ^ 2) /
          (4 * ((5 / 8 : ℝ) : ℂ) ^ 2 * (1 - (-6 / 5 : ℂ))) *
          ((zBarR ^ (11 / 10 : ℝ) : ℝ) : ℂ) * (f1m : ℂ)) -
      ((zBarR ^ (11 / 10 : ℝ) : ℝ) : ℂ) * (f0m : ℂ) * (28 / 45 : ℂ) =
      (denR : ℂ) := by
    have hden_real :
        ((1 - (-6 / 5 : ℝ)) / 2 * zBarR ^ (1 / 10 : ℝ) * f0m +
          ((1 - (-6 / 5 : ℝ) + 1 / 5) ^ 2 - (0 : ℝ) ^ 2) /
            (4 * (5 / 8 : ℝ) ^ 2 * (1 - (-6 / 5 : ℝ))) *
            zBarR ^ (11 / 10 : ℝ) * f1m) -
        zBarR ^ (11 / 10 : ℝ) * f0m * (28 / 45 : ℝ) = denR := by
      dsimp only [denR]
      rw [hzBar_inv10]
      ring
    rw [← hden_real]
    push_cast
    ring
  have hC_denom :
      ((1 - noncriticalBTheta1 P) / 2 * (noncriticalBP P 0) ^ (-(1 + noncriticalBTheta1 P) / 2) *
        noncriticalBF0Minus P (noncriticalBP P 0) +
        ((1 - noncriticalBTheta1 P + noncriticalBTheta2 P) ^ 2 - (noncriticalBTheta3 P) ^ 2) /
          (4 * (P.q : ℂ) ^ 2 * (1 - noncriticalBTheta1 P)) *
          (noncriticalBP P 0) ^ ((1 - noncriticalBTheta1 P) / 2) *
          noncriticalBF1Minus P (noncriticalBP P 0)) -
      (noncriticalBP P 0) ^ ((1 - noncriticalBTheta1 P) / 2) *
        noncriticalBF0Minus P (noncriticalBP P 0) * noncriticalBKappa P 0 0 ≠ 0 := by
    rw [hzBar_cpow_np, hzBar_cpow_m, hf0m_eq, hf1m_eq, hκ_eq, hθ1, hθ2, hθ3, hq, hC_denom_eq]
    exact Complex.ofReal_ne_zero.mpr hdenR_pos.ne'
  set wronskR : ℝ :=
    zBarR * ((36 / 5 : ℝ) * f0m + (2304 / 1375 : ℝ) * f1m + (4 / 3 : ℝ) * f0m)
  have hwronskR_pos : 0 < wronskR := by
    have hinner : 0 < (36 / 5 : ℝ) * f0m + (2304 / 1375 : ℝ) * f1m + (4 / 3 : ℝ) * f0m := by
      nlinarith
    exact mul_pos hzBar_pos hinner
  have hwronsk :
      (noncriticalBP P 0) ^ ((1 + noncriticalBTheta1 P) / 2) *
        noncriticalBF0Plus P (noncriticalBP P 0) *
      ((1 - noncriticalBTheta1 P) / 2 * (noncriticalBP P 0) ^ (-(1 + noncriticalBTheta1 P) / 2) *
        noncriticalBF0Minus P (noncriticalBP P 0) +
        ((1 - noncriticalBTheta1 P + noncriticalBTheta2 P) ^ 2 - (noncriticalBTheta3 P) ^ 2) /
          (4 * (P.q : ℂ) ^ 2 * (1 - noncriticalBTheta1 P)) *
          (noncriticalBP P 0) ^ ((1 - noncriticalBTheta1 P) / 2) *
          noncriticalBF1Minus P (noncriticalBP P 0)) -
      ((1 + noncriticalBTheta1 P) / 2 * (noncriticalBP P 0) ^ (-(1 - noncriticalBTheta1 P) / 2) *
        noncriticalBF0Plus P (noncriticalBP P 0) +
        ((1 + noncriticalBTheta1 P + noncriticalBTheta2 P) ^ 2 - (noncriticalBTheta3 P) ^ 2) /
          (4 * (P.q : ℂ) ^ 2 * (1 + noncriticalBTheta1 P)) *
          (noncriticalBP P 0) ^ ((1 + noncriticalBTheta1 P) / 2) *
          noncriticalBF1Plus P (noncriticalBP P 0)) *
      ((noncriticalBP P 0) ^ ((1 - noncriticalBTheta1 P) / 2) *
        noncriticalBF0Minus P (noncriticalBP P 0)) ≠ 0 := by
    rw [hF0p_one]
    have hnum_zero : ((1 + noncriticalBTheta1 P + noncriticalBTheta2 P) ^ 2 -
        (noncriticalBTheta3 P) ^ 2) = 0 := by
      rw [hθ1, hθ2, hθ3]
      norm_num
    rw [hnum_zero, zero_div, zero_mul, zero_mul, add_zero, hzBar_cpow_p, hzBar_cpow_np,
      hzBar_cpow_m, hzBar_cpow_nm, hf0m_eq, hf1m_eq, hθ1, hθ2, hθ3, hq]
    have hw_real :
        zBarR ^ (-1 / 10 : ℝ) * 1 *
          ((1 - (-6 / 5 : ℝ)) / 2 * zBarR ^ (1 / 10 : ℝ) * f0m +
            ((1 - (-6 / 5 : ℝ) + 1 / 5) ^ 2 - (0 : ℝ) ^ 2) /
              (4 * (5 / 8 : ℝ) ^ 2 * (1 - (-6 / 5 : ℝ))) *
              zBarR ^ (11 / 10 : ℝ) * f1m) -
        ((1 + (-6 / 5 : ℝ)) / 2 * zBarR ^ (-11 / 10 : ℝ) * 1) *
          (zBarR ^ (11 / 10 : ℝ) * f0m) = wronskR := by
      dsimp only [wronskR]
      rw [hzBar_inv10, hzBar_inv1110]
      calc zBarR ^ (-1 / 10 : ℝ) * 1 *
            ((1 - (-6 / 5 : ℝ)) / 2 * (zBarR ^ (11 / 10 : ℝ) * (64 / 9)) * f0m +
              ((1 - (-6 / 5 : ℝ) + 1 / 5) ^ 2 - 0 ^ 2) /
                (4 * (5 / 8 : ℝ) ^ 2 * (1 - (-6 / 5 : ℝ))) *
                zBarR ^ (11 / 10 : ℝ) * f1m) -
          ((1 + (-6 / 5 : ℝ)) / 2 * (zBarR ^ (-1 / 10 : ℝ) * (64 / 9)) * 1) *
            (zBarR ^ (11 / 10 : ℝ) * f0m)
          = (zBarR ^ (-1 / 10 : ℝ) * zBarR ^ (11 / 10 : ℝ)) *
              ((36 / 5 : ℝ) * f0m + (2304 / 1375 : ℝ) * f1m + (4 / 3 : ℝ) * f0m) := by ring
        _ = zBarR * ((36 / 5 : ℝ) * f0m + (2304 / 1375 : ℝ) * f1m + (4 / 3 : ℝ) * f0m) := by
            rw [hzBar_prod_pow]
    have hcast :
        ((zBarR ^ (-1 / 10 : ℝ) : ℝ) : ℂ) * 1 *
          ((1 - (-6 / 5 : ℂ)) / 2 * ((zBarR ^ (1 / 10 : ℝ) : ℝ) : ℂ) * (f0m : ℂ) +
            ((1 - (-6 / 5 : ℂ) + 1 / 5) ^ 2 - (0 : ℂ) ^ 2) /
              (4 * ((5 / 8 : ℝ) : ℂ) ^ 2 * (1 - (-6 / 5 : ℂ))) *
              ((zBarR ^ (11 / 10 : ℝ) : ℝ) : ℂ) * (f1m : ℂ)) -
        ((1 + (-6 / 5 : ℂ)) / 2 * ((zBarR ^ (-11 / 10 : ℝ) : ℝ) : ℂ) * 1) *
          (((zBarR ^ (11 / 10 : ℝ) : ℝ) : ℂ) * (f0m : ℂ)) =
        (wronskR : ℂ) := by
      rw [← hw_real]
      push_cast
      ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr hwronskR_pos.ne'
  let c0 : ℝ := ((4 / 3 : ℝ) * zBarR ^ (-1 / 10 : ℝ)) / denR
  have hc0_pos : 0 < c0 := by
    dsimp only [c0]
    exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hzBar_pos _)) hdenR_pos
  have hc0_eq : noncriticalBConstC P 0 0 = (c0 : ℂ) := by
    rw [noncriticalBConstC_def]
    dsimp only
    rw [hF0p_one]
    have hnum_zero : ((1 + noncriticalBTheta1 P + noncriticalBTheta2 P) ^ 2 -
        (noncriticalBTheta3 P) ^ 2) = 0 := by
      rw [hθ1, hθ2, hθ3]
      norm_num
    rw [hnum_zero, zero_div, zero_mul, zero_mul, add_zero, hzBar_cpow_p, hzBar_cpow_np,
      hzBar_cpow_m, hzBar_cpow_nm, hf0m_eq, hf1m_eq, hκ_eq, hθ1, hθ2, hθ3, hq, hC_denom_eq]
    have hnum_real :
        zBarR ^ (-1 / 10 : ℝ) * 1 * (28 / 45 : ℝ) -
          (1 + (-6 / 5 : ℝ)) / 2 * zBarR ^ (-11 / 10 : ℝ) * 1 =
        (4 / 3 : ℝ) * zBarR ^ (-1 / 10 : ℝ) := by
      rw [hzBar_inv1110]
      ring
    have hnum_eq :
        ((zBarR ^ (-1 / 10 : ℝ) : ℝ) : ℂ) * 1 * (28 / 45 : ℂ) -
          (1 + (-6 / 5 : ℂ)) / 2 * ((zBarR ^ (-11 / 10 : ℝ) : ℝ) : ℂ) * 1 =
        (((4 / 3 : ℝ) * zBarR ^ (-1 / 10 : ℝ) : ℝ) : ℂ) := by
      rw [← hnum_real]
      push_cast
      ring
    rw [hnum_eq]
    dsimp only [c0]
    push_cast
    rfl
  have hS_denom : ∀ t ∈ Ici (0 : ℝ),
      (noncriticalBZ P 0 t) ^ ((1 + noncriticalBTheta1 P) / 2) *
        noncriticalBF0Plus P (noncriticalBZ P 0 t) +
      noncriticalBConstC P 0 0 * (noncriticalBZ P 0 t) ^ ((1 - noncriticalBTheta1 P) / 2) *
        noncriticalBF0Minus P (noncriticalBZ P 0 t) ≠ 0 := by
    intro t ht
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    set z : ℝ := zBarR * Real.exp (-2 * t)
    have hz_pos : 0 < z := mul_pos hzBar_pos (Real.exp_pos _)
    have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hz_le_zBar : z ≤ zBarR := mul_le_of_le_one_right hzBar_pos.le hexp_le
    have hz_eq : noncriticalBZ P 0 t = (z : ℂ) := by
      rw [noncriticalBZ_def, hzBar_eq, hq]
      dsimp only [P, z, zBarR]
      rw [StemCellParams.ofStrict_lamB, StemCellParams.ofStrict_p]
      have hexp_eq :
          Complex.exp (((8 : ℝ) : ℂ) * (((3 / 8 : ℝ) : ℂ) - ((5 / 8 : ℝ) : ℂ)) * (t : ℂ)) =
            ((Real.exp (-2 * t) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
        congr 1
        ring
      rw [hexp_eq, ← Complex.ofReal_mul]
    set w : ℝ := z / (25 / 64 : ℝ)
    have hw0 : 0 ≤ w := div_nonneg hz_pos.le (by norm_num)
    have hw_lt : w < 1 := by
      dsimp only [w, zBarR] at hz_le_zBar ⊢
      linarith
    have hw_div_eq : noncriticalBZ P 0 t / (P.q : ℂ) ^ 2 = (w : ℂ) := by
      rw [hz_eq, hq2_eq]
      dsimp only [w]
      push_cast
      rfl
    have hF0m_z : noncriticalBF0Minus P (noncriticalBZ P 0 t) =
        ((ordinaryHypergeometric (6 / 5 : ℝ) (6 / 5 : ℝ) (11 / 5 : ℝ) w : ℝ) : ℂ) := by
      rw [noncriticalBF0Minus_def, hw_div_eq, hθ1, hθ2, hθ3]
      have h1 : ((1 : ℂ) - (-6 / 5) + 1 / 5 + 0) / 2 = ((6 / 5 : ℝ) : ℂ) := by norm_num
      have h2 : ((1 : ℂ) - (-6 / 5) + 1 / 5 - 0) / 2 = ((6 / 5 : ℝ) : ℂ) := by norm_num
      have h3 : (1 : ℂ) - (-6 / 5) = ((11 / 5 : ℝ) : ℂ) := by norm_num
      rw [h1, h2, h3, ordinaryHypergeometric_ofReal_eq]
    have hz_cpow_p : (noncriticalBZ P 0 t) ^ ((1 + noncriticalBTheta1 P) / 2) =
        ((z ^ (-1 / 10 : ℝ) : ℝ) : ℂ) := by
      rw [hz_eq, hθ1, show ((1 : ℂ) + (-6 / 5)) / 2 = ((-1 / 10 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow hz_pos.le]
    have hz_cpow_m : (noncriticalBZ P 0 t) ^ ((1 - noncriticalBTheta1 P) / 2) =
        ((z ^ (11 / 10 : ℝ) : ℝ) : ℂ) := by
      rw [hz_eq, hθ1, show ((1 : ℂ) - (-6 / 5)) / 2 = ((11 / 10 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow hz_pos.le]
    set gm : ℝ := ordinaryHypergeometric (6 / 5 : ℝ) (6 / 5 : ℝ) (11 / 5 : ℝ) w
    have hgm_ge : 1 ≤ gm :=
      one_le_ordinaryHypergeometric_of_pos (a := (6 / 5 : ℝ)) (b := (6 / 5 : ℝ))
        (c := (11 / 5 : ℝ)) (w := w) (by norm_num) (by norm_num) (by norm_num) hw0 hw_lt
    have hcomb_pos : 0 < z ^ (-1 / 10 : ℝ) + c0 * z ^ (11 / 10 : ℝ) * gm := by
      have hp1 : 0 < z ^ (-1 / 10 : ℝ) := Real.rpow_pos_of_pos hz_pos _
      have hp2 : 0 < z ^ (11 / 10 : ℝ) := Real.rpow_pos_of_pos hz_pos _
      have hgm_pos : 0 < gm := by linarith
      have hterm2 : 0 ≤ c0 * z ^ (11 / 10 : ℝ) * gm := by positivity
      linarith
    rw [hF0p_one, mul_one, hz_cpow_p, hc0_eq, hz_cpow_m, hF0m_z]
    have hcast :
        ((z ^ (-1 / 10 : ℝ) : ℝ) : ℂ) +
          (c0 : ℂ) * ((z ^ (11 / 10 : ℝ) : ℝ) : ℂ) * (gm : ℂ) =
        ((z ^ (-1 / 10 : ℝ) + c0 * z ^ (11 / 10 : ℝ) * gm : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr hcomb_pos.ne'
  have hzBar_ne : noncriticalBP P 0 ≠ 0 := by rw [hzBar_eq]; norm_num
  have hc_minus : ∀ n : ℕ, 1 - noncriticalBTheta1 P + n ≠ 0 := fun n ↦ by
    rw [hθ1]
    have hpos : (0 : ℝ) < 1 - (-6 / 5 : ℝ) + n := by positivity
    have hcast : (1 : ℂ) - (-6 / 5) + n = (((1 - (-6 / 5 : ℝ) + n : ℝ)) : ℂ) := by
      push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hS : ∀ t ∈ Ici (0 : ℝ),
      ‖noncriticalBZ P 0 t / (P.q : ℂ) ^ 2‖ < 1 ∧
      noncriticalBZ P 0 t ∈ Complex.slitPlane ∧
      (noncriticalBZ P 0 t) ^ ((1 + noncriticalBTheta1 P) / 2) *
        noncriticalBF0Plus P (noncriticalBZ P 0 t) +
      noncriticalBConstC P 0 0 * (noncriticalBZ P 0 t) ^ ((1 - noncriticalBTheta1 P) / 2) *
        noncriticalBF0Minus P (noncriticalBZ P 0 t) ≠ 0 := by
    intro t ht
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    have hz_eq : noncriticalBZ P 0 t = ((9 / 64 * Real.exp (-2 * t) : ℝ) : ℂ) := by
      rw [noncriticalBZ_def, hzBar_eq, hq]
      dsimp only [P]
      rw [StemCellParams.ofStrict_lamB, StemCellParams.ofStrict_p]
      have hexp_eq :
          Complex.exp (((8 : ℝ) : ℂ) * (((3 / 8 : ℝ) : ℂ) - ((5 / 8 : ℝ) : ℂ)) * (t : ℂ)) =
            ((Real.exp (-2 * t) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
        congr 1
        ring
      rw [hexp_eq]
      dsimp only [zBarR]
      rw [← Complex.ofReal_mul]
    have hz_pos : 0 < 9 / 64 * Real.exp (-2 * t) := by positivity
    have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    refine ⟨?_, ?_, hS_denom t ht⟩
    · rw [hz_eq, hq2_eq]
      have hdiv : ((9 / 64 * Real.exp (-2 * t) : ℝ) : ℂ) / ((25 / 64 : ℝ) : ℂ) =
          ((9 / 25 * Real.exp (-2 * t) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hdiv, Complex.norm_of_nonneg (by positivity)]
      nlinarith
    · rw [hz_eq]
      exact Complex.ofReal_mem_slitPlane.mpr hz_pos
  have hsys := theorem1c_noncriticalB_pgf hP_sup.ne hP_sup.q_pos.ne'
    (by dsimp only [P]; rw [StemCellParams.ofStrict_alpha]; norm_num) zero_ne_one hzBar_ne
    hc_plus hc_minus hC_denom hwronsk hS
  have h2c := theorem2c_supercriticalB_backward_asymptotics hP_sup
    (by dsimp only [P]; rw [StemCellParams.ofStrict_p]; norm_num)
    (by dsimp only [P]; rw [StemCellParams.ofStrict_alpha]; norm_num) hθ1_lt.ne
    hc_plus hC_denom hwronsk hS_denom hsys
  have hprob : supercriticalBExtinctionProb P = noncriticalBFA P 0 0 :=
    funext fun t ↦ supercriticalBExtinctionProb_def P t
  rw [hprob]
  rcases h2c with ⟨hlim1, ⟨hgt, _⟩ | ⟨_, hlim2⟩⟩
  · linarith
  · exact ⟨hP_sup, hθ1_lt, hint, hsys, hlim1, hlim2⟩

end Papers.arxiv_2204_11941

end
