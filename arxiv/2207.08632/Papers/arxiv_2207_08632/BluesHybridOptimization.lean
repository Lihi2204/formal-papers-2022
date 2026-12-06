module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Berx, "Convergence acceleration for
   the BLUES function method", arXiv:2207.08632, https://arxiv.org/abs/2207.08632. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08632.BluesOptimization
public import Papers.arxiv_2207_08632.ErrorAsymptotics
public import Papers.arxiv_2207_08632.VimHybridOptimization

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Connected BLUES Hybrid $n = 3$ Optimization and Scheme Comparison ($T = 1, a = 2$)

Formalizes the connected Hybrid Picard--Krasnoselskii $n = 3$ BLUES optimization (global and
reported-branch stationary points and minimizers, refutation of the reported parameter
$\lambda = 1.18323$ as global minimizer), $n = 3$ BLUES scheme accuracy comparisons, and concrete
long-time BLUES-vs-VIM dominance at $T = 1, a = 2$ from Section 4.2, Section 5, and Figure 2 of
Jonas Berx,
*Convergence acceleration for the BLUES function method* (`arXiv:2207.08632`).
-/

public section

noncomputable section

namespace Papers.arxiv_2207_08632

open Filter Topology

/-- Third-order optimal Mann BLUES approximant at $T = 1, a = 2$. -/
abbrev bluesMannOpt3 : ℝ → ℝ → ℝ := bluesMannSeq 2 bluesMannOptParam 3

/-- Third-order optimal Ishikawa BLUES approximant at $T = 1, a = 2$. -/
abbrev bluesIshOpt3 : ℝ → ℝ → ℝ :=
  bluesIshikawaSeq 2 bluesIshikawaOptAlphaParam bluesIshikawaOptBetaParam 3

/-- Third-order optimal Mann VIM approximant at $T = 1, a = 2$. -/
abbrev vimMannOpt3 : ℝ → ℝ → ℝ := vimMannSeq 2 vimMannOptParam 3

/-- Third-order optimal Ishikawa VIM approximant at $T = 1, a = 2$. -/
abbrev vimIshOpt3 : ℝ → ℝ → ℝ :=
  vimIshikawaSeq 2 vimIshikawaOptAlphaParam vimIshikawaOptBetaParam 3

/-! ### 1. Connected BLUES Hybrid $n = 3$ Optimization and Strict Improvement -/

/-- Global minimizer approximation $\lambda \approx 1.096124$ for the $n = 3$ Hybrid BLUES
scheme at $T = 1, a = 2$. -/
@[expose] def bluesHybridOptLam3 : ℝ := 1096124 / 1000000

/-- Reported parameter $\lambda = 1.18323$ (Eq. (25) prose, `BLUES_convergence.tex:323`) for the
$n = 3$ Hybrid BLUES scheme at $T = 1, a = 2$. -/
@[expose] def bluesHybridReportedLam3 : ℝ := 118323 / 100000

private abbrev hybC0 : ℝ := 5 / 4096 - 2185 / 36864 * Real.exp (-4)
private abbrev hybC1 : ℝ := 18641 / 98304 * Real.exp (-4) - 135 / 32768
private abbrev hybC2 : ℝ := 783 / 131072 - 503213 / 1966080 * Real.exp (-4)
private abbrev hybC3 : ℝ := 6623453 / 35389440 * Real.exp (-4) - 1255 / 262144
private abbrev hybC4 : ℝ := 1179 / 524288 - 9291967 / 117964800 * Real.exp (-4)
private abbrev hybC5 : ℝ := 17306767 / 943718400 * Real.exp (-4) - 2475 / 4194304
private abbrev hybC6 : ℝ := 1139 / 16777216 - 12823523 / 6794772480 * Real.exp (-4)

/-- Exact temporal residual square objective `bluesResInner (bluesHybridPoly lam 3) ...` as a
degree-6 polynomial in $\lambda$. -/
@[expose] def bluesHybrid3Obj (lam : ℝ) : ℝ :=
  (5 / 4096 - 2185 / 36864 * Real.exp (-4)) +
    (18641 / 98304 * Real.exp (-4) - 135 / 32768) * lam +
    (783 / 131072 - 503213 / 1966080 * Real.exp (-4)) * lam ^ 2 +
    (6623453 / 35389440 * Real.exp (-4) - 1255 / 262144) * lam ^ 3 +
    (1179 / 524288 - 9291967 / 117964800 * Real.exp (-4)) * lam ^ 4 +
    (17306767 / 943718400 * Real.exp (-4) - 2475 / 4194304) * lam ^ 5 +
    (1139 / 16777216 - 12823523 / 6794772480 * Real.exp (-4)) * lam ^ 6

/-- First derivative of `bluesHybrid3Obj` with respect to $\lambda$. -/
@[expose] def bluesHybrid3Deriv (lam : ℝ) : ℝ :=
  (18641 / 98304 * Real.exp (-4) - 135 / 32768) +
    2 * (783 / 131072 - 503213 / 1966080 * Real.exp (-4)) * lam +
    3 * (6623453 / 35389440 * Real.exp (-4) - 1255 / 262144) * lam ^ 2 +
    4 * (1179 / 524288 - 9291967 / 117964800 * Real.exp (-4)) * lam ^ 3 +
    5 * (17306767 / 943718400 * Real.exp (-4) - 2475 / 4194304) * lam ^ 4 +
    6 * (1139 / 16777216 - 12823523 / 6794772480 * Real.exp (-4)) * lam ^ 5

/-- Function-level defining formula for `bluesHybrid3Obj`. -/
theorem bluesHybrid3Obj_def : bluesHybrid3Obj = fun lam ↦
    (5 / 4096 - 2185 / 36864 * Real.exp (-4)) +
      (18641 / 98304 * Real.exp (-4) - 135 / 32768) * lam +
      (783 / 131072 - 503213 / 1966080 * Real.exp (-4)) * lam ^ 2 +
      (6623453 / 35389440 * Real.exp (-4) - 1255 / 262144) * lam ^ 3 +
      (1179 / 524288 - 9291967 / 117964800 * Real.exp (-4)) * lam ^ 4 +
      (17306767 / 943718400 * Real.exp (-4) - 2475 / 4194304) * lam ^ 5 +
      (1139 / 16777216 - 12823523 / 6794772480 * Real.exp (-4)) * lam ^ 6 := rfl

/-- Pointwise evaluation formula for `bluesHybrid3Obj`. -/
@[simp, grind =] theorem bluesHybrid3Obj_apply (lam : ℝ) : bluesHybrid3Obj lam =
    (5 / 4096 - 2185 / 36864 * Real.exp (-4)) +
      (18641 / 98304 * Real.exp (-4) - 135 / 32768) * lam +
      (783 / 131072 - 503213 / 1966080 * Real.exp (-4)) * lam ^ 2 +
      (6623453 / 35389440 * Real.exp (-4) - 1255 / 262144) * lam ^ 3 +
      (1179 / 524288 - 9291967 / 117964800 * Real.exp (-4)) * lam ^ 4 +
      (17306767 / 943718400 * Real.exp (-4) - 2475 / 4194304) * lam ^ 5 +
      (1139 / 16777216 - 12823523 / 6794772480 * Real.exp (-4)) * lam ^ 6 := rfl

/-- Function-level defining formula for `bluesHybrid3Deriv`. -/
theorem bluesHybrid3Deriv_def : bluesHybrid3Deriv = fun lam ↦
    (18641 / 98304 * Real.exp (-4) - 135 / 32768) +
      2 * (783 / 131072 - 503213 / 1966080 * Real.exp (-4)) * lam +
      3 * (6623453 / 35389440 * Real.exp (-4) - 1255 / 262144) * lam ^ 2 +
      4 * (1179 / 524288 - 9291967 / 117964800 * Real.exp (-4)) * lam ^ 3 +
      5 * (17306767 / 943718400 * Real.exp (-4) - 2475 / 4194304) * lam ^ 4 +
      6 * (1139 / 16777216 - 12823523 / 6794772480 * Real.exp (-4)) * lam ^ 5 := rfl

/-- Pointwise evaluation formula for `bluesHybrid3Deriv`. -/
@[simp, grind =] theorem bluesHybrid3Deriv_apply (lam : ℝ) : bluesHybrid3Deriv lam =
    (18641 / 98304 * Real.exp (-4) - 135 / 32768) +
      2 * (783 / 131072 - 503213 / 1966080 * Real.exp (-4)) * lam +
      3 * (6623453 / 35389440 * Real.exp (-4) - 1255 / 262144) * lam ^ 2 +
      4 * (1179 / 524288 - 9291967 / 117964800 * Real.exp (-4)) * lam ^ 3 +
      5 * (17306767 / 943718400 * Real.exp (-4) - 2475 / 4194304) * lam ^ 4 +
      6 * (1139 / 16777216 - 12823523 / 6794772480 * Real.exp (-4)) * lam ^ 5 := rfl

private lemma bluesHybridPoly_three_eq (lam : ℝ) :
    bluesHybridPoly lam 3 =
      1 + Polynomial.X + (1 / 2 : ℝ) • Polynomial.X ^ 2 + (1 / 6 : ℝ) • Polynomial.X ^ 3 +
        (lam ^ 3 / 24 - lam ^ 2 / 8 + lam / 8) • Polynomial.X ^ 4 +
        (-lam ^ 3 / 60 + lam ^ 2 / 40) • Polynomial.X ^ 5 + (lam ^ 3 / 720) • Polynomial.X ^ 6 := by
  have step : ∀ c1 c2 c3 c4 c5 : ℝ,
      bluesPolyStep (1 + c1 • Polynomial.X + c2 • Polynomial.X ^ 2 + c3 • Polynomial.X ^ 3 +
          c4 • Polynomial.X ^ 4 + c5 • Polynomial.X ^ 5) =
        1 + Polynomial.X + (c1 / 2) • Polynomial.X ^ 2 + (c2 / 3) • Polynomial.X ^ 3 +
          (c3 / 4) • Polynomial.X ^ 4 + (c4 / 5) • Polynomial.X ^ 5 +
          (c5 / 6) • Polynomial.X ^ 6 := fun c1 c2 c3 c4 c5 ↦ by
    ext i; rcases i with _ | _ | _ | _ | _ | _ | _ | n <;>
      simp only [bluesPolyStep_coeff_zero, bluesPolyStep_coeff_succ, Polynomial.coeff_add,
        AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_X_pow, smul_eq_mul] <;> norm_num
  have hp1 : bluesHybridPoly lam 1 = 1 + Polynomial.X + (lam / 2) • Polynomial.X ^ 2 := by
    have h0 : bluesPolyStep (1 + Polynomial.X) =
        1 + Polynomial.X + (1 / 2 : ℝ) • Polynomial.X ^ 2 := by
      have h := step 1 0 0 0 0; simpa only [one_smul, zero_smul, add_zero, zero_div] using h
    rw [bluesHybridPoly_succ, bluesHybridPoly_zero, bluesPolyStep_one_eq, h0]
    ext i; rcases i with _ | _ | _ | n <;>
      simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_one,
        Polynomial.coeff_X, Polynomial.coeff_X_pow, smul_eq_mul] <;> norm_num; ring
  have hp2 : bluesHybridPoly lam 2 = 1 + Polynomial.X + (1 / 2 : ℝ) • Polynomial.X ^ 2 +
      (lam / 3 - lam ^ 2 / 6) • Polynomial.X ^ 3 + (lam ^ 2 / 24) • Polynomial.X ^ 4 := by
    have h1 : bluesPolyStep (1 + Polynomial.X + (lam / 2) • Polynomial.X ^ 2) =
        1 + Polynomial.X + (1 / 2 : ℝ) • Polynomial.X ^ 2 +
          (lam / 2 / 3) • Polynomial.X ^ 3 := by
      have h := step 1 (lam / 2) 0 0 0; simpa only [one_smul, zero_smul, add_zero, zero_div] using h
    have h2 : bluesPolyStep (1 + Polynomial.X + (1 / 2 : ℝ) • Polynomial.X ^ 2 +
          (lam / 2 / 3) • Polynomial.X ^ 3) =
        1 + Polynomial.X + (1 / 2 : ℝ) • Polynomial.X ^ 2 +
          (1 / 2 / 3 : ℝ) • Polynomial.X ^ 3 + (lam / 2 / 3 / 4) • Polynomial.X ^ 4 := by
      have h := step 1 (1 / 2) (lam / 2 / 3) 0 0
      simpa only [one_smul, zero_smul, add_zero, zero_div] using h
    rw [bluesHybridPoly_succ, hp1, h1, h2]
    ext i; rcases i with _ | _ | _ | _ | _ | n <;>
      simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_one,
        Polynomial.coeff_X, Polynomial.coeff_X_pow, smul_eq_mul] <;> norm_num <;> ring
  have h1 : bluesPolyStep (1 + Polynomial.X + (1 / 2 : ℝ) • Polynomial.X ^ 2 +
        (lam / 3 - lam ^ 2 / 6) • Polynomial.X ^ 3 + (lam ^ 2 / 24) • Polynomial.X ^ 4) =
      1 + Polynomial.X + (1 / 2 : ℝ) • Polynomial.X ^ 2 + (1 / 6 : ℝ) • Polynomial.X ^ 3 +
        ((lam / 3 - lam ^ 2 / 6) / 4) • Polynomial.X ^ 4 +
        (lam ^ 2 / 24 / 5) • Polynomial.X ^ 5 := by
    have h := step 1 (1 / 2) (lam / 3 - lam ^ 2 / 6) (lam ^ 2 / 24) 0
    norm_num at h
    simpa only [one_smul, zero_smul, add_zero] using h
  have h2 : bluesPolyStep (1 + Polynomial.X + (1 / 2 : ℝ) • Polynomial.X ^ 2 +
        (1 / 6 : ℝ) • Polynomial.X ^ 3 + ((lam / 3 - lam ^ 2 / 6) / 4) • Polynomial.X ^ 4 +
        (lam ^ 2 / 24 / 5) • Polynomial.X ^ 5) =
      1 + Polynomial.X + (1 / 2 : ℝ) • Polynomial.X ^ 2 + (1 / 2 / 3 : ℝ) • Polynomial.X ^ 3 +
        (1 / 6 / 4 : ℝ) • Polynomial.X ^ 4 +
        ((lam / 3 - lam ^ 2 / 6) / 4 / 5) • Polynomial.X ^ 5 +
        (lam ^ 2 / 24 / 5 / 6) • Polynomial.X ^ 6 := by
    simpa only [one_smul] using step 1 (1 / 2) (1 / 6) ((lam / 3 - lam ^ 2 / 6) / 4)
      (lam ^ 2 / 24 / 5)
  rw [bluesHybridPoly_succ, hp2, h1, h2]
  ext i; rcases i with _ | _ | _ | _ | _ | _ | _ | n <;>
    simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_one,
      Polynomial.coeff_X, Polynomial.coeff_X_pow, smul_eq_mul] <;> norm_num <;> ring

private lemma bluesHybridPoly_three_eval_one (lam : ℝ) :
    (bluesHybridPoly lam 3).eval 1 = 8 / 3 + lam / 8 - lam ^ 2 / 10 + 19 / 720 * lam ^ 3 := by
  rw [bluesHybridPoly_three_eq]; simp [Polynomial.smul_eq_C_mul]; ring

/-- Exact residual square error formula for the $n = 3$ Hybrid BLUES scheme at $a = 2, T = 1$. -/
theorem residualSquareError_bluesHybrid_n3_eq (lam x : ℝ) :
    residualSquareError 2 (bluesHybridSeq 2 lam 3) x 1 =
      Real.exp (-2 * x) * bluesHybrid3Obj lam := by
  rw [residualSquareError_bluesHybridSeq_one]; congr 1
  have hdeg : (bluesHybridPoly lam 3).natDegree ≤ 6 := natDegree_bluesHybridPoly_le lam 3
  rw [bluesResInner_eq_sum_of_natDegree_le hdeg hdeg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self, Nat.sub_zero,
    bluesResPoly_coeff, bluesHybridPoly_three_eq, expNegFourMoment_succ, expNegFourMoment_zero,
    Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_one,
    Polynomial.coeff_X, Polynomial.coeff_X_pow, smul_eq_mul]
  rw [bluesHybrid3Obj_apply]
  norm_num; ring

private lemma hasDerivAt_bluesHybrid3Obj (lam : ℝ) :
    HasDerivAt bluesHybrid3Obj (bluesHybrid3Deriv lam) lam := by
  have h := ((((((hasDerivAt_const lam hybC0).add ((hasDerivAt_id lam).const_mul hybC1)).add
    ((hasDerivAt_pow 2 lam).const_mul hybC2)).add ((hasDerivAt_pow 3 lam).const_mul hybC3)).add
    ((hasDerivAt_pow 4 lam).const_mul hybC4)).add ((hasDerivAt_pow 5 lam).const_mul hybC5)).add
    ((hasDerivAt_pow 6 lam).const_mul hybC6)
  rw [bluesHybrid3Obj_def, bluesHybrid3Deriv_apply]
  convert h using 1; · ext r; simp only [Pi.add_apply, id_eq]
  · ring_nf

/-- Derivative of the $n = 3$ Hybrid BLUES residual square error with respect to $\lambda$. -/
theorem hasDerivAt_residualSquareError_bluesHybrid_n3 (lam x : ℝ) :
    HasDerivAt (fun r ↦ residualSquareError 2 (bluesHybridSeq 2 r 3) x 1)
      (Real.exp (-2 * x) * bluesHybrid3Deriv lam) lam := by
  rw [show (fun r ↦ residualSquareError 2 (bluesHybridSeq 2 r 3) x 1) =
      fun r ↦ Real.exp (-2 * x) * bluesHybrid3Obj r from
      funext fun r ↦ residualSquareError_bluesHybrid_n3_eq r x]
  exact (hasDerivAt_bluesHybrid3Obj lam).const_mul (Real.exp (-2 * x))

private def hybShiftCoeffs (m : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  let m2 := m * m; let m3 := m2 * m; let m4 := m2 * m2; let m5 := m4 * m; let m6 := m3 * m3
  (hybC0 + hybC1 * m + hybC2 * m2 + hybC3 * m3 + hybC4 * m4 + hybC5 * m5 + hybC6 * m6,
   hybC1 + 2 * (hybC2 * m) + 3 * (hybC3 * m2) + 4 * (hybC4 * m3) + 5 * (hybC5 * m4) +
     6 * (hybC6 * m5),
   hybC2 + 3 * (hybC3 * m) + 6 * (hybC4 * m2) + 10 * (hybC5 * m3) + 15 * (hybC6 * m4),
   hybC3 + 4 * (hybC4 * m) + 10 * (hybC5 * m2) + 20 * (hybC6 * m3),
   hybC4 + 5 * (hybC5 * m) + 15 * (hybC6 * m2), hybC5 + 6 * (hybC6 * m), hybC6)

private lemma decHybShiftCoeffs_mem {m : ℝ} {mI : ScaledInterval} (hm : mI.mem decScale m) :
    let b := hybShiftCoeffs m; let bI := decHybShiftCoeffs mI
    bI.1.mem decScale b.1 ∧ bI.2.1.mem decScale b.2.1 ∧ bI.2.2.1.mem decScale b.2.2.1 ∧
    bI.2.2.2.1.mem decScale b.2.2.2.1 ∧ bI.2.2.2.2.1.mem decScale b.2.2.2.2.1 ∧
    bI.2.2.2.2.2.1.mem decScale b.2.2.2.2.2.1 ∧ bI.2.2.2.2.2.2.mem decScale b.2.2.2.2.2.2 := by
  have d := fun (p : ℤ) (q : ℕ) ↦ by simpa using mem_sod p q
  have mul := fun {x y : ℝ} {I J : ScaledInterval} ↦ ScaledInterval.mem_mul decScale_pos (I := I)
    (J := J) (x := x) (y := y)
  have sub := fun {x y : ℝ} {I J : ScaledInterval} ↦ ScaledInterval.mem_sub (S := decScale)
    (I := I) (J := J) (x := x) (y := y)
  have add := fun {x y : ℝ} {I J : ScaledInterval} ↦ ScaledInterval.mem_add (S := decScale)
    (I := I) (J := J) (x := x) (y := y)
  have c0 := sub (d 5 4096) (mul (d 2185 36864) decE4_mem)
  have c1 := sub (mul (d 18641 98304) decE4_mem) (d 135 32768)
  have c2 := sub (d 783 131072) (mul (d 503213 1966080) decE4_mem)
  have c3 := sub (mul (d 6623453 35389440) decE4_mem) (d 1255 262144)
  have c4 := sub (d 1179 524288) (mul (d 9291967 117964800) decE4_mem)
  have c5 := sub (mul (d 17306767 943718400) decE4_mem) (d 2475 4194304)
  have c6 := sub (d 1139 16777216) (mul (d 12823523 6794772480) decE4_mem)
  have hm2 := mul hm hm; have hm3 := mul hm2 hm; have hm4 := mul hm2 hm2
  have hm5 := mul hm4 hm; have hm6 := mul hm3 hm3
  have k : ∀ n : ℕ, (sc n).mem decScale (n : ℝ) := fun n ↦ by simpa using mem_sc n
  exact ⟨add (add (add (add (add (add c0 (mul c1 hm)) (mul c2 hm2))
      (mul c3 hm3)) (mul c4 hm4)) (mul c5 hm5)) (mul c6 hm6),
    add (add (add (add (add c1 (mul (k 2) (mul c2 hm))) (mul (k 3) (mul c3 hm2)))
      (mul (k 4) (mul c4 hm3))) (mul (k 5) (mul c5 hm4))) (mul (k 6) (mul c6 hm5)),
    add (add (add (add c2 (mul (k 3) (mul c3 hm))) (mul (k 6) (mul c4 hm2)))
      (mul (k 10) (mul c5 hm3))) (mul (k 15) (mul c6 hm4)),
    add (add (add c3 (mul (k 4) (mul c4 hm))) (mul (k 10) (mul c5 hm2))) (mul (k 20) (mul c6 hm3)),
    add (add c4 (mul (k 5) (mul c5 hm))) (mul (k 15) (mul c6 hm2)),
    add c5 (mul (k 6) (mul c6 hm)), c6⟩

private lemma bluesHybrid3Obj_shift_eq (m u : ℝ) :
    let b := hybShiftCoeffs m
    bluesHybrid3Obj (m + u) = b.1 + b.2.1 * u + b.2.2.1 * u ^ 2 + b.2.2.2.1 * u ^ 3 +
      b.2.2.2.2.1 * u ^ 4 + b.2.2.2.2.2.1 * u ^ 5 + b.2.2.2.2.2.2 * u ^ 6 := by
  simp only [bluesHybrid3Obj_apply, hybShiftCoeffs]; ring

private lemma bluesHybrid3Deriv_shift_eq (m u : ℝ) :
    let b := hybShiftCoeffs m
    bluesHybrid3Deriv (m + u) = b.2.1 + 2 * b.2.2.1 * u + 3 * b.2.2.2.1 * u ^ 2 +
      4 * b.2.2.2.2.1 * u ^ 3 + 5 * b.2.2.2.2.2.1 * u ^ 4 + 6 * b.2.2.2.2.2.2 * u ^ 5 := by
  simp only [bluesHybrid3Deriv_apply, hybShiftCoeffs]; ring

private lemma decHybD1At_mem {r : ℝ} {rI : ScaledInterval} (hr : rI.mem decScale r) :
    (decHybShiftCoeffs rI).2.1.mem decScale (bluesHybrid3Deriv r) := by
  have h := (decHybShiftCoeffs_mem hr).2.1
  rwa [show (hybShiftCoeffs r).2.1 = bluesHybrid3Deriv r by
    simpa using (bluesHybrid3Deriv_shift_eq r 0).symm] at h

private lemma hyb_deriv_root_of_signs {a b : ℝ} (hab : a ≤ b)
    (ha : bluesHybrid3Deriv a ≤ 0) (hb : 0 ≤ bluesHybrid3Deriv b) :
    ∃ r ∈ Set.Icc a b, bluesHybrid3Deriv r = 0 :=
  intermediate_value_Icc hab (by rw [bluesHybrid3Deriv_def]; fun_prop :
    Continuous bluesHybrid3Deriv).continuousOn ⟨ha, hb⟩

private lemma hyb_stat_root {p q : ℤ} {d : ℕ} (hpq : p ≤ q)
    (ha : (decHybShiftCoeffs (sod p d)).2.1.hi < 0)
    (hb : 0 < (decHybShiftCoeffs (sod q d)).2.1.lo) :
    ∃ r ∈ Set.Icc ((p : ℝ) / d) ((q : ℝ) / d), bluesHybrid3Deriv r = 0 :=
  hyb_deriv_root_of_signs
    (div_le_div_of_nonneg_right (by exact_mod_cast hpq) (Nat.cast_nonneg d))
    (scaled_neg ha (decHybD1At_mem (mem_sod p d))).le
    (scaled_pos hb (decHybD1At_mem (mem_sod q d))).le

/-- Existence of the global stationary point $\lambda_{\mathrm{glob}} \in [1.096123, 1.096124]$
of the $n = 3$ Hybrid BLUES residual square error. -/
theorem exists_bluesHybrid_n3_global_stationary_opt (x : ℝ) :
    ∃ lamGlob ∈ Set.Icc (1096123 / 1000000 : ℝ) (1096124 / 1000000),
      HasDerivAt (fun r ↦ residualSquareError 2 (bluesHybridSeq 2 r 3) x 1) 0 lamGlob ∧
        |lamGlob - bluesHybridOptLam3| ≤ 1e-6 := by
  obtain ⟨lamGlob, hmem, hderiv⟩ :=
    hyb_stat_root (by norm_num) hyb_stat_checks.1 hyb_stat_checks.2.1
  have hmem' : lamGlob ∈ Set.Icc (1096123 / 1000000 : ℝ) (1096124 / 1000000) := by
    norm_num at hmem; exact ⟨hmem.1, by linarith [hmem.2]⟩
  refine ⟨lamGlob, hmem', ?_, ?_⟩
  · have h := hasDerivAt_residualSquareError_bluesHybrid_n3 lamGlob x; rwa [hderiv, mul_zero] at h
  · rw [bluesHybridOptLam3, abs_sub_le_iff]
    exact ⟨by linarith [hmem'.2], by linarith [hmem'.1]⟩

/-- Existence of the reported local stationary point
$\lambda_{\mathrm{loc}} \in [1.183225, 1.183226]$ near $\lambda = 1.18323$
(Eq. (25) prose, `BLUES_convergence.tex:323`) for the $n = 3$ Hybrid BLUES residual square error. -/
theorem exists_bluesHybrid_n3_reported_stationary_opt (x : ℝ) :
    ∃ lamLoc ∈ Set.Icc (1183225 / 1000000 : ℝ) (1183226 / 1000000),
      HasDerivAt (fun r ↦ residualSquareError 2 (bluesHybridSeq 2 r 3) x 1) 0 lamLoc ∧
        |lamLoc - bluesHybridReportedLam3| < 5e-6 := by
  obtain ⟨lamLoc, hmem, hderiv⟩ :=
    hyb_stat_root (by norm_num) hyb_stat_checks.2.2.1 hyb_stat_checks.2.2.2.1
  have hmem' : lamLoc ∈ Set.Icc (1183225 / 1000000 : ℝ) (1183226 / 1000000) := by
    norm_num at hmem ⊢; exact ⟨by linarith [hmem.1], hmem.2⟩
  refine ⟨lamLoc, hmem', ?_, ?_⟩
  · have h := hasDerivAt_residualSquareError_bluesHybrid_n3 lamLoc x; rwa [hderiv, mul_zero] at h
  · norm_num at hmem; rw [bluesHybridReportedLam3, abs_sub_lt_iff]
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

private def bluesHybrid3Deriv2 (lam : ℝ) : ℝ :=
  2 * hybC2 + 6 * hybC3 * lam + 12 * hybC4 * lam ^ 2 + 20 * hybC5 * lam ^ 3 + 30 * hybC6 * lam ^ 4

private lemma hasDerivAt_bluesHybrid3Deriv (lam : ℝ) :
    HasDerivAt bluesHybrid3Deriv (bluesHybrid3Deriv2 lam) lam := by
  have h := (((((hasDerivAt_const lam hybC1).add ((hasDerivAt_id lam).const_mul (2 * hybC2))).add
    ((hasDerivAt_pow 2 lam).const_mul (3 * hybC3))).add
    ((hasDerivAt_pow 3 lam).const_mul (4 * hybC4))).add
    ((hasDerivAt_pow 4 lam).const_mul (5 * hybC5))).add
    ((hasDerivAt_pow 5 lam).const_mul (6 * hybC6))
  convert h using 1; · ext r; simp only [bluesHybrid3Deriv_apply, Pi.add_apply, id_eq]
  · simp only [bluesHybrid3Deriv2]; ring

private lemma bluesHybrid3Deriv2_shift_eq (m u : ℝ) :
    let b := hybShiftCoeffs m
    bluesHybrid3Deriv2 (m + u) = 2 * b.2.2.1 + 6 * b.2.2.2.1 * u +
      12 * b.2.2.2.2.1 * u ^ 2 + 20 * b.2.2.2.2.2.1 * u ^ 3 + 30 * b.2.2.2.2.2.2 * u ^ 4 := by
  simp only [bluesHybrid3Deriv2, hybShiftCoeffs]; ring

private lemma pow_abs_le {u h : ℝ} (hu : |u| ≤ h) (c : ℝ) (n : ℕ) : |c * u ^ n| ≤ |c| * h ^ n := by
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hu n) (abs_nonneg c)

private lemma abs_tail4_le {u h : ℝ} (hu : |u| ≤ h) (c1 c2 c3 c4 : ℝ) :
    |c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4| ≤
      |c1| * h + |c2| * (h * h) + |c3| * (h * h * h) + |c4| * (h * h * (h * h)) := by
  have hle := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (by simpa only [pow_one] using pow_abs_le hu c1 1)
      (pow_abs_le hu c2 2))) (pow_abs_le hu c3 3))) (pow_abs_le hu c4 4))
  simpa only [sq, show h ^ 3 = h * h * h by ring, show h ^ 4 = h * h * (h * h) by ring] using hle

private lemma bluesHybrid3Obj_box_bounds {mI hI : ScaledInterval} {m h r : ℝ}
    (hm : mI.mem decScale m) (hh : hI.mem decScale h) (hr : |r - m| ≤ h) :
    ((decHybShiftLo mI hI).lo : ℝ) / (decScale : ℝ) ≤ bluesHybrid3Obj r ∧
      bluesHybrid3Obj r ≤ ((decHybShiftHi mI hI).hi : ℝ) / (decScale : ℝ) := by
  set u := r - m; have hu : |u| ≤ h := hr; have hh0 : 0 ≤ h := (abs_nonneg u).trans hu
  set b := hybShiftCoeffs m; have hb := decHybShiftCoeffs_mem hm
  have mul := fun {x y : ℝ} {I J : ScaledInterval} ↦ ScaledInterval.mem_mul decScale_pos (I := I)
    (J := J) (x := x) (y := y)
  have hh2 := mul hh hh; have hh3 := mul hh2 hh; have hh4 := mul hh2 hh2
  have hh5 := mul hh4 hh; have hh6 := mul hh3 hh3
  set rem := |b.2.1| * h + |b.2.2.1| * (h * h) + |b.2.2.2.1| * (h * h * h) +
    |b.2.2.2.2.1| * (h * h * (h * h)) + |b.2.2.2.2.2.1| * (h * h * (h * h) * h) +
    |b.2.2.2.2.2.2| * (h * h * h * (h * h * h))
  have mAbs {x y : ℝ} {I J : ScaledInterval} (hx : I.mem decScale x)
      (hj : J.mem decScale y) : (I.abs.mul decScale J).mem decScale (|x| * y) :=
    mul (ScaledInterval.mem_abs hx) hj
  have hremMem : (decHybShiftRem mI hI).mem decScale rem := by
    rw [decHybShiftRem_def, ← abs_of_nonneg (by positivity : 0 ≤ rem)]
    exact ScaledInterval.mem_abs (ScaledInterval.mem_add (ScaledInterval.mem_add
      (ScaledInterval.mem_add (ScaledInterval.mem_add (ScaledInterval.mem_add
        (mAbs hb.2.1 hh) (mAbs hb.2.2.1 hh2)) (mAbs hb.2.2.2.1 hh3))
        (mAbs hb.2.2.2.2.1 hh4)) (mAbs hb.2.2.2.2.2.1 hh5)) (mAbs hb.2.2.2.2.2.2 hh6))
  have htail := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    (abs_tail4_le hu b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1)
    (pow_abs_le hu b.2.2.2.2.2.1 5))) (pow_abs_le hu b.2.2.2.2.2.2 6))
  have htb := abs_le.mp (htail.trans_eq (show _ = rem by dsimp [rem]; ring))
  have hobj : bluesHybrid3Obj r = b.1 + (b.2.1 * u + b.2.2.1 * u ^ 2 + b.2.2.2.1 * u ^ 3 +
      b.2.2.2.2.1 * u ^ 4 + b.2.2.2.2.2.1 * u ^ 5 + b.2.2.2.2.2.2 * u ^ 6) := by
    rw [show r = m + u by simp [u], bluesHybrid3Obj_shift_eq]; ring
  rw [hobj]
  exact ⟨(ScaledInterval.mem_sub hb.1 hremMem).1.trans (by linarith),
    (by linarith : _ ≤ b.1 + rem).trans (ScaledInterval.mem_add hb.1 hremMem).2⟩

private lemma bluesHybrid3Deriv2_pos_on_Icc_reported {r : ℝ}
    (hr : r ∈ Set.Icc (118 / 100 : ℝ) (119 / 100)) : 0 < bluesHybrid3Deriv2 r := by
  set m : ℝ := (1185 : ℝ) / 1000; set h : ℝ := (5 : ℝ) / 1000; set u := r - m
  have hu : |u| ≤ h := abs_sub_le_iff.mpr ⟨by dsimp [m, h]; linarith [hr.2],
    by dsimp [m, h]; linarith [hr.1]⟩
  have hhI : (sod 5 1000).mem decScale h := by simpa [h] using mem_sod 5 1000
  have hb := decHybShiftCoeffs_mem (by simpa [m] using mem_sod 1185 1000 :
    (sod 1185 1000).mem decScale m)
  set b := hybShiftCoeffs m
  have mul := fun {x y : ℝ} {I J : ScaledInterval} ↦ ScaledInterval.mem_mul decScale_pos (I := I)
    (J := J) (x := x) (y := y)
  have hh2 := mul hhI hhI; have hh3 := mul hh2 hhI; have hh4 := mul hh2 hh2
  have k : ∀ n : ℕ, (sc n).mem decScale (n : ℝ) := fun n ↦ by simpa using mem_sc n
  have mAbs (n : ℕ) {x y : ℝ} {I J : ScaledInterval} (hx : I.mem decScale x)
      (hj : J.mem decScale y) :
      (((sc n).mul decScale I).abs.mul decScale J).mem decScale (|(n : ℝ) * x| * y) :=
    mul (ScaledInterval.mem_abs (mul (k n) hx)) hj
  have hpos := scaled_pos hyb_d2_loc_pos (ScaledInterval.mem_sub (mul (k 2) hb.2.2.1)
    (ScaledInterval.mem_add (ScaledInterval.mem_add (ScaledInterval.mem_add
      (mAbs 6 hb.2.2.2.1 hhI) (mAbs 12 hb.2.2.2.2.1 hh2))
      (mAbs 20 hb.2.2.2.2.2.1 hh3)) (mAbs 30 hb.2.2.2.2.2.2 hh4)))
  have htb := abs_le.mp (abs_tail4_le hu (6 * b.2.2.2.1) (12 * b.2.2.2.2.1)
    (20 * b.2.2.2.2.2.1) (30 * b.2.2.2.2.2.2))
  simp only [Nat.cast_ofNat] at hpos
  rw [show r = m + u by simp [u], bluesHybrid3Deriv2_shift_eq]; linarith [hpos, htb.1, htb.2]

private lemma min_of_deriv_zero_convex {f f' : ℝ → ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf'_mono : StrictMonoOn f' S)
    {x₀ : ℝ} (hx₀ : x₀ ∈ S) (hf'x₀ : f' x₀ = 0) {y : ℝ} (hy : y ∈ S) : f x₀ ≤ f y := by
  rcases lt_trichotomy y x₀ with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun r _ ↦ (hf r).continuousAt.continuousWithinAt) (fun r _ ↦ hf r)
    have hc_neg := (hf'_mono (hS.ordConnected.out hy hx₀ ⟨hc.1.le, hc.2.le⟩) hx₀ hc.2).trans_eq
      hf'x₀
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
    linarith [mul_nonneg_of_nonpos_of_nonpos hc_neg.le (sub_nonpos.mpr hlt.le)]
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt
      (fun r _ ↦ (hf r).continuousAt.continuousWithinAt) (fun r _ ↦ hf r)
    have hc_pos := hf'x₀ ▸ hf'_mono hx₀ (hS.ordConnected.out hx₀ hy ⟨hc.1.le, hc.2.le⟩) hc.1
    rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hslope
    linarith [mul_nonneg hc_pos.le (sub_nonneg.mpr hgt.le)]

private lemma max_on_Icc_of_convex {f f' : ℝ → ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf'_mono : StrictMonoOn f' S)
    {a b r : ℝ} (ha : a ∈ S) (hb : b ∈ S) (har : a ≤ r) (hrb : r ≤ b) :
    f r ≤ max (f a) (f b) := by
  by_contra! hgt
  have hfa : f a < f r := (le_max_left _ _).trans_lt hgt
  have hfb : f b < f r := (le_max_right _ _).trans_lt hgt
  have har' : a < r := lt_of_le_of_ne har (fun h ↦ by subst h; exact hfa.ne rfl)
  have hrb' : r < b := lt_of_le_of_ne hrb (fun h ↦ by subst h; exact hfb.ne rfl)
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope f f' har'
    (fun t _ ↦ (hf t).continuousAt.continuousWithinAt) (fun t _ ↦ hf t)
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope f f' hrb'
    (fun t _ ↦ (hf t).continuousAt.continuousWithinAt) (fun t _ ↦ hf t)
  have hc₁p : 0 < f' c₁ := hs₁ ▸ div_pos (sub_pos.mpr hfa) (sub_pos.mpr har')
  have hc₂n : f' c₂ < 0 := hs₂ ▸ div_neg_of_neg_of_pos (sub_neg.mpr hfb) (sub_pos.mpr hrb')
  have hlt := hf'_mono (hS.ordConnected.out ha hb ⟨hc₁.1.le, hc₁.2.le.trans hrb⟩)
    (hS.ordConnected.out ha hb ⟨har.trans hc₂.1.le, hc₂.2.le⟩) (hc₁.2.trans hc₂.1)
  linarith

private lemma strictMonoOn_bluesHybrid3Deriv_reported :
    StrictMonoOn bluesHybrid3Deriv (Set.Icc (118 / 100 : ℝ) (119 / 100)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (by rw [bluesHybrid3Deriv_def]; fun_prop :
    Continuous bluesHybrid3Deriv).continuousOn
    fun r hr ↦ by
      rw [interior_Icc] at hr; rw [(hasDerivAt_bluesHybrid3Deriv r).deriv]
      exact bluesHybrid3Deriv2_pos_on_Icc_reported ⟨hr.1.le, hr.2.le⟩

/-- Existence of a local minimizer $\lambda_{\mathrm{loc}} \in [1.183225, 1.183226]$ of the
$n = 3$ Hybrid BLUES residual square error over $[1.18, 1.19]$ near the reported
$\lambda = 1.18323$. -/
theorem exists_bluesHybrid_n3_reported_local_min (x : ℝ) :
    ∃ lamLoc ∈ Set.Icc (1183225 / 1000000 : ℝ) (1183226 / 1000000),
      HasDerivAt (fun r ↦ residualSquareError 2 (bluesHybridSeq 2 r 3) x 1) 0 lamLoc ∧
        ∀ lam ∈ Set.Icc (118 / 100 : ℝ) (119 / 100),
          residualSquareError 2 (bluesHybridSeq 2 lamLoc 3) x 1 ≤
            residualSquareError 2 (bluesHybridSeq 2 lam 3) x 1 := by
  obtain ⟨lamLoc, hmem, hderiv⟩ :=
    hyb_stat_root (by norm_num) hyb_stat_checks.2.2.1 hyb_stat_checks.2.2.2.1
  have hmem' : lamLoc ∈ Set.Icc (1183225 / 1000000 : ℝ) (1183226 / 1000000) := by
    norm_num at hmem ⊢; exact ⟨by linarith [hmem.1], hmem.2⟩
  have hmemIcc : lamLoc ∈ Set.Icc (118 / 100 : ℝ) (119 / 100) := by
    norm_num at hmem' ⊢; exact ⟨by linarith [hmem'.1], by linarith [hmem'.2]⟩
  have hd := hasDerivAt_residualSquareError_bluesHybrid_n3 lamLoc x
  rw [hderiv, mul_zero] at hd
  refine ⟨lamLoc, hmem', hd, fun lam hlam ↦ ?_⟩
  rw [residualSquareError_bluesHybrid_n3_eq, residualSquareError_bluesHybrid_n3_eq]
  exact mul_le_mul_of_nonneg_left
    (min_of_deriv_zero_convex (convex_Icc _ _) hasDerivAt_bluesHybrid3Obj
      strictMonoOn_bluesHybrid3Deriv_reported hmemIcc hderiv hlam)
    (Real.exp_pos _).le

private lemma bluesHybrid3Deriv2_pos_left {r : ℝ} (hr : r ≤ 1105 / 1000) :
    0 < bluesHybrid3Deriv2 r := by
  set m : ℝ := (1105 : ℝ) / 1000; set u : ℝ := m - r; have hu : 0 ≤ u := sub_nonneg.mpr hr
  have hb := decHybShiftCoeffs_mem (by simpa [m] using mem_sod 1105 1000 :
    (sod 1105 1000).mem decScale m)
  set b := hybShiftCoeffs m; have hps := hyb_d2_left_pos
  have mul := fun {x y : ℝ} {I J : ScaledInterval} ↦ ScaledInterval.mem_mul decScale_pos (I := I)
    (J := J) (x := x) (y := y)
  have k : ∀ n : ℕ, (sc n).mem decScale (n : ℝ) := fun n ↦ by simpa using mem_sc n
  have p0 := scaled_pos hps.1 (mul (k 2) hb.2.2.1)
  have p1 := scaled_pos hps.2.1 (ScaledInterval.mem_neg (mul (k 6) hb.2.2.2.1))
  have p2 := scaled_pos hps.2.2.1 (mul (k 12) hb.2.2.2.2.1)
  have p3 := scaled_pos hps.2.2.2.1 (ScaledInterval.mem_neg (mul (k 20) hb.2.2.2.2.2.1))
  have p4 := scaled_pos hps.2.2.2.2 (mul (k 30) hb.2.2.2.2.2.2)
  push_cast at p0 p1 p2 p3 p4
  have hsum : 0 < 2 * b.2.2.1 + (-(6 * b.2.2.2.1)) * u + 12 * b.2.2.2.2.1 * u ^ 2 +
      (-(20 * b.2.2.2.2.2.1)) * u ^ 3 + 30 * b.2.2.2.2.2.2 * u ^ 4 := by positivity
  rw [show r = m + (-u) by simp [u], bluesHybrid3Deriv2_shift_eq]; convert hsum using 1; ring

private lemma poly5_complete_sq_pos {a0 a1 a2 a3 a4 a5 u : ℝ} (hu : 0 ≤ u) (h0 : 0 < a0)
    (h2 : 0 < a2) (h4 : 0 < a4) (h5 : 0 < a5) (hd : 0 < a1 - a3 * a3 / (4 * a5)) :
    0 < a0 + a1 * u + a2 * u ^ 2 + a3 * u ^ 3 + a4 * u ^ 4 + a5 * u ^ 5 := by
  have heq : a0 + a1 * u + a2 * u ^ 2 + a3 * u ^ 3 + a4 * u ^ 4 + a5 * u ^ 5 =
      a0 + a2 * u ^ 2 + a4 * u ^ 4 +
        u * (a5 * (u ^ 2 + a3 / (2 * a5)) ^ 2 + (a1 - a3 * a3 / (4 * a5))) := by
    field_simp [h5.ne']; ring
  rw [heq]; positivity

private lemma bluesHybrid3Deriv_pos_right {r : ℝ} (hr : 1275 / 1000 ≤ r) :
    0 < bluesHybrid3Deriv r := by
  set m : ℝ := (1275 : ℝ) / 1000; set u : ℝ := r - m; have hu : 0 ≤ u := sub_nonneg.mpr hr
  have hb := decHybShiftCoeffs_mem (by simpa [m] using mem_sod 1275 1000 :
    (sod 1275 1000).mem decScale m)
  set b := hybShiftCoeffs m; have hps := hyb_d1_right_pos
  have mul := fun {x y : ℝ} {I J : ScaledInterval} ↦ ScaledInterval.mem_mul decScale_pos (I := I)
    (J := J) (x := x) (y := y)
  have k : ∀ n : ℕ, (sc n).mem decScale (n : ℝ) := fun n ↦ by simpa using mem_sc n
  have ha1m := mul (k 2) hb.2.2.1; have ha2m := mul (k 3) hb.2.2.2.1
  have ha3m := mul (k 4) hb.2.2.2.2.1; have ha4m := mul (k 5) hb.2.2.2.2.2.1
  have ha5m := mul (k 6) hb.2.2.2.2.2.2
  have p0 := scaled_pos hps.1 hb.2.1; have p2 := scaled_pos hps.2.1 ha2m
  have p4 := scaled_pos hps.2.2.1 ha4m; have p5 := scaled_pos hps.2.2.2.1 ha5m
  have hdisc := scaled_pos hps.2.2.2.2 (ScaledInterval.mem_sub ha1m
    (scaled_mem_divPos hyb_d1_right_4a5_pos (mul ha3m ha3m) (mul (k 4) ha5m)))
  push_cast at p0 p2 p4 p5 hdisc; rw [show r = m + u by simp [u], bluesHybrid3Deriv_shift_eq]
  exact poly5_complete_sq_pos hu p0 p2 p4 p5 hdisc

private lemma hyb9Boxes_cover {lam : ℝ} (h1 : 1105 / 1000 < lam) (h2 : lam ≤ 1275 / 1000) :
    ∃ p ∈ hyb9Boxes, |lam - (p.1 : ℝ) / 1000| ≤ (p.2 : ℝ) / 1000 := by
  have mk : ∀ (a b : ℤ), (a, b) ∈ hyb9Boxes →
      (a : ℝ) / 1000 - (b : ℝ) / 1000 ≤ lam →
      lam ≤ (a : ℝ) / 1000 + (b : ℝ) / 1000 →
      ∃ p ∈ hyb9Boxes, |lam - (p.1 : ℝ) / 1000| ≤ (p.2 : ℝ) / 1000 := fun a b hm hlo hhi ↦
    ⟨(a, b), hm, abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩
  have mem1 : ((1109 : ℤ), (4 : ℤ)) ∈ hyb9Boxes := by simp [hyb9Boxes_def]
  have mem2 : ((1121 : ℤ), (8 : ℤ)) ∈ hyb9Boxes := by simp [hyb9Boxes_def]
  have mem3 : ((1139 : ℤ), (10 : ℤ)) ∈ hyb9Boxes := by simp [hyb9Boxes_def]
  have mem4 : ((1161 : ℤ), (12 : ℤ)) ∈ hyb9Boxes := by simp [hyb9Boxes_def]
  have mem5 : ((1185 : ℤ), (12 : ℤ)) ∈ hyb9Boxes := by simp [hyb9Boxes_def]
  have mem6 : ((1207 : ℤ), (10 : ℤ)) ∈ hyb9Boxes := by simp [hyb9Boxes_def]
  have mem7 : ((1227 : ℤ), (10 : ℤ)) ∈ hyb9Boxes := by simp [hyb9Boxes_def]
  have mem8 : ((1247 : ℤ), (10 : ℤ)) ∈ hyb9Boxes := by simp [hyb9Boxes_def]
  have mem9 : ((1266 : ℤ), (9 : ℤ)) ∈ hyb9Boxes := by simp [hyb9Boxes_def]
  by_cases c1 : lam ≤ 1113 / 1000
  · exact mk 1109 4 mem1 (by norm_num; linarith) (by norm_num; linarith)
  by_cases c2 : lam ≤ 1129 / 1000
  · exact mk 1121 8 mem2 (by norm_num; linarith) (by norm_num; linarith)
  by_cases c3 : lam ≤ 1149 / 1000
  · exact mk 1139 10 mem3 (by norm_num; linarith) (by norm_num; linarith)
  by_cases c4 : lam ≤ 1173 / 1000
  · exact mk 1161 12 mem4 (by norm_num; linarith) (by norm_num; linarith)
  by_cases c5 : lam ≤ 1197 / 1000
  · exact mk 1185 12 mem5 (by norm_num; linarith) (by norm_num; linarith)
  by_cases c6 : lam ≤ 1217 / 1000
  · exact mk 1207 10 mem6 (by norm_num; linarith) (by norm_num; linarith)
  by_cases c7 : lam ≤ 1237 / 1000
  · exact mk 1227 10 mem7 (by norm_num; linarith) (by norm_num; linarith)
  by_cases c8 : lam ≤ 1257 / 1000
  · exact mk 1247 10 mem8 (by norm_num; linarith) (by norm_num; linarith)
  exact mk 1266 9 mem9 (by norm_num; linarith) (by norm_num; linarith)

private lemma bluesHybrid3Obj_1096_bounds {r : ℝ}
    (hr : r ∈ Set.Icc (1096123 / 1000000 : ℝ) (1096124 / 1000000)) :
    ((decHybShiftLo (sod 10961235 10000000) (sod 5 10000000)).lo : ℝ) / (decScale : ℝ) ≤
        bluesHybrid3Obj r ∧
      bluesHybrid3Obj r ≤
        ((decHybShiftHi (sod 10961235 10000000) (sod 5 10000000)).hi : ℝ) / (decScale : ℝ) :=
  bluesHybrid3Obj_box_bounds (m := 10961235 / 10000000) (h := 5 / 10000000)
    (by simpa using mem_sod 10961235 10000000) (by simpa using mem_sod 5 10000000)
    (abs_sub_le_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩)

private lemma bluesHybrid3Obj_global_min_aux :
    ∃ lamGlob ∈ Set.Icc (1096123 / 1000000 : ℝ) (1096124 / 1000000),
      ∀ lam : ℝ, bluesHybrid3Obj lamGlob ≤ bluesHybrid3Obj lam := by
  obtain ⟨lamGlob, hmem, hderiv⟩ :=
    hyb_stat_root (by norm_num) hyb_stat_checks.1 hyb_stat_checks.2.1
  have hmem' : lamGlob ∈ Set.Icc (1096123 / 1000000 : ℝ) (1096124 / 1000000) := by
    norm_num at hmem; exact ⟨hmem.1, by linarith [hmem.2]⟩
  have hglob_bnd : bluesHybrid3Obj lamGlob < 6322000000000000000 / (decScale : ℝ) :=
    (bluesHybrid3Obj_1096_bounds hmem').2.trans_lt
      ((div_lt_div_iff_of_pos_right decScale_posR).mpr (by exact_mod_cast hyb_global_min_checks.1))
  refine ⟨lamGlob, hmem', fun lam ↦ ?_⟩
  rcases le_or_gt lam (1105 / 1000) with hleft | hmid
  · exact min_of_deriv_zero_convex (convex_Iic _) hasDerivAt_bluesHybrid3Obj
      (strictMonoOn_of_deriv_pos (convex_Iic _) (by rw [bluesHybrid3Deriv_def]; fun_prop :
        Continuous bluesHybrid3Deriv).continuousOn fun r hr ↦ by
          rw [interior_Iic] at hr; rw [(hasDerivAt_bluesHybrid3Deriv r).deriv]
          exact bluesHybrid3Deriv2_pos_left (le_of_lt hr))
      (by norm_num; linarith [hmem'.2]) hderiv hleft
  · rcases le_or_gt lam (1275 / 1000) with hbox | hright
    · obtain ⟨p, hpMem, hpBnd⟩ := hyb9Boxes_cover hmid hbox
      have hpChk : (6322000000000000000 : ℤ) <
          (decHybShiftLo (sod p.1 1000) (sod p.2 1000)).lo := by
        simpa using (List.all_eq_true.mp hyb9Boxes_check p hpMem)
      have hlo := (bluesHybrid3Obj_box_bounds (m := (p.1 : ℝ) / 1000) (h := (p.2 : ℝ) / 1000)
        (mem_sod p.1 1000) (mem_sod p.2 1000) hpBnd).1
      exact hglob_bnd.le.trans
        (((div_lt_div_iff_of_pos_right decScale_posR).mpr (by exact_mod_cast hpChk)).le.trans hlo)
    · have hmono : StrictMonoOn bluesHybrid3Obj (Set.Ici (1275 / 1000 : ℝ)) :=
        strictMonoOn_of_deriv_pos (convex_Ici _)
          (fun r _ ↦ (hasDerivAt_bluesHybrid3Obj r).continuousAt.continuousWithinAt)
          fun r hr ↦ by
            rw [interior_Ici] at hr; rw [(hasDerivAt_bluesHybrid3Obj r).deriv]
            exact bluesHybrid3Deriv_pos_right (le_of_lt hr)
      have h1275mem : (decHybShiftCoeffs (sod 1275 1000)).1.mem decScale
          (bluesHybrid3Obj (1275 / 1000)) := by
        have hm := (decHybShiftCoeffs_mem (by simpa using mem_sod 1275 1000)).1
        rwa [show (hybShiftCoeffs (1275 / 1000)).1 = bluesHybrid3Obj (1275 / 1000) by
          simpa using (bluesHybrid3Obj_shift_eq (1275 / 1000) 0).symm] at hm
      have h1275 : (6322000000000000000 : ℝ) / (decScale : ℝ) ≤ bluesHybrid3Obj (1275 / 1000) :=
        (dec_gt_rat h1275mem
          (by rw [decScale_def]; norm_num; exact_mod_cast hyb_global_min_checks.2.1)).le
      exact hglob_bnd.le.trans (h1275.trans (hmono (by norm_num) hright.le hright).le)

/-- Global minimizer of the $n = 3$ Hybrid BLUES residual square error over all
$\lambda \in \mathbb{R}$. -/
theorem exists_bluesHybrid_n3_global_min (x : ℝ) :
    ∃ lamGlob ∈ Set.Icc (1096123 / 1000000 : ℝ) (1096124 / 1000000),
      ∀ lam : ℝ, residualSquareError 2 (bluesHybridSeq 2 lamGlob 3) x 1 ≤
        residualSquareError 2 (bluesHybridSeq 2 lam 3) x 1 := by
  obtain ⟨lamGlob, hmem, hmin⟩ := bluesHybrid3Obj_global_min_aux
  refine ⟨lamGlob, hmem, fun lam ↦ ?_⟩
  rw [residualSquareError_bluesHybrid_n3_eq, residualSquareError_bluesHybrid_n3_eq]
  exact mul_le_mul_of_nonneg_left (hmin lam) (Real.exp_pos _).le

private lemma decHybObjAt_mem {r : ℝ} {rI : ScaledInterval} (hr : rI.mem decScale r) :
    (decHybShiftCoeffs rI).1.mem decScale (bluesHybrid3Obj r) := by
  have h := (decHybShiftCoeffs_mem hr).1
  rwa [show (hybShiftCoeffs r).1 = bluesHybrid3Obj r by
    simpa using (bluesHybrid3Obj_shift_eq r 0).symm] at h

private lemma rse_hyb_lt_of_obj {u v x : ℝ} (h : bluesHybrid3Obj u < bluesHybrid3Obj v) :
    residualSquareError 2 (bluesHybridSeq 2 u 3) x 1 <
      residualSquareError 2 (bluesHybridSeq 2 v 3) x 1 := by
  rw [residualSquareError_bluesHybrid_n3_eq, residualSquareError_bluesHybrid_n3_eq]
  exact mul_lt_mul_of_pos_left h (Real.exp_pos _)

/-- Strict improvement of the global optimal parameter `bluesHybridOptLam3` over the reported
parameter `bluesHybridReportedLam3 = 1.18323` (Eq. (25) prose, `BLUES_convergence.tex:323`). -/
theorem bluesHybrid_n3_strict_lt_reported (x : ℝ) :
    residualSquareError 2 (bluesHybridSeq 2 bluesHybridOptLam3 3) x 1 <
      residualSquareError 2 (bluesHybridSeq 2 bluesHybridReportedLam3 3) x 1 := by
  refine rse_hyb_lt_of_obj ?_
  have hb := bluesHybrid3Obj_1096_bounds (r := bluesHybridOptLam3)
    (by rw [bluesHybridOptLam3]; norm_num)
  have hrep : (decHybShiftCoeffs (sod 118323 100000)).1.mem decScale
      (bluesHybrid3Obj bluesHybridReportedLam3) :=
    decHybObjAt_mem (by rw [bluesHybridReportedLam3]; simpa using mem_sod 118323 100000)
  have hlt : ((decHybShiftHi (sod 10961235 10000000) (sod 5 10000000)).hi : ℝ) <
      ((decHybShiftCoeffs (sod 118323 100000)).1.lo : ℝ) :=
    by exact_mod_cast n3_comp_checks.2.1.trans hyb_stat_checks.2.2.2.2
  exact hb.2.trans_lt (((div_lt_div_iff_of_pos_right decScale_posR).mpr hlt).trans_le hrep.1)

/-- Strict improvement of any stationary point $\lambda_{\mathrm{glob}} \in [1.096123, 1.096124]$
over any reported-branch point $\lambda_{\mathrm{loc}} \in [1.183225, 1.183226]$. -/
theorem bluesHybrid_n3_stationary_strict_lt_reported (x : ℝ) {lamGlob lamLoc : ℝ}
    (hg : lamGlob ∈ Set.Icc (1096123 / 1000000 : ℝ) (1096124 / 1000000))
    (hl : lamLoc ∈ Set.Icc (1183225 / 1000000 : ℝ) (1183226 / 1000000)) :
    residualSquareError 2 (bluesHybridSeq 2 lamGlob 3) x 1 <
      residualSquareError 2 (bluesHybridSeq 2 lamLoc 3) x 1 := by
  refine rse_hyb_lt_of_obj ?_
  have hlb := bluesHybrid3Obj_box_bounds (m := 11832255 / 10000000) (h := 5 / 10000000)
    (r := lamLoc) (by simpa using mem_sod 11832255 10000000)
    (by simpa using mem_sod 5 10000000) (abs_sub_le_iff.mpr ⟨by linarith [hl.2],
      by linarith [hl.1]⟩)
  exact (bluesHybrid3Obj_1096_bounds hg).2.trans_lt
    (((div_lt_div_iff_of_pos_right decScale_posR).mpr
      (by exact_mod_cast n3_comp_checks.2.1)).trans_le hlb.1)

/-- Refutation of the reported parameter `bluesHybridReportedLam3 = 1.18323` as a global
minimizer of the $n = 3$ Hybrid BLUES residual square error over $\lambda \in \mathbb{R}$. -/
theorem not_global_min_bluesHybrid_reported (x : ℝ) :
    ¬ (∀ lam : ℝ,
      residualSquareError 2 (bluesHybridSeq 2 bluesHybridReportedLam3 3) x 1 ≤
        residualSquareError 2 (bluesHybridSeq 2 lam 3) x 1) :=
  fun hmin ↦ (bluesHybrid_n3_strict_lt_reported x).not_ge (hmin bluesHybridOptLam3)

/-! ### 2. BLUES $n = 3$ Scheme Accuracy Comparison and Long-Time Dominance -/

private lemma decPolyMem_bluesPicardPoly3 : decPolyMem (bluesPicardPoly 3) picQ3Cert := by
  have hp1 : bluesPicardPoly 1 = 1 + Polynomial.X := by
    change bluesPolyStep (bluesPicardPoly 0) = _
    rw [bluesPicardPoly_zero, bluesPolyStep_one_eq]
  have hp2 : bluesPicardPoly 2 = 1 + Polynomial.X + (1 / 2 : ℝ) • Polynomial.X ^ 2 := by
    change bluesPolyStep (bluesPicardPoly 1) = _; rw [hp1]
    ext i; rcases i with _ | _ | _ | n <;>
      simp only [bluesPolyStep_coeff_zero, bluesPolyStep_coeff_succ, Polynomial.coeff_add,
        AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_X_pow, smul_eq_mul] <;> norm_num
  have hp3 : bluesPicardPoly 3 = 1 + Polynomial.X +
      (1 / 2 : ℝ) • Polynomial.X ^ 2 + (1 / 6 : ℝ) • Polynomial.X ^ 3 := by
    change bluesPolyStep (bluesPicardPoly 2) = _; rw [hp2]
    ext i; rcases i with _ | _ | _ | _ | n <;>
      simp only [bluesPolyStep_coeff_zero, bluesPolyStep_coeff_succ, Polynomial.coeff_add,
        AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_X_pow, smul_eq_mul] <;> norm_num
  rw [hp3, picQ3Cert_def]
  rw [decPolyMem_iff]; simp only [List.length_cons, List.length_nil]
  refine ⟨Nat.lt_succ_iff.mpr (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_),
    fun i hi ↦ ?_⟩
  · rcases n with _ | _ | _ | _ | n
    · omega
    · omega
    · omega
    · omega
    · simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_one,
        Polynomial.coeff_X, Polynomial.coeff_X_pow, smul_eq_mul]
      norm_num
  · rcases i with _ | _ | _ | _ | n <;> simp only [List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Polynomial.coeff_add,
      AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, smul_eq_mul]
    · simpa using mem_sc 1
    · simpa using mem_sc 1
    · simpa using mem_sod 1 2
    · simpa using mem_sod 1 6
    · omega

/-- Strict residual-square-error comparison across all $n = 3$ BLUES schemes at $T = 1, a = 2$:
$\mathrm{Ishikawa} < \mathrm{Hybrid}(\lambda_{\mathrm{glob}}) <
\mathrm{Hybrid}(\lambda_{\mathrm{loc}})$
$< \mathrm{Hybrid}(1.18323) < \mathrm{Mann} < \mathrm{Picard}$. -/
theorem blues_n3_residualSquareError_comparison (x : ℝ) {lamGlob lamLoc : ℝ}
    (hg : lamGlob ∈ Set.Icc (1096123 / 1000000 : ℝ) (1096124 / 1000000))
    (hl : lamLoc ∈ Set.Icc (1183225 / 1000000 : ℝ) (1183226 / 1000000)) :
    residualSquareError 2 bluesIshOpt3 x 1 <
      residualSquareError 2 (bluesHybridSeq 2 lamGlob 3) x 1 ∧
    residualSquareError 2 (bluesHybridSeq 2 lamGlob 3) x 1 <
      residualSquareError 2 (bluesHybridSeq 2 lamLoc 3) x 1 ∧
    residualSquareError 2 (bluesHybridSeq 2 lamLoc 3) x 1 <
      residualSquareError 2 (bluesHybridSeq 2 bluesHybridReportedLam3 3) x 1 ∧
    residualSquareError 2 (bluesHybridSeq 2 bluesHybridReportedLam3 3) x 1 <
      residualSquareError 2 bluesMannOpt3 x 1 ∧
    residualSquareError 2 bluesMannOpt3 x 1 <
      residualSquareError 2 (bluesPicardApprox 2 3) x 1 := by
  have hIsh : (decBInner ishQ3Cert ishQ3Cert).mem decScale (bluesResInner
      (bluesIshikawaPoly bluesIshikawaOptAlphaParam bluesIshikawaOptBetaParam 3)
      (bluesIshikawaPoly bluesIshikawaOptAlphaParam bluesIshikawaOptBetaParam 3)) := by
    rw [bluesIshikawaOptPoly_step_eq 2 bluesIshikawa_opt_nz]
    exact decBInner_mem (by decide) ish_cert_chain.1 ish_cert_chain.1
  have hMann : (decBInner mannQ3Cert mannQ3Cert).mem decScale
      (bluesResInner (bluesMannPoly bluesMannOptParam 3) (bluesMannPoly bluesMannOptParam 3)) := by
    rw [bluesMannPoly_optParam_eq 3]
    exact decBInner_mem (by decide) mann_cert_chain.1 mann_cert_chain.1
  have hPic := decBInner_mem (by decide) decPolyMem_bluesPicardPoly3 decPolyMem_bluesPicardPoly3
  have hgb := bluesHybrid3Obj_1096_bounds hg
  have hrep : (decHybShiftCoeffs (sod 118323 100000)).1.mem decScale
      (bluesHybrid3Obj bluesHybridReportedLam3) :=
    decHybObjAt_mem (by rw [bluesHybridReportedLam3]; simpa using mem_sod 118323 100000)
  have hloc : bluesHybrid3Obj lamLoc < bluesHybrid3Obj bluesHybridReportedLam3 :=
    (max_on_Icc_of_convex (convex_Icc _ _) hasDerivAt_bluesHybrid3Obj
      strictMonoOn_bluesHybrid3Deriv_reported (by norm_num) (by norm_num) hl.1 hl.2).trans_lt
      (max_lt
        (scaled_lt hyb_global_min_checks.2.2.1 (decHybObjAt_mem (mem_sod 1183225 1000000)) hrep)
        (scaled_lt hyb_global_min_checks.2.2.2 (decHybObjAt_mem (mem_sod 1183226 1000000)) hrep))
  refine ⟨?_, bluesHybrid_n3_stationary_strict_lt_reported x hg hl, rse_hyb_lt_of_obj hloc, ?_, ?_⟩
  · rw [residualSquareError_bluesIshikawaSeq_one, residualSquareError_bluesHybrid_n3_eq]
    exact mul_lt_mul_of_pos_left (hIsh.2.trans_lt (((div_lt_div_iff_of_pos_right
      decScale_posR).mpr (by exact_mod_cast n3_comp_checks.1)).trans_le hgb.1)) (Real.exp_pos _)
  · rw [residualSquareError_bluesHybrid_n3_eq, residualSquareError_bluesMannSeq_one]
    exact mul_lt_mul_of_pos_left (scaled_lt n3_comp_checks.2.2.1 hrep hMann) (Real.exp_pos _)
  · rw [residualSquareError_bluesMannSeq_one, residualSquareError_bluesPicardApprox_one]
    exact mul_lt_mul_of_pos_left (scaled_lt n3_comp_checks.2.2.2.1 hMann hPic) (Real.exp_pos _)

private lemma abs_exp_one_sub_eval_n3_bounds {lamGlob lamLoc : ℝ}
    (hg : lamGlob ∈ Set.Icc (1096123 / 1000000 : ℝ) (1096124 / 1000000))
    (hl : lamLoc ∈ Set.Icc (1183225 / 1000000 : ℝ) (1183226 / 1000000)) :
    let eRep := |Real.exp 1 - (bluesHybridPoly bluesHybridReportedLam3 3).eval 1|
    let eLoc := |Real.exp 1 - (bluesHybridPoly lamLoc 3).eval 1|
    let eIsh := |Real.exp 1 - (bluesIshikawaPoly bluesIshikawaOptAlphaParam
      bluesIshikawaOptBetaParam 3).eval 1|
    let eGlob := |Real.exp 1 - (bluesHybridPoly lamGlob 3).eval 1|
    let eMann := |Real.exp 1 - (bluesMannPoly bluesMannOptParam 3).eval 1|
    let ePic := |Real.exp 1 - (bluesPicardPoly 3).eval 1|
    0 < eRep ∧ eRep < eLoc ∧ eLoc < eIsh ∧ eIsh < eGlob ∧ eGlob < eMann ∧ eMann < ePic := by
  have heLo : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have heHi : Real.exp 1 < (27182818286 / 10000000000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have anti : ∀ {u v : ℝ}, 118 / 100 ≤ u → v ≤ 119 / 100 → u ≤ v →
      (bluesHybridPoly v 3).eval 1 ≤ (bluesHybridPoly u 3).eval 1 := fun {u v} hu hv huv ↦ by
    rw [bluesHybridPoly_three_eval_one, bluesHybridPoly_three_eval_one]
    have hdiff : (8 / 3 + v / 8 - v ^ 2 / 10 + 19 / 720 * v ^ 3) -
        (8 / 3 + u / 8 - u ^ 2 / 10 + 19 / 720 * u ^ 3) =
        (v - u) * (1 / 8 - (v + u) / 10 + 19 / 720 * (v ^ 2 + v * u + u ^ 2)) := by ring
    have hfac : 1 / 8 - (v + u) / 10 + 19 / 720 * (v ^ 2 + v * u + u ^ 2) < 0 := by nlinarith
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr huv) hfac.le]
  have hEvRep : (27182819060 / 10000000000 : ℝ) <
      (bluesHybridPoly bluesHybridReportedLam3 3).eval 1 := by
    rw [bluesHybridPoly_three_eval_one, bluesHybridReportedLam3]; norm_num
  have hEvLoc_ge := anti (by linarith [hl.1]) (by norm_num) hl.2
  have hEvLoc_le := anti (by norm_num) (by linarith [hl.2]) hl.1
  have hRepLt : (bluesHybridPoly bluesHybridReportedLam3 3).eval 1 <
      (bluesHybridPoly (1183226 / 1000000) 3).eval 1 := by
    rw [bluesHybridPoly_three_eval_one, bluesHybridPoly_three_eval_one, bluesHybridReportedLam3]
    norm_num
  have hLocUpper : (bluesHybridPoly (1183225 / 1000000) 3).eval 1 <
      (2718281911 / 1000000000 : ℝ) := by rw [bluesHybridPoly_three_eval_one]; norm_num
  have hIshMem : (decListSum ishQ3Cert).mem decScale
      ((bluesIshikawaPoly bluesIshikawaOptAlphaParam bluesIshikawaOptBetaParam 3).eval 1) := by
    rw [bluesIshikawaOptPoly_step_eq 2 bluesIshikawa_opt_nz]; exact decEvalOne_mem ish_cert_chain.1
  have hIshLo := dec_gt_rat (q := 27182793 / 10000000) hIshMem
    (by rw [decScale_def]; norm_num; exact_mod_cast n3_comp_checks.2.2.2.2.1)
  have hIshHi := dec_lt_rat (q := 27182794 / 10000000) hIshMem
    (by rw [decScale_def]; norm_num; exact_mod_cast n3_comp_checks.2.2.2.2.2.1)
  have hGlobBnd : (27182852 / 10000000 : ℝ) < (bluesHybridPoly lamGlob 3).eval 1 ∧
      (bluesHybridPoly lamGlob 3).eval 1 < (27182880 / 10000000 : ℝ) := by
    rw [bluesHybridPoly_three_eval_one]
    have h2l : (1096123 / 1000000 : ℝ) ^ 2 ≤ lamGlob ^ 2 := by nlinarith [hg.1, hg.2]
    have h2u : lamGlob ^ 2 ≤ (1096124 / 1000000 : ℝ) ^ 2 := by nlinarith [hg.1, hg.2]
    have h3l : (1096123 / 1000000 : ℝ) ^ 3 ≤ lamGlob ^ 3 := by nlinarith [hg.1, hg.2, h2l]
    have h3u : lamGlob ^ 3 ≤ (1096124 / 1000000 : ℝ) ^ 3 := by nlinarith [hg.1, hg.2, h2u]
    norm_num at h2l h2u h3l h3u; exact ⟨by linarith [hg.1, h2u, h3l], by linarith [hg.2, h2l, h3u]⟩
  have hMannMem : (decListSum mannQ3Cert).mem decScale
      ((bluesMannPoly bluesMannOptParam 3).eval 1) := by
    rw [bluesMannPoly_optParam_eq 3]; exact decEvalOne_mem mann_cert_chain.1
  have hMannLo := dec_gt_rat (q := 27230 / 10000) hMannMem
    (by rw [decScale_def]; norm_num; exact_mod_cast n3_comp_checks.2.2.2.2.2.2.1)
  have hMannHi := dec_lt_rat (q := 27231 / 10000) hMannMem
    (by rw [decScale_def]; norm_num; exact_mod_cast n3_comp_checks.2.2.2.2.2.2.2)
  have hPicEq : (bluesPicardPoly 3).eval 1 = (8 / 3 : ℝ) := by
    rw [bluesPicardPoly_eval]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial]
    norm_num
  dsimp only
  rw [abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_pos (by linarith),
    abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_pos (by linarith)]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma pointwiseError_blues_eval1 {u : ℝ → ℝ → ℝ} {Q : Polynomial ℝ}
    (hu : u 1 1 = Real.exp (-2 * 1 - 1) * Q.eval 1) :
    pointwiseError 2 u 1 1 = Real.exp (-3) * |Real.exp 1 - Q.eval 1| := by
  rw [show pointwiseError 2 u 1 1 =
      pointwiseError 2 (fun y s ↦ Real.exp (-2 * s - y) * Q.eval s) 1 1 by
        simp only [pointwiseError_apply, hu],
    pointwiseError_separable_blues]
  have h1 : Real.exp (-(2 - 1 : ℝ) * 1) - Real.exp (-2 * 1) * Q.eval 1 =
      Real.exp (-2) * (Real.exp 1 - Q.eval 1) := by rw [mul_sub, ← Real.exp_add]; norm_num
  rw [h1, abs_mul, abs_of_pos (Real.exp_pos (-2)), ← mul_assoc, ← Real.exp_add]; norm_num

/-- Pointwise error comparison at $(x, t) = (1, 1)$ across all $n = 3$ BLUES schemes
(Fig. 2 / Section 4.2): Hybrid(1.18323) < Hybrid($\lambda_{\mathrm{loc}}$) < Ishikawa <
Hybrid($\lambda_{\mathrm{glob}}$) < Mann < Picard. -/
theorem blues_n3_pointwiseError_x1_comparison {lamGlob lamLoc : ℝ}
    (hg : lamGlob ∈ Set.Icc (1096123 / 1000000 : ℝ) (1096124 / 1000000))
    (hl : lamLoc ∈ Set.Icc (1183225 / 1000000 : ℝ) (1183226 / 1000000)) :
    0 < pointwiseError 2 (bluesHybridSeq 2 bluesHybridReportedLam3 3) 1 1 ∧
    pointwiseError 2 (bluesHybridSeq 2 bluesHybridReportedLam3 3) 1 1 <
      pointwiseError 2 (bluesHybridSeq 2 lamLoc 3) 1 1 ∧
    pointwiseError 2 (bluesHybridSeq 2 lamLoc 3) 1 1 <
      pointwiseError 2 bluesIshOpt3 1 1 ∧
    pointwiseError 2 bluesIshOpt3 1 1 <
      pointwiseError 2 (bluesHybridSeq 2 lamGlob 3) 1 1 ∧
    pointwiseError 2 (bluesHybridSeq 2 lamGlob 3) 1 1 <
      pointwiseError 2 bluesMannOpt3 1 1 ∧
    pointwiseError 2 bluesMannOpt3 1 1 <
      pointwiseError 2 (bluesPicardApprox 2 3) 1 1 := by
  have hb := abs_exp_one_sub_eval_n3_bounds hg hl
  rw [pointwiseError_blues_eval1 (bluesHybridSeq_eq_poly 2 _ 3 1 (by norm_num)),
    pointwiseError_blues_eval1 (bluesHybridSeq_eq_poly 2 lamLoc 3 1 (by norm_num)),
    pointwiseError_blues_eval1 (bluesIshikawaSeq_eq_poly 2 _ _ 3 1 (by norm_num)),
    pointwiseError_blues_eval1 (bluesHybridSeq_eq_poly 2 lamGlob 3 1 (by norm_num)),
    pointwiseError_blues_eval1 (bluesMannSeq_eq_poly 2 _ 3 1 (by norm_num)),
    pointwiseError_blues_eval1 ((picardIter_bluesOp_eq_bluesPicardApprox 2 3 1
      (by norm_num)).symm.trans (picardIter_bluesOp_eq_poly 2 3 1 (by norm_num)))]
  have he := Real.exp_pos (-3 : ℝ)
  exact ⟨mul_pos he hb.1, mul_lt_mul_of_pos_left hb.2.1 he,
    mul_lt_mul_of_pos_left hb.2.2.1 he, mul_lt_mul_of_pos_left hb.2.2.2.1 he,
    mul_lt_mul_of_pos_left hb.2.2.2.2.1 he, mul_lt_mul_of_pos_left hb.2.2.2.2.2 he⟩

/-- Base-10 log pointwise error comparison at $(x, t) = (1, 1)$ across all $n = 3$ BLUES schemes
(Fig. 2 / Section 4.2). -/
theorem blues_n3_logTenError_x1_comparison {lamGlob lamLoc : ℝ}
    (hg : lamGlob ∈ Set.Icc (1096123 / 1000000 : ℝ) (1096124 / 1000000))
    (hl : lamLoc ∈ Set.Icc (1183225 / 1000000 : ℝ) (1183226 / 1000000)) :
    logTenError 2 (bluesHybridSeq 2 bluesHybridReportedLam3 3) 1 1 <
      logTenError 2 (bluesHybridSeq 2 lamLoc 3) 1 1 ∧
    logTenError 2 (bluesHybridSeq 2 lamLoc 3) 1 1 < logTenError 2 bluesIshOpt3 1 1 ∧
    logTenError 2 bluesIshOpt3 1 1 < logTenError 2 (bluesHybridSeq 2 lamGlob 3) 1 1 ∧
    logTenError 2 (bluesHybridSeq 2 lamGlob 3) 1 1 < logTenError 2 bluesMannOpt3 1 1 ∧
    logTenError 2 bluesMannOpt3 1 1 < logTenError 2 (bluesPicardApprox 2 3) 1 1 := by
  have hp := blues_n3_pointwiseError_x1_comparison hg hl
  have neOfPos : ∀ {u : ℝ → ℝ → ℝ}, 0 < pointwiseError 2 u 1 1 → u 1 1 ≠ exactSol 2 1 1 :=
    fun {u} hu heq ↦ hu.ne' ((pointwiseError_eq_zero_iff 2 u 1 1).mpr heq)
  have p1 := hp.1; have p2 := p1.trans hp.2.1; have p3 := p2.trans hp.2.2.1
  have p4 := p3.trans hp.2.2.2.1; have p5 := p4.trans hp.2.2.2.2.1; have p6 := p5.trans hp.2.2.2.2.2
  exact ⟨(logTenError_lt_logTenError_iff 2 (neOfPos p1) (neOfPos p2)).mpr hp.2.1,
    (logTenError_lt_logTenError_iff 2 (neOfPos p2) (neOfPos p3)).mpr hp.2.2.1,
    (logTenError_lt_logTenError_iff 2 (neOfPos p3) (neOfPos p4)).mpr hp.2.2.2.1,
    (logTenError_lt_logTenError_iff 2 (neOfPos p4) (neOfPos p5)).mpr hp.2.2.2.2.1,
    (logTenError_lt_logTenError_iff 2 (neOfPos p5) (neOfPos p6)).mpr hp.2.2.2.2.2⟩

/-- Long-time convergence ($t \to \infty$) of the $n = 3$ optimal BLUES Mann approximation at
$a = 2$. -/
theorem tendsto_pointwiseError_bluesMann_opt3 (x : ℝ) :
    Tendsto (fun t : ℝ ↦ pointwiseError 2 bluesMannOpt3 x t) atTop (𝓝 0) :=
  tendsto_pointwiseError_bluesMannSeq (by norm_num) bluesMannOptParam 3 x

/-- Long-time convergence ($t \to \infty$) of the $n = 3$ optimal BLUES Ishikawa approximation
at $a = 2$. -/
theorem tendsto_pointwiseError_bluesIshikawa_opt3 (x : ℝ) :
    Tendsto (fun t : ℝ ↦ pointwiseError 2 bluesIshOpt3 x t) atTop (𝓝 0) :=
  tendsto_pointwiseError_bluesIshikawaSeq (by norm_num) _ _ 3 x

/-- Long-time convergence ($t \to \infty$) of the $n = 3$ Hybrid BLUES approximation at $a = 2$. -/
theorem tendsto_pointwiseError_bluesHybrid_opt3 (lam x : ℝ) :
    Tendsto (fun t : ℝ ↦ pointwiseError 2 (bluesHybridSeq 2 lam 3) x t) atTop (𝓝 0) :=
  tendsto_pointwiseError_bluesHybridSeq (by norm_num) lam 3 x

/-- Long-time pointwise dominance ($t \to \infty$) of the $n = 3$ optimal BLUES Mann, Ishikawa,
and Hybrid schemes over any non-constant VIM polynomial approximant at $a = 2$. -/
theorem eventually_pointwiseError_blues_opt3_lt_vim_poly {P : Polynomial ℝ}
    (hdeg : 0 < P.natDegree) (lam x : ℝ) :
    (∀ᶠ t : ℝ in atTop, pointwiseError 2 bluesMannOpt3 x t <
      pointwiseError 2 (fun y s ↦ Real.exp (-y) * P.eval s) x t) ∧
    (∀ᶠ t : ℝ in atTop, pointwiseError 2 bluesIshOpt3 x t <
      pointwiseError 2 (fun y s ↦ Real.exp (-y) * P.eval s) x t) ∧
    (∀ᶠ t : ℝ in atTop, pointwiseError 2 (bluesHybridSeq 2 lam 3) x t <
      pointwiseError 2 (fun y s ↦ Real.exp (-y) * P.eval s) x t) := by
  have wrap : ∀ {u : ℝ → ℝ → ℝ} {Q : Polynomial ℝ},
      (∀ y t, 0 ≤ t → u y t = Real.exp (-2 * t - y) * Q.eval t) →
      (∀ᶠ t : ℝ in atTop, pointwiseError 2 u x t <
        pointwiseError 2 (fun y s ↦ Real.exp (-y) * P.eval s) x t) := fun {u Q} hu ↦ by
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      eventually_pointwiseError_blues_lt_vim_poly (a := 2) (by norm_num) Q hdeg x] with t ht0 hlt
    rw [pointwiseError_apply] at hlt ⊢; rw [hu x t ht0]; exact hlt
  exact ⟨wrap (bluesMannSeq_eq_poly 2 _ 3), wrap (bluesIshikawaSeq_eq_poly 2 _ _ 3),
    wrap (bluesHybridSeq_eq_poly 2 lam 3)⟩

private lemma opt3Grid_of_lift {E : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {lamB lamV x : ℝ}
    (hLift : ∀ {P : Polynomial ℝ}, 0 < P.natDegree →
      (∀ᶠ t : ℝ in atTop, E bluesMannOpt3 x t < E (fun y s ↦ Real.exp (-y) * P.eval s) x t) ∧
      (∀ᶠ t : ℝ in atTop, E bluesIshOpt3 x t < E (fun y s ↦ Real.exp (-y) * P.eval s) x t) ∧
      (∀ᶠ t : ℝ in atTop,
        E (bluesHybridSeq 2 lamB 3) x t < E (fun y s ↦ Real.exp (-y) * P.eval s) x t)) :
    (∀ᶠ t : ℝ in atTop, E bluesMannOpt3 x t < E (vimPicardApprox 2 3) x t ∧
      E bluesMannOpt3 x t < E vimMannOpt3 x t ∧ E bluesMannOpt3 x t < E vimIshOpt3 x t ∧
      E bluesMannOpt3 x t < E (vimHybridSeq 2 lamV 3) x t) ∧
    (∀ᶠ t : ℝ in atTop, E bluesIshOpt3 x t < E (vimPicardApprox 2 3) x t ∧
      E bluesIshOpt3 x t < E vimMannOpt3 x t ∧ E bluesIshOpt3 x t < E vimIshOpt3 x t ∧
      E bluesIshOpt3 x t < E (vimHybridSeq 2 lamV 3) x t) ∧
    (∀ᶠ t : ℝ in atTop, E (bluesHybridSeq 2 lamB 3) x t < E (vimPicardApprox 2 3) x t ∧
      E (bluesHybridSeq 2 lamB 3) x t < E vimMannOpt3 x t ∧
      E (bluesHybridSeq 2 lamB 3) x t < E vimIshOpt3 x t ∧
      E (bluesHybridSeq 2 lamB 3) x t < E (vimHybridSeq 2 lamV 3) x t) := by
  have hPicPos : 0 < (vimPicardPoly 2 3).natDegree := Nat.pos_of_ne_zero fun h0 ↦ by
    have hc := Polynomial.coeff_eq_zero_of_natDegree_lt
      (by omega : (vimPicardPoly 2 3).natDegree < 1)
    rw [vimPicardPoly_eq_sum] at hc
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial,
      Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow] at hc
    norm_num at hc
  have hHybPos : 0 < (vimHybridPoly 2 lamV 3).natDegree := by
    have hc0 : ∀ n : ℕ, (vimHybridPoly 2 lamV n).coeff 0 = 1
      | 0 => by simp [vimHybridPoly_zero]
      | n + 1 => by
        rw [vimHybridPoly_succ, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
          AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, smul_eq_mul,
          vimPolyStep_coeff_zero, vimPolyStep_coeff_zero]; ring
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hc := Polynomial.coeff_eq_zero_of_natDegree_lt
      (by omega : (vimHybridPoly 2 lamV 3).natDegree < 1)
    rw [vimHybridPoly_succ, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, smul_eq_mul,
      vimPolyStep_coeff_succ, vimPolyStep_coeff_succ, hc0, vimPolyStep_coeff_zero] at hc
    linarith
  have hP := hLift hPicPos; have hM := hLift vimMannPoly_opt3_natDegree_pos
  have hI := hLift vimIshikawaPoly_opt3_natDegree_pos; have hH := hLift hHybPos
  rw [show (fun y s ↦ Real.exp (-y) * (vimPicardPoly 2 3).eval s) = vimPicardApprox 2 3 from
      funext fun y ↦ funext fun s ↦ by rw [vimPicardApprox_apply, vimPicardPoly_eval]] at hP
  rw [show (fun y s ↦ Real.exp (-y) * (vimMannPoly 2 vimMannOptParam 3).eval s) = vimMannOpt3 from
      funext fun y ↦ funext fun s ↦ (vimMannSeq_eq_poly 2 vimMannOptParam 3 y s).symm] at hM
  rw [show (fun y s ↦ Real.exp (-y) *
      (vimIshikawaPoly 2 vimIshikawaOptAlphaParam vimIshikawaOptBetaParam 3).eval s) = vimIshOpt3
      from funext fun y ↦ funext fun s ↦ (vimIshikawaSeq_eq_poly 2 _ _ 3 y s).symm] at hI
  rw [show (fun y s ↦ Real.exp (-y) * (vimHybridPoly 2 lamV 3).eval s) = vimHybridSeq 2 lamV 3 from
      funext fun y ↦ funext fun s ↦ (vimHybridSeq_eq_poly 2 lamV 3 y s).symm] at hH
  have pack : ∀ {a b c d : ℝ → Prop}, (∀ᶠ t in atTop, a t) → (∀ᶠ t in atTop, b t) →
      (∀ᶠ t in atTop, c t) → (∀ᶠ t in atTop, d t) →
      (∀ᶠ t in atTop, a t ∧ b t ∧ c t ∧ d t) := fun ha hb hc hd ↦ by
    filter_upwards [ha, hb, hc, hd] with t ha hb hc hd; exact ⟨ha, hb, hc, hd⟩
  exact ⟨pack hP.1 hM.1 hI.1 hH.1, pack hP.2.1 hM.2.1 hI.2.1 hH.2.1,
    pack hP.2.2 hM.2.2 hI.2.2 hH.2.2⟩

/-- Concrete long-time pointwise error dominance ($t \to \infty$) of all three optimal $n = 3$
BLUES schemes (Mann, Ishikawa, Hybrid) over all four $n = 3$ VIM schemes (Picard, Mann, Ishikawa,
Hybrid) at $a = 2$. -/
theorem eventually_pointwiseError_blues_opt3_lt_vim_opt3 (lamB lamV x : ℝ) :
    (∀ᶠ t : ℝ in atTop, pointwiseError 2 bluesMannOpt3 x t <
        pointwiseError 2 (vimPicardApprox 2 3) x t ∧
      pointwiseError 2 bluesMannOpt3 x t < pointwiseError 2 vimMannOpt3 x t ∧
      pointwiseError 2 bluesMannOpt3 x t < pointwiseError 2 vimIshOpt3 x t ∧
      pointwiseError 2 bluesMannOpt3 x t < pointwiseError 2 (vimHybridSeq 2 lamV 3) x t) ∧
    (∀ᶠ t : ℝ in atTop, pointwiseError 2 bluesIshOpt3 x t <
        pointwiseError 2 (vimPicardApprox 2 3) x t ∧
      pointwiseError 2 bluesIshOpt3 x t < pointwiseError 2 vimMannOpt3 x t ∧
      pointwiseError 2 bluesIshOpt3 x t < pointwiseError 2 vimIshOpt3 x t ∧
      pointwiseError 2 bluesIshOpt3 x t < pointwiseError 2 (vimHybridSeq 2 lamV 3) x t) ∧
    (∀ᶠ t : ℝ in atTop, pointwiseError 2 (bluesHybridSeq 2 lamB 3) x t <
        pointwiseError 2 (vimPicardApprox 2 3) x t ∧
      pointwiseError 2 (bluesHybridSeq 2 lamB 3) x t < pointwiseError 2 vimMannOpt3 x t ∧
      pointwiseError 2 (bluesHybridSeq 2 lamB 3) x t < pointwiseError 2 vimIshOpt3 x t ∧
      pointwiseError 2 (bluesHybridSeq 2 lamB 3) x t <
        pointwiseError 2 (vimHybridSeq 2 lamV 3) x t) :=
  opt3Grid_of_lift fun hdeg ↦ eventually_pointwiseError_blues_opt3_lt_vim_poly hdeg lamB x

/-- Concrete long-time base-10 log error dominance ($t \to \infty$) of all three optimal $n = 3$
BLUES schemes (Mann, Ishikawa, Hybrid) over all four $n = 3$ VIM schemes (Picard, Mann, Ishikawa,
Hybrid) at $a = 2$. -/
theorem eventually_logTenError_blues_opt3_lt_vim_opt3 (lamB lamV x : ℝ) :
    (∀ᶠ t : ℝ in atTop, logTenError 2 bluesMannOpt3 x t <
        logTenError 2 (vimPicardApprox 2 3) x t ∧
      logTenError 2 bluesMannOpt3 x t < logTenError 2 vimMannOpt3 x t ∧
      logTenError 2 bluesMannOpt3 x t < logTenError 2 vimIshOpt3 x t ∧
      logTenError 2 bluesMannOpt3 x t < logTenError 2 (vimHybridSeq 2 lamV 3) x t) ∧
    (∀ᶠ t : ℝ in atTop, logTenError 2 bluesIshOpt3 x t <
        logTenError 2 (vimPicardApprox 2 3) x t ∧
      logTenError 2 bluesIshOpt3 x t < logTenError 2 vimMannOpt3 x t ∧
      logTenError 2 bluesIshOpt3 x t < logTenError 2 vimIshOpt3 x t ∧
      logTenError 2 bluesIshOpt3 x t < logTenError 2 (vimHybridSeq 2 lamV 3) x t) ∧
    (∀ᶠ t : ℝ in atTop, logTenError 2 (bluesHybridSeq 2 lamB 3) x t <
        logTenError 2 (vimPicardApprox 2 3) x t ∧
      logTenError 2 (bluesHybridSeq 2 lamB 3) x t < logTenError 2 vimMannOpt3 x t ∧
      logTenError 2 (bluesHybridSeq 2 lamB 3) x t < logTenError 2 vimIshOpt3 x t ∧
      logTenError 2 (bluesHybridSeq 2 lamB 3) x t <
        logTenError 2 (vimHybridSeq 2 lamV 3) x t) := by
  refine opt3Grid_of_lift fun {P} hdeg ↦ ?_
  have wrapL : ∀ {u : ℝ → ℝ → ℝ} {Q : Polynomial ℝ},
      (∀ y t, 0 ≤ t → u y t = Real.exp (-2 * t - y) * Q.eval t) →
      (∀ᶠ t : ℝ in atTop, logTenError 2 u x t <
        logTenError 2 (fun y s ↦ Real.exp (-y) * P.eval s) x t) := fun {u Q} hu ↦ by
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      eventually_logTenError_blues_lt_vim_poly (a := 2) (by norm_num) Q hdeg x] with t ht0 hlt
    rw [logTenError_apply, pointwiseError_apply] at hlt ⊢; rw [hu x t ht0]; exact hlt
  exact ⟨wrapL (bluesMannSeq_eq_poly 2 _ 3), wrapL (bluesIshikawaSeq_eq_poly 2 _ _ 3),
    wrapL (bluesHybridSeq_eq_poly 2 lamB 3)⟩

end Papers.arxiv_2207_08632

end
