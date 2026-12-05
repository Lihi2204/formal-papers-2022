module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -P. Allouche, "H\"older and Kurokawa
   meet Borwein--Dykshoorn and Adamchik", arXiv:2205.09492, https://arxiv.org/abs/2205.09492.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BarnesG
public import PaperLib.Analysis.SpecialFunctions.MultipleSine.KurokawaValues
public import PaperLib.Analysis.SpecialFunctions.StirlingBinet
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Analysis.SpecialFunctions.StirlingAppell
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.Bernoulli

/-!
# Section 7 Conclusion: Euler's $\zeta'(-2)$ Identity and the M\"uller--Schleicher Limit

This module formalizes the second question in Section 7 ("Conclusion") of J.-P. Allouche,
*"H\"older and Kurokawa meet Borwein--Dykshoorn and Adamchik"* (`arXiv:2205.09492`), proved
under standard Lean axioms:

* `Papers.arxiv_2205_09492.deriv_riemannZeta_neg_two`: Euler's identity
  $\zeta'(-2) = -\zeta(3) / (4\pi^2)$.
* `Papers.arxiv_2205_09492.seven_mul_zeta_three_div_eq`:
  $7\zeta(3) / (4\pi^2) = -7\zeta'(-2)$.
* `Papers.arxiv_2205_09492.mullerSchleicher_rhs_eq`: equivalence between the two forms of the
  M\"uller--Schleicher limiting constant using $A = \exp(1/12 - \zeta'(-1))$.
* `Papers.arxiv_2205_09492.mullerSchleicherSeq`,
  `Papers.arxiv_2205_09492.mullerSchleicher_limit`,
  `Papers.arxiv_2205_09492.mullerSchleicher_limit_zetaPrime`,
  `Papers.arxiv_2205_09492.mullerSchleicher_limit_zetaDerivNegTwo`: the M\"uller--Schleicher
  limit identity via an exact Barnes-$G$/Gamma identity, NIST/Stirling asymptotics, and
  $\mathcal{S}_3(1/2)$.
-/

public section

namespace Papers.arxiv_2205_09492

open Filter Topology

/-! ### Euler's $\zeta'(-2)$ Identity and Right-Hand Constant Equivalence -/

/-- Euler's derivative identity at $-2$: $\zeta'(-2) = -\zeta(3) / (4\pi^2)$. -/
theorem deriv_riemannZeta_neg_two :
    deriv riemannZeta (-2 : ℂ) = -(riemannZeta 3 / (4 * (Real.pi : ℂ) ^ 2)) := by
  let F : ℂ → ℂ := fun s ↦
    2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * riemannZeta s
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hF_diff : DifferentiableAt ℂ F 3 := by
    have h1 : DifferentiableAt ℂ (fun s : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-s)) 3 :=
      (differentiableAt_id.neg.const_cpow (Or.inl h2pi_ne)).const_mul 2
    have h2 : DifferentiableAt ℂ Complex.Gamma 3 := by
      refine Complex.differentiableAt_Gamma 3 fun m hm ↦ ?_
      have hre := congrArg Complex.re hm
      norm_num at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have h3 : DifferentiableAt ℂ riemannZeta 3 :=
      differentiableAt_riemannZeta (by norm_num)
    exact (h1.mul h2).mul h3
  have hcos : HasDerivAt (fun s : ℂ ↦ Complex.cos ((Real.pi : ℂ) * s / 2))
      ((Real.pi : ℂ) / 2) 3 := by
    have hlin : HasDerivAt (fun s : ℂ ↦ (Real.pi : ℂ) * s / 2) ((Real.pi : ℂ) / 2) 3 := by
      simpa using (((hasDerivAt_id (3 : ℂ)).const_mul (Real.pi : ℂ)).div_const 2)
    have h0 := (Complex.hasDerivAt_cos ((Real.pi : ℂ) * 3 / 2)).comp 3 hlin
    have harg : (Real.pi : ℂ) * 3 / 2 = (Real.pi : ℂ) / 2 + (Real.pi : ℂ) := by ring
    refine (h0.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [harg, Complex.sin_add_pi, Complex.sin_pi_div_two]
    ring
  have hprod : HasDerivAt (fun s : ℂ ↦ F s * Complex.cos ((Real.pi : ℂ) * s / 2))
      (F 3 * ((Real.pi : ℂ) / 2)) 3 := by
    have hmul := hF_diff.hasDerivAt.fun_mul hcos
    have hcos0 : Complex.cos ((Real.pi : ℂ) * 3 / 2) = 0 := by
      rw [show (Real.pi : ℂ) * 3 / 2 = (Real.pi : ℂ) / 2 + (Real.pi : ℂ) by ring,
        Complex.cos_add_pi, Complex.cos_pi_div_two, neg_zero]
    refine hmul.congr_deriv ?_
    rw [hcos0, mul_zero, zero_add]
  have hev : (fun s : ℂ ↦ riemannZeta (1 - s)) =ᶠ[𝓝 (3 : ℂ)]
      fun s ↦ F s * Complex.cos ((Real.pi : ℂ) * s / 2) := by
    filter_upwards [Metric.ball_mem_nhds (3 : ℂ) one_pos] with s hs
    have hre : 2 < s.re := by
      have habs : |s.re - 3| < 1 := by
        calc |s.re - 3| = |(s - 3).re| := by simp
          _ ≤ ‖s - 3‖ := Complex.abs_re_le_norm (s - 3)
          _ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      linarith [abs_lt.mp habs |>.1]
    have hs_nat : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n hn ↦ by
      have := congrArg Complex.re hn
      simp only [Complex.neg_re, Complex.natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hs1 : s ≠ 1 := fun h1 ↦ by
      have := congrArg Complex.re h1
      simp only [Complex.one_re] at this
      linarith
    rw [riemannZeta_one_sub hs_nat hs1]
    dsimp only [F]
    ring
  have h1 : HasDerivAt (fun s : ℂ ↦ riemannZeta (1 - s)) (F 3 * ((Real.pi : ℂ) / 2)) 3 :=
    hprod.congr_of_eventuallyEq hev
  have h2 : HasDerivAt (fun s : ℂ ↦ riemannZeta (1 - s)) (-deriv riemannZeta (-2 : ℂ)) 3 := by
    have hz : HasDerivAt riemannZeta (deriv riemannZeta (-2 : ℂ)) (1 - 3) := by
      rw [show (1 : ℂ) - 3 = -2 by norm_num]
      exact (differentiableAt_riemannZeta (by norm_num)).hasDerivAt
    have hsub : HasDerivAt (fun s : ℂ ↦ (1 : ℂ) - s) (-1) 3 := by
      simpa using (hasDerivAt_const (3 : ℂ) (1 : ℂ)).fun_sub (hasDerivAt_id (3 : ℂ))
    simpa only [Function.comp_def, mul_neg, mul_one] using hz.comp 3 hsub
  have huniq := h2.unique h1
  have hF3 : F 3 * ((Real.pi : ℂ) / 2) = riemannZeta 3 / (4 * (Real.pi : ℂ) ^ 2) := by
    dsimp only [F]
    have hpow : (2 * (Real.pi : ℂ)) ^ (-3 : ℂ) = ((2 * (Real.pi : ℂ)) ^ (3 : ℕ))⁻¹ := by
      rw [show (-3 : ℂ) = ((-3 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast,
        zpow_neg]
      norm_cast
    have hG3 : Complex.Gamma 3 = 2 := by
      rw [show (3 : ℂ) = ((2 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
      norm_num
    rw [hpow, hG3]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi_ne]
    ring
  rw [hF3] at huniq
  exact neg_eq_iff_eq_neg.mp huniq

/-- Relation $7\zeta(3) / (4\pi^2) = -7\zeta'(-2)$ noted in Section 7. -/
theorem seven_mul_zeta_three_div_eq :
    7 * (riemannZeta 3).re / (4 * Real.pi ^ 2) = -7 * (deriv riemannZeta (-2 : ℂ)).re := by
  have h := congrArg Complex.re deriv_riemannZeta_neg_two
  rw [Complex.neg_re, show (4 * (Real.pi : ℂ) ^ 2) = ((4 * Real.pi ^ 2 : ℝ) : ℂ) by
      push_cast; rfl,
    Complex.div_ofReal_re] at h
  rw [h]
  ring

/-- Equivalence between the two forms of the M\"uller--Schleicher limiting constant in Section 7
via $A = \exp(1/12 - \zeta'(-1))$. -/
theorem mullerSchleicher_rhs_eq :
    (2 : ℝ) ^ (1 / 12 : ℝ) *
        Real.exp (5 / 24 - 3 / 2 * (deriv riemannZeta (-1 : ℂ)).re -
          7 * (riemannZeta 3).re / (16 * Real.pi ^ 2)) =
      (2 * Real.exp 1) ^ (1 / 12 : ℝ) * Real.glaisherKinkelinConstant ^ (3 / 2 : ℝ) *
        Real.exp (-7 * (riemannZeta 3).re / (16 * Real.pi ^ 2)) := by
  rw [Real.mul_rpow zero_le_two (Real.exp_pos 1).le, Real.glaisherKinkelinConstant_def,
    ← Real.exp_mul, ← Real.exp_mul]
  rw [show (2 : ℝ) ^ (1 / 12 : ℝ) * Real.exp (1 * (1 / 12)) *
        Real.exp ((1 / 12 - (deriv riemannZeta (-1 : ℂ)).re) * (3 / 2)) *
        Real.exp (-7 * (riemannZeta 3).re / (16 * Real.pi ^ 2)) =
      (2 : ℝ) ^ (1 / 12 : ℝ) *
        (Real.exp (1 * (1 / 12)) *
          Real.exp ((1 / 12 - (deriv riemannZeta (-1 : ℂ)).re) * (3 / 2)) *
          Real.exp (-7 * (riemannZeta 3).re / (16 * Real.pi ^ 2))) by ring,
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-! ### M\"uller--Schleicher Sequence Definition -/

/-- The `n`-th term of the M\"uller--Schleicher product sequence:
$e^{n(4n+1)/4} n^{-1/8 - n(n+1)} (2\pi)^{-n/2} \prod_{k=1}^{2n} \Gamma(1 + k/2)^{k(-1)^k}$. -/
noncomputable def mullerSchleicherSeq (n : ℕ) : ℝ :=
  Real.exp ((n : ℝ) * (4 * (n : ℝ) + 1) / 4) *
    (n : ℝ) ^ (-(1 / 8 + (n : ℝ) * ((n : ℝ) + 1))) *
    (2 * Real.pi) ^ (-(n : ℝ) / 2) *
    ∏ k ∈ Finset.Icc 1 (2 * n), Real.Gamma (1 + (k : ℝ) / 2) ^ ((k : ℤ) * (-1 : ℤ) ^ k)

/-- Definitional unfolding of `mullerSchleicherSeq`. -/
theorem mullerSchleicherSeq_def (n : ℕ) :
    mullerSchleicherSeq n =
      Real.exp ((n : ℝ) * (4 * (n : ℝ) + 1) / 4) *
        (n : ℝ) ^ (-(1 / 8 + (n : ℝ) * ((n : ℝ) + 1))) *
        (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        ∏ k ∈ Finset.Icc 1 (2 * n),
          Real.Gamma (1 + (k : ℝ) / 2) ^ ((k : ℤ) * (-1 : ℤ) ^ k) := by
  rfl

/-! ### Exact Finite Identity for the Gamma Product -/

private noncomputable def logM (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (2 * n),
    ((k : ℝ) * (-1 : ℝ) ^ k) * Real.log (Real.Gamma (1 + (k : ℝ) / 2))

private noncomputable def sumQ0 (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 2 * Real.log (1 - 1 / (4 * (m : ℝ) ^ 2))

private noncomputable def msSimp (n : ℕ) : ℝ :=
  ((n : ℝ) ^ 2 + 2 * (n : ℝ)) * Real.log (Real.Gamma ((n : ℝ) + 1)) -
    ((n : ℝ) ^ 2 + (n : ℝ) - 1 / 2) * Real.log (Real.Gamma ((n : ℝ) + 1 / 2)) -
    (1 / 2) * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 1 / 2) -
    Real.log (Real.barnesG ((n : ℝ) + 1)) +
    Real.log (Real.barnesG ((n : ℝ) + 1 / 2)) -
    Real.log (Real.barnesG (3 / 2)) +
    (1 / 2) * Real.log (Real.Gamma (1 / 2))

private lemma log_Gamma_add_one {x : ℝ} (hx : 0 < x) :
    Real.log (Real.Gamma (x + 1)) = Real.log x + Real.log (Real.Gamma x) := by
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']

private lemma log_barnesG_add_one {x : ℝ} (hx : 0 < x) :
    Real.log (Real.barnesG (x + 1)) = Real.log (Real.Gamma x) + Real.log (Real.barnesG x) := by
  rw [Real.barnesG_add_one hx.ne',
    Real.log_mul (Real.Gamma_pos_of_pos hx).ne' (Real.barnesG_pos hx).ne']

private lemma sumQ0_succ (n : ℕ) :
    sumQ0 (n + 1) =
      sumQ0 n + ((n + 1 : ℕ) : ℝ) ^ 2 * Real.log (1 - 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
  dsimp only [sumQ0]
  exact Finset.sum_Icc_succ_top
    (f := fun m : ℕ ↦ (m : ℝ) ^ 2 * Real.log (1 - 1 / (4 * (m : ℝ) ^ 2))) (Nat.succ_pos n)

private lemma logM_sub_half_sumQ0 (n : ℕ) :
    logM n - (1 / 2) * sumQ0 n = msSimp n := by
  induction n with
  | zero =>
    have hG32 : Real.log (Real.barnesG (3 / 2)) =
        Real.log (Real.Gamma (1 / 2)) + Real.log (Real.barnesG (1 / 2)) := by
      simpa only [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] using
        log_barnesG_add_one (by norm_num : (0 : ℝ) < 1 / 2)
    simp [logM, sumQ0, msSimp, Real.barnesG_one, hG32]
    ring
  | succ n ih =>
    have hlogM_step :
        logM (n + 1) =
          logM n - (2 * (n : ℝ) + 1) * Real.log (Real.Gamma ((n : ℝ) + 3 / 2)) +
            (2 * (n : ℝ) + 2) * Real.log (Real.Gamma ((n : ℝ) + 2)) := by
      dsimp only [logM]
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      have ho : (-1 : ℝ) ^ (2 * n + 1) = -1 := by simp [pow_add, pow_mul]
      have he : (-1 : ℝ) ^ (2 * n + 1 + 1) = 1 := by
        rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega]; simp [pow_mul]
      have h32 : 1 + ((2 * n + 1 : ℕ) : ℝ) / 2 = (n : ℝ) + 3 / 2 := by push_cast; ring
      have h2 : 1 + ((2 * n + 1 + 1 : ℕ) : ℝ) / 2 = (n : ℝ) + 2 := by push_cast; ring
      rw [ho, he, h32, h2]
      push_cast
      ring
    have hsumQ0_step :
        sumQ0 (n + 1) =
          sumQ0 n + ((n : ℝ) + 1) ^ 2 *
            (Real.log ((n : ℝ) + 1 / 2) + Real.log ((n : ℝ) + 3 / 2) -
              2 * Real.log ((n : ℝ) + 1)) := by
      rw [sumQ0_succ]
      have h12 : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
      have h32 : (0 : ℝ) < (n : ℝ) + 3 / 2 := by positivity
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have harg : 1 - 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2) =
          ((n : ℝ) + 1 / 2) * ((n : ℝ) + 3 / 2) / ((n : ℝ) + 1) ^ 2 := by
        push_cast
        field_simp [h1.ne']
        ring
      rw [harg, Real.log_div (mul_pos h12 h32).ne' (pow_pos h1 2).ne',
        Real.log_mul h12.ne' h32.ne', Real.log_pow]
      push_cast
      ring
    have hG1 : Real.log (Real.Gamma ((n : ℝ) + 2)) =
        Real.log ((n : ℝ) + 1) + Real.log (Real.Gamma ((n : ℝ) + 1)) := by
      simpa only [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] using
        log_Gamma_add_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    have hG32 : Real.log (Real.Gamma ((n : ℝ) + 3 / 2)) =
        Real.log ((n : ℝ) + 1 / 2) + Real.log (Real.Gamma ((n : ℝ) + 1 / 2)) := by
      simpa only [show (n : ℝ) + 1 / 2 + 1 = (n : ℝ) + 3 / 2 by ring] using
        log_Gamma_add_one (by positivity : (0 : ℝ) < (n : ℝ) + 1 / 2)
    have hB1 : Real.log (Real.barnesG ((n : ℝ) + 2)) =
        Real.log (Real.Gamma ((n : ℝ) + 1)) + Real.log (Real.barnesG ((n : ℝ) + 1)) := by
      simpa only [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] using
        log_barnesG_add_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    have hB32 : Real.log (Real.barnesG ((n : ℝ) + 3 / 2)) =
        Real.log (Real.Gamma ((n : ℝ) + 1 / 2)) + Real.log (Real.barnesG ((n : ℝ) + 1 / 2)) := by
      simpa only [show (n : ℝ) + 1 / 2 + 1 = (n : ℝ) + 3 / 2 by ring] using
        log_barnesG_add_one (by positivity : (0 : ℝ) < (n : ℝ) + 1 / 2)
    have hLHS : logM (n + 1) - (1 / 2) * sumQ0 (n + 1) =
        msSimp n +
          ((n : ℝ) ^ 2 + 4 * (n : ℝ) + 3) * Real.log ((n : ℝ) + 1) +
          (2 * (n : ℝ) + 2) * Real.log (Real.Gamma ((n : ℝ) + 1)) -
          ((1 / 2) * (n : ℝ) ^ 2 + 3 * (n : ℝ) + 3 / 2) * Real.log ((n : ℝ) + 1 / 2) -
          (1 / 2) * ((n : ℝ) + 1) ^ 2 * Real.log ((n : ℝ) + 3 / 2) -
          (2 * (n : ℝ) + 1) * Real.log (Real.Gamma ((n : ℝ) + 1 / 2)) := by
      rw [hlogM_step, hsumQ0_step, hG1, hG32]
      linear_combination ih
    rw [hLHS]
    dsimp only [msSimp]
    push_cast
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring,
      show (n : ℝ) + 1 + 1 / 2 = (n : ℝ) + 3 / 2 by ring,
      hG1, hG32, hB1, hB32]
    ring

/-! ### Kurokawa Triple Sine Limit for `sumQ0` -/

private noncomputable def halfFactor (m : ℕ) : ℝ :=
  (1 - 1 / (4 * ((m : ℝ) + 1) ^ 2)) ^ ((m + 1) ^ 2) * Real.exp (1 / 4)

private lemma halfFactor_base_pos (m : ℕ) : 0 < 1 - 1 / (4 * ((m : ℝ) + 1) ^ 2) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hden : (4 : ℝ) ≤ 4 * ((m : ℝ) + 1) ^ 2 := by nlinarith
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hden]

private lemma halfFactor_pos (m : ℕ) : 0 < halfFactor m :=
  mul_pos (pow_pos (halfFactor_base_pos m) _) (Real.exp_pos _)

private lemma log_halfFactor_eq (m : ℕ) :
    Real.log (halfFactor m) =
      ((m : ℝ) + 1) ^ 2 * Real.log (1 - 1 / (4 * ((m : ℝ) + 1) ^ 2)) + 1 / 4 := by
  dsimp only [halfFactor]
  rw [Real.log_mul (pow_pos (halfFactor_base_pos m) _).ne' (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp]
  push_cast
  ring

private lemma abs_log_halfFactor_le (m : ℕ) :
    |Real.log (halfFactor m)| ≤ 1 / ((m : ℝ) + 1) ^ 2 := by
  rw [log_halfFactor_eq]
  set u : ℝ := -(1 / (4 * ((m : ℝ) + 1) ^ 2))
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hu_abs : |u| = 1 / (4 * ((m : ℝ) + 1) ^ 2) := by
    dsimp only [u]; rw [abs_neg, abs_of_pos (by positivity)]
  have hu_le : |u| ≤ 1 / 4 :=
    hu_abs ▸ one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hlog_bound := Real.abs_log_one_add_sub_logTaylorPoly_le 1 (hu_le.trans (by norm_num))
  have hpoly : Real.logTaylorPoly 1 u = u := by
    rw [Real.logTaylorPoly_succ, Real.logTaylorPoly_zero]; norm_num
  rw [hpoly] at hlog_bound
  norm_num at hlog_bound
  have hid : ((m : ℝ) + 1) ^ 2 * Real.log (1 - 1 / (4 * ((m : ℝ) + 1) ^ 2)) + 1 / 4 =
      ((m : ℝ) + 1) ^ 2 * (Real.log (1 + u) - u) := by
    rw [show 1 - 1 / (4 * ((m : ℝ) + 1) ^ 2) = 1 + u by dsimp only [u]; ring]
    dsimp only [u]
    field_simp [hm_pos.ne']
    ring
  rw [hid, abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc ((m : ℝ) + 1) ^ 2 * |Real.log (1 + u) - u|
      ≤ ((m : ℝ) + 1) ^ 2 * u ^ 2 :=
        mul_le_mul_of_nonneg_left hlog_bound (sq_nonneg _)
    _ = 1 / (16 * ((m : ℝ) + 1) ^ 2) := by
        rw [← sq_abs u, hu_abs, div_pow]; field_simp [hm_pos.ne']; ring
    _ ≤ 1 / ((m : ℝ) + 1) ^ 2 := by gcongr; nlinarith

private lemma summable_log_halfFactor : Summable (fun m : ℕ ↦ Real.log (halfFactor m)) := by
  have h1 : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
      fun m ↦ by push_cast; rfl
  exact h1.of_norm_bounded fun m ↦ (Real.norm_eq_abs _).trans_le (abs_log_halfFactor_le m)

private lemma tendsto_half_sumQ0_add :
    Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (sumQ0 n + (n : ℝ) / 4)) atTop
      (𝓝 (1 / 8 * Real.log 2 - 1 / 16 - 7 * (riemannZeta 3).re / (16 * Real.pi ^ 2))) := by
  have hm : Multipliable halfFactor :=
    Real.multipliable_of_summable_log halfFactor_pos summable_log_halfFactor
  have hS3 : Complex.kurokawaSine 3 (1 / 2 : ℂ) =
      ((Real.exp (1 / 8) * ∏' m : ℕ, halfFactor m : ℝ) : ℂ) := by
    rw [Complex.kurokawaSine_three_eq_tprod]
    have hterm : (fun m : ℕ ↦ Complex.exp ((1 / 2 : ℂ) ^ 2) *
          (1 - (1 / 2 : ℂ) ^ 2 / ((m : ℂ) + 1) ^ 2) ^ ((m + 1) ^ 2)) =
        fun m : ℕ ↦ ((halfFactor m : ℝ) : ℂ) := by
      ext m
      dsimp only [halfFactor]
      have hexp14 : Complex.exp ((1 / 2 : ℂ) ^ 2) = ((Real.exp (1 / 4) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; norm_num
      have hbase : 1 - (1 / 2 : ℂ) ^ 2 / ((m : ℂ) + 1) ^ 2 =
          ((1 - 1 / (4 * ((m : ℝ) + 1) ^ 2) : ℝ) : ℂ) := by
        have hm_ne : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
        push_cast; field_simp [hm_ne]; ring
      rw [hexp14, hbase, ← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_comm]
    have hprodC : (∏' m : ℕ, ((halfFactor m : ℝ) : ℂ)) =
        ((∏' m : ℕ, halfFactor m : ℝ) : ℂ) :=
      (hm.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
    have hexp18 : Complex.exp ((1 / 2 : ℂ) ^ 2 / 2) = ((Real.exp (1 / 8) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; norm_num
    rw [hterm, hprodC, hexp18, ← Complex.ofReal_mul]
  have heq : Real.exp (1 / 8 + ∑' m : ℕ, Real.log (halfFactor m)) =
      (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-7 * (riemannZeta 3).re / (8 * Real.pi ^ 2)) := by
    have hc := congrArg Complex.re (Complex.kurokawaSine_three_half.symm.trans hS3)
    simp only [Complex.ofReal_re] at hc
    rw [← Real.rexp_tsum_eq_tprod halfFactor_pos summable_log_halfFactor, ← Real.exp_add] at hc
    exact hc.symm
  have htsum : ∑' m : ℕ, Real.log (halfFactor m) =
      1 / 4 * Real.log 2 - 1 / 8 - 7 * (riemannZeta 3).re / (8 * Real.pi ^ 2) := by
    have hlog := congrArg Real.log heq
    rw [Real.log_exp, Real.log_mul (Real.rpow_pos_of_pos two_pos _).ne' (Real.exp_pos _).ne',
      Real.log_rpow two_pos, Real.log_exp] at hlog
    have hneg : -7 * (riemannZeta 3).re / (8 * Real.pi ^ 2) =
        -(7 * (riemannZeta 3).re / (8 * Real.pi ^ 2)) := by ring
    linarith
  have hsum_id : ∀ n : ℕ, sumQ0 n + (n : ℝ) / 4 =
      ∑ m ∈ Finset.range n, Real.log (halfFactor m) := by
    intro n
    induction n with
    | zero => simp [sumQ0]
    | succ n ih =>
      rw [sumQ0_succ, Finset.sum_range_succ, log_halfFactor_eq]
      push_cast
      linarith
  have ht := (summable_log_halfFactor.hasSum.tendsto_sum_nat.congr fun n ↦
    (hsum_id n).symm).const_mul (1 / 2 : ℝ)
  rw [htsum, show (1 / 2 : ℝ) * (1 / 4 * Real.log 2 - 1 / 8 -
      7 * (riemannZeta 3).re / (8 * Real.pi ^ 2)) =
    1 / 8 * Real.log 2 - 1 / 16 - 7 * (riemannZeta 3).re / (16 * Real.pi ^ 2) by ring] at ht
  exact ht

/-! ### Asymptotic Helpers for Barnes $G$, Stirling, and $\log(n + 1/2)$ -/

private lemma abs_log_Gamma_sub_one_twelfth_le {w : ℝ} (hw : 0 < w) :
    |Real.log (Real.Gamma w) -
        ((w - 1 / 2) * Real.log w - w + Real.log (2 * Real.pi) / 2 + 1 / (12 * w))| ≤
      1 / (360 * w ^ 3) := by
  have h := Real.abs_log_Gamma_sub_stirling_sum_le hw 1
  have hb2 : (bernoulli 2 : ℝ) = 1 / 6 := by simp [bernoulli_two]
  have hb4 : (bernoulli 4 : ℝ) = -1 / 30 := by
    have hq : bernoulli 4 = -1 / 30 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
    exact_mod_cast hq
  simp only [Finset.sum_range_one, mul_zero, zero_add, Nat.reduceMul, Nat.reduceAdd,
    pow_one, hb2, hb4] at h
  norm_num at h
  rw [show (1 / 6 : ℝ) / (2 * w) = 1 / (12 * w) by ring,
    show (1 / 30 : ℝ) / (12 * w ^ 3) = 1 / (360 * w ^ 3) by ring] at h
  exact h

private lemma tendsto_barnesG_diff :
    Tendsto (fun n : ℕ ↦
        -Real.log (Real.barnesG ((n : ℝ) + 1)) + Real.log (Real.barnesG ((n : ℝ) + 1 / 2)) -
          (-(1 / 2) * (n : ℝ) * Real.log (n : ℝ) + 1 / 2 * (n : ℝ) +
            1 / 8 * Real.log (n : ℝ) - Real.log (2 * Real.pi) / 4))
      atTop (𝓝 0) := by
  have h1 := Real.tendsto_log_barnesG_add_one_sub.comp tendsto_natCast_atTop_atTop
  have h2 := ((Real.isBigO_log_barnesG_add_sub (1 / 2)).trans_tendsto
    tendsto_inv_atTop_zero).comp tendsto_natCast_atTop_atTop
  have hdiff := h2.sub h1
  rw [sub_zero] at hdiff
  refine hdiff.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  ring

private lemma tendsto_const_div_nat {c : ℝ} :
    Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private lemma tendsto_gamma_int_rem :
    Tendsto (fun n : ℕ ↦
        ((n : ℝ) ^ 2 + 2 * (n : ℝ)) *
          (Real.log (Real.Gamma ((n : ℝ) + 1)) -
            (((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ) +
              Real.log (2 * Real.pi) / 2 + 1 / (12 * (n : ℝ)))))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ (1 / 120 : ℝ) / (n : ℝ)) ?_ tendsto_const_div_nat
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), log_Gamma_add_one hn0,
    show Real.log (n : ℝ) + Real.log (Real.Gamma (n : ℝ)) -
        (((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ) +
          Real.log (2 * Real.pi) / 2 + 1 / (12 * (n : ℝ))) =
      Real.log (Real.Gamma (n : ℝ)) -
        (((n : ℝ) - 1 / 2) * Real.log (n : ℝ) - (n : ℝ) +
          Real.log (2 * Real.pi) / 2 + 1 / (12 * (n : ℝ))) by ring]
  calc ((n : ℝ) ^ 2 + 2 * (n : ℝ)) *
        |Real.log (Real.Gamma (n : ℝ)) -
          (((n : ℝ) - 1 / 2) * Real.log (n : ℝ) - (n : ℝ) +
            Real.log (2 * Real.pi) / 2 + 1 / (12 * (n : ℝ)))|
      ≤ (3 * (n : ℝ) ^ 2) * (1 / (360 * (n : ℝ) ^ 3)) :=
        mul_le_mul (by nlinarith) (abs_log_Gamma_sub_one_twelfth_le hn0)
          (abs_nonneg _) (by positivity)
    _ = (1 / 120 : ℝ) / (n : ℝ) := by field_simp [hn0.ne']; ring

private lemma tendsto_gamma_half_rem :
    Tendsto (fun n : ℕ ↦
        -((n : ℝ) ^ 2 + (n : ℝ) - 1 / 2) *
          (Real.log (Real.Gamma ((n : ℝ) + 1 / 2)) -
            ((n : ℝ) * Real.log ((n : ℝ) + 1 / 2) - ((n : ℝ) + 1 / 2) +
              Real.log (2 * Real.pi) / 2 + 1 / (12 * ((n : ℝ) + 1 / 2)))))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ (1 / 180 : ℝ) / (n : ℝ)) ?_ tendsto_const_div_nat
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hw0 : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  have hpoly : |(n : ℝ) ^ 2 + (n : ℝ) - 1 / 2| ≤ 2 * (n : ℝ) ^ 2 := by
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith
  have hrem := abs_log_Gamma_sub_one_twelfth_le hw0
  rw [show (n : ℝ) + 1 / 2 - 1 / 2 = (n : ℝ) by ring] at hrem
  rw [Real.norm_eq_abs, abs_mul, abs_neg]
  calc |(n : ℝ) ^ 2 + (n : ℝ) - 1 / 2| *
        |Real.log (Real.Gamma ((n : ℝ) + 1 / 2)) -
          ((n : ℝ) * Real.log ((n : ℝ) + 1 / 2) - ((n : ℝ) + 1 / 2) +
            Real.log (2 * Real.pi) / 2 + 1 / (12 * ((n : ℝ) + 1 / 2)))|
      ≤ (2 * (n : ℝ) ^ 2) * (1 / (360 * ((n : ℝ) + 1 / 2) ^ 3)) :=
        mul_le_mul hpoly hrem (abs_nonneg _) (by positivity)
    _ ≤ (2 * (n : ℝ) ^ 2) * (1 / (360 * (n : ℝ) ^ 3)) := by
        gcongr; linarith
    _ = (1 / 180 : ℝ) / (n : ℝ) := by field_simp [hn0.ne']; ring

private lemma tendsto_log_half_shift_rem :
    Tendsto (fun n : ℕ ↦
        (-((n : ℝ) ^ 3) - 3 / 2 * (n : ℝ) ^ 2 + (n : ℝ) / 2) *
          (Real.log ((n : ℝ) + 1 / 2) - Real.log (n : ℝ) -
            (1 / (2 * (n : ℝ)) - 1 / (8 * (n : ℝ) ^ 2) + 1 / (24 * (n : ℝ) ^ 3))))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ (3 / 32 : ℝ) / (n : ℝ)) ?_ tendsto_const_div_nat
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set u : ℝ := 1 / (2 * (n : ℝ))
  have hu_pos : 0 < u := by positivity
  have hu_le : |u| ≤ 1 / 2 := by
    rw [abs_of_pos hu_pos]
    dsimp only [u]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hlog_eq : Real.log ((n : ℝ) + 1 / 2) - Real.log (n : ℝ) = Real.log (1 + u) := by
    rw [← Real.log_div (by positivity) hn0.ne',
      show ((n : ℝ) + 1 / 2) / (n : ℝ) = 1 + u by dsimp only [u]; field_simp [hn0.ne']]
  have hpoly : Real.logTaylorPoly 3 u =
      1 / (2 * (n : ℝ)) - 1 / (8 * (n : ℝ) ^ 2) + 1 / (24 * (n : ℝ) ^ 3) := by
    rw [Real.logTaylorPoly_succ, Real.logTaylorPoly_succ, Real.logTaylorPoly_succ,
      Real.logTaylorPoly_zero]
    dsimp only [u]
    norm_num
    field_simp [hn0.ne']
    ring
  have hrem := Real.abs_log_one_add_sub_logTaylorPoly_le 3 hu_le
  rw [hpoly] at hrem
  have hrem' :
      |Real.log (1 + u) -
          (1 / (2 * (n : ℝ)) - 1 / (8 * (n : ℝ) ^ 2) + 1 / (24 * (n : ℝ) ^ 3))| ≤
        |u| ^ 4 / 2 :=
    hrem.trans_eq (by norm_num; ring)
  have hcoeff : |-((n : ℝ) ^ 3) - 3 / 2 * (n : ℝ) ^ 2 + (n : ℝ) / 2| ≤ 3 * (n : ℝ) ^ 3 := by
    have h1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    calc |-((n : ℝ) ^ 3) - 3 / 2 * (n : ℝ) ^ 2 + (n : ℝ) / 2|
        ≤ |-((n : ℝ) ^ 3) - 3 / 2 * (n : ℝ) ^ 2| + |(n : ℝ) / 2| := abs_add_le _ _
      _ ≤ |-((n : ℝ) ^ 3)| + |-(3 / 2 * (n : ℝ) ^ 2)| + |(n : ℝ) / 2| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = (n : ℝ) ^ 3 + 3 / 2 * (n : ℝ) ^ 2 + (n : ℝ) / 2 := by
          rw [abs_neg, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity),
            abs_of_pos (by positivity)]
      _ ≤ 3 * (n : ℝ) ^ 3 := by linarith
  rw [Real.norm_eq_abs, abs_mul, hlog_eq]
  calc |-((n : ℝ) ^ 3) - 3 / 2 * (n : ℝ) ^ 2 + (n : ℝ) / 2| *
        |Real.log (1 + u) -
          (1 / (2 * (n : ℝ)) - 1 / (8 * (n : ℝ) ^ 2) + 1 / (24 * (n : ℝ) ^ 3))|
      ≤ (3 * (n : ℝ) ^ 3) * (|u| ^ 4 / 2) :=
        mul_le_mul hcoeff hrem' (abs_nonneg _) (by positivity)
    _ = (3 / 32 : ℝ) / (n : ℝ) := by
        rw [abs_of_pos hu_pos]
        dsimp only [u]
        rw [div_pow]
        field_simp [hn0.ne']
        ring

private lemma tendsto_rat_rem :
    Tendsto (fun n : ℕ ↦
        1 / (16 * ((n : ℝ) + 1 / 2)) - 1 / (8 * (n : ℝ)) + 1 / (48 * (n : ℝ) ^ 2))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / (16 * ((n : ℝ) + 1 / 2))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
  have h2 : Tendsto (fun n : ℕ ↦ 1 / (8 * (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have h3 : Tendsto (fun n : ℕ ↦ 1 / (48 * (n : ℝ) ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num))
  simpa using (h1.sub h2).add h3

/-! ### Main M\"uller--Schleicher Limit Theorem -/

private lemma mullerSchleicherSeq_pos {n : ℕ} (hn : 1 ≤ n) : 0 < mullerSchleicherSeq n := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [mullerSchleicherSeq_def]
  exact mul_pos
    (mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hn0 _))
      (Real.rpow_pos_of_pos (by positivity) _))
    (Finset.prod_pos fun k _ ↦ zpow_pos (Real.Gamma_pos_of_pos (by positivity)) _)

private lemma log_mullerSchleicherSeq_eq {n : ℕ} (hn : 1 ≤ n) :
    Real.log (mullerSchleicherSeq n) =
      (-Real.log (Real.barnesG ((n : ℝ) + 1)) + Real.log (Real.barnesG ((n : ℝ) + 1 / 2)) -
        (-(1 / 2) * (n : ℝ) * Real.log (n : ℝ) + 1 / 2 * (n : ℝ) +
          1 / 8 * Real.log (n : ℝ) - Real.log (2 * Real.pi) / 4)) +
      ((n : ℝ) ^ 2 + 2 * (n : ℝ)) *
        (Real.log (Real.Gamma ((n : ℝ) + 1)) -
          (((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ) +
            Real.log (2 * Real.pi) / 2 + 1 / (12 * (n : ℝ)))) +
      (-((n : ℝ) ^ 2 + (n : ℝ) - 1 / 2) *
        (Real.log (Real.Gamma ((n : ℝ) + 1 / 2)) -
          ((n : ℝ) * Real.log ((n : ℝ) + 1 / 2) - ((n : ℝ) + 1 / 2) +
            Real.log (2 * Real.pi) / 2 + 1 / (12 * ((n : ℝ) + 1 / 2))))) +
      (-((n : ℝ) ^ 3) - 3 / 2 * (n : ℝ) ^ 2 + (n : ℝ) / 2) *
        (Real.log ((n : ℝ) + 1 / 2) - Real.log (n : ℝ) -
          (1 / (2 * (n : ℝ)) - 1 / (8 * (n : ℝ) ^ 2) + 1 / (24 * (n : ℝ) ^ 3))) +
      (1 / (16 * ((n : ℝ) + 1 / 2)) - 1 / (8 * (n : ℝ)) + 1 / (48 * (n : ℝ) ^ 2)) +
      (1 / 2 : ℝ) * (sumQ0 n + (n : ℝ) / 4) +
      (7 / 48 - Real.log 2 / 24 + 3 / 2 * Real.glaisherKinkelinLog) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hhalf : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  have hpi2 : (0 : ℝ) < 2 * Real.pi := by positivity
  have hprod_pos : 0 < ∏ k ∈ Finset.Icc 1 (2 * n),
      Real.Gamma (1 + (k : ℝ) / 2) ^ ((k : ℤ) * (-1 : ℤ) ^ k) :=
    Finset.prod_pos fun k _ ↦ zpow_pos (Real.Gamma_pos_of_pos (by positivity)) _
  have hlog_prod :
      Real.log (∏ k ∈ Finset.Icc 1 (2 * n),
          Real.Gamma (1 + (k : ℝ) / 2) ^ ((k : ℤ) * (-1 : ℤ) ^ k)) = logM n := by
    rw [Real.log_prod fun k _ ↦
      (zpow_pos (Real.Gamma_pos_of_pos (by positivity)) _).ne']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.log_zpow]
    push_cast
    ring
  rw [mullerSchleicherSeq_def,
    Real.log_mul (mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hn0 _))
      (Real.rpow_pos_of_pos hpi2 _)).ne' hprod_pos.ne',
    Real.log_mul (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hn0 _)).ne'
      (Real.rpow_pos_of_pos hpi2 _).ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hn0 _).ne',
    Real.log_exp, Real.log_rpow hn0, Real.log_rpow hpi2, hlog_prod]
  have hlogM := eq_add_of_sub_eq (logM_sub_half_sumQ0 n)
  rw [hlogM]
  dsimp only [msSimp]
  have hG12 : Real.log (Real.Gamma (1 / 2)) = Real.log Real.pi / 2 := by
    rw [Real.Gamma_one_half_eq, Real.log_sqrt Real.pi_pos.le]
  rw [Real.log_barnesG_three_halves, hG12]
  field_simp [hn0.ne', hhalf.ne']
  ring

/-- The M\"uller--Schleicher limit identity from Section 7:
$$\lim_{n \to \infty} e^{n(4n+1)/4} n^{-1/8 - n(n+1)} (2\pi)^{-n/2}
\prod_{k=1}^{2n} \Gamma(1 + k/2)^{k(-1)^k}
= (2e)^{1/12} A^{3/2} \exp\left(-\frac{7\zeta(3)}{16\pi^2}\right).$$ -/
theorem mullerSchleicher_limit :
    Tendsto mullerSchleicherSeq atTop
      (𝓝 ((2 * Real.exp 1) ^ (1 / 12 : ℝ) * Real.glaisherKinkelinConstant ^ (3 / 2 : ℝ) *
        Real.exp (-7 * (riemannZeta 3).re / (16 * Real.pi ^ 2)))) := by
  let L : ℝ := 1 / 12 * Real.log 2 + 1 / 12 + 3 / 2 * Real.glaisherKinkelinLog -
    7 * (riemannZeta 3).re / (16 * Real.pi ^ 2)
  have hlog_tend : Tendsto (fun n : ℕ ↦ Real.log (mullerSchleicherSeq n)) atTop (𝓝 L) := by
    have hsum := (((((tendsto_barnesG_diff.add tendsto_gamma_int_rem).add
      tendsto_gamma_half_rem).add tendsto_log_half_shift_rem).add tendsto_rat_rem).add
      tendsto_half_sumQ0_add).add
      (tendsto_const_nhds (x := 7 / 48 - Real.log 2 / 24 + 3 / 2 * Real.glaisherKinkelinLog))
    have hlim_eq : 0 + 0 + 0 + 0 + 0 +
        (1 / 8 * Real.log 2 - 1 / 16 - 7 * (riemannZeta 3).re / (16 * Real.pi ^ 2)) +
        (7 / 48 - Real.log 2 / 24 + 3 / 2 * Real.glaisherKinkelinLog) = L := by
      dsimp only [L]; ring
    rw [hlim_eq] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (log_mullerSchleicherSeq_eq hn).symm
  have hexp_L :
      Real.exp L = (2 * Real.exp 1) ^ (1 / 12 : ℝ) * Real.glaisherKinkelinConstant ^ (3 / 2 : ℝ) *
        Real.exp (-7 * (riemannZeta 3).re / (16 * Real.pi ^ 2)) := by
    have hA_pos : 0 < Real.glaisherKinkelinConstant := by
      rw [Real.glaisherKinkelinConstant_def]; exact Real.exp_pos _
    rw [Real.mul_rpow zero_le_two (Real.exp_pos 1).le,
      Real.rpow_def_of_pos two_pos, ← Real.exp_mul,
      Real.rpow_def_of_pos hA_pos, ← Real.glaisherKinkelinLog_eq_log_glaisherKinkelinConstant,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp only [L]
    ring
  rw [← hexp_L]
  refine (Real.continuous_exp.tendsto L |>.comp hlog_tend).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact Real.exp_log (mullerSchleicherSeq_pos hn)

/-- The $\zeta'(-1)$-form of the M\"uller--Schleicher limit identity (Section 7):
$$\lim_{n \to \infty} e^{n(4n+1)/4} n^{-1/8 - n(n+1)} (2\pi)^{-n/2}
\prod_{k=1}^{2n} \Gamma(1 + k/2)^{k(-1)^k}
= 2^{1/12} \exp\left(\frac{5}{24} - \frac{3}{2}\zeta'(-1) - \frac{7\zeta(3)}{16\pi^2}\right).$$ -/
theorem mullerSchleicher_limit_zetaPrime :
    Tendsto mullerSchleicherSeq atTop
      (𝓝 ((2 : ℝ) ^ (1 / 12 : ℝ) *
        Real.exp (5 / 24 - 3 / 2 * (deriv riemannZeta (-1 : ℂ)).re -
          7 * (riemannZeta 3).re / (16 * Real.pi ^ 2)))) := by
  simpa only [mullerSchleicher_rhs_eq] using mullerSchleicher_limit

/-- The $\zeta'(-2)$-form of the M\"uller--Schleicher limit identity, substituting
$7\zeta(3) / (4\pi^2) = -7\zeta'(-2)$. -/
theorem mullerSchleicher_limit_zetaDerivNegTwo :
    Tendsto mullerSchleicherSeq atTop
      (𝓝 ((2 * Real.exp 1) ^ (1 / 12 : ℝ) * Real.glaisherKinkelinConstant ^ (3 / 2 : ℝ) *
        Real.exp (7 * (deriv riemannZeta (-2 : ℂ)).re / 4))) := by
  have harg : -7 * (riemannZeta 3).re / (16 * Real.pi ^ 2) =
      7 * (deriv riemannZeta (-2 : ℂ)).re / 4 := by
    have h7 := seven_mul_zeta_three_div_eq
    linarith [show -7 * (riemannZeta 3).re / (16 * Real.pi ^ 2) =
        -(7 * (riemannZeta 3).re / (4 * Real.pi ^ 2)) / 4 by ring]
  simpa only [harg] using mullerSchleicher_limit

end Papers.arxiv_2205_09492
