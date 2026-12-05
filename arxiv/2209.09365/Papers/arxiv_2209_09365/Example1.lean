module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renat Gontsov, Irina Goryuchkina, Alberto
   Lastra, "Small divisors in the problem of the convergence of generalized power series
   solutions of $q$-difference equations", arXiv:2209.09365, https://arxiv.org/abs/2209.09365.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2209_09365.Defs
public import Papers.arxiv_2209_09365.Majorant
public import Papers.arxiv_2209_09365.LiftGFPS
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Real.Irrational

/-!
# Example 1: Divergence When $L(0) = 0$

This module formalizes Example 1 of R. Gontsov, I. Goryuchkina, and A. Lastra,
*Small divisors in the problem of the convergence of generalized power series solutions of
$q$-difference equations* (`arXiv:2209.09365`, Section 3):

- $\sigma^2 y - q^{\mathrm{i}}\sigma y + q^{2\mathrm{i}} z(1 + y^2) = 0$ with
  $q = \exp(-\frac{\sqrt{2}}{2}\pi(1 - \mathrm{i}))$ satisfies the Diophantine condition at
  $a = q^{\mathrm{i}}$ of $L(\xi) = \xi(\xi - q^{\mathrm{i}})$, while $L(0) = 0$.
- Its unique formal solution $\varphi(z)$ (with fixed $c_{0,0} > 0$) has zero radius of
  convergence on every open sector.
- Also records the counterexample at $c_{0,0} = 1/2, m = 1$ to the paper's base inequality
  $c_{1,0} \ge e^{\sqrt{2}\pi} c_{0,0}$ (line 721) and the sharp repaired growth bounds.

All results in this module are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2209_09365

open Complex Polynomial MvPolynomial

public section
/-! ### Part 1: Example 1 -/

/-- The base parameter $q = \exp(-\frac{\sqrt{2}}{2}\pi(1 - \mathrm{i}))$ of Example 1. -/
noncomputable def ex1Q : ℂ := Complex.exp (-(Real.sqrt 2 / 2 : ℂ) * Real.pi * (1 - I))
theorem ex1Q_def : ex1Q = Complex.exp (-(Real.sqrt 2 / 2 : ℂ) * Real.pi * (1 - I)) := by rfl

/-- The equation $\sigma^2 y - q^{\mathrm{i}}\sigma y + q^{2\mathrm{i}} z(1 + y^2) = 0$. -/
noncomputable def ex1F : MvPolynomial (Option (Fin 3)) ℂ :=
  MvPolynomial.X (some 2) - MvPolynomial.C (qPow ex1Q I) * MvPolynomial.X (some 1) +
    MvPolynomial.C (qPow ex1Q (2 * I)) * MvPolynomial.X none * (1 + MvPolynomial.X (some 0) ^ 2)
theorem ex1F_def :
    ex1F = MvPolynomial.X (some 2) - MvPolynomial.C (qPow ex1Q I) * MvPolynomial.X (some 1) +
      MvPolynomial.C (qPow ex1Q (2 * I)) * MvPolynomial.X none *
        (1 + MvPolynomial.X (some 0) ^ 2) := by rfl

/-- The linearized polynomial $L(\xi) = \xi(\xi - q^{\mathrm{i}})$ of Example 1. -/
noncomputable def ex1L : Polynomial ℂ :=
  Polynomial.X * (Polynomial.X - Polynomial.C (qPow ex1Q I))
theorem ex1L_def : ex1L = Polynomial.X * (Polynomial.X - Polynomial.C (qPow ex1Q I)) := by rfl

/-- The exponent tuple $(\alpha_1, \alpha_2) = (1 + \mathrm{i}, 1 - \mathrm{i})$ of Example 1. -/
def ex1Alpha : Fin 2 → ℂ := ![1 + I, 1 - I]
theorem ex1Alpha_def : ex1Alpha = ![1 + I, 1 - I] := by rfl
@[simp] theorem ex1Alpha_zero : ex1Alpha 0 = 1 + I := by rw [ex1Alpha_def]; rfl
@[simp] theorem ex1Alpha_one : ex1Alpha 1 = 1 - I := by rw [ex1Alpha_def]; rfl

/-- The reduced right-hand side polynomial $-z_2 - z_1(c_{0,0} + u_0)^2$ of Example 1. -/
noncomputable def ex1ReducedPoly (c00 : ℂ) : MvPolynomial (Sum (Fin 2) (Fin 3)) ℂ :=
  -MvPolynomial.X (Sum.inl 1) -
    MvPolynomial.X (Sum.inl 0) * (MvPolynomial.C c00 + MvPolynomial.X (Sum.inr 0)) ^ 2
theorem ex1ReducedPoly_def (c00 : ℂ) :
    ex1ReducedPoly c00 = -MvPolynomial.X (Sum.inl 1) -
      MvPolynomial.X (Sum.inl 0) * (MvPolynomial.C c00 + MvPolynomial.X (Sum.inr 0)) ^ 2 := by rfl

private lemma logBranch_exp_of_im_mem_Ico {w : ℂ} (h0 : 0 ≤ w.im) (h2 : w.im < 2 * Real.pi) :
    logBranch (Complex.exp w) = w := by
  have harg : argNonneg (Complex.exp w) = w.im := by
    rw [argNonneg_def]; by_cases hpi : w.im ≤ Real.pi
    · rw [show (Complex.exp w).arg = w.im by
        rw [Complex.arg_exp, toIocMod_eq_self]; exact ⟨by linarith [Real.pi_pos], by linarith⟩,
        ite_eq_left_iff.mpr fun h => (h h0).elim]
    · push Not at hpi
      rw [show (Complex.exp w).arg = w.im - 2 * Real.pi by
        rw [Complex.arg_exp, ← toIocMod_sub Real.two_pi_pos (-Real.pi) w.im, toIocMod_eq_self]
        exact ⟨by linarith, by linarith⟩, ite_eq_right_iff.mpr fun h => by linarith]; ring
  rw [logBranch_def, Complex.norm_exp, Real.log_exp, harg, Complex.re_add_im]

/-- The fixed logarithm branch of `ex1Q`. -/
theorem ex1_logBranch : logBranch ex1Q = -(Real.sqrt 2 / 2 : ℂ) * Real.pi * (1 - I) := by
  rw [ex1Q_def]
  have him : (-(Real.sqrt 2 / 2 : ℂ) * Real.pi * (1 - I)).im = Real.sqrt 2 / 2 * Real.pi := by
    simp [Complex.mul_im, Complex.mul_re]
  have hsq : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact logBranch_exp_of_im_mem_Ico (by rw [him]; positivity) (by rw [him]; nlinarith [Real.pi_pos])

/-- Evaluation of $q_1 = q^{1 + \mathrm{i}} = e^{-\sqrt{2}\pi}$ and $|q_1| < 1$. -/
theorem ex1_q1 :
    qPow ex1Q (1 + I) = Complex.exp (-(Real.sqrt 2 * Real.pi)) ∧ ‖qPow ex1Q (1 + I)‖ < 1 := by
  have heq : qPow ex1Q (1 + I) = Complex.exp (-(Real.sqrt 2 * Real.pi)) := by
    rw [qPow_def, ex1_logBranch]; congr 1
    linear_combination (Real.sqrt 2 / 2 : ℂ) * Real.pi * Complex.I_mul_I
  refine ⟨heq, ?_⟩
  rw [heq, Complex.norm_exp,
    show (-(Real.sqrt 2 * Real.pi : ℂ)).re = -(Real.sqrt 2 * Real.pi) by simp [Complex.mul_re],
    Real.exp_lt_one_iff]; nlinarith [Real.sqrt_pos.mpr zero_lt_two, Real.pi_pos]

/-- Evaluation of $q_2 = q^{1 - \mathrm{i}} = e^{\sqrt{2}\pi\mathrm{i}}$ and $|q_2| = 1$. -/
theorem ex1_q2 :
    qPow ex1Q (1 - I) = Complex.exp (Real.sqrt 2 * Real.pi * I) ∧ ‖qPow ex1Q (1 - I)‖ = 1 := by
  have heq : qPow ex1Q (1 - I) = Complex.exp (Real.sqrt 2 * Real.pi * I) := by
    rw [qPow_def, ex1_logBranch]; congr 1
    linear_combination -(Real.sqrt 2 / 2 : ℂ) * Real.pi * Complex.I_mul_I
  exact ⟨heq, by
    rw [heq, show (Real.sqrt 2 : ℂ) * Real.pi * I = ((Real.sqrt 2 * Real.pi : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]⟩

/-- $L(0) = 0$ for Example 1. -/
theorem ex1L_eval_zero : ex1L.eval 0 = 0 := by simp [ex1L_def]

/-- $\deg L = 2$ for Example 1. -/
theorem ex1L_natDegree : ex1L.natDegree = 2 := by
  rw [ex1L_def, Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _),
    Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]

/-- The unique nonzero root of `ex1L` is $q^{\mathrm{i}}$. -/
theorem ex1L_nonzero_root (a : ℂ) (ha : ex1L.eval a = 0) (hne : a ≠ 0) : a = qPow ex1Q I := by
  simp only [ex1L_def, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_C, mul_eq_zero] at ha; exact sub_eq_zero.mp (ha.resolve_left hne)

/-- The Diophantine condition holds for Example 1 at $a = q^{\mathrm{i}}$ with $\nu = 1$. -/
theorem ex1_diophantine :
    ∃ c > 0, ∃ ν > 0, DiophantineCond ex1Q I ex1Alpha (qPow ex1Q I) c ν := by
  refine ⟨1, zero_lt_one, 1, zero_lt_one, diophantineCond_of_exp_eq (qPow_ne_zero ex1Q I)
    (qPow_def ex1Q I).symm zero_lt_one zero_lt_one fun m hm k => ?_⟩
  have hdeg_pos : 0 < multiDeg m := multiDeg_pos_iff.mpr hm
  set z : ℂ := ⟨-((m 0 : ℝ) * Real.sqrt 2 * Real.pi),
    Real.pi * ((m 1 : ℝ) * Real.sqrt 2 - 2 * (k : ℝ))⟩
  rw [show (I + multiDot m ex1Alpha) * logBranch ex1Q - I * logBranch ex1Q -
        2 * Real.pi * (k : ℂ) * I = z by
      rw [multiDot_eq_sum, Fin.sum_univ_two, ex1Alpha_zero, ex1Alpha_one, ex1_logBranch]
      apply Complex.ext <;> simp [z, Complex.mul_re, Complex.mul_im] <;> ring,
    one_mul, Real.rpow_neg (by positivity), Real.rpow_one]
  have hsq1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hsq2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  by_cases hm0 : m 0 ≠ 0
  · have hm0_ge : (1 : ℝ) ≤ (m 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
    have hinv_le : ((multiDeg m : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hdeg_pos)
    have habs : (m 0 : ℝ) * Real.sqrt 2 * Real.pi ≤ ‖z‖ := by
      simpa [z, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (m 0 : ℝ) * Real.sqrt 2 * Real.pi)]
        using Complex.abs_re_le_norm z
    have hsq_pi : (3 : ℝ) < Real.sqrt 2 * Real.pi := by nlinarith
    have hprod_gt : (1 : ℝ) < (m 0 : ℝ) * (Real.sqrt 2 * Real.pi) := by nlinarith
    rw [mul_assoc] at habs; linarith
  · push Not at hm0
    have hm1_ne : m 1 ≠ 0 := fun h1 => hm (by ext i; fin_cases i <;> assumption)
    have hm1_pos : (0 : ℝ) < (m 1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm1_ne
    have hm1_ge1 : (1 : ℝ) ≤ (m 1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm1_ne
    rw [show multiDeg m = m 1 by rw [multiDeg_eq_sum, Fin.sum_univ_two, hm0, zero_add]]
    have habs : Real.pi * |(m 1 : ℝ) * Real.sqrt 2 - 2 * (k : ℝ)| ≤ ‖z‖ := by
      simpa [z, abs_mul, abs_of_pos Real.pi_pos] using Complex.abs_im_le_norm z
    by_cases hfar : 1 ≤ |(m 1 : ℝ) * Real.sqrt 2 - 2 * (k : ℝ)|
    · nlinarith [inv_le_one_of_one_le₀ hm1_ge1]
    · push Not at hfar
      have hplus : |(m 1 : ℝ) * Real.sqrt 2 + 2 * (k : ℝ)| < 4 * (m 1 : ℝ) := by
        have htri : |(m 1 : ℝ) * Real.sqrt 2 + 2 * (k : ℝ)| ≤
            |2 * ((m 1 : ℝ) * Real.sqrt 2)| + |(m 1 : ℝ) * Real.sqrt 2 - 2 * (k : ℝ)| := by
          rw [show (m 1 : ℝ) * Real.sqrt 2 + 2 * (k : ℝ) =
            2 * ((m 1 : ℝ) * Real.sqrt 2) - ((m 1 : ℝ) * Real.sqrt 2 - 2 * (k : ℝ)) by ring]
          exact abs_sub _ _
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((m 1 : ℝ) * Real.sqrt 2))] at htri
        nlinarith
      have hq_ne : ((m 1 : ℤ) ^ 2 - 2 * k ^ 2 : ℤ) ≠ 0 := fun hzero => by
        have hr : ((m 1 : ℝ) ^ 2 - 2 * (k : ℝ) ^ 2) = 0 := by exact_mod_cast hzero
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show ((m 1 : ℝ) * Real.sqrt 2) ^ 2 = (2 * (k : ℝ)) ^ 2
            by nlinarith [mul_pow (m 1 : ℝ) (Real.sqrt 2) 2, Real.sq_sqrt zero_le_two]) with h | h
        · exact irrational_sqrt_two ⟨(2 * k : ℚ) / m 1, by
            push_cast; rw [div_eq_iff hm1_pos.ne']; linarith⟩
        · exact irrational_sqrt_two ⟨(-(2 * k) : ℚ) / m 1, by
            push_cast; rw [div_eq_iff hm1_pos.ne']; linarith⟩
      have hprod_ge2 : (2 : ℝ) ≤ |(m 1 : ℝ) * Real.sqrt 2 - 2 * (k : ℝ)| *
          |(m 1 : ℝ) * Real.sqrt 2 + 2 * (k : ℝ)| := by
        rw [← abs_mul, show ((m 1 : ℝ) * Real.sqrt 2 - 2 * (k : ℝ)) *
            ((m 1 : ℝ) * Real.sqrt 2 + 2 * (k : ℝ)) =
            ((2 * ((m 1 : ℤ) ^ 2 - 2 * k ^ 2) : ℤ) : ℝ) by
          push_cast; nlinarith [Real.sq_sqrt zero_le_two]]
        have hq1 : (1 : ℤ) ≤ |(m 1 : ℤ) ^ 2 - 2 * k ^ 2| := Int.one_le_abs hq_ne
        exact_mod_cast (show (2 : ℤ) ≤ |2 * ((m 1 : ℤ) ^ 2 - 2 * k ^ 2)| by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]; omega)
      have hlb2 : 1 / (2 * (m 1 : ℝ)) < |(m 1 : ℝ) * Real.sqrt 2 - 2 * (k : ℝ)| := by
        rw [div_lt_iff₀ (by positivity)]
        have hne0 : |(m 1 : ℝ) * Real.sqrt 2 - 2 * (k : ℝ)| ≠ 0 := fun h0 => by
          rw [h0, zero_mul] at hprod_ge2; linarith
        nlinarith [lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne0)]
      have hgoal : ((m 1 : ℝ))⁻¹ < Real.pi * (1 / (2 * (m 1 : ℝ))) := by
        rw [inv_eq_one_div, mul_one_div, div_lt_div_iff₀ hm1_pos (by positivity)]; nlinarith
      nlinarith

/-- Non-resonance of the reduced linear operator $L_u(\xi) = \xi(\xi - 1)$ for Example 1. -/
theorem ex1_reduced_nonres :
    ∀ m : Fin 2 →₀ ℕ, m ≠ 0 →
      (Polynomial.X * (Polynomial.X - 1) : Polynomial ℂ).eval (qProd ex1Q ex1Alpha m) ≠ 0 := by
  obtain ⟨c, hc, ν, _, hD⟩ := ex1_diophantine; rw [diophantineCond_iff] at hD; intro m hm h0
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one,
    mul_eq_zero] at h0
  have h1 : qProd ex1Q ex1Alpha m = 1 := sub_eq_zero.mp (h0.resolve_left (qProd_ne_zero _ _ _))
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (by rwa [qProd_eq_qPow, qPow_def] at h1)
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp (show Complex.exp
      (I * logBranch ex1Q - logBranch (qPow ex1Q I)) = 1 by
    rw [Complex.exp_sub, ← qPow_def, exp_logBranch (qPow_ne_zero ex1Q I),
      div_self (qPow_ne_zero ex1Q I)])
  have hbd := hD.2.2 m hm (k + j)
  rw [show (I + multiDot m ex1Alpha) * logBranch ex1Q - logBranch (qPow ex1Q I) -
      2 * Real.pi * ((k + j : ℤ) : ℂ) * I = 0 by push_cast; linear_combination hk + hj,
    norm_zero] at hbd
  linarith [mul_pos hc (Real.rpow_pos_of_pos
    (show (0 : ℝ) < (multiDeg m : ℝ) by exact_mod_cast multiDeg_pos_iff.mpr hm) (-ν))]

/-- Admissibility of `ex1ReducedPoly c00`. -/
theorem ex1ReducedPoly_admissible (c00 : ℂ) : IsAdmissibleReducedPoly (ex1ReducedPoly c00) := by
  rw [isAdmissibleReducedPoly_iff]; intro d hd; left; intro hz0
  have hz : ∀ i : Fin 2, d (Sum.inl i) = 0 := fun i => by
    simpa using congr_arg (fun f : Fin 2 →₀ ℕ => f i) hz0
  refine (MvPolynomial.mem_support_iff.mp hd) ?_
  change (MvPolynomial.lcoeff ℂ d) (ex1ReducedPoly c00) = 0
  rw [ex1ReducedPoly_def, map_sub, map_neg, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply,
    MvPolynomial.coeff_X, MvPolynomial.coeff_X_mul']
  have h1 : Finsupp.single (Sum.inl (1 : Fin 2) : Sum (Fin 2) (Fin 3)) 1 ≠ d := fun h => by
    have := congr_arg (fun f : Sum (Fin 2) (Fin 3) →₀ ℕ => f (Sum.inl 1)) h; simp [hz 1] at this
  simp [h1, hz 0]

/-- The unique reduced multivariate power series solution $\tilde{\psi}$ of Example 1. -/
noncomputable def ex1ReducedSol (c00 : ℂ) : MvPowerSeries (Fin 2) ℂ :=
  (exists_unique_reducedSolution (Polynomial.X * (Polynomial.X - 1)) ex1Q 0 ex1Alpha
    (ex1ReducedPoly c00) (ex1ReducedPoly_admissible c00)
    (fun m hm => by simpa using ex1_reduced_nonres m hm)).choose

/-- `ex1ReducedSol c00` solves the reduced equation of Example 1. -/
theorem ex1ReducedSol_spec (c00 : ℂ) :
    IsReducedSolution (Polynomial.X * (Polynomial.X - 1)) ex1Q 0 ex1Alpha
      (ex1ReducedPoly c00) (ex1ReducedSol c00) :=
  (exists_unique_reducedSolution (Polynomial.X * (Polynomial.X - 1)) ex1Q 0 ex1Alpha
    (ex1ReducedPoly c00) (ex1ReducedPoly_admissible c00)
    (fun m hm => by simpa using ex1_reduced_nonres m hm)).choose_spec.1

/-- The coefficients $c_{m,0}$ of the subseries $\psi_+$ in Example 1. -/
noncomputable def ex1Coeff (c00 : ℂ) (m : ℕ) : ℂ :=
  MvPowerSeries.coeff (Finsupp.single 0 m) (ex1ReducedSol c00)
theorem ex1Coeff_def (c00 : ℂ) (m : ℕ) :
    ex1Coeff c00 m = MvPowerSeries.coeff (Finsupp.single 0 m) (ex1ReducedSol c00) := by rfl

private lemma ex1_multiDot_re (m : Fin 2 →₀ ℕ) : (multiDot m ex1Alpha).re = (multiDeg m : ℝ) := by
  rw [multiDot_eq_sum, multiDeg_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]; simp [Complex.mul_re]

private lemma ex1_multiDot_injective : Function.Injective (fun m : Fin 2 →₀ ℕ =>
    multiDot m ex1Alpha) := by
  intro m₁ m₂ h; dsimp only at h
  have hre := congr_arg Complex.re h; have him := congr_arg Complex.im h
  rw [ex1_multiDot_re, ex1_multiDot_re, multiDeg_eq_sum, multiDeg_eq_sum,
    Fin.sum_univ_two, Fin.sum_univ_two] at hre
  rw [multiDot_eq_sum, multiDot_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two] at him
  simp only [ex1Alpha_zero, ex1Alpha_one, Complex.add_im, Complex.mul_im, Complex.natCast_re,
    Complex.natCast_im, Complex.add_re, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.sub_re, Complex.sub_im, add_zero, zero_add, mul_one, sub_zero] at him
  push_cast at hre
  have hm0 : (m₁ 0 : ℝ) = m₂ 0 := by linarith
  have hm1 : (m₁ 1 : ℝ) = m₂ 1 := by linarith
  ext i; fin_cases i
  · exact_mod_cast hm0
  · exact_mod_cast hm1

private noncomputable def ex1Embed (f : MvPowerSeries (Fin 2) ℂ) : HahnSeries ExpKey ℂ :=
  mkGFPS
    (fun z => by
      classical exact if h : ∃ m : Fin 2 →₀ ℕ, multiDot m ex1Alpha = z
        then MvPowerSeries.coeff h.choose f else 0)
    (fun M => by
      classical
      let B : ℕ := Nat.floor (max M 0) + 1
      refine ((Finset.range B ×ˢ Finset.range B).image fun p =>
        toExpKey (multiDot (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) ex1Alpha)).finite_toSet
          |>.subset fun e he => ?_
      obtain ⟨m, hm⟩ : ∃ m : Fin 2 →₀ ℕ, multiDot m ex1Alpha = ofExpKey e := by
        by_contra h; exact he.1 (by simp [h])
      have hdeg_lt : multiDeg m < B := Nat.lt_succ_of_le (Nat.le_floor
        ((show (multiDeg m : ℝ) ≤ M by
          have := ex1_multiDot_re m; rw [hm, ofExpKey_re] at this; linarith [he.2]).trans
          (le_max_left _ _)))
      rw [multiDeg_eq_sum, Fin.sum_univ_two] at hdeg_lt
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(m 0, m 1),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
        by rw [show Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) = m by
          ext i; fin_cases i <;> simp, hm, toExpKey_ofExpKey]⟩))

private lemma ex1Embed_coeff_of_eq (f : MvPowerSeries (Fin 2) ℂ) (m : Fin 2 →₀ ℕ) :
    (ex1Embed f).coeff (toExpKey (multiDot m ex1Alpha)) = MvPowerSeries.coeff m f := by
  rw [ex1Embed, mkGFPS_coeff, ofExpKey_toExpKey]; split_ifs with h
  · rw [ex1_multiDot_injective h.choose_spec]
  · exact (h ⟨m, rfl⟩).elim

private lemma ex1Embed_coeff_of_not_mem (f : MvPowerSeries (Fin 2) ℂ) {e : ExpKey}
    (he : ¬ ∃ m : Fin 2 →₀ ℕ, multiDot m ex1Alpha = ofExpKey e) :
    (ex1Embed f).coeff e = 0 := by rw [ex1Embed, mkGFPS_coeff]; simp [he]

private lemma ex1Embed_add (f g : MvPowerSeries (Fin 2) ℂ) :
    ex1Embed (f + g) = ex1Embed f + ex1Embed g := by
  ext e; rw [HahnSeries.coeff_add]
  by_cases h : ∃ m : Fin 2 →₀ ℕ, multiDot m ex1Alpha = ofExpKey e
  · obtain ⟨m, hm⟩ := h; rw [show e = toExpKey (multiDot m ex1Alpha) by rw [hm, toExpKey_ofExpKey],
      ex1Embed_coeff_of_eq, ex1Embed_coeff_of_eq, ex1Embed_coeff_of_eq, map_add]
  · simp [ex1Embed_coeff_of_not_mem _ h]

private lemma ex1Embed_neg (f : MvPowerSeries (Fin 2) ℂ) : ex1Embed (-f) = -ex1Embed f := by
  ext e; rw [HahnSeries.coeff_neg]
  by_cases h : ∃ m : Fin 2 →₀ ℕ, multiDot m ex1Alpha = ofExpKey e
  · obtain ⟨m, hm⟩ := h; rw [show e = toExpKey (multiDot m ex1Alpha) by rw [hm, toExpKey_ofExpKey],
      ex1Embed_coeff_of_eq, ex1Embed_coeff_of_eq, map_neg]
  · simp [ex1Embed_coeff_of_not_mem _ h]

private lemma ex1Embed_monomial (m₀ : Fin 2 →₀ ℕ) (a : ℂ) :
    ex1Embed (MvPowerSeries.monomial m₀ a) =
      HahnSeries.single (toExpKey (multiDot m₀ ex1Alpha)) a := by
  ext e; rw [HahnSeries.coeff_single]; split_ifs with he
  · subst he; rw [ex1Embed_coeff_of_eq, MvPowerSeries.coeff_monomial_same]
  · by_cases h : ∃ m : Fin 2 →₀ ℕ, multiDot m ex1Alpha = ofExpKey e
    · obtain ⟨m, hm⟩ := h
      rw [show e = toExpKey (multiDot m ex1Alpha) by rw [hm, toExpKey_ofExpKey],
        ex1Embed_coeff_of_eq,
        MvPowerSeries.coeff_monomial_ne fun h0 => he (by rw [← toExpKey_ofExpKey e, ← hm, h0])]
    · exact ex1Embed_coeff_of_not_mem _ h

private lemma ex1Embed_C (a : ℂ) : ex1Embed (MvPowerSeries.C a) = HahnSeries.C a := by
  rw [show (MvPowerSeries.C a : MvPowerSeries (Fin 2) ℂ) = MvPowerSeries.monomial 0 a from rfl,
    ex1Embed_monomial, multiDot_zero, toExpKey_zero, HahnSeries.C_apply]

private lemma ex1Embed_X (i : Fin 2) : ex1Embed (MvPowerSeries.X i) = zPow (ex1Alpha i) := by
  rw [show (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℂ) =
      MvPowerSeries.monomial (Finsupp.single i 1) 1 from rfl,
    ex1Embed_monomial, multiDot_single, Nat.cast_one, one_mul, zPow_def]

private lemma ex1Embed_mul (f g : MvPowerSeries (Fin 2) ℂ) :
    ex1Embed (f * g) = ex1Embed f * ex1Embed g := by
  classical
  have hmem : ∀ (u : MvPowerSeries (Fin 2) ℂ) (q : ExpKey),
      q ∈ (ex1Embed u).support → ∃ m : Fin 2 →₀ ℕ, multiDot m ex1Alpha = ofExpKey q :=
    fun u q hq => by
      rw [HahnSeries.mem_support] at hq
      by_contra hc; exact hq (ex1Embed_coeff_of_not_mem u hc)
  ext e; rw [HahnSeries.coeff_mul]
  by_cases h : ∃ m : Fin 2 →₀ ℕ, multiDot m ex1Alpha = ofExpKey e
  · obtain ⟨m, hm⟩ := h
    rw [show e = toExpKey (multiDot m ex1Alpha) by rw [hm, toExpKey_ofExpKey],
      ex1Embed_coeff_of_eq, MvPowerSeries.coeff_mul,
      ← Finset.sum_filter_of_ne (p := fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) =>
        MvPowerSeries.coeff p.1 f ≠ 0 ∧ MvPowerSeries.coeff p.2 g ≠ 0)
        fun p _ hp => ⟨left_ne_zero_of_mul hp, right_ne_zero_of_mul hp⟩]
    refine Finset.sum_bij (fun p _ =>
        (toExpKey (multiDot p.1 ex1Alpha), toExpKey (multiDot p.2 ex1Alpha)))
      ?_ ?_ ?_ (fun p _ => by rw [ex1Embed_coeff_of_eq, ex1Embed_coeff_of_eq])
    · intro p hp; rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      exact Finset.mem_antidiagonal.mpr
        ⟨by simpa [HahnSeries.mem_support, ex1Embed_coeff_of_eq] using hp.2.1,
         by simpa [HahnSeries.mem_support, ex1Embed_coeff_of_eq] using hp.2.2,
         by rw [← toExpKey_add, ← multiDot_add, hp.1]⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (ex1_multiDot_injective (toExpKey_injective (congr_arg Prod.fst heq)))
        (ex1_multiDot_injective (toExpKey_injective (congr_arg Prod.snd heq)))
    · intro q hq; rw [Finset.mem_antidiagonal] at hq
      obtain ⟨m₁, hm₁⟩ := hmem f q.1 hq.1; obtain ⟨m₂, hm₂⟩ := hmem g q.2 hq.2.1
      have hq1 : toExpKey (multiDot m₁ ex1Alpha) = q.1 := by rw [hm₁, toExpKey_ofExpKey]
      have hq2 : toExpKey (multiDot m₂ ex1Alpha) = q.2 := by rw [hm₂, toExpKey_ofExpKey]
      exact ⟨(m₁, m₂), Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr
        (ex1_multiDot_injective (by
          dsimp only; rw [multiDot_add, hm₁, hm₂, ← ofExpKey_add, hq.2.2, ofExpKey_toExpKey])),
        by rw [← ex1Embed_coeff_of_eq, hq1, ← HahnSeries.mem_support]; exact hq.1,
        by rw [← ex1Embed_coeff_of_eq, hq2, ← HahnSeries.mem_support]; exact hq.2.1⟩,
        Prod.ext hq1 hq2⟩
  · rw [ex1Embed_coeff_of_not_mem _ h]; symm
    refine Finset.sum_eq_zero fun q hq => ?_; rw [Finset.mem_antidiagonal] at hq
    obtain ⟨m₁, hm₁⟩ := hmem f q.1 hq.1; obtain ⟨m₂, hm₂⟩ := hmem g q.2 hq.2.1
    exact (h ⟨m₁ + m₂, by rw [multiDot_add, hm₁, hm₂, ← ofExpKey_add, hq.2.2]⟩).elim

private lemma ex1Embed_dilatationPow (k : ℕ) (f : MvPowerSeries (Fin 2) ℂ) :
    dilatationPow ex1Q k (ex1Embed f) = ex1Embed (mvDilatationPow ex1Q ex1Alpha k f) := by
  ext e; rw [dilatationPow_coeff]
  by_cases h : ∃ m : Fin 2 →₀ ℕ, multiDot m ex1Alpha = ofExpKey e
  · obtain ⟨m, hm⟩ := h; rw [show e = toExpKey (multiDot m ex1Alpha) by rw [hm, toExpKey_ofExpKey],
      ex1Embed_coeff_of_eq, ex1Embed_coeff_of_eq, mvDilatationPow_coeff, ofExpKey_toExpKey,
      qProd_eq_qPow]
  · simp [ex1Embed_coeff_of_not_mem _ h]

/-- The GFPS $\psi = \sum_{m_1+m_2 > 0} c_{m_1, m_2} z^{m_1(1+\mathrm{i}) + m_2(1-\mathrm{i})}$. -/
noncomputable def ex1Psi (c00 : ℂ) : HahnSeries ExpKey ℂ := ex1Embed (ex1ReducedSol c00)

/-- The full formal solution $\varphi = c_{0,0} z^{\mathrm{i}} + z^{\mathrm{i}} \psi$ of Ex. 1. -/
noncomputable def ex1Phi (c00 : ℂ) : HahnSeries ExpKey ℂ := c00 • zPow I + zPow I * ex1Psi c00
theorem ex1Phi_def (c00 : ℂ) : ex1Phi c00 = c00 • zPow I + zPow I * ex1Psi c00 := by rfl

private lemma ex1_evalReducedRHS_eq (c00 : ℂ) :
    evalReducedRHS (ex1ReducedPoly c00) ex1Q ex1Alpha (ex1ReducedSol c00) =
      -MvPowerSeries.X 1 - MvPowerSeries.X 0 * (MvPowerSeries.C c00 + ex1ReducedSol c00) ^ 2 := by
  rw [evalReducedRHS_def, ex1ReducedPoly_def]
  simp only [map_sub, map_neg, map_mul, map_pow, map_add, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, Sum.elim_inl, Sum.elim_inr]
  rw [show mvDilatationPow ex1Q ex1Alpha (0 : Fin 3).val (ex1ReducedSol c00) =
      ex1ReducedSol c00 by ext k; rw [mvDilatationPow_coeff]; simp]; rfl

/-- `ex1Phi c00` is a generalized formal power series solution of `ex1F`. -/
theorem ex1Phi_isFormalSolution (c00 : ℂ) : IsFormalSolution ex1F ex1Q (ex1Phi c00) := by
  rw [isFormalSolution_iff]
  refine ⟨isGFPS_add (isGFPS_smul _ (isGFPS_zPow I))
    (isGFPS_mul (isGFPS_zPow I) (isGFPS_mkGFPS _ _)), ?_⟩
  have hspec := (isReducedSolution_iff ..).mp (ex1ReducedSol_spec c00)
  have hred_eq : dilatationPow ex1Q 2 (ex1Psi c00) - dilatationPow ex1Q 1 (ex1Psi c00) =
      -zPow (1 - I) - zPow (1 + I) * (HahnSeries.C c00 + ex1Psi c00) ^ 2 := by
    have hL : applyMvLinearOp (Polynomial.X * (Polynomial.X - 1)) ex1Q 0 ex1Alpha
        (ex1ReducedSol c00) = mvDilatationPow ex1Q ex1Alpha 2 (ex1ReducedSol c00) -
          mvDilatationPow ex1Q ex1Alpha 1 (ex1ReducedSol c00) := by
      ext m; rw [applyMvLinearOp_coeff, map_sub, mvDilatationPow_coeff, mvDilatationPow_coeff]
      simp [qPow_zero]; ring
    have heq := congr_arg ex1Embed (hL.symm.trans (hspec.2.trans (ex1_evalReducedRHS_eq c00)))
    simp only [sub_eq_add_neg, ex1Embed_add, ex1Embed_neg, ← ex1Embed_dilatationPow,
      ex1Embed_mul, sq, ex1Embed_C, ex1Embed_X, ex1Alpha_zero, ex1Alpha_one] at heq
    simpa [ex1Psi, sub_eq_add_neg, sq] using heq
  rw [evalQDiffEq_def, ex1F_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, qDiffArgs_some, qDiffArgs_none, Fin.val_zero, Fin.val_one, Fin.val_two,
    dilatationPow_zero]
  change dilatationPow ex1Q 2 (ex1Phi c00) -
      HahnSeries.C (qPow ex1Q I) * dilatationPow ex1Q 1 (ex1Phi c00) +
      HahnSeries.C (qPow ex1Q (2 * I)) * zSeries * (1 + (ex1Phi c00) ^ 2) = 0
  rw [show ex1Phi c00 = zPow I * (HahnSeries.C c00 + ex1Psi c00) by
      rw [ex1Phi_def, mul_add, ← HahnSeries.C_mul_eq_smul, mul_comm (zPow I) (HahnSeries.C c00)],
    dilatationPow_zPow_mul, dilatationPow_zPow_mul]
  have hC : ∀ k, dilatationPow ex1Q k (HahnSeries.C c00 + ex1Psi c00) =
      HahnSeries.C c00 + dilatationPow ex1Q k (ex1Psi c00) := fun k => by
    ext e; rw [map_add, HahnSeries.coeff_add, HahnSeries.coeff_add, dilatationPow_coeff,
      HahnSeries.C_apply, HahnSeries.coeff_single]; split_ifs with h
    · subst h; rw [ofExpKey_zero, qPow_zero, one_pow, one_mul]
    · simp
  have hq2 : qPow ex1Q I ^ 2 = qPow ex1Q (2 * I) := by rw [← qPow_nat_mul]; norm_num
  have hz1 : zSeries = zPow I * zPow (1 - I) := by rw [zSeries_def, ← zPow_add]; congr 1; ring
  have hz2 : zSeries * zPow I ^ 2 = zPow I * zPow (1 + I) := by
    rw [zSeries_def, sq, ← zPow_add, ← zPow_add, ← zPow_add]; congr 1; ring
  have hCC : (HahnSeries.C (qPow ex1Q I) : HahnSeries ExpKey ℂ) * HahnSeries.C (qPow ex1Q I) =
      HahnSeries.C (qPow ex1Q (2 * I)) := by rw [← map_mul, ← sq, hq2]
  rw [hC 2, hC 1, hq2, pow_one, mul_pow]
  linear_combination -hCC * (zPow I * (HahnSeries.C c00 + dilatationPow ex1Q 1 (ex1Psi c00))) +
    HahnSeries.C (qPow ex1Q (2 * I)) * hz1 +
    HahnSeries.C (qPow ex1Q (2 * I)) * hz2 * (HahnSeries.C c00 + ex1Psi c00) ^ 2 +
    HahnSeries.C (qPow ex1Q (2 * I)) * zPow I * hred_eq

/-- The leading linear part of `ex1F` along `ex1Phi c00` at $\alpha = 0$ is `ex1L`. -/
theorem ex1Phi_hasLeadingLinearPart (c00 : ℂ) :
    HasLeadingLinearPart ex1F ex1Q (ex1Phi c00) 0 ex1L := by
  rw [hasLeadingLinearPart_iff]
  refine ⟨fun h0 => by have := ex1L_natDegree; simp [h0] at this, by rw [ex1L_natDegree],
    fun k => ?_⟩
  have hconst : ∀ a : ℂ, (HahnSeries.C a : HahnSeries ExpKey ℂ).coeff (toExpKey 0) = a ∧
      ∀ e ∈ (HahnSeries.C a : HahnSeries ExpKey ℂ).support,
        e = toExpKey 0 ∨ (0 : ℂ).re < (ofLex e).1 := fun a =>
    ⟨by simp [HahnSeries.C_apply], fun e he => Or.inl <| by
      rw [HahnSeries.mem_support, HahnSeries.C_apply, HahnSeries.coeff_single] at he
      simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at he
      exact he.1.trans toExpKey_zero.symm⟩
  fin_cases k <;> dsimp only
  · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl,
      show evalQDiffEq (MvPolynomial.pderiv (some (0 : Fin 3)) ex1F) ex1Q (ex1Phi c00) =
          HahnSeries.C (2 * qPow ex1Q (2 * I)) * (zSeries * ex1Phi c00) by
        rw [show MvPolynomial.pderiv (some (0 : Fin 3)) ex1F = MvPolynomial.C (qPow ex1Q (2 * I)) *
            MvPolynomial.X none * (2 * MvPolynomial.X (some 0)) by
          rw [ex1F_def]; simp [map_add, map_sub, MvPolynomial.pderiv_X], evalQDiffEq_def]
        simp only [map_mul, map_ofNat, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          qDiffArgs_none, qDiffArgs_some, Fin.val_zero, dilatationPow_zero]
        change HahnSeries.C (qPow ex1Q (2 * I)) * zSeries * (2 * ex1Phi c00) = _
        rw [show (2 : HahnSeries ExpKey ℂ) = HahnSeries.C 2 from rfl]; ring,
      show ex1L.coeff 0 = 0 by rw [Polynomial.coeff_zero_eq_eval_zero, ex1L_eval_zero]]
    have hsupp_re : ∀ e ∈ (zSeries * ex1Phi c00).support, 1 ≤ (ofLex e).1 := by
      intro e he; rw [HahnSeries.mem_support, zSeries_def, zPow_mul_coeff] at he
      have hge : 0 ≤ (ofLex (e - toExpKey 1)).1 := by
        rcases HahnSeries.support_add_subset (x := c00 • zPow I) (y := zPow I * ex1Psi c00)
            (by simpa [ex1Phi_def, HahnSeries.mem_support] using he) with h1 | h2
        · rw [HahnSeries.mem_support, HahnSeries.coeff_smul] at h1
          have := HahnSeries.support_single_subset (by
            simpa [zPow_def, HahnSeries.mem_support] using right_ne_zero_of_mul h1)
          rw [Set.mem_singleton_iff.mp this, ← ofExpKey_re, ofExpKey_toExpKey]; simp
        · rw [HahnSeries.mem_support, zPow_mul_coeff] at h2
          obtain ⟨m, hm⟩ : ∃ m : Fin 2 →₀ ℕ,
              multiDot m ex1Alpha = ofExpKey (e - toExpKey 1 - toExpKey I) := by
            by_contra hx; exact h2 (ex1Embed_coeff_of_not_mem _ hx)
          have hre1 : (ofExpKey (e - toExpKey 1 - toExpKey I)).re = (multiDeg m : ℝ) := by
            rw [← hm, ex1_multiDot_re]
          rw [ofExpKey_sub, ofExpKey_toExpKey, Complex.sub_re, Complex.I_re, sub_zero,
            ofExpKey_re] at hre1; rw [hre1]; positivity
      have hsub := congr_arg Complex.re (ofExpKey_sub e (toExpKey 1))
      simp only [ofExpKey_re, ofExpKey_toExpKey, Complex.sub_re, Complex.one_re] at hsub; linarith
    refine ⟨?_, fun e he => Or.inr ?_⟩
    · rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
        show (zSeries * ex1Phi c00).coeff (toExpKey 0) = 0 by
          by_contra hne; have := hsupp_re _ (by simpa [HahnSeries.mem_support] using hne)
          rw [← ofExpKey_re, ofExpKey_zero] at this; norm_num at this, mul_zero]
    · rw [HahnSeries.mem_support, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
        smul_eq_mul] at he
      have := hsupp_re e (by simpa [HahnSeries.mem_support] using right_ne_zero_of_mul he)
      simp only [Complex.zero_re]; linarith
  · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl,
      show evalQDiffEq (MvPolynomial.pderiv (some (1 : Fin 3)) ex1F) ex1Q (ex1Phi c00) =
          HahnSeries.C (-qPow ex1Q I) by
        rw [show MvPolynomial.pderiv (some (1 : Fin 3)) ex1F = -MvPolynomial.C (qPow ex1Q I) by
          rw [ex1F_def]; simp [map_add, map_sub, MvPolynomial.pderiv_X],
          evalQDiffEq_def, map_neg, MvPolynomial.aeval_C, ← map_neg]; rfl,
      show ex1L.coeff 1 = -qPow ex1Q I by
        rw [ex1L_def, mul_sub, Polynomial.coeff_sub, ← sq, Polynomial.coeff_X_pow]; simp]
    exact hconst (-qPow ex1Q I)
  · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl,
      show evalQDiffEq (MvPolynomial.pderiv (some (2 : Fin 3)) ex1F) ex1Q (ex1Phi c00) =
          HahnSeries.C 1 by
        rw [show MvPolynomial.pderiv (some (2 : Fin 3)) ex1F = 1 by
          rw [ex1F_def]; simp [map_add, map_sub, MvPolynomial.pderiv_X], evalQDiffEq_def, map_one,
          map_one],
      show ex1L.coeff 2 = 1 by
        rw [ex1L_def, mul_sub, Polynomial.coeff_sub, ← sq, Polynomial.coeff_X_pow]; simp]
    exact hconst 1

private lemma ex1_exp_lt_one {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-(Real.sqrt 2 * Real.pi * m)) < 1 := by
  rw [Real.exp_lt_one_iff]
  nlinarith [mul_pos (Real.sqrt_pos.mpr zero_lt_two) Real.pi_pos, show (0 : ℝ) < m by positivity]

private lemma ex1_denom_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    Complex.exp (-(Real.sqrt 2 * Real.pi * m)) *
      (1 - Complex.exp (-(Real.sqrt 2 * Real.pi * m))) ≠ 0 := by
  refine mul_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.mpr fun h => ?_)
  have hnorm := congr_arg (fun z : ℂ => ‖z‖) h
  rw [norm_one, Complex.norm_exp,
    show (-(Real.sqrt 2 * Real.pi * (m : ℂ))).re = -(Real.sqrt 2 * Real.pi * (m : ℝ)) by
      simp [Complex.mul_re]] at hnorm; linarith [ex1_exp_lt_one hm]

private lemma ex1_coeff_eq_rhs (c00 : ℂ) (m : ℕ) :
    -(Complex.exp (-(Real.sqrt 2 * Real.pi * m)) *
        (1 - Complex.exp (-(Real.sqrt 2 * Real.pi * m)))) * ex1Coeff c00 m =
      MvPowerSeries.coeff (Finsupp.single 0 m) (-MvPowerSeries.X 1 -
        MvPowerSeries.X 0 * (MvPowerSeries.C c00 + ex1ReducedSol c00) ^ 2) := by
  have hcoeff := congr_arg (MvPowerSeries.coeff (Finsupp.single 0 m))
    ((isReducedSolution_iff ..).mp (ex1ReducedSol_spec c00)).2
  rw [applyMvLinearOp_coeff, qPow_zero, one_mul,
    show qProd ex1Q ex1Alpha (Finsupp.single 0 m) = Complex.exp (-(Real.sqrt 2 * Real.pi * m)) by
      rw [qProd_eq_qPow, multiDot_single, ex1Alpha_zero, qPow_nat_mul, ex1_q1.1,
        ← Complex.exp_nat_mul]; congr 1; ring, ex1_evalReducedRHS_eq] at hcoeff
  rw [ex1Coeff_def, ← hcoeff]; simp [Polynomial.eval_mul, Polynomial.eval_sub]; ring

private lemma coeff_X0_mul_single0 (f : MvPowerSeries (Fin 2) ℂ) (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 (k + 1)) (MvPowerSeries.X 0 * f) =
      MvPowerSeries.coeff (Finsupp.single 0 k) f := by
  rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, one_mul]
  simp only [show Finsupp.single (0 : Fin 2) 1 ≤ Finsupp.single 0 (k + 1) from fun i => by
    fin_cases i <;> simp, ↓reduceIte]
  congr 2; ext i; fin_cases i <;> simp

/-- Exact formula for $c_{1,0}$ in Example 1. -/
theorem ex1Coeff_one (c00 : ℂ) :
    ex1Coeff c00 1 =
      c00 ^ 2 / (Complex.exp (-(Real.sqrt 2 * Real.pi)) *
        (1 - Complex.exp (-(Real.sqrt 2 * Real.pi)))) := by
  have h := ex1_coeff_eq_rhs c00 1
  have h0 := ((isReducedSolution_iff ..).mp (ex1ReducedSol_spec c00)).1
  rw [Nat.cast_one, mul_one, map_sub, map_neg, MvPowerSeries.coeff_X,
    ite_eq_right_iff.mpr fun heq => by
      have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) heq; simp at this,
    neg_zero, zero_sub, coeff_X0_mul_single0 _ 0, Finsupp.single_zero,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, map_add,
    MvPowerSeries.constantCoeff_C, h0, add_zero] at h
  rw [eq_div_iff (by simpa using ex1_denom_ne_zero le_rfl)]; linear_combination -h

/-- Exact recurrence relation for $c_{m,0}$ ($m \ge 2$) in Example 1. -/
theorem ex1Coeff_recurrence (c00 : ℂ) {m : ℕ} (hm : 2 ≤ m) :
    ex1Coeff c00 m =
      (2 * c00 * ex1Coeff c00 (m - 1) +
        ∑ j ∈ Finset.Icc 1 (m - 2), ex1Coeff c00 j * ex1Coeff c00 (m - 1 - j)) /
      (Complex.exp (-(Real.sqrt 2 * Real.pi * m)) *
        (1 - Complex.exp (-(Real.sqrt 2 * Real.pi * m)))) := by
  have h := ex1_coeff_eq_rhs c00 m
  have hspec := (isReducedSolution_iff ..).mp (ex1ReducedSol_spec c00)
  rw [map_sub, map_neg, MvPowerSeries.coeff_X,
    ite_eq_right_iff.mpr fun heq => by
      have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) heq; simp at this; omega,
    neg_zero, zero_sub] at h
  conv_rhs at h => rw [show m = (m - 1) + 1 by omega, coeff_X0_mul_single0]
  rw [show (MvPowerSeries.C c00 + ex1ReducedSol c00) ^ 2 = MvPowerSeries.C (c00 ^ 2) +
      MvPowerSeries.C (2 * c00) * ex1ReducedSol c00 + ex1ReducedSol c00 * ex1ReducedSol c00 by
      rw [sq, map_pow, map_mul, map_ofNat]; ring,
    map_add, map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_C_mul,
    ite_eq_right_iff.mpr fun h0 => by
      have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h0; simp at this; omega, zero_add] at h
  have hsq : MvPowerSeries.coeff (Finsupp.single 0 (m - 1))
      (ex1ReducedSol c00 * ex1ReducedSol c00) =
      ∑ j ∈ Finset.Icc 1 (m - 2), ex1Coeff c00 j * ex1Coeff c00 (m - 1 - j) := by
    rw [MvPowerSeries.coeff_mul]
    have h0 : MvPowerSeries.coeff 0 (ex1ReducedSol c00) = 0 := by
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hspec.1]
    rw [← Finset.sum_filter_of_ne (p := fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => p.1 ≠ 0 ∧ p.2 ≠ 0)
      fun p _ hp => ⟨fun h1 => hp (by simp [h1, h0]), fun h2 => hp (by simp [h2, h0])⟩]; symm
    refine Finset.sum_bij (fun j _ => (Finsupp.single 0 j, Finsupp.single 0 (m - 1 - j)))
      ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj; rw [Finset.mem_Icc] at hj
      refine Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr
        (by ext i; fin_cases i <;> simp; omega),
        fun h => by have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this; omega,
        fun h => by have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this; omega⟩
    · intro j₁ _ j₂ _ heq
      simpa using congr_arg (fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => p.1 0) heq
    · intro p hp; rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hp0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hp.1
      have hp1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hp.1
      have hp0' : p.1 0 + p.2 0 = m - 1 := by simpa using hp0
      have hp1' : p.1 1 = 0 ∧ p.2 1 = 0 := by simpa using hp1
      have hpos1 : 1 ≤ p.1 0 := by
        by_contra hlt; apply hp.2.1; ext i; fin_cases i <;> simp [hp1'.1]; omega
      have hpos2 : 1 ≤ p.2 0 := by
        by_contra hlt; apply hp.2.2; ext i; fin_cases i <;> simp [hp1'.2]; omega
      exact ⟨p.1 0, Finset.mem_Icc.mpr ⟨hpos1, by omega⟩, Prod.ext
        (by ext i; fin_cases i <;> simp [hp1'.1])
        (by ext i; fin_cases i <;> [simp; simp [hp1'.2]]; omega)⟩
  rw [hsq, ← ex1Coeff_def] at h
  rw [eq_div_iff (ex1_denom_ne_zero (by omega))]; linear_combination -h

/-- The real part of `ex1Coeff (c00 : ℂ) m` for real `c00`. -/
noncomputable def ex1RealCoeff (c00 : ℝ) (m : ℕ) : ℝ := (ex1Coeff (c00 : ℂ) m).re
theorem ex1RealCoeff_def (c00 : ℝ) (m : ℕ) :
    ex1RealCoeff c00 m = (ex1Coeff (c00 : ℂ) m).re := by rfl

private lemma ex1_denom_ofReal (m : ℕ) :
    ((Real.exp (-(Real.sqrt 2 * Real.pi * m)) *
        (1 - Real.exp (-(Real.sqrt 2 * Real.pi * m))) : ℝ) : ℂ) =
      Complex.exp (-(Real.sqrt 2 * Real.pi * m)) *
        (1 - Complex.exp (-(Real.sqrt 2 * Real.pi * m))) := by
  rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]
  push_cast; rfl

/-- For real `c00`, every coefficient `ex1Coeff (c00 : ℂ) m` is real. -/
theorem ex1Coeff_ofReal (c00 : ℝ) (m : ℕ) :
    ex1Coeff (c00 : ℂ) m = (ex1RealCoeff c00 m : ℂ) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | k
    · simp [ex1RealCoeff_def, ex1Coeff_def, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        ((isReducedSolution_iff ..).mp (ex1ReducedSol_spec (c00 : ℂ))).1]
    · have hden := ex1_denom_ofReal 1; simp only [Nat.cast_one, mul_one] at hden
      rw [ex1RealCoeff_def, ex1Coeff_one, ← hden, ← Complex.ofReal_pow, ← Complex.ofReal_div,
        Complex.ofReal_re]
    · set m := k + 2; have hrec := ex1Coeff_recurrence (c00 : ℂ) (show 2 ≤ m by omega)
      have hsum : ∑ j ∈ Finset.Icc 1 (m - 2),
            ex1Coeff (c00 : ℂ) j * ex1Coeff (c00 : ℂ) (m - 1 - j) =
          ((∑ j ∈ Finset.Icc 1 (m - 2),
            ex1RealCoeff c00 j * ex1RealCoeff c00 (m - 1 - j) : ℝ) : ℂ) := by
        push_cast; exact Finset.sum_congr rfl fun j hj => by
          rw [Finset.mem_Icc] at hj; rw [ih j (by omega), ih (m - 1 - j) (by omega)]
      rw [ih (m - 1) (by omega), hsum, ← ex1_denom_ofReal m,
        show (2 : ℂ) * (c00 : ℂ) * (ex1RealCoeff c00 (m - 1) : ℂ) =
          ((2 * c00 * ex1RealCoeff c00 (m - 1) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_add, ← Complex.ofReal_div] at hrec
      rw [ex1RealCoeff_def, hrec, Complex.ofReal_re]

private lemma ex1RealCoeff_one (c00 : ℝ) :
    ex1RealCoeff c00 1 = c00 ^ 2 / (Real.exp (-(Real.sqrt 2 * Real.pi)) *
      (1 - Real.exp (-(Real.sqrt 2 * Real.pi)))) := by
  have h := ex1Coeff_one (c00 : ℂ); rw [ex1Coeff_ofReal] at h
  have hden := ex1_denom_ofReal 1; simp only [Nat.cast_one, mul_one] at hden
  exact Complex.ofReal_injective (by rw [h, ← hden, ← Complex.ofReal_pow, ← Complex.ofReal_div])

private lemma ex1RealCoeff_recurrence (c00 : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    ex1RealCoeff c00 m =
      (2 * c00 * ex1RealCoeff c00 (m - 1) +
        ∑ j ∈ Finset.Icc 1 (m - 2), ex1RealCoeff c00 j * ex1RealCoeff c00 (m - 1 - j)) /
      (Real.exp (-(Real.sqrt 2 * Real.pi * m)) *
        (1 - Real.exp (-(Real.sqrt 2 * Real.pi * m)))) := by
  have h := ex1Coeff_recurrence (c00 : ℂ) hm
  simp_rw [ex1Coeff_ofReal] at h
  exact Complex.ofReal_injective (by
    rw [h, ← ex1_denom_ofReal m]; push_cast; rfl)

/-- If $c_{0,0} > 0$, then $c_{m,0} > 0$ for all $m \ge 1$. -/
theorem ex1RealCoeff_pos {c00 : ℝ} (hc : 0 < c00) {m : ℕ} (hm : 1 ≤ m) :
    0 < ex1RealCoeff c00 m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases eq_or_lt_of_le hm with rfl | hgt
    · rw [ex1RealCoeff_one]; exact div_pos (pow_pos hc 2)
        (mul_pos (Real.exp_pos _) (sub_pos.mpr (by simpa using ex1_exp_lt_one (m := 1) le_rfl)))
    · rw [ex1RealCoeff_recurrence c00 (by omega)]
      have hsum : 0 ≤ ∑ j ∈ Finset.Icc 1 (m - 2),
          ex1RealCoeff c00 j * ex1RealCoeff c00 (m - 1 - j) :=
        Finset.sum_nonneg fun j hj => by
          rw [Finset.mem_Icc] at hj
          exact mul_nonneg (ih j (by omega) hj.1).le (ih (m - 1 - j) (by omega) (by omega)).le
      exact div_pos (by nlinarith [ih (m - 1) (by omega) (by omega)])
        (mul_pos (Real.exp_pos _) (sub_pos.mpr (ex1_exp_lt_one hm)))

private lemma ex1_r_lt_half : Real.exp (-(Real.sqrt 2 * Real.pi)) < 1 / 2 := by
  have hsq : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hexp2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp_inv : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg]
    nlinarith [mul_inv_cancel₀ (Real.exp_pos 1).ne', inv_pos.mpr (Real.exp_pos 1)]
  exact (Real.exp_lt_exp.mpr (by nlinarith [Real.pi_gt_three])).trans hexp_inv

/-- Counterexample to the base step $c_{1,0} \ge e^{\sqrt{2}\pi} c_{0,0}$ at $c_{0,0} = 1/2$. -/
theorem ex1_line721_counterexample :
    ex1RealCoeff (1 / 2) 1 < Real.exp (Real.sqrt 2 * Real.pi) * (1 / 2) := by
  rw [ex1RealCoeff_one]; set r : ℝ := Real.exp (-(Real.sqrt 2 * Real.pi))
  have hr_pos : 0 < r := Real.exp_pos _; have hr_lt : r < 1 / 2 := ex1_r_lt_half
  rw [show Real.exp (Real.sqrt 2 * Real.pi) = r⁻¹ by rw [← Real.exp_neg, neg_neg],
    div_lt_iff₀ (mul_pos hr_pos (by linarith : 0 < 1 - r)),
    show r⁻¹ * (1 / 2) * (r * (1 - r)) = (1 / 2) * (1 - r) by field_simp [hr_pos.ne']]; linarith

private lemma ex1_coeff_step_general {c00 : ℝ} (hc : 0 < c00) {m : ℕ} (hm : 2 ≤ m) :
    (2 * c00) * Real.exp (Real.sqrt 2 * Real.pi * m) * ex1RealCoeff c00 (m - 1) ≤
      ex1RealCoeff c00 m := by
  rw [ex1RealCoeff_recurrence c00 hm]; set r : ℝ := Real.exp (-(Real.sqrt 2 * Real.pi * m))
  have hr_pos : 0 < r := Real.exp_pos _; have hr_lt1 : r < 1 := ex1_exp_lt_one (by omega)
  have hsum : 0 ≤ ∑ j ∈ Finset.Icc 1 (m - 2),
      ex1RealCoeff c00 j * ex1RealCoeff c00 (m - 1 - j) :=
    Finset.sum_nonneg fun j hj => by
      rw [Finset.mem_Icc] at hj
      exact mul_nonneg (ex1RealCoeff_pos hc hj.1).le (ex1RealCoeff_pos hc (by omega)).le
  have h2c : 0 < 2 * c00 * ex1RealCoeff c00 (m - 1) :=
    mul_pos (by positivity) (ex1RealCoeff_pos hc (by omega))
  rw [show Real.exp (Real.sqrt 2 * Real.pi * m) = r⁻¹ by rw [← Real.exp_neg, neg_neg],
    le_div_iff₀ (mul_pos hr_pos (sub_pos.mpr hr_lt1)),
    show 2 * c00 * r⁻¹ * ex1RealCoeff c00 (m - 1) * (r * (1 - r)) =
      2 * c00 * ex1RealCoeff c00 (m - 1) * (1 - r) by field_simp [hr_pos.ne']]; nlinarith

private lemma ex1_coeff_growth_general {c00 : ℝ} (hc : 0 < c00) {m : ℕ} (hm : 1 ≤ m) :
    (2 * c00) ^ (m - 1) *
        Real.exp (Real.sqrt 2 * Real.pi * ((m * (m + 1) / 2 : ℕ) - 1 : ℝ)) *
        ex1RealCoeff c00 1 ≤ ex1RealCoeff c00 m := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k'
    · simp
    · have hih := ih (Nat.succ_pos _)
      have hstep := ex1_coeff_step_general hc (show 2 ≤ k' + 2 by omega)
      simp only [Nat.add_sub_cancel] at hstep ⊢
      have hexp : Real.exp (Real.sqrt 2 * Real.pi * (((k' + 2) * (k' + 3) / 2 : ℕ) - 1 : ℝ)) =
          Real.exp (Real.sqrt 2 * Real.pi * (k' + 2 : ℕ)) *
            Real.exp (Real.sqrt 2 * Real.pi * (((k' + 1) * (k' + 2) / 2 : ℕ) - 1 : ℝ)) := by
        rw [← Real.exp_add, show ((k' + 2) * (k' + 3) / 2 : ℕ) =
            (k' + 1) * (k' + 2) / 2 + (k' + 2) by
          rw [show (k' + 2) * (k' + 3) = (k' + 1) * (k' + 2) + 2 * (k' + 2) by ring,
            Nat.add_mul_div_left _ _ zero_lt_two]]; push_cast; congr 1; ring
      rw [show (2 * c00) ^ (k' + 1) *
            Real.exp (Real.sqrt 2 * Real.pi * (((k' + 2) * (k' + 3) / 2 : ℕ) - 1 : ℝ)) *
            ex1RealCoeff c00 1 =
          (2 * c00) * Real.exp (Real.sqrt 2 * Real.pi * (k' + 2 : ℕ)) * ((2 * c00) ^ k' *
            Real.exp (Real.sqrt 2 * Real.pi * (((k' + 1) * (k' + 2) / 2 : ℕ) - 1 : ℝ)) *
            ex1RealCoeff c00 1) by rw [pow_succ', hexp]; ring]
      exact (mul_le_mul_of_nonneg_left hih (by positivity)).trans hstep

/-- Repaired inductive step for $c_{0,0} \ge 1/2$ and $m \ge 2$. -/
theorem ex1_coeff_step_ge_half {c00 : ℝ} (hc : 1 / 2 ≤ c00) {m : ℕ} (hm : 2 ≤ m) :
    Real.exp (Real.sqrt 2 * Real.pi * m) * ex1RealCoeff c00 (m - 1) ≤ ex1RealCoeff c00 m := by
  have hc0 : 0 < c00 := by linarith
  exact (le_mul_of_one_le_left
    (mul_nonneg (Real.exp_pos _).le (ex1RealCoeff_pos hc0 (by omega)).le)
    (by linarith : 1 ≤ 2 * c00)).trans (by simpa [mul_assoc] using ex1_coeff_step_general hc0 hm)

/-- Repaired growth bound from $c_{1,0}$ for $c_{0,0} \ge 1/2$ and $m \ge 1$. -/
theorem ex1_coeff_growth_ge_half {c00 : ℝ} (hc : 1 / 2 ≤ c00) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (Real.sqrt 2 * Real.pi * ((m * (m + 1) / 2 : ℕ) - 1 : ℝ)) * ex1RealCoeff c00 1 ≤
      ex1RealCoeff c00 m := by
  have hc0 : 0 < c00 := by linarith
  exact (le_mul_of_one_le_left
    (mul_nonneg (Real.exp_pos _).le (ex1RealCoeff_pos hc0 le_rfl).le)
    (one_le_pow₀ (by linarith : 1 ≤ 2 * c00))).trans
      (by simpa [mul_assoc] using ex1_coeff_growth_general hc0 hm)

/-- Sharp growth bound from $c_{0,0}$ when $c_{0,0} \ge 1 - e^{-\sqrt{2}\pi}$. -/
theorem ex1_coeff_growth_sharp {c00 : ℝ} (hc : 1 - Real.exp (-(Real.sqrt 2 * Real.pi)) ≤ c00)
    {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (Real.sqrt 2 * Real.pi * (m * (m + 1) / 2 : ℕ)) * c00 ≤ ex1RealCoeff c00 m := by
  set r : ℝ := Real.exp (-(Real.sqrt 2 * Real.pi))
  have hr_pos : 0 < r := Real.exp_pos _; have hr_lt : r < 1 / 2 := ex1_r_lt_half
  have hc1 : Real.exp (Real.sqrt 2 * Real.pi) * c00 ≤ ex1RealCoeff c00 1 := by
    rw [ex1RealCoeff_one,
      show Real.exp (Real.sqrt 2 * Real.pi) = r⁻¹ by rw [← Real.exp_neg, neg_neg],
      le_div_iff₀ (mul_pos hr_pos (by linarith : 0 < 1 - r)),
      show r⁻¹ * c00 * (r * (1 - r)) = c00 * (1 - r) by field_simp [hr_pos.ne']]; nlinarith
  rw [show Real.exp (Real.sqrt 2 * Real.pi * (m * (m + 1) / 2 : ℕ)) * c00 =
      Real.exp (Real.sqrt 2 * Real.pi * ((m * (m + 1) / 2 : ℕ) - 1 : ℝ)) *
        (Real.exp (Real.sqrt 2 * Real.pi) * c00) by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring]
  exact (mul_le_mul_of_nonneg_left hc1 (Real.exp_pos _).le).trans
    (ex1_coeff_growth_ge_half (by linarith) hm)

/-- Divergence of $\psi_+$ at every point of every open sector for every $c_{0,0} > 0$. -/
theorem ex1_subseries_not_summable {c00 : ℝ} (hc : 0 < c00) {θ₁ θ₂ δ : ℝ} {z : ℂ}
    (hz : z ∈ sector θ₁ θ₂ δ) :
    ¬ Summable (fun m : ℕ => ex1Coeff (c00 : ℂ) m * sectorPow θ₁ θ₂ ((m : ℂ) * (1 + I)) z) := by
  intro hsum; have htend := (hsum.tendsto_atTop_zero).norm; rw [norm_zero] at htend
  set A : ℝ := ‖sectorPow θ₁ θ₂ (1 + I) z‖
  have hA_pos : 0 < A := by
    rw [show A = Real.exp (Real.log ‖z‖ - (sectorLog θ₁ θ₂ z).im) by
      change ‖sectorPow θ₁ θ₂ (1 + I) z‖ = _
      rw [sectorPow_def, Complex.norm_exp]; congr 1; simp [Complex.mul_re, sectorLog_re hz]]
    exact Real.exp_pos _
  set c1 : ℝ := ex1RealCoeff c00 1; have hc1_pos : 0 < c1 := ex1RealCoeff_pos hc le_rfl
  set M : ℕ := max 2 (Nat.ceil (-Real.log (2 * c00 * A)))
  have hlb : ∀ m ≥ M, c1 * A ≤
      ‖ex1Coeff (c00 : ℂ) m * sectorPow θ₁ θ₂ ((m : ℂ) * (1 + I)) z‖ := by
    intro m hm; have hm1 : 1 ≤ m := by omega
    rw [norm_mul, ex1Coeff_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (ex1RealCoeff_pos hc hm1).le, sectorPow_nat_mul, norm_pow]
    have htri2 : ((m - 1 : ℕ) : ℝ) * (m : ℝ) / 2 ≤ ((m * (m + 1) / 2 : ℕ) - 1 : ℝ) := by
      obtain ⟨q, hq⟩ := Nat.even_mul_succ_self m
      have hqR : (m : ℝ) * ((m : ℝ) + 1) = (q : ℝ) + (q : ℝ) := by exact_mod_cast hq
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hm
      rw [show m * (m + 1) / 2 = q by omega, Nat.cast_sub hm1, Nat.cast_one]; nlinarith
    have hexp_ge1 : 1 ≤ (2 * c00 * A) ^ (m - 1) *
        Real.exp (Real.sqrt 2 * Real.pi * ((m * (m + 1) / 2 : ℕ) - 1 : ℝ)) := by
      rw [show (2 * c00 * A) ^ (m - 1) = Real.exp (((m - 1 : ℕ) : ℝ) * Real.log (2 * c00 * A)) by
        conv_lhs => rw [← Real.exp_log (by positivity : 0 < 2 * c00 * A)]
        rw [← Real.exp_nat_mul], ← Real.exp_add, Real.one_le_exp_iff]
      have hsq : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
      have hm_ge : -Real.log (2 * c00 * A) ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hm))
      have hmul_log : -((m - 1 : ℕ) : ℝ) * (m : ℝ) ≤
          ((m - 1 : ℕ) : ℝ) * Real.log (2 * c00 * A) := by
        have := mul_le_mul_of_nonneg_left (show -(m : ℝ) ≤ Real.log (2 * c00 * A) by linarith)
          (Nat.cast_nonneg (m - 1))
        linarith
      have hprod2 := mul_le_mul_of_nonneg_left htri2 (by positivity : 0 ≤ Real.sqrt 2 * Real.pi)
      have h2_lt : (2 : ℝ) < Real.sqrt 2 * Real.pi := by nlinarith [Real.pi_gt_three]
      nlinarith [show (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * (m : ℝ) by positivity]
    refine (le_mul_of_one_le_left (mul_pos hc1_pos hA_pos).le hexp_ge1).trans ?_
    rw [show ((2 * c00 * A) ^ (m - 1) *
          Real.exp (Real.sqrt 2 * Real.pi * ((m * (m + 1) / 2 : ℕ) - 1 : ℝ))) * (c1 * A) =
        ((2 * c00) ^ (m - 1) *
          Real.exp (Real.sqrt 2 * Real.pi * ((m * (m + 1) / 2 : ℕ) - 1 : ℝ)) * c1) * A ^ m by
      rw [show A ^ m = A ^ (m - 1) * A by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ], mul_pow]; ring]
    exact mul_le_mul_of_nonneg_right (ex1_coeff_growth_general hc hm1) (pow_nonneg hA_pos.le _)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (c1 * A) (mul_pos hc1_pos hA_pos)
  have h1 := hlb (max M N) (le_max_left _ _); have h2 := hN (max M N) (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h2; linarith

/-- The GFPS `ex1Phi c00` diverges at every point of every open sector for all $c_{0,0} > 0$. -/
theorem ex1_diverges {c00 : ℝ} (hc : 0 < c00) {θ₁ θ₂ δ : ℝ} {z : ℂ}
    (hz : z ∈ sector θ₁ θ₂ δ) :
    ¬ Summable (fun e : ExpKey =>
      (ex1Phi (c00 : ℂ)).coeff e * sectorPow θ₁ θ₂ (ofExpKey e) z) := by
  intro hsum
  let emb : ℕ → ExpKey := fun m => toExpKey (I + ((m + 1 : ℕ) : ℂ) * (1 + I))
  have hre_emb : ∀ m : ℕ, (ofExpKey (emb m)).re = (m : ℝ) + 1 := fun m => by
    simp [emb, ofExpKey_toExpKey, Complex.mul_re]
  have hinj : Function.Injective emb := fun m₁ m₂ h => by
    have := congr_arg (fun e => (ofExpKey e).re) h; rw [hre_emb, hre_emb] at this
    exact_mod_cast (by linarith : (m₁ : ℝ) = (m₂ : ℝ))
  have hterm : ∀ m : ℕ,
      (ex1Phi (c00 : ℂ)).coeff (emb m) * sectorPow θ₁ θ₂ (ofExpKey (emb m)) z =
        sectorPow θ₁ θ₂ I z *
          (ex1Coeff (c00 : ℂ) (m + 1) * sectorPow θ₁ θ₂ (((m + 1 : ℕ) : ℂ) * (1 + I)) z) := by
    intro m
    have hne : emb m ≠ toExpKey I := fun heq => by
      have := congr_arg (fun e => (ofExpKey e).re) heq
      rw [hre_emb, ofExpKey_toExpKey, Complex.I_re] at this; linarith [Nat.cast_nonneg m (α := ℝ)]
    have hcoeff : (ex1Phi (c00 : ℂ)).coeff (emb m) = ex1Coeff (c00 : ℂ) (m + 1) := by
      rw [ex1Phi_def, HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul, zPow_mul_coeff,
        zPow_def, HahnSeries.coeff_single]
      simp only [hne, ↓reduceIte, mul_zero, zero_add]
      rw [show emb m - toExpKey I =
          toExpKey (multiDot (Finsupp.single 0 (m + 1)) ex1Alpha) by
            rw [← toExpKey_sub]; congr 1; rw [multiDot_single, ex1Alpha_zero]; ring,
        ex1Psi, ex1Embed_coeff_of_eq, ex1Coeff_def]
    rw [hcoeff, ofExpKey_toExpKey, sectorPow_add]; ring
  have hsub := hsum.comp_injective hinj
  dsimp only [Function.comp_def] at hsub; simp_rw [hterm] at hsub
  have hneI : sectorPow θ₁ θ₂ I z ≠ 0 := by rw [sectorPow_def]; exact Complex.exp_ne_zero _
  have hshift := hsub.mul_left (sectorPow θ₁ θ₂ I z)⁻¹
  simp only [inv_mul_cancel_left₀ hneI] at hshift
  exact ex1_subseries_not_summable hc hz ((summable_nat_add_iff 1).mp hshift)

/-- Non-vanishing denominator condition $q^2 - q^{1+\mathrm{i}} \neq -q^{2\mathrm{i}}$
(Section 3, Example 1). -/
theorem ex1_q2_sub_q1i_ne : qPow ex1Q 2 - qPow ex1Q (1 + I) ≠ -qPow ex1Q (2 * I) := by
  intro heq
  have hsum : (qPow ex1Q 2 - qPow ex1Q (1 + I) + qPow ex1Q (2 * I)).re = 0 := by
    rw [show qPow ex1Q 2 - qPow ex1Q (1 + I) + qPow ex1Q (2 * I) = 0 by linear_combination heq,
      Complex.zero_re]
  have h2re : (2 * logBranch ex1Q).re = -(Real.sqrt 2 * Real.pi) := by
    rw [ex1_logBranch]; simp [Complex.mul_re, Complex.mul_im]; ring
  have h2im : (2 * logBranch ex1Q).im = Real.sqrt 2 * Real.pi := by
    rw [ex1_logBranch]; simp [Complex.mul_re, Complex.mul_im]; ring
  have h2Ire : (2 * I * logBranch ex1Q).re = -(Real.sqrt 2 * Real.pi) := by
    rw [ex1_logBranch]; simp [Complex.mul_re, Complex.mul_im]; ring
  have h2Iim : (2 * I * logBranch ex1Q).im = -(Real.sqrt 2 * Real.pi) := by
    rw [ex1_logBranch]; simp [Complex.mul_re, Complex.mul_im]; ring
  rw [Complex.add_re, Complex.sub_re, ex1_q1.1,
    show -(↑(Real.sqrt 2) * ↑Real.pi : ℂ) = ↑(-(Real.sqrt 2 * Real.pi)) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.ofReal_re,
    qPow_def, qPow_def, Complex.exp_re, Complex.exp_re, h2re, h2im, h2Ire, h2Iim,
    Real.cos_neg] at hsum
  have hfac : Real.exp (-(Real.sqrt 2 * Real.pi)) *
      (2 * Real.cos (Real.sqrt 2 * Real.pi) - 1) = 0 := by linear_combination hsum
  have hsq1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hsq2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hcos : Real.cos (Real.sqrt 2 * Real.pi) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  exact (mul_ne_zero (Real.exp_pos _).ne' (by linarith)) hfac

private lemma ex1_reducedEq_of_formal {c00 : ℂ} {ψ' : HahnSeries ExpKey ℂ}
    (hsol : evalQDiffEq ex1F ex1Q (c00 • zPow I + zPow I * ψ') = 0) :
    applyLinearOp (Polynomial.X * (Polynomial.X - 1)) ex1Q 0 ψ' =
      evalGFPSReducedRHS ex1Q ex1Alpha (ex1ReducedPoly c00) ψ' := by
  have hL : applyLinearOp (Polynomial.X * (Polynomial.X - 1)) ex1Q 0 ψ' =
      dilatationPow ex1Q 2 ψ' - dilatationPow ex1Q 1 ψ' := by
    ext e; rw [applyLinearOp_coeff, HahnSeries.coeff_sub, dilatationPow_coeff, dilatationPow_coeff]
    simp [qPow_zero]; ring
  have hR : evalGFPSReducedRHS ex1Q ex1Alpha (ex1ReducedPoly c00) ψ' =
      -zPow (1 - I) - zPow (1 + I) * (HahnSeries.C c00 + ψ') ^ 2 := by
    rw [evalGFPSReducedRHS_def, ex1ReducedPoly_def]
    simp only [map_sub, map_neg, map_mul, map_pow, map_add, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Sum.elim_inl, Sum.elim_inr, ex1Alpha_zero, ex1Alpha_one,
      Fin.val_zero, dilatationPow_zero]; rfl
  have hq2 : qPow ex1Q I ^ 2 = qPow ex1Q (2 * I) := by rw [← qPow_nat_mul]; norm_num
  have hz1 : zSeries = zPow I * zPow (1 - I) := by rw [zSeries_def, ← zPow_add]; congr 1; ring
  have hz2 : zSeries * zPow I ^ 2 = zPow I * zPow (1 + I) := by
    rw [zSeries_def, sq, ← zPow_add, ← zPow_add, ← zPow_add]; congr 1; ring
  have hC : ∀ k, dilatationPow ex1Q k (HahnSeries.C c00 + ψ') =
      HahnSeries.C c00 + dilatationPow ex1Q k ψ' := fun k => by
    ext e; rw [map_add, HahnSeries.coeff_add, HahnSeries.coeff_add, dilatationPow_coeff,
      HahnSeries.C_apply, HahnSeries.coeff_single]; split_ifs with h
    · subst h; rw [ofExpKey_zero, qPow_zero, one_pow, one_mul]
    · simp
  rw [evalQDiffEq_def, ex1F_def] at hsol
  simp only [map_add, map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C] at hsol
  simp only [qDiffArgs_some, qDiffArgs_none, Fin.val_zero, Fin.val_one, Fin.val_two,
    dilatationPow_zero] at hsol
  change dilatationPow ex1Q 2 (c00 • zPow I + zPow I * ψ') -
      HahnSeries.C (qPow ex1Q I) * dilatationPow ex1Q 1 (c00 • zPow I + zPow I * ψ') +
      HahnSeries.C (qPow ex1Q (2 * I)) * zSeries * (1 + (c00 • zPow I + zPow I * ψ') ^ 2) = 0
    at hsol
  rw [show c00 • zPow I + zPow I * ψ' = zPow I * (HahnSeries.C c00 + ψ') by
      rw [mul_add, ← HahnSeries.C_mul_eq_smul, mul_comm (zPow I) (HahnSeries.C c00)],
    dilatationPow_zPow_mul, dilatationPow_zPow_mul, hC 2, hC 1, hq2, pow_one, mul_pow] at hsol
  have hfac : HahnSeries.C (qPow ex1Q (2 * I)) * zPow I *
      (dilatationPow ex1Q 2 ψ' - dilatationPow ex1Q 1 ψ' -
        (-zPow (1 - I) - zPow (1 + I) * (HahnSeries.C c00 + ψ') ^ 2)) = 0 := by
    have hCC : (HahnSeries.C (qPow ex1Q I) : HahnSeries ExpKey ℂ) * HahnSeries.C (qPow ex1Q I) =
        HahnSeries.C (qPow ex1Q (2 * I)) := by rw [← map_mul, ← sq, hq2]
    linear_combination hsol + hCC * (zPow I * (HahnSeries.C c00 + dilatationPow ex1Q 1 ψ')) -
      HahnSeries.C (qPow ex1Q (2 * I)) * hz1 -
      HahnSeries.C (qPow ex1Q (2 * I)) * hz2 * (HahnSeries.C c00 + ψ') ^ 2
  have hmul := congr_arg (fun s : HahnSeries ExpKey ℂ =>
      zPow (-I) * HahnSeries.C (qPow ex1Q (2 * I))⁻¹ * s) hfac
  have hinv : zPow (-I) * HahnSeries.C (qPow ex1Q (2 * I))⁻¹ *
      (HahnSeries.C (qPow ex1Q (2 * I)) * zPow I) = 1 := by
    rw [show zPow (-I) * HahnSeries.C (qPow ex1Q (2 * I))⁻¹ *
        (HahnSeries.C (qPow ex1Q (2 * I)) * zPow I) =
        (HahnSeries.C (qPow ex1Q (2 * I))⁻¹ * HahnSeries.C (qPow ex1Q (2 * I))) *
          (zPow (-I) * zPow I) by ring,
      ← map_mul, inv_mul_cancel₀ (qPow_ne_zero _ _), map_one, ← zPow_add, neg_add_cancel,
      zPow_zero, mul_one]
  rw [mul_zero, ← mul_assoc, hinv, one_mul] at hmul
  rw [hL, hR]; exact sub_eq_zero.mp hmul

/-- Uniqueness of the formal solution tail `ψ'` in Example 1 under non-resonance along its
support. -/
theorem ex1Psi_unique {c00 : ℂ} {ψ' : HahnSeries ExpKey ℂ}
    (hψ'_gfps : IsGFPS ψ') (hψ'_pos : ∀ e ∈ ψ'.support, 0 < (ofExpKey e).re)
    (hsol : IsFormalSolution ex1F ex1Q (c00 • zPow I + zPow I * ψ'))
    (hnores : ∀ e ∈ ψ'.support, ex1L.eval (qPow ex1Q I * qPow ex1Q (ofExpKey e)) ≠ 0) :
    ψ' = ex1Psi c00 := by
  have hα : ∀ i : Fin 2, 0 < (ex1Alpha i).re := fun i => by fin_cases i <;> simp
  have h2_gfps : IsGFPS (ex1Psi c00) := isGFPS_mkGFPS _ _
  have h2_semi : ∀ e ∈ (ex1Psi c00).support,
      ∃ m : Fin 2 →₀ ℕ, m ≠ 0 ∧ multiDot m ex1Alpha = ofExpKey e := fun e he => by
    obtain ⟨m, hm⟩ : ∃ m : Fin 2 →₀ ℕ, multiDot m ex1Alpha = ofExpKey e := by
      by_contra h; exact he (ex1Embed_coeff_of_not_mem _ h)
    have hm_ne : m ≠ 0 := by
      rintro rfl; rw [multiDot_zero] at hm
      have he0 : e = toExpKey 0 := by rw [hm, toExpKey_ofExpKey]
      have h0_eq : toExpKey (0 : ℂ) = toExpKey (multiDot (0 : Fin 2 →₀ ℕ) ex1Alpha) := by
        simp [multiDot_zero]
      have hcoeff : (ex1Psi c00).coeff e = 0 := by
        rw [he0, h0_eq, ex1Psi, ex1Embed_coeff_of_eq,
          MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
          ((isReducedSolution_iff ..).mp (ex1ReducedSol_spec c00)).1]
      exact he hcoeff
    exact ⟨m, hm_ne, hm⟩
  have h2_pos : ∀ e ∈ (ex1Psi c00).support, 0 < (ofExpKey e).re := fun e he => by
    obtain ⟨m, hm, hme⟩ := h2_semi e he
    rw [← hme, ex1_multiDot_re]; exact Nat.cast_pos.mpr (multiDeg_pos_iff.mpr hm)
  have hsol₂ := ex1_reducedEq_of_formal ((isFormalSolution_iff ..).mp
    (ex1Phi_isFormalSolution c00)).2
  refine gfps_reduced_unique (ex1ReducedPoly_admissible c00) hα hψ'_gfps h2_gfps hψ'_pos h2_pos
    (ex1_reducedEq_of_formal ((isFormalSolution_iff ..).mp hsol).2) hsol₂ fun e he => ?_
  rw [qPow_zero, one_mul]; rw [sub_eq_add_neg] at he
  rcases HahnSeries.support_add_subset _ _ he with h1 | h2
  · have hn := hnores e h1
    intro h0; apply hn; rw [ex1L_def, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one,
      mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact absurd h0 (qPow_ne_zero _ _)
    · rw [sub_eq_zero] at h0; simp [h0]
  · rw [HahnSeries.support_neg] at h2; obtain ⟨m, hm, hme⟩ := h2_semi e h2
    rw [← hme, ← qProd_eq_qPow]; exact ex1_reduced_nonres m hm

/-- Uniqueness of the formal solution tail `ψ'` in Example 1 when supported in the semigroup
generated by $(1 + \mathrm{i}, 1 - \mathrm{i})$. -/
theorem ex1Psi_unique_of_semigroup {c00 : ℂ} {ψ' : HahnSeries ExpKey ℂ}
    (hψ'_gfps : IsGFPS ψ') (hψ'_pos : ∀ e ∈ ψ'.support, 0 < (ofExpKey e).re)
    (hsol : IsFormalSolution ex1F ex1Q (c00 • zPow I + zPow I * ψ'))
    (hsupp : ∀ e ∈ ψ'.support, ∃ m : Fin 2 →₀ ℕ, multiDot m ex1Alpha = ofExpKey e) :
    ψ' = ex1Psi c00 := by
  refine ex1Psi_unique hψ'_gfps hψ'_pos hsol fun e he => ?_
  obtain ⟨m, hm⟩ := hsupp e he
  have hm_ne : m ≠ 0 := by
    rintro rfl; rw [multiDot_zero] at hm
    have hpos := hψ'_pos e he; rw [← hm, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  have hnr := ex1_reduced_nonres m hm_ne
  intro h0; apply hnr
  rw [ex1L_def, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact absurd h0 (mul_ne_zero (qPow_ne_zero _ _) (qPow_ne_zero _ _))
  · have hq1 : qPow ex1Q (ofExpKey e) = 1 :=
      mul_left_cancel₀ (qPow_ne_zero ex1Q I) (by simpa [sub_eq_zero] using h0)
    rw [← hm, ← qProd_eq_qPow] at hq1; simp [hq1]

end

end Papers.arxiv_2209_09365
