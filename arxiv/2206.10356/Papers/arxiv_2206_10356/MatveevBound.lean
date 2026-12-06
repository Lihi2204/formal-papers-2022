module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elchin Hasanalizade, "Sums of Fibonacci
   numbers close to a power of 2", arXiv:2206.10356, https://arxiv.org/abs/2206.10356. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10356.Defs

import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
import PaperLib.NumberTheory.Zsqrtd.PellUnitHeight
import PaperLib.NumberTheory.Height.PolyEval
import TauCeti.NumberTheory.Height.NumberField
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Matveev Linear-Form Bounds

This module proves `(a : ℝ) < 4.5e28` and `(n : ℝ) < 6.6e28` for Fibonacci-sum solutions with
`n > 250` via two applications of Matveev's linear-forms bound over `ℚ(√5)` (`eq9_bound`,
`lambda1_ne_zero`, `matveev_bound_eq12`, `eq13_bound`, `lambda2_ne_zero`,
`matveev_bound_min_lt`, `a_lt_45e28_and_n_lt_66e28`), plus the single-Fibonacci Matveev bound
(`single_fib_bound_of_gt_250`, `abs_single_fib_linear_pos`, `single_fib_close_approx`) for
`|F_k - 2^b| < 2^(b/2)`.

## Source correspondence

Formalizes Section 3.1 (`\eqref{Eq8}`–`\eqref{Eq14}`) of Elchin Hasanalizade, *Sums of Fibonacci
numbers close to a power of 2*, `arXiv:2206.10356`, plus the single-Fibonacci bound needed to rule
out `m = n` and `m = n - 1` without extra axioms.
-/

public section

namespace Papers.arxiv_2206_10356

section PrivateHelpers

open IntermediateField Polynomial

/-! ### Quadratic Field `ℚ(√5)`, Conjugation, and Weil Height Estimates -/

private noncomputable abbrev QSqrt5 : IntermediateField ℚ ℝ := ℚ⟮Real.goldenRatio⟯

private lemma finiteDimensional_QSqrt5 : FiniteDimensional ℚ QSqrt5 :=
  IntermediateField.adjoin.finiteDimensional Pell.isIntegral_int_goldenRatio.tower_top

private lemma finrank_QSqrt5 : Module.finrank ℚ QSqrt5 = 2 := Pell.finrank_adjoin_goldenRatio

private noncomputable def phiE : QSqrt5 := IntermediateField.AdjoinSimple.gen ℚ Real.goldenRatio

private lemma coe_phiE : (phiE : ℝ) = Real.goldenRatio :=
  IntermediateField.AdjoinSimple.coe_gen ℚ Real.goldenRatio

private lemma coe_phiE_pow (n : ℕ) : ((phiE ^ n : QSqrt5) : ℝ) = Real.goldenRatio ^ n := by
  rw [IntermediateField.coe_pow, coe_phiE]

private noncomputable def sqrt5E : QSqrt5 := 2 * phiE - 1

private lemma coe_sqrt5E : (sqrt5E : ℝ) = Real.sqrt 5 := by
  rw [sqrt5E, ← IntermediateField.coe_val]
  simp only [map_sub, map_mul, map_ofNat, map_one, IntermediateField.coe_val,
    coe_phiE, Real.goldenRatio]; ring

private lemma minpoly_goldenRatio : minpoly ℚ Real.goldenRatio = X ^ 2 - X - 1 := by
  have hphi : IsIntegral ℚ Real.goldenRatio := Pell.isIntegral_int_goldenRatio.tower_top
  have hfin : (minpoly ℚ Real.goldenRatio).natDegree = 2 := by
    rw [← IntermediateField.adjoin.finrank hphi, Pell.finrank_adjoin_goldenRatio]
  have hdvd := minpoly.dvd ℚ Real.goldenRatio
    (by simp [Real.goldenRatio_sq] : Polynomial.aeval Real.goldenRatio (X ^ 2 - X - 1 : ℚ[X]) = 0)
  have hdeg : (X ^ 2 - X - 1 : ℚ[X]).natDegree ≤ (minpoly ℚ Real.goldenRatio).natDegree := by
    rw [hfin]; compute_degree!
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic hphi) (by monicity!) hdvd hdeg).symm

private noncomputable def sigmaConj : QSqrt5 →ₐ[ℚ] ℝ :=
  have hphi : IsIntegral ℚ Real.goldenRatio := Pell.isIntegral_int_goldenRatio.tower_top
  have hroot : Real.goldenConj ∈ (minpoly ℚ Real.goldenRatio).aroots ℝ := by
    rw [Polynomial.mem_aroots]
    exact ⟨minpoly.ne_zero hphi, by rw [minpoly_goldenRatio]; simp [Real.goldenConj_sq]⟩
  (IntermediateField.algHomAdjoinIntegralEquiv ℚ hphi).symm ⟨Real.goldenConj, hroot⟩

private lemma sigmaConj_phiE : sigmaConj phiE = Real.goldenConj :=
  IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ
    Pell.isIntegral_int_goldenRatio.tower_top _

private lemma sigmaConj_sqrt5E : sigmaConj sqrt5E = -Real.sqrt 5 := by
  rw [sqrt5E, map_sub, map_mul, map_ofNat, map_one, sigmaConj_phiE, Real.goldenConj]; ring

private lemma abs_goldenConj_eq : |Real.goldenConj| = Real.goldenRatio⁻¹ := by
  have hpsi : Real.goldenConj = -Real.goldenRatio⁻¹ := by linarith [Real.inv_goldenRatio]
  rw [hpsi, abs_neg, abs_of_pos (inv_pos.mpr Real.goldenRatio_pos)]

private lemma inv_goldenRatio_sq_lt : (Real.goldenRatio⁻¹) ^ 2 < 1 / 2.617 := by
  rw [inv_pow, one_div]; exact inv_strictAnti₀ (by norm_num) (by nlinarith [goldenRatio_gt])

private lemma log_sqrt_five : Real.log (Real.sqrt 5) = Real.log 5 / 2 := by
  rw [Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]; ring

private lemma absLogHeight_sqrt_five :
    NumberField.absLogHeight₁ (Real.sqrt 5) = Real.log 5 / 2 := by
  have h2 := NumberField.absLogHeight₁_pow (Real.sqrt 5) 2
  rw [Real.sq_sqrt (by norm_num), show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
    NumberField.absLogHeight₁_natCast] at h2
  norm_num at h2; linarith

private lemma max_absLogHeight_sqrt5 :
    max (2 * NumberField.absLogHeight₁ (sqrt5E : ℝ))
      (max |Real.log (sqrt5E : ℝ)| 0.16) ≤ 1.7 := by
  rw [coe_sqrt5E, abs_of_nonneg (Real.log_nonneg (Real.one_le_sqrt.mpr (by norm_num)))]
  exact max_le (by rw [absLogHeight_sqrt_five]; linarith [Real.log_five_lt_d9])
    (max_le (by linarith [log_sqrt_five, Real.log_five_lt_d9]) (by norm_num))

private lemma absLogHeight_coe (x : QSqrt5) :
    NumberField.absLogHeight₁ (x : ℝ) = NumberField.absLogHeight₁ x :=
  NumberField.absLogHeight₁_map QSqrt5.val.toRingHom x

private noncomputable def gamma3E (n m : ℕ) : QSqrt5 := (1 + phiE ^ ((m : ℤ) - n)) * sqrt5E⁻¹

private lemma coe_gamma3E (n m : ℕ) :
    (gamma3E n m : ℝ) = (1 + Real.goldenRatio ^ ((m : ℤ) - n)) / Real.sqrt 5 := by
  rw [gamma3E, ← IntermediateField.coe_val]
  simp only [map_mul, map_add, map_one, map_inv₀, map_zpow₀, IntermediateField.coe_val,
    coe_phiE, coe_sqrt5E, div_eq_mul_inv]

private lemma two_mul_absLogHeight_gamma3 {n m : ℕ} (hmn : m ≤ n) :
    2 * NumberField.absLogHeight₁ ((1 + Real.goldenRatio ^ ((m : ℤ) - n)) / Real.sqrt 5) <
      3 + ((n : ℝ) - m) * Real.log Real.goldenRatio := by
  have := finiteDimensional_QSqrt5; have := Algebra.IsAlgebraic.of_finite ℚ QSqrt5
  rw [← coe_gamma3E n m, absLogHeight_coe]
  have hmul := NumberField.absLogHeight₁_mul_le_of_isAlgebraic (1 + phiE ^ ((m : ℤ) - n)) sqrt5E⁻¹
  have hadd := NumberField.absLogHeight₁_add_le_of_isAlgebraic (1 : QSqrt5) (phiE ^ ((m : ℤ) - n))
  have hpow : NumberField.absLogHeight₁ (phiE ^ ((m : ℤ) - n)) =
      ((n : ℝ) - m) * (Real.log Real.goldenRatio / 2) := by
    rw [show (m : ℤ) - n = -((n - m : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      NumberField.absLogHeight₁_inv, NumberField.absLogHeight₁_pow, ← absLogHeight_coe,
      coe_phiE, Pell.absLogHeight₁_goldenRatio, Nat.cast_sub hmn]
  have hsqrt : NumberField.absLogHeight₁ sqrt5E⁻¹ = Real.log 5 / 2 := by
    rw [NumberField.absLogHeight₁_inv, ← absLogHeight_coe, coe_sqrt5E, absLogHeight_sqrt_five]
  rw [NumberField.absLogHeight₁_one, add_zero, hpow] at hadd
  change NumberField.absLogHeight₁ (gamma3E n m) ≤ _ at hmul
  linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

private lemma abs_log_gamma3_lt_one {n m : ℕ} (hmn : m ≤ n) :
    |Real.log ((1 + Real.goldenRatio ^ ((m : ℤ) - n)) / Real.sqrt 5)| < 1 := by
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hzp_pos : 0 < Real.goldenRatio ^ ((m : ℤ) - n) := zpow_pos Real.goldenRatio_pos _
  have hzp_le1 := zpow_le_one_of_nonpos₀ Real.one_lt_goldenRatio.le (by omega : (m : ℤ) - n ≤ 0)
  have hlt1 : (1 + Real.goldenRatio ^ ((m : ℤ) - n)) / Real.sqrt 5 < 1 :=
    (div_lt_one hsqrt_pos).mpr (by linarith [sqrt_five_gt])
  rw [abs_of_neg (Real.log_neg (div_pos (by linarith) hsqrt_pos) hlt1), neg_lt]
  have h1 := Real.log_lt_log (inv_pos.mpr hsqrt_pos)
    (by rw [← one_div]; exact div_lt_div_of_pos_right (lt_add_of_pos_right 1 hzp_pos) hsqrt_pos)
  rw [Real.log_inv] at h1; linarith [log_sqrt_five, Real.log_five_lt_d9]

private lemma matveevLowerBoundRHS_three_lt {n : ℕ} (hn : 4 ≤ n) {A₂ : ℝ} (hA₂ : 0 < A₂) :
    PaperLib.Real.matveevLowerBoundRHS 3 2 (n : ℝ) ![1.4, 0.5, A₂] <
      1.358e12 * Real.log n * A₂ := by
  rw [PaperLib.Real.matveevLowerBoundRHS_def, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h3pow : ((3 : ℕ) : ℝ) ^ (4.5 : ℝ) = 81 * Real.sqrt 3 := by
    rw [Nat.cast_ofNat, show (4.5 : ℝ) = (4 : ℕ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow]; norm_num
  have hsqrt3 : Real.sqrt 3 < 1.73206 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlog_gt1 : 1 < Real.log n := (Real.log_exp 1).symm ▸ Real.log_lt_log (Real.exp_pos 1)
    (by linarith [Real.exp_one_lt_three, show (4 : ℝ) ≤ n by exact_mod_cast hn])
  have hcoeff : 1.4 * 30 ^ 6 * (81 * Real.sqrt 3) * 4 * (1 + Real.log 2) * 0.7 < 0.679e12 := by
    have : 1.4 * 30 ^ 6 * (81 * Real.sqrt 3) * 4 * (1 + Real.log 2) * 0.7 <
        1.4 * 30 ^ 6 * (81 * 1.73206) * 4 * 1.69315 * 0.7 := by
      gcongr; linarith [Real.log_two_lt_d9]
    linarith
  have hstep1 := mul_lt_mul' hcoeff.le (by linarith : 1 + Real.log n < 2 * Real.log n)
    (by linarith) (by norm_num)
  rw [h3pow, show 1.4 * 30 ^ (3 + 3) * (81 * Real.sqrt 3) * ((2 : ℕ) : ℝ) ^ 2 *
      (1 + Real.log ((2 : ℕ) : ℝ)) * (1 + Real.log n) * (1.4 * 0.5 * A₂) =
    (1.4 * 30 ^ 6 * (81 * Real.sqrt 3) * 4 * (1 + Real.log 2) * 0.7) *
      (1 + Real.log n) * A₂ by push_cast; ring]
  nlinarith

private lemma matveev_qsqrt5_bound {n : ℕ} (hn : 4 ≤ n) (γ₂ : QSqrt5)
    (b : Fin 3 → ℤ) (A₂ C ρ x : ℝ) (hγ₂_pos : 0 < (γ₂ : ℝ))
    (hΛ : (2 : ℝ) ^ b 0 * Real.goldenRatio ^ b 1 * (γ₂ : ℝ) ^ b 2 - 1 ≠ 0)
    (hB : ∀ i : Fin 3, |(b i : ℝ)| ≤ (n : ℝ)) (hA₂_pos : 0 < A₂)
    (hA₂ : max (2 * NumberField.absLogHeight₁ (γ₂ : ℝ)) (max |Real.log (γ₂ : ℝ)| 0.16) ≤ A₂)
    (hC : 0 < C) (hρ : 0 < ρ)
    (hub : |(2 : ℝ) ^ b 0 * Real.goldenRatio ^ b 1 * (γ₂ : ℝ) ^ b 2 - 1| ≤ C * ρ ^ (-x)) :
    x * Real.log ρ - Real.log C < 1.358e12 * Real.log n * A₂ := by
  have : FiniteDimensional ℚ QSqrt5 := finiteDimensional_QSqrt5
  let γE : Fin 3 → QSqrt5 := ![2, phiE, γ₂]; let A : Fin 3 → ℝ := ![1.4, 0.5, A₂]
  have hcoe2 : ((2 : QSqrt5) : ℝ) = 2 := by change (QSqrt5.val 2 : ℝ) = 2; rw [map_ofNat]
  have hγ_pos : ∀ i : Fin 3, 0 < (γE i : ℝ) := by
    intro i; fin_cases i <;> dsimp [γE] <;>
      first | exact hcoe2 ▸ two_pos | exact coe_phiE ▸ Real.goldenRatio_pos | exact hγ₂_pos
  have hΛ_eq : PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γE i : ℝ)) =
      (2 : ℝ) ^ b 0 * Real.goldenRatio ^ b 1 * (γ₂ : ℝ) ^ b 2 - 1 := by
    rw [PaperLib.Real.mulLinearFormSubOne_def, Fin.prod_univ_three]; dsimp [γE]
    rw [hcoe2, coe_phiE, mul_assoc]
  have hA : ∀ i : Fin 3, max ((Module.finrank ℚ QSqrt5 : ℝ) *
      NumberField.absLogHeight₁ (γE i : ℝ)) (max |Real.log (γE i : ℝ)| 0.16) ≤ A i := by
    intro i; rw [finrank_QSqrt5, Nat.cast_ofNat]; fin_cases i <;> dsimp [γE, A]
    · rw [hcoe2, abs_of_nonneg (Real.log_nonneg one_le_two),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, NumberField.absLogHeight₁_natCast]
      refine max_le ?_ (max_le ?_ (by norm_num)) <;> linarith [Real.log_two_lt_d9]
    · rw [coe_phiE, abs_of_nonneg (Real.log_nonneg Real.one_lt_goldenRatio.le),
        Pell.absLogHeight₁_goldenRatio]
      refine max_le ?_ (max_le ?_ (by norm_num)) <;> linarith [log_goldenRatio_lt]
    · exact hA₂
  have hmat := PaperLib.Real.mul_log_sub_log_lt_of_matveev QSqrt5 hγ_pos (hΛ_eq ▸ hΛ) hB hA hC hρ
    (hΛ_eq ▸ hub)
  rw [finrank_QSqrt5] at hmat; exact hmat.trans (matveevLowerBoundRHS_three_lt hn hA₂_pos)

private lemma fin3_abs_cast_le {n : ℕ} (x y z : ℤ)
    (hx : -(n : ℤ) ≤ x ∧ x ≤ n) (hy : -(n : ℤ) ≤ y ∧ y ≤ n) (hz : -(n : ℤ) ≤ z ∧ z ≤ n) :
    ∀ i : Fin 3, |((![x, y, z] i : ℤ) : ℝ)| ≤ (n : ℝ) := by
  intro i; fin_cases i <;> exact_mod_cast abs_le.mpr (by first | exact hx | exact hy | exact hz)

private lemma abs_sigmaConj_lt_contradiction {a : ℕ} (rhs : QSqrt5)
    (heq : (2 : ℝ) ^ a * Real.sqrt 5 = (rhs : ℝ))
    (hlt : |sigmaConj rhs| < (rhs : ℝ)) : False := by
  have hE : (2 : QSqrt5) ^ a * sqrt5E = rhs := by
    apply Subtype.ext; rw [← IntermediateField.coe_val]
    simp only [map_mul, map_pow, map_ofNat, IntermediateField.coe_val, coe_sqrt5E, heq]
  have hconj := congrArg sigmaConj hE
  simp only [map_mul, map_pow, map_ofNat, sigmaConj_sqrt5E] at hconj
  have habs : (rhs : ℝ) = |sigmaConj rhs| := by
    rw [← heq, ← hconj, mul_neg, abs_neg, abs_of_pos (by positivity)]
  linarith

private lemma div_log2_038 : (-2 : ℝ) < Real.log 0.38 / Real.log 2 := by
  have h1 : Real.log ((2 : ℝ) ^ (-2 : ℤ)) < Real.log 0.38 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_zpow] at h1; rw [lt_div_iff₀ (Real.log_pos (by norm_num))]; simpa using h1

private lemma one_third_lt_two_rpow_half {a : ℕ} (ha : 1 ≤ a) :
    (1 : ℝ) / 3 < (2 : ℝ) ^ ((a : ℝ) / 2) := by
  have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (by linarith [show (1 : ℝ) ≤ (a : ℝ) by exact_mod_cast ha] : 1 / 2 ≤ (a : ℝ) / 2)
  rw [← Real.sqrt_eq_rpow] at h1
  linarith [show (1 : ℝ) / 3 < Real.sqrt 2 by rw [Real.lt_sqrt (by norm_num)]; norm_num]

private lemma abs_div_pow_two_sub_one_lt {X : ℝ} {a : ℕ}
    (h : |X / Real.sqrt 5 - (2 : ℝ) ^ a| < 2 * (2 : ℝ) ^ ((a : ℝ) / 2)) :
    |X / ((2 : ℝ) ^ a * Real.sqrt 5) - 1| < 2 * (2 : ℝ) ^ (-((a : ℝ) / 2)) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  calc |X / ((2 : ℝ) ^ a * Real.sqrt 5) - 1|
    _ = |(X / Real.sqrt 5 - (2 : ℝ) ^ a) / (2 : ℝ) ^ a| := by congr 1; field_simp
    _ = |X / Real.sqrt 5 - (2 : ℝ) ^ a| / (2 : ℝ) ^ a := by rw [abs_div, abs_of_pos hpos]
    _ < 2 * (2 : ℝ) ^ ((a : ℝ) / 2) / (2 : ℝ) ^ a := div_lt_div_of_pos_right h hpos
    _ = 2 * (2 : ℝ) ^ (-((a : ℝ) / 2)) := by
      rw [mul_div_assoc, ← Real.rpow_natCast (2 : ℝ) a, ← Real.rpow_sub (by norm_num),
        show (a : ℝ) / 2 - (a : ℝ) = -((a : ℝ) / 2) by ring]

private lemma a_lt_n_of_ge_four {n m a : ℕ} (hsol : IsFibSumCloseToPowTwo n m a) (hn : 4 ≤ n) :
    a < n := by
  have ha1 := ((isFibSumCloseToPowTwo_iff n m a).mp hsol).2.2.1
  by_cases ha : 2 ≤ a
  · have := a_lt_eq7 hsol (by omega) ha; have := log_goldenRatio_div_log_two_lt
    exact_mod_cast (show (a : ℝ) < n by nlinarith [show (4 : ℝ) ≤ n by exact_mod_cast hn])
  · omega

private lemma log_251_gt_five (n : ℕ) (hn : 250 < n) : 5 < Real.log n := by
  have h1 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num : 5 ≠ 0)
  rw [← Real.exp_nat_mul] at h1; norm_num at h1; rw [← Real.log_exp 5]
  exact Real.log_lt_log (Real.exp_pos 5)
    (by linarith [show (251 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])

private lemma log_div_fourth_bound {x X₀ : ℝ} (hX₀ : 0 < X₀) (hx : X₀ ≤ x) :
    let u := Real.sqrt (Real.sqrt (x / X₀)) - 1
    0 ≤ u ∧ x = X₀ * (u + 1) ^ 4 ∧ 1 + 4 * u + 6 * u ^ 2 ≤ (u + 1) ^ 4 ∧
      Real.log x ≤ Real.log X₀ + 4 * u := by
  set s := Real.sqrt (Real.sqrt (x / X₀))
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr ((one_le_div hX₀).mpr hx))
  have hs4 : s ^ 4 = x / X₀ := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg (by linarith) hX₀.le)]
  have hx_eq : x = X₀ * s ^ 4 := by rw [hs4]; field_simp [hX₀.ne']
  have hlog : Real.log x ≤ Real.log X₀ + 4 * (s - 1) := by
    rw [hx_eq, Real.log_mul hX₀.ne' (pow_ne_zero 4 (by linarith : s ≠ 0)), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < s); norm_num; linarith
  have hpoly : 1 + 4 * (s - 1) + 6 * (s - 1) ^ 2 ≤ ((s - 1) + 1) ^ 4 := by
    have : 0 ≤ 4 * (s - 1) ^ 3 + (s - 1) ^ 4 := by positivity [sub_nonneg.mpr hs1]
    linarith [show ((s - 1) + 1) ^ 4 =
      1 + 4 * (s - 1) + 6 * (s - 1) ^ 2 + (4 * (s - 1) ^ 3 + (s - 1) ^ 4) by ring]
  exact ⟨by linarith, by rw [sub_add_cancel]; exact hx_eq, hpoly, hlog⟩

end PrivateHelpers

/-! ### First Application of Matveev's Theorem -/

/-- Upper bound on the first multiplicative linear form for Fibonacci-sum solutions with
`n ≥ 4` and `m ≥ 2`. -/
theorem eq9_bound {n m a : ℕ} (hsol : IsFibSumCloseToPowTwo n m a)
    (hn : 4 ≤ n) (hm : 2 ≤ m) :
    |(Real.goldenRatio ^ n * (1 + Real.goldenRatio ^ ((m : ℤ) - n))) /
        ((2 : ℝ) ^ a * Real.sqrt 5) - 1| < (2 : ℝ) ^ (-((a : ℝ) / 2) + 1) := by
  rw [isFibSumCloseToPowTwo_iff, isCloseToPowTwo_iff] at hsol; obtain ⟨_, _, ha1, hclose⟩ := hsol
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hpsi_n : |Real.goldenConj| ^ n ≤ (Real.goldenRatio⁻¹) ^ 4 := abs_goldenConj_eq ▸
    pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le hn
  have hpsi_m : |Real.goldenConj| ^ m ≤ (Real.goldenRatio⁻¹) ^ 2 := abs_goldenConj_eq ▸
    pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le hm
  have hinv2 := inv_goldenRatio_sq_lt
  have hinv4 : (Real.goldenRatio⁻¹) ^ 4 < 1 / 6.85 := by
    rw [inv_pow, one_div]; exact inv_strictAnti₀ (by norm_num)
      (by have := pow_lt_pow_left₀ goldenRatio_gt (by norm_num) (by norm_num : 4 ≠ 0); linarith)
  have htail : |Real.goldenConj ^ n + Real.goldenConj ^ m| / Real.sqrt 5 < 1 / 3 := by
    have htri := abs_add_le (Real.goldenConj ^ n) (Real.goldenConj ^ m)
    rw [abs_pow, abs_pow] at htri; rw [div_lt_iff₀ hsqrt_pos]; linarith [sqrt_five_gt]
  have hdiff : |(Real.goldenRatio ^ n * (1 + Real.goldenRatio ^ ((m : ℤ) - n))) / Real.sqrt 5 -
      (2 : ℝ) ^ a| < 2 * (2 : ℝ) ^ ((a : ℝ) / 2) := by
    rw [show (Real.goldenRatio ^ n * (1 + Real.goldenRatio ^ ((m : ℤ) - n))) / Real.sqrt 5 -
        (2 : ℝ) ^ a = (Real.goldenConj ^ n + Real.goldenConj ^ m) / Real.sqrt 5 +
          (((Nat.fib n : ℝ) + (Nat.fib m : ℝ)) - (2 : ℝ) ^ a) by
      rw [mul_add, mul_one, ← zpow_natCast Real.goldenRatio n,
        ← zpow_add₀ Real.goldenRatio_ne_zero, add_sub_cancel, zpow_natCast, zpow_natCast,
        Real.coe_fib_eq n, Real.coe_fib_eq m]; ring]
    have htri := abs_add_le ((Real.goldenConj ^ n + Real.goldenConj ^ m) / Real.sqrt 5)
      (((Nat.fib n : ℝ) + (Nat.fib m : ℝ)) - (2 : ℝ) ^ a)
    rw [abs_div, abs_of_pos hsqrt_pos] at htri; push_cast at hclose
    linarith [one_third_lt_two_rpow_half ha1]
  exact (abs_div_pow_two_sub_one_lt hdiff).trans_eq
    (by rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm])

/-- Nonvanishing of the first linear form in logarithms `Λ₁ ≠ 0` for `n ≥ 1`. -/
theorem lambda1_ne_zero {n m a : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (-(a : ℤ)) * Real.goldenRatio ^ n *
        ((1 + Real.goldenRatio ^ ((m : ℤ) - n)) / Real.sqrt 5) - 1 ≠ 0 := by
  intro hzero
  have h2 : Real.goldenRatio ^ n * (1 + Real.goldenRatio ^ ((m : ℤ) - n)) =
      (2 : ℝ) ^ a * Real.sqrt 5 := by
    have h1 := sub_eq_zero.mp hzero; rw [zpow_neg, zpow_natCast] at h1
    obtain ⟨h2a, hs5⟩ : (2 : ℝ) ^ a ≠ 0 ∧ Real.sqrt 5 ≠ 0 := ⟨by positivity, by positivity⟩
    field_simp at h1; linarith
  rw [mul_add, mul_one, ← zpow_natCast Real.goldenRatio n,
    ← zpow_add₀ Real.goldenRatio_ne_zero, add_sub_cancel, zpow_natCast, zpow_natCast] at h2
  have heq : (2 : ℝ) ^ a * Real.sqrt 5 = ((phiE ^ n + phiE ^ m : QSqrt5) : ℝ) := by
    rw [IntermediateField.coe_add, coe_phiE_pow, coe_phiE_pow, h2]
  have hlt : |sigmaConj (phiE ^ n + phiE ^ m)| < ((phiE ^ n + phiE ^ m : QSqrt5) : ℝ) := by
    rw [IntermediateField.coe_add, coe_phiE_pow, coe_phiE_pow, map_add, map_pow, map_pow,
      sigmaConj_phiE]
    have hψ : |Real.goldenConj| < 1 :=
      abs_goldenConj_eq ▸ inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
    linarith [abs_add_le (Real.goldenConj ^ n) (Real.goldenConj ^ m),
      abs_pow Real.goldenConj n, abs_pow Real.goldenConj m,
      pow_lt_one₀ (abs_nonneg _) hψ (by omega : n ≠ 0),
      pow_le_one₀ (abs_nonneg _) hψ.le (n := m),
      one_lt_pow₀ Real.one_lt_goldenRatio (by omega : n ≠ 0),
      one_le_pow₀ Real.one_lt_goldenRatio.le (n := m)]
  exact abs_sigmaConj_lt_contradiction (phiE ^ n + phiE ^ m) heq hlt

/-- First Matveev bound: `((a / 2) - 1) * log 2 < 1.4e12 * log n * (3 + (n - m) * log φ)`
for Fibonacci-sum solutions with `n ≥ 4` and `m ≥ 2`. -/
theorem matveev_bound_eq12 {n m a : ℕ} (hsol : IsFibSumCloseToPowTwo n m a)
    (hn : 4 ≤ n) (hm : 2 ≤ m) :
    ((a : ℝ) / 2 - 1) * Real.log 2 <
      1.4e12 * Real.log n * (3 + ((n : ℝ) - m) * Real.log Real.goldenRatio) := by
  have hmn : m ≤ n := ((isFibSumCloseToPowTwo_iff n m a).mp hsol).2.1
  have han : a < n := a_lt_n_of_ge_four hsol hn
  have hγ₂_pos : 0 < (gamma3E n m : ℝ) := by rw [coe_gamma3E]; positivity
  have hΛ : (2 : ℝ) ^ (-(a : ℤ)) * Real.goldenRatio ^ (n : ℤ) *
      (gamma3E n m : ℝ) ^ (1 : ℤ) - 1 ≠ 0 := by
    rw [coe_gamma3E, zpow_natCast, zpow_one]; exact lambda1_ne_zero (by omega)
  have hB := fin3_abs_cast_le (n := n) (-(a : ℤ)) n 1 (by omega) (by omega) (by omega)
  have hnm_nn : 0 ≤ ((n : ℝ) - m) * Real.log Real.goldenRatio := mul_nonneg
    (sub_nonneg.mpr (by exact_mod_cast hmn)) (Real.log_nonneg Real.one_lt_goldenRatio.le)
  have hA₂ : max (2 * NumberField.absLogHeight₁ (gamma3E n m : ℝ))
      (max |Real.log (gamma3E n m : ℝ)| 0.16) ≤
      3 + ((n : ℝ) - m) * Real.log Real.goldenRatio := by
    rw [coe_gamma3E]; exact max_le (two_mul_absLogHeight_gamma3 hmn).le
      (max_le (by linarith [abs_log_gamma3_lt_one hmn]) (by linarith))
  have hub : |(2 : ℝ) ^ (-(a : ℤ)) * Real.goldenRatio ^ (n : ℤ) *
      (gamma3E n m : ℝ) ^ (1 : ℤ) - 1| ≤ 2 * (2 : ℝ) ^ (-((a : ℝ) / 2)) := by
    rw [show (2 : ℝ) ^ (-(a : ℤ)) * Real.goldenRatio ^ (n : ℤ) * (gamma3E n m : ℝ) ^ (1 : ℤ) -
        1 = (Real.goldenRatio ^ n * (1 + Real.goldenRatio ^ ((m : ℤ) - n))) /
          ((2 : ℝ) ^ a * Real.sqrt 5) - 1 by
        rw [coe_gamma3E, zpow_natCast, zpow_one, zpow_neg, zpow_natCast]; ring,
      show 2 * (2 : ℝ) ^ (-((a : ℝ) / 2)) = (2 : ℝ) ^ (-((a : ℝ) / 2) + 1) by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring]
    exact (eq9_bound hsol hn hm).le
  have hmat := matveev_qsqrt5_bound hn (gamma3E n m) ![-(a : ℤ), (n : ℤ), 1]
    (3 + ((n : ℝ) - m) * Real.log Real.goldenRatio) 2 2 ((a : ℝ) / 2)
    hγ₂_pos hΛ hB (by linarith) hA₂ (by norm_num) (by norm_num) hub
  have : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n)); nlinarith

/-! ### Second Application of Matveev's Theorem -/

/-- Upper bound on the second multiplicative linear form for Fibonacci-sum solutions with
`n > 250` and `m ≥ 2`. -/
theorem eq13_bound {n m a : ℕ} (hsol : IsFibSumCloseToPowTwo n m a)
    (hn : 250 < n) (hm : 2 ≤ m) :
    |(2 : ℝ) ^ a * Real.goldenRatio ^ (-(n : ℤ)) * Real.sqrt 5 - 1| <
      (3 * Real.sqrt 5 / 2) *
        max (Real.goldenRatio ^ ((m : ℤ) - n)) (Real.goldenRatio ^ ((a : ℤ) - n)) := by
  have ha170 : 170 ≤ a := two_le_a_of_gt_250 hsol hn
  rw [isFibSumCloseToPowTwo_iff, isCloseToPowTwo_iff] at hsol; obtain ⟨_, _, _, hclose⟩ := hsol
  have hphi_pos := Real.goldenRatio_pos; have hphi_ne := Real.goldenRatio_ne_zero
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hdiff : |Real.goldenRatio ^ n / Real.sqrt 5 - (2 : ℝ) ^ a| <
      (2 : ℝ) ^ ((a : ℝ) / 2) + |Real.goldenConj| ^ n / Real.sqrt 5 + (Nat.fib m : ℝ) := by
    rw [show Real.goldenRatio ^ n / Real.sqrt 5 - (2 : ℝ) ^ a =
        (Real.goldenConj ^ n / Real.sqrt 5 - (Nat.fib m : ℝ)) +
          (((Nat.fib n : ℝ) + (Nat.fib m : ℝ)) - (2 : ℝ) ^ a) by rw [Real.coe_fib_eq n]; ring]
    have h2 := abs_add_le (Real.goldenConj ^ n / Real.sqrt 5) (-(Nat.fib m : ℝ))
    rw [← sub_eq_add_neg, abs_neg, abs_div, abs_pow, abs_of_pos hsqrt_pos,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.fib m))] at h2
    push_cast at hclose
    linarith [abs_add_le (Real.goldenConj ^ n / Real.sqrt 5 - (Nat.fib m : ℝ))
      (((Nat.fib n : ℝ) + (Nat.fib m : ℝ)) - (2 : ℝ) ^ a)]
  have hscale_pos : 0 < Real.sqrt 5 * Real.goldenRatio ^ (-(n : ℤ)) :=
    mul_pos hsqrt_pos (zpow_pos hphi_pos _)
  have hscaled := mul_lt_mul_of_pos_right hdiff hscale_pos
  rw [← abs_of_pos hscale_pos, ← abs_mul, abs_of_pos hscale_pos,
    show (Real.goldenRatio ^ n / Real.sqrt 5 - (2 : ℝ) ^ a) *
        (Real.sqrt 5 * Real.goldenRatio ^ (-(n : ℤ))) =
        1 - (2 : ℝ) ^ a * Real.goldenRatio ^ (-(n : ℤ)) * Real.sqrt 5 by
      rw [zpow_neg, zpow_natCast]; field_simp [hsqrt_pos.ne', (pow_pos hphi_pos n).ne'],
    abs_sub_comm] at hscaled
  set M := max (Real.goldenRatio ^ ((m : ℤ) - n)) (Real.goldenRatio ^ ((a : ℤ) - n))
  have hM_pos : 0 < M := lt_max_of_lt_left (zpow_pos hphi_pos _)
  have hterm1 : (2 : ℝ) ^ ((a : ℝ) / 2) * (Real.sqrt 5 * Real.goldenRatio ^ (-(n : ℤ))) <
      (1 / 2) * Real.sqrt 5 * M := by
    have hbase : Real.sqrt 2 / Real.goldenRatio ≤ 0.88 := by
      have : Real.sqrt 2 < 1.42 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      rw [div_le_iff₀ hphi_pos]; linarith [goldenRatio_gt]
    have hcoef : (2 : ℝ) ^ ((a : ℝ) / 2) * Real.goldenRatio ^ (-(a : ℤ)) < 1 / 2 := by
      rw [show (a : ℝ) / 2 = (1 / 2 : ℝ) * a by ring, Real.rpow_mul (by norm_num),
        ← Real.sqrt_eq_rpow, Real.rpow_natCast, zpow_neg, zpow_natCast, ← inv_pow,
        ← mul_pow, ← div_eq_mul_inv]
      exact (pow_le_pow_left₀ (by positivity) hbase a).trans_lt
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 6 ≤ a)).trans_lt
          (by norm_num))
    calc (2 : ℝ) ^ ((a : ℝ) / 2) * (Real.sqrt 5 * Real.goldenRatio ^ (-(n : ℤ)))
      _ = ((2 : ℝ) ^ ((a : ℝ) / 2) * Real.goldenRatio ^ (-(a : ℤ))) *
          (Real.sqrt 5 * Real.goldenRatio ^ ((a : ℤ) - n)) := by
        rw [show Real.goldenRatio ^ (-(n : ℤ)) =
          Real.goldenRatio ^ (-(a : ℤ)) * Real.goldenRatio ^ ((a : ℤ) - n) by
          rw [← zpow_add₀ hphi_ne]; congr 1; ring]; ring
      _ < (1 / 2) * (Real.sqrt 5 * Real.goldenRatio ^ ((a : ℤ) - n)) :=
        mul_lt_mul_of_pos_right hcoef (mul_pos hsqrt_pos (zpow_pos hphi_pos _))
      _ ≤ (1 / 2) * Real.sqrt 5 * M := by rw [mul_assoc]; gcongr; exact le_max_right _ _
  have hterm2 : (|Real.goldenConj| ^ n / Real.sqrt 5) *
      (Real.sqrt 5 * Real.goldenRatio ^ (-(n : ℤ))) < (1 / 4) * Real.sqrt 5 * M := by
    have hrew : (|Real.goldenConj| ^ n / Real.sqrt 5) *
        (Real.sqrt 5 * Real.goldenRatio ^ (-(n : ℤ))) =
        (Real.goldenRatio⁻¹) ^ (n + m) * Real.goldenRatio ^ ((m : ℤ) - n) := by
      rw [abs_goldenConj_eq, inv_pow, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
        ← zpow_neg, ← mul_assoc, div_mul_cancel₀ _ hsqrt_pos.ne',
        ← zpow_add₀ hphi_ne, ← zpow_add₀ hphi_ne]
      congr 1; push_cast; ring
    have hpow2 : (Real.goldenRatio⁻¹) ^ (n + m) ≤ (Real.goldenRatio⁻¹) ^ 2 :=
      pow_le_pow_of_le_one (by positivity)
        (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le (by omega)
    have hlt : (Real.goldenRatio⁻¹) ^ (n + m) < (1 / 4) * Real.sqrt 5 := by
      linarith [inv_goldenRatio_sq_lt, sqrt_five_gt]
    rw [hrew]
    exact (mul_lt_mul_of_pos_right hlt (zpow_pos hphi_pos _)).trans_le
      (by gcongr; exact le_max_left _ _)
  have hterm3 : (Nat.fib m : ℝ) * (Real.sqrt 5 * Real.goldenRatio ^ (-(n : ℤ))) <
      0.48 * Real.sqrt 5 * M := by
    have hfm := mul_lt_mul_of_pos_right (fib_lt_048_mul_goldenRatio_pow hm) hscale_pos
    rw [show 0.48 * Real.goldenRatio ^ m * (Real.sqrt 5 * Real.goldenRatio ^ (-(n : ℤ))) =
        0.48 * Real.sqrt 5 * Real.goldenRatio ^ ((m : ℤ) - n) by
      rw [← zpow_natCast Real.goldenRatio m, sub_eq_add_neg, zpow_add₀ hphi_ne]; ring] at hfm
    exact hfm.trans_le (by gcongr; exact le_max_left _ _)
  have hsqrt_M : 0 < Real.sqrt 5 * M := mul_pos hsqrt_pos hM_pos
  rw [add_mul, add_mul] at hscaled; nlinarith

/-- Nonvanishing of the second linear form in logarithms `Λ₂ ≠ 0` for `n ≥ 1`. -/
theorem lambda2_ne_zero {n a : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ a * Real.goldenRatio ^ (-(n : ℤ)) * Real.sqrt 5 - 1 ≠ 0 := by
  intro hzero
  have h1 := sub_eq_zero.mp hzero; rw [zpow_neg, zpow_natCast] at h1
  have : Real.goldenRatio ^ n ≠ 0 := pow_ne_zero n Real.goldenRatio_ne_zero
  have heq : (2 : ℝ) ^ a * Real.sqrt 5 = ((phiE ^ n : QSqrt5) : ℝ) := by
    rw [coe_phiE_pow]; field_simp at h1; linarith
  have hlt : |sigmaConj (phiE ^ n)| < ((phiE ^ n : QSqrt5) : ℝ) := by
    rw [coe_phiE_pow, map_pow, sigmaConj_phiE, abs_pow]
    have hψ : |Real.goldenConj| < 1 :=
      abs_goldenConj_eq ▸ inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
    linarith [pow_lt_one₀ (abs_nonneg _) hψ (by omega : n ≠ 0),
      one_lt_pow₀ Real.one_lt_goldenRatio (by omega : n ≠ 0)]
  exact abs_sigmaConj_lt_contradiction (phiE ^ n) heq hlt

/-- Second Matveev bound:
`min ((n - a) * log φ) ((n - m) * log φ) < 2.4e12 * log n` for `n > 250` and `m ≥ 2`. -/
theorem matveev_bound_min_lt {n m a : ℕ} (hsol : IsFibSumCloseToPowTwo n m a)
    (hn : 250 < n) (hm : 2 ≤ m) :
    min (((n : ℝ) - a) * Real.log Real.goldenRatio)
        (((n : ℝ) - m) * Real.log Real.goldenRatio) < 2.4e12 * Real.log n := by
  have han : a < n := a_lt_n_of_gt_250 hsol hn
  have hγ₂_pos : 0 < (sqrt5E : ℝ) := by rw [coe_sqrt5E]; exact Real.sqrt_pos.mpr (by norm_num)
  have hΛ : (2 : ℝ) ^ (a : ℤ) * Real.goldenRatio ^ (-(n : ℤ)) *
      (sqrt5E : ℝ) ^ (1 : ℤ) - 1 ≠ 0 := by
    rw [coe_sqrt5E, zpow_natCast, zpow_one]; exact lambda2_ne_zero (by omega)
  have hB := fin3_abs_cast_le (n := n) a (-(n : ℤ)) 1 (by omega) (by omega) (by omega)
  have hC_pos : 0 < 3 * Real.sqrt 5 / 2 := by positivity
  have hub : |(2 : ℝ) ^ (a : ℤ) * Real.goldenRatio ^ (-(n : ℤ)) * (sqrt5E : ℝ) ^ (1 : ℤ) - 1| ≤
      (3 * Real.sqrt 5 / 2) * Real.goldenRatio ^ (-min ((n : ℝ) - a) ((n : ℝ) - m)) := by
    rw [coe_sqrt5E, zpow_natCast, zpow_one]
    have hmax : max (Real.goldenRatio ^ ((m : ℤ) - n)) (Real.goldenRatio ^ ((a : ℤ) - n)) ≤
        Real.goldenRatio ^ (-min ((n : ℝ) - a) ((n : ℝ) - m)) := by
      refine max_le ?_ ?_ <;>
        · rw [← Real.rpow_intCast]
          apply Real.rpow_le_rpow_of_exponent_le Real.one_lt_goldenRatio.le; push_cast
          linarith [min_le_left ((n : ℝ) - a) ((n : ℝ) - m),
            min_le_right ((n : ℝ) - a) ((n : ℝ) - m)]
    exact (eq13_bound hsol hn hm).le.trans (mul_le_mul_of_nonneg_left hmax hC_pos.le)
  have hmat := matveev_qsqrt5_bound (by omega) sqrt5E ![(a : ℤ), -(n : ℤ), 1] 1.7
    (3 * Real.sqrt 5 / 2) Real.goldenRatio (min ((n : ℝ) - a) ((n : ℝ) - m))
    hγ₂_pos hΛ hB (by norm_num) max_absLogHeight_sqrt5 hC_pos Real.goldenRatio_pos hub
  have hlogC : Real.log (3 * Real.sqrt 5 / 2) < 2 := by
    have h := Real.log_lt_log hC_pos (by linarith [sqrt_five_lt] : 3 * Real.sqrt 5 / 2 < 2 * 2)
    rw [Real.log_mul (by norm_num) (by norm_num)] at h; linarith [Real.log_two_lt_d9]
  rw [min_mul_of_nonneg _ _ (Real.log_nonneg Real.one_lt_goldenRatio.le)] at hmat
  linarith [log_251_gt_five n hn]

/-! ### Case 1 and Case 2: Upper Bounds `a < 4.5e28` and `n < 6.6e28` -/

private lemma case1_bound {n m a : ℕ} (hsol : IsFibSumCloseToPowTwo n m a)
    (hn : 250 < n) (hm : 2 ≤ m) (hmin : ((n : ℝ) - m) * Real.log Real.goldenRatio ≤
      ((n : ℝ) - a) * Real.log Real.goldenRatio) : (a : ℝ) < 4.5e28 ∧ (n : ℝ) < 6.6e28 := by
  have h12 := matveev_bound_eq12 hsol (by omega) hm
  have hmin_lt := matveev_bound_min_lt hsol hn hm; rw [min_eq_right hmin] at hmin_lt
  have hlogn_gt5 := log_251_gt_five n hn
  have hsq_lt : ((a : ℝ) / 2 - 1) * Real.log 2 < 3.5e24 * (Real.log n) ^ 2 := by
    have := mul_lt_mul_of_pos_left (by linarith :
      3 + ((n : ℝ) - m) * Real.log Real.goldenRatio < 2.41e12 * Real.log n)
      (by positivity : 0 < 1.4e12 * Real.log n)
    nlinarith [sq (Real.log n)]
  have hna : (n : ℝ) * 0.6942 - 3 < (a : ℝ) := by
    have := a_gt_eq7 hsol (by omega); have := div_log2_038
    have := log_goldenRatio_div_log_two_gt; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have ha_lt : (a : ℝ) < 4.5e28 := by
    by_contra! ha_ge
    obtain ⟨hu0, ha_eq, hpow4, hlog_a⟩ :=
      log_div_fourth_bound (by norm_num : (0 : ℝ) < 4.5e28) ha_ge
    set u := Real.sqrt (Real.sqrt ((a : ℝ) / 4.5e28)) - 1
    have hlog_6561 : Real.log (6.561e28 : ℝ) < 66.36 := by
      rw [show (6.561e28 : ℝ) = (3 : ℝ) ^ 8 * (2 : ℝ) ^ 25 * (5 : ℝ) ^ 25 by norm_num,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
      norm_num; linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
    have hlog_n : Real.log n < 66.36 + 4 * u := by
      have hlog_le : Real.log n < Real.log (6.561e28 / 4.5e28) + Real.log (a : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by linarith)]
        exact Real.log_lt_log (by exact_mod_cast (by omega : 0 < n)) (by linarith)
      rw [Real.log_div (by norm_num) (by norm_num)] at hlog_le; linarith
    have hlhs_ge : (2.25e28 * (1 + 4 * u + 6 * u ^ 2) - 1) * 0.6931471803 ≤
        ((a : ℝ) / 2 - 1) * Real.log 2 := by
      have ha_ge2 : 4.5e28 * (1 + 4 * u + 6 * u ^ 2) ≤ (a : ℝ) := by rw [ha_eq]; nlinarith
      exact mul_le_mul (by linarith) Real.log_two_gt_d9.le (by norm_num)
        (by nlinarith [sq_nonneg u])
    have hrhs_le := pow_lt_pow_left₀ hlog_n (by linarith : 0 ≤ Real.log n) (by norm_num : 2 ≠ 0)
    nlinarith [sq_nonneg u]
  exact ⟨ha_lt, by nlinarith⟩

private lemma case2_bound {n m a : ℕ} (hsol : IsFibSumCloseToPowTwo n m a)
    (hn : 250 < n) (hm : 2 ≤ m) (hmin : ((n : ℝ) - a) * Real.log Real.goldenRatio ≤
      ((n : ℝ) - m) * Real.log Real.goldenRatio) : (a : ℝ) < 4.5e28 ∧ (n : ℝ) < 6.6e28 := by
  have ha170 := two_le_a_of_gt_250 hsol hn
  have hmin_lt := matveev_bound_min_lt hsol hn hm; rw [min_eq_left hmin] at hmin_lt
  have hcomb := (mul_lt_mul_of_pos_right (n_sub_a_gt_repaired hsol (by omega) (by omega))
    (Real.log_pos Real.one_lt_goldenRatio)).trans hmin_lt
  have hdiff_gt : (0.3057 : ℝ) < (Real.log 2 - Real.log Real.goldenRatio) / Real.log 2 := by
    rw [sub_div, div_self (Real.log_pos (by norm_num)).ne']
    linarith [log_goldenRatio_div_log_two_lt]
  have hphi_gt := log_goldenRatio_gt; have hphi_lt := log_goldenRatio_lt
  have hn_lt_1e15 : (n : ℝ) < 1e15 := by
    by_contra! hn_ge
    obtain ⟨hu0, hn_eq, _, hlog_n⟩ :=
      log_div_fourth_bound (by norm_num : (0 : ℝ) < 1e15) hn_ge
    set u := Real.sqrt (Real.sqrt ((n : ℝ) / 1e15)) - 1
    have hlog_1e15 : Real.log (1e15 : ℝ) < 34.54 := by
      rw [show (1e15 : ℝ) = (2 : ℝ) ^ 15 * (5 : ℝ) ^ 15 by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      norm_num; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
    have hn_ge2 : 1e15 * (1 + 4 * u) ≤ (n : ℝ) := by rw [hn_eq]; nlinarith [sq_nonneg u]
    have := mul_lt_mul_of_pos_left hdiff_gt (by linarith : (0 : ℝ) < (n : ℝ))
    nlinarith
  have ha_n : (a : ℝ) < n := by exact_mod_cast a_lt_n_of_gt_250 hsol hn
  exact ⟨by linarith, by linarith⟩

/-- Main Matveev upper bound: any Fibonacci-sum solution with `n > 250` and `m ≥ 2` satisfies
`a < 4.5e28` and `n < 6.6e28`. -/
theorem a_lt_45e28_and_n_lt_66e28 {n m a : ℕ} (hsol : IsFibSumCloseToPowTwo n m a)
    (hn : 250 < n) (hm : 2 ≤ m) : (a : ℝ) < 4.5e28 ∧ (n : ℝ) < 6.6e28 :=
  (le_total (((n : ℝ) - m) * Real.log Real.goldenRatio)
    (((n : ℝ) - a) * Real.log Real.goldenRatio)).elim
    (case1_bound hsol hn hm) (case2_bound hsol hn hm)

/-! ### Single-Fibonacci Matveev Bound (`|F_k - 2^b| < 2^(b/2)`) -/

private lemma single_fib_a_lt_n {k b : ℕ} (hk : 250 < k) (hb : 1 ≤ b)
    (hclose : IsCloseToPowTwo (Nat.fib k) b) :
    170 ≤ b ∧ b < k ∧ (k : ℝ) * 0.6942 - 3 < (b : ℝ) ∧ (b : ℝ) < (k : ℝ) * 0.6943 + 1 := by
  rw [isCloseToPowTwo_iff] at hclose
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk_real : (251 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hfib_gt := fib_gt_038_mul_goldenRatio_pow (by omega : 2 ≤ k)
  have hhalf_lt : (2 : ℝ) ^ ((b : ℝ) / 2) < (2 : ℝ) ^ b := Real.rpow_natCast (2 : ℝ) b ▸
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      (by linarith [show (0 : ℝ) < (b : ℝ) by exact_mod_cast hb])
  have hupper : (Nat.fib k : ℝ) < (2 : ℝ) ^ (b + 1) := by
    rw [pow_succ]; linarith [(abs_lt.mp hclose).2]
  have hlog1 := Real.log_lt_log (by positivity) (lt_trans hfib_gt hupper)
  rw [Real.log_mul (by norm_num) (pow_pos Real.goldenRatio_pos k).ne',
    Real.log_pow, Real.log_pow] at hlog1; push_cast at hlog1
  have hdiv1 := div_lt_div_of_pos_right hlog1 hlog2_pos
  rw [mul_div_cancel_right₀ _ hlog2_pos.ne', add_div, mul_div_assoc] at hdiv1
  have hkb_lower : (k : ℝ) * 0.6942 - 3 < (b : ℝ) := by
    nlinarith [div_log2_038, log_goldenRatio_div_log_two_gt]
  have hb170 : 170 ≤ b := Nat.le_of_lt (by exact_mod_cast (by linarith : (170 : ℝ) < (b : ℝ)))
  have hfib_lt : (Nat.fib k : ℝ) < Real.goldenRatio ^ k := by
    linarith [fib_lt_048_mul_goldenRatio_pow (by omega : 2 ≤ k), pow_pos Real.goldenRatio_pos k]
  have hhalf_le : (2 : ℝ) ^ ((b : ℝ) / 2) ≤ (2 : ℝ) ^ (b - 1) := by
    rw [← Real.rpow_natCast (2 : ℝ) (b - 1), Nat.cast_sub (by omega), Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [show (2 : ℝ) ≤ (b : ℝ) by exact_mod_cast (by omega : 2 ≤ b)])
  have hlower : (2 : ℝ) ^ (b - 1) < (Nat.fib k : ℝ) := by
    rw [show (2 : ℝ) ^ b = 2 * (2 : ℝ) ^ (b - 1) by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]] at hclose
    linarith [(abs_lt.mp hclose).1]
  have hlog2 := Real.log_lt_log (by positivity) (lt_trans hlower hfib_lt)
  rw [Real.log_pow, Real.log_pow, Nat.cast_sub (by omega), Nat.cast_one] at hlog2
  have hdiv2 := div_lt_div_of_pos_right hlog2 hlog2_pos
  rw [mul_div_cancel_right₀ _ hlog2_pos.ne', mul_div_assoc] at hdiv2
  have hkb_upper : (b : ℝ) < (k : ℝ) * 0.6943 + 1 := by nlinarith [log_goldenRatio_div_log_two_lt]
  exact ⟨hb170, by exact_mod_cast (by linarith : (b : ℝ) < (k : ℝ)), hkb_lower, hkb_upper⟩

private lemma single_fib_exp_bound {k b : ℕ} (hk : 250 < k) (hb : 1 ≤ b)
    (hclose : IsCloseToPowTwo (Nat.fib k) b) :
    |(2 : ℝ) ^ (-(b : ℤ)) * Real.goldenRatio ^ k * (Real.sqrt 5) ^ (-1 : ℤ) - 1| <
      2 * (2 : ℝ) ^ (-((b : ℝ) / 2)) := by
  rw [isCloseToPowTwo_iff] at hclose
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have htail : |Real.goldenConj ^ k| / Real.sqrt 5 < 1 / 3 := by
    have hψ : |Real.goldenConj ^ k| ≤ (Real.goldenRatio⁻¹) ^ 2 := by
      rw [abs_pow, abs_goldenConj_eq]; exact pow_le_pow_of_le_one (by positivity)
        (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le (by omega : 2 ≤ k)
    rw [div_lt_iff₀ hsqrt_pos]; linarith [inv_goldenRatio_sq_lt, sqrt_five_gt]
  have hdiff : |Real.goldenRatio ^ k / Real.sqrt 5 - (2 : ℝ) ^ b| <
      2 * (2 : ℝ) ^ ((b : ℝ) / 2) := by
    rw [show Real.goldenRatio ^ k / Real.sqrt 5 - (2 : ℝ) ^ b =
        Real.goldenConj ^ k / Real.sqrt 5 + ((Nat.fib k : ℝ) - (2 : ℝ) ^ b) by
      rw [Real.coe_fib_eq k]; ring]
    have := abs_add_le (Real.goldenConj ^ k / Real.sqrt 5) ((Nat.fib k : ℝ) - (2 : ℝ) ^ b)
    rw [abs_div, abs_of_pos hsqrt_pos] at this; linarith [one_third_lt_two_rpow_half hb]
  simpa [show Real.goldenRatio ^ k / ((2 : ℝ) ^ b * Real.sqrt 5) - 1 =
    (2 : ℝ) ^ (-(b : ℤ)) * Real.goldenRatio ^ k * (Real.sqrt 5) ^ (-1 : ℤ) - 1 by
      rw [zpow_neg, zpow_natCast, zpow_neg_one]; ring] using abs_div_pow_two_sub_one_lt hdiff

/-- Single-Fibonacci Matveev bound: if `|F_k - 2^b| < 2^(b/2)` with `k > 250` and `b ≥ 1`, then
`170 ≤ b`, `b < k`, `b < 3e14`, and `k < 4e14`. -/
theorem single_fib_bound_of_gt_250 {k b : ℕ} (hk : 250 < k) (hb : 1 ≤ b)
    (hclose : IsCloseToPowTwo (Nat.fib k) b) :
    170 ≤ b ∧ b < k ∧ (b : ℝ) < 3e14 ∧ (k : ℝ) < 4e14 := by
  obtain ⟨hb170, hbk, hkb_lower, hkb_upper⟩ := single_fib_a_lt_n hk hb hclose
  have hγ₂_pos : 0 < (sqrt5E : ℝ) := by rw [coe_sqrt5E]; positivity
  have hΛ : (2 : ℝ) ^ (-(b : ℤ)) * Real.goldenRatio ^ (k : ℤ) *
      (sqrt5E : ℝ) ^ (-1 : ℤ) - 1 ≠ 0 := by
    rw [coe_sqrt5E, zpow_natCast, zpow_neg, zpow_natCast, zpow_neg_one]; intro h0
    refine lambda2_ne_zero (a := b) (by omega : 1 ≤ k) ?_
    obtain ⟨h2b, hs5⟩ : (2 : ℝ) ^ b ≠ 0 ∧ Real.sqrt 5 ≠ 0 := ⟨by positivity, by positivity⟩
    have hpk : Real.goldenRatio ^ k ≠ 0 := pow_ne_zero k Real.goldenRatio_ne_zero
    rw [zpow_neg, zpow_natCast, sub_eq_zero]; rw [sub_eq_zero] at h0
    field_simp at h0 ⊢; linarith
  have hB := fin3_abs_cast_le (n := k) (-(b : ℤ)) k (-1) (by omega) (by omega) (by omega)
  have hub : |(2 : ℝ) ^ (-(b : ℤ)) * Real.goldenRatio ^ (k : ℤ) *
      (sqrt5E : ℝ) ^ (-1 : ℤ) - 1| ≤ 2 * (2 : ℝ) ^ (-((b : ℝ) / 2)) := by
    rw [coe_sqrt5E, zpow_natCast]; exact (single_fib_exp_bound hk hb hclose).le
  have hmat := matveev_qsqrt5_bound (by omega) sqrt5E ![-(b : ℤ), (k : ℤ), -1]
    1.7 2 2 ((b : ℝ) / 2) hγ₂_pos hΛ hB (by norm_num) max_absLogHeight_sqrt5
    (by norm_num) (by norm_num) hub
  rw [show ((b : ℝ) / 2) * Real.log 2 - Real.log 2 = ((b : ℝ) / 2 - 1) * Real.log 2 by ring]
    at hmat
  have hk_lt : (k : ℝ) < 4e14 := by
    by_contra! hk_ge
    obtain ⟨hu0, hk_eq, _, hlog_k⟩ := log_div_fourth_bound (by norm_num : (0 : ℝ) < 4e14) hk_ge
    set u := Real.sqrt (Real.sqrt ((k : ℝ) / 4e14)) - 1
    have hlog_4e14 : Real.log (4e14 : ℝ) < 33.63 := by
      rw [show (4e14 : ℝ) = (2 : ℝ) ^ 16 * (5 : ℝ) ^ 14 by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      norm_num; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
    have hk_ge2 : 4e14 * (1 + 4 * u) ≤ (k : ℝ) := by rw [hk_eq]; nlinarith [sq_nonneg u]
    have hlhs_gt : (1.3884e14 * (1 + 4 * u) - 2.5) * 0.6931471803 <
        ((b : ℝ) / 2 - 1) * Real.log 2 := by nlinarith [Real.log_two_gt_d9]
    nlinarith [log_251_gt_five k hk]
  exact ⟨hb170, hbk, by linarith, hk_lt⟩

/-- Nonvanishing of the single-Fibonacci linear form in logarithms for `k ≥ 1`. -/
theorem abs_single_fib_linear_pos {k b : ℕ} (hk : 1 ≤ k) :
    0 < |(b : ℝ) * gamma - (k : ℝ) + (Real.log 5 / 2) / Real.log Real.goldenRatio| := by
  rw [abs_pos]; intro h0
  have hlogphi_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hmul : (b : ℝ) * Real.log 2 - (k : ℝ) * Real.log Real.goldenRatio +
      Real.log (Real.sqrt 5) = 0 := by
    have h1 := congrArg (· * Real.log Real.goldenRatio) h0
    rw [gamma_def, ← log_sqrt_five] at h1; field_simp [hlogphi_pos.ne'] at h1; linarith
  have hexp := congrArg Real.exp hmul
  rw [Real.exp_zero, Real.exp_add, Real.exp_sub, mul_comm (b : ℝ), Real.exp_mul,
    Real.exp_log (by norm_num), mul_comm (k : ℝ), Real.exp_mul, Real.exp_log Real.goldenRatio_pos,
    Real.exp_log (Real.sqrt_pos.mpr (by norm_num)), Real.rpow_natCast, Real.rpow_natCast,
    div_eq_mul_inv, ← zpow_natCast Real.goldenRatio k, ← zpow_neg] at hexp
  exact lambda2_ne_zero hk (sub_eq_zero.mpr hexp)

/-- Linear-form approximation for single Fibonacci numbers close to `2 ^ b` with `k > 250`
and `b ≥ 1`. -/
theorem single_fib_close_approx {k b : ℕ} (hk : 250 < k) (hb : 1 ≤ b)
    (hclose : IsCloseToPowTwo (Nat.fib k) b) :
    |(b : ℝ) * gamma - (k : ℝ) + (Real.log 5 / 2) / Real.log Real.goldenRatio| <
      (4 / Real.log Real.goldenRatio) * (2 : ℝ) ^ (-((b : ℝ) / 2)) := by
  have hb170 : 170 ≤ b := (single_fib_bound_of_gt_250 hk hb hclose).1
  have hlogphi_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  set x : ℝ :=
    (b : ℝ) * Real.log 2 - (k : ℝ) * Real.log Real.goldenRatio + Real.log (Real.sqrt 5)
  have hx_eq : (b : ℝ) * gamma - (k : ℝ) + (Real.log 5 / 2) / Real.log Real.goldenRatio =
      x / Real.log Real.goldenRatio := by
    dsimp [x]; rw [gamma_def, ← log_sqrt_five]; field_simp [hlogphi_pos.ne']
  have hx_ne : -x ≠ 0 := fun h0 ↦
    (abs_single_fib_linear_pos (b := b) (by omega : 1 ≤ k)).ne'
      (by rw [hx_eq, neg_eq_zero.mp h0, zero_div, abs_zero])
  have hexp_eq : Real.exp (-x) - 1 =
      (2 : ℝ) ^ (-(b : ℤ)) * Real.goldenRatio ^ k * (Real.sqrt 5) ^ (-1 : ℤ) - 1 := by
    rw [show -x = (Real.log 2 * (-(b : ℝ)) + Real.log Real.goldenRatio * (k : ℝ)) +
        (-Real.log (Real.sqrt 5)) by dsimp [x]; ring,
      Real.exp_add, Real.exp_add, Real.exp_mul, Real.exp_log (by norm_num),
      Real.exp_mul, Real.exp_log Real.goldenRatio_pos, Real.exp_neg,
      Real.exp_log (Real.sqrt_pos.mpr (by norm_num)), Real.rpow_neg (by norm_num),
      Real.rpow_natCast, Real.rpow_natCast, zpow_neg, zpow_natCast, zpow_neg_one]
  have hexp_lt := single_fib_exp_bound hk hb hclose; rw [← hexp_eq] at hexp_lt
  have hhalf_lt : |Real.exp (-x) - 1| < 1 / 2 := by
    have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith [show (6 : ℝ) ≤ b by exact_mod_cast (by omega : 6 ≤ b)] :
        -((b : ℝ) / 2) ≤ ((-3 : ℤ) : ℝ))
    rw [Real.rpow_intCast] at hp; norm_num at hp; linarith
  have hlog_lt := abs_lt_two_mul_abs_exp_sub_one hx_ne hhalf_lt; rw [abs_neg] at hlog_lt
  rw [hx_eq, abs_div, abs_of_pos hlogphi_pos, div_mul_eq_mul_div]
  exact div_lt_div_of_pos_right (by linarith) hlogphi_pos

end Papers.arxiv_2206_10356
