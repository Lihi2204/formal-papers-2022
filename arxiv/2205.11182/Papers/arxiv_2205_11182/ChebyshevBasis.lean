module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Amodio, L. Brugnano, F. Iavernaro, "A
   note on a stable algorithm for computing the fractional integrals of orthogonal polynomials",
   arXiv:2205.11182, https://arxiv.org/abs/2205.11182, DOI:
   https://doi.org/10.1016/j.aml.2022.108338. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11182.Defs
public import Papers.arxiv_2205_11182.RecurrenceAlgorithms
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure

/-!
# Shifted and Scaled First-Kind Chebyshev Polynomial Basis on `[0, 1]`

Formalizes the shifted and scaled orthonormal first-kind Chebyshev polynomials on $[0, 1]$, their
symmetric Jacobi and normalized three-term recurrences, their canonical monomial fractional-integral
expansion, and the `\label{ceby}` normalization analysis from P. Amodio, L. Brugnano, and
F. Iavernaro, *"A note on a stable algorithm for computing the fractional integrals of orthogonal
polynomials"*, `arXiv:2205.11182v1` (`threterm_new.tex`).
-/

public section

namespace Papers.arxiv_2205_11182

open MeasureTheory Polynomial Set
open scoped Polynomial ENNReal

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

/-! ### Normalized Chebyshev Weight and Measure on `[0, 1]` -/

/-- Normalized first-kind Chebyshev weight $\omega(c) = (\pi \sqrt{c(1 - c)})^{-1}$ on $[0, 1]$. -/
noncomputable def chebyshevUnitWeight (c : ℝ) : ℝ := (Real.pi * Real.sqrt (c * (1 - c)))⁻¹
theorem chebyshevUnitWeight_def (c : ℝ) : chebyshevUnitWeight c =
    (Real.pi * Real.sqrt (c * (1 - c)))⁻¹ := by
      change (Real.pi * Real.sqrt (c * (1 - c)))⁻¹ = _; rfl
/-- Pointwise nonnegativity `0 ≤ chebyshevUnitWeight c`. -/
theorem chebyshevUnitWeight_nonneg (c : ℝ) : 0 ≤ chebyshevUnitWeight c := by
  rw [chebyshevUnitWeight_def]; positivity
/-- Change of variables between `chebyshevUnitWeight` on $[0, 1]$ and `Chebyshev.measureT`. -/
theorem integral_chebyshevUnitWeight_mul (g : ℝ → ℝ) :
    ∫ c in (0 : ℝ)..1, chebyshevUnitWeight c * g c =
      Real.pi⁻¹ * ∫ x, g ((x + 1) / 2) ∂Polynomial.Chebyshev.measureT := by
  let F : ℝ → ℝ := fun x ↦ g ((x + 1) / 2) * Real.sqrt ((1 - x ^ 2)⁻¹)
  have hsub := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := 1) F
    (by norm_num : (2 : ℝ) ≠ 0) 1
  simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by ring, smul_eq_mul] at hsub
  simp_rw [show ∀ c : ℝ, chebyshevUnitWeight c * g c = (2 * Real.pi⁻¹) * F (2 * c - 1) from
    fun c ↦ by dsimp only [F]; rw [chebyshevUnitWeight_def, show (2 * c - 1 + 1) / 2 = c by ring,
      Real.sqrt_inv, show 1 - (2 * c - 1) ^ 2 = 4 * (c * (1 - c)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), sqrt_four_eq_two]; ring]
  rw [intervalIntegral.integral_const_mul, hsub, ← Polynomial.Chebyshev.integral_measureT]; ring
/-- Total mass normalization $\int_0^1 \omega(c)\,\mathrm{d}c = 1$ of `chebyshevUnitWeight`. -/
@[simp, grind =] theorem integral_chebyshevUnitWeight :
    ∫ c in (0 : ℝ)..1, chebyshevUnitWeight c = 1 := by
  rw [show (fun c ↦ chebyshevUnitWeight c) = fun c ↦ chebyshevUnitWeight c * 1 by ext c; ring,
    integral_chebyshevUnitWeight_mul, show ∫ x, (1 : ℝ) ∂Polynomial.Chebyshev.measureT = Real.pi by
      simpa using Polynomial.Chebyshev.integral_eval_T_real_measureT_zero,
    inv_mul_cancel₀ Real.pi_pos.ne']
/-- Weighted Borel measure $\omega(c)\,\mathrm{d}c$ on $[0, 1]$. -/
noncomputable def chebyshevUnitMeasure : Measure ℝ :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity (fun c ↦ ENNReal.ofReal (chebyshevUnitWeight c))
theorem chebyshevUnitMeasure_def : chebyshevUnitMeasure =
    (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
      (fun c ↦ ENNReal.ofReal (chebyshevUnitWeight c)) := by
  change (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity _ = _; rfl
private lemma measurable_chebyshevUnitWeight : Measurable chebyshevUnitWeight := by
  rw [show chebyshevUnitWeight = fun c ↦ (Real.pi * Real.sqrt (c * (1 - c)))⁻¹ from
    funext chebyshevUnitWeight_def]; fun_prop
private lemma integrableOn_chebyshevUnitWeight_Icc :
    IntegrableOn chebyshevUnitWeight (Set.Icc 0 1) volume := by
  have hsub := Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.comp_sub_right 1
  simp only [show (-1 : ℝ) + 1 = 0 by ring, show (1 : ℝ) + 1 = 2 by ring] at hsub
  have hmul := (hsub.comp_mul_left (c := 2)).const_mul (2 * Real.pi⁻¹)
  simp only [zero_div, div_self (two_ne_zero' ℝ)] at hmul
  rw [← show chebyshevUnitWeight = fun c : ℝ ↦
      (2 * Real.pi⁻¹) * Real.sqrt ((1 - (2 * c - 1) ^ 2)⁻¹) by
      ext c; rw [chebyshevUnitWeight_def, Real.sqrt_inv,
        show 1 - (2 * c - 1) ^ 2 = 4 * (c * (1 - c)) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), sqrt_four_eq_two]; ring,
    intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hmul
  exact hmul.congr_set_ae Ioc_ae_eq_Icc.symm
/-- `chebyshevUnitMeasure` is a finite Borel measure on $\mathbb{R}$. -/
scoped instance instIsFiniteMeasureChebyshevUnitMeasure : IsFiniteMeasure chebyshevUnitMeasure where
  measure_univ_lt_top := by
    rw [chebyshevUnitMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal integrableOn_chebyshevUnitWeight_Icc
        (Filter.Eventually.of_forall chebyshevUnitWeight_nonneg)]; exact ENNReal.ofReal_lt_top
/-- Integration against `chebyshevUnitMeasure` equals $\int_0^1 \omega(c) g(c)\,\mathrm{d}c$. -/
theorem integral_chebyshevUnitMeasure (g : ℝ → ℝ) :
    ∫ c, g c ∂chebyshevUnitMeasure = ∫ c in (0 : ℝ)..1, chebyshevUnitWeight c * g c := by
  rw [chebyshevUnitMeasure_def,
    integral_withDensity_eq_integral_toReal_smul measurable_chebyshevUnitWeight.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
  dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (chebyshevUnitWeight_nonneg c)]
private lemma chebyshevUnitMeasure_compl_Icc : chebyshevUnitMeasure (Set.Icc 0 1)ᶜ = 0 := by
  rw [chebyshevUnitMeasure_def, withDensity_apply _ measurableSet_Icc.compl,
    Measure.restrict_restrict measurableSet_Icc.compl, compl_inter_self, Measure.restrict_empty,
    lintegral_zero_measure]
/-- Total real mass `chebyshevUnitMeasure.real (Set.Icc 0 1) = 1`. -/
@[simp, grind =] theorem chebyshevUnitMeasure_real_Icc :
    chebyshevUnitMeasure.real (Set.Icc 0 1) = 1 := by
  have hmeas : chebyshevUnitMeasure (Set.Icc 0 1) = chebyshevUnitMeasure Set.univ := by
    rw [← Measure.restrict_apply_univ (Set.Icc 0 1),
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr chebyshevUnitMeasure_compl_Icc)]
  have hint := integral_chebyshevUnitMeasure (fun _ ↦ (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one, integral_chebyshevUnitWeight] at hint
  rwa [Measure.real, hmeas, ← Measure.real]

/-! ### Orthonormal Shifted First-Kind Chebyshev Polynomials and Three-Term Recurrences -/

/-- Orthonormal shifted first-kind Chebyshev family on $[0, 1]$. -/
noncomputable def shiftedScaledChebyshev : ℕ → ℝ[X]
  | 0 => 1 | j + 1 => C (Real.sqrt 2) * (Polynomial.Chebyshev.T ℝ (j + 1)).comp (2 * X - 1)
theorem shiftedScaledChebyshev_def (j : ℕ) : shiftedScaledChebyshev j = match j with
    | 0 => 1 | k + 1 => C (Real.sqrt 2) * (Polynomial.Chebyshev.T ℝ (k + 1)).comp (2 * X - 1) := by
  cases j with | zero => change (1 : ℝ[X]) = 1; rfl | succ k => change C (Real.sqrt 2) * _ = _; rfl
@[simp, grind =] theorem shiftedScaledChebyshev_zero : shiftedScaledChebyshev 0 = 1 := by
  rw [shiftedScaledChebyshev_def]
@[simp, grind =] theorem shiftedScaledChebyshev_succ (j : ℕ) : shiftedScaledChebyshev (j + 1) =
    C (Real.sqrt 2) * (Polynomial.Chebyshev.T ℝ (j + 1)).comp (2 * X - 1) := by
  rw [shiftedScaledChebyshev_def]
private lemma two_mul_X_sub_one_eq : (2 * X - 1 : ℝ[X]) = C (2 : ℝ) * X + C (-1 : ℝ) := by
  simp [sub_eq_add_neg, C_ofNat]
private lemma natDegree_two_mul_X_sub_one : (2 * X - 1 : ℝ[X]).natDegree = 1 := by
  rw [two_mul_X_sub_one_eq, natDegree_add_C, natDegree_C_mul_X _ (by norm_num)]
private lemma leadingCoeff_two_mul_X_sub_one : (2 * X - 1 : ℝ[X]).leadingCoeff = 2 := by
  rw [leadingCoeff, natDegree_two_mul_X_sub_one, two_mul_X_sub_one_eq]; simp [coeff_one]
@[simp] theorem natDegree_shiftedScaledChebyshev (j : ℕ) :
    (shiftedScaledChebyshev j).natDegree = j := by
  cases j with | zero => simp | succ k =>
    rw [shiftedScaledChebyshev_succ, natDegree_C_mul (Real.sqrt_ne_zero'.mpr zero_lt_two),
      natDegree_comp, Polynomial.Chebyshev.natDegree_T, show ((k : ℤ) + 1).natAbs = k + 1 by omega,
      natDegree_two_mul_X_sub_one, mul_one]
/-- `shiftedScaledChebyshev j` has strictly positive leading coefficient. -/
theorem leadingCoeff_shiftedScaledChebyshev_pos (j : ℕ) :
    0 < (shiftedScaledChebyshev j).leadingCoeff := by
  cases j with | zero => simp | succ k =>
    rw [shiftedScaledChebyshev_succ, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_comp (by rw [natDegree_two_mul_X_sub_one]; exact one_ne_zero),
      Polynomial.Chebyshev.leadingCoeff_T, Polynomial.Chebyshev.natDegree_T,
      show ((k : ℤ) + 1).natAbs = k + 1 by omega, leadingCoeff_two_mul_X_sub_one]; positivity
private lemma eval_shiftedScaledChebyshev_add_one_div_two (k : ℕ) (x : ℝ) :
    (shiftedScaledChebyshev k).eval ((x + 1) / 2) =
      Real.sqrt Real.pi * TauCeti.normalizedChebyshevT k x := by
  cases k with
  | zero => rw [shiftedScaledChebyshev_zero, eval_one, TauCeti.normalizedChebyshevT_def,
      TauCeti.chebyshevTNormSq_zero, Nat.cast_zero, Polynomial.Chebyshev.T_zero, eval_one,
      mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr Real.pi_pos)]
  | succ m =>
    rw [shiftedScaledChebyshev_succ, eval_mul, eval_C, eval_comp,
      show (2 * X - 1 : ℝ[X]).eval ((x + 1) / 2) = x by simp; ring,
      show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, TauCeti.normalizedChebyshevT_def,
      TauCeti.chebyshevTNormSq_of_ne_zero (Nat.succ_ne_zero m), Real.sqrt_div Real.pi_pos.le]
    field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two, Real.sqrt_ne_zero'.mpr Real.pi_pos]
/-- Weighted $L^2([0, 1], \omega)$ orthonormality of `shiftedScaledChebyshev`. -/
theorem integral_chebyshevUnitWeight_shiftedScaledChebyshev_mul (i j : ℕ) :
    ∫ c in (0 : ℝ)..1, chebyshevUnitWeight c * (shiftedScaledChebyshev i).eval c *
      (shiftedScaledChebyshev j).eval c = if i = j then 1 else 0 := by
  rw [show (fun c ↦ chebyshevUnitWeight c * (shiftedScaledChebyshev i).eval c *
        (shiftedScaledChebyshev j).eval c) = fun c ↦ chebyshevUnitWeight c *
        ((shiftedScaledChebyshev i).eval c * (shiftedScaledChebyshev j).eval c) by ext c; ring,
    integral_chebyshevUnitWeight_mul, show (fun x ↦ (shiftedScaledChebyshev i).eval ((x + 1) / 2) *
        (shiftedScaledChebyshev j).eval ((x + 1) / 2)) =
      fun x ↦ Real.pi * (TauCeti.normalizedChebyshevT i x * TauCeti.normalizedChebyshevT j x) by
      ext x; rw [eval_shiftedScaledChebyshev_add_one_div_two,
        eval_shiftedScaledChebyshev_add_one_div_two]
      linear_combination TauCeti.normalizedChebyshevT i x * TauCeti.normalizedChebyshevT j x *
        Real.mul_self_sqrt Real.pi_pos.le, integral_const_mul, ← mul_assoc,
    inv_mul_cancel₀ Real.pi_pos.ne', one_mul,
    TauCeti.integral_normalizedChebyshevT_mul_normalizedChebyshevT_measureT_eq_ite]
/-- Symmetric Jacobi off-diagonal sequence for `shiftedScaledChebyshev` on $[0, 1]$. -/
noncomputable def chebyshevJacobiBeta (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = 1 then 1 / (2 * Real.sqrt 2) else 1 / 4
theorem chebyshevJacobiBeta_def (k : ℕ) : chebyshevJacobiBeta k =
    if k = 0 then 0 else if k = 1 then 1 / (2 * Real.sqrt 2) else 1 / 4 := by
  change (if k = 0 then 0 else if k = 1 then 1 / (2 * Real.sqrt 2) else 1 / 4) = _; rfl
@[simp, grind =] theorem chebyshevJacobiBeta_zero : chebyshevJacobiBeta 0 = 0 := by
  simp [chebyshevJacobiBeta_def]
@[simp, grind =] theorem chebyshevJacobiBeta_one :
    chebyshevJacobiBeta 1 = 1 / (2 * Real.sqrt 2) := by simp [chebyshevJacobiBeta_def]
@[simp, grind =] theorem chebyshevJacobiBeta_add_two (k : ℕ) :
    chebyshevJacobiBeta (k + 2) = 1 / 4 := by
  rw [chebyshevJacobiBeta_def, ite_eq_right (by omega), ite_eq_right (by omega)]
private lemma integral_eval_sq_pos_chebyshevUnitMeasure {q : ℝ[X]} (hq : q ≠ 0) :
    0 < ∫ c, q.eval c ^ 2 ∂chebyshevUnitMeasure := by
  obtain ⟨_, _, _, hsT⟩ := exists_isThreeTermOrthonormalSystem_measureT
  let r : ℝ[X] := q.comp (C (1 / 2 : ℝ) * (X + 1))
  have hr : r ≠ 0 := fun hr0 ↦ hq <| Polynomial.funext fun c ↦ by
    simpa [r, eval_comp, show (1 / 2 : ℝ) * (2 * c - 1 + 1) = c by ring] using
      congr_arg (eval (2 * c - 1)) hr0
  rw [integral_chebyshevUnitMeasure, integral_chebyshevUnitWeight_mul,
    show (fun x : ℝ ↦ q.eval ((x + 1) / 2) ^ 2) = fun x ↦ r.eval x ^ 2 by
      ext x; simp [r, eval_comp, div_eq_inv_mul, mul_comm]]
  exact mul_pos (inv_pos.mpr Real.pi_pos) (hsT.integral_eval_sq_pos hr)
/-- `shiftedScaledChebyshev` forms a `Polynomial.IsThreeTermOrthonormalSystem` on $[0, 1]$. -/
theorem isThreeTermOrthonormalSystem_shiftedScaledChebyshev :
    IsThreeTermOrthonormalSystem 0 1 chebyshevUnitMeasure shiftedScaledChebyshev
      (fun _ ↦ 1 / 2) chebyshevJacobiBeta := by
  rw [isThreeTermOrthonormalSystem_iff]; refine ⟨zero_lt_one, chebyshevUnitMeasure_compl_Icc, ?_,
    fun _ hq ↦ integral_eval_sq_pos_chebyshevUnitMeasure hq,
    fun k ↦ ⟨natDegree_shiftedScaledChebyshev k, leadingCoeff_shiftedScaledChebyshev_pos k⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [chebyshevUnitMeasure_real_Icc]; exact zero_lt_one
  · intro j k; rw [integral_chebyshevUnitMeasure]; simp_rw [← mul_assoc]
    exact integral_chebyshevUnitWeight_shiftedScaledChebyshev_mul j k
  · rw [shiftedScaledChebyshev_zero, chebyshevUnitMeasure_real_Icc, Real.one_rpow, map_one]
  · rintro (_ | _ | k) hk <;> [omega; (rw [chebyshevJacobiBeta_one]; positivity);
      (rw [chebyshevJacobiBeta_add_two]; norm_num)]
  · refine Polynomial.funext fun c ↦ ?_
    simp only [shiftedScaledChebyshev_zero, shiftedScaledChebyshev_succ, Nat.cast_zero, zero_add,
      Polynomial.Chebyshev.T_one, X_comp, mul_one, eval_X, eval_add, eval_mul, eval_C, eval_sub,
      eval_ofNat, eval_one, chebyshevJacobiBeta_one]
    field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two]; ring
  · rintro (_ | _ | m) hk; · omega
    · refine Polynomial.funext fun c ↦ ?_
      have hrec := congr_arg (eval (2 * c - 1)) (Polynomial.Chebyshev.T_add_two ℝ 0)
      simp only [zero_add, Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.T_one, eval_sub,
        eval_mul, eval_ofNat, eval_X, eval_one] at hrec
      rw [Nat.add_sub_cancel, shiftedScaledChebyshev_zero, shiftedScaledChebyshev_succ,
        shiftedScaledChebyshev_succ, chebyshevJacobiBeta_one, chebyshevJacobiBeta_add_two]
      simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_add_one_eq_two,
        Polynomial.Chebyshev.T_one, X_comp, eval_mul, eval_X, eval_add, eval_C, eval_comp,
        eval_sub, eval_ofNat, eval_one, mul_one, hrec]
      field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two]; rw [sq, Real.mul_self_sqrt zero_le_two]; ring
    · refine Polynomial.funext fun c ↦ ?_
      have hrec := congr_arg (eval (2 * c - 1)) (Polynomial.Chebyshev.T_add_two ℝ (m + 1))
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hrec; rw [Nat.add_sub_cancel]
      simp only [shiftedScaledChebyshev_succ, chebyshevJacobiBeta_add_two,
        show ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 1 + 1 by push_cast; ring,
        show ((m + 2 : ℕ) : ℤ) + 1 = (m : ℤ) + 1 + 2 by push_cast; ring,
        eval_mul, eval_X, eval_add, eval_C, eval_comp, eval_sub, eval_ofNat, eval_one]
      linear_combination -(Real.sqrt 2 / 4) * hrec
/-- Orthonormal shifted Chebyshev recurrence parameter $a_j$ ($a_1 = 2\sqrt{2}$, $a_j = 4$). -/
noncomputable def chebyshevOrthonormalA (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = 1 then 2 * Real.sqrt 2 else 4
theorem chebyshevOrthonormalA_def (j : ℕ) : chebyshevOrthonormalA j =
    if j = 0 then 0 else if j = 1 then 2 * Real.sqrt 2 else 4 := by rfl
@[simp, grind =] theorem chebyshevOrthonormalA_zero : chebyshevOrthonormalA 0 = 0 := by
  simp [chebyshevOrthonormalA_def]
@[simp, grind =] theorem chebyshevOrthonormalA_one :
    chebyshevOrthonormalA 1 = 2 * Real.sqrt 2 := by simp [chebyshevOrthonormalA_def]
@[simp, grind =] theorem chebyshevOrthonormalA_add_two (j : ℕ) :
    chebyshevOrthonormalA (j + 2) = 4 := by
  rw [chebyshevOrthonormalA_def, ite_eq_right (by omega), ite_eq_right (by omega)]
/-- Orthonormal shifted Chebyshev recurrence parameter $b_j$ ($b_1 = \sqrt{2}$, $b_j = 2$). -/
noncomputable def chebyshevOrthonormalB (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = 1 then Real.sqrt 2 else 2
theorem chebyshevOrthonormalB_def (j : ℕ) : chebyshevOrthonormalB j =
    if j = 0 then 0 else if j = 1 then Real.sqrt 2 else 2 := by rfl
@[simp, grind =] theorem chebyshevOrthonormalB_zero : chebyshevOrthonormalB 0 = 0 := by
  simp [chebyshevOrthonormalB_def]
@[simp, grind =] theorem chebyshevOrthonormalB_one : chebyshevOrthonormalB 1 = Real.sqrt 2 := by
  simp [chebyshevOrthonormalB_def]
@[simp, grind =] theorem chebyshevOrthonormalB_add_two (j : ℕ) :
    chebyshevOrthonormalB (j + 2) = 2 := by
  rw [chebyshevOrthonormalB_def, ite_eq_right (by omega), ite_eq_right (by omega)]
/-- Orthonormal shifted Chebyshev recurrence parameter $d_j$ ($d_2 = \sqrt{2}$, $d_j = 1$). -/
noncomputable def chebyshevOrthonormalD (j : ℕ) : ℝ :=
  if j ≤ 1 then 0 else if j = 2 then Real.sqrt 2 else 1
theorem chebyshevOrthonormalD_def (j : ℕ) : chebyshevOrthonormalD j =
    if j ≤ 1 then 0 else if j = 2 then Real.sqrt 2 else 1 := by rfl
@[simp, grind =] theorem chebyshevOrthonormalD_zero : chebyshevOrthonormalD 0 = 0 := by
  simp [chebyshevOrthonormalD_def]
@[simp, grind =] theorem chebyshevOrthonormalD_one : chebyshevOrthonormalD 1 = 0 := by
  simp [chebyshevOrthonormalD_def]
@[simp, grind =] theorem chebyshevOrthonormalD_two : chebyshevOrthonormalD 2 = Real.sqrt 2 := by
  simp [chebyshevOrthonormalD_def]
@[simp, grind =] theorem chebyshevOrthonormalD_add_three (j : ℕ) :
    chebyshevOrthonormalD (j + 3) = 1 := by
  rw [chebyshevOrthonormalD_def, ite_eq_right (by omega), ite_eq_right (by omega)]
/-- `shiftedScaledChebyshev j` equals `threeTermPoly` with `chebyshevOrthonormalA/B/D`. -/
theorem shiftedScaledChebyshev_eq_threeTermPoly (j : ℕ) : shiftedScaledChebyshev j =
    threeTermPoly chebyshevOrthonormalA chebyshevOrthonormalB chebyshevOrthonormalD j := by
  rw [eq_threeTermPoly_of_isThreeTermOrthonormalSystem
    isThreeTermOrthonormalSystem_shiftedScaledChebyshev chebyshevUnitMeasure_real_Icc j]
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  refine threeTermPoly_congr (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_) j
  · rcases k with _ | _ | m <;> [omega;
      (change (chebyshevJacobiBeta 1)⁻¹ = chebyshevOrthonormalA 1;
       rw [chebyshevJacobiBeta_one, chebyshevOrthonormalA_one]; field_simp [hs2]); norm_num]
  · rcases k with _ | _ | m <;> [omega;
      (change (1 / 2 : ℝ) / chebyshevJacobiBeta 1 = chebyshevOrthonormalB 1;
       rw [chebyshevJacobiBeta_one, chebyshevOrthonormalB_one]; field_simp [hs2]); norm_num]
  · rcases k with _ | _ | _ | m <;> [omega; omega;
      (change (if 2 ≤ 1 then 0 else chebyshevJacobiBeta 1 / chebyshevJacobiBeta (0 + 2)) =
         chebyshevOrthonormalD 2; rw [ite_eq_right (by omega), chebyshevJacobiBeta_one,
         chebyshevJacobiBeta_add_two, chebyshevOrthonormalD_two]; field_simp [hs2];
       rw [sq, Real.mul_self_sqrt zero_le_two]; ring);
      (simp only [show ¬(m + 3 ≤ 1) by omega, ↓reduceIte, show m + 3 - 1 = m + 2 by omega,
         chebyshevJacobiBeta_add_two, chebyshevOrthonormalD_add_three]; norm_num)]

/-! ### Canonical-Basis Fractional Integral of Shifted Chebyshev Polynomials -/

private lemma prod_Icc_div_two_eq (i : ℕ) :
    (∏ k ∈ Finset.Icc 1 (2 * i), ((k : ℝ) / 2)) = (Nat.factorial (2 * i) : ℝ) / (4 : ℝ) ^ i := by
  induction i with | zero => simp | succ i ih =>
    rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ (2 * i + 1) + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 2 * i + 1), ih, Nat.factorial_succ,
      Nat.factorial_succ, pow_succ]; push_cast; field_simp; ring
private lemma coeff_T_comp_eq_choose {j : ℕ} (hj : 1 ≤ j) (i : ℕ) :
    ((Polynomial.Chebyshev.T ℝ j).comp (2 * X - 1)).coeff i = (-1 : ℝ) ^ (j + i) *
      ((((j + i).choose (2 * i) + (j + i - 1).choose (2 * i) : ℕ) : ℝ) / 2) * (4 : ℝ) ^ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj; clear hj
  induction m using Nat.twoStepInduction generalizing i with
  | zero =>
    rw [zero_add, Nat.cast_one, Polynomial.Chebyshev.T_one, X_comp, two_mul_X_sub_one_eq]
    rcases i with _ | _ | k <;> [simp; (simp [coeff_one]; norm_num);
      (rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)];
       simp [coeff_one])]
  | one =>
    rw [show (Polynomial.Chebyshev.T ℝ ((1 + 1 : ℕ) : ℤ)).comp (2 * X - 1) =
        C 8 * X ^ 2 + C (-8) * X + C 1 by
      change (Polynomial.Chebyshev.T ℝ 2).comp (2 * X - 1) = _; rw [Polynomial.Chebyshev.T_two]
      exact Polynomial.funext fun x ↦ by simp; ring]
    rcases i with _ | _ | _ | k <;> [simp; (simp [coeff_one]; norm_num);
      (rw [show Nat.choose (1 + 1 + 2) (2 * 2) = 1 by decide,
         show Nat.choose (1 + 1 + 2 - 1) (2 * 2) = 0 by decide]; simp [coeff_one]; norm_num);
      (rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)];
       simp [coeff_one])]
  | more n ih0 ih1 =>
    set J := n + 1; let P1 := (Polynomial.Chebyshev.T ℝ ((J + 1 : ℕ) : ℤ)).comp (2 * X - 1)
    let P0 := (Polynomial.Chebyshev.T ℝ (J : ℤ)).comp (2 * X - 1)
    have hT := Polynomial.Chebyshev.T_add_two ℝ J
    rw [show ((J : ℤ) + 2) = ((J + 2 : ℕ) : ℤ) by push_cast; ring,
      show ((J : ℤ) + 1) = ((J + 1 : ℕ) : ℤ) by push_cast; ring] at hT
    change ((Polynomial.Chebyshev.T ℝ ((J + 2 : ℕ) : ℤ)).comp (2 * X - 1)).coeff i = _
    rw [show (Polynomial.Chebyshev.T ℝ ((J + 2 : ℕ) : ℤ)).comp (2 * X - 1) =
        C 4 * (X ^ 1 * P1) - C 2 * P1 - P0 by
      dsimp only [P1, P0]; rw [hT, sub_comp, mul_comp, mul_comp, ofNat_comp, X_comp]
      simp only [C_ofNat]; ring, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul']
    rcases i with _ | k
    · simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, mul_zero, zero_sub,
        show P1.coeff 0 = _ from ih1 0, show P0.coeff 0 = _ from ih0 0,
        Nat.add_zero, mul_zero, Nat.choose_zero_right, pow_zero, pow_add, pow_one]; norm_num; ring
    · simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
        show P1.coeff k = _ from ih1 k, show P1.coeff (k + 1) = _ from ih1 (k + 1),
        show P0.coeff (k + 1) = _ from ih0 (k + 1)]; set A := n + k
      rw [show J + 1 + k - 1 = A + 1 by omega, show J + 1 + k = A + 2 by omega,
        show J + 1 + (k + 1) - 1 = A + 2 by omega, show J + 1 + (k + 1) = A + 3 by omega,
        show J + (k + 1) - 1 = A + 1 by omega, show J + (k + 1) = A + 2 by omega,
        show n + 2 + 1 + (k + 1) - 1 = A + 3 by omega, show n + 2 + 1 + (k + 1) = A + 4 by omega,
        show 2 * (k + 1) = 2 * k + 2 by omega, pow_succ (4 : ℝ) k,
        show (-1 : ℝ) ^ (A + 3) = -((-1 : ℝ) ^ (A + 2)) by rw [pow_succ]; ring,
        show (-1 : ℝ) ^ (A + 4) = (-1 : ℝ) ^ (A + 2) by
          rw [show A + 4 = (A + 2) + 2 by omega, pow_add]; norm_num]
      have hR : (((A + 2).choose (2 * k) + (A + 1).choose (2 * k) +
          2 * ((A + 3).choose (2 * k + 2) + (A + 2).choose (2 * k + 2)) : ℕ) : ℝ) =
          (((A + 4).choose (2 * k + 2) + (A + 3).choose (2 * k + 2)) +
          ((A + 2).choose (2 * k + 2) + (A + 1).choose (2 * k + 2)) : ℕ) := by
        congr 1; simp only [show A + 4 = (A + 3) + 1 by omega, show A + 3 = (A + 2) + 1 by omega,
          show A + 2 = (A + 1) + 1 by omega, show 2 * k + 2 = (2 * k + 1) + 1 by omega,
          Nat.choose_succ_succ]; ring
      push_cast at hR ⊢; linear_combination (-1 : ℝ) ^ (A + 2) * (4 : ℝ) ^ k * 2 * hR
private lemma choose_sum_div_two_eq_factorial {j i : ℕ} (hj : 1 ≤ j) (hij : i ≤ j) :
    ((((j + i).choose (2 * i) + (j + i - 1).choose (2 * i) : ℕ) : ℝ) / 2) = (j : ℝ) *
      ((Nat.factorial (j + i - 1) : ℝ) /
        ((Nat.factorial (j - i) : ℝ) * (Nat.factorial (2 * i) : ℝ))) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rw [show i + i = 2 * i by omega, Nat.choose_self, Nat.sub_self, Nat.factorial_zero,
      Nat.cast_one, one_mul, Nat.choose_eq_zero_of_lt (by omega : 2 * i - 1 < 2 * i)]
    have hfac : (Nat.factorial (2 * i) : ℝ) = 2 * (i : ℝ) * (Nat.factorial (2 * i - 1) : ℝ) := by
      simpa [Nat.cast_mul] using
        congr_arg (Nat.cast : ℕ → ℝ) (Nat.mul_factorial_pred (by omega : 2 * i ≠ 0)).symm
    rw [hfac]; push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : i ≠ 0),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * i - 1))]
  · have hc1 := Nat.choose_mul_factorial_mul_factorial (show 2 * i ≤ j + i by omega)
    have hc2 := Nat.choose_mul_factorial_mul_factorial (show 2 * i ≤ j + i - 1 by omega)
    rw [show j + i - 2 * i = j - i by omega, show (j + i).factorial =
      (j + i) * (j + i - 1).factorial from (Nat.mul_factorial_pred (by omega)).symm] at hc1
    rw [show j + i - 1 - 2 * i = j - i - 1 by omega] at hc2
    have h1 : (((j + i).choose (2 * i) : ℕ) : ℝ) * (2 * i).factorial * (j - i).factorial =
        ((j : ℝ) + i) * (j + i - 1).factorial := mod_cast hc1
    have h2 : (((j + i - 1).choose (2 * i) : ℕ) : ℝ) * (2 * i).factorial *
        (j - i - 1).factorial = (j + i - 1).factorial := mod_cast hc2
    have hfac : ((j - i).factorial : ℝ) = ((j : ℝ) - i) * (j - i - 1).factorial := by
      have hf0 := congr_arg (Nat.cast : ℕ → ℝ) (Nat.mul_factorial_pred (by omega : j - i ≠ 0)).symm
      push_cast [Nat.cast_sub (by omega : i ≤ j)] at hf0; exact hf0
    field_simp [show ((Nat.factorial (j - i) : ℝ) * (Nat.factorial (2 * i) : ℝ)) ≠ 0 by positivity]
    rw [hfac] at h1 ⊢; push_cast; linear_combination h1 + ((j : ℝ) - i) * h2
private lemma coeff_T_comp_two_mul_X_sub_one_of_le {j i : ℕ} (hj : 1 ≤ j) (hij : i ≤ j) :
    ((Polynomial.Chebyshev.T ℝ j).comp (2 * X - 1)).coeff i = (j : ℝ) * (-1 : ℝ) ^ (j - i) *
      ((Nat.factorial (j + i - 1) : ℝ) /
        ((Nat.factorial (j - i) : ℝ) * (Nat.factorial (2 * i) : ℝ))) * (4 : ℝ) ^ i := by
  have hsign : (-1 : ℝ) ^ (j + i) = (-1 : ℝ) ^ (j - i) := by
    rw [show j + i = (j - i) + 2 * i by omega, pow_add, pow_mul]; norm_num
  rw [coeff_T_comp_eq_choose hj i, choose_sum_div_two_eq_factorial hj hij, hsign]; ring
/-- Monomial expansion of shifted first-kind Chebyshev polynomials $T_j(2X - 1)$ for $j \ge 1$. -/
theorem chebyshev_T_comp_two_mul_X_sub_one_eq_sum {j : ℕ} (hj : 1 ≤ j) :
    (Polynomial.Chebyshev.T ℝ j).comp (2 * X - 1) = ∑ i ∈ Finset.range (j + 1),
      C ((j : ℝ) * (-1 : ℝ) ^ (j - i) * ((Nat.factorial (j + i - 1) : ℝ) /
        ((Nat.factorial (j - i) : ℝ) * (Nat.factorial (2 * i) : ℝ))) * (4 : ℝ) ^ i) * X ^ i := by
  ext k; rw [finsetSum_coeff]; simp_rw [coeff_C_mul, coeff_X_pow]
  rcases le_or_gt k j with hkj | hjk
  · rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik.symm])
      (fun hk ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkj)) hk),
      coeff_T_comp_two_mul_X_sub_one_of_le hj hkj]; simp
  · rw [coeff_T_comp_eq_choose hj k, Nat.choose_eq_zero_of_lt (by omega : j + k < 2 * k),
      Nat.choose_eq_zero_of_lt (by omega : j + k - 1 < 2 * k)]
    simp only [add_zero, CharP.cast_eq_zero, zero_div, mul_zero, zero_mul]
    exact (Finset.sum_eq_zero fun i hi ↦ by
      have hik : i ≠ k := by have := Finset.mem_range.mp hi; omega
      simp [hik.symm]).symm
/-- Canonical-basis fractional-integral coefficient sequence for `shiftedScaledChebyshev j`. -/
noncomputable def chebyshevFracIntCoeff (α : ℝ) (j i : ℕ) : ℝ :=
  if j = 0 then if i = 0 then (Real.Gamma (α + 1))⁻¹ else 0 else (j : ℝ) * Real.sqrt 2 *
    ((-1 : ℝ) ^ (j - i) * (((Nat.factorial (j + i - 1) : ℝ) * (Nat.factorial i : ℝ)) /
      ((Nat.factorial (j - i) : ℝ) * Real.Gamma (α + (i : ℝ) + 1) *
        ∏ k ∈ Finset.Icc 1 (2 * i), ((k : ℝ) / 2))))
theorem chebyshevFracIntCoeff_def (α : ℝ) (j i : ℕ) : chebyshevFracIntCoeff α j i =
    if j = 0 then if i = 0 then (Real.Gamma (α + 1))⁻¹ else 0 else (j : ℝ) * Real.sqrt 2 *
      ((-1 : ℝ) ^ (j - i) * (((Nat.factorial (j + i - 1) : ℝ) * (Nat.factorial i : ℝ)) /
        ((Nat.factorial (j - i) : ℝ) * Real.Gamma (α + (i : ℝ) + 1) *
          ∏ k ∈ Finset.Icc 1 (2 * i), ((k : ℝ) / 2)))) := by
  change (if j = 0 then if i = 0 then (Real.Gamma (α + 1))⁻¹ else 0 else _) = _; rfl
private lemma canonicalFracIntCoeff_shiftedScaledChebyshev_eq {α : ℝ} (hα : 0 < α) {j i : ℕ}
    (hij : i ≤ j) : canonicalFracIntCoeff (shiftedScaledChebyshev j) α i =
      chebyshevFracIntCoeff α j i := by
  cases j with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hij
            simp [canonicalFracIntCoeff_def, chebyshevFracIntCoeff_def]
  | succ m =>
    rw [canonicalFracIntCoeff_def, shiftedScaledChebyshev_succ, coeff_C_mul,
      show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      coeff_T_comp_two_mul_X_sub_one_of_le (Nat.succ_pos m) hij,
      chebyshevFracIntCoeff_def, ite_eq_right (Nat.succ_ne_zero m), prod_Icc_div_two_eq]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * i)),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1 - i)),
      (by positivity : (4 : ℝ) ^ i ≠ 0), (Real.Gamma_pos_of_pos (by positivity)).ne']
/-- Degree-$0$ fractional integral $I_{0^+}^\alpha P_0(c) = c^\alpha / \Gamma(\alpha + 1)$. -/
theorem riemannLiouvilleIntegral_shiftedScaledChebyshev_zero {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) :
    riemannLiouvilleIntegral α 0 (fun x ↦ (shiftedScaledChebyshev 0).eval x) c =
      c ^ α / Real.Gamma (α + 1) := by
  simpa [div_eq_mul_inv, mul_comm] using riemannLiouvilleIntegral_pow hα 0 hc
/-- Closed-form expansion of $I_{0^+}^\alpha P_j(c)$ for `shiftedScaledChebyshev j` ($j \ge 1$). -/
theorem riemannLiouvilleIntegral_shiftedScaledChebyshev_of_one_le {α c : ℝ} {j : ℕ} (hα : 0 < α)
    (hc : 0 ≤ c) (hj : 1 ≤ j) : riemannLiouvilleIntegral α 0
      (fun x ↦ (shiftedScaledChebyshev j).eval x) c = (j : ℝ) * Real.sqrt 2 *
        ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - i) *
          (((Nat.factorial (j + i - 1) : ℝ) * (Nat.factorial i : ℝ)) /
            ((Nat.factorial (j - i) : ℝ) * Real.Gamma (α + (i : ℝ) + 1) *
              ∏ k ∈ Finset.Icc 1 (2 * i), ((k : ℝ) / 2))) * c ^ ((i : ℝ) + α) := by
  rw [riemannLiouvilleIntegral_eval_eq_sum hα hc (natDegree_shiftedScaledChebyshev j).le,
    Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [canonicalFracIntCoeff_shiftedScaledChebyshev_eq hα
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
    chebyshevFracIntCoeff_def, ite_eq_right (by omega)]; ring
/-- Equivalence of `fracIntThreeVec` and `fractionalHorner` on `shiftedScaledChebyshev`. -/
theorem fracIntThreeVec_chebyshevOrthonormal_eq_fractionalHorner {s : ℕ} {α c : ℝ} (hα : 0 < α)
    (hc : 0 ≤ c) (j : Fin (s + 1)) : fracIntThreeVec chebyshevOrthonormalA chebyshevOrthonormalB
      chebyshevOrthonormalD s α c j = fractionalHorner (chebyshevFracIntCoeff α j) j α c ∧
      fractionalHorner (chebyshevFracIntCoeff α j) j α c =
        riemannLiouvilleIntegral α 0 (fun x ↦ (shiftedScaledChebyshev j).eval x) c := by
  have hhorner : fractionalHorner (chebyshevFracIntCoeff α j) j α c =
      riemannLiouvilleIntegral α 0 (fun x ↦ (shiftedScaledChebyshev j).eval x) c := by
    rw [fractionalHorner_eq_sum hα hc,
      riemannLiouvilleIntegral_eval_eq_sum hα hc (natDegree_shiftedScaledChebyshev j).le]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [canonicalFracIntCoeff_shiftedScaledChebyshev_eq hα
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  exact ⟨by rw [fracIntThreeVec_eq_riemannLiouvilleIntegral hα hc j,
    ← shiftedScaledChebyshev_eq_threeTermPoly, hhorner], hhorner⟩

/-! ### Unscaled Recurrence Sequences `\label{ceby}` and Normalization Discrepancy Witnesses -/

/-- Unscaled Chebyshev recurrence sequence $a_j$ ($a_1 = 2$, $a_j = 4$ for $j \ge 2$). -/
def chebyshevUnscaledA (j : ℕ) : ℝ := if j = 0 then 0 else if j = 1 then 2 else 4
theorem chebyshevUnscaledA_def (j : ℕ) : chebyshevUnscaledA j =
    if j = 0 then 0 else if j = 1 then 2 else 4 := by rfl
@[simp, grind =] theorem chebyshevUnscaledA_zero : chebyshevUnscaledA 0 = 0 := by
  simp [chebyshevUnscaledA_def]
@[simp, grind =] theorem chebyshevUnscaledA_one : chebyshevUnscaledA 1 = 2 := by
  simp [chebyshevUnscaledA_def]
@[simp, grind =] theorem chebyshevUnscaledA_add_two (j : ℕ) : chebyshevUnscaledA (j + 2) = 4 := by
  rw [chebyshevUnscaledA_def, ite_eq_right (by omega), ite_eq_right (by omega)]
/-- Unscaled Chebyshev recurrence sequence $b_j$ ($b_1 = 1$, $b_j = 2$ for $j \ge 2$). -/
def chebyshevUnscaledB (j : ℕ) : ℝ := if j = 0 then 0 else if j = 1 then 1 else 2
theorem chebyshevUnscaledB_def (j : ℕ) : chebyshevUnscaledB j =
    if j = 0 then 0 else if j = 1 then 1 else 2 := by rfl
@[simp, grind =] theorem chebyshevUnscaledB_zero : chebyshevUnscaledB 0 = 0 := by
  simp [chebyshevUnscaledB_def]
@[simp, grind =] theorem chebyshevUnscaledB_one : chebyshevUnscaledB 1 = 1 := by
  simp [chebyshevUnscaledB_def]
@[simp, grind =] theorem chebyshevUnscaledB_add_two (j : ℕ) : chebyshevUnscaledB (j + 2) = 2 := by
  rw [chebyshevUnscaledB_def, ite_eq_right (by omega), ite_eq_right (by omega)]
/-- Unscaled Chebyshev recurrence sequence $d_j$ ($d_0 = d_1 = 0$, $d_j = 1$ for $j \ge 2$). -/
def chebyshevUnscaledD (j : ℕ) : ℝ := if j ≤ 1 then 0 else 1
theorem chebyshevUnscaledD_def (j : ℕ) :
    chebyshevUnscaledD j = if j ≤ 1 then 0 else 1 := by rfl
@[simp, grind =] theorem chebyshevUnscaledD_zero : chebyshevUnscaledD 0 = 0 := by
  simp [chebyshevUnscaledD_def]
@[simp, grind =] theorem chebyshevUnscaledD_one : chebyshevUnscaledD 1 = 0 := by
  simp [chebyshevUnscaledD_def]
@[simp, grind =] theorem chebyshevUnscaledD_add_two (j : ℕ) : chebyshevUnscaledD (j + 2) = 1 := by
  rw [chebyshevUnscaledD_def, ite_eq_right (by omega)]
/-- The unscaled sequences `chebyshevUnscaledA/B/D` generate $T_j(2X - 1)$ for all $j \ge 0$. -/
theorem threeTermPoly_chebyshevUnscaled_eq_T_comp (j : ℕ) :
    threeTermPoly chebyshevUnscaledA chebyshevUnscaledB chebyshevUnscaledD j =
      (Polynomial.Chebyshev.T ℝ j).comp (2 * X - 1) := by
  induction j using Nat.twoStepInduction with
  | zero => simp | one => simp [C_ofNat] | more k ih0 ih1 =>
    rw [threeTermPoly_add_two, chebyshevUnscaledA_add_two, chebyshevUnscaledB_add_two,
      chebyshevUnscaledD_add_two, ih1, ih0, show Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
        2 * X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.T ℝ k by
        simp [Nat.cast_add], sub_comp, mul_comp, mul_comp, ofNat_comp, X_comp]
    simp only [C_ofNat, map_one]; ring
/-- For $j \ge 1$, `shiftedScaledChebyshev j` equals $\sqrt{2}$ times the unscaled polynomial. -/
theorem shiftedScaledChebyshev_eq_sqrt_two_mul_unscaled {j : ℕ} (hj : 1 ≤ j) :
    shiftedScaledChebyshev j = C (Real.sqrt 2) *
      threeTermPoly chebyshevUnscaledA chebyshevUnscaledB chebyshevUnscaledD j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp [shiftedScaledChebyshev_succ, threeTermPoly_chebyshevUnscaled_eq_T_comp]
/-- Closed-form Riemann–Liouville fractional integral of the unscaled polynomial for $j \ge 1$. -/
theorem riemannLiouvilleIntegral_threeTermPoly_chebyshevUnscaled_of_one_le {α c : ℝ} {j : ℕ}
    (hα : 0 < α) (hc : 0 ≤ c) (hj : 1 ≤ j) : riemannLiouvilleIntegral α 0
      (fun x ↦ (threeTermPoly chebyshevUnscaledA chebyshevUnscaledB chebyshevUnscaledD j).eval x)
      c = (j : ℝ) * ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - i) *
        (((Nat.factorial (j + i - 1) : ℝ) * (Nat.factorial i : ℝ)) /
          ((Nat.factorial (j - i) : ℝ) * Real.Gamma (α + (i : ℝ) + 1) *
            ∏ k ∈ Finset.Icc 1 (2 * i), ((k : ℝ) / 2))) * c ^ ((i : ℝ) + α) := by
  have hrel := riemannLiouvilleIntegral_shiftedScaledChebyshev_of_one_le (c := c) hα hc hj
  rw [show (fun x ↦ (shiftedScaledChebyshev j).eval x) = Real.sqrt 2 • fun x ↦
      (threeTermPoly chebyshevUnscaledA chebyshevUnscaledB chebyshevUnscaledD j).eval x by
      ext x; rw [shiftedScaledChebyshev_eq_sqrt_two_mul_unscaled hj, eval_mul, eval_C,
        Pi.smul_apply, smul_eq_mul], riemannLiouvilleIntegral_const_smul, smul_eq_mul] at hrel
  exact mul_left_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two) (by linear_combination hrel)
/-- Under `chebyshevUnitWeight`, the degree-$1$ unscaled polynomial has squared norm $1 / 2$. -/
theorem integral_chebyshevUnitWeight_threeTermPoly_unscaled_one_sq :
    ∫ c in (0 : ℝ)..1, chebyshevUnitWeight c *
      ((threeTermPoly chebyshevUnscaledA chebyshevUnscaledB chebyshevUnscaledD 1).eval c) ^ 2 =
      1 / 2 := by
  have hortho : ∫ c in (0 : ℝ)..1, chebyshevUnitWeight c * (shiftedScaledChebyshev 1).eval c *
      (shiftedScaledChebyshev 1).eval c = 1 := by
    simpa using integral_chebyshevUnitWeight_shiftedScaledChebyshev_mul 1 1
  rw [show (fun c ↦ chebyshevUnitWeight c * (shiftedScaledChebyshev 1).eval c *
        (shiftedScaledChebyshev 1).eval c) = fun c ↦ 2 * (chebyshevUnitWeight c *
        ((threeTermPoly chebyshevUnscaledA chebyshevUnscaledB chebyshevUnscaledD 1).eval c) ^ 2) by
      ext c; rw [shiftedScaledChebyshev_eq_sqrt_two_mul_unscaled le_rfl, eval_mul, eval_C]
      linear_combination chebyshevUnitWeight c *
        ((threeTermPoly chebyshevUnscaledA chebyshevUnscaledB chebyshevUnscaledD 1).eval c) ^ 2 *
        Real.mul_self_sqrt zero_le_two, intervalIntegral.integral_const_mul] at hortho; linarith
/-- The degree-$1$ unscaled `\label{ceby}` polynomial does not have unit squared $L^2$ norm. -/
theorem integral_chebyshevUnitWeight_threeTermPoly_unscaled_one_sq_ne_one :
    ∫ c in (0 : ℝ)..1, chebyshevUnitWeight c *
      ((threeTermPoly chebyshevUnscaledA chebyshevUnscaledB chebyshevUnscaledD 1).eval c) ^ 2 ≠
      1 := by rw [integral_chebyshevUnitWeight_threeTermPoly_unscaled_one_sq]; norm_num
/-- At $\alpha = 1 / 2$ and $c = 1$, the fractional integral of the degree-$1$ unscaled
Chebyshev polynomial differs from that of `shiftedScaledChebyshev 1`. -/
theorem fracIntThreeVec_chebyshevUnscaled_ne_cebint_witness : riemannLiouvilleIntegral (1 / 2) 0
    (fun x ↦ (threeTermPoly chebyshevUnscaledA chebyshevUnscaledB chebyshevUnscaledD 1).eval x) 1 ≠
    riemannLiouvilleIntegral (1 / 2) 0 (fun x ↦ (shiftedScaledChebyshev 1).eval x) 1 := by
  set P1 := threeTermPoly chebyshevUnscaledA chebyshevUnscaledB chebyshevUnscaledD 1
  have hval : riemannLiouvilleIntegral (1 / 2) 0 (fun x ↦ P1.eval x) 1 =
      (2 / 3 : ℝ) / Real.Gamma (1 / 2) := by
    rw [riemannLiouvilleIntegral_threeTermPoly_eq_div,
      unnormalizedRLIntegral_threeTermPoly_one (by norm_num),
      unnormalizedRLIntegral_threeTermPoly_zero (by norm_num) zero_le_one,
      unnormalizedRLIntegral_threeTermPoly_zero (by positivity) zero_le_one]
    simp only [chebyshevUnscaledA_one, chebyshevUnscaledB_one, Real.one_rpow]; norm_num
  have hpos : 0 < riemannLiouvilleIntegral (1 / 2) 0 (fun x ↦ P1.eval x) 1 :=
    hval ▸ div_pos (by norm_num) (Real.Gamma_pos_of_pos (by norm_num))
  rw [show (fun x ↦ (shiftedScaledChebyshev 1).eval x) = Real.sqrt 2 • fun x ↦ P1.eval x by
      ext x; rw [shiftedScaledChebyshev_eq_sqrt_two_mul_unscaled le_rfl, eval_mul, eval_C,
        Pi.smul_apply, smul_eq_mul], riemannLiouvilleIntegral_const_smul, smul_eq_mul]
  intro heq; have hs2_gt : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  nlinarith
/-- At $\alpha = 1 / 2$ and $c = 1$, `fracIntThreeVec` on the unscaled `\label{ceby}` recurrence
differs from the `\label{cebint}` Horner evaluation. -/
theorem fracIntThreeVec_chebyshevUnscaled_ne_fractionalHorner :
    fracIntThreeVec chebyshevUnscaledA chebyshevUnscaledB chebyshevUnscaledD 1 (1 / 2) 1 1 ≠
      fractionalHorner (chebyshevFracIntCoeff (1 / 2) 1) 1 (1 / 2) 1 := by
  have hhorner := (fracIntThreeVec_chebyshevOrthonormal_eq_fractionalHorner (s := 1)
    (by norm_num : (0 : ℝ) < 1 / 2) zero_le_one 1).2; simp only [Fin.val_one] at hhorner
  rw [fracIntThreeVec_eq_riemannLiouvilleIntegral (by norm_num : (0 : ℝ) < 1 / 2) zero_le_one
      (1 : Fin 2), hhorner]; exact fracIntThreeVec_chebyshevUnscaled_ne_cebint_witness

end Papers.arxiv_2205_11182

end
