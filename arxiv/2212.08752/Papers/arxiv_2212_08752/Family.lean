module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Fang, Anton Mosunov, "A Lower Bound
   for the Area of the Fundamental Region of a Binary Form", arXiv:2212.08752,
   https://arxiv.org/abs/2212.08752. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08752.Auxiliary
public import Papers.arxiv_2212_08752.Defs
public import Papers.arxiv_2212_08752.MainTheorem

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The Family `F_{n,r}`, Asymptotics, Discriminant Positivity, and Open Conjectures

Formalizes the extremal binary-form family `F_{n,r}` studied by Jason Fang and Anton Mosunov
(`arXiv:2212.08752`), proved under standard Lean axioms.

## Main declarations

* `familyForm`, `familyForm_def`, `isHomogeneous_familyForm`, `familyForm_ne_zero`,
  `realProjRootCount_familyForm`: definition and root count on `ℝℙ¹`.
* `formHeight_familyForm`, `formHeight_familyForm_of_le`, `formHeight_familyForm_self`,
  `formHeight_familyForm_zero`: exact height formulas.
* `norm_evalReal_familyForm_zero`, `fundamentalArea_familyForm_zero`,
  `formHeight_rpow_mul_fundamentalArea_familyForm_zero`, `sumSqPowForm`,
  `formHeight_rpow_mul_fundamentalArea_smul_familyForm_zero_le`,
  `formHeight_rpow_mul_fundamentalArea_sumSqPowForm_le`: the `r = 0` family and `(x^2 + y^2)^m`
  global minimizers of `h_F^{2/\deg F} A_F`.
* `norm_evalReal_familyForm_cos_sin`, `fundamentalAreaENNReal_familyForm_eq_top`,
  `fundamentalArea_familyForm`, `formHeight_rpow_mul_fundamentalAreaENNReal_familyForm`,
  `two_rpow_mul_pi_le_familyForm_beta`: exact area and invariant formulas for `F_{n,r}`, including
  divergence for `n ∈ {1, 2}`, `r ≥ 1`, and instantiation of the main lower bound on `F_{n,r}`.
* `tendsto_formHeight_mul_fundamentalArea_familyForm_self`,
  `tendsto_formHeight_rpow_mul_fundamentalArea_familyForm_self`: limit `4π` as `n → ∞`.
* `binaryFormDiscr_familyForm_self_re_pos`, `discr_rpow_mul_fundamentalArea_of_isGL2REquiv`,
  `FangMosunovConjectureFor`, `FangMosunovConjecture`, `fangMosunovConjectureFor_zero`,
  `fangMosunovConjectureFor_of_le_two`, `BeanMaximalAreaConjectureFor`,
  `BeanMaximalAreaConjecture`: discriminant positivity of `F_{n,n}`, `GL₂(ℝ)` invariance, the two
  open conjectures from Section 1, and unconditional proofs of the `r = 0` and `n ≤ 2` cases.

## Source correspondence

* Section 1 (lines 194–255, including Equation (5) `\label{eq:Fnr}`, Conjecture 1.2
  `\label{conj:main}`, and Bean's Conjecture 1.3) and Section 4 (`\label{sec:Gnr}`, lines
  624–660).
-/

public section

open Matrix MeasureTheory Set intervalIntegral Filter
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2212_08752

/-! ### Definition, homogeneity, nonvanishing, and `ℝℙ¹` root count of `F_{n,r}` -/

/-- The binary form `F_{n,r}(x, y) = (x - i y)^{n - r} ∏_{k=1}^r (x sin(kπ/r) - y cos(kπ/r))`. -/
noncomputable def familyForm (n r : ℕ) : MvPolynomial (Fin 2) ℂ :=
  linearForm Complex.I 1 ^ (n - r) *
    ∏ k ∈ Finset.Icc 1 r,
      linearForm (Real.cos ((k : ℝ) * Real.pi / (r : ℝ)))
        (Real.sin ((k : ℝ) * Real.pi / (r : ℝ)))

/-- Definitional unfolding of `familyForm`. -/
theorem familyForm_def (n r : ℕ) :
    familyForm n r =
      linearForm Complex.I 1 ^ (n - r) *
        ∏ k ∈ Finset.Icc 1 r,
          linearForm (Real.cos ((k : ℝ) * Real.pi / (r : ℝ)))
            (Real.sin ((k : ℝ) * Real.pi / (r : ℝ))) := by rfl

/-- When `r = 0`, `familyForm n 0 = (x - i y)^n`. -/
theorem familyForm_zero (n : ℕ) : familyForm n 0 = linearForm Complex.I 1 ^ n := by
  simp [familyForm_def]

/-- When `r = n`, `familyForm n n = ∏ k ∈ Icc 1 n, (x sin(kπ/n) - y cos(kπ/n))`. -/
theorem familyForm_self (n : ℕ) :
    familyForm n n =
      ∏ k ∈ Finset.Icc 1 n,
        linearForm (Real.cos ((k : ℝ) * Real.pi / (n : ℝ)))
          (Real.sin ((k : ℝ) * Real.pi / (n : ℝ))) := by
  simp [familyForm_def]

private theorem linearForm_trig_ne_zero (θ : ℝ) :
    linearForm (Real.cos θ : ℂ) (Real.sin θ : ℂ) ≠ 0 := by
  rw [ne_eq, linearForm_eq_zero_iff]
  rintro ⟨hc, hs⟩
  have hc0 : Real.cos θ = 0 := Complex.ofReal_eq_zero.mp hc
  have hs0 : Real.sin θ = 0 := Complex.ofReal_eq_zero.mp hs
  have h1 := Real.sin_sq_add_cos_sq θ
  rw [hc0, hs0] at h1
  norm_num at h1

private theorem linearForm_I_one_ne_zero : linearForm Complex.I 1 ≠ 0 := by
  simp [linearForm_eq_zero_iff]

/-- When `r ≤ n`, `familyForm n r` is homogeneous of degree `n`. -/
theorem isHomogeneous_familyForm {n r : ℕ} (hr : r ≤ n) :
    (familyForm n r).IsHomogeneous n := by
  rw [familyForm_def]
  have h1 : (linearForm Complex.I 1 ^ (n - r)).IsHomogeneous (n - r) := by
    simpa using (isHomogeneous_linearForm Complex.I 1).pow (n - r)
  have h2 : (∏ k ∈ Finset.Icc 1 r,
      linearForm (Real.cos ((k : ℝ) * Real.pi / (r : ℝ)))
        (Real.sin ((k : ℝ) * Real.pi / (r : ℝ)))).IsHomogeneous r := by
    simpa [Nat.card_Icc] using MvPolynomial.IsHomogeneous.prod (Finset.Icc 1 r)
      (fun k ↦ linearForm (Real.cos ((k : ℝ) * Real.pi / (r : ℝ)))
        (Real.sin ((k : ℝ) * Real.pi / (r : ℝ)))) 1
      fun k _ ↦ isHomogeneous_linearForm _ _
  have hmul := h1.mul h2
  rwa [Nat.sub_add_cancel hr] at hmul

/-- For all `n` and `r`, `familyForm n r ≠ 0`. -/
theorem familyForm_ne_zero (n r : ℕ) : familyForm n r ≠ 0 := by
  rw [familyForm_def]
  refine mul_ne_zero (pow_ne_zero _ linearForm_I_one_ne_zero) ?_
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ linearForm_trig_ne_zero _

/-- When `r ≤ n`, `familyForm n r` has `r` roots on `ℝℙ¹`, counting multiplicity. -/
theorem realProjRootCount_familyForm {n r : ℕ} (hr : r ≤ n) :
    realProjRootCount n (familyForm n r) = r := by
  rw [familyForm_def]
  have h1 : (linearForm Complex.I 1 ^ (n - r)).IsHomogeneous (n - r) := by
    simpa using (isHomogeneous_linearForm Complex.I 1).pow (n - r)
  have h2 : (∏ k ∈ Finset.Icc 1 r,
      linearForm (Real.cos ((k : ℝ) * Real.pi / (r : ℝ)))
        (Real.sin ((k : ℝ) * Real.pi / (r : ℝ)))).IsHomogeneous r := by
    simpa [Nat.card_Icc] using MvPolynomial.IsHomogeneous.prod (Finset.Icc 1 r)
      (fun k ↦ linearForm (Real.cos ((k : ℝ) * Real.pi / (r : ℝ)))
        (Real.sin ((k : ℝ) * Real.pi / (r : ℝ)))) 1
      fun k _ ↦ isHomogeneous_linearForm _ _
  have h10 : linearForm Complex.I 1 ^ (n - r) ≠ 0 :=
    pow_ne_zero _ linearForm_I_one_ne_zero
  have h20 : (∏ k ∈ Finset.Icc 1 r,
      linearForm (Real.cos ((k : ℝ) * Real.pi / (r : ℝ)))
        (Real.sin ((k : ℝ) * Real.pi / (r : ℝ)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ linearForm_trig_ne_zero _
  have hmul := realProjRootCount_mul h1 h2 h10 h20
  rw [Nat.sub_add_cancel hr] at hmul
  have hc1 : realProjRootCount (n - r) (linearForm Complex.I 1 ^ (n - r)) = 0 := by
    have hpow := realProjRootCount_pow (isHomogeneous_linearForm Complex.I 1)
      linearForm_I_one_ne_zero (n - r)
    rw [one_mul] at hpow
    rw [hpow, realProjRootCount_linearForm_of_im_ne_zero (by simp), mul_zero]
  have hc2 : ∀ s : Finset ℕ,
      realProjRootCount s.card (∏ k ∈ s,
        linearForm (Real.cos ((k : ℝ) * Real.pi / (r : ℝ)))
          (Real.sin ((k : ℝ) * Real.pi / (r : ℝ)))) = s.card := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hsH : (∏ k ∈ s, linearForm (Real.cos ((k : ℝ) * Real.pi / (r : ℝ)))
          (Real.sin ((k : ℝ) * Real.pi / (r : ℝ)))).IsHomogeneous s.card := by
        simpa using MvPolynomial.IsHomogeneous.prod s
          (fun k ↦ linearForm (Real.cos ((k : ℝ) * Real.pi / (r : ℝ)))
            (Real.sin ((k : ℝ) * Real.pi / (r : ℝ)))) 1
          fun k _ ↦ isHomogeneous_linearForm _ _
      have hs0 : (∏ k ∈ s, linearForm (Real.cos ((k : ℝ) * Real.pi / (r : ℝ)))
          (Real.sin ((k : ℝ) * Real.pi / (r : ℝ)))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ linearForm_trig_ne_zero _
      rw [Finset.card_insert_of_notMem ha, add_comm s.card 1, Finset.prod_insert ha,
        realProjRootCount_mul (isHomogeneous_linearForm _ _) hsH
          (linearForm_trig_ne_zero _) hs0, ih]
      have hab : (Real.cos ((a : ℝ) * Real.pi / (r : ℝ)),
          Real.sin ((a : ℝ) * Real.pi / (r : ℝ))) ≠ 0 := by
        intro h0
        have h1sq := Real.sin_sq_add_cos_sq ((a : ℝ) * Real.pi / (r : ℝ))
        have hca := congrArg Prod.fst h0
        have hsa := congrArg Prod.snd h0
        dsimp at hca hsa
        rw [hca, hsa] at h1sq
        norm_num at h1sq
      rw [realProjRootCount_linearForm_real hab]
  have hc2_icc := hc2 (Finset.Icc 1 r)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc2_icc
  rw [hmul, hc1, zero_add, hc2_icc]

/-! ### Height of `F_{n,r}` -/

private theorem formHeight_linearForm_trig (θ : ℝ) :
    formHeight (linearForm (Real.cos θ : ℂ) (Real.sin θ : ℂ)) = 1 := by
  rw [formHeight_linearForm, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- Height of `F_{n,r}`: `h_{F_{n,r}} = 2^{(n - r)/2}` for all `n, r : ℕ`. -/
theorem formHeight_familyForm (n r : ℕ) :
    formHeight (familyForm n r) = (2 : ℝ) ^ (((n - r : ℕ) : ℝ) / 2) := by
  rw [familyForm_def, formHeight_mul, formHeight_pow, formHeight_linearForm, formHeight_prod]
  have h1 : Real.sqrt (‖Complex.I‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show (‖Complex.I‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 : ℝ) = 2 by norm_num, Real.sqrt_eq_rpow]
  have h2 : ∏ k ∈ Finset.Icc 1 r,
      formHeight (linearForm (Real.cos ((k : ℝ) * Real.pi / (r : ℝ)))
        (Real.sin ((k : ℝ) * Real.pi / (r : ℝ)))) = 1 :=
    Finset.prod_eq_one fun k _ ↦ formHeight_linearForm_trig _
  rw [h1, h2, mul_one, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) (n - r),
    ← Real.rpow_mul zero_le_two]
  congr 1; ring

/-- Height of `F_{n,r}` for `r ≤ n`: `h_{F_{n,r}} = 2^{(n - r)/2}` in `ℝ`. -/
theorem formHeight_familyForm_of_le {n r : ℕ} (hr : r ≤ n) :
    formHeight (familyForm n r) = (2 : ℝ) ^ (((n : ℝ) - (r : ℝ)) / 2) := by
  rw [formHeight_familyForm, Nat.cast_sub hr]

/-- Height of `F_{n,n}` is `1`. -/
@[simp, grind =]
theorem formHeight_familyForm_self (n : ℕ) : formHeight (familyForm n n) = 1 := by
  rw [formHeight_familyForm, Nat.sub_self, Nat.cast_zero, zero_div, Real.rpow_zero]

/-- Height of `F_{n,0}` is `2^{n/2}`. -/
theorem formHeight_familyForm_zero (n : ℕ) :
    formHeight (familyForm n 0) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
  rw [formHeight_familyForm, Nat.sub_zero]

/-! ### The `r = 0` family `F_{n,0}` and `(x^2 + y^2)^m` minimizers -/

private theorem norm_evalReal_linearForm_I_one (θ : ℝ) :
    ‖evalReal (linearForm Complex.I 1) (Real.cos θ, Real.sin θ)‖ = 1 := by
  rw [evalReal_linearForm, one_mul, Complex.norm_eq_sqrt_sq_add_sq]
  have hre : ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)).re = Real.cos θ := by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im]; ring
  have him : ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)).im = -Real.sin θ := by
    rw [Complex.sub_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re]; ring
  rw [hre, him, neg_sq, Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- On the unit circle, `‖F_{n,0}(cos θ, sin θ)‖ = 1` for all `n : ℕ` and `θ : ℝ`. -/
theorem norm_evalReal_familyForm_zero (n : ℕ) (θ : ℝ) :
    ‖evalReal (familyForm n 0) (Real.cos θ, Real.sin θ)‖ = 1 := by
  rw [familyForm_zero, evalReal_pow, norm_pow, norm_evalReal_linearForm_I_one, one_pow]

/-- For `n ≥ 1`, the `ℝ≥0∞`-valued fundamental area of `F_{n,0}` is `ENNReal.ofReal π`. -/
theorem fundamentalAreaENNReal_familyForm_zero {n : ℕ} (hn : 1 ≤ n) :
    fundamentalAreaENNReal (familyForm n 0) = ENNReal.ofReal Real.pi := by
  rw [fundamentalAreaENNReal_eq_lintegral_polar_pi hn (isHomogeneous_familyForm (Nat.zero_le n))]
  have hcongr : ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      (ENNReal.ofReal ‖evalReal (familyForm n 0) (Real.cos θ, Real.sin θ)‖) ^ (-(2 / (n : ℝ))) =
      ∫⁻ _θ in Set.Ioo (0 : ℝ) Real.pi, (1 : ℝ≥0∞) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    rw [norm_evalReal_familyForm_zero, ENNReal.ofReal_one, ENNReal.one_rpow]
  rw [hcongr, setLIntegral_one, Real.volume_Ioo, sub_zero]

/-- For `n ≥ 1`, `A_{F_{n,0}} = π`. -/
theorem fundamentalArea_familyForm_zero {n : ℕ} (hn : 1 ≤ n) :
    fundamentalArea (familyForm n 0) = Real.pi := by
  rw [fundamentalArea_def, fundamentalAreaENNReal_familyForm_zero hn,
    ENNReal.toReal_ofReal Real.pi_pos.le]

/-- For `n ≥ 1`, `h_{F_{n,0}}^{2/n} A_{F_{n,0}} = 2π`. -/
theorem formHeight_rpow_mul_fundamentalArea_familyForm_zero {n : ℕ} (hn : 1 ≤ n) :
    formHeight (familyForm n 0) ^ (2 / (n : ℝ)) * fundamentalArea (familyForm n 0) =
      2 * Real.pi := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [formHeight_familyForm_zero, fundamentalArea_familyForm_zero hn,
    ← Real.rpow_mul zero_le_two, show ((n : ℝ) / 2) * (2 / (n : ℝ)) = 1 by field_simp [hn_ne],
    Real.rpow_one]

/-- For `n ≥ 1` and `c ≠ 0`, `h_{c F_{n,0}}^{2/n} A_{c F_{n,0}} = 2π`. -/
theorem formHeight_rpow_mul_fundamentalArea_smul_familyForm_zero {n : ℕ} (hn : 1 ≤ n)
    {c : ℂ} (hc : c ≠ 0) :
    formHeight (c • familyForm n 0) ^ (2 / (n : ℝ)) * fundamentalArea (c • familyForm n 0) =
      2 * Real.pi := by
  rw [formHeight_rpow_mul_fundamentalArea_smul hn (isHomogeneous_familyForm (Nat.zero_le n)) hc,
    formHeight_rpow_mul_fundamentalArea_familyForm_zero hn]

/-- The even-degree binary form `c (x^2 + y^2)^m` attaining the minimum `2π` of
`h_F^{2/\deg F} A_F`. -/
noncomputable def sumSqPowForm (c : ℂ) (m : ℕ) : MvPolynomial (Fin 2) ℂ :=
  c • (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) ^ m

/-- Definitional unfolding of `sumSqPowForm`. -/
theorem sumSqPowForm_def (c : ℂ) (m : ℕ) :
    sumSqPowForm c m = c • (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) ^ m := by rfl

private theorem X0_sq_add_X1_sq_eq_linearForm_mul :
    (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) =
      linearForm Complex.I 1 * linearForm (-Complex.I) 1 := by
  simp only [linearForm_def, map_one, one_mul, map_neg]
  calc
    (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℂ)
      = MvPolynomial.X 0 ^ 2 - MvPolynomial.C (Complex.I ^ 2) * MvPolynomial.X 1 ^ 2 := by
        rw [Complex.I_sq, map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add]
    _ = (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1) *
          (MvPolynomial.X 0 - -MvPolynomial.C Complex.I * MvPolynomial.X 1) := by
        rw [map_pow]; ring

private theorem linearForm_neg_I_one_ne_zero : linearForm (-Complex.I) 1 ≠ 0 := by
  simp [linearForm_eq_zero_iff]

/-- `sumSqPowForm c m` is homogeneous of degree `2 * m`. -/
theorem isHomogeneous_sumSqPowForm (c : ℂ) (m : ℕ) :
    (sumSqPowForm c m).IsHomogeneous (2 * m) := by
  rw [sumSqPowForm_def, MvPolynomial.smul_eq_C_mul]
  have h1 :
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2) |>.pow 2).add
      (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2) |>.pow 2)
  have hpow :
      ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) ^ m).IsHomogeneous
        (2 * m) := by
    simpa using h1.pow m
  have hc : (MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin 2) c
  simpa [zero_add] using hc.mul hpow

/-- For `c ≠ 0`, `sumSqPowForm c m ≠ 0`. -/
theorem sumSqPowForm_ne_zero {c : ℂ} (hc : c ≠ 0) (m : ℕ) : sumSqPowForm c m ≠ 0 := by
  rw [sumSqPowForm_def, MvPolynomial.smul_eq_C_mul]
  refine mul_ne_zero (MvPolynomial.C_ne_zero.mpr hc) ?_
  rw [X0_sq_add_X1_sq_eq_linearForm_mul]
  exact pow_ne_zero m (mul_ne_zero linearForm_I_one_ne_zero linearForm_neg_I_one_ne_zero)

/-- For `c ≠ 0`, `sumSqPowForm c m` has `0` roots on `ℝℙ¹`. -/
theorem realProjRootCount_sumSqPowForm {c : ℂ} (hc : c ≠ 0) (m : ℕ) :
    realProjRootCount (2 * m) (sumSqPowForm c m) = 0 := by
  rw [sumSqPowForm_def, realProjRootCount_smul hc, X0_sq_add_X1_sq_eq_linearForm_mul]
  have hlin1 := isHomogeneous_linearForm Complex.I 1
  have hlin2 := isHomogeneous_linearForm (-Complex.I) 1
  have hsum : (linearForm Complex.I 1 * linearForm (-Complex.I) 1).IsHomogeneous 2 := by
    simpa using hlin1.mul hlin2
  have hsum_ne : linearForm Complex.I 1 * linearForm (-Complex.I) 1 ≠ 0 :=
    mul_ne_zero linearForm_I_one_ne_zero linearForm_neg_I_one_ne_zero
  rw [realProjRootCount_pow hsum hsum_ne m]
  have htwo : realProjRootCount 2 (linearForm Complex.I 1 * linearForm (-Complex.I) 1) = 0 := by
    have hmul := realProjRootCount_mul hlin1 hlin2
      linearForm_I_one_ne_zero linearForm_neg_I_one_ne_zero
    rw [show (1 : ℕ) + 1 = 2 by rfl] at hmul
    rw [hmul, realProjRootCount_linearForm_of_im_ne_zero (by simp),
      realProjRootCount_linearForm_of_im_ne_zero (by simp)]
  rw [htwo, mul_zero]

/-- For `m ≥ 1` and `c ≠ 0`, `h_{c(x^2 + y^2)^m}^{2/(2m)} A_{c(x^2 + y^2)^m} = 2π`. -/
theorem formHeight_rpow_mul_fundamentalArea_sumSqPowForm {c : ℂ} (hc : c ≠ 0) {m : ℕ}
    (hm : 1 ≤ m) :
    formHeight (sumSqPowForm c m) ^ (2 / ((2 * m : ℕ) : ℝ)) *
        fundamentalArea (sumSqPowForm c m) = 2 * Real.pi := by
  have hm2 : 1 ≤ 2 * m := by omega
  have hbase :
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2) |>.pow 2).add
      (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2) |>.pow 2)
  have hpow :
      ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) ^ m).IsHomogeneous
        (2 * m) := by
    simpa using hbase.pow m
  rw [sumSqPowForm_def, formHeight_rpow_mul_fundamentalArea_smul hm2 hpow hc]
  have hnorm_base : ∀ θ : ℝ,
      ‖evalReal ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) ^ m)
        (Real.cos θ, Real.sin θ)‖ = 1 := fun θ ↦ by
    rw [evalReal_pow, norm_pow]
    have h1 : evalReal (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℂ)
        (Real.cos θ, Real.sin θ) = 1 := by
      rw [evalReal_def]
      simp only [map_add, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    rw [h1, norm_one, one_pow]
  have hareaENN : fundamentalAreaENNReal
      ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) ^ m) =
      ENNReal.ofReal Real.pi := by
    rw [fundamentalAreaENNReal_eq_lintegral_polar_pi hm2 hpow]
    have hcongr : ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
        (ENNReal.ofReal ‖evalReal
          ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) ^ m)
          (Real.cos θ, Real.sin θ)‖) ^ (-(2 / ((2 * m : ℕ) : ℝ))) =
        ∫⁻ _θ in Set.Ioo (0 : ℝ) Real.pi, (1 : ℝ≥0∞) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      rw [hnorm_base θ, ENNReal.ofReal_one, ENNReal.one_rpow]
    rw [hcongr, setLIntegral_one, Real.volume_Ioo, sub_zero]
  have harea : fundamentalArea
      ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) ^ m) = Real.pi := by
    rw [fundamentalArea_def, hareaENN, ENNReal.toReal_ofReal Real.pi_pos.le]
  have hheight : formHeight
      ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) ^ m) =
      (2 : ℝ) ^ (m : ℝ) := by
    rw [formHeight_pow, X0_sq_add_X1_sq_eq_linearForm_mul, formHeight_mul, formHeight_linearForm,
      formHeight_linearForm]
    have h2 : Real.sqrt (‖Complex.I‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2) *
        Real.sqrt (‖-Complex.I‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2) = 2 := by
      rw [show (‖Complex.I‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 : ℝ) = 2 by norm_num,
        show (‖-Complex.I‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 : ℝ) = 2 by norm_num]
      exact Real.mul_self_sqrt zero_le_two
    rw [h2, Real.rpow_natCast]
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [hheight, harea, ← Real.rpow_mul zero_le_two, show (m : ℝ) * (2 / ((2 * m : ℕ) : ℝ)) = 1 by
    push_cast; field_simp [hm_ne], Real.rpow_one]

/-! ### Area and scaled invariant of `F_{n,r}` -/

/-- Polar modulus of `F_{n,r}` on the unit circle for `r ≥ 1`:
`‖F_{n,r}(cos θ, sin θ)‖ = 2^{-(r-1)} |sin(r θ)|`. -/
theorem norm_evalReal_familyForm_cos_sin {n r : ℕ} (hr : 1 ≤ r) (θ : ℝ) :
    ‖evalReal (familyForm n r) (Real.cos θ, Real.sin θ)‖ =
      (2 : ℝ) ^ (-((r : ℝ) - 1)) * |Real.sin ((r : ℝ) * θ)| := by
  rw [familyForm_def, evalReal_mul, evalReal_pow, norm_mul, norm_pow,
    norm_evalReal_linearForm_I_one, one_pow, one_mul, evalReal_prod, norm_prod]
  have hfac : ∀ k ∈ Finset.Icc 1 r,
      ‖evalReal (linearForm (Real.cos ((k : ℝ) * Real.pi / (r : ℝ)))
        (Real.sin ((k : ℝ) * Real.pi / (r : ℝ)))) (Real.cos θ, Real.sin θ)‖ =
      |Real.sin (θ - (k : ℝ) * Real.pi / (r : ℝ))| := fun k _ ↦ by
    rw [evalReal_linearForm]
    have htrigR : Real.sin ((k : ℝ) * Real.pi / (r : ℝ)) * Real.cos θ -
        Real.cos ((k : ℝ) * Real.pi / (r : ℝ)) * Real.sin θ =
        -Real.sin (θ - (k : ℝ) * Real.pi / (r : ℝ)) := by
      rw [Real.sin_sub]; ring
    have htrigC : (Real.sin ((k : ℝ) * Real.pi / (r : ℝ)) : ℂ) * (Real.cos θ : ℂ) -
        (Real.cos ((k : ℝ) * Real.pi / (r : ℝ)) : ℂ) * (Real.sin θ : ℂ) =
        ((-Real.sin (θ - (k : ℝ) * Real.pi / (r : ℝ)) : ℝ) : ℂ) := by
      exact_mod_cast htrigR
    rw [htrigC, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  rw [Finset.prod_congr rfl hfac, ← Finset.abs_prod, abs_prod_sin_sub_pi_div_eq hr θ]

private theorem lintegral_abs_sin_mul_rpow_Ioo_pi {r : ℕ} (hr : 1 ≤ r) (p : ℝ) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi, (ENNReal.ofReal |Real.sin ((r : ℝ) * θ)|) ^ (-p) =
      2 * ∫⁻ u in Set.Ioo (0 : ℝ) (Real.pi / 2), (ENNReal.ofReal (Real.sin u)) ^ (-p) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hpi2 : (0 : ℝ) < Real.pi / 2 := Real.pi_div_two_pos
  let f : ℝ → ℝ≥0∞ := fun u ↦ (ENNReal.ofReal |Real.sin u|) ^ (-p)
  have hf_meas : Measurable f :=
    (Real.continuous_sin.abs.measurable.ennreal_ofReal).pow_const _
  have hstep1 : ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi, f ((r : ℝ) * θ) =
      ENNReal.ofReal (r : ℝ)⁻¹ * ∫⁻ u in Set.Ioo (0 : ℝ) ((r : ℝ) * Real.pi), f u := by
    let g_emb : ℝ → ℝ := fun θ ↦ (r : ℝ) * θ
    have hg_meas : Measurable g_emb := measurable_const_mul (r : ℝ)
    have hmap : Measure.map g_emb volume = ENNReal.ofReal |(r : ℝ)⁻¹| • (volume : Measure ℝ) := by
      simpa [g_emb, smul_eq_mul, LinearMap.det_smul, Module.finrank_self] using
        (Measure.map_addHaar_smul (volume : Measure ℝ) hr_pos.ne')
    have himg : g_emb '' Set.Ioo (0 : ℝ) Real.pi = Set.Ioo (0 : ℝ) ((r : ℝ) * Real.pi) := by
      ext u; constructor
      · rintro ⟨θ, ⟨h0, hpi⟩, rfl⟩
        exact ⟨mul_pos hr_pos h0, mul_lt_mul_of_pos_left hpi hr_pos⟩
      · rintro ⟨h0, hlt⟩
        refine ⟨u / (r : ℝ), ⟨div_pos h0 hr_pos, (div_lt_iff₀' hr_pos).mpr hlt⟩, ?_⟩
        dsimp [g_emb]; field_simp [hr_pos.ne']
    have hpre : g_emb ⁻¹' Set.Ioo (0 : ℝ) ((r : ℝ) * Real.pi) = Set.Ioo (0 : ℝ) Real.pi := by
      rw [← himg, Set.preimage_image_eq _ (mul_right_injective₀ hr_pos.ne')]
    have hsm := setLIntegral_map (μ := (volume : Measure ℝ))
      (s := Set.Ioo (0 : ℝ) ((r : ℝ) * Real.pi)) measurableSet_Ioo hf_meas hg_meas
    rw [hmap, Measure.restrict_smul, lintegral_smul_measure, hpre,
      abs_of_pos (inv_pos.mpr hr_pos)] at hsm
    exact hsm.symm
  have hblocks : ∀ m : ℕ, ∫⁻ u in Set.Ioo (0 : ℝ) ((m : ℝ) * Real.pi), f u =
      (m : ℝ≥0∞) * ∫⁻ u in Set.Ioo (0 : ℝ) Real.pi, f u := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) * Real.pi := by positivity
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) ((m : ℝ) * Real.pi))
          (Set.Ioc ((m : ℝ) * Real.pi) (((m + 1 : ℕ) : ℝ) * Real.pi)) :=
        Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
      have hunion : Set.Ioc (0 : ℝ) ((m : ℝ) * Real.pi) ∪
          Set.Ioc ((m : ℝ) * Real.pi) (((m + 1 : ℕ) : ℝ) * Real.pi) =
          Set.Ioc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * Real.pi) :=
        Set.Ioc_union_Ioc_eq_Ioc hm_nn (by push_cast; linarith [Real.pi_pos])
      have himg_m : (fun u : ℝ ↦ u + (m : ℝ) * Real.pi) '' Set.Ioo (0 : ℝ) Real.pi =
          Set.Ioo ((m : ℝ) * Real.pi) (((m + 1 : ℕ) : ℝ) * Real.pi) := by
        ext y; constructor
        · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
          exact ⟨by linarith, by push_cast; linarith⟩
        · rintro ⟨h1, h2⟩
          refine ⟨y - (m : ℝ) * Real.pi, ⟨by linarith, by push_cast at h2; linarith⟩, by ring⟩
      have hper_m : ∀ u : ℝ, f (u + (m : ℝ) * Real.pi) = f u := fun u ↦ by
        simp [f, Real.sin_add_nat_mul_pi, abs_mul]
      have hshift_m : ∫⁻ u in Set.Ioo ((m : ℝ) * Real.pi) (((m + 1 : ℕ) : ℝ) * Real.pi), f u =
          ∫⁻ u in Set.Ioo (0 : ℝ) Real.pi, f u := by
        have hpres := measurePreserving_add_right (volume : Measure ℝ) ((m : ℝ) * Real.pi)
        have hemb := (Homeomorph.addRight ((m : ℝ) * Real.pi)).measurableEmbedding
        rw [← himg_m, ← hpres.setLIntegral_comp_emb hemb]
        simp [hper_m]
      rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← hunion, lintegral_union measurableSet_Ioc hdisj,
        ← setLIntegral_congr Ioo_ae_eq_Ioc, ← setLIntegral_congr Ioo_ae_eq_Ioc, ih, hshift_m,
        Nat.cast_succ, add_mul, one_mul]
  have hpi_half : ∫⁻ u in Set.Ioo (0 : ℝ) Real.pi, f u =
      2 * ∫⁻ u in Set.Ioo (0 : ℝ) (Real.pi / 2), (ENNReal.ofReal (Real.sin u)) ^ (-p) := by
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (Real.pi / 2)) (Set.Ioc (Real.pi / 2) Real.pi) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
    have hunion : Set.Ioc (0 : ℝ) (Real.pi / 2) ∪ Set.Ioc (Real.pi / 2) Real.pi =
        Set.Ioc (0 : ℝ) Real.pi := Set.Ioc_union_Ioc_eq_Ioc hpi2.le (by linarith)
    have hcongr1 : ∫⁻ u in Set.Ioo (0 : ℝ) (Real.pi / 2), f u =
        ∫⁻ u in Set.Ioo (0 : ℝ) (Real.pi / 2), (ENNReal.ofReal (Real.sin u)) ^ (-p) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hs : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le (by linarith [hu.2])
      dsimp [f]; rw [abs_of_nonneg hs]
    have hcongr2 : ∫⁻ u in Set.Ioo (Real.pi / 2) Real.pi, f u =
        ∫⁻ u in Set.Ioo (0 : ℝ) (Real.pi / 2), (ENNReal.ofReal (Real.sin u)) ^ (-p) := by
      have himg : (fun t : ℝ ↦ Real.pi - t) '' Set.Ioo (0 : ℝ) (Real.pi / 2) =
          Set.Ioo (Real.pi / 2) Real.pi := by
        ext u; constructor
        · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
        · rintro ⟨hu1, hu2⟩; exact ⟨Real.pi - u, ⟨by linarith, by linarith⟩, by ring⟩
      have hpres : MeasurePreserving (fun t : ℝ ↦ Real.pi - t) volume volume :=
        Measure.measurePreserving_sub_left volume Real.pi
      have hemb : MeasurableEmbedding (fun t : ℝ ↦ Real.pi - t) :=
        (Homeomorph.subLeft Real.pi).measurableEmbedding
      rw [← himg, ← hpres.setLIntegral_comp_emb hemb]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2])
      dsimp [f]; rw [Real.sin_pi_sub, abs_of_nonneg hs]
    rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← hunion, lintegral_union measurableSet_Ioc hdisj,
      ← setLIntegral_congr Ioo_ae_eq_Ioc, ← setLIntegral_congr Ioo_ae_eq_Ioc,
      hcongr1, hcongr2, two_mul]
  have hr_cancel : ENNReal.ofReal (r : ℝ)⁻¹ * (r : ℝ≥0∞) = 1 := by
    rw [show (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) by simp,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne',
      ENNReal.ofReal_one]
  change ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi, f ((r : ℝ) * θ) = _
  rw [hstep1, hblocks r, ← mul_assoc, hr_cancel, one_mul, hpi_half]

private theorem lintegral_familyForm_polar_pi {n r : ℕ} (hn : 1 ≤ n) (hr1 : 1 ≤ r) (hr : r ≤ n) :
    fundamentalAreaENNReal (familyForm n r) =
      ENNReal.ofReal ((2 : ℝ) ^ (2 * ((r : ℝ) - 1) / (n : ℝ)) * 2) *
        ∫⁻ u in Set.Ioo (0 : ℝ) (Real.pi / 2),
          (ENNReal.ofReal (Real.sin u)) ^ (-(2 / (n : ℝ))) := by
  have hc_pos : (0 : ℝ) < (2 : ℝ) ^ (-((r : ℝ) - 1)) := by positivity
  rw [fundamentalAreaENNReal_eq_lintegral_polar_pi hn (isHomogeneous_familyForm hr)]
  have hpow_const : (ENNReal.ofReal ((2 : ℝ) ^ (-((r : ℝ) - 1)))) ^ (-(2 / (n : ℝ))) =
      ENNReal.ofReal ((2 : ℝ) ^ (2 * ((r : ℝ) - 1) / (n : ℝ))) := by
    rw [ENNReal.ofReal_rpow_of_pos hc_pos, ← Real.rpow_mul zero_le_two]
    congr 2; ring
  have hcongr : ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      (ENNReal.ofReal ‖evalReal (familyForm n r) (Real.cos θ, Real.sin θ)‖) ^ (-(2 / (n : ℝ))) =
      ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal ((2 : ℝ) ^ (2 * ((r : ℝ) - 1) / (n : ℝ))) *
          (ENNReal.ofReal |Real.sin ((r : ℝ) * θ)|) ^ (-(2 / (n : ℝ))) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    rw [norm_evalReal_familyForm_cos_sin hr1 θ, ENNReal.ofReal_mul hc_pos.le,
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, hpow_const]
  have hmeas_sin : Measurable fun θ : ℝ ↦
      (ENNReal.ofReal |Real.sin ((r : ℝ) * θ)|) ^ (-(2 / (n : ℝ))) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).abs.measurable.ennreal_ofReal
      |>.pow_const _
  rw [hcongr, lintegral_const_mul _ hmeas_sin,
    lintegral_abs_sin_mul_rpow_Ioo_pi hr1 (2 / (n : ℝ)), ← mul_assoc,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul (by positivity)]

/-- For `n ∈ {1, 2}` and `1 ≤ r ≤ n`, the fundamental area of `F_{n,r}` diverges to `⊤`. -/
theorem fundamentalAreaENNReal_familyForm_eq_top {n r : ℕ} (hn : n ≤ 2) (hr1 : 1 ≤ r)
    (hr : r ≤ n) : fundamentalAreaENNReal (familyForm n r) = ⊤ := by
  have hn1 : 1 ≤ n := hr1.trans hr
  have hp : 1 ≤ 2 / (n : ℝ) := by
    have hn_le2 : (n : ℝ) ≤ 2 := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    exact (one_le_div hn_pos).mpr hn_le2
  rw [lintegral_familyForm_polar_pi hn1 hr1 hr,
    lintegral_sin_ennreal_rpow_Ioo_pi_div_two_eq_top hp, ENNReal.mul_top]
  exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)

/-- For `3 ≤ n` and `1 ≤ r ≤ n`, the `ℝ≥0∞`-valued fundamental area of `F_{n,r}` equals
`ENNReal.ofReal (2^{2(r-1)/n} * B(1/2 - 1/n, 1/2))`. -/
theorem fundamentalAreaENNReal_familyForm_of_ge_three {n r : ℕ} (hn : 3 ≤ n) (hr1 : 1 ≤ r)
    (hr : r ≤ n) :
    fundamentalAreaENNReal (familyForm n r) =
      ENNReal.ofReal ((2 : ℝ) ^ (2 * ((r : ℝ) - 1) / (n : ℝ)) *
        realTrigBeta (1 / 2 - 1 / (n : ℝ)) (1 / 2)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hpi2_nn : (0 : ℝ) ≤ Real.pi / 2 := Real.pi_div_two_pos.le
  have hp_gt : (-1 : ℝ) < -(2 / (n : ℝ)) := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : 2 / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by linarith)
    linarith
  have hint_sin : IntervalIntegrable (fun u : ℝ ↦ Real.sin u ^ (-(2 / (n : ℝ)))) volume 0
      (Real.pi / 2) :=
    intervalIntegrable_sin_rpow_zero_pi_div_two hp_gt
  have hint_on : IntegrableOn (fun u : ℝ ↦ Real.sin u ^ (-(2 / (n : ℝ))))
      (Set.Ioo (0 : ℝ) (Real.pi / 2)) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi2_nn).mp hint_sin).mono_set
      Ioo_subset_Ioc_self
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2))]
      fun u : ℝ ↦ Real.sin u ^ (-(2 / (n : ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hs : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le (by linarith [hu.2])
    exact Real.rpow_nonneg hs _
  have hlin_eq : ∫⁻ u in Set.Ioo (0 : ℝ) (Real.pi / 2),
      (ENNReal.ofReal (Real.sin u)) ^ (-(2 / (n : ℝ))) =
      ENNReal.ofReal (∫ u : ℝ in (0 : ℝ)..(Real.pi / 2), Real.sin u ^ (-(2 / (n : ℝ)))) := by
    have hcongr : ∫⁻ u in Set.Ioo (0 : ℝ) (Real.pi / 2),
        (ENNReal.ofReal (Real.sin u)) ^ (-(2 / (n : ℝ))) =
        ∫⁻ u in Set.Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal (Real.sin u ^ (-(2 / (n : ℝ)))) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hs : 0 < Real.sin u :=
        Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
      exact ENNReal.ofReal_rpow_of_pos hs
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_on hnonneg,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hpi2_nn]
  have hbeta : 2 * ∫ u : ℝ in (0 : ℝ)..(Real.pi / 2), Real.sin u ^ (-(2 / (n : ℝ))) =
      realTrigBeta (1 / 2 - 1 / (n : ℝ)) (1 / 2) := by
    have hexp : 2 * (1 / 2 - 1 / (n : ℝ)) - 1 = -(2 / (n : ℝ)) := by ring
    rw [← hexp, two_mul_integral_sin_rpow_eq_realTrigBeta]
  rw [lintegral_familyForm_polar_pi hn1 hr1 hr, hlin_eq,
    ← ENNReal.ofReal_mul (by positivity), mul_assoc, hbeta]

/-- For `3 ≤ n` and `r ≤ n`, `fundamentalAreaENNReal (familyForm n r) ≠ ⊤`. -/
theorem fundamentalAreaENNReal_familyForm_ne_top {n r : ℕ} (hn : 3 ≤ n) (hr : r ≤ n) :
    fundamentalAreaENNReal (familyForm n r) ≠ ⊤ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · rw [fundamentalAreaENNReal_familyForm_zero (by omega)]
    exact ENNReal.ofReal_ne_top
  · rw [fundamentalAreaENNReal_familyForm_of_ge_three hn hr1 hr]
    exact ENNReal.ofReal_ne_top

/-- For `3 ≤ n` and `1 ≤ r ≤ n`, `A_{F_{n,r}} = 2^{2(r-1)/n} B(1/2 - 1/n, 1/2)`. -/
theorem fundamentalArea_familyForm {n r : ℕ} (hn : 3 ≤ n) (hr1 : 1 ≤ r) (hr : r ≤ n) :
    fundamentalArea (familyForm n r) =
      (2 : ℝ) ^ (2 * ((r : ℝ) - 1) / (n : ℝ)) * realTrigBeta (1 / 2 - 1 / (n : ℝ)) (1 / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx_pos : 0 < 1 / 2 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
    linarith
  have hbeta_pos : 0 < realTrigBeta (1 / 2 - 1 / (n : ℝ)) (1 / 2) :=
    realTrigBeta_pos hx_pos (by norm_num)
  rw [fundamentalArea_def, fundamentalAreaENNReal_familyForm_of_ge_three hn hr1 hr,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) hbeta_pos.le)]

/-- For `3 ≤ n`, `A_{F_{n,n}} = 4^{1 - 1/n} B(1/2 - 1/n, 1/2)`. -/
theorem fundamentalArea_familyForm_self {n : ℕ} (hn : 3 ≤ n) :
    fundamentalArea (familyForm n n) =
      (4 : ℝ) ^ (1 - 1 / (n : ℝ)) * realTrigBeta (1 / 2 - 1 / (n : ℝ)) (1 / 2) := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [fundamentalArea_familyForm hn (by omega) le_rfl]
  congr 1
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
  congr 1; field_simp [hn_ne]

/-- Three-branch formula for the `ℝ≥0∞`-valued invariant `h_{F_{n,r}}^{2/n} A_{F_{n,r}}`. -/
theorem formHeight_rpow_mul_fundamentalAreaENNReal_familyForm {n r : ℕ} (hn : 1 ≤ n)
    (hr : r ≤ n) :
    ENNReal.ofReal (formHeight (familyForm n r) ^ (2 / (n : ℝ))) *
        fundamentalAreaENNReal (familyForm n r) =
      if r = 0 then ENNReal.ofReal (2 * Real.pi)
      else if n ≤ 2 then ⊤
      else ENNReal.ofReal ((2 : ℝ) ^ (1 + ((r : ℝ) - 2) / (n : ℝ)) *
        realTrigBeta (1 / 2 - 1 / (n : ℝ)) (1 / 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  by_cases hr0 : r = 0
  · subst hr0
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), formHeight_familyForm_zero,
      fundamentalAreaENNReal_familyForm_zero hn, ← Real.rpow_mul zero_le_two,
      show ((n : ℝ) / 2) * (2 / (n : ℝ)) = 1 by field_simp [hn_pos.ne'],
      Real.rpow_one, ← ENNReal.ofReal_mul (by positivity)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr0)]
    have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
    by_cases hn2 : n ≤ 2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn2 h),
        fundamentalAreaENNReal_familyForm_eq_top hn2 hr1 hr, ENNReal.mul_top]
      refine ENNReal.ofReal_ne_zero_iff.mpr ?_
      exact Real.rpow_pos_of_pos (formHeight_pos (isHomogeneous_familyForm hr)
        (familyForm_ne_zero n r)) _
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn2)]
      have hn3 : 3 ≤ n := by omega
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have hx_pos : 0 < 1 / 2 - 1 / (n : ℝ) := by
        have : 1 / (n : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
        linarith
      have hbeta_pos : 0 < realTrigBeta (1 / 2 - 1 / (n : ℝ)) (1 / 2) :=
        realTrigBeta_pos hx_pos (by norm_num)
      rw [formHeight_familyForm_of_le hr, ← Real.rpow_mul zero_le_two,
        fundamentalAreaENNReal_familyForm_of_ge_three hn3 hr1 hr,
        ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← Real.rpow_add zero_lt_two]
      have hexp : ((n : ℝ) - (r : ℝ)) / 2 * (2 / (n : ℝ)) + 2 * ((r : ℝ) - 1) / (n : ℝ) =
          1 + ((r : ℝ) - 2) / (n : ℝ) := by
        field_simp [hn_pos.ne']
        ring
      rw [hexp]

/-- For `3 ≤ n` and `1 ≤ r ≤ n`,
`h_{F_{n,r}}^{2/n} A_{F_{n,r}} = 2^{1 + (r-2)/n} B(1/2 - 1/n, 1/2)`. -/
theorem formHeight_rpow_mul_fundamentalArea_familyForm {n r : ℕ} (hn : 3 ≤ n) (hr1 : 1 ≤ r)
    (hr : r ≤ n) :
    formHeight (familyForm n r) ^ (2 / (n : ℝ)) * fundamentalArea (familyForm n r) =
      (2 : ℝ) ^ (1 + ((r : ℝ) - 2) / (n : ℝ)) *
        realTrigBeta (1 / 2 - 1 / (n : ℝ)) (1 / 2) := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [formHeight_familyForm_of_le hr, ← Real.rpow_mul zero_le_two,
    fundamentalArea_familyForm hn hr1 hr, ← mul_assoc, ← Real.rpow_add zero_lt_two]
  congr 1
  have hexp : ((n : ℝ) - (r : ℝ)) / 2 * (2 / (n : ℝ)) + 2 * ((r : ℝ) - 1) / (n : ℝ) =
      1 + ((r : ℝ) - 2) / (n : ℝ) := by
    field_simp [hn_ne]
    ring
  rw [hexp]

/-! ### Asymptotic limit for `F_{n,n}` -/

private theorem tendsto_inv_natCast_atTop :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  simp_rw [one_div]
  exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

/-- `lim_{n → ∞} h_{F_{n,n}} A_{F_{n,n}} = 4π`. -/
theorem tendsto_formHeight_mul_fundamentalArea_familyForm_self :
    Tendsto (fun n : ℕ ↦ formHeight (familyForm n n) * fundamentalArea (familyForm n n))
      atTop (nhds (4 * Real.pi)) := by
  have hformula : ∀ᶠ n : ℕ in atTop,
      formHeight (familyForm n n) * fundamentalArea (familyForm n n) =
        (4 : ℝ) ^ (1 - 1 / (n : ℝ)) *
          (Real.Gamma (1 / 2 - 1 / (n : ℝ)) * Real.Gamma (1 / 2) /
            Real.Gamma (1 - 1 / (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hx_pos : 0 < 1 / 2 - 1 / (n : ℝ) := by
      have : 1 / (n : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
      linarith
    rw [formHeight_familyForm_self, one_mul, fundamentalArea_familyForm_self hn,
      realTrigBeta_eq_gamma hx_pos (by norm_num),
      show 1 / 2 - 1 / (n : ℝ) + 1 / 2 = 1 - 1 / (n : ℝ) by ring]
  refine Tendsto.congr' (Filter.EventuallyEq.symm hformula) ?_
  have h_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_inv_natCast_atTop
  have h_pow : Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ (1 - 1 / (n : ℝ))) atTop (nhds ((4 : ℝ) ^ (1 : ℝ))) :=
    (ContinuousAt.rpow continuousAt_const continuousAt_id
      (Or.inl (by norm_num : (4 : ℝ) ≠ 0))).tendsto.comp
      (by simpa using tendsto_const_nhds.sub h_inv)
  have hG_half : ContinuousAt Real.Gamma (1 / 2 : ℝ) :=
    (Real.differentiableAt_Gamma fun m hm ↦ by
      have hpos : (0 : ℝ) < 1 / 2 := by norm_num
      have hle : -(m : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg m)
      linarith).continuousAt
  have hG_one : ContinuousAt Real.Gamma (1 : ℝ) :=
    (Real.differentiableAt_Gamma fun m hm ↦ by
      have hpos : (0 : ℝ) < 1 := by norm_num
      have hle : -(m : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg m)
      linarith).continuousAt
  have h_lim_half : Tendsto (fun n : ℕ ↦ Real.Gamma (1 / 2 - 1 / (n : ℝ))) atTop
      (nhds (Real.Gamma (1 / 2 : ℝ))) :=
    hG_half.tendsto.comp (by simpa using tendsto_const_nhds.sub h_inv)
  have h_lim_one : Tendsto (fun n : ℕ ↦ Real.Gamma (1 - 1 / (n : ℝ))) atTop
      (nhds (Real.Gamma (1 : ℝ))) :=
    hG_one.tendsto.comp (by simpa using tendsto_const_nhds.sub h_inv)
  have h_beta_lim : Tendsto (fun n : ℕ ↦
      Real.Gamma (1 / 2 - 1 / (n : ℝ)) * Real.Gamma (1 / 2) / Real.Gamma (1 - 1 / (n : ℝ)))
      atTop (nhds (Real.Gamma (1 / 2) * Real.Gamma (1 / 2) / Real.Gamma 1)) :=
    (h_lim_half.mul tendsto_const_nhds).div h_lim_one (by rw [Real.Gamma_one]; exact one_ne_zero)
  have h_lim := h_pow.mul h_beta_lim
  have hval : (4 : ℝ) ^ (1 : ℝ) * (Real.Gamma (1 / 2) * Real.Gamma (1 / 2) / Real.Gamma 1) =
      4 * Real.pi := by
    rw [Real.rpow_one, Real.Gamma_one_half_eq, Real.Gamma_one, div_one,
      Real.mul_self_sqrt Real.pi_pos.le]
  rwa [hval] at h_lim

/-- `lim_{n → ∞} h_{F_{n,n}}^{2/n} A_{F_{n,n}} = 4π`. -/
theorem tendsto_formHeight_rpow_mul_fundamentalArea_familyForm_self :
    Tendsto
      (fun n : ℕ ↦ formHeight (familyForm n n) ^ (2 / (n : ℝ)) * fundamentalArea (familyForm n n))
      atTop (nhds (4 * Real.pi)) := by
  have hcongr : ∀ n : ℕ,
      formHeight (familyForm n n) ^ (2 / (n : ℝ)) * fundamentalArea (familyForm n n) =
        formHeight (familyForm n n) * fundamentalArea (familyForm n n) := fun n ↦ by
    rw [formHeight_familyForm_self, Real.one_rpow, one_mul]
  simpa [hcongr] using tendsto_formHeight_mul_fundamentalArea_familyForm_self

/-! ### Discriminant positivity of `F_{n,n}`, `GL₂(ℝ)` invariance, and open conjectures -/

private theorem binaryFormDiscr_familyForm_self_formula (n : ℕ) :
    binaryFormDiscr n (familyForm n n) =
      ∏ j : Fin n, ∏ k ∈ Finset.Ioi j,
        ((Real.sin (((k.val : ℝ) - (j.val : ℝ)) * Real.pi / (n : ℝ)) ^ 2 : ℝ) : ℂ) := by
  rw [familyForm_self]
  let e : Fin n ≃ Finset.Icc 1 n :=
    { toFun := fun k ↦ ⟨k.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      invFun := fun k ↦ ⟨k.1 - 1, by
        have hk := Finset.mem_Icc.mp k.2; omega⟩
      left_inv := fun k ↦ by ext; simp
      right_inv := fun k ↦ by
        ext; have hk := Finset.mem_Icc.mp k.2; simp; omega }
  have hprod_fin : (∏ k ∈ Finset.Icc 1 n,
      linearForm (Real.cos ((k : ℝ) * Real.pi / (n : ℝ)))
        (Real.sin ((k : ℝ) * Real.pi / (n : ℝ)))) =
      ∏ k : Fin n,
        linearForm (Real.cos (((k.val + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)))
          (Real.sin (((k.val + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) := by
    rw [← Finset.prod_coe_sort (Finset.Icc 1 n)]
    exact (Fintype.prod_equiv e _ _ fun k ↦ rfl).symm
  rw [hprod_fin, binaryFormDiscr_prod_linearForm]
  refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
  let α : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)
  have hdiff : α k.val - α j.val = ((k.val : ℝ) - (j.val : ℝ)) * Real.pi / (n : ℝ) := by
    dsimp [α]; push_cast; ring
  have htrigR : Real.sin (α j.val) * Real.cos (α k.val) -
      Real.sin (α k.val) * Real.cos (α j.val) = -Real.sin (α k.val - α j.val) := by
    rw [Real.sin_sub]; ring
  have htrigC : (Real.sin (α j.val) : ℂ) * (Real.cos (α k.val) : ℂ) -
      (Real.sin (α k.val) : ℂ) * (Real.cos (α j.val) : ℂ) =
      ((-Real.sin (α k.val - α j.val) : ℝ) : ℂ) := by
    exact_mod_cast htrigR
  change ((Real.sin (α j.val) : ℂ) * (Real.cos (α k.val) : ℂ) -
      (Real.sin (α k.val) : ℂ) * (Real.cos (α j.val) : ℂ)) ^ 2 = _
  rw [htrigC, ← Complex.ofReal_pow, neg_sq, hdiff]

/-- The discriminant `binaryFormDiscr n (familyForm n n)` is real (`im = 0`). -/
theorem binaryFormDiscr_familyForm_self_im (n : ℕ) :
    (binaryFormDiscr n (familyForm n n)).im = 0 := by
  rw [binaryFormDiscr_familyForm_self_formula]
  have hreal : (∏ j : Fin n, ∏ k ∈ Finset.Ioi j,
      ((Real.sin (((k.val : ℝ) - (j.val : ℝ)) * Real.pi / (n : ℝ)) ^ 2 : ℝ) : ℂ)) =
      ((∏ j : Fin n, ∏ k ∈ Finset.Ioi j,
        Real.sin (((k.val : ℝ) - (j.val : ℝ)) * Real.pi / (n : ℝ)) ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal, Complex.ofReal_im]

/-- The discriminant `binaryFormDiscr n (familyForm n n)` has strictly positive real part. -/
theorem binaryFormDiscr_familyForm_self_re_pos (n : ℕ) :
    0 < (binaryFormDiscr n (familyForm n n)).re := by
  rw [binaryFormDiscr_familyForm_self_formula]
  have hreal : (∏ j : Fin n, ∏ k ∈ Finset.Ioi j,
      ((Real.sin (((k.val : ℝ) - (j.val : ℝ)) * Real.pi / (n : ℝ)) ^ 2 : ℝ) : ℂ)) =
      ((∏ j : Fin n, ∏ k ∈ Finset.Ioi j,
        Real.sin (((k.val : ℝ) - (j.val : ℝ)) * Real.pi / (n : ℝ)) ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal, Complex.ofReal_re]
  refine Finset.prod_pos fun j _ ↦ Finset.prod_pos fun k hk ↦ ?_
  have hjk : (j : Fin n) < k := Finset.mem_Ioi.mp hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hk_lt : k.val < n := k.isLt
    exact_mod_cast (by omega : 0 < n)
  have hdiff_pos : 0 < ((k.val : ℝ) - (j.val : ℝ)) * Real.pi / (n : ℝ) := by
    have h1 : (0 : ℝ) < (k.val : ℝ) - (j.val : ℝ) := by
      have : (j.val : ℝ) < (k.val : ℝ) := by exact_mod_cast (Fin.lt_def.mp hjk)
      linarith
    positivity
  have hdiff_lt : ((k.val : ℝ) - (j.val : ℝ)) * Real.pi / (n : ℝ) < Real.pi := by
    have h1 : (k.val : ℝ) - (j.val : ℝ) < (n : ℝ) := by
      have hk_lt : (k.val : ℝ) < (n : ℝ) := by exact_mod_cast k.isLt
      have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := by positivity
      linarith
    rw [div_lt_iff₀ hn_pos]
    simpa [mul_comm] using mul_lt_mul_of_pos_right h1 Real.pi_pos
  exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hdiff_pos hdiff_lt)

/-- The discriminant `binaryFormDiscr n (familyForm n n)` is nonzero for every `n`. -/
theorem binaryFormDiscr_familyForm_self_ne_zero (n : ℕ) :
    binaryFormDiscr n (familyForm n n) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [Complex.zero_re] at hre
  exact (binaryFormDiscr_familyForm_self_re_pos n).ne' hre

/-- Because `D_{F_{n,n}}` is a positive real number, `D_{F_{n,n}} = (‖D_{F_{n,n}}‖ : ℂ)`. -/
theorem binaryFormDiscr_familyForm_self_eq_ofReal_norm (n : ℕ) :
    binaryFormDiscr n (familyForm n n) = (‖binaryFormDiscr n (familyForm n n)‖ : ℂ) := by
  have him := binaryFormDiscr_familyForm_self_im n
  have hre := (binaryFormDiscr_familyForm_self_re_pos n).le
  have hnorm : ‖binaryFormDiscr n (familyForm n n)‖ = (binaryFormDiscr n (familyForm n n)).re := by
    rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, ← sq,
      Real.sqrt_sq hre]
  rw [hnorm]
  exact Complex.ext rfl him

/-- Complex scaling invariance of Bean's quantity
`‖D_F‖^{1/(n(n-1))} A_F` for `2 ≤ n` and `c ≠ 0`. -/
theorem discr_rpow_mul_fundamentalArea_smul {n : ℕ} (hn : 2 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) {c : ℂ} (hc : c ≠ 0) :
    ‖binaryFormDiscr n (c • F)‖ ^ (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        fundamentalArea (c • F) =
      ‖binaryFormDiscr n F‖ ^ (1 / ((n : ℝ) * ((n : ℝ) - 1))) * fundamentalArea F := by
  have hn1 : 1 ≤ n := by omega
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [binaryFormDiscr_smul hn1 hF c, norm_mul, norm_pow,
    Real.mul_rpow (pow_nonneg hc_pos.le _) (norm_nonneg _),
    ← Real.rpow_natCast ‖c‖ (2 * n - 2), ← Real.rpow_mul hc_pos.le,
    fundamentalArea_smul hn1 hF hc]
  have hexp : ((2 * n - 2 : ℕ) : ℝ) * (1 / ((n : ℝ) * ((n : ℝ) - 1))) = 2 / (n : ℝ) := by
    have h2 : 2 ≤ 2 * n := by omega
    rw [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hn_pos.ne', hn1_pos.ne']
  rw [hexp]
  calc ‖c‖ ^ (2 / (n : ℝ)) * ‖binaryFormDiscr n F‖ ^ (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        (‖c‖ ^ (-(2 / (n : ℝ))) * fundamentalArea F)
      = (‖c‖ ^ (2 / (n : ℝ)) * ‖c‖ ^ (-(2 / (n : ℝ)))) *
          (‖binaryFormDiscr n F‖ ^ (1 / ((n : ℝ) * ((n : ℝ) - 1))) * fundamentalArea F) := by ring
    _ = _ := by rw [← Real.rpow_add hc_pos, add_neg_cancel, Real.rpow_zero, one_mul]

/-- `GL₂(ℝ)` invariance of Bean's quantity `‖D_F‖^{1/(n(n-1))} A_F` for `2 ≤ n`. -/
theorem discr_rpow_mul_fundamentalArea_of_isGL2REquiv {n : ℕ} (hn : 2 ≤ n)
    {F G : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n) (hFG : IsGL2REquiv F G) :
    ‖binaryFormDiscr n G‖ ^ (1 / ((n : ℝ) * ((n : ℝ) - 1))) * fundamentalArea G =
      ‖binaryFormDiscr n F‖ ^ (1 / ((n : ℝ) * ((n : ℝ) - 1))) * fundamentalArea F := by
  rw [IsGL2REquiv_def] at hFG
  obtain ⟨M, rfl⟩ := hFG
  have hn1 : 1 ≤ n := by omega
  have hdet : (M : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact Units.ne_zero _
  have hdet_pos : 0 < |(M : Matrix (Fin 2) (Fin 2) ℝ).det| := abs_pos.mpr hdet
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [binaryFormDiscr_substRealMatrix hn1 hF (M : Matrix (Fin 2) (Fin 2) ℝ), norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs,
    Real.mul_rpow (pow_nonneg hdet_pos.le _) (norm_nonneg _),
    ← Real.rpow_natCast |(M : Matrix (Fin 2) (Fin 2) ℝ).det| (n * (n - 1)),
    ← Real.rpow_mul hdet_pos.le,
    fundamentalArea_substRealMatrix hdet F]
  have hexp : ((n * (n - 1) : ℕ) : ℝ) * (1 / ((n : ℝ) * ((n : ℝ) - 1))) = 1 := by
    rw [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
    field_simp [hn_pos.ne', hn1_pos.ne']
  rw [hexp, Real.rpow_one]
  calc |(M : Matrix (Fin 2) (Fin 2) ℝ).det| *
        ‖binaryFormDiscr n F‖ ^ (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        (|(M : Matrix (Fin 2) (Fin 2) ℝ).det|⁻¹ * fundamentalArea F)
      = (|(M : Matrix (Fin 2) (Fin 2) ℝ).det| * |(M : Matrix (Fin 2) (Fin 2) ℝ).det|⁻¹) *
          (‖binaryFormDiscr n F‖ ^ (1 / ((n : ℝ) * ((n : ℝ) - 1))) * fundamentalArea F) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hdet_pos.ne', one_mul]

/-- Fang–Mosunov lower-bound conjecture for a fixed pair `(n, r)`: every nonzero homogeneous
complex binary form `F` of degree `n` with `r` roots on `ℝℙ¹` satisfies
`h_{F_{n,r}}^{2/n} A_{F_{n,r}} ≤ h_F^{2/n} A_F` in `ℝ≥0∞`. -/
def FangMosunovConjectureFor (n r : ℕ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℂ,
    F.IsHomogeneous n → F ≠ 0 → realProjRootCount n F = r →
      ENNReal.ofReal (formHeight (familyForm n r) ^ (2 / (n : ℝ))) *
          fundamentalAreaENNReal (familyForm n r) ≤
        ENNReal.ofReal (formHeight F ^ (2 / (n : ℝ))) * fundamentalAreaENNReal F

/-- Unfolding of `FangMosunovConjectureFor`. -/
theorem FangMosunovConjectureFor_def (n r : ℕ) :
    FangMosunovConjectureFor n r ↔
      ∀ F : MvPolynomial (Fin 2) ℂ,
        F.IsHomogeneous n → F ≠ 0 → realProjRootCount n F = r →
          ENNReal.ofReal (formHeight (familyForm n r) ^ (2 / (n : ℝ))) *
              fundamentalAreaENNReal (familyForm n r) ≤
            ENNReal.ofReal (formHeight F ^ (2 / (n : ℝ))) * fundamentalAreaENNReal F := by
  rfl

/-- Fang–Mosunov lower-bound conjecture across all degrees `1 ≤ n` and real-root counts `r ≤ n`. -/
def FangMosunovConjecture : Prop :=
  ∀ n r : ℕ, 1 ≤ n → r ≤ n → FangMosunovConjectureFor n r

/-- Unfolding of `FangMosunovConjecture`. -/
theorem FangMosunovConjecture_def :
    FangMosunovConjecture ↔ ∀ n r : ℕ, 1 ≤ n → r ≤ n → FangMosunovConjectureFor n r := by
  rfl

/-- For `3 ≤ n` and `r ≤ n`, `FangMosunovConjectureFor n r` is equivalent to the real-valued
inequality over forms with finite fundamental area. -/
theorem fangMosunovConjectureFor_iff_real {n r : ℕ} (hn : 3 ≤ n) (hr : r ≤ n) :
    FangMosunovConjectureFor n r ↔
      ∀ F : MvPolynomial (Fin 2) ℂ,
        F.IsHomogeneous n → F ≠ 0 → realProjRootCount n F = r →
          fundamentalAreaENNReal F ≠ ⊤ →
            formHeight (familyForm n r) ^ (2 / (n : ℝ)) * fundamentalArea (familyForm n r) ≤
              formHeight F ^ (2 / (n : ℝ)) * fundamentalArea F := by
  have hfin_fam : fundamentalAreaENNReal (familyForm n r) ≠ ⊤ :=
    fundamentalAreaENNReal_familyForm_ne_top hn hr
  rw [FangMosunovConjectureFor_def]
  constructor
  · intro h F hF hF0 hrc hfinF
    have hineq := h F hF hF0 hrc
    have hL_eq : ENNReal.ofReal (formHeight (familyForm n r) ^ (2 / (n : ℝ)) *
        fundamentalArea (familyForm n r)) =
        ENNReal.ofReal (formHeight (familyForm n r) ^ (2 / (n : ℝ))) *
          fundamentalAreaENNReal (familyForm n r) := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (formHeight_nonneg _) _),
        fundamentalArea_def, ENNReal.ofReal_toReal hfin_fam]
    have hR_eq : ENNReal.ofReal (formHeight F ^ (2 / (n : ℝ)) * fundamentalArea F) =
        ENNReal.ofReal (formHeight F ^ (2 / (n : ℝ))) * fundamentalAreaENNReal F := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (formHeight_nonneg _) _),
        fundamentalArea_def, ENNReal.ofReal_toReal hfinF]
    rw [← hL_eq, ← hR_eq] at hineq
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
      (Real.rpow_nonneg (formHeight_nonneg _) _) (fundamentalArea_nonneg _))).mp hineq
  · intro h F hF hF0 hrc
    by_cases hfinF : fundamentalAreaENNReal F = ⊤
    · have hpos : 0 < formHeight F ^ (2 / (n : ℝ)) :=
        Real.rpow_pos_of_pos (formHeight_pos hF hF0) _
      rw [hfinF, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hpos)]
      exact le_top
    · have hineq := h F hF hF0 hrc hfinF
      have hL_eq : ENNReal.ofReal (formHeight (familyForm n r) ^ (2 / (n : ℝ)) *
          fundamentalArea (familyForm n r)) =
          ENNReal.ofReal (formHeight (familyForm n r) ^ (2 / (n : ℝ))) *
            fundamentalAreaENNReal (familyForm n r) := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (formHeight_nonneg _) _),
          fundamentalArea_def, ENNReal.ofReal_toReal hfin_fam]
      have hR_eq : ENNReal.ofReal (formHeight F ^ (2 / (n : ℝ)) * fundamentalArea F) =
          ENNReal.ofReal (formHeight F ^ (2 / (n : ℝ))) * fundamentalAreaENNReal F := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (formHeight_nonneg _) _),
          fundamentalArea_def, ENNReal.ofReal_toReal hfinF]
      rw [← hL_eq, ← hR_eq]
      exact ENNReal.ofReal_le_ofReal hineq

/-- Bean's maximal-area conjecture in degree `n`: `‖D_F‖^{1/(n(n-1))} A_F` is maximized at
`F_{n,n}`, with equality if and only if `F` is `GL₂(ℝ)`-equivalent to `c • F_{n,n}` for some
`c ≠ 0`. -/
def BeanMaximalAreaConjectureFor (n : ℕ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℂ,
    F.IsHomogeneous n → binaryFormDiscr n F ≠ 0 →
      (‖binaryFormDiscr n F‖ ^ (1 / ((n : ℝ) * ((n : ℝ) - 1))) * fundamentalArea F ≤
        (binaryFormDiscr n (familyForm n n)).re ^ (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
          fundamentalArea (familyForm n n)) ∧
      (‖binaryFormDiscr n F‖ ^ (1 / ((n : ℝ) * ((n : ℝ) - 1))) * fundamentalArea F =
        (binaryFormDiscr n (familyForm n n)).re ^ (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
          fundamentalArea (familyForm n n) ↔
        ∃ c : ℂ, c ≠ 0 ∧ IsGL2REquiv F (c • familyForm n n))

/-- Unfolding of `BeanMaximalAreaConjectureFor`. -/
theorem BeanMaximalAreaConjectureFor_def (n : ℕ) :
    BeanMaximalAreaConjectureFor n ↔
      ∀ F : MvPolynomial (Fin 2) ℂ,
        F.IsHomogeneous n → binaryFormDiscr n F ≠ 0 →
          (‖binaryFormDiscr n F‖ ^ (1 / ((n : ℝ) * ((n : ℝ) - 1))) * fundamentalArea F ≤
            (binaryFormDiscr n (familyForm n n)).re ^ (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
              fundamentalArea (familyForm n n)) ∧
          (‖binaryFormDiscr n F‖ ^ (1 / ((n : ℝ) * ((n : ℝ) - 1))) * fundamentalArea F =
            (binaryFormDiscr n (familyForm n n)).re ^ (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
              fundamentalArea (familyForm n n) ↔
            ∃ c : ℂ, c ≠ 0 ∧ IsGL2REquiv F (c • familyForm n n)) := by
  rfl

/-- Bean's maximal-area conjecture across all degrees `n ≥ 3`. -/
def BeanMaximalAreaConjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n → BeanMaximalAreaConjectureFor n

/-- Unfolding of `BeanMaximalAreaConjecture`. -/
theorem BeanMaximalAreaConjecture_def :
    BeanMaximalAreaConjecture ↔ ∀ n : ℕ, 3 ≤ n → BeanMaximalAreaConjectureFor n := by rfl

/-- Unconditional sufficiency of the equality case in Bean's maximal-area conjecture: if `2 ≤ n`
and `F` is `GL₂(ℝ)`-equivalent to `c • F_{n,n}` (`c ≠ 0`), then `‖D_F‖^{1/(n(n-1))} A_F` equals
the value at `F_{n,n}`. -/
theorem discr_rpow_mul_fundamentalArea_eq_of_isGL2REquiv_smul_familyForm_self {n : ℕ}
    (hn : 2 ≤ n) {F : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n)
    (hex : ∃ c : ℂ, c ≠ 0 ∧ IsGL2REquiv F (c • familyForm n n)) :
    ‖binaryFormDiscr n F‖ ^ (1 / ((n : ℝ) * ((n : ℝ) - 1))) * fundamentalArea F =
      (binaryFormDiscr n (familyForm n n)).re ^ (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        fundamentalArea (familyForm n n) := by
  obtain ⟨c, hc, hFG⟩ := hex
  have h1 := discr_rpow_mul_fundamentalArea_of_isGL2REquiv hn hF hFG
  have h2 := discr_rpow_mul_fundamentalArea_smul hn (isHomogeneous_familyForm (n := n) (r := n)
    le_rfl) hc
  have hnorm : ‖binaryFormDiscr n (familyForm n n)‖ = (binaryFormDiscr n (familyForm n n)).re := by
    have him := binaryFormDiscr_familyForm_self_im n
    have hre := (binaryFormDiscr_familyForm_self_re_pos n).le
    rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, ← sq, Real.sqrt_sq hre]
  rw [← h1, h2, hnorm]

/-! ### Global minimizers and unconditionally proved special cases -/

/-- Every nonzero scalar multiple `c • F_{n,0}` (`n ≥ 1`, `c ≠ 0`) attains the global minimum `2π`
of `h_G^{2/d} A_G` over all nonzero homogeneous complex binary forms `G` of positive degree `d ≥ 1`
with finite fundamental area. -/
theorem formHeight_rpow_mul_fundamentalArea_smul_familyForm_zero_le {n d : ℕ} (hn : 1 ≤ n)
    (hd : 1 ≤ d) {c : ℂ} (hc : c ≠ 0) {G : MvPolynomial (Fin 2) ℂ} (hG : G.IsHomogeneous d)
    (hG0 : G ≠ 0) (hfin : fundamentalAreaENNReal G ≠ ⊤) :
    formHeight (c • familyForm n 0) ^ (2 / (n : ℝ)) * fundamentalArea (c • familyForm n 0) ≤
      formHeight G ^ (2 / (d : ℝ)) * fundamentalArea G := by
  rw [formHeight_rpow_mul_fundamentalArea_smul_familyForm_zero hn hc]
  exact two_mul_pi_le_formHeight_mul_fundamentalArea hd hG hG0 hfin

/-- Every even-degree binary form `sumSqPowForm c m = c (x^2 + y^2)^m` (`m ≥ 1`, `c ≠ 0`) attains
the global minimum `2π` of `h_G^{2/d} A_G` over all nonzero homogeneous complex binary forms `G`
of positive degree `d ≥ 1` with finite fundamental area. -/
theorem formHeight_rpow_mul_fundamentalArea_sumSqPowForm_le {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    {c : ℂ} (hc : c ≠ 0) {G : MvPolynomial (Fin 2) ℂ} (hG : G.IsHomogeneous d) (hG0 : G ≠ 0)
    (hfin : fundamentalAreaENNReal G ≠ ⊤) :
    formHeight (sumSqPowForm c m) ^ (2 / ((2 * m : ℕ) : ℝ)) *
        fundamentalArea (sumSqPowForm c m) ≤
      formHeight G ^ (2 / (d : ℝ)) * fundamentalArea G := by
  rw [formHeight_rpow_mul_fundamentalArea_sumSqPowForm hc hm]
  exact two_mul_pi_le_formHeight_mul_fundamentalArea hd hG hG0 hfin

/-- `FangMosunovConjectureFor n 0` holds unconditionally for every degree `n ≥ 1`. -/
theorem fangMosunovConjectureFor_zero {n : ℕ} (hn : 1 ≤ n) : FangMosunovConjectureFor n 0 := by
  rw [FangMosunovConjectureFor_def]
  intro F hF hF0 hrc
  rw [formHeight_rpow_mul_fundamentalAreaENNReal_familyForm hn (Nat.zero_le n),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  simpa using two_rpow_mul_pi_le_formHeight_mul_fundamentalAreaENNReal hn hF hF0 hrc

/-- `FangMosunovConjectureFor n r` holds unconditionally for all linear and quadratic binary forms
(`1 ≤ n ≤ 2` and `r ≤ n`). -/
theorem fangMosunovConjectureFor_of_le_two {n r : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2) (hr : r ≤ n) :
    FangMosunovConjectureFor n r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · exact fangMosunovConjectureFor_zero hn1
  · rw [FangMosunovConjectureFor_def]
    intro F hF hF0 hrc
    have htop := fundamentalAreaENNReal_eq_top_of_le_two_of_pos hn1 hn2 hF hF0 hrc hr1
    have hpos : 0 < formHeight F ^ (2 / (n : ℝ)) :=
      Real.rpow_pos_of_pos (formHeight_pos hF hF0) _
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hpos)]
    exact le_top

/-- Instantiation of the main lower bound on the canonical degree-`n`, `r`-real-root binary form
`familyForm n r` for `3 ≤ n` and `1 ≤ r ≤ n`:
`2^{1 + r/n} π ≤ 2^{1 + (r - 2)/n} B(1/2 - 1/n, 1/2)`. -/
theorem two_rpow_mul_pi_le_familyForm_beta {n r : ℕ} (hn : 3 ≤ n) (hr1 : 1 ≤ r) (hr : r ≤ n) :
    (2 : ℝ) ^ (1 + (r : ℝ) / (n : ℝ)) * Real.pi ≤
      (2 : ℝ) ^ (1 + ((r : ℝ) - 2) / (n : ℝ)) *
        realTrigBeta (1 / 2 - 1 / (n : ℝ)) (1 / 2) := by
  rw [← formHeight_rpow_mul_fundamentalArea_familyForm hn hr1 hr]
  exact two_rpow_mul_pi_le_formHeight_mul_fundamentalArea (by omega)
    (isHomogeneous_familyForm hr) (familyForm_ne_zero n r) (realProjRootCount_familyForm hr)
    (fundamentalAreaENNReal_familyForm_ne_top hn hr)

end Papers.arxiv_2212_08752
