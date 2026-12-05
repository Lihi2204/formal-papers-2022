module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Correa, Andreas Fring, Takanobu
   Taira, "Moduli spaces for PT-regularized solitons", arXiv:2208.03199 (v1),
   https://arxiv.org/abs/2208.03199, DOI: https://doi.org/10.1007/JHEP10(2022)109. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03199.ComplexModuli
public import Papers.arxiv_2208_03199.OneSolitonModuli

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Statement Discrepancies: Reduced Potentials, Euler–Lagrange, Boosts & Expectations

Formal standard-Lean-axiom counterexamples and repair checks for Discrepancies 1–4 in
`NHModuli.tex` (`arXiv:2208.03199v1`, lines 81, 111, 151, 174,
and 220).

## Main declarations

- **Reduced-potential & Euler–Lagrange sign/coefficient discrepancies**:
  `erratum_Lred_typeI`, `erratum_Lred_typeII`, `erratum_ELred_general_discrepancy`,
  `erratum_ELred_constant_metric_counterexample`, `erratum_ELred_variable_metric_counterexample`,
  `erratum_ELred_pure_kinetic_counterexample`.
- **One-soliton boost sign & expectation-value discrepancies**:
  `erratum_lorentzBoost_pos_sign_mismatch`, `erratum_lorentzBoost_neg_k_requires_neg_u`,
  `erratum_oneSolitonExpectation_general`, `erratum_oneSolitonExpectation_counterexample`.

## Source correspondence

Corresponds to `README.md#formalization-notes` and
`NHModuli.tex` (`arXiv:2208.03199v1`, lines 81, 111, 151, 174,
and 220).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_03199

open Complex Filter MeasureTheory Set
open scoped Real Topology

/-! ### Private analytic helpers -/

private lemma cosh_half_pi_I_add (y : ℝ) :
    Complex.cosh (I * ((Real.pi / 2 : ℝ) : ℂ) + (y : ℂ)) = I * (Real.sinh y : ℂ) := by
  rw [Complex.cosh_add, mul_comm I, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast; ring

private lemma sinh_half_pi_I_add (y : ℝ) :
    Complex.sinh (I * ((Real.pi / 2 : ℝ) : ℂ) + (y : ℂ)) = I * (Real.cosh y : ℂ) := by
  rw [Complex.sinh_add, mul_comm I, Complex.sinh_mul_I, Complex.cosh_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast; ring

private lemma integrable_exp_neg_abs (a : ℝ) (ha : 0 < a) :
    Integrable fun x : ℝ ↦ Real.exp (-a * |x|) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨(integrableOn_exp_mul_Iic ha 0).congr_fun
      (fun x hx ↦ by rw [abs_of_nonpos hx]; ring_nf) measurableSet_Iic,
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun
      (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi⟩

private lemma integrable_of_norm_le_const_exp {α : Type*} [NormedAddCommGroup α]
    {f : ℝ → α} (hf : AEStronglyMeasurable f volume) (C a : ℝ) (ha : 0 < a)
    (hle : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-a * |x|)) : Integrable f :=
  ((integrable_exp_neg_abs a ha).const_mul C).mono' hf
    (Eventually.of_forall fun x ↦ hle x)

private lemma real_cosh_ge_half_exp_abs (x : ℝ) :
    Real.exp |x| / 2 ≤ Real.cosh x := by
  have hpos : 0 < Real.exp (-|x|) := Real.exp_pos _
  rw [← Real.cosh_abs, Real.cosh_eq]; linarith

private lemma oneSolitonLogDeriv_half_pi_integrable :
    Integrable fun x : ℝ ↦
      (oneSolitonLogDeriv 1 (I * ((Real.pi / 2 : ℝ) : ℂ) + ((√3 * x : ℝ) : ℂ))) ^ 2 := by
  have hcont : Continuous fun x : ℝ ↦
      (oneSolitonLogDeriv 1 (I * ((Real.pi / 2 : ℝ) : ℂ) + ((√3 * x : ℝ) : ℂ))) ^ 2 := by
    simp_rw [oneSolitonLogDeriv_apply]
    refine Continuous.pow (Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_) 2
    have him : (I * ((Real.pi / 2 : ℝ) : ℂ) + ((√3 * x : ℝ) : ℂ)).im ∈ Ioo 0 Real.pi := by
      simp [Real.pi_pos]
    exact mul_ne_zero
      (by simpa using cosh_add_two_ne_zero_of_im_mem_Ioo him)
      (cosh_sub_one_ne_zero_of_im_mem_Ioo him)
  refine integrable_of_norm_le_const_exp hcont.aestronglyMeasurable 36 (2 * √3)
    (by positivity) fun x ↦ ?_
  set y : ℝ := √3 * x
  have h1 : ‖Complex.cosh (I * ((Real.pi / 2 : ℝ) : ℂ) + (y : ℂ)) + 2‖ =
      √(Real.sinh y ^ 2 + 4) := by
    rw [cosh_half_pi_I_add, show I * (Real.sinh y : ℂ) + 2 =
      ((2 : ℝ) : ℂ) + (Real.sinh y : ℂ) * I by norm_num; ring,
      Complex.norm_add_mul_I]
    norm_num; ring_nf
  have h2 : ‖Complex.cosh (I * ((Real.pi / 2 : ℝ) : ℂ) + (y : ℂ)) - 1‖ = Real.cosh y := by
    rw [cosh_half_pi_I_add, show I * (Real.sinh y : ℂ) - 1 =
      ((-1 : ℝ) : ℂ) + (Real.sinh y : ℂ) * I by norm_num; ring,
      Complex.norm_add_mul_I]
    have hcs : (-1 : ℝ) ^ 2 + Real.sinh y ^ 2 = Real.cosh y ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq y]
    rw [hcs, Real.sqrt_sq (Real.cosh_pos y).le]
  have hnum : ‖-3 * (1 : ℂ) * Complex.sinh (I * ((Real.pi / 2 : ℝ) : ℂ) + (y : ℂ))‖ =
      3 * Real.cosh y := by
    rw [sinh_half_pi_I_add, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_one,
      mul_one, norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos y).le]
  have hlb1 : Real.cosh y ≤ √(Real.sinh y ^ 2 + 4) := by
    rw [← Real.sqrt_sq (Real.cosh_pos y).le]
    exact Real.sqrt_le_sqrt (by linarith [Real.cosh_sq_sub_sinh_sq y])
  have hbd_base : ‖oneSolitonLogDeriv 1 (I * ((Real.pi / 2 : ℝ) : ℂ) + (y : ℂ))‖ ≤
      6 * Real.exp (-|y|) := by
    rw [oneSolitonLogDeriv_apply, norm_div, hnum, mul_one, norm_mul, h1, h2,
      mul_comm (√(Real.sinh y ^ 2 + 4)), div_mul_eq_div_div,
      mul_div_cancel_right₀ _ (Real.cosh_pos y).ne']
    have hinv : (√(Real.sinh y ^ 2 + 4))⁻¹ ≤ (Real.exp |y| / 2)⁻¹ :=
      inv_anti₀ (div_pos (Real.exp_pos _) (by norm_num))
        ((real_cosh_ge_half_exp_abs y).trans hlb1)
    calc 3 / √(Real.sinh y ^ 2 + 4) ≤ 3 * (Real.exp |y| / 2)⁻¹ := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = 6 * Real.exp (-|y|) := by rw [Real.exp_neg]; ring
  rw [norm_pow]
  calc ‖oneSolitonLogDeriv 1 (I * ((Real.pi / 2 : ℝ) : ℂ) + (y : ℂ))‖ ^ 2
      ≤ (6 * Real.exp (-|y|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbd_base 2
    _ = 36 * Real.exp (-(2 * √3) * |x|) := by
        rw [mul_pow, show (6 : ℝ) ^ 2 = 36 by norm_num, ← Real.exp_nat_mul]
        congr 2; dsimp only [y]
        rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
        ring

/-! ### Discrepancy 1 (, `NHModuli.tex:81` and `NHModuli.tex:220`) -/

/-- Counterexample to  (`NHModuli.tex:81`) on the Type-I bright static soliton:
for `\phi(x, u) = \phi_I^+(x, i\pi/2 + u)` and `u(t) = t` at `t = 0`, the printed spatial integral
`printedReducedPotential1D` vanishes (`0`), whereas `reducedPotential1D = -6\sqrt{3}` and
`\int \mathcal{L}\,dx = 5\sqrt{3} \neq -\sqrt{3} = T - V_{\mathrm{printed}}`. -/
theorem erratum_Lred_typeI :
    let φ : ℝ → ℝ → ℂ := fun x v ↦ phiOneStaticPlus x (I * ((Real.pi / 2 : ℝ) : ℂ) + (v : ℂ))
    printedReducedPotential1D bulloughDoddPotential φ 0 = 0 ∧
      reducedPotential1D bulloughDoddPotential φ 0 = -((6 * √3 : ℝ) : ℂ) ∧
      moduliMetric1D φ 0 = -((2 * √3 : ℝ) : ℂ) ∧
      ∫ x : ℝ, fieldLagrangianDensity bulloughDoddPotential (fun y s ↦ φ y s) x 0 =
        ((5 * √3 : ℝ) : ℂ) ∧
      ∫ x : ℝ, fieldLagrangianDensity bulloughDoddPotential (fun y s ↦ φ y s) x 0 ≠
        (1 / 2 : ℂ) * moduliMetric1D φ 0 * ((deriv id 0 : ℝ) : ℂ) ^ 2 -
          printedReducedPotential1D bulloughDoddPotential φ 0 := by
  intro φ
  have hb₀ : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hpr := printedReducedPotential1D_phiOneStaticPlus hb₀ 0
  have hred := reducedPotential1D_phiOneStaticPlus hb₀ 0
  have hg := moduliMetric1D_phiOneStaticPlus hb₀ 0
  have h3p : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : (√3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hg_val : ∫ x : ℝ,
      (oneSolitonLogDeriv 1 (I * ((Real.pi / 2 : ℝ) : ℂ) + ((√3 * x : ℝ) : ℂ))) ^ 2 =
      -((2 * √3 : ℝ) : ℂ) := by
    have hae : (fun x : ℝ ↦ (deriv (φ x) 0) ^ 2) =ᵐ[volume] fun x : ℝ ↦
        (oneSolitonLogDeriv 1 (I * ((Real.pi / 2 : ℝ) : ℂ) + ((√3 * x : ℝ) : ℂ))) ^ 2 := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
      set z : ℂ := I * ((Real.pi / 2 : ℝ) : ℂ) + ((√3 * x : ℝ) : ℂ)
      have hre : z.re ≠ 0 := by simpa [z] using mul_ne_zero h3p.ne' hx
      have him : z.im ∈ Ioo 0 Real.pi := by simpa [z] using hb₀
      have hsl : phiOneRatioPlus (z + ((0 : ℝ) : ℂ)) ∈ Complex.slitPlane := by
        simpa using phiOneRatioPlus_mem_slitPlane him hre
      have hlin : HasDerivAt (fun s : ℝ ↦ z + (s : ℂ)) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_add z
      have hfn : φ x = fun s : ℝ ↦ Complex.log (phiOneRatioPlus (z + (s : ℂ))) := by
        ext s; simp only [φ, phiOneStaticPlus_apply, z]; congr 2; ring
      have hd :=
        ((hasDerivAt_log_phiOneRatioPlus hsl).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
          0 hlin
      rw [hfn, show deriv (fun s : ℝ ↦ Complex.log (phiOneRatioPlus (z + (s : ℂ)))) 0 =
        oneSolitonLogDeriv 1 z by simpa [Function.comp_def] using hd.deriv]
    rw [← integral_congr_ae hae, ← moduliMetric1D_apply]
    exact hg
  have hlag_ae :
      (fun x : ℝ ↦ fieldLagrangianDensity bulloughDoddPotential (fun y s ↦ φ y s) x 0) =ᵐ[volume]
      fun x : ℝ ↦ (-5 / 2 : ℂ) *
        (oneSolitonLogDeriv 1 (I * ((Real.pi / 2 : ℝ) : ℂ) + ((√3 * x : ℝ) : ℂ))) ^ 2 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    set z : ℂ := I * ((Real.pi / 2 : ℝ) : ℂ) + ((√3 * x : ℝ) : ℂ)
    have hre : z.re ≠ 0 := by simpa [z] using mul_ne_zero h3p.ne' hx
    have him : z.im ∈ Ioo 0 Real.pi := by simpa [z] using hb₀
    have hsl : phiOneRatioPlus z ∈ Complex.slitPlane := phiOneRatioPlus_mem_slitPlane him hre
    have hd_s : deriv (φ x) 0 = oneSolitonLogDeriv 1 z := by
      have hlin : HasDerivAt (fun s : ℝ ↦ z + (s : ℂ)) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_add z
      have hfn : φ x = fun s : ℝ ↦ Complex.log (phiOneRatioPlus (z + (s : ℂ))) := by
        ext s; simp only [φ, phiOneStaticPlus_apply, z]; congr 2; ring
      have hsl' : phiOneRatioPlus (z + ((0 : ℝ) : ℂ)) ∈ Complex.slitPlane := by simpa using hsl
      have hd :=
        ((hasDerivAt_log_phiOneRatioPlus hsl').hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
          0 hlin
      rw [hfn]; simpa [Function.comp_def] using hd.deriv
    have hd_x : deriv (fun y : ℝ ↦ φ y 0) x = (√3 : ℂ) * oneSolitonLogDeriv 1 z := by
      have hlin : HasDerivAt (fun y : ℝ ↦ I * ((Real.pi / 2 : ℝ) : ℂ) + (√3 : ℂ) * (y : ℂ))
          (√3 : ℂ) x := by
        simpa using (((hasDerivAt_id x).ofReal_comp).const_mul (√3 : ℂ)).const_add
          (I * ((Real.pi / 2 : ℝ) : ℂ))
      have hfn : (fun y : ℝ ↦ φ y 0) = fun y : ℝ ↦ Complex.log (phiOneRatioPlus
          (I * ((Real.pi / 2 : ℝ) : ℂ) + (√3 : ℂ) * (y : ℂ))) := by
        ext y; simp only [φ, phiOneStaticPlus_apply]; congr 2; push_cast; ring
      have hz' : I * ((Real.pi / 2 : ℝ) : ℂ) + (√3 : ℂ) * (x : ℂ) = z := by
        dsimp only [z]; push_cast; ring
      have hd :=
        ((hasDerivAt_log_phiOneRatioPlus (hz'.symm ▸ hsl)).hasFDerivAt.restrictScalars
          ℝ).comp_hasDerivAt x hlin
      have hd' := hd.deriv
      dsimp only [Function.comp_def] at hd'
      rw [hfn, hd', hz']
      simp [smul_eq_mul, mul_comm]
    have hV : bulloughDoddPotential (φ x 0) = (3 / 2 : ℂ) * (oneSolitonLogDeriv 1 z) ^ 2 := by
      rw [show φ x 0 = Complex.log ((Complex.cosh z + 1 * 2) / (Complex.cosh z - 1)) by
        simp [φ, phiOneStaticPlus_apply, phiOneRatioPlus_apply, z]]
      simpa [mul_one] using bulloughDoddPotential_log_solRatio (σ := 1) (z := z) (by norm_num)
        (by simpa using cosh_add_two_ne_zero_of_im_mem_Ioo him)
        (cosh_sub_one_ne_zero_of_im_mem_Ioo him)
    rw [fieldLagrangianDensity_apply, hd_s, hd_x, hV, mul_pow, h3sq]
    ring
  have hint_eq : ∫ x : ℝ, fieldLagrangianDensity bulloughDoddPotential (fun y s ↦ φ y s) x 0 =
      ((5 * √3 : ℝ) : ℂ) := by
    rw [integral_congr_ae hlag_ae, integral_const_mul, hg_val]
    push_cast; ring
  refine ⟨hpr, hred, hg, hint_eq, ?_⟩
  rw [hint_eq, hg, hpr, show deriv id (0 : ℝ) = 1 from deriv_id 0, sub_zero]
  intro heq
  have h0 : ((6 * √3 : ℝ) : ℂ) = 0 := by
    push_cast at heq ⊢
    linear_combination heq
  have hre := congrArg Complex.re h0
  simp only [ofReal_re, zero_re] at hre
  linarith [h3p]

/-- Counterexample to the vanishing-reduced-potential claim in Section 3.2 (`NHModuli.tex:220`):
under the vacuum-shifted Bullough–Dodd potential `V_{\mathrm{norm}}(z) = e^z + \frac{1}{2}e^{-2z} -
\frac{3}{2}\omega^{-2}`, `printedReducedPotential` vanishes on `\phi_2^+(x, 0, 1)`, whereas the
true `reducedPotential` equals `6\sqrt{3}\omega^2 \neq 0`. -/
theorem erratum_Lred_typeII :
    let Vnorm : ℂ → ℂ := fun z ↦ Complex.exp z + (1 / 2 : ℂ) * Complex.exp (-2 * z) -
      (3 / 2 : ℂ) * sixthRootOmega ^ (-2 : ℤ)
    let ab : Fin 2 → ℝ := ![0, 1]
    printedReducedPotential 2 Vnorm (phiComplexTwoModuliPlus 1 1) ab = 0 ∧
      reducedPotential 2 Vnorm (phiComplexTwoModuliPlus 1 1) ab =
        ((6 * √3 : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ) ∧
      reducedPotential 2 Vnorm (phiComplexTwoModuliPlus 1 1) ab ≠
        printedReducedPotential 2 Vnorm (phiComplexTwoModuliPlus 1 1) ab := by
  intro Vnorm ab
  have hnonres : ∀ x : ℝ, (1 : ℂ) + (1 : ℂ) * Complex.exp ((ab 0 : ℂ) + I * (ab 1 : ℂ) +
      ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ)) ≠ 0 := fun x ↦ by
    have h := (complexTwoModuliPlus_nonresonant_witness x).1
    simpa only [div_one, one_mul, add_comm (1 : ℂ), ab] using h
  have hpr := printedReducedPotential_phiComplexTwoModuliPlus_eq_zero
    (β₀ := 1) (β₁ := 1) (ab := ab) one_ne_zero hnonres
  have hw_inv : (sixthRootOmega ^ (-2 : ℤ))⁻¹ = sixthRootOmega ^ (2 : ℤ) := by
    rw [zpow_neg, inv_inv]
  have hw_im : (sixthRootOmega ^ (-2 : ℤ)).im ≠ 0 := by
    rw [sixthRootOmega_zpow_neg_two_im]; exact neg_ne_zero.mpr (by positivity)
  have hα_re : ((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ)).re = -(√3 / 2) := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      sixthRootOmega_zpow_two_re]; ring
  let c : ℂ := Complex.exp ((ab 0 : ℂ) + I * (ab 1 : ℂ))
  have h1 : ∀ x : ℝ, c * Complex.exp (((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ)) * (x : ℂ)) + 1 ≠ 0 :=
    fun x ↦ by
      have hexp : c * Complex.exp (((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ)) * (x : ℂ)) =
          Complex.exp ((ab 0 : ℂ) + I * (ab 1 : ℂ) +
            ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ)) := by
        dsimp only [c]; rw [← Complex.exp_add]; congr 2; push_cast; ring
      rw [hexp, add_comm]; simpa only [one_mul] using hnonres x
  have hae :
      (fun x : ℝ ↦ (1 / 2 : ℂ) * (deriv (fun y ↦ phiComplexTwoModuliPlus 1 1 y ab) x) ^ 2 +
        Vnorm (phiComplexTwoModuliPlus 1 1 x ab)) =ᵐ[volume]
      fun x : ℝ ↦ ((3 : ℂ) * sixthRootOmega ^ (4 : ℤ)) *
        (moduliPartial 2 (phiComplexTwoModuliPlus 1 1) 0 x ab) ^ 2 := by
    filter_upwards [ae_slitPlane_typeIIRatio hw_im hα_re h1] with x hx
    have hslit : sixthRootOmega ^ (-2 : ℤ) *
        (1 - 6 * 1 * 1 * Complex.exp ((ab 0 : ℂ) + I * (ab 1 : ℂ) +
            ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ)) /
          (1 + 1 * Complex.exp ((ab 0 : ℂ) + I * (ab 1 : ℂ) +
            ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ))) ^ 2) ∈ Complex.slitPlane := by
      have hexp : c * Complex.exp (((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ)) * (x : ℂ)) =
          Complex.exp ((ab 0 : ℂ) + I * (ab 1 : ℂ) +
            ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ)) := by
        dsimp only [c]; rw [← Complex.exp_add]; congr 2; push_cast; ring
      simpa only [typeIIRatio_apply, hexp, mul_one, one_mul] using hx
    have hbog :=
      printedReducedPotentialIntegrand_phiComplexTwoModuliPlus one_ne_zero (hnonres x) hslit
    have hV : Vnorm (phiComplexTwoModuliPlus 1 1 x ab) =
        (1 / 2 : ℂ) * (deriv (fun y ↦ phiComplexTwoModuliPlus 1 1 y ab) x) ^ 2 := by
      dsimp only [Vnorm]; linear_combination -hbog
    have h1x : 1 + c * Complex.exp (((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ)) * (x : ℂ)) ≠ 0 := by
      rw [add_comm]; exact h1 x
    have hfn_x : (fun y : ℝ ↦ phiComplexTwoModuliPlus 1 1 y ab) = fun y : ℝ ↦ Complex.log
        (typeIIRatio (sixthRootOmega ^ (-2 : ℤ))
          (c * Complex.exp (((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ)) * (y : ℂ)))) := by
      ext y; rw [phiComplexTwoModuliPlus_eq_phiComplexOnePlus one_ne_zero, phiComplexOnePlus_apply,
        zero_mul, zero_add, div_one, one_mul, ← typeIIRatio_apply]
    have hdx := (hasDerivAt_log_typeIIRatio_exp h1x hx).deriv
    have h1a : 1 + (c * Complex.exp (((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ)) * (x : ℂ))) *
        Complex.exp ((1 : ℂ) * (0 : ℂ)) ≠ 0 := by simpa using h1x
    have hxa : typeIIRatio (sixthRootOmega ^ (-2 : ℤ))
        ((c * Complex.exp (((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ)) * (x : ℂ))) *
          Complex.exp ((1 : ℂ) * (0 : ℂ))) ∈ Complex.slitPlane := by simpa using hx
    have hda := (hasDerivAt_log_typeIIRatio_exp h1a hxa).deriv
    have hfn_a : (fun s : ℝ ↦ phiComplexTwoModuliPlus 1 1 x (Function.update ab 0 s)) =
        fun s : ℝ ↦ Complex.log (typeIIRatio (sixthRootOmega ^ (-2 : ℤ))
          ((c * Complex.exp (((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ)) * (x : ℂ))) *
            Complex.exp ((1 : ℂ) * (s : ℂ)))) := by
      ext s
      rw [phiComplexTwoModuliPlus_eq_phiComplexOnePlus one_ne_zero, phiComplexOnePlus_apply,
        zero_mul, zero_add, div_one, one_mul, ← typeIIRatio_apply, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      congr 2; dsimp only [c]; simp only [← Complex.exp_add]
      congr 1; simp only [ab, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
    have hpa : moduliPartial 2 (phiComplexTwoModuliPlus 1 1) 0 x ab =
        (6 * (c * Complex.exp (((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ)) * (x : ℂ))) *
          (c * Complex.exp (((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ)) * (x : ℂ)) - 1)) /
          ((1 + c * Complex.exp (((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ)) * (x : ℂ))) *
            (1 - 4 * (c * Complex.exp (((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ)) * (x : ℂ))) +
              (c * Complex.exp (((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ)) * (x : ℂ))) ^ 2)) := by
      rw [moduliPartial_apply, hfn_a]
      simpa only [ab, Matrix.cons_val_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
        mul_one, one_mul] using hda
    have hdx' : deriv (fun y ↦ phiComplexTwoModuliPlus 1 1 y ab) x =
        ((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ)) *
          moduliPartial 2 (phiComplexTwoModuliPlus 1 1) 0 x ab := by
      rw [hfn_x, hdx, hpa]; ring
    have h3sq : ((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ)) ^ 2 =
        (3 : ℂ) * sixthRootOmega ^ (4 : ℤ) := by
      have hs3 : (√3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
      rw [mul_pow, hs3, ← zpow_natCast, ← zpow_mul]; rfl
    rw [hV, hdx', mul_pow, h3sq]; ring
  have hm := congrFun (congrFun
    (moduliMetric_phiComplexTwoModuliPlus (β₀ := 1) (β₁ := 1) (ab := ab)
      one_ne_zero one_ne_zero complexTwoModuliPlus_nonresonant_witness) 0) 0
  rw [moduliMetric_apply, complexModuliMetricPlus_00] at hm
  simp_rw [← sq] at hm
  have hred : reducedPotential 2 Vnorm (phiComplexTwoModuliPlus 1 1) ab =
      ((6 * √3 : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ) := by
    rw [reducedPotential_apply, integral_congr_ae hae, integral_const_mul, hm]
    have hpow6 :
        sixthRootOmega ^ (4 : ℤ) * sixthRootOmega ^ (4 : ℤ) = sixthRootOmega ^ (2 : ℤ) := by
      rw [← zpow_add₀ sixthRootOmega_ne_zero,
        show (4 : ℤ) + 4 = (6 : ℕ) + (2 : ℤ) by norm_num,
        zpow_add₀ sixthRootOmega_ne_zero, zpow_natCast, sixthRootOmega_pow_six, one_mul]
    calc (3 : ℂ) * sixthRootOmega ^ (4 : ℤ) * (((2 * √3 : ℝ) : ℂ) * sixthRootOmega ^ (4 : ℤ))
        = ((6 * √3 : ℝ) : ℂ) * (sixthRootOmega ^ (4 : ℤ) * sixthRootOmega ^ (4 : ℤ)) := by
          push_cast; ring
      _ = ((6 * √3 : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ) := by rw [hpow6]
  refine ⟨hpr, hred, ?_⟩
  rw [hpr, hred]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    (zpow_ne_zero 2 sixthRootOmega_ne_zero)

/-! ### Discrepancy 2 (, `NHModuli.tex:111`) -/

/-- Exact pointwise residual separating the true 1D Euler–Lagrange acceleration from the literally
printed `printedReducedAccel1D` (`NHModuli.tex:111`): the difference equals
`-((3/2) g'(u)\dot{u}^2 + 2 V'(u)) / g(u)`. -/
theorem erratum_ELred_general_discrepancy {g V u : ℝ → ℝ} {t : ℝ}
    (hg : DifferentiableAt ℝ g (u t)) (hV : DifferentiableAt ℝ V (u t))
    (hu : ContDiffAt ℝ 2 u t) (hg0 : g (u t) ≠ 0)
    (hEL : TauCeti.eulerLagrange1D (reducedLagrangian1D g V) u t = 0) :
    deriv (deriv u) t - printedReducedAccel1D g V (deriv u t) (u t) =
      -(((3 / 2 : ℝ) * deriv g (u t) * (deriv u t) ^ 2 + 2 * deriv V (u t)) / g (u t)) := by
  have hrep := (eulerLagrange1D_reducedLagrangian1D_eq_zero_iff hg hV hu hg0).mp hEL
  rw [hrep, repairedReducedAccel1D_apply, printedReducedAccel1D_apply]
  field_simp [hg0]; ring

/-- Constant-metric counterexample to  (`NHModuli.tex:111`): for `g(u) = -2`,
`V(u) = u`, and `u(t) = t^2/4`, `u` satisfies `TauCeti.eulerLagrange1D = 0` everywhere, whereas
`printedReducedAccel1D` yields `-1/2 \neq 1/2 = \ddot{u}(t)`. -/
theorem erratum_ELred_constant_metric_counterexample (t : ℝ) :
    let g : ℝ → ℝ := fun _ ↦ -2
    let V : ℝ → ℝ := id
    let u : ℝ → ℝ := fun s ↦ s ^ 2 / 4
    TauCeti.eulerLagrange1D (reducedLagrangian1D g V) u t = 0 ∧
      deriv (deriv u) t = 1 / 2 ∧
      printedReducedAccel1D g V (deriv u t) (u t) = -1 / 2 ∧
      deriv (deriv u) t ≠ printedReducedAccel1D g V (deriv u t) (u t) := by
  intro g V u
  have hu : ContDiff ℝ 2 u := (contDiff_id.pow 2).div_const 4
  have hdu1 : deriv u = fun s : ℝ ↦ s / 2 := funext fun s ↦ by
    have hd : HasDerivAt u (s / 2) s := by
      simpa using ((hasDerivAt_pow 2 s).div_const 4).congr_deriv (by ring)
    exact hd.deriv
  have hdu2 : deriv (deriv u) t = 1 / 2 := by
    rw [hdu1]
    exact (((hasDerivAt_id t).div_const 2).congr_deriv (by ring)).deriv
  have hEL : TauCeti.eulerLagrange1D (reducedLagrangian1D g V) u t = 0 := by
    rw [eulerLagrange1D_reducedLagrangian1D (differentiableAt_const (-2))
      differentiableAt_id hu.contDiffAt, hdu2]
    norm_num
  have hpr : printedReducedAccel1D g V (deriv u t) (u t) = -1 / 2 := by
    rw [printedReducedAccel1D_apply]
    simp only [g, V, deriv_const', zero_mul, zero_add]
    norm_num
  exact ⟨hEL, hdu2, hpr, by linarith⟩

/-- Variable-metric counterexample to  (`NHModuli.tex:111`): for `g(u) = -(1 + u^2)`,
`V(u) = (1 + u^2)/2`, and `u(t) = t`, `u` satisfies `TauCeti.eulerLagrange1D = 0` everywhere, yet at
`t = 1` we have `\ddot{u}(1) = 0 \neq 1/2 = printedReducedAccel1D`. -/
theorem erratum_ELred_variable_metric_counterexample :
    let g : ℝ → ℝ := fun w ↦ -(1 + w ^ 2)
    let V : ℝ → ℝ := fun w ↦ (1 + w ^ 2) / 2
    let u : ℝ → ℝ := id
    (∀ t : ℝ, TauCeti.eulerLagrange1D (reducedLagrangian1D g V) u t = 0) ∧
      deriv (deriv u) 1 = 0 ∧
      printedReducedAccel1D g V (deriv u 1) (u 1) = 1 / 2 ∧
      deriv (deriv u) 1 ≠ printedReducedAccel1D g V (deriv u 1) (u 1) := by
  intro g V u
  have hg_d : ∀ w : ℝ, HasDerivAt g (-2 * w) w := fun w ↦ by
    exact (((hasDerivAt_pow 2 w).const_add 1).neg).congr_deriv (by ring)
  have hV_d : ∀ w : ℝ, HasDerivAt V w w := fun w ↦ by
    exact (((hasDerivAt_pow 2 w).const_add 1).div_const 2).congr_deriv (by ring)
  have hdu : deriv u = fun _ : ℝ ↦ 1 := funext fun t ↦ deriv_id t
  have hEL : ∀ t : ℝ, TauCeti.eulerLagrange1D (reducedLagrangian1D g V) u t = 0 := fun t ↦ by
    rw [eulerLagrange1D_reducedLagrangian1D (hg_d (u t)).differentiableAt
      (hV_d (u t)).differentiableAt (contDiff_id.contDiffAt),
      (hg_d (u t)).deriv, (hV_d (u t)).deriv, hdu, deriv_const']
    simp only [u, id_eq]; ring
  have hdu2 : deriv (deriv u) 1 = 0 := by rw [hdu, deriv_const']
  have hpr : printedReducedAccel1D g V (deriv u 1) (u 1) = 1 / 2 := by
    rw [printedReducedAccel1D_apply, (hg_d (u 1)).deriv, (hV_d (u 1)).deriv, hdu]
    norm_num [g, u]
  exact ⟨hEL, hdu2, hpr, by linarith⟩

/-- Pure-kinetic counterexample (`V = 0`) to  (`NHModuli.tex:111`): for
`g(u) = -\cosh^2 u`, `V = 0`, and `u(t) = \ln(t + \sqrt{1 + t^2})`, `u` satisfies the reduced
Euler–Lagrange equation at `t = 1` with `\ddot{u}(1) = -\sqrt{2}/4`, whereas
`printedReducedAccel1D = \sqrt{2}/2 \neq -\sqrt{2}/4`. -/
theorem erratum_ELred_pure_kinetic_counterexample :
    let g : ℝ → ℝ := fun w ↦ -(Real.cosh w) ^ 2
    let V : ℝ → ℝ := fun _ ↦ 0
    let u : ℝ → ℝ := fun s ↦ Real.log (s + √(1 + s ^ 2))
    TauCeti.eulerLagrange1D (reducedLagrangian1D g V) u 1 = 0 ∧
      deriv (deriv u) 1 = -√2 / 4 ∧
      printedReducedAccel1D g V (deriv u 1) (u 1) = √2 / 2 ∧
      deriv (deriv u) 1 ≠ printedReducedAccel1D g V (deriv u 1) (u 1) := by
  intro g V u
  let q : ℝ → ℝ := fun s ↦ 1 + s ^ 2
  have hq_pos : ∀ s : ℝ, 0 < q s := fun s ↦ by dsimp [q]; positivity
  have hsq_pos : ∀ s : ℝ, 0 < s + √(q s) := fun s ↦ by
    have hlt : |s| < √(q s) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg s) (by dsimp [q]; linarith)
    linarith [neg_abs_le s]
  have hq_cd : ContDiff ℝ 2 q := contDiff_const.add (contDiff_id.pow 2)
  have hsqrt_cd : ContDiff ℝ 2 (fun s ↦ √(q s)) :=
    ContDiff.sqrt hq_cd fun s ↦ (hq_pos s).ne'
  have hu_cd : ContDiff ℝ 2 u := (contDiff_id.add hsqrt_cd).log fun s ↦ (hsq_pos s).ne'
  have hdu : deriv u = fun s : ℝ ↦ (√(q s))⁻¹ := funext fun s ↦ by
    have hq_d : HasDerivAt q (2 * s) s :=
      ((hasDerivAt_pow 2 s).const_add 1).congr_deriv (by ring)
    have hr_d : HasDerivAt (fun r ↦ r + √(q r)) (1 + (2 * s) / (2 * √(q s))) s :=
      (hasDerivAt_id s).fun_add (HasDerivAt.sqrt hq_d (hq_pos s).ne')
    have hu_d : HasDerivAt u ((1 + (2 * s) / (2 * √(q s))) / (s + √(q s))) s :=
      hr_d.log (hsq_pos s).ne'
    rw [hu_d.deriv]
    have hrt_ne : √(q s) ≠ 0 := (Real.sqrt_pos.mpr (hq_pos s)).ne'
    have hsq_ne : s + √(q s) ≠ 0 := (hsq_pos s).ne'
    field_simp [hrt_ne, hsq_ne]; ring
  have hdu2 : ∀ s : ℝ, deriv (deriv u) s = -s / (q s * √(q s)) := fun s ↦ by
    have hq_d : HasDerivAt q (2 * s) s :=
      ((hasDerivAt_pow 2 s).const_add 1).congr_deriv (by ring)
    have hrt_d := HasDerivAt.sqrt hq_d (hq_pos s).ne'
    have hinv_d : HasDerivAt (fun r ↦ (√(q r))⁻¹)
        (-((2 * s) / (2 * √(q s))) / √(q s) ^ 2) s :=
      hrt_d.inv (Real.sqrt_pos.mpr (hq_pos s)).ne'
    rw [hdu, hinv_d.deriv]
    have hrt_ne : √(q s) ≠ 0 := (Real.sqrt_pos.mpr (hq_pos s)).ne'
    have hsq_rt : √(q s) ^ 2 = q s := Real.sq_sqrt (hq_pos s).le
    field_simp [hrt_ne, (hq_pos s).ne']
    rw [hsq_rt]
  have hg_d : ∀ w : ℝ, HasDerivAt g (-2 * Real.cosh w * Real.sinh w) w := fun w ↦ by
    exact (((Real.hasDerivAt_cosh w).pow 2).neg).congr_deriv (by ring)
  have hcosh_u : Real.cosh (u 1) = √2 := by
    have hpos : 0 < 1 + √2 := by positivity
    have hinv : (1 + √2)⁻¹ = √2 - 1 := by
      have hne : 1 + √2 ≠ 0 := hpos.ne'
      field_simp [hne]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [show u 1 = Real.log (1 + √2) by norm_num [u], Real.cosh_eq, Real.exp_log hpos,
      Real.exp_neg, Real.exp_log hpos, hinv]
    ring
  have hsinh_u : Real.sinh (u 1) = 1 := by
    have hpos : 0 < 1 + √2 := by positivity
    have hinv : (1 + √2)⁻¹ = √2 - 1 := by
      have hne : 1 + √2 ≠ 0 := hpos.ne'
      field_simp [hne]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [show u 1 = Real.log (1 + √2) by norm_num [u], Real.sinh_eq, Real.exp_log hpos,
      Real.exp_neg, Real.exp_log hpos, hinv]
    ring
  have hq1 : q 1 = 2 := by norm_num [q]
  have h2_sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_ne : √2 ≠ 0 := by positivity
  have hEL : TauCeti.eulerLagrange1D (reducedLagrangian1D g V) u 1 = 0 := by
    rw [eulerLagrange1D_reducedLagrangian1D (hg_d (u 1)).differentiableAt
      (differentiableAt_const 0) hu_cd.contDiffAt, (hg_d (u 1)).deriv, deriv_const',
      hdu2 1, hdu, show g (u 1) = -2 by simp [g, hcosh_u, h2_sq], hcosh_u, hsinh_u]
    dsimp only [V]
    rw [hq1]; field_simp [h2_ne]; ring
  have hdu2_1 : deriv (deriv u) 1 = -√2 / 4 := by
    rw [hdu2 1, hq1]; field_simp [h2_ne]; rw [h2_sq]; ring
  have hpr : printedReducedAccel1D g V (deriv u 1) (u 1) = √2 / 2 := by
    rw [printedReducedAccel1D_apply, (hg_d (u 1)).deriv, deriv_const', hdu,
      show g (u 1) = -2 by simp [g, hcosh_u, h2_sq], hcosh_u, hsinh_u]
    dsimp only [V]
    rw [hq1]; field_simp [h2_ne]; rw [h2_sq]; ring
  exact ⟨hEL, hdu2_1, hpr, by linarith [show 0 < √2 by positivity]⟩

/-! ### Discrepancy 3 (`NHModuli.tex:151`: Lorentz boost velocity sign) -/

/-- Counterexample to the `+` sign in `v = \pm \sqrt{k^2 - 3}/k` (`NHModuli.tex:151`): for
`k = 2 > \sqrt{3}` and `\beta = i\pi/2`, boosting `\phi_I^\pm(x, \beta)` with velocity
`+\sqrt{k^2 - 3}/k = 1/2` fails to reproduce `\varphi_I^\pm`, whereas `-1/2` succeeds. -/
theorem erratum_lorentzBoost_pos_sign_mismatch :
    let u : ℂ := I * ((Real.pi / 2 : ℝ) : ℂ)
    let k : ℝ := 2
    let v : ℝ := √(k ^ 2 - 3) / k
    lorentzBoost (fun y ↦ phiOneStaticPlus y u) v 0 1 ≠ phiOnePlus u k 0 1 ∧
      lorentzBoost (fun y ↦ phiOneStaticMinus y u) v 0 1 ≠ phiOneMinus u k 0 1 ∧
      lorentzBoost (fun y ↦ phiOneStaticPlus y u) (-v) 0 1 = phiOnePlus u k 0 1 ∧
      lorentzBoost (fun y ↦ phiOneStaticMinus y u) (-v) 0 1 = phiOneMinus u k 0 1 := by
  intro u k v
  have hk : √3 < k := by
    dsimp [k]; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1v : √(1 - v ^ 2) = √3 / 2 := by
    have hv : v = 1 / 2 := by dsimp [v, k]; norm_num
    rw [hv, show 1 - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have harg_b : ((√3 * ((0 - v * 1) / √(1 - v ^ 2)) : ℝ) : ℂ) = (-1 : ℂ) := by
    have hv : v = 1 / 2 := by dsimp [v, k]; norm_num
    have h3 : √3 ≠ 0 := by positivity
    rw [h1v, hv]; push_cast; field_simp [h3]; ring
  have harg_e : phiOneArg u k 0 1 = u + 1 := by
    rw [phiOneArg_apply]; dsimp [k]; norm_num
  have hsh1 : Real.sinh 1 ≠ 0 := Real.sinh_eq_zero.not.mpr one_ne_zero
  have hc_m : Complex.cosh (u + (-1 : ℂ)) = -I * (Real.sinh 1 : ℂ) := by
    rw [show u + (-1 : ℂ) = I * ((Real.pi / 2 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) by
        dsimp [u]; push_cast; ring,
      cosh_half_pi_I_add, Real.sinh_neg]; push_cast; ring
  have hc_p : Complex.cosh (u + 1) = I * (Real.sinh 1 : ℂ) := by
    rw [show u + (1 : ℂ) = I * ((Real.pi / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) by
        norm_num [u],
      cosh_half_pi_I_add]
  have hne_p : lorentzBoost (fun y ↦ phiOneStaticPlus y u) v 0 1 ≠ phiOnePlus u k 0 1 := by
    intro h
    have hexp := congrArg Complex.exp h
    rw [lorentzBoost_apply, phiOneStaticPlus_apply, phiOnePlus_apply, harg_b, harg_e] at hexp
    have hd1 : Complex.cosh (u + (-1 : ℂ)) - 1 ≠ 0 := by
      rw [hc_m]; intro h0
      have hr := congrArg Complex.re h0
      simp only [sub_re, mul_re, neg_re, I_re, ofReal_re, ofReal_im, one_re,
        zero_mul, sub_zero, mul_zero, neg_zero] at hr
      norm_num at hr
    have hn1 : Complex.cosh (u + (-1 : ℂ)) + 2 ≠ 0 := by
      rw [hc_m]; intro h0
      have hr := congrArg Complex.re h0
      simp only [add_re, mul_re, neg_re, I_re, ofReal_re, ofReal_im, re_ofNat,
        zero_mul, sub_zero, mul_zero, neg_zero] at hr
      norm_num at hr
    have hd2 : Complex.cosh (u + 1) - 1 ≠ 0 := by
      rw [hc_p]; intro h0
      have hr := congrArg Complex.re h0
      simp only [sub_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, one_re,
        zero_mul, sub_zero, mul_zero] at hr
      norm_num at hr
    have hn2 : Complex.cosh (u + 1) + 2 ≠ 0 := by
      rw [hc_p]; intro h0
      have hr := congrArg Complex.re h0
      simp only [add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, re_ofNat,
        zero_mul, sub_zero, mul_zero] at hr
      norm_num at hr
    rw [Complex.exp_log (by rw [phiOneRatioPlus_apply]; exact div_ne_zero hn1 hd1),
      Complex.exp_log (by rw [phiOneRatioPlus_apply]; exact div_ne_zero hn2 hd2),
      phiOneRatioPlus_apply, phiOneRatioPlus_apply, hc_m, hc_p] at hexp
    have hc_eq : -I * (Real.sinh 1 : ℂ) = I * (Real.sinh 1 : ℂ) := by
      have hd_m : -I * (Real.sinh 1 : ℂ) - 1 ≠ 0 := by rwa [← hc_m]
      have hd_p : I * (Real.sinh 1 : ℂ) - 1 ≠ 0 := by rwa [← hc_p]
      have hdiv : (1 : ℂ) + 3 / (-I * (Real.sinh 1 : ℂ) - 1) =
          1 + 3 / (I * (Real.sinh 1 : ℂ) - 1) := by
        rw [one_add_div hd_m, one_add_div hd_p,
          show (-I * (Real.sinh 1 : ℂ) - 1 + 3) = (-I * (Real.sinh 1 : ℂ) + 2) by ring,
          show (I * (Real.sinh 1 : ℂ) - 1 + 3) = (I * (Real.sinh 1 : ℂ) + 2) by ring]
        exact hexp
      have h3 : (3 : ℂ) / (-I * (Real.sinh 1 : ℂ) - 1) =
          3 / (I * (Real.sinh 1 : ℂ) - 1) := by linear_combination hdiv
      have hinv := mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0)
        (by simpa only [div_eq_mul_inv] using h3)
      have hinj := inv_inj.mp hinv
      linear_combination hinj
    have him := congrArg Complex.im hc_eq
    simp only [neg_mul, neg_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul,
      zero_add] at him
    exact hsh1 (by linarith)
  have hne_m : lorentzBoost (fun y ↦ phiOneStaticMinus y u) v 0 1 ≠ phiOneMinus u k 0 1 := by
    intro h
    have hexp := congrArg Complex.exp h
    rw [lorentzBoost_apply, phiOneStaticMinus_apply, phiOneMinus_apply, harg_b, harg_e] at hexp
    have hd1 : Complex.cosh (u + (-1 : ℂ)) + 1 ≠ 0 := by
      rw [hc_m]; intro h0
      have hr := congrArg Complex.re h0
      simp only [add_re, mul_re, neg_re, I_re, ofReal_re, ofReal_im, one_re,
        zero_mul, sub_zero, mul_zero, neg_zero] at hr
      norm_num at hr
    have hn1 : Complex.cosh (u + (-1 : ℂ)) - 2 ≠ 0 := by
      rw [hc_m]; intro h0
      have hr := congrArg Complex.re h0
      simp only [sub_re, mul_re, neg_re, I_re, ofReal_re, ofReal_im, re_ofNat,
        zero_mul, sub_zero, mul_zero, neg_zero] at hr
      norm_num at hr
    have hd2 : Complex.cosh (u + 1) + 1 ≠ 0 := by
      rw [hc_p]; intro h0
      have hr := congrArg Complex.re h0
      simp only [add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, one_re,
        zero_mul, sub_zero, mul_zero] at hr
      norm_num at hr
    have hn2 : Complex.cosh (u + 1) - 2 ≠ 0 := by
      rw [hc_p]; intro h0
      have hr := congrArg Complex.re h0
      simp only [sub_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, re_ofNat,
        zero_mul, sub_zero, mul_zero] at hr
      norm_num at hr
    rw [Complex.exp_log (by rw [phiOneRatioMinus_apply]; exact div_ne_zero hn1 hd1),
      Complex.exp_log (by rw [phiOneRatioMinus_apply]; exact div_ne_zero hn2 hd2),
      phiOneRatioMinus_apply, phiOneRatioMinus_apply, hc_m, hc_p] at hexp
    have hc_eq : -I * (Real.sinh 1 : ℂ) = I * (Real.sinh 1 : ℂ) := by
      have hd_m : -I * (Real.sinh 1 : ℂ) + 1 ≠ 0 := by rwa [← hc_m]
      have hd_p : I * (Real.sinh 1 : ℂ) + 1 ≠ 0 := by rwa [← hc_p]
      have hdiv : (1 : ℂ) - 3 / (-I * (Real.sinh 1 : ℂ) + 1) =
          1 - 3 / (I * (Real.sinh 1 : ℂ) + 1) := by
        rw [one_sub_div hd_m, one_sub_div hd_p,
          show (-I * (Real.sinh 1 : ℂ) + 1 - 3) = (-I * (Real.sinh 1 : ℂ) - 2) by ring,
          show (I * (Real.sinh 1 : ℂ) + 1 - 3) = (I * (Real.sinh 1 : ℂ) - 2) by ring]
        exact hexp
      have hinv : (-I * (Real.sinh 1 : ℂ) + 1)⁻¹ = (I * (Real.sinh 1 : ℂ) + 1)⁻¹ := by
        have h3 : (3 : ℂ) / (-I * (Real.sinh 1 : ℂ) + 1) = 3 / (I * (Real.sinh 1 : ℂ) + 1) := by
          linear_combination -hdiv
        exact mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) (by simpa [div_eq_mul_inv] using h3)
      have hinj := inv_inj.mp hinv
      linear_combination hinj
    have him := congrArg Complex.im hc_eq
    simp only [neg_mul, neg_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul,
      zero_add] at him
    exact hsh1 (by linarith)
  have hv_neg : -v = -√(k ^ 2 - 3) / k := by dsimp [v]; ring
  exact ⟨hne_p, hne_m,
    by rw [hv_neg]; exact lorentzBoost_phiOneStaticPlus hk u 0 1,
    by rw [hv_neg]; exact lorentzBoost_phiOneStaticMinus hk u 0 1⟩

/-- Negative-`k` Lorentz boost sign check (`NHModuli.tex:151`): for `k = -2 < -\sqrt{3}` and
`u = i\pi/2 + 1`, `v = -\sqrt{k^2 - 3}/k = +1/2` requires negating `u \mapsto -u` in
`\phi_I^\pm(x, -u)`; without negating `u`, the boost mismatches `\varphi_I^\pm`. -/
theorem erratum_lorentzBoost_neg_k_requires_neg_u :
    let u : ℂ := I * ((Real.pi / 2 : ℝ) : ℂ) + 1
    let k : ℝ := -2
    let v : ℝ := -√(k ^ 2 - 3) / k
    lorentzBoost (fun y ↦ phiOneStaticPlus y u) v 0 1 ≠ phiOnePlus u k 0 1 ∧
      lorentzBoost (fun y ↦ phiOneStaticMinus y u) v 0 1 ≠ phiOneMinus u k 0 1 ∧
      lorentzBoost (fun y ↦ phiOneStaticPlus y (-u)) v 0 1 = phiOnePlus u k 0 1 ∧
      lorentzBoost (fun y ↦ phiOneStaticMinus y (-u)) v 0 1 = phiOneMinus u k 0 1 := by
  intro u k v
  have hk : k < -√3 := by
    dsimp [k]
    have h : √3 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hv_eq : v = 1 / 2 := by dsimp [v, k]; norm_num
  have h1v : √(1 - v ^ 2) = √3 / 2 := by
    rw [hv_eq, show 1 - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have harg_b : u + ((√3 * ((0 - v * 1) / √(1 - v ^ 2)) : ℝ) : ℂ) =
      I * ((Real.pi / 2 : ℝ) : ℂ) := by
    have h3 : √3 ≠ 0 := by positivity
    rw [h1v, hv_eq, show ((√3 * ((0 - 1 / 2 * 1) / (√3 / 2)) : ℝ) : ℂ) = (-1 : ℂ) by
      push_cast; field_simp [h3]; ring]
    dsimp [u]; ring
  have harg_e : phiOneArg u k 0 1 = I * ((Real.pi / 2 : ℝ) : ℂ) + 2 := by
    rw [phiOneArg_apply]; dsimp [u, k]; norm_num; ring
  have hc_b : Complex.cosh (I * ((Real.pi / 2 : ℝ) : ℂ)) = 0 := by
    simpa using cosh_half_pi_I_add 0
  have hc_e : Complex.cosh (I * ((Real.pi / 2 : ℝ) : ℂ) + 2) = I * (Real.sinh 2 : ℂ) := by
    simpa using cosh_half_pi_I_add 2
  have hsh2 : Real.sinh 2 ≠ 0 := Real.sinh_eq_zero.not.mpr (by norm_num)
  have hne_p : lorentzBoost (fun y ↦ phiOneStaticPlus y u) v 0 1 ≠ phiOnePlus u k 0 1 := by
    intro h
    have hexp := congrArg Complex.exp h
    rw [lorentzBoost_apply, phiOneStaticPlus_apply, phiOnePlus_apply, harg_b, harg_e,
      phiOneRatioPlus_apply, phiOneRatioPlus_apply, hc_b, hc_e] at hexp
    have hd2 : I * (Real.sinh 2 : ℂ) - 1 ≠ 0 := fun h0 ↦ by
      have hr := congrArg Complex.re h0
      simp only [sub_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, one_re,
        zero_mul, sub_zero, mul_zero] at hr
      norm_num at hr
    have hn2 : I * (Real.sinh 2 : ℂ) + 2 ≠ 0 := fun h0 ↦ by
      have hr := congrArg Complex.re h0
      simp only [add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, re_ofNat,
        zero_mul, sub_zero, mul_zero] at hr
      norm_num at hr
    rw [show (0 + 2 : ℂ) / (0 - 1) = (-2 : ℂ) by norm_num,
      Complex.exp_log (by norm_num), Complex.exp_log (div_ne_zero hn2 hd2)] at hexp
    have h0 : 3 * I * (Real.sinh 2 : ℂ) = 0 := by
      have hm := (eq_div_iff hd2).mp hexp; linear_combination -hm
    have him := congrArg Complex.im h0
    simp only [mul_im, mul_re, I_re, I_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im,
      zero_im] at him
    exact hsh2 (by linarith)
  have hne_m : lorentzBoost (fun y ↦ phiOneStaticMinus y u) v 0 1 ≠ phiOneMinus u k 0 1 := by
    intro h
    have hexp := congrArg Complex.exp h
    rw [lorentzBoost_apply, phiOneStaticMinus_apply, phiOneMinus_apply, harg_b, harg_e,
      phiOneRatioMinus_apply, phiOneRatioMinus_apply, hc_b, hc_e] at hexp
    have hd2 : I * (Real.sinh 2 : ℂ) + 1 ≠ 0 := fun h0 ↦ by
      have hr := congrArg Complex.re h0
      simp only [add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, one_re,
        zero_mul, sub_zero, mul_zero] at hr
      norm_num at hr
    have hn2 : I * (Real.sinh 2 : ℂ) - 2 ≠ 0 := fun h0 ↦ by
      have hr := congrArg Complex.re h0
      simp only [sub_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, re_ofNat,
        zero_mul, sub_zero, mul_zero] at hr
      norm_num at hr
    rw [show (0 - 2 : ℂ) / (0 + 1) = (-2 : ℂ) by norm_num,
      Complex.exp_log (by norm_num), Complex.exp_log (div_ne_zero hn2 hd2)] at hexp
    have h0 : 3 * I * (Real.sinh 2 : ℂ) = 0 := by
      have hm := (eq_div_iff hd2).mp hexp; linear_combination -hm
    have him := congrArg Complex.im h0
    simp only [mul_im, mul_re, I_re, I_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im,
      zero_im] at him
    exact hsh2 (by linarith)
  exact ⟨hne_p, hne_m, lorentzBoost_phiOneStaticPlus_neg hk u 0 1,
    lorentzBoost_phiOneStaticMinus_neg hk u 0 1⟩

/-! ### Discrepancy 4 (`NHModuli.tex:174`: `printedOneSolitonExpectation`) -/

/-- Exact discrepancy between the energy/momentum position expectations `<x>_t` for `\varphi_I^\pm`
and `printedOneSolitonExpectation` (`NHModuli.tex:174`), showing both the `\beta` sign flip and
the missing `\mathcal{PT}` imaginary shifts `-2\pi i/3` (bright) and `-\pi i/3` (dark). -/
theorem erratum_oneSolitonExpectation_general {b₀ k β_r t : ℝ}
    (hk : √3 < |k|) (hb₀ : b₀ ∈ Ioo 0 Real.pi) :
    let β : ℂ := (β_r : ℂ) + I * (b₀ : ℂ)
    positionExpectation (fun x ↦ fieldEnergyDensity bulloughDoddPotential (phiOnePlus β k) x t) -
        printedOneSolitonExpectation β k t =
        -(2 * (β_r : ℂ) + I * (2 * (b₀ : ℂ) - 2 * Real.pi / 3)) / (k : ℂ) ∧
      positionExpectation (fun x ↦
          fieldEnergyDensity bulloughDoddPotential (phiOneMinus β k) x t) -
        printedOneSolitonExpectation β k t =
        -(2 * (β_r : ℂ) + I * (2 * (b₀ : ℂ) - Real.pi / 3)) / (k : ℂ) := by
  intro β
  rw [positionExpectation_energy_phiOnePlus hk hb₀, positionExpectation_energy_phiOneMinus hk hb₀,
    printedOneSolitonExpectation_apply]
  refine ⟨?_, ?_⟩ <;> dsimp [β] <;> ring

/-- Concrete counterexamples to `\langle x \rangle_t = -\frac{1}{k}(\sqrt{k^2 - 3}\,t - \beta)`
(`NHModuli.tex:174`) for both energy and momentum densities on both `\varphi_I^+` and `\varphi_I^-`,
including the pure-imaginary regularization case `\beta_r = 0, b_0 = \pi/2`. -/
theorem erratum_oneSolitonExpectation_counterexample :
    let b₀ : ℝ := Real.pi / 2
    let k : ℝ := 2
    let β : ℂ := (1 : ℂ) + I * (b₀ : ℂ)
    positionExpectation (fun x ↦ fieldEnergyDensity bulloughDoddPotential (phiOnePlus β k) x 0) ≠
        printedOneSolitonExpectation β k 0 ∧
      positionExpectation (fun x ↦ fieldMomentumDensity (phiOnePlus β k) x 0) ≠
        printedOneSolitonExpectation β k 0 ∧
      positionExpectation (fun x ↦
          fieldEnergyDensity bulloughDoddPotential (phiOneMinus β k) x 0) ≠
        printedOneSolitonExpectation β k 0 ∧
      positionExpectation (fun x ↦ fieldMomentumDensity (phiOneMinus β k) x 0) ≠
        printedOneSolitonExpectation β k 0 ∧
      positionExpectation (fun x ↦
          fieldEnergyDensity bulloughDoddPotential (phiOnePlus (I * (b₀ : ℂ)) k) x 0) ≠
        printedOneSolitonExpectation (I * (b₀ : ℂ)) k 0 := by
  intro b₀ k β
  have hb₀ : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hk : √3 < |(2 : ℝ)| := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have he_p := positionExpectation_energy_phiOnePlus (β_r := 1) (t := 0) hk hb₀
  have hm_p := positionExpectation_momentum_phiOnePlus (β_r := 1) (t := 0) hk hb₀
  have he_m := positionExpectation_energy_phiOneMinus (β_r := 1) (t := 0) hk hb₀
  have hm_m := positionExpectation_momentum_phiOneMinus (β_r := 1) (t := 0) hk hb₀
  have he_p0 :
      positionExpectation (fun x ↦
        fieldEnergyDensity bulloughDoddPotential (phiOnePlus (I * (b₀ : ℂ)) k) x 0) =
      -(I * (b₀ : ℂ) + ((√(k ^ 2 - 3) * (0 : ℝ) : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * I / 3) /
        (k : ℂ) := by
    simpa [b₀, k] using positionExpectation_energy_phiOnePlus (β_r := 0) (t := 0) hk hb₀
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hre := congrArg Complex.re
      (he_p.symm.trans (h.trans (printedOneSolitonExpectation_apply _ _ _)))
    simp [β, k] at hre; norm_num at hre
  · intro h
    have hre := congrArg Complex.re
      (hm_p.symm.trans (h.trans (printedOneSolitonExpectation_apply _ _ _)))
    simp [β, k] at hre; norm_num at hre
  · intro h
    have hre := congrArg Complex.re
      (he_m.symm.trans (h.trans (printedOneSolitonExpectation_apply _ _ _)))
    simp [β, k] at hre; norm_num at hre
  · intro h
    have hre := congrArg Complex.re
      (hm_m.symm.trans (h.trans (printedOneSolitonExpectation_apply _ _ _)))
    simp [β, k] at hre; norm_num at hre
  · intro h
    have him := congrArg Complex.im
      (he_p0.symm.trans (h.trans (printedOneSolitonExpectation_apply _ _ _)))
    simp [b₀, k] at him; linarith [Real.pi_pos]

end Papers.arxiv_2208_03199
