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

public import Papers.arxiv_2208_03199.OneSolitonProfile
import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Type-II Complex Bullough–Dodd One-Soliton Family and Static Limits

Algebraic sixth-root-of-unity vacuum identities, rational Type-II profile derivatives, exact
Type-II Bullough–Dodd wave equations, continuous static limits, two-modulus reparametrizations,
and static ODEs of `arXiv:2208.03199v1` under standard Lean axioms.

## Main declarations

- **Sixth roots of unity & complex vacuum identities**:
  `sixthRootOmega_ne_zero`, `sixthRootOmega_pow_three`, `sixthRootOmega_pow_six`,
  `halfSixthRootOmegaPlus_sq`, `halfSixthRootOmegaMinus_sq`, `sixthRootOmega_zpow_two_eq_rect`,
  `sixthRootOmega_zpow_neg_two_eq_rect`, `sixthRootOmega_zpow_two_re`,
  `sixthRootOmega_zpow_neg_two_re`, `sixthRootOmega_zpow_two_im`,
  `sixthRootOmega_zpow_neg_two_im`, `sixthRootOmega_zpow_two_pow_three`,
  `sixthRootOmega_zpow_neg_two_pow_three`, `bulloughDoddForce_log_sixthRootOmega_zpow_neg_two`,
  `bulloughDoddForce_log_sixthRootOmega_zpow_two`, `mul_I_sixthRootOmega_zpow_four`,
  `neg_sixthRootOmega_zpow_four`, `mul_I_sixthRootOmega_zpow_neg_four`,
  `neg_sixthRootOmega_zpow_neg_four`.
- **Type-II rational profile & logarithmic derivative**:
  `typeIIRatio`, `typeIIRatio_eq_div`, `typeIIBetaRatio_eq`, `typeIIBetaDen_ne_iff`,
  `hasDerivAt_log_typeIIRatio_exp`, `typeIIRatio_bogomolny_eq_zero`,
  `ae_slitPlane_typeIIRatio`.
- **Type-II Bullough–Dodd PDE, static ODEs & static limits**:
  `phiComplexOnePlus_pde`, `phiComplexOneMinus_pde`, `phiComplexOnePlus_eq_staticPlus`,
  `phiComplexOneMinus_eq_staticMinus`, `tendsto_phiComplexOnePlus_staticPlus`,
  `tendsto_phiComplexOneMinus_staticMinus`, `phiComplexTwoModuliPlus_eq_phiComplexOnePlus`,
  `phiComplexTwoModuliMinus_eq_phiComplexOneMinus`, `phiComplexOneStaticPlus_ode`,
  `phiComplexOneStaticMinus_ode`, `phiComplexTwoModuliPlus_ode`,
  `phiComplexTwoModuliMinus_ode`.

## Source correspondence

Corresponds to Section 3.2 of `NHModuli.tex` (`arXiv:2208.03199v1`,
lines 180–198): , , and .
-/

public section

noncomputable section

namespace Papers.arxiv_2208_03199

open Complex Filter MeasureTheory Set
open scoped Real Topology

/-! ### Algebraic properties of `\omega = e^{i\pi/3}` and `\omega^{\pm 1/2}` -/

/-- The primitive sixth root of unity `\omega = e^{i\pi/3}` is nonzero. -/
theorem sixthRootOmega_ne_zero : sixthRootOmega ≠ 0 := by
  rw [sixthRootOmega_def]
  exact Complex.exp_ne_zero _

/-- Cube identity `\omega^3 = -1` for `\omega = e^{i\pi/3}`. -/
theorem sixthRootOmega_pow_three : sixthRootOmega ^ 3 = -1 := by
  rw [sixthRootOmega_def, ← Complex.exp_nat_mul]
  have h : (3 : ℕ) * (Complex.I * Real.pi / 3) = Real.pi * Complex.I := by push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

/-- Sixth-power identity `\omega^6 = 1` for `\omega = e^{i\pi/3}`. -/
theorem sixthRootOmega_pow_six : sixthRootOmega ^ 6 = 1 := by
  have h : sixthRootOmega ^ 6 = (sixthRootOmega ^ 3) ^ 2 := by ring
  rw [h, sixthRootOmega_pow_three]
  norm_num

/-- Square of `\omega^{1/2} = e^{i\pi/6}` equals `\omega`. -/
theorem halfSixthRootOmegaPlus_sq : halfSixthRootOmegaPlus ^ 2 = sixthRootOmega := by
  rw [halfSixthRootOmegaPlus_def, sixthRootOmega_def, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- Square of `\omega^{-1/2} = e^{-i\pi/6}` equals `\omega^{-1}`. -/
theorem halfSixthRootOmegaMinus_sq :
    halfSixthRootOmegaMinus ^ 2 = sixthRootOmega ^ (-1 : ℤ) := by
  rw [halfSixthRootOmegaMinus_def, sixthRootOmega_def, zpow_neg_one, ← Complex.exp_neg,
    ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma sixthRootOmega_eq_rect :
    sixthRootOmega = (1 / 2 : ℂ) + ((√3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [sixthRootOmega_def]
  have h : Complex.I * Real.pi / 3 = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  push_cast; ring

/-- Rectangular decomposition `\omega^2 = -1/2 + i\sqrt{3}/2`. -/
theorem sixthRootOmega_zpow_two_eq_rect :
    sixthRootOmega ^ (2 : ℤ) = (-1 / 2 : ℂ) + ((√3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [show sixthRootOmega ^ (2 : ℤ) = sixthRootOmega ^ (2 : ℕ) by rfl, sixthRootOmega_eq_rect]
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by positivity)
  push_cast; ring_nf; rw [Complex.I_sq, h3]; ring

/-- Rectangular decomposition `\omega^{-2} = -1/2 - i\sqrt{3}/2`. -/
theorem sixthRootOmega_zpow_neg_two_eq_rect :
    sixthRootOmega ^ (-2 : ℤ) = (-1 / 2 : ℂ) - ((√3 / 2 : ℝ) : ℂ) * Complex.I := by
  have h6 : sixthRootOmega ^ (-2 : ℤ) = -sixthRootOmega := by
    rw [zpow_neg, show sixthRootOmega ^ (2 : ℤ) = sixthRootOmega ^ 2 by rfl]
    apply inv_eq_of_mul_eq_one_right
    calc
      sixthRootOmega ^ 2 * -sixthRootOmega = -(sixthRootOmega ^ 3) := by ring
      _ = 1 := by rw [sixthRootOmega_pow_three]; ring
  rw [h6, sixthRootOmega_eq_rect]; ring

/-- Negative real part `\mathrm{Re}(\omega^2) = -1/2` governing spatial exponential decay. -/
theorem sixthRootOmega_zpow_two_re : (sixthRootOmega ^ (2 : ℤ)).re = -1 / 2 := by
  rw [sixthRootOmega_zpow_two_eq_rect]; simp

/-- Negative real part `\mathrm{Re}(\omega^{-2}) = -1/2` governing spatial exponential decay. -/
theorem sixthRootOmega_zpow_neg_two_re : (sixthRootOmega ^ (-2 : ℤ)).re = -1 / 2 := by
  rw [sixthRootOmega_zpow_neg_two_eq_rect]; simp

/-- Imaginary part `\mathrm{Im}(\omega^2) = \sqrt{3}/2`. -/
theorem sixthRootOmega_zpow_two_im : (sixthRootOmega ^ (2 : ℤ)).im = √3 / 2 := by
  rw [sixthRootOmega_zpow_two_eq_rect]; simp

/-- Imaginary part `\mathrm{Im}(\omega^{-2}) = -\sqrt{3}/2`. -/
theorem sixthRootOmega_zpow_neg_two_im : (sixthRootOmega ^ (-2 : ℤ)).im = -(√3 / 2) := by
  rw [sixthRootOmega_zpow_neg_two_eq_rect]; simp

/-- Cube-root-of-unity identity `(\omega^2)^3 = 1`. -/
theorem sixthRootOmega_zpow_two_pow_three : (sixthRootOmega ^ (2 : ℤ)) ^ 3 = 1 := by
  rw [show sixthRootOmega ^ (2 : ℤ) = sixthRootOmega ^ 2 by rfl]
  linear_combination sixthRootOmega_pow_six

/-- Cube-root-of-unity identity `(\omega^{-2})^3 = 1`. -/
theorem sixthRootOmega_zpow_neg_two_pow_three : (sixthRootOmega ^ (-2 : ℤ)) ^ 3 = 1 := by
  rw [← zpow_natCast, ← zpow_mul, show (-2 : ℤ) * (3 : ℕ) = -((6 : ℕ) : ℤ) by norm_num,
    zpow_neg, zpow_natCast, sixthRootOmega_pow_six, inv_one]

private lemma bulloughDoddForce_log_of_cube_one {w : ℂ} (hw : w ≠ 0) (hc : w ^ 3 = 1) :
    bulloughDoddForce (Complex.log w) = 0 := by
  rw [bulloughDoddForce_apply, Complex.exp_log hw]
  have h2 : (-2 : ℂ) * Complex.log w = -((2 : ℕ) * Complex.log w) := by push_cast; ring
  rw [h2, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_log hw]
  have hinv : (w ^ 2)⁻¹ = w := by field_simp [hw]; exact hc.symm
  rw [hinv, sub_self]

/-- Complex vacuum equilibrium `V_{\mathrm{BD}}'(\ln \omega^{-2}) = 0`. -/
theorem bulloughDoddForce_log_sixthRootOmega_zpow_neg_two :
    bulloughDoddForce (Complex.log (sixthRootOmega ^ (-2 : ℤ))) = 0 :=
  bulloughDoddForce_log_of_cube_one
    (zpow_ne_zero _ sixthRootOmega_ne_zero) sixthRootOmega_zpow_neg_two_pow_three

/-- Complex vacuum equilibrium `V_{\mathrm{BD}}'(\ln \omega^{2}) = 0`. -/
theorem bulloughDoddForce_log_sixthRootOmega_zpow_two :
    bulloughDoddForce (Complex.log (sixthRootOmega ^ (2 : ℤ))) = 0 :=
  bulloughDoddForce_log_of_cube_one
    (zpow_ne_zero _ sixthRootOmega_ne_zero) sixthRootOmega_zpow_two_pow_three

/-- Off-diagonal metric phase relation `i \omega^4 = -\omega^{5/2}`. -/
theorem mul_I_sixthRootOmega_zpow_four :
    Complex.I * sixthRootOmega ^ (4 : ℤ) = -(halfSixthRootOmegaPlus ^ (5 : ℕ)) := by
  rw [← Complex.exp_pi_div_two_mul_I, sixthRootOmega_def, halfSixthRootOmegaPlus_def,
    ← Complex.exp_int_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  have h : Real.pi / 2 * Complex.I + (4 : ℤ) * (Complex.I * Real.pi / 3) =
      (5 : ℕ) * (Complex.I * Real.pi / 6) + Real.pi * Complex.I := by push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I]; ring

/-- Lower-right metric phase relation `-\omega^4 = \omega`. -/
theorem neg_sixthRootOmega_zpow_four : -sixthRootOmega ^ (4 : ℤ) = sixthRootOmega := by
  have h4 : sixthRootOmega ^ (4 : ℤ) = sixthRootOmega ^ 3 * sixthRootOmega := by
    change sixthRootOmega ^ (4 : ℕ) = _; ring
  rw [h4, sixthRootOmega_pow_three]; ring

/-- Off-diagonal metric phase relation `i \omega^{-4} = +\omega^{-5/2}` on the negative branch. -/
theorem mul_I_sixthRootOmega_zpow_neg_four :
    Complex.I * sixthRootOmega ^ (-4 : ℤ) = halfSixthRootOmegaMinus ^ (5 : ℕ) := by
  rw [← Complex.exp_pi_div_two_mul_I, sixthRootOmega_def, halfSixthRootOmegaMinus_def,
    ← Complex.exp_int_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Lower-right metric phase relation `-\omega^{-4} = \omega^{-1}` on the negative branch. -/
theorem neg_sixthRootOmega_zpow_neg_four :
    -sixthRootOmega ^ (-4 : ℤ) = sixthRootOmega ^ (-1 : ℤ) := by
  rw [zpow_neg, show sixthRootOmega ^ (4 : ℤ) = sixthRootOmega ^ 4 by rfl, zpow_neg_one]
  have h4 : sixthRootOmega ^ 4 = -sixthRootOmega := by
    calc
      sixthRootOmega ^ 4 = sixthRootOmega ^ 3 * sixthRootOmega := by ring
      _ = -sixthRootOmega := by rw [sixthRootOmega_pow_three]; ring
  rw [h4, inv_neg, neg_neg]

/-! ### Type-II Bullough–Dodd PDE, static ODEs, and static limits -/

/-- Rational argument `w_0 (1 - 6u / (1 + u)^2)` inside the Type-II Bullough–Dodd logarithm. -/
def typeIIRatio (w₀ u : ℂ) : ℂ :=
  w₀ * (1 - 6 * u / (1 + u) ^ 2)

/-- Unapplied function unfolding of `typeIIRatio`. -/
theorem typeIIRatio_def :
    typeIIRatio = fun w₀ u : ℂ ↦ w₀ * (1 - 6 * u / (1 + u) ^ 2) := by rfl

/-- Pointwise evaluation of `typeIIRatio`. -/
@[simp]
theorem typeIIRatio_apply (w₀ u : ℂ) :
    typeIIRatio w₀ u = w₀ * (1 - 6 * u / (1 + u) ^ 2) := by rfl

/-- Common-denominator factorization `w_0 (1 - 4u + u^2) / (1 + u)^2` of `typeIIRatio`. -/
theorem typeIIRatio_eq_div (w₀ u : ℂ) (hu : 1 + u ≠ 0) :
    typeIIRatio w₀ u = w₀ * (1 - 4 * u + u ^ 2) / (1 + u) ^ 2 := by
  rw [typeIIRatio_apply]; field_simp [hu]; ring

/-- Projective invariance of the two-parameter rational term `6 \beta_0 \beta_1 E / (\beta_0 +
\beta_1 E)^2` for `\beta_0 \neq 0`. -/
theorem typeIIBetaRatio_eq {β₀ β₁ E : ℂ} (hβ₀ : β₀ ≠ 0) :
    6 * β₀ * β₁ * E / (β₀ + β₁ * E) ^ 2 =
      6 * ((β₁ / β₀) * E) / (1 + (β₁ / β₀) * E) ^ 2 := by
  have hsq : (β₀ + β₁ * E) ^ 2 = β₀ ^ 2 * (1 + β₁ / β₀ * E) ^ 2 := by field_simp [hβ₀]
  rw [hsq]
  calc
    6 * β₀ * β₁ * E / (β₀ ^ 2 * (1 + β₁ / β₀ * E) ^ 2) =
        (β₀ ^ 2 * (6 * (β₁ / β₀ * E))) / (β₀ ^ 2 * (1 + β₁ / β₀ * E) ^ 2) := by
      congr 1; field_simp [hβ₀]
    _ = 6 * (β₁ / β₀ * E) / (1 + β₁ / β₀ * E) ^ 2 :=
      mul_div_mul_left _ _ (pow_ne_zero 2 hβ₀)

/-- Equivalence between non-vanishing of `\beta_0 + \beta_1 E` and `1 + (\beta_1 / \beta_0) E`
for `\beta_0 \neq 0`. -/
theorem typeIIBetaDen_ne_iff {β₀ β₁ E : ℂ} (hβ₀ : β₀ ≠ 0) :
    β₀ + β₁ * E ≠ 0 ↔ 1 + (β₁ / β₀) * E ≠ 0 := by
  have h : β₀ + β₁ * E = β₀ * (1 + (β₁ / β₀) * E) := by field_simp [hβ₀]
  rw [h, mul_ne_zero_iff]
  exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hβ₀, h'⟩⟩

/-- Real-line derivative of `\ln(\mathrm{typeIIRatio}(w_0, c e^{\gamma s}))` off the pole locus
and logarithmic branch cut. -/
theorem hasDerivAt_log_typeIIRatio_exp {w₀ c γ : ℂ} {s : ℝ}
    (h1 : 1 + c * Complex.exp (γ * (s : ℂ)) ≠ 0)
    (hslit : typeIIRatio w₀ (c * Complex.exp (γ * (s : ℂ))) ∈ Complex.slitPlane) :
    HasDerivAt (fun r : ℝ ↦ Complex.log (typeIIRatio w₀ (c * Complex.exp (γ * (r : ℂ)))))
      (γ * 6 * (c * Complex.exp (γ * (s : ℂ))) * (c * Complex.exp (γ * (s : ℂ)) - 1) /
        ((1 + c * Complex.exp (γ * (s : ℂ))) *
          (1 - 4 * (c * Complex.exp (γ * (s : ℂ))) +
            (c * Complex.exp (γ * (s : ℂ))) ^ 2))) s := by
  set u := c * Complex.exp (γ * (s : ℂ))
  have hR_ne : typeIIRatio w₀ u ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hw₀ : w₀ ≠ 0 := fun h0 ↦ hR_ne (by simp [h0])
  have hquad : 1 - 4 * u + u ^ 2 ≠ 0 := fun hq ↦
    hR_ne (by rw [typeIIRatio_eq_div w₀ u h1, hq, mul_zero, zero_div])
  have hu_deriv : HasDerivAt (fun r : ℝ ↦ c * Complex.exp (γ * (r : ℂ))) (γ * u) s := by
    have hlin : HasDerivAt (fun r : ℝ ↦ γ * (r : ℂ)) γ s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).const_mul γ
    simpa [u, mul_assoc, mul_left_comm, mul_comm] using (hlin.cexp).const_mul c
  have hR_deriv : HasDerivAt (fun r : ℝ ↦ typeIIRatio w₀ (c * Complex.exp (γ * (r : ℂ))))
      (w₀ * (6 * (u - 1) / (1 + u) ^ 3) * (γ * u)) s := by
    have hden : HasDerivAt (fun r : ℝ ↦ (1 + c * Complex.exp (γ * (r : ℂ))) ^ 2)
        (2 * (1 + u) * (γ * u)) s := by
      rw [show (fun r : ℝ ↦ (1 + c * Complex.exp (γ * (r : ℂ))) ^ 2) =
        (fun r : ℝ ↦ 1 + c * Complex.exp (γ * (r : ℂ))) *
          (fun r : ℝ ↦ 1 + c * Complex.exp (γ * (r : ℂ))) by ext r; exact sq _]
      exact ((hu_deriv.const_add 1).mul (hu_deriv.const_add 1)).congr_deriv
        (by dsimp only [u]; ring)
    have hquot : HasDerivAt
        (fun r : ℝ ↦ 6 * (c * Complex.exp (γ * (r : ℂ))) /
          (1 + c * Complex.exp (γ * (r : ℂ))) ^ 2)
        ((6 * (γ * u) * (1 + u) ^ 2 - 6 * u * (2 * (1 + u) * (γ * u))) / ((1 + u) ^ 2) ^ 2)
        s := (hu_deriv.const_mul 6).div hden (pow_ne_zero 2 h1)
    refine (((hasDerivAt_const s (1 : ℂ)).sub hquot).const_mul w₀).congr_deriv ?_
    field_simp [h1]; ring
  have hlog := (Complex.hasDerivAt_log hslit).scomp s hR_deriv
  dsimp only [Function.comp_def] at hlog
  refine hlog.congr_deriv ?_
  rw [smul_eq_mul, typeIIRatio_eq_div w₀ u h1]
  field_simp [h1, hw₀, hquad]

private lemma second_deriv_log_typeIIRatio_exp {w₀ c γ : ℂ} {s : ℝ}
    (h1 : 1 + c * Complex.exp (γ * (s : ℂ)) ≠ 0)
    (hslit : typeIIRatio w₀ (c * Complex.exp (γ * (s : ℂ))) ∈ Complex.slitPlane) :
    deriv (deriv (fun r : ℝ ↦
        Complex.log (typeIIRatio w₀ (c * Complex.exp (γ * (r : ℂ)))))) s =
      γ ^ 2 * (6 * (c * Complex.exp (γ * (s : ℂ))) *
        (-(c * Complex.exp (γ * (s : ℂ))) ^ 4 + 2 * (c * Complex.exp (γ * (s : ℂ))) ^ 3 -
          6 * (c * Complex.exp (γ * (s : ℂ))) ^ 2 +
            2 * (c * Complex.exp (γ * (s : ℂ))) - 1)) /
        ((1 + c * Complex.exp (γ * (s : ℂ))) ^ 2 *
          (1 - 4 * (c * Complex.exp (γ * (s : ℂ))) +
            (c * Complex.exp (γ * (s : ℂ))) ^ 2) ^ 2) := by
  let ufn : ℝ → ℂ := fun r ↦ c * Complex.exp (γ * (r : ℂ))
  have hcont_u : Continuous ufn := by fun_prop
  have hev1 : ∀ᶠ r in 𝓝 s, 1 + ufn r ≠ 0 :=
    (continuous_const.add hcont_u).continuousAt.eventually_ne h1
  have hcontAt_R : ContinuousAt (fun r ↦ typeIIRatio w₀ (ufn r)) s := by
    simp only [typeIIRatio_apply]
    have hd : (1 + ufn s) ^ 2 ≠ 0 := pow_ne_zero 2 h1
    fun_prop (disch := exact hd)
  have hev_slit : ∀ᶠ r in 𝓝 s, typeIIRatio w₀ (ufn r) ∈ Complex.slitPlane :=
    hcontAt_R.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hslit)
  have hderiv_eq : deriv (fun r : ℝ ↦ Complex.log (typeIIRatio w₀ (ufn r))) =ᶠ[𝓝 s]
      fun r ↦ γ * 6 * ufn r * (ufn r - 1) /
        ((1 + ufn r) * (1 - 4 * ufn r + (ufn r) ^ 2)) := by
    filter_upwards [hev1, hev_slit] with r hr1 hrslit
    exact (hasDerivAt_log_typeIIRatio_exp hr1 hrslit).deriv
  rw [hderiv_eq.deriv_eq]
  set u := ufn s
  have hR_ne : typeIIRatio w₀ u ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hquad : 1 - 4 * u + u ^ 2 ≠ 0 := fun hq ↦
    hR_ne (by rw [typeIIRatio_eq_div w₀ u h1, hq, mul_zero, zero_div])
  have hu_deriv : HasDerivAt ufn (γ * u) s := by
    have hlin : HasDerivAt (fun r : ℝ ↦ γ * (r : ℂ)) γ s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).const_mul γ
    simpa [ufn, u, mul_assoc, mul_left_comm, mul_comm] using (hlin.cexp).const_mul c
  have hnum : HasDerivAt (fun r ↦ γ * 6 * ufn r * (ufn r - 1))
      (γ * 6 * (γ * u) * (u - 1) + γ * 6 * u * (γ * u)) s :=
    (hu_deriv.const_mul (γ * 6)).mul (hu_deriv.sub_const 1)
  have hsq : HasDerivAt (fun r ↦ (ufn r) ^ 2) (2 * u * (γ * u)) s := by
    rw [show (fun r ↦ (ufn r) ^ 2) = ufn * ufn by ext r; exact sq _]
    exact (hu_deriv.mul hu_deriv).congr_deriv (by dsimp only [u]; ring)
  have hden : HasDerivAt (fun r ↦ (1 + ufn r) * (1 - 4 * ufn r + (ufn r) ^ 2))
      ((γ * u) * (1 - 4 * u + u ^ 2) + (1 + u) * (0 - 4 * (γ * u) + 2 * u * (γ * u))) s :=
    (hu_deriv.const_add 1).mul
      (((hasDerivAt_const s (1 : ℂ)).sub (hu_deriv.const_mul 4)).add hsq)
  have hquot : HasDerivAt
      (fun r ↦ γ * 6 * ufn r * (ufn r - 1) / ((1 + ufn r) * (1 - 4 * ufn r + (ufn r) ^ 2)))
      (((γ * 6 * (γ * u) * (u - 1) + γ * 6 * u * (γ * u)) * ((1 + u) * (1 - 4 * u + u ^ 2)) -
        (γ * 6 * u * (u - 1)) *
          ((γ * u) * (1 - 4 * u + u ^ 2) + (1 + u) * (0 - 4 * (γ * u) + 2 * u * (γ * u)))) /
        ((1 + u) * (1 - 4 * u + u ^ 2)) ^ 2) s :=
    hnum.div hden (mul_ne_zero h1 hquad)
  rw [hquot.deriv]
  dsimp only [u, ufn] at *
  field_simp [h1, hquad]; ring

private lemma bulloughDoddForce_log_typeIIRatio {w₀ u : ℂ} (hw₃ : w₀ ^ 3 = 1)
    (h1 : 1 + u ≠ 0) (hslit : typeIIRatio w₀ u ∈ Complex.slitPlane) :
    bulloughDoddForce (Complex.log (typeIIRatio w₀ u)) =
      3 * w₀ * (6 * u * (-u ^ 4 + 2 * u ^ 3 - 6 * u ^ 2 + 2 * u - 1)) /
        ((1 + u) ^ 2 * (1 - 4 * u + u ^ 2) ^ 2) := by
  have hR_ne : typeIIRatio w₀ u ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hw₀ : w₀ ≠ 0 := fun h0 ↦ hR_ne (by simp [h0])
  have hquad : 1 - 4 * u + u ^ 2 ≠ 0 := fun hq ↦
    hR_ne (by rw [typeIIRatio_eq_div w₀ u h1, hq, mul_zero, zero_div])
  rw [bulloughDoddForce_apply, Complex.exp_log hR_ne]
  have h2 : (-2 : ℂ) * Complex.log (typeIIRatio w₀ u) =
      -((2 : ℕ) * Complex.log (typeIIRatio w₀ u)) := by push_cast; ring
  rw [h2, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_log hR_ne, ← inv_pow,
    typeIIRatio_eq_div w₀ u h1]
  have hw_inv : w₀⁻¹ ^ 2 = w₀ := by field_simp [hw₀]; exact hw₃.symm
  calc
    w₀ * (1 - 4 * u + u ^ 2) / (1 + u) ^ 2 -
        (w₀ * (1 - 4 * u + u ^ 2) / (1 + u) ^ 2)⁻¹ ^ 2 =
        w₀ * (1 - 4 * u + u ^ 2) / (1 + u) ^ 2 -
          w₀⁻¹ ^ 2 * (1 + u) ^ 4 / (1 - 4 * u + u ^ 2) ^ 2 := by field_simp [hw₀, h1, hquad]
    _ = 3 * w₀ * (6 * u * (-u ^ 4 + 2 * u ^ 3 - 6 * u ^ 2 + 2 * u - 1)) /
          ((1 + u) ^ 2 * (1 - 4 * u + u ^ 2) ^ 2) := by
      rw [hw_inv]; field_simp [h1, hquad]; ring

private lemma typeII_master_pde {w₀ β k ν : ℂ} {x t : ℝ}
    (hw₃ : w₀ ^ 3 = 1) (hdisp : ν ^ 2 - k ^ 2 + 3 * w₀ = 0)
    (h1 : 1 + β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ)) ≠ 0)
    (hslit : typeIIRatio w₀ (β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ))) ∈
      Complex.slitPlane) :
    deriv (deriv (fun s : ℝ ↦
        Complex.log (typeIIRatio w₀ (β * Complex.exp (ν * (s : ℂ) + k * (x : ℂ)))))) t -
      deriv (deriv (fun y : ℝ ↦
        Complex.log (typeIIRatio w₀ (β * Complex.exp (ν * (t : ℂ) + k * (y : ℂ)))))) x +
      bulloughDoddForce
        (Complex.log (typeIIRatio w₀ (β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ))))) = 0 := by
  have ht_fun : (fun s : ℝ ↦
      Complex.log (typeIIRatio w₀ (β * Complex.exp (ν * (s : ℂ) + k * (x : ℂ))))) =
      fun s : ℝ ↦ Complex.log (typeIIRatio w₀ ((β * Complex.exp (k * (x : ℂ))) *
        Complex.exp (ν * (s : ℂ)))) := by
    ext s; congr 2; rw [add_comm (ν * (s : ℂ)), Complex.exp_add, ← mul_assoc]
  have hx_fun : (fun y : ℝ ↦
      Complex.log (typeIIRatio w₀ (β * Complex.exp (ν * (t : ℂ) + k * (y : ℂ))))) =
      fun y : ℝ ↦ Complex.log (typeIIRatio w₀ ((β * Complex.exp (ν * (t : ℂ))) *
        Complex.exp (k * (y : ℂ)))) := by
    ext y; congr 2; rw [Complex.exp_add, ← mul_assoc]
  have h_ut : (β * Complex.exp (k * (x : ℂ))) * Complex.exp (ν * (t : ℂ)) =
      β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ)) := by
    rw [add_comm (ν * (t : ℂ)), Complex.exp_add, ← mul_assoc]
  have h_ux : (β * Complex.exp (ν * (t : ℂ))) * Complex.exp (k * (x : ℂ)) =
      β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ)) := by rw [Complex.exp_add, ← mul_assoc]
  rw [ht_fun, hx_fun, second_deriv_log_typeIIRatio_exp (by rwa [h_ut]) (by rwa [h_ut]),
    second_deriv_log_typeIIRatio_exp (by rwa [h_ux]) (by rwa [h_ux]),
    h_ut, h_ux, bulloughDoddForce_log_typeIIRatio hw₃ h1 hslit]
  set u := β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ))
  linear_combination
    ((6 * u * (-u ^ 4 + 2 * u ^ 3 - 6 * u ^ 2 + 2 * u - 1)) /
      ((1 + u) ^ 2 * (1 - 4 * u + u ^ 2) ^ 2)) * hdisp

private lemma typeII_static_ode_master {w₀ c k : ℂ} {x : ℝ}
    (hw₃ : w₀ ^ 3 = 1) (hk : k ^ 2 - 3 * w₀ = 0)
    (h1 : 1 + c * Complex.exp (k * (x : ℂ)) ≠ 0)
    (hslit : typeIIRatio w₀ (c * Complex.exp (k * (x : ℂ))) ∈ Complex.slitPlane) :
    deriv (deriv (fun y : ℝ ↦
        Complex.log (typeIIRatio w₀ (c * Complex.exp (k * (y : ℂ)))))) x -
      bulloughDoddForce (Complex.log (typeIIRatio w₀ (c * Complex.exp (k * (x : ℂ))))) = 0 := by
  have hdisp : (0 : ℂ) ^ 2 - k ^ 2 + 3 * w₀ = 0 := by linear_combination -hk
  have hpde := typeII_master_pde (t := 0) hw₃ hdisp (by simpa using h1) (by simpa using hslit)
  have hdt : deriv (deriv (fun s : ℝ ↦ Complex.log
      (typeIIRatio w₀ (c * Complex.exp ((0 : ℂ) * (s : ℂ) + k * (x : ℂ)))))) 0 = 0 := by
    have hc : (fun s : ℝ ↦ Complex.log
        (typeIIRatio w₀ (c * Complex.exp ((0 : ℂ) * (s : ℂ) + k * (x : ℂ))))) =
        fun _ : ℝ ↦ Complex.log (typeIIRatio w₀ (c * Complex.exp (k * (x : ℂ)))) := by
      ext s; simp
    rw [hc]; simp
  have h0 : ((0 : ℂ) * ((0 : ℝ) : ℂ) + k * (x : ℂ)) = k * (x : ℂ) := by simp
  have hx_eq : (fun y : ℝ ↦
      Complex.log (typeIIRatio w₀ (c * Complex.exp ((0 : ℂ) * ((0 : ℝ) : ℂ) + k * (y : ℂ))))) =
      fun y : ℝ ↦ Complex.log (typeIIRatio w₀ (c * Complex.exp (k * (y : ℂ)))) := by
    ext y; simp
  rw [hdt, hx_eq, h0] at hpde
  linear_combination -hpde

/-- Positive-branch Type-II one-soliton `\varphi_{II}^+` solves the Bullough–Dodd wave equation
whenever `\nu^2 = k^2 + 3\omega`, off the pole locus and logarithmic branch cut. -/
theorem phiComplexOnePlus_pde {β k ν : ℂ} {x t : ℝ}
    (hν : ν ^ 2 = k ^ 2 + 3 * sixthRootOmega)
    (h1 : 1 + β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ)) ≠ 0)
    (hslit : sixthRootOmega ^ (-2 : ℤ) *
      (1 - 6 * (β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ))) /
        (1 + β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ))) ^ 2) ∈ Complex.slitPlane) :
    deriv (deriv (phiComplexOnePlus β k ν x)) t -
      deriv (deriv (fun y ↦ phiComplexOnePlus β k ν y t)) x +
      bulloughDoddForce (phiComplexOnePlus β k ν x t) = 0 := by
  have hw : sixthRootOmega ^ (-2 : ℤ) = -sixthRootOmega := by
    rw [sixthRootOmega_zpow_neg_two_eq_rect, sixthRootOmega_eq_rect]; ring
  have hdisp : ν ^ 2 - k ^ 2 + 3 * sixthRootOmega ^ (-2 : ℤ) = 0 := by rw [hν, hw]; ring
  simpa [phiComplexOnePlus_def, typeIIRatio_apply] using
    typeII_master_pde sixthRootOmega_zpow_neg_two_pow_three hdisp h1 hslit

/-- Negative-branch Type-II one-soliton `\varphi_{II}^-` solves the Bullough–Dodd wave equation
whenever `\nu^2 = k^2 + 3\omega^{-1}`, off the pole locus and logarithmic branch cut. -/
theorem phiComplexOneMinus_pde {β k ν : ℂ} {x t : ℝ}
    (hν : ν ^ 2 = k ^ 2 + 3 * sixthRootOmega ^ (-1 : ℤ))
    (h1 : 1 + β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ)) ≠ 0)
    (hslit : sixthRootOmega ^ (2 : ℤ) *
      (1 - 6 * (β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ))) /
        (1 + β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ))) ^ 2) ∈ Complex.slitPlane) :
    deriv (deriv (phiComplexOneMinus β k ν x)) t -
      deriv (deriv (fun y ↦ phiComplexOneMinus β k ν y t)) x +
      bulloughDoddForce (phiComplexOneMinus β k ν x t) = 0 := by
  have hw : sixthRootOmega ^ (-1 : ℤ) = -sixthRootOmega ^ (2 : ℤ) := by
    rw [zpow_neg_one, show sixthRootOmega ^ (2 : ℤ) = sixthRootOmega ^ 2 by rfl]
    apply inv_eq_of_mul_eq_one_right
    calc
      sixthRootOmega * -(sixthRootOmega ^ 2) = -(sixthRootOmega ^ 3) := by ring
      _ = 1 := by rw [sixthRootOmega_pow_three]; ring
  have hdisp : ν ^ 2 - k ^ 2 + 3 * sixthRootOmega ^ (2 : ℤ) = 0 := by rw [hν, hw]; ring
  simpa [phiComplexOneMinus_def, typeIIRatio_apply] using
    typeII_master_pde sixthRootOmega_zpow_two_pow_three hdisp h1 hslit

private lemma cos_sub_two_div_cos_add_one {z : ℂ} (hcos : Complex.cos z + 1 ≠ 0) :
    (Complex.cos z - 2) / (Complex.cos z + 1) =
      1 - 6 * Complex.exp (Complex.I * z) / (1 + Complex.exp (Complex.I * z)) ^ 2 ∧
    1 + Complex.exp (Complex.I * z) ≠ 0 := by
  set E := Complex.exp (Complex.I * z)
  have hexp_ne : E ≠ 0 := Complex.exp_ne_zero _
  have hcos_eq : Complex.cos z = (E + E⁻¹) / 2 := by
    simp only [E]
    rw [Complex.cos, mul_comm Complex.I z, show -z * Complex.I = -(z * Complex.I) by ring,
      Complex.exp_neg]
  have h1 : 1 + E ≠ 0 := by
    intro h0; apply hcos; rw [hcos_eq]
    have he : E = -1 := by linear_combination h0
    rw [he]; norm_num
  have hnum : (E + E⁻¹) / 2 - 2 = (E ^ 2 - 4 * E + 1) / (2 * E) := by
    field_simp [hexp_ne]; ring
  have hden : (E + E⁻¹) / 2 + 1 = (1 + E) ^ 2 / (2 * E) := by
    field_simp [hexp_ne]; ring
  refine ⟨?_, h1⟩
  rw [hcos_eq, hnum, hden]; field_simp [hexp_ne, h1]; ring

private lemma mul_I_halfSixthRootOmegaPlus :
    Complex.I * halfSixthRootOmegaPlus = sixthRootOmega ^ (2 : ℤ) := by
  rw [← Complex.exp_pi_div_two_mul_I, halfSixthRootOmegaPlus_def, sixthRootOmega_def,
    ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma neg_mul_I_halfSixthRootOmegaMinus :
    -Complex.I * halfSixthRootOmegaMinus = sixthRootOmega ^ (-2 : ℤ) := by
  have hI : -Complex.I * halfSixthRootOmegaMinus =
      Complex.exp (-(Real.pi / 2 * Complex.I)) * halfSixthRootOmegaMinus := by
    rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  rw [hI, halfSixthRootOmegaMinus_def, sixthRootOmega_def, ← Complex.exp_int_mul,
    ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Exact identification of `\varphi_{II}^+` at the static wave number `k_s = \sqrt{3}\omega^2`
(`\nu = 0`) with `\phi_{II}^+(x, u)` for `\beta = e^{iu}`. -/
theorem phiComplexOnePlus_eq_staticPlus {x t : ℝ} {u : ℂ}
    (hcos : Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaPlus + u) + 1 ≠ 0) :
    phiComplexOnePlus (Complex.exp (Complex.I * u))
        ((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ)) 0 x t =
      phiComplexOneStaticPlus x u := by
  rw [phiComplexOnePlus_apply, phiComplexOneStaticPlus_apply, zero_mul, zero_add]
  congr 2
  rw [(cos_sub_two_div_cos_add_one hcos).1, ← Complex.exp_add]
  have hexp : Complex.I * u + (√3 : ℂ) * sixthRootOmega ^ (2 : ℤ) * (x : ℂ) =
      Complex.I * (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaPlus + u) := by
    rw [← mul_I_halfSixthRootOmegaPlus]; push_cast; ring
  rw [hexp]

/-- Exact identification of `\varphi_{II}^-` at the static wave number `k_s = \sqrt{3}\omega^{-2}`
(`\nu = 0`) with `\phi_{II}^-(x, u)` for `\beta = e^{iu}`. -/
theorem phiComplexOneMinus_eq_staticMinus {x t : ℝ} {u : ℂ}
    (hcos : Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaMinus - u) + 1 ≠ 0) :
    phiComplexOneMinus (Complex.exp (Complex.I * u))
        ((√3 : ℂ) * sixthRootOmega ^ (-2 : ℤ)) 0 x t =
      phiComplexOneStaticMinus x u := by
  rw [phiComplexOneMinus_apply, phiComplexOneStaticMinus_apply, zero_mul, zero_add]
  congr 2
  have hcos_neg : Complex.cos (-(((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaMinus - u)) + 1 ≠ 0 := by
    rwa [Complex.cos_neg]
  rw [← Complex.cos_neg (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaMinus - u),
    (cos_sub_two_div_cos_add_one hcos_neg).1, ← Complex.exp_add]
  have hexp : Complex.I * u + (√3 : ℂ) * sixthRootOmega ^ (-2 : ℤ) * (x : ℂ) =
      Complex.I * -(((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaMinus - u) := by
    rw [← neg_mul_I_halfSixthRootOmegaMinus]; push_cast; ring
  rw [hexp]

private lemma tendsto_typeIIRatio_log {w₀ β ks : ℂ} {x t : ℝ}
    (h1 : 1 + β * Complex.exp (ks * (x : ℂ)) ≠ 0)
    (hslit : typeIIRatio w₀ (β * Complex.exp (ks * (x : ℂ))) ∈ Complex.slitPlane) :
    Tendsto (fun p : ℂ × ℂ ↦
        Complex.log (typeIIRatio w₀ (β * Complex.exp (p.2 * (t : ℂ) + p.1 * (x : ℂ)))))
      (𝓝 (ks, (0 : ℂ)))
      (𝓝 (Complex.log (typeIIRatio w₀ (β * Complex.exp (ks * (x : ℂ)))))) := by
  have hinner : ContinuousAt
      (fun p : ℂ × ℂ ↦ typeIIRatio w₀ (β * Complex.exp (p.2 * (t : ℂ) + p.1 * (x : ℂ))))
      (ks, (0 : ℂ)) := by
    simp only [typeIIRatio_apply]
    have hd : (1 + β * Complex.exp ((0 : ℂ) * (t : ℂ) + ks * (x : ℂ))) ^ 2 ≠ 0 := by
      simpa using pow_ne_zero 2 h1
    fun_prop (disch := exact hd)
  have hpt : typeIIRatio w₀ (β * Complex.exp ((0 : ℂ) * (t : ℂ) + ks * (x : ℂ))) =
      typeIIRatio w₀ (β * Complex.exp (ks * (x : ℂ))) := by simp
  have hc := ((Complex.hasDerivAt_log (hpt.symm ▸ hslit)).continuousAt.comp hinner).tendsto
  simpa only [Function.comp_def, hpt] using hc

/-- Continuous static limit `\varphi_{II}^+(x, t) \to \phi_{II}^+(x, u)` as
`(k, \nu) \to (\sqrt{3}\omega^2, 0)` off the branch cut. -/
theorem tendsto_phiComplexOnePlus_staticPlus {x t : ℝ} {u : ℂ}
    (hcos : Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaPlus + u) + 1 ≠ 0)
    (hslit : sixthRootOmega ^ (-2 : ℤ) *
      ((Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaPlus + u) - 2) /
        (Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaPlus + u) + 1)) ∈
      Complex.slitPlane) :
    Tendsto (fun p : ℂ × ℂ ↦ phiComplexOnePlus (Complex.exp (Complex.I * u)) p.1 p.2 x t)
      (𝓝 ((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ), (0 : ℂ)))
      (𝓝 (phiComplexOneStaticPlus x u)) := by
  rw [← phiComplexOnePlus_eq_staticPlus (t := 0) hcos]
  have hexp : Complex.exp (Complex.I * u) *
      Complex.exp ((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ) * (x : ℂ)) =
      Complex.exp (Complex.I * (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaPlus + u)) := by
    rw [← Complex.exp_add, ← mul_I_halfSixthRootOmegaPlus]; congr 1; push_cast; ring
  have h1 : 1 + Complex.exp (Complex.I * u) *
      Complex.exp ((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ) * (x : ℂ)) ≠ 0 := by
    rw [hexp]; exact (cos_sub_two_div_cos_add_one hcos).2
  have hslit' : typeIIRatio (sixthRootOmega ^ (-2 : ℤ))
      (Complex.exp (Complex.I * u) *
        Complex.exp ((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ) * (x : ℂ))) ∈ Complex.slitPlane := by
    simp only [typeIIRatio_apply, hexp, ← (cos_sub_two_div_cos_add_one hcos).1]
    exact hslit
  simpa [phiComplexOnePlus_apply, typeIIRatio_apply] using tendsto_typeIIRatio_log h1 hslit'

/-- Continuous static limit `\varphi_{II}^-(x, t) \to \phi_{II}^-(x, u)` as
`(k, \nu) \to (\sqrt{3}\omega^{-2}, 0)` off the branch cut. -/
theorem tendsto_phiComplexOneMinus_staticMinus {x t : ℝ} {u : ℂ}
    (hcos : Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaMinus - u) + 1 ≠ 0)
    (hslit : sixthRootOmega ^ (2 : ℤ) *
      ((Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaMinus - u) - 2) /
        (Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaMinus - u) + 1)) ∈
      Complex.slitPlane) :
    Tendsto (fun p : ℂ × ℂ ↦ phiComplexOneMinus (Complex.exp (Complex.I * u)) p.1 p.2 x t)
      (𝓝 ((√3 : ℂ) * sixthRootOmega ^ (-2 : ℤ), (0 : ℂ)))
      (𝓝 (phiComplexOneStaticMinus x u)) := by
  rw [← phiComplexOneMinus_eq_staticMinus (t := 0) hcos]
  have hcos_neg : Complex.cos (-(((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaMinus - u)) + 1 ≠ 0 := by
    rwa [Complex.cos_neg]
  have hexp : Complex.exp (Complex.I * u) *
      Complex.exp ((√3 : ℂ) * sixthRootOmega ^ (-2 : ℤ) * (x : ℂ)) =
      Complex.exp (Complex.I * -(((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaMinus - u)) := by
    rw [← Complex.exp_add, ← neg_mul_I_halfSixthRootOmegaMinus]; congr 1; push_cast; ring
  have h1 : 1 + Complex.exp (Complex.I * u) *
      Complex.exp ((√3 : ℂ) * sixthRootOmega ^ (-2 : ℤ) * (x : ℂ)) ≠ 0 := by
    rw [hexp]; exact (cos_sub_two_div_cos_add_one hcos_neg).2
  have hslit' : typeIIRatio (sixthRootOmega ^ (2 : ℤ))
      (Complex.exp (Complex.I * u) *
        Complex.exp ((√3 : ℂ) * sixthRootOmega ^ (-2 : ℤ) * (x : ℂ))) ∈ Complex.slitPlane := by
    simp only [typeIIRatio_apply, hexp, ← (cos_sub_two_div_cos_add_one hcos_neg).1,
      Complex.cos_neg]
    exact hslit
  simpa [phiComplexOneMinus_apply, typeIIRatio_apply] using tendsto_typeIIRatio_log h1 hslit'

/-- Exact rewrite of `\phi_2^+(x, a, b)` as `\varphi_{II}^+` at `k_s = \sqrt{3}\omega^2`,
`\nu = 0` for `\beta_0 \neq 0`. -/
theorem phiComplexTwoModuliPlus_eq_phiComplexOnePlus {β₀ β₁ : ℂ} (hβ₀ : β₀ ≠ 0)
    (x : ℝ) (ab : Fin 2 → ℝ) :
    phiComplexTwoModuliPlus β₀ β₁ x ab =
      phiComplexOnePlus ((β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ)))
        ((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ)) 0 x 0 := by
  rw [phiComplexTwoModuliPlus_apply, phiComplexOnePlus_apply, zero_mul, zero_add,
    typeIIBetaRatio_eq hβ₀]
  have hexp : (β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ)) *
      Complex.exp ((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ) * (x : ℂ)) =
      (β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
        ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ)) := by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hexp]

/-- Exact rewrite of `\phi_2^-(x, a, b)` as `\varphi_{II}^-` at `k_s = \sqrt{3}\omega^{-2}`,
`\nu = 0` for `\beta_0 \neq 0`. -/
theorem phiComplexTwoModuliMinus_eq_phiComplexOneMinus {β₀ β₁ : ℂ} (hβ₀ : β₀ ≠ 0)
    (x : ℝ) (ab : Fin 2 → ℝ) :
    phiComplexTwoModuliMinus β₀ β₁ x ab =
      phiComplexOneMinus ((β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ)))
        ((√3 : ℂ) * sixthRootOmega ^ (-2 : ℤ)) 0 x 0 := by
  rw [phiComplexTwoModuliMinus_apply, phiComplexOneMinus_apply, zero_mul, zero_add,
    typeIIBetaRatio_eq hβ₀]
  have hexp : (β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ)) *
      Complex.exp ((√3 : ℂ) * sixthRootOmega ^ (-2 : ℤ) * (x : ℂ)) =
      (β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
        ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (-2 : ℤ)) := by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hexp]

private lemma static_disp_plus :
    ((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ)) ^ 2 - 3 * sixthRootOmega ^ (-2 : ℤ) = 0 := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by positivity)
  have h4 : (sixthRootOmega ^ (2 : ℤ)) ^ 2 = sixthRootOmega ^ (-2 : ℤ) := by
    rw [sixthRootOmega_zpow_two_eq_rect, sixthRootOmega_zpow_neg_two_eq_rect]
    push_cast; ring_nf; rw [Complex.I_sq, h3]; ring
  rw [mul_pow, h3, h4, sub_self]

private lemma static_disp_minus :
    ((√3 : ℂ) * sixthRootOmega ^ (-2 : ℤ)) ^ 2 - 3 * sixthRootOmega ^ (2 : ℤ) = 0 := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by positivity)
  have h4 : (sixthRootOmega ^ (-2 : ℤ)) ^ 2 = sixthRootOmega ^ (2 : ℤ) := by
    rw [sixthRootOmega_zpow_two_eq_rect, sixthRootOmega_zpow_neg_two_eq_rect]
    push_cast; ring_nf; rw [Complex.I_sq, h3]; ring
  rw [mul_pow, h3, h4, sub_self]

/-- Static Bullough–Dodd ODE `\phi''(x) - V_{\mathrm{BD}}'(\phi(x)) = 0` for `\phi_{II}^+(x, u)`
off the pole locus and branch cut. -/
theorem phiComplexOneStaticPlus_ode {x : ℝ} {u : ℂ}
    (hcos : Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaPlus + u) + 1 ≠ 0)
    (hslit : sixthRootOmega ^ (-2 : ℤ) *
      ((Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaPlus + u) - 2) /
        (Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaPlus + u) + 1)) ∈
      Complex.slitPlane) :
    deriv (deriv (fun y ↦ phiComplexOneStaticPlus y u)) x -
      bulloughDoddForce (phiComplexOneStaticPlus x u) = 0 := by
  have hcont : Continuous (fun y : ℝ ↦
      Complex.cos (((√3 * y : ℝ) : ℂ) * halfSixthRootOmegaPlus + u) + 1) := by fun_prop
  have hev : (fun y : ℝ ↦ phiComplexOneStaticPlus y u) =ᶠ[𝓝 x] fun y : ℝ ↦
      Complex.log (typeIIRatio (sixthRootOmega ^ (-2 : ℤ))
        (Complex.exp (Complex.I * u) *
          Complex.exp (((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ)) * (y : ℂ)))) := by
    filter_upwards [hcont.continuousAt.eventually_ne hcos] with y hy
    simpa [phiComplexOnePlus_apply, typeIIRatio_apply] using
      (phiComplexOnePlus_eq_staticPlus (t := 0) hy).symm
  have hx_val : phiComplexOneStaticPlus x u =
      Complex.log (typeIIRatio (sixthRootOmega ^ (-2 : ℤ))
        (Complex.exp (Complex.I * u) *
          Complex.exp (((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ)) * (x : ℂ)))) := hev.self_of_nhds
  rw [(hev.deriv).deriv_eq, hx_val]
  have hexp : Complex.exp (Complex.I * u) *
      Complex.exp (((√3 : ℂ) * sixthRootOmega ^ (2 : ℤ)) * (x : ℂ)) =
      Complex.exp (Complex.I * (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaPlus + u)) := by
    rw [← Complex.exp_add, ← mul_I_halfSixthRootOmegaPlus]; congr 1; push_cast; ring
  refine typeII_static_ode_master sixthRootOmega_zpow_neg_two_pow_three static_disp_plus ?_ ?_
  · rw [hexp]; exact (cos_sub_two_div_cos_add_one hcos).2
  · simp only [typeIIRatio_apply, hexp, ← (cos_sub_two_div_cos_add_one hcos).1]; exact hslit

/-- Static Bullough–Dodd ODE `\phi''(x) - V_{\mathrm{BD}}'(\phi(x)) = 0` for `\phi_{II}^-(x, u)`
off the pole locus and branch cut. -/
theorem phiComplexOneStaticMinus_ode {x : ℝ} {u : ℂ}
    (hcos : Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaMinus - u) + 1 ≠ 0)
    (hslit : sixthRootOmega ^ (2 : ℤ) *
      ((Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaMinus - u) - 2) /
        (Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaMinus - u) + 1)) ∈
      Complex.slitPlane) :
    deriv (deriv (fun y ↦ phiComplexOneStaticMinus y u)) x -
      bulloughDoddForce (phiComplexOneStaticMinus x u) = 0 := by
  have hcont : Continuous (fun y : ℝ ↦
      Complex.cos (((√3 * y : ℝ) : ℂ) * halfSixthRootOmegaMinus - u) + 1) := by fun_prop
  have hev : (fun y : ℝ ↦ phiComplexOneStaticMinus y u) =ᶠ[𝓝 x] fun y : ℝ ↦
      Complex.log (typeIIRatio (sixthRootOmega ^ (2 : ℤ))
        (Complex.exp (Complex.I * u) *
          Complex.exp (((√3 : ℂ) * sixthRootOmega ^ (-2 : ℤ)) * (y : ℂ)))) := by
    filter_upwards [hcont.continuousAt.eventually_ne hcos] with y hy
    simpa [phiComplexOneMinus_apply, typeIIRatio_apply] using
      (phiComplexOneMinus_eq_staticMinus (t := 0) hy).symm
  have hx_val : phiComplexOneStaticMinus x u =
      Complex.log (typeIIRatio (sixthRootOmega ^ (2 : ℤ))
        (Complex.exp (Complex.I * u) *
          Complex.exp (((√3 : ℂ) * sixthRootOmega ^ (-2 : ℤ)) * (x : ℂ)))) := hev.self_of_nhds
  rw [(hev.deriv).deriv_eq, hx_val]
  have hcos_neg : Complex.cos (-(((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaMinus - u)) + 1 ≠ 0 := by
    rwa [Complex.cos_neg]
  have hexp : Complex.exp (Complex.I * u) *
      Complex.exp (((√3 : ℂ) * sixthRootOmega ^ (-2 : ℤ)) * (x : ℂ)) =
      Complex.exp (Complex.I * -(((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaMinus - u)) := by
    rw [← Complex.exp_add, ← neg_mul_I_halfSixthRootOmegaMinus]; congr 1; push_cast; ring
  refine typeII_static_ode_master sixthRootOmega_zpow_two_pow_three static_disp_minus ?_ ?_
  · rw [hexp]; exact (cos_sub_two_div_cos_add_one hcos_neg).2
  · simp only [typeIIRatio_apply, hexp, ← (cos_sub_two_div_cos_add_one hcos_neg).1,
      Complex.cos_neg]
    exact hslit

/-- Static Bullough–Dodd ODE for the two-coordinate profile `\phi_2^+(x, a, b)` off the pole locus
and branch cut. -/
theorem phiComplexTwoModuliPlus_ode {β₀ β₁ : ℂ} {x : ℝ} {ab : Fin 2 → ℝ} (hβ₀ : β₀ ≠ 0)
    (hden : β₀ + β₁ * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
      ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ)) ≠ 0)
    (hslit : sixthRootOmega ^ (-2 : ℤ) *
      (1 - 6 * β₀ * β₁ *
        Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
          ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ)) /
        (β₀ + β₁ * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
          ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ))) ^ 2) ∈ Complex.slitPlane) :
    deriv (deriv (fun y ↦ phiComplexTwoModuliPlus β₀ β₁ y ab)) x -
      bulloughDoddForce (phiComplexTwoModuliPlus β₀ β₁ x ab) = 0 := by
  let c := (β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ))
  let k := (√3 : ℂ) * sixthRootOmega ^ (2 : ℤ)
  have hfn : (fun y : ℝ ↦ phiComplexTwoModuliPlus β₀ β₁ y ab) =
      fun y : ℝ ↦ Complex.log
        (typeIIRatio (sixthRootOmega ^ (-2 : ℤ)) (c * Complex.exp (k * (y : ℂ)))) := by
    ext y
    simpa [phiComplexOnePlus_apply, typeIIRatio_apply, c, k] using
      phiComplexTwoModuliPlus_eq_phiComplexOnePlus hβ₀ y ab
  have hexp : c * Complex.exp (k * (x : ℂ)) =
      (β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
        ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ)) := by
    simp only [c, k]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hx : phiComplexTwoModuliPlus β₀ β₁ x ab =
      Complex.log (typeIIRatio (sixthRootOmega ^ (-2 : ℤ)) (c * Complex.exp (k * (x : ℂ)))) :=
    congrFun hfn x
  rw [hfn, hx]
  refine typeII_static_ode_master sixthRootOmega_zpow_neg_two_pow_three static_disp_plus ?_ ?_
  · rw [hexp]; exact (typeIIBetaDen_ne_iff hβ₀).mp hden
  · simp only [typeIIRatio_apply, hexp, ← typeIIBetaRatio_eq hβ₀]; exact hslit

/-- Static Bullough–Dodd ODE for the two-coordinate profile `\phi_2^-(x, a, b)` off the pole locus
and branch cut. -/
theorem phiComplexTwoModuliMinus_ode {β₀ β₁ : ℂ} {x : ℝ} {ab : Fin 2 → ℝ} (hβ₀ : β₀ ≠ 0)
    (hden : β₀ + β₁ * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
      ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (-2 : ℤ)) ≠ 0)
    (hslit : sixthRootOmega ^ (2 : ℤ) *
      (1 - 6 * β₀ * β₁ *
        Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
          ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (-2 : ℤ)) /
        (β₀ + β₁ * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
          ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (-2 : ℤ))) ^ 2) ∈ Complex.slitPlane) :
    deriv (deriv (fun y ↦ phiComplexTwoModuliMinus β₀ β₁ y ab)) x -
      bulloughDoddForce (phiComplexTwoModuliMinus β₀ β₁ x ab) = 0 := by
  let c := (β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ))
  let k := (√3 : ℂ) * sixthRootOmega ^ (-2 : ℤ)
  have hfn : (fun y : ℝ ↦ phiComplexTwoModuliMinus β₀ β₁ y ab) =
      fun y : ℝ ↦ Complex.log
        (typeIIRatio (sixthRootOmega ^ (2 : ℤ)) (c * Complex.exp (k * (y : ℂ)))) := by
    ext y
    simpa [phiComplexOneMinus_apply, typeIIRatio_apply, c, k] using
      phiComplexTwoModuliMinus_eq_phiComplexOneMinus hβ₀ y ab
  have hexp : c * Complex.exp (k * (x : ℂ)) =
      (β₁ / β₀) * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
        ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (-2 : ℤ)) := by
    simp only [c, k]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hx : phiComplexTwoModuliMinus β₀ β₁ x ab =
      Complex.log (typeIIRatio (sixthRootOmega ^ (2 : ℤ)) (c * Complex.exp (k * (x : ℂ)))) :=
    congrFun hfn x
  rw [hfn, hx]
  refine typeII_static_ode_master sixthRootOmega_zpow_two_pow_three static_disp_minus ?_ ?_
  · rw [hexp]; exact (typeIIBetaDen_ne_iff hβ₀).mp hden
  · simp only [typeIIRatio_apply, hexp, ← typeIIBetaRatio_eq hβ₀]; exact hslit

/-- Pointwise Bogomolny first-integral identity `\frac{1}{2}(\phi')^2 - (e^\phi +
\frac{1}{2}e^{-2\phi} - \frac{3}{2}w_0) = 0` for `\phi(y) = \ln(\mathrm{typeIIRatio}(w_0,
c e^{\sqrt{3}w_0^{-1} y}))` when `w_0^3 = 1`. -/
theorem typeIIRatio_bogomolny_eq_zero {w₀ c : ℂ} {x : ℝ} (hw₃ : w₀ ^ 3 = 1)
    (h1 : 1 + c * Complex.exp ((√3 : ℂ) * w₀⁻¹ * (x : ℂ)) ≠ 0)
    (hslit : typeIIRatio w₀ (c * Complex.exp ((√3 : ℂ) * w₀⁻¹ * (x : ℂ))) ∈
      Complex.slitPlane) :
    let φ : ℝ → ℂ := fun y ↦
      Complex.log (typeIIRatio w₀ (c * Complex.exp ((√3 : ℂ) * w₀⁻¹ * (y : ℂ))))
    (1 / 2 : ℂ) * (deriv φ x) ^ 2 -
      (Complex.exp (φ x) + (1 / 2 : ℂ) * Complex.exp (-2 * φ x) - (3 / 2 : ℂ) * w₀) = 0 := by
  intro φ
  set u := c * Complex.exp ((√3 : ℂ) * w₀⁻¹ * (x : ℂ))
  have hR_ne : typeIIRatio w₀ u ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hw₀ : w₀ ≠ 0 := fun h0 ↦ hR_ne (by simp [h0])
  have hquad : 1 - 4 * u + u ^ 2 ≠ 0 := fun hq ↦
    hR_ne (by rw [typeIIRatio_eq_div w₀ u h1, hq, mul_zero, zero_div])
  have hw_inv : w₀⁻¹ ^ 2 = w₀ := by field_simp [hw₀]; exact hw₃.symm
  have hsq3 : ((√3 : ℂ) * w₀⁻¹) ^ 2 = 3 * w₀ := by
    have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by positivity)
    rw [mul_pow, h3, hw_inv]
  have hd_sq : (deriv φ x) ^ 2 =
      3 * w₀ * 36 * u ^ 2 * (u - 1) ^ 2 / ((1 + u) ^ 2 * (1 - 4 * u + u ^ 2) ^ 2) := by
    have hd := (hasDerivAt_log_typeIIRatio_exp h1 hslit).deriv
    rw [hd, div_pow, mul_pow (1 + u), show (((√3 : ℂ) * w₀⁻¹ * 6 * u * (u - 1)) ^ 2) =
      ((√3 : ℂ) * w₀⁻¹) ^ 2 * 36 * u ^ 2 * (u - 1) ^ 2 by ring, hsq3]
  have hexp1 : Complex.exp (φ x) = w₀ * (1 - 4 * u + u ^ 2) / (1 + u) ^ 2 := by
    simp only [φ]; rw [Complex.exp_log hR_ne, typeIIRatio_eq_div w₀ u h1]
  have hexp2 : Complex.exp (-2 * φ x) = w₀ * (1 + u) ^ 4 / (1 - 4 * u + u ^ 2) ^ 2 := by
    simp only [φ]
    have h2 : (-2 : ℂ) * Complex.log (typeIIRatio w₀ u) =
        -((2 : ℕ) * Complex.log (typeIIRatio w₀ u)) := by push_cast; ring
    rw [h2, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_log hR_ne, ← inv_pow,
      typeIIRatio_eq_div w₀ u h1]
    field_simp [hw₀, h1, hquad]; exact hw₃.symm
  rw [hd_sq, hexp1, hexp2]
  set A := 1 + u; set B := 1 - 4 * u + u ^ 2
  have heq : (1 / 2 : ℂ) * (3 * w₀ * 36 * u ^ 2 * (u - 1) ^ 2 / (A ^ 2 * B ^ 2)) -
      (w₀ * B / A ^ 2 + (1 / 2 : ℂ) * (w₀ * A ^ 4 / B ^ 2) - (3 / 2 : ℂ) * w₀) =
      w₀ * (54 * u ^ 2 * (u - 1) ^ 2 - B ^ 3 - (1 / 2 : ℂ) * A ^ 6 +
        (3 / 2 : ℂ) * A ^ 2 * B ^ 2) / (A ^ 2 * B ^ 2) := by field_simp [h1, hquad]; ring
  have hnum0 : 54 * u ^ 2 * (u - 1) ^ 2 - B ^ 3 - (1 / 2 : ℂ) * A ^ 6 +
      (3 / 2 : ℂ) * A ^ 2 * B ^ 2 = 0 := by dsimp only [A, B]; ring
  rw [heq, hnum0, mul_zero, zero_div]

/-- Spatial decay `c e^{\alpha x} \to 0` as `x \to +\infty` when `\mathrm{Re}\,\alpha =
-\sqrt{3}/2`. -/
theorem tendsto_const_mul_cexp_atTop {c α : ℂ} (hre : α.re = -(√3 / 2)) :
    Tendsto (fun x : ℝ ↦ c * Complex.exp (α * (x : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hneg : -(√3 / 2) < (0 : ℝ) := by linarith [show (0 : ℝ) < √3 / 2 by positivity]
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(√3 / 2) * x)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq] using
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hneg tendsto_id)
  have hn : ∀ x : ℝ, ‖c * Complex.exp (α * (x : ℂ))‖ = ‖c‖ * Real.exp (-(√3 / 2) * x) :=
    fun x ↦ by
      rw [norm_mul, Complex.norm_exp]; congr 2
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hre]
  rw [← mul_zero ‖c‖]; exact (hexp.const_mul ‖c‖).congr (fun x ↦ (hn x).symm)

/-- Almost-everywhere avoidance of the negative real branch cut for `\mathrm{typeIIRatio}(w_0,
c e^{\alpha x})` when `\mathrm{Im}\,w_0 \neq 0` and `\mathrm{Re}\,\alpha = -\sqrt{3}/2`. -/
theorem ae_slitPlane_typeIIRatio {w₀ c α : ℂ} (hw_im : w₀.im ≠ 0)
    (hre : α.re = -(√3 / 2)) (h1 : ∀ x : ℝ, c * Complex.exp (α * (x : ℂ)) + 1 ≠ 0) :
    ∀ᵐ x : ℝ ∂volume, typeIIRatio w₀ (c * Complex.exp (α * (x : ℂ))) ∈ Complex.slitPlane := by
  let Φ : ℂ → ℂ := fun z ↦ typeIIRatio w₀ (c * Complex.exp (α * z))
  let g : ℝ → ℝ := fun x ↦ (Φ (x : ℂ)).im
  have hg_anal : AnalyticOnNhd ℝ g Set.univ := fun x _ ↦ by
    have hd : (1 + c * Complex.exp (α * (x : ℂ))) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (by rw [add_comm]; exact h1 x)
    have hΦ : AnalyticAt ℂ Φ (x : ℂ) := by
      simp only [Φ, typeIIRatio_apply]; fun_prop (disch := exact hd)
    exact (Complex.imCLM.analyticAt _).comp
      ((hΦ.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt x))
  have hg_top : Tendsto g atTop (𝓝 w₀.im) := by
    have hR_cont : ContinuousAt (typeIIRatio w₀) 0 := by
      rw [show typeIIRatio w₀ = fun z ↦ w₀ * (1 - 6 * z / (1 + z) ^ 2) from
        funext (typeIIRatio_apply w₀)]
      fun_prop (disch := norm_num)
    have hR0 : typeIIRatio w₀ 0 = w₀ := by simp
    have hΦ_top : Tendsto (fun x : ℝ ↦ Φ (x : ℂ)) atTop (𝓝 w₀) := by
      simpa only [Function.comp_def, Φ, hR0] using
        hR_cont.tendsto.comp (tendsto_const_mul_cexp_atTop hre)
    simpa only [Function.comp_def, g] using Complex.continuous_im.continuousAt.tendsto.comp hΦ_top
  obtain ⟨x₀, hx₀⟩ := (hg_top.eventually_ne hw_im).exists
  have hnull : volume {x ∈ (Set.univ : Set ℝ) | g x = 0} = 0 :=
    (hg_anal.countable_setOf_eq_zero isPreconnected_univ ⟨x₀, trivial, hx₀⟩).measure_zero volume
  rw [ae_iff]; apply measure_mono_null _ hnull
  intro x hx; refine ⟨trivial, ?_⟩; by_contra hne
  exact hx (Complex.mem_slitPlane_iff.mpr (Or.inr hne))

end Papers.arxiv_2208_03199
