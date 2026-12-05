module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, and Melike Erol-Kantarci,
"On the Impacts of Phase Shifting Design and Eavesdropping Uncertainty on Secrecy Metrics of
RIS-aided Systems", arXiv:2202.05979 (v1), https://arxiv.org/abs/2202.05979. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.MeijerG.MellinConvolution
public import Papers.arxiv_2202_05979.CoherentPhase

/-!
# Coherent SOP Lower Bound and Non-Zero Secrecy Capacity Probability

This module formalizes the closed-form lower bound of the secrecy outage probability
$\mathcal{P}_{\mathrm{out}}^{C,L}$ (Section III.A, Proposition 3, Eq. 13 and Appendix B,
Eqs. 22–24) and the probability of non-zero secrecy capacity $\mathcal{P}_{\mathrm{nz}}^C$
(Section III.A, Proposition 3, Eq. 14 and Appendix B, Eq. 25) under imperfect coherent phase
shifting from Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, and Melike
Erol-Kantarci, *"On the Impacts of Phase Shifting Design and Eavesdropping Uncertainty on Secrecy
Metrics of RIS-aided Systems"*, `arXiv:2202.05979v1`. All results in this module are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_05979.coherentIntegralI`,
  `Papers.arxiv_2202_05979.coherentIntegralI_eq_meijerG`,
  `Papers.arxiv_2202_05979.sopLowerCoherentDecomp`, `Papers.arxiv_2202_05979.sopLowerCoherent`,
  `Papers.arxiv_2202_05979.prop_sopLowerCoherentDecomp_eq_sopLowerCoherent`,
  `Papers.arxiv_2202_05979.prop_sopLowerCoherent_eq_sopLowerIntegral`,
  `Papers.arxiv_2202_05979.sopCoherentSeries_zero_eq_sopLowerCoherent`:
  Appendix B integral decomposition $I_1, I_2$, closed-form coherent SOP lower bound
  $\mathcal{P}_{\mathrm{out}}^{C,L}$, direct derivation from `sopLowerIntegral`, and zero-shift
  specialization $W = 0$ of the series expression.
* `Papers.arxiv_2202_05979.sopLowerCoherentPaper`,
  `Papers.arxiv_2202_05979.one_sub_sopLowerCoherentPaper_eq_div`,
  `Papers.arxiv_2202_05979.sopLowerCoherentPaper_ne_sopLowerCoherent`,
  `Papers.arxiv_2202_05979.sectionIV_sopLowerCoherentPaper_ne_sopLowerCoherent`:
  Discrepancy between the uncancelled outer prefactor in Eq. (13) and the evaluated Appendix B
  expression `sopLowerCoherent`.
* `Papers.arxiv_2202_05979.pnzCoherent`,
  `Papers.arxiv_2202_05979.sopLowerCoherent_one_eq_one_sub_pnzCoherent`,
  `Papers.arxiv_2202_05979.sopLowerCoherent_one_add_pnzCoherent`,
  `Papers.arxiv_2202_05979.prop_pnzCoherent_eq_one_sub_sopLowerCoherentDecomp`,
  `Papers.arxiv_2202_05979.prop_pnzCoherent_eq_pnzIntegral`,
  `Papers.arxiv_2202_05979.pnzCoherent_pos`, `Papers.arxiv_2202_05979.sopLowerCoherent_lt_one`,
  `Papers.arxiv_2202_05979.sectionIVChannel_coherentSecrecy_instantiation`:
  Probability of non-zero secrecy capacity $\mathcal{P}_{\mathrm{nz}}^C$ under imperfect coherent
  phase shifting, direct derivation from `pnzIntegral`, complementarity at $R_s = 1$, strict
  positivity and upper bounds, and joint instantiation on `sectionIVChannel`.

## Source correspondence

* Section III.A, Proposition 3, Eq. (13) and Appendix B, Eqs. (22)–(24):
  `coherentIntegralI`, `coherentIntegralI_eq_meijerG`, `sopLowerCoherentDecomp`,
  `sopLowerCoherent`, `prop_sopLowerCoherentDecomp_eq_sopLowerCoherent`,
  `prop_sopLowerCoherent_eq_sopLowerIntegral`, `sopCoherentSeries_zero_eq_sopLowerCoherent`,
  `sopLowerCoherentPaper`, `one_sub_sopLowerCoherentPaper_eq_div`,
  `sopLowerCoherentPaper_ne_sopLowerCoherent`,
  `sectionIV_sopLowerCoherentPaper_ne_sopLowerCoherent`.
* Section III.A, Proposition 3, Eq. (14) and Appendix B, Eq. (25):
  `pnzCoherent`, `sopLowerCoherent_one_eq_one_sub_pnzCoherent`,
  `sopLowerCoherent_one_add_pnzCoherent`, `prop_pnzCoherent_eq_one_sub_sopLowerCoherentDecomp`,
  `prop_pnzCoherent_eq_pnzIntegral`, `pnzCoherent_pos`, `sopLowerCoherent_lt_one`,
  `sectionIVChannel_coherentSecrecy_instantiation`.

## Formalization notes

* In Section III.A, Proposition 3, Eq. (13), the printed prefactor
  $\frac{2}{\delta \bar{\gamma}_E \Gamma(L)\Gamma(L)(R_2^2 - R_1^2)}$ (`sopLowerCoherentPaper`)
  retains an uncancelled factor of $\bar{\gamma}_E$ in the denominator, whereas evaluating $I_1$
  and $I_2$ in Appendix B Eqs. (22)–(24) cancels $\bar{\gamma}_E$ to yield
  $\frac{2}{\delta \Gamma(L)\Gamma(L)(R_2^2 - R_1^2)}$ (`sopLowerCoherent`), agreeing with
  `sopLowerIntegral` (`prop_sopLowerCoherent_eq_sopLowerIntegral`), Eq. (12) at $W = 0$
  (`sopCoherentSeries_zero_eq_sopLowerCoherent`), and Eq. (14) at $R_s = 1$
  (`sopLowerCoherent_one_eq_one_sub_pnzCoherent`).
-/

public section

noncomputable section

open Filter MeasureTheory Set

open scoped Interval Real Topology

namespace Papers.arxiv_2202_05979

/-! ### 1. Coherent SOP Lower Bound (Eq. 13, Appendix B Eqs. 22–24) and Prefactor Note -/

/-- Auxiliary Mellin-convolution integral
$$I(R) = \int_0^\infty
  G_{0,2}^{2,0}\!\left(\frac{R_s \gamma}{4\bar{\gamma}_B} \;\middle|\; - ; L, 0\right)
  G_{1,3}^{2,1}\!\left(\frac{R^\delta \gamma}{4\bar{\gamma}_E} \;\middle|\;
    -\frac{2}{\delta}; L - 1, 0, -1 - \frac{2}{\delta}\right) d\gamma$$
for the single-radius component of the coherent SOP lower bound. -/
def coherentIntegralI (δ L γBarB γBarE R Rs : ℝ) : ℝ :=
  ∫ γ in Ioi (0 : ℝ),
    Real.meijerG 2 0 ![] ![L, 0] (Rs * γ / (4 * γBarB)) *
      Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ] (R ^ δ * γ / (4 * γBarE))

theorem coherentIntegralI_def (δ L γBarB γBarE R Rs : ℝ) :
    coherentIntegralI δ L γBarB γBarE R Rs =
      ∫ γ in Ioi (0 : ℝ),
        Real.meijerG 2 0 ![] ![L, 0] (Rs * γ / (4 * γBarB)) *
          Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ] (R ^ δ * γ / (4 * γBarE)) := by
  rfl

/-- Parameter-shift and cyclic-permutation identity relating the $G_{3,3}^{2,3}$ parameter blocks
in Eq. (12) at $k = 0$, Eq. (13), and Eq. (14). -/
private lemma meijerG_three_three_eq12_zero_eq_eq13 {δ L z : ℝ} (hz : 0 < z) :
    Real.meijerG 2 3 ![0, -2 / δ, -L] ![L - 1, 0, -1 - 2 / δ] z =
      z⁻¹ * Real.meijerG 2 3 ![1 - 2 / δ, 1 - L, 1] ![L, 1, -2 / δ] z := by
  have ha : (fun j : Fin 3 ↦ (![0, -2 / δ, -L] j : ℝ) + 1) = ![1, 1 - 2 / δ, 1 - L] := by
    funext j
    fin_cases j
    · simp
    · simp; ring
    · simp; ring
  have hb : (fun k : Fin 3 ↦ (![L - 1, 0, -1 - 2 / δ] k : ℝ) + 1) = ![L, 1, -2 / δ] := by
    funext k
    fin_cases k
    · simp
    · simp
    · simp; ring
  have hshift := Real.meijerG_shift 2 3 ![0, -2 / δ, -L] ![L - 1, 0, -1 - 2 / δ] 1 hz
    (Or.inl ⟨by norm_num, by norm_num⟩)
  rw [ha, hb, Real.rpow_one] at hshift
  let e_a : Equiv.Perm (Fin 3) :=
    { toFun := ![2, 0, 1]
      invFun := ![1, 2, 0]
      left_inv := by intro j; fin_cases j <;> decide
      right_inv := by intro j; fin_cases j <;> decide }
  have hcomp_vec : (![1 - 2 / δ, 1 - L, 1] : Fin 3 → ℝ) ∘ e_a = ![1, 1 - 2 / δ, 1 - L] := by
    funext j
    fin_cases j <;> rfl
  have hperm := Real.meijerG_comp_equiv 2 3 ![1 - 2 / δ, 1 - L, 1] ![L, 1, -2 / δ]
    e_a (fun j ↦ by fin_cases j <;> decide)
    (Equiv.refl (Fin 3)) (fun _ ↦ Iff.rfl) z
  rw [hcomp_vec, Equiv.coe_refl, Function.comp_id] at hperm
  rw [hperm] at hshift
  have hz' : z ≠ 0 := hz.ne'
  calc
    Real.meijerG 2 3 ![0, -2 / δ, -L] ![L - 1, 0, -1 - 2 / δ] z
      = z⁻¹ * (z * Real.meijerG 2 3 ![0, -2 / δ, -L] ![L - 1, 0, -1 - 2 / δ] z) := by
        rw [inv_mul_cancel_left₀ hz']
    _ = z⁻¹ * Real.meijerG 2 3 ![1 - 2 / δ, 1 - L, 1] ![L, 1, -2 / δ] z := by
        rw [← hshift]

/-- Cyclic-permutation identity equating the $G_{3,3}^{2,3}$ parameter blocks in Eq. (13) and
Eq. (14). -/
private lemma meijerG_three_three_eq13_eq_eq14 (δ L z : ℝ) :
    Real.meijerG 2 3 ![1 - 2 / δ, 1 - L, 1] ![L, 1, -2 / δ] z =
      Real.meijerG 2 3 ![1, 1 - 2 / δ, 1 - L] ![L, 1, -2 / δ] z := by
  let e_a : Equiv.Perm (Fin 3) :=
    { toFun := ![2, 0, 1]
      invFun := ![1, 2, 0]
      left_inv := by intro j; fin_cases j <;> decide
      right_inv := by intro j; fin_cases j <;> decide }
  have hcomp_vec : (![1 - 2 / δ, 1 - L, 1] : Fin 3 → ℝ) ∘ e_a = ![1, 1 - 2 / δ, 1 - L] := by
    funext j
    fin_cases j <;> rfl
  have hperm := Real.meijerG_comp_equiv 2 3 ![1 - 2 / δ, 1 - L, 1] ![L, 1, -2 / δ]
    e_a (fun j ↦ by fin_cases j <;> decide)
    (Equiv.refl (Fin 3)) (fun _ ↦ Iff.rfl) z
  rw [hcomp_vec, Equiv.coe_refl, Function.comp_id] at hperm
  exact hperm.symm

/-- Evaluation of the auxiliary integral $I(R)$ in terms of $G_{3,3}^{2,3}$ via Gradshteyn–Ryzhik
Eq. (7.811.1):
$$I(R) = \frac{4\bar{\gamma}_E}{R^\delta}
  G_{3,3}^{2,3}\!\left(\frac{R^\delta \bar{\gamma}_B}{R_s \bar{\gamma}_E} \;\middle|\;
    1 - \frac{2}{\delta}, 1 - L, 1; L, 1, -\frac{2}{\delta}\right).$$ -/
theorem coherentIntegralI_eq_meijerG {δ L γBarB γBarE R Rs : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE) (hR : 0 < R) (hRs : 0 < Rs) :
    coherentIntegralI δ L γBarB γBarE R Rs =
      (4 * γBarE / R ^ δ) *
        Real.meijerG 2 3 ![1 - 2 / δ, 1 - L, 1] ![L, 1, -2 / δ]
          (R ^ δ * γBarB / (Rs * γBarE)) := by
  have hRδ : 0 < R ^ δ := Real.rpow_pos_of_pos hR δ
  have hα : 0 < Rs / (4 * γBarB) := by positivity
  have hβ : 0 < R ^ δ / (4 * γBarE) := by positivity
  have hz : 0 < R ^ δ * γBarB / (Rs * γBarE) := by positivity
  have h2δ : 0 < 2 / δ := div_pos two_pos hδ
  have hstrip1 : max (-(L - 1)) (-(0 : ℝ)) < 1 + 2 / δ := max_lt (by linarith) (by linarith)
  have hstrip2 : max (-(L - 1)) (-(0 : ℝ)) < 1 + L := max_lt (by linarith) (by linarith)
  have hstrip3 : max (-(L - 1)) (-(0 : ℝ)) < 1 + (0 : ℝ) := max_lt (by linarith) (by norm_num)
  have hneg : -(2 / δ) = -2 / δ := (neg_div δ 2).symm
  have hconv := Real.integral_meijerG_zero_two_mul_meijerG_one_three
    (α := 2 / δ) (b₀ := L - 1) (b₁ := 0) (c₀ := L) (c₁ := 0)
    hstrip1 hstrip2 hstrip3 hα hβ
  rw [neg_zero, hneg, inv_div] at hconv
  have hlhs : coherentIntegralI δ L γBarB γBarE R Rs =
      ∫ γ in Ioi (0 : ℝ),
        Real.meijerG 2 0 ![] ![L, 0] ((Rs / (4 * γBarB)) * γ) *
          Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ]
            ((R ^ δ / (4 * γBarE)) * γ) := by
    rw [coherentIntegralI_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ ?_
    rw [mul_div_right_comm Rs, mul_div_right_comm (R ^ δ)]
  have harg : (R ^ δ / (4 * γBarE)) / (Rs / (4 * γBarB)) = R ^ δ * γBarB / (Rs * γBarE) := by
    field_simp [hB.ne', hE.ne', hRs.ne']
  rw [hlhs, hconv, harg, meijerG_three_three_eq12_zero_eq_eq13 hz]
  have hcoeff : (4 * γBarB / Rs) * (R ^ δ * γBarB / (Rs * γBarE))⁻¹ = 4 * γBarE / R ^ δ := by
    field_simp [hB.ne', hE.ne', hRs.ne', hRδ.ne']
  rw [← mul_assoc, hcoeff]

/-- Integral decomposition
$$1 - \frac{R_2^{2+\delta} I_1 - R_1^{2+\delta} I_2}{2\delta \bar{\gamma}_E \Gamma(L)\Gamma(L)
  (R_2^2 - R_1^2)}$$
of the coherent SOP lower bound $\mathcal{P}_{\mathrm{out}}^{C,L}$ in terms of $I_1 = I(R_2)$ and
$I_2 = I(R_1)$. -/
def sopLowerCoherentDecomp (δ L γBarB γBarE R₁ R₂ Rs : ℝ) : ℝ :=
  1 - (R₂ ^ (2 + δ) * coherentIntegralI δ L γBarB γBarE R₂ Rs -
        R₁ ^ (2 + δ) * coherentIntegralI δ L γBarB γBarE R₁ Rs) /
      (2 * δ * γBarE * Real.Gamma L * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))

theorem sopLowerCoherentDecomp_def (δ L γBarB γBarE R₁ R₂ Rs : ℝ) :
    sopLowerCoherentDecomp δ L γBarB γBarE R₁ R₂ Rs =
      1 - (R₂ ^ (2 + δ) * coherentIntegralI δ L γBarB γBarE R₂ Rs -
            R₁ ^ (2 + δ) * coherentIntegralI δ L γBarB γBarE R₁ Rs) /
          (2 * δ * γBarE * Real.Gamma L * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2)) := by
  rfl

/-- Closed-form lower bound of the secrecy outage probability $\mathcal{P}_{\mathrm{out}}^{C,L}$
under imperfect coherent phase shifting (with $\bar{\gamma}_E$ canceled from the outer
denominator):
$$\mathcal{P}_{\mathrm{out}}^{C,L} = 1 - \frac{2}{\delta \Gamma(L)\Gamma(L)(R_2^2 - R_1^2)}
  \left[R_2^2 G_{3,3}^{2,3}\!\left(\frac{R_2^\delta \bar{\gamma}_B}{R_s \bar{\gamma}_E} \;\middle|\;
    1 - \frac{2}{\delta}, 1 - L, 1; L, 1, -\frac{2}{\delta}\right) -
  R_1^2 G_{3,3}^{2,3}\!\left(\frac{R_1^\delta \bar{\gamma}_B}{R_s \bar{\gamma}_E} \;\middle|\;
    1 - \frac{2}{\delta}, 1 - L, 1; L, 1, -\frac{2}{\delta}\right)\right].$$ -/
def sopLowerCoherent (δ L γBarB γBarE R₁ R₂ Rs : ℝ) : ℝ :=
  1 - (2 / (δ * Real.Gamma L * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
    (R₂ ^ 2 *
        Real.meijerG 2 3 ![1 - 2 / δ, 1 - L, 1] ![L, 1, -2 / δ]
          (R₂ ^ δ * γBarB / (Rs * γBarE)) -
      R₁ ^ 2 *
        Real.meijerG 2 3 ![1 - 2 / δ, 1 - L, 1] ![L, 1, -2 / δ]
          (R₁ ^ δ * γBarB / (Rs * γBarE)))

theorem sopLowerCoherent_def (δ L γBarB γBarE R₁ R₂ Rs : ℝ) :
    sopLowerCoherent δ L γBarB γBarE R₁ R₂ Rs =
      1 - (2 / (δ * Real.Gamma L * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
        (R₂ ^ 2 *
            Real.meijerG 2 3 ![1 - 2 / δ, 1 - L, 1] ![L, 1, -2 / δ]
              (R₂ ^ δ * γBarB / (Rs * γBarE)) -
          R₁ ^ 2 *
            Real.meijerG 2 3 ![1 - 2 / δ, 1 - L, 1] ![L, 1, -2 / δ]
              (R₁ ^ δ * γBarB / (Rs * γBarE))) := by
  rfl

/-- Evaluating $I_1$ and $I_2$ in `sopLowerCoherentDecomp` cancels $R_i^\delta$ and
$\bar{\gamma}_E$ to yield the closed-form lower bound `sopLowerCoherent`. -/
theorem prop_sopLowerCoherentDecomp_eq_sopLowerCoherent {δ L γBarB γBarE R₁ R₂ Rs : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE)
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hRs : 0 < Rs) :
    sopLowerCoherentDecomp δ L γBarB γBarE R₁ R₂ Rs =
      sopLowerCoherent δ L γBarB γBarE R₁ R₂ Rs := by
  have hR₂ : 0 < R₂ := hR₁.trans hR
  have hR₁δ : R₁ ^ δ ≠ 0 := (Real.rpow_pos_of_pos hR₁ δ).ne'
  have hR₂δ : R₂ ^ δ ≠ 0 := (Real.rpow_pos_of_pos hR₂ δ).ne'
  have hE_ne : γBarE ≠ 0 := hE.ne'
  rw [sopLowerCoherentDecomp_def, coherentIntegralI_eq_meijerG hδ hL hB hE hR₂ hRs,
    coherentIntegralI_eq_meijerG hδ hL hB hE hR₁ hRs,
    Real.rpow_add hR₁ 2 δ, Real.rpow_two, Real.rpow_add hR₂ 2 δ, Real.rpow_two,
    sopLowerCoherent_def]
  set G₂ := Real.meijerG 2 3 ![1 - 2 / δ, 1 - L, 1] ![L, 1, -2 / δ]
    (R₂ ^ δ * γBarB / (Rs * γBarE))
  set G₁ := Real.meijerG 2 3 ![1 - 2 / δ, 1 - L, 1] ![L, 1, -2 / δ]
    (R₁ ^ δ * γBarB / (Rs * γBarE))
  have h1 : R₂ ^ 2 * R₂ ^ δ * (4 * γBarE / R₂ ^ δ * G₂) = 4 * γBarE * R₂ ^ 2 * G₂ := by
    field_simp [hR₂δ]
  have h2 : R₁ ^ 2 * R₁ ^ δ * (4 * γBarE / R₁ ^ δ * G₁) = 4 * γBarE * R₁ ^ 2 * G₁ := by
    field_simp [hR₁δ]
  have hcoeff :
      (4 * γBarE) / (2 * δ * γBarE * Real.Gamma L * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2)) =
        2 / (δ * Real.Gamma L * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2)) := by
    field_simp [hE_ne]; ring
  rw [h1, h2, mul_assoc (4 * γBarE), mul_assoc (4 * γBarE), ← mul_sub (4 * γBarE), div_eq_mul_inv,
    mul_right_comm (4 * γBarE), ← div_eq_mul_inv (4 * γBarE), hcoeff]

/-- Direct derivation of the closed-form coherent SOP lower bound `sopLowerCoherent` from the
defining lower-bound integral `sopLowerIntegral`. -/
theorem prop_sopLowerCoherent_eq_sopLowerIntegral {δ L γBarB γBarE R₁ R₂ Rs : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE)
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hRs : 0 < Rs) :
    sopLowerIntegral (cdfBobCoherent L γBarB) (pdfEveCoherent δ L γBarE R₁ R₂) Rs =
      sopLowerCoherent δ L γBarB γBarE R₁ R₂ Rs := by
  have hR₂ : 0 < R₂ := hR₁.trans hR
  have h2δ : 0 < 2 / δ := div_pos two_pos hδ
  have hstrip1 : max (-(L - 1)) (-(0 : ℝ)) < 1 + 2 / δ := max_lt (by linarith) (by linarith)
  have hstrip2 : max (-(L - 1)) (-(0 : ℝ)) < 1 + L := max_lt (by linarith) (by linarith)
  have hstrip3 : max (-(L - 1)) (-(0 : ℝ)) < 1 + (0 : ℝ) := max_lt (by linarith) (by norm_num)
  have hneg : -(2 / δ) = -2 / δ := (neg_div δ 2).symm
  have hα : 0 < Rs / (4 * γBarB) := by positivity
  have hint_R : ∀ R : ℝ, 0 < R →
      IntegrableOn
        (fun γ : ℝ ↦ Real.meijerG 2 0 ![] ![L, 0] (Rs * γ / (4 * γBarB)) *
          Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ] (R ^ δ * γ / (4 * γBarE)))
        (Ioi (0 : ℝ)) := by
    intro R hR_pos
    have hRδ : 0 < R ^ δ := Real.rpow_pos_of_pos hR_pos δ
    have hbase := Real.integrableOn_meijerG_zero_two_mul_meijerG_one_three
      (α := 2 / δ) (b₀ := L - 1) (b₁ := 0) (c₀ := L) (c₁ := 0)
      hstrip1 hstrip2 hstrip3 hα (by positivity : 0 < R ^ δ / (4 * γBarE))
    rw [hneg] at hbase
    refine hbase.congr_fun (fun γ _ ↦ ?_) measurableSet_Ioi
    rw [mul_div_right_comm Rs, mul_div_right_comm (R ^ δ)]
  set C : ℝ := 1 / (2 * δ * γBarE * Real.Gamma L * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))
  have hint_sub : IntegrableOn
      (fun γ : ℝ ↦ C *
        (R₂ ^ (2 + δ) *
            (Real.meijerG 2 0 ![] ![L, 0] (Rs * γ / (4 * γBarB)) *
              Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ]
                (R₂ ^ δ * γ / (4 * γBarE))) -
          R₁ ^ (2 + δ) *
            (Real.meijerG 2 0 ![] ![L, 0] (Rs * γ / (4 * γBarB)) *
              Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ]
                (R₁ ^ δ * γ / (4 * γBarE)))))
      (Ioi (0 : ℝ)) :=
    (((hint_R R₂ hR₂).const_mul (R₂ ^ (2 + δ))).sub
      ((hint_R R₁ hR₁).const_mul (R₁ ^ (2 + δ)))).const_mul C
  have hcongr :
      sopLowerIntegral (cdfBobCoherent L γBarB) (pdfEveCoherent δ L γBarE R₁ R₂) Rs =
        ∫ γ in Ioi (0 : ℝ),
          (pdfEveCoherent δ L γBarE R₁ R₂ γ -
            C * (R₂ ^ (2 + δ) *
                (Real.meijerG 2 0 ![] ![L, 0] (Rs * γ / (4 * γBarB)) *
                  Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ]
                    (R₂ ^ δ * γ / (4 * γBarE))) -
              R₁ ^ (2 + δ) *
                (Real.meijerG 2 0 ![] ![L, 0] (Rs * γ / (4 * γBarB)) *
                  Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ]
                    (R₁ ^ δ * γ / (4 * γBarE))))) := by
    rw [sopLowerIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun γ (hγ : 0 < γ) ↦ ?_
    rw [cdfBobCoherent_eq_meijerG hB (mul_pos hRs hγ), pdfEveCoherent_def]
    dsimp only [C]; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hcongr, MeasureTheory.integral_sub (integrableOn_pdfEveCoherent hδ hL hE hR₁ hR) hint_sub,
    integral_Ioi_pdfEveCoherent hδ hL hE hR₁ hR, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub ((hint_R R₂ hR₂).const_mul _) ((hint_R R₁ hR₁).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    ← prop_sopLowerCoherentDecomp_eq_sopLowerCoherent hδ hL hB hE hR₁ hR hRs,
    sopLowerCoherentDecomp_def, coherentIntegralI_def, coherentIntegralI_def]
  dsimp only [C]; ring

/-- At zero shift $W = 0$, the exact coherent SOP series `sopCoherentSeries` collapses to its
$k = 0$ term and equals the coherent SOP lower bound `sopLowerCoherent`. -/
theorem sopCoherentSeries_zero_eq_sopLowerCoherent {δ L γBarB γBarE R₁ R₂ Rs : ℝ}
    (hB : 0 < γBarB) (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hRs : 0 < Rs) :
    sopCoherentSeries δ L γBarB γBarE R₁ R₂ Rs 0 =
      sopLowerCoherent δ L γBarB γBarE R₁ R₂ Rs := by
  have hR₂ : 0 < R₂ := hR₁.trans hR
  have hz₁ : 0 < R₁ ^ δ * γBarB / (γBarE * Rs) := by positivity
  have hz₂ : 0 < R₂ ^ δ * γBarB / (γBarE * Rs) := by positivity
  rw [sopCoherentSeries_def, tsum_eq_single 0]
  · simp only [sopCoherentTerm_def, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one,
      Nat.cast_zero, zero_sub]
    rw [meijerG_three_three_eq12_zero_eq_eq13 hz₂, meijerG_three_three_eq12_zero_eq_eq13 hz₁,
      sopLowerCoherent_def]
    have hR₁pow : R₁ ^ (2 + δ) * (R₁ ^ δ * γBarB / (γBarE * Rs))⁻¹ =
        (Rs * γBarE / γBarB) * R₁ ^ 2 := by
      have hR₁δ : R₁ ^ δ ≠ 0 := (Real.rpow_pos_of_pos hR₁ δ).ne'
      rw [Real.rpow_add hR₁ 2 δ, Real.rpow_two]; field_simp [hB.ne', hE.ne', hRs.ne', hR₁δ]
    have hR₂pow : R₂ ^ (2 + δ) * (R₂ ^ δ * γBarB / (γBarE * Rs))⁻¹ =
        (Rs * γBarE / γBarB) * R₂ ^ 2 := by
      have hR₂δ : R₂ ^ δ ≠ 0 := (Real.rpow_pos_of_pos hR₂ δ).ne'
      rw [Real.rpow_add hR₂ 2 δ, Real.rpow_two]; field_simp [hB.ne', hE.ne', hRs.ne', hR₂δ]
    rw [← mul_assoc (R₂ ^ (2 + δ)), hR₂pow, ← mul_assoc (R₁ ^ (2 + δ)), hR₁pow, mul_comm γBarE Rs]
    have hcoeff :
        (2 * γBarB / (Rs * δ * γBarE * Real.Gamma L * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
          (Rs * γBarE / γBarB) =
        2 / (δ * Real.Gamma L * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2)) := by
      field_simp [hB.ne', hE.ne', hRs.ne']
    linear_combination
      -(R₂ ^ 2 *
          Real.meijerG 2 3 ![1 - 2 / δ, 1 - L, 1] ![L, 1, -2 / δ]
            (R₂ ^ δ * γBarB / (Rs * γBarE)) -
        R₁ ^ 2 *
          Real.meijerG 2 3 ![1 - 2 / δ, 1 - L, 1] ![L, 1, -2 / δ]
            (R₁ ^ δ * γBarB / (Rs * γBarE))) *
        hcoeff
  · intro k hk
    simp [sopCoherentTerm_def, zero_pow hk]

/-- Uncancelled expression for the coherent SOP lower bound retaining $\bar{\gamma}_E$ in the outer
denominator $\delta \bar{\gamma}_E \Gamma(L)\Gamma(L)(R_2^2 - R_1^2)$. -/
def sopLowerCoherentPaper (δ L γBarB γBarE R₁ R₂ Rs : ℝ) : ℝ :=
  1 - (2 / (δ * γBarE * Real.Gamma L * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
    (R₂ ^ 2 *
        Real.meijerG 2 3 ![1 - 2 / δ, 1 - L, 1] ![L, 1, -2 / δ]
          (R₂ ^ δ * γBarB / (Rs * γBarE)) -
      R₁ ^ 2 *
        Real.meijerG 2 3 ![1 - 2 / δ, 1 - L, 1] ![L, 1, -2 / δ]
          (R₁ ^ δ * γBarB / (Rs * γBarE)))

theorem sopLowerCoherentPaper_def (δ L γBarB γBarE R₁ R₂ Rs : ℝ) :
    sopLowerCoherentPaper δ L γBarB γBarE R₁ R₂ Rs =
      1 - (2 / (δ * γBarE * Real.Gamma L * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
        (R₂ ^ 2 *
            Real.meijerG 2 3 ![1 - 2 / δ, 1 - L, 1] ![L, 1, -2 / δ]
              (R₂ ^ δ * γBarB / (Rs * γBarE)) -
          R₁ ^ 2 *
            Real.meijerG 2 3 ![1 - 2 / δ, 1 - L, 1] ![L, 1, -2 / δ]
              (R₁ ^ δ * γBarB / (Rs * γBarE))) := by
  rfl

/-- The complementary probability $1 - \mathrm{sopLowerCoherentPaper}$ equals
$(1 - \mathrm{sopLowerCoherent}) / \bar{\gamma}_E$. -/
theorem one_sub_sopLowerCoherentPaper_eq_div (δ L γBarB γBarE R₁ R₂ Rs : ℝ) :
    1 - sopLowerCoherentPaper δ L γBarB γBarE R₁ R₂ Rs =
      (1 - sopLowerCoherent δ L γBarB γBarE R₁ R₂ Rs) / γBarE := by
  simp only [sopLowerCoherentPaper_def, sopLowerCoherent_def, div_eq_mul_inv, mul_inv]
  ring

/-! ### 2. Probability of Non-Zero Secrecy Capacity (Eq. 14, Appendix B Eq. 25) and Bounds -/

/-- Probability of non-zero secrecy capacity $\mathcal{P}_{\mathrm{nz}}^C$ under imperfect coherent
phase shifting:
$$\mathcal{P}_{\mathrm{nz}}^C = \frac{2}{\delta \Gamma(L)\Gamma(L)(R_2^2 - R_1^2)}
  \left(R_2^2 G_{3,3}^{2,3}\!\left(\frac{R_2^\delta \bar{\gamma}_B}{\bar{\gamma}_E} \;\middle|\;
    1, 1 - \frac{2}{\delta}, 1 - L; L, 1, -\frac{2}{\delta}\right) -
  R_1^2 G_{3,3}^{2,3}\!\left(\frac{R_1^\delta \bar{\gamma}_B}{\bar{\gamma}_E} \;\middle|\;
    1, 1 - \frac{2}{\delta}, 1 - L; L, 1, -\frac{2}{\delta}\right)\right).$$ -/
def pnzCoherent (δ L γBarB γBarE R₁ R₂ : ℝ) : ℝ :=
  (2 / (δ * Real.Gamma L * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
    (R₂ ^ 2 *
        Real.meijerG 2 3 ![1, 1 - 2 / δ, 1 - L] ![L, 1, -2 / δ]
          (R₂ ^ δ * γBarB / γBarE) -
      R₁ ^ 2 *
        Real.meijerG 2 3 ![1, 1 - 2 / δ, 1 - L] ![L, 1, -2 / δ]
          (R₁ ^ δ * γBarB / γBarE))

theorem pnzCoherent_def (δ L γBarB γBarE R₁ R₂ : ℝ) :
    pnzCoherent δ L γBarB γBarE R₁ R₂ =
      (2 / (δ * Real.Gamma L * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
        (R₂ ^ 2 *
            Real.meijerG 2 3 ![1, 1 - 2 / δ, 1 - L] ![L, 1, -2 / δ]
              (R₂ ^ δ * γBarB / γBarE) -
          R₁ ^ 2 *
            Real.meijerG 2 3 ![1, 1 - 2 / δ, 1 - L] ![L, 1, -2 / δ]
              (R₁ ^ δ * γBarB / γBarE)) := by
  rfl

/-- At unit threshold ratio $R_s = 1$ (target secrecy rate $R_t = 0$), the coherent SOP lower bound
`sopLowerCoherent` equals $1 - \mathcal{P}_{\mathrm{nz}}^C$. -/
theorem sopLowerCoherent_one_eq_one_sub_pnzCoherent (δ L γBarB γBarE R₁ R₂ : ℝ) :
    sopLowerCoherent δ L γBarB γBarE R₁ R₂ 1 =
      1 - pnzCoherent δ L γBarB γBarE R₁ R₂ := by
  simp only [sopLowerCoherent_def, pnzCoherent_def, one_mul,
    meijerG_three_three_eq13_eq_eq14]

/-- Complementarity identity $\mathcal{P}_{\mathrm{out}}^{C,L}(R_s = 1) +
\mathcal{P}_{\mathrm{nz}}^C = 1$. -/
theorem sopLowerCoherent_one_add_pnzCoherent (δ L γBarB γBarE R₁ R₂ : ℝ) :
    sopLowerCoherent δ L γBarB γBarE R₁ R₂ 1 +
      pnzCoherent δ L γBarB γBarE R₁ R₂ = 1 := by
  rw [sopLowerCoherent_one_eq_one_sub_pnzCoherent, sub_add_cancel]

/-- Derivation of the probability of non-zero secrecy capacity $\mathcal{P}_{\mathrm{nz}}^C$ from
the Appendix B integral decomposition at $R_s = 1$. -/
theorem prop_pnzCoherent_eq_one_sub_sopLowerCoherentDecomp {δ L γBarB γBarE R₁ R₂ : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE)
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    pnzCoherent δ L γBarB γBarE R₁ R₂ =
      1 - sopLowerCoherentDecomp δ L γBarB γBarE R₁ R₂ 1 := by
  rw [prop_sopLowerCoherentDecomp_eq_sopLowerCoherent hδ hL hB hE hR₁ hR zero_lt_one,
    sopLowerCoherent_one_eq_one_sub_pnzCoherent, sub_sub_cancel]

/-- Product integrability of the joint upper-triangular density kernel
$(\gamma, t) \mapsto \mathbf{1}_{t < \gamma} f_B^C(\gamma) f_E^C(t)$ on
$(0, \infty) \times (0, \infty)$. -/
private lemma integrable_pnzCoherentJointKernel {δ L γBarB γBarE R₁ R₂ : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE)
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    Integrable
      (fun p : ℝ × ℝ ↦
        (if p.2 < p.1 then (1 : ℝ) else 0) *
          (pdfBobCoherent L γBarB p.1 * pdfEveCoherent δ L γBarE R₁ R₂ p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  have hintB := integrableOn_pdfBobCoherent hL hB
  have hintE := integrableOn_pdfEveCoherent hδ hL hE hR₁ hR
  have hprod_base : Integrable
      (fun p : ℝ × ℝ ↦ pdfBobCoherent L γBarB p.1 * pdfEveCoherent δ L γBarE R₁ R₂ p.2)
      (μ.prod μ) :=
    hintB.mul_prod hintE
  have haesm_ind : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ if p.2 < p.1 then (1 : ℝ) else 0) (μ.prod μ) :=
    (Measurable.ite (isOpen_lt continuous_snd continuous_fst).measurableSet
      measurable_const measurable_const).aestronglyMeasurable
  refine Integrable.mono' hprod_base (haesm_ind.mul hprod_base.aestronglyMeasurable) ?_
  rw [MeasureTheory.Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p ⟨hγ, ht⟩
  have hnn : 0 ≤ pdfBobCoherent L γBarB p.1 * pdfEveCoherent δ L γBarE R₁ R₂ p.2 :=
    mul_nonneg (pdfBobCoherent_nonneg hL hB hγ) (pdfEveCoherent_nonneg hδ hL hE hR₁ hR ht)
  split_ifs
  · rw [one_mul, Real.norm_of_nonneg hnn]
  · rw [zero_mul, norm_zero]; exact hnn

/-- Direct derivation of the probability of non-zero secrecy capacity `pnzCoherent` from the
defining integral `pnzIntegral` via Tonelli/Fubini exchange of integration order. -/
theorem prop_pnzCoherent_eq_pnzIntegral {δ L γBarB γBarE R₁ R₂ : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE)
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    pnzIntegral (pdfBobCoherent L γBarB) (cdfEveCoherent δ L γBarE R₁ R₂) =
      pnzCoherent δ L γBarB γBarE R₁ R₂ := by
  have hprod := integrable_pnzCoherentJointKernel hδ hL hB hE hR₁ hR
  have hintB := integrableOn_pdfBobCoherent hL hB
  have hintE := integrableOn_pdfEveCoherent hδ hL hE hR₁ hR
  have hlhs :
      pnzIntegral (pdfBobCoherent L γBarB) (cdfEveCoherent δ L γBarE R₁ R₂) =
        ∫ γ in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
          (if t < γ then (1 : ℝ) else 0) *
            (pdfBobCoherent L γBarB γ * pdfEveCoherent δ L γBarE R₁ R₂ t) := by
    rw [pnzIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun γ (hγ : 0 < γ) ↦ ?_
    rw [prop_cdfEveCoherent_eq_integral hδ hL hE hR₁ hR hγ, ← MeasureTheory.integral_const_mul]
    have hind : (∫ t in Ioi (0 : ℝ), (Ioo (0 : ℝ) γ).indicator
        (fun t : ℝ ↦ pdfBobCoherent L γBarB γ * pdfEveCoherent δ L γBarE R₁ R₂ t) t) =
        ∫ t in Ioo (0 : ℝ) γ, pdfBobCoherent L γBarB γ * pdfEveCoherent δ L γBarE R₁ R₂ t := by
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo]
      have hset : Ioi (0 : ℝ) ∩ Ioo 0 γ = Ioo 0 γ := by ext x; simp
      rw [hset]
    rw [← hind]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp only [Set.indicator, mem_Ioo, ht, true_and]
    split_ifs <;> ring
  rw [hlhs, MeasureTheory.integral_integral_swap hprod]
  have hinner :
      (∫ t in Ioi (0 : ℝ), ∫ γ in Ioi (0 : ℝ),
          (if t < γ then (1 : ℝ) else 0) *
            (pdfBobCoherent L γBarB γ * pdfEveCoherent δ L γBarE R₁ R₂ t)) =
        ∫ t in Ioi (0 : ℝ),
          (pdfEveCoherent δ L γBarE R₁ R₂ t -
            cdfBobCoherent L γBarB (1 * t) * pdfEveCoherent δ L γBarE R₁ R₂ t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hrew :
        (∫ γ in Ioi (0 : ℝ),
            (if t < γ then (1 : ℝ) else 0) *
              (pdfBobCoherent L γBarB γ * pdfEveCoherent δ L γBarE R₁ R₂ t)) =
          (∫ γ in Ioi t, pdfBobCoherent L γBarB γ) * pdfEveCoherent δ L γBarE R₁ R₂ t := by
      rw [← MeasureTheory.integral_mul_const]
      have hind : (∫ γ in Ioi (0 : ℝ), (Ioi t).indicator
          (fun γ : ℝ ↦ pdfBobCoherent L γBarB γ * pdfEveCoherent δ L γBarE R₁ R₂ t) γ) =
          ∫ γ in Ioi t, pdfBobCoherent L γBarB γ * pdfEveCoherent δ L γBarE R₁ R₂ t := by
        rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi,
          inter_eq_self_of_subset_right (fun _ hγ ↦ ht.trans hγ)]
      rw [← hind]
      refine setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ ?_
      simp only [Set.indicator, mem_Ioi]
      split_ifs <;> ring
    rw [hrew, integral_Ioi_pdfBobCoherent_from hL hB ht, one_mul,
      show ccdfBobCoherent L γBarB t = 1 - cdfBobCoherent L γBarB t by
        rw [cdfBobCoherent_def]; ring]
    ring
  have hint_prod : IntegrableOn
      (fun t : ℝ ↦ cdfBobCoherent L γBarB (1 * t) * pdfEveCoherent δ L γBarE R₁ R₂ t)
      (Ioi (0 : ℝ)) := by
    simpa only [add_zero] using
      integrableOn_cdfBobCoherent_mul_pdfEveCoherent hδ hL hB hE hR₁ hR zero_lt_one le_rfl
  rw [hinner, MeasureTheory.integral_sub hintE hint_prod,
    integral_Ioi_pdfEveCoherent hδ hL hE hR₁ hR, ← sopLowerIntegral_def,
    prop_sopLowerCoherent_eq_sopLowerIntegral hδ hL hB hE hR₁ hR zero_lt_one,
    sopLowerCoherent_one_eq_one_sub_pnzCoherent, sub_sub_cancel]

/-- Strict positivity of Eve's coherent-phase SNR CDF $F_E^C(\gamma) > 0$ for $\gamma > 0$. -/
private lemma cdfEveCoherent_pos {δ L γBarE R₁ R₂ γ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hγ : 0 < γ) :
    0 < cdfEveCoherent δ L γBarE R₁ R₂ γ := by
  rw [prop_cdfEveCoherent_eq_integral hδ hL hE hR₁ hR hγ]
  have hint := (integrableOn_pdfEveCoherent hδ hL hE hR₁ hR).mono_set
    (fun _ ht ↦ ht.1 : Ioo (0 : ℝ) γ ⊆ Ioi (0 : ℝ))
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · have hsub : Ioo (0 : ℝ) γ ⊆
        Function.support (pdfEveCoherent δ L γBarE R₁ R₂) ∩ Ioo (0 : ℝ) γ :=
      fun t ht ↦ ⟨(pdfEveCoherent_pos hδ hL hE hR₁ hR ht.1).ne', ht⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_pos.mpr hγ
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact pdfEveCoherent_nonneg hδ hL hE hR₁ hR ht.1

/-- Strict positivity of the probability of non-zero secrecy capacity
$\mathcal{P}_{\mathrm{nz}}^C > 0$ under imperfect coherent phase shifting for $\delta > 0$,
$L > 0$, $\bar{\gamma}_B > 0$, $\bar{\gamma}_E > 0$, and $0 < R_1 < R_2$. -/
theorem pnzCoherent_pos {δ L γBarB γBarE R₁ R₂ : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE)
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    0 < pnzCoherent δ L γBarB γBarE R₁ R₂ := by
  rw [← prop_pnzCoherent_eq_pnzIntegral hδ hL hB hE hR₁ hR, pnzIntegral_def]
  have hint_prod : IntegrableOn
      (fun γ : ℝ ↦ pdfBobCoherent L γBarB γ * cdfEveCoherent δ L γBarE R₁ R₂ γ)
      (Ioi (0 : ℝ)) := by
    refine Integrable.mono' (integrableOn_pdfBobCoherent hL hB)
      ((integrableOn_pdfBobCoherent hL hB).aestronglyMeasurable.mul
        ((continuousOn_cdfEveCoherent hδ hL hE hR₁ hR).aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ : 0 < γ)
    rw [Real.norm_of_nonneg (mul_nonneg (pdfBobCoherent_nonneg hL hB hγ)
      (cdfEveCoherent_nonneg hδ hL hE hR₁ hR hγ))]
    exact mul_le_of_le_one_right (pdfBobCoherent_nonneg hL hB hγ)
      (cdfEveCoherent_le_one hδ hL hE hR₁ hR hγ)
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae _ hint_prod]
  · have hsub : Ioi (0 : ℝ) ⊆
        Function.support
            (fun γ : ℝ ↦ pdfBobCoherent L γBarB γ * cdfEveCoherent δ L γBarE R₁ R₂ γ) ∩
          Ioi (0 : ℝ) :=
      fun γ (hγ : 0 < γ) ↦ ⟨(mul_pos (pdfBobCoherent_pos hL hB hγ)
        (cdfEveCoherent_pos hδ hL hE hR₁ hR hγ)).ne', hγ⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioi]
    exact ENNReal.coe_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ : 0 < γ)
    exact mul_nonneg (pdfBobCoherent_nonneg hL hB hγ) (cdfEveCoherent_nonneg hδ hL hE hR₁ hR hγ)

/-- The coherent SOP lower bound satisfies $\mathcal{P}_{\mathrm{out}}^{C,L} < 1$ for
$\delta > 0$, $L > 0$, $\bar{\gamma}_B > 0$, $\bar{\gamma}_E > 0$, $0 < R_1 < R_2$, and
$R_s > 0$. -/
theorem sopLowerCoherent_lt_one {δ L γBarB γBarE R₁ R₂ Rs : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE)
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hRs : 0 < Rs) :
    sopLowerCoherent δ L γBarB γBarE R₁ R₂ Rs < 1 := by
  rw [← prop_sopLowerCoherent_eq_sopLowerIntegral hδ hL hB hE hR₁ hR hRs, sopLowerIntegral_def]
  have hintE := integrableOn_pdfEveCoherent hδ hL hE hR₁ hR
  have hint_prod : IntegrableOn
      (fun γ : ℝ ↦ ccdfBobCoherent L γBarB (Rs * γ) * pdfEveCoherent δ L γBarE R₁ R₂ γ)
      (Ioi (0 : ℝ)) := by
    have hanti_ext :
        Antitone (fun γ : ℝ ↦ if 0 < γ then ccdfBobCoherent L γBarB (Rs * γ) else 1) := by
      intro y x hxy
      dsimp only
      split_ifs with hx hy
      · have h := monotoneOn_cdfBobCoherent hL hB (mul_pos hRs hy) (mul_pos hRs hx)
          (mul_le_mul_of_nonneg_left hxy hRs.le)
        rw [cdfBobCoherent_def, cdfBobCoherent_def] at h
        linarith
      · exact ccdfBobCoherent_le_one hL hB (mul_pos hRs hx)
      · linarith
      · exact le_rfl
    have haesm : AEStronglyMeasurable
        (fun γ : ℝ ↦ ccdfBobCoherent L γBarB (Rs * γ)) (volume.restrict (Ioi (0 : ℝ))) := by
      refine hanti_ext.measurable.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ : 0 < γ)
      exact ite_eq_left_iff.mpr fun h ↦ absurd hγ h
    refine Integrable.mono' hintE (haesm.mul hintE.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ : 0 < γ)
    rw [Real.norm_of_nonneg (mul_nonneg (ccdfBobCoherent_pos hL hB (mul_pos hRs hγ)).le
      (pdfEveCoherent_nonneg hδ hL hE hR₁ hR hγ))]
    exact mul_le_of_le_one_left (pdfEveCoherent_nonneg hδ hL hE hR₁ hR hγ)
      (ccdfBobCoherent_le_one hL hB (mul_pos hRs hγ))
  have hcongr :
      (∫ γ in Ioi (0 : ℝ), cdfBobCoherent L γBarB (Rs * γ) * pdfEveCoherent δ L γBarE R₁ R₂ γ) =
        ∫ γ in Ioi (0 : ℝ),
          (pdfEveCoherent δ L γBarE R₁ R₂ γ -
            ccdfBobCoherent L γBarB (Rs * γ) * pdfEveCoherent δ L γBarE R₁ R₂ γ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ ?_
    rw [cdfBobCoherent_def]; ring
  rw [hcongr, MeasureTheory.integral_sub hintE hint_prod,
    integral_Ioi_pdfEveCoherent hδ hL hE hR₁ hR, sub_lt_self_iff,
    MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae _ hint_prod]
  · have hsub : Ioi (0 : ℝ) ⊆
        Function.support
            (fun γ : ℝ ↦ ccdfBobCoherent L γBarB (Rs * γ) * pdfEveCoherent δ L γBarE R₁ R₂ γ) ∩
          Ioi (0 : ℝ) :=
      fun γ (hγ : 0 < γ) ↦ ⟨(mul_pos (ccdfBobCoherent_pos hL hB (mul_pos hRs hγ))
        (pdfEveCoherent_pos hδ hL hE hR₁ hR hγ)).ne', hγ⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioi]
    exact ENNReal.coe_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ : 0 < γ)
    exact mul_nonneg (ccdfBobCoherent_pos hL hB (mul_pos hRs hγ)).le
      (pdfEveCoherent_nonneg hδ hL hE hR₁ hR hγ)

/-- Whenever $\delta > 0$, $L > 0$, $\bar{\gamma}_B > 0$, $\bar{\gamma}_E > 0$,
$\bar{\gamma}_E \ne 1$, $0 < R_1 < R_2$, and $R_s > 0$, the uncancelled expression
`sopLowerCoherentPaper` differs from the coherent SOP lower bound `sopLowerCoherent`. -/
theorem sopLowerCoherentPaper_ne_sopLowerCoherent {δ L γBarB γBarE R₁ R₂ Rs : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE) (hE1 : γBarE ≠ 1)
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hRs : 0 < Rs) :
    sopLowerCoherentPaper δ L γBarB γBarE R₁ R₂ Rs ≠
      sopLowerCoherent δ L γBarB γBarE R₁ R₂ Rs := by
  intro heq
  have hpos : 0 < 1 - sopLowerCoherent δ L γBarB γBarE R₁ R₂ Rs :=
    sub_pos.mpr (sopLowerCoherent_lt_one hδ hL hB hE hR₁ hR hRs)
  have hdiv := one_sub_sopLowerCoherentPaper_eq_div δ L γBarB γBarE R₁ R₂ Rs
  rw [heq] at hdiv
  have hmul : (1 - sopLowerCoherent δ L γBarB γBarE R₁ R₂ Rs) * 1 =
      (1 - sopLowerCoherent δ L γBarB γBarE R₁ R₂ Rs) * γBarE := by
    calc
      (1 - sopLowerCoherent δ L γBarB γBarE R₁ R₂ Rs) * 1
        = ((1 - sopLowerCoherent δ L γBarB γBarE R₁ R₂ Rs) / γBarE) * γBarE := by
          rw [mul_one, div_mul_cancel₀ _ hE.ne']
      _ = (1 - sopLowerCoherent δ L γBarB γBarE R₁ R₂ Rs) * γBarE := by rw [← hdiv]
  exact hE1 (mul_left_cancel₀ hpos.ne' hmul).symm

/-- Concrete benchmark witness showing that `sopLowerCoherentPaper` and `sopLowerCoherent`
disagree on `sectionIVChannel` at $\bar{\gamma}_B = 1$, $\bar{\gamma}_E = 1/100$, and
$R_s = 2^{4/5}$. -/
theorem sectionIV_sopLowerCoherentPaper_ne_sopLowerCoherent :
    sopLowerCoherentPaper sectionIVChannel.pathLossExp (sectionIVChannel.numElements : ℝ)
        1 (1 / 100) sectionIVChannel.innerRadius sectionIVChannel.outerRadius
        (secrecyRateRatio (4 / 5)) ≠
      sopLowerCoherent sectionIVChannel.pathLossExp (sectionIVChannel.numElements : ℝ)
        1 (1 / 100) sectionIVChannel.innerRadius sectionIVChannel.outerRadius
        (secrecyRateRatio (4 / 5)) := by
  have hpos := (RISWiretapChannel.positive_iff sectionIVChannel).mp sectionIVChannel_positive
  have hL : (0 : ℝ) < (sectionIVChannel.numElements : ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans_le hpos.2.2.2.2.2.2.2)
  exact sopLowerCoherentPaper_ne_sopLowerCoherent
    hpos.2.2.2.2.1 hL zero_lt_one (by norm_num) (by norm_num)
    hpos.2.2.2.2.2.1 hpos.2.2.2.2.2.2.1 (secrecyRateRatio_pos _)

/-- Joint verification of the coherent-phase secrecy metrics, integral derivations, and bounds on
the concrete benchmark channel `sectionIVChannel` ($d_{AR} = 1$, $d_{RB} = 4/5$, $R_1 = 1/10$,
$R_2 = 1$, $\delta = 37/10$, $L = 8$, $R_t = 4/5$). -/
theorem sectionIVChannel_coherentSecrecy_instantiation :
    let ch := sectionIVChannel
    let γBarB := avgSNR ch.transmitPower ch.noiseVariance ch.distAliceRIS ch.pathLossExp
    let γBarE := avgSNR ch.transmitPower ch.noiseVariance ch.distAliceRIS ch.pathLossExp
    let Rt : ℝ := 4 / 5
    let Rs := secrecyRateRatio Rt
    let W := secrecyRateShift Rt
    ch.Positive ∧
      sopLowerIntegral (cdfBobCoherent (ch.numElements : ℝ) γBarB)
          (pdfEveCoherent ch.pathLossExp (ch.numElements : ℝ) γBarE
            ch.innerRadius ch.outerRadius) Rs =
        sopLowerCoherent ch.pathLossExp (ch.numElements : ℝ) γBarB γBarE
          ch.innerRadius ch.outerRadius Rs ∧
      sopLowerCoherent ch.pathLossExp (ch.numElements : ℝ) γBarB γBarE
          ch.innerRadius ch.outerRadius Rs ≤
        sopIntegral (cdfBobCoherent (ch.numElements : ℝ) γBarB)
          (pdfEveCoherent ch.pathLossExp (ch.numElements : ℝ) γBarE
            ch.innerRadius ch.outerRadius) Rs W ∧
      sopLowerCoherent ch.pathLossExp (ch.numElements : ℝ) γBarB γBarE
          ch.innerRadius ch.outerRadius Rs < 1 ∧
      pnzIntegral (pdfBobCoherent (ch.numElements : ℝ) γBarB)
          (cdfEveCoherent ch.pathLossExp (ch.numElements : ℝ) γBarE
            ch.innerRadius ch.outerRadius) =
        pnzCoherent ch.pathLossExp (ch.numElements : ℝ) γBarB γBarE
          ch.innerRadius ch.outerRadius ∧
      0 < pnzCoherent ch.pathLossExp (ch.numElements : ℝ) γBarB γBarE
          ch.innerRadius ch.outerRadius := by
  dsimp only
  have hpos := (RISWiretapChannel.positive_iff sectionIVChannel).mp sectionIVChannel_positive
  rcases hpos with ⟨hP, hN₀, hd_AR, _, hδ, hR₁, hR, hL_nat⟩
  have hB : 0 < avgSNR sectionIVChannel.transmitPower sectionIVChannel.noiseVariance
      sectionIVChannel.distAliceRIS sectionIVChannel.pathLossExp :=
    avgSNR_pos sectionIVChannel.pathLossExp hP hN₀ hd_AR
  have hL : (0 : ℝ) < (sectionIVChannel.numElements : ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans_le hL_nat)
  have hRs : 0 < secrecyRateRatio (4 / 5 : ℝ) := secrecyRateRatio_pos _
  have hW : 0 ≤ secrecyRateShift (4 / 5 : ℝ) := secrecyRateShift_nonneg (by norm_num)
  refine ⟨sectionIVChannel_positive,
    prop_sopLowerCoherent_eq_sopLowerIntegral hδ hL hB hB hR₁ hR hRs,
    ?_,
    sopLowerCoherent_lt_one hδ hL hB hB hR₁ hR hRs,
    prop_pnzCoherent_eq_pnzIntegral hδ hL hB hB hR₁ hR,
    pnzCoherent_pos hδ hL hB hB hR₁ hR⟩
  rw [← prop_sopLowerCoherent_eq_sopLowerIntegral hδ hL hB hB hR₁ hR hRs,
    sopLowerIntegral_def, sopIntegral_def]
  refine setIntegral_mono_on ?_
    (integrableOn_cdfBobCoherent_mul_pdfEveCoherent hδ hL hB hB hR₁ hR hRs hW)
    measurableSet_Ioi fun γ (hγ : 0 < γ) ↦ ?_
  · simpa only [add_zero] using
      integrableOn_cdfBobCoherent_mul_pdfEveCoherent hδ hL hB hB hR₁ hR hRs le_rfl
  · exact mul_le_mul_of_nonneg_right
      (monotoneOn_cdfBobCoherent hL hB (mul_pos hRs hγ)
        (add_pos_of_pos_of_nonneg (mul_pos hRs hγ) hW) (le_add_of_nonneg_right hW))
      (pdfEveCoherent_nonneg hδ hL hB hR₁ hR hγ)

end Papers.arxiv_2202_05979

end
