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

public import PaperLib.Analysis.Contour.RectangularResidue
public import Papers.arxiv_2208_03199.TwoSolitonSuperposition

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Two-Soliton Contour Reduction, Asymptotics, and Strip Residue Formulas

Formalization of Appendix A of `arXiv:2208.03199v1` under standard Lean axioms: imaginary
periodicity `G(z + 2\pi i / k) = G(z)` and `W(z + 2\pi i / k) = W(z)`, linear-weight vertical
difference identity, exponential asymptotics as `x \to \pm\infty`, uniform horizontal-strip
exponential decay bounds, strip pole membership and injectivity, horizontal contour shift and
periodic-strip rectangular residue reduction, `2\pi` shift invariance in `\beta`, and `\beta \mapsto
-\beta` integral parity.

## Main declarations

- **Imaginary periodicity & linear-weight shift**:
  `twoSolitonMetricIntegrand_periodic`, `twoSolitonPotentialIntegrand_periodic`,
  `linearWeight_twoSolitonMetricIntegrand_sub`.
- **Exponential asymptotics & uniform strip decay**:
  `tendsto_exp_mul_twoSolitonMetricIntegrand_atTop`,
  `tendsto_exp_mul_twoSolitonMetricIntegrand_atBot`,
  `tendsto_exp_mul_twoSolitonPotentialIntegrand_atTop`,
  `tendsto_exp_mul_twoSolitonPotentialIntegrand_atBot`,
  `norm_twoSolitonMetricIntegrand_strip_le`, `norm_twoSolitonPotentialIntegrand_strip_le`.
- **Strip poles, horizontal shift & rectangular residue reduction**:
  `twoSolitonStripPole_mem_strip`, `twoSolitonStripPole_injective`,
  `integral_twoSolitonMetricIntegrand_eq_neg_mul_sum_image_residue`,
  `integral_twoSolitonPotentialIntegrand_eq_neg_mul_sum_image_residue`,
  `integral_twoSolitonMetricIntegrand_eq_neg_mul_sum_residue`,
  `integral_twoSolitonPotentialIntegrand_eq_neg_mul_sum_residue`.
- **Beta periodicity & parity**:
  `twoSolitonMetricIntegrand_add_two_pi_beta`, `twoSolitonPotentialIntegrand_add_two_pi_beta`,
  `integral_twoSolitonMetricIntegrand_neg_beta`,
  `integral_twoSolitonPotentialIntegrand_neg_beta`.

## Source correspondence

Corresponds to `NHModuli.tex` (`arXiv:2208.03199v1`):
- Appendix A (`NHModuli.tex:453-509`): , , ,
  –, .

## Formalization Notes

In Appendix A ( and , `NHModuli.tex:458, 506`), the asymptotic phase
sign as `x \to \pm\infty` is `e^{\mp 2 i \beta}` (and in `NHModuli.tex:487`, the vertical-edge
contour equality for `G` carries factor `-(2\pi i / k) \int G`); see
`README.md#formalization-notes` and `Papers/arxiv_2208_03199/Errata.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_03199

open Complex Filter MeasureTheory Set
open scoped Real Topology

/-! ### Periodicity, reflection symmetry & linear-weight shift -/

private lemma cosh_add_two_pi_I (w : ℂ) : cosh (w + 2 * (Real.pi : ℂ) * I) = cosh w :=
  cosh_periodic w

private lemma sinh_add_two_pi_I (w : ℂ) : sinh (w + 2 * (Real.pi : ℂ) * I) = sinh w :=
  sinh_periodic w

private lemma cosh_sub_add_two_pi_I (u w : ℂ) :
    cosh (u - (w + 2 * (Real.pi : ℂ) * I)) = cosh (u - w) := by
  rw [← cosh_neg, show -(u - (w + 2 * (Real.pi : ℂ) * I)) =
    (-(u - w)) + 2 * (Real.pi : ℂ) * I by ring, cosh_add_two_pi_I, cosh_neg]

private lemma cosh_add_add_two_pi_I (u w : ℂ) :
    cosh (u + (w + 2 * (Real.pi : ℂ) * I)) = cosh (u + w) := by
  rw [show u + (w + 2 * (Real.pi : ℂ) * I) = (u + w) + 2 * (Real.pi : ℂ) * I by ring,
    cosh_add_two_pi_I]

private lemma arg_shift_two_pi_I {k β : ℝ} (hk : k ≠ 0) (z : ℂ) :
    (k : ℂ) * (z + 2 * (Real.pi : ℂ) * I / (k : ℂ)) + I * (β : ℂ) =
      ((k : ℂ) * z + I * (β : ℂ)) + 2 * (Real.pi : ℂ) * I := by
  field_simp [ofReal_ne_zero.mpr hk]; ring

/-- Imaginary periodicity `G(z + 2\pi i / k) = G(z)` (, `NHModuli.tex:458`). -/
theorem twoSolitonMetricIntegrand_periodic {u k β : ℝ} (hk : k ≠ 0) (z : ℂ) :
    twoSolitonMetricIntegrand u k β (z + 2 * (Real.pi : ℂ) * I / (k : ℂ)) =
      twoSolitonMetricIntegrand u k β z := by
  simp only [twoSolitonMetricIntegrand_apply, arg_shift_two_pi_I hk z,
    cosh_add_two_pi_I, cosh_sub_add_two_pi_I, cosh_add_add_two_pi_I]

/-- Imaginary periodicity `W(z + 2\pi i / k) = W(z)` (, `NHModuli.tex:506`). -/
theorem twoSolitonPotentialIntegrand_periodic {u k β : ℝ} (hk : k ≠ 0) (z : ℂ) :
    twoSolitonPotentialIntegrand u k β (z + 2 * (Real.pi : ℂ) * I / (k : ℂ)) =
      twoSolitonPotentialIntegrand u k β z := by
  simp only [twoSolitonPotentialIntegrand_apply, arg_shift_two_pi_I hk z,
    cosh_add_two_pi_I, sinh_add_two_pi_I, cosh_sub_add_two_pi_I, cosh_add_add_two_pi_I]

/-- Linear-weight difference identity `\tilde{G}(z - i\pi/k) - \tilde{G}(z + i\pi/k) =
-(2\pi i/k) G(z - i\pi/k)` (`NHModuli.tex:462`). -/
theorem linearWeight_twoSolitonMetricIntegrand_sub {u k β : ℝ} (hk : k ≠ 0) (z : ℂ) :
    let gt : ℂ → ℂ := fun w ↦ w * twoSolitonMetricIntegrand u k β w
    gt (z - (Real.pi : ℂ) * I / (k : ℂ)) - gt (z + (Real.pi : ℂ) * I / (k : ℂ)) =
      -(2 * (Real.pi : ℂ) * I / (k : ℂ)) *
        twoSolitonMetricIntegrand u k β (z - (Real.pi : ℂ) * I / (k : ℂ)) := by
  dsimp only
  rw [show z + (Real.pi : ℂ) * I / (k : ℂ) =
      (z - (Real.pi : ℂ) * I / (k : ℂ)) + 2 * (Real.pi : ℂ) * I / (k : ℂ) by ring,
    twoSolitonMetricIntegrand_periodic hk]; ring

private def metricNum (u : ℝ) (w : ℂ) : ℂ :=
  36 * (Real.sinh u : ℂ) ^ 2 * ((Real.cosh u : ℂ) * cosh w + cosh w ^ 2 + 1) ^ 2

private def potentialNum (u k : ℝ) (w : ℂ) : ℂ :=
  18 * (k : ℂ) ^ 2 * sinh w ^ 2 * (1 + (Real.cosh u : ℂ) * ((Real.cosh u : ℂ) + cosh w)) ^ 2 +
    (27 / 2 : ℂ) * (1 + 2 * (Real.cosh u : ℂ) * cosh w) ^ 2 *
      (2 + ((Real.cosh u : ℂ) + cosh w) ^ 2)

private def kernelOf (N : ℂ → ℂ) (u : ℝ) (w : ℂ) : ℂ :=
  N w / ((2 + cosh ((u : ℂ) - w)) ^ 2 * ((Real.cosh u : ℂ) - cosh w) ^ 2 *
    (2 + cosh ((u : ℂ) + w)) ^ 2)

private lemma twoSolitonMetricIntegrand_eq_div (u k β : ℝ) (z : ℂ) :
    twoSolitonMetricIntegrand u k β z =
      metricNum u ((k : ℂ) * z + I * (β : ℂ)) / twoSolitonDenomFactor u k β z ^ 2 := by
  rw [twoSolitonMetricIntegrand_apply, twoSolitonDenomFactor_apply]; dsimp only [metricNum]; ring

private lemma twoSolitonPotentialIntegrand_eq_div (u k β : ℝ) (z : ℂ) :
    twoSolitonPotentialIntegrand u k β z =
      potentialNum u k ((k : ℂ) * z + I * (β : ℂ)) / twoSolitonDenomFactor u k β z ^ 2 := by
  rw [twoSolitonPotentialIntegrand_apply, twoSolitonDenomFactor_apply]
  dsimp only [potentialNum]; ring

private lemma kernelOf_metricNum (u k β : ℝ) (z : ℂ) :
    kernelOf (metricNum u) u ((k : ℂ) * z + I * (β : ℂ)) = twoSolitonMetricIntegrand u k β z := by
  rw [twoSolitonMetricIntegrand_apply]; rfl

private lemma kernelOf_potentialNum (u k β : ℝ) (z : ℂ) :
    kernelOf (potentialNum u k) u ((k : ℂ) * z + I * (β : ℂ)) =
      twoSolitonPotentialIntegrand u k β z := by
  rw [twoSolitonPotentialIntegrand_apply]; rfl

private lemma twoSolitonDenomFactor_neg_beta_neg (u k β : ℝ) (z : ℂ) :
    twoSolitonDenomFactor u k (-β) (-z) = twoSolitonDenomFactor u k β z := by
  have hw : (k : ℂ) * (-z) + I * ((-β : ℝ) : ℂ) = -((k : ℂ) * z + I * (β : ℂ)) := by
    push_cast; ring
  simp only [twoSolitonDenomFactor_apply, hw, cosh_neg, sub_neg_eq_add, ← sub_eq_add_neg]; ring

private lemma metricNum_even (u : ℝ) (w : ℂ) : metricNum u (-w) = metricNum u w := by
  simp only [metricNum, cosh_neg]

private lemma potentialNum_even (u k : ℝ) (w : ℂ) : potentialNum u k (-w) = potentialNum u k w := by
  simp only [potentialNum, cosh_neg, sinh_neg, neg_sq]

private lemma twoSolitonMetricIntegrand_neg_beta_neg (u k β : ℝ) (z : ℂ) :
    twoSolitonMetricIntegrand u k (-β) (-z) = twoSolitonMetricIntegrand u k β z := by
  rw [twoSolitonMetricIntegrand_eq_div, twoSolitonMetricIntegrand_eq_div,
    show (k : ℂ) * (-z) + Complex.I * ((-β : ℝ) : ℂ) = -((k : ℂ) * z + Complex.I * (β : ℂ)) by
      push_cast; ring, metricNum_even, twoSolitonDenomFactor_neg_beta_neg]

private lemma twoSolitonPotentialIntegrand_neg_beta_neg (u k β : ℝ) (z : ℂ) :
    twoSolitonPotentialIntegrand u k (-β) (-z) = twoSolitonPotentialIntegrand u k β z := by
  rw [twoSolitonPotentialIntegrand_eq_div, twoSolitonPotentialIntegrand_eq_div,
    show (k : ℂ) * (-z) + Complex.I * ((-β : ℝ) : ℂ) = -((k : ℂ) * z + Complex.I * (β : ℂ)) by
      push_cast; ring, potentialNum_even, twoSolitonDenomFactor_neg_beta_neg]

/-! ### Exponential asymptotics & uniform strip decay -/

private lemma tendsto_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun x : ℝ ↦ Real.exp (-a * x)) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp
    ((Filter.Tendsto.atTop_mul_const_of_neg (neg_lt_zero.mpr ha) tendsto_id).congr
      fun x ↦ by dsimp only [id_eq]; ring)

private lemma tendsto_neg_exp_atTop (k : ℝ) (hk : 0 < k) :
    Filter.Tendsto (fun x : ℝ ↦ Complex.exp (-((k * x : ℝ) : ℂ))) Filter.atTop (nhds 0) :=
  (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_exp_neg_mul_atTop hk)).congr
    fun x ↦ by simp [Complex.ofReal_exp]

private lemma tendsto_exp_mul_sinh_add_mul_I (k β y : ℝ) (hk : 0 < k) :
    Tendsto
      (fun x : ℝ ↦ exp (-((k * x : ℝ) : ℂ)) *
        sinh ((k : ℂ) * ((x : ℂ) + (y : ℂ) * I) + I * (β : ℂ)))
      atTop (nhds ((1 / 2 : ℂ) * exp (I * ((k * y + β : ℝ) : ℂ)))) := by
  have heq : (fun x : ℝ ↦ exp (-((k * x : ℝ) : ℂ)) *
      sinh ((k : ℂ) * ((x : ℂ) + (y : ℂ) * I) + I * (β : ℂ))) =
      fun x : ℝ ↦ (1 / 2 : ℂ) * exp (I * ((k * y + β : ℝ) : ℂ)) -
        (1 / 2 : ℂ) * exp (-I * ((k * y + β : ℝ) : ℂ)) * ((Real.exp (-2 * k * x) : ℝ) : ℂ) := by
    ext x
    have hsinh : ∀ z : ℂ, sinh z = (exp z - exp (-z)) / 2 := fun z ↦ by
      linear_combination (cosh_add_sinh z - cosh_sub_sinh z) / 2
    have hexp2 : ((Real.exp (-2 * k * x) : ℝ) : ℂ) =
        exp (-((k * x : ℝ) : ℂ)) * exp (-((k * x : ℝ) : ℂ)) := by
      rw [← exp_add, ofReal_exp]; push_cast; congr 1; ring
    rw [show (k : ℂ) * ((x : ℂ) + (y : ℂ) * I) + I * (β : ℂ) =
        ((k * x : ℝ) : ℂ) + I * ((k * y + β : ℝ) : ℂ) by push_cast; ring, hsinh, exp_add,
      show -(((k * x : ℝ) : ℂ) + I * ((k * y + β : ℝ) : ℂ)) =
        -((k * x : ℝ) : ℂ) + -I * ((k * y + β : ℝ) : ℂ) by ring, exp_add, hexp2, exp_neg]
    field_simp [exp_ne_zero ((k * x : ℝ) : ℂ)]
  have hlim : Tendsto (fun x : ℝ ↦ ((Real.exp (-2 * k * x) : ℝ) : ℂ)) atTop (nhds 0) :=
    (continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_exp_neg_mul_atTop (by linarith : 0 < 2 * k))).congr fun x ↦ by
        dsimp only [Function.comp_def]; rw [show -(2 * k) * x = -2 * k * x by ring]
  rw [heq]; simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hlim)

private lemma tendsto_neg_exp_mul_cosh_atTop (k β : ℝ) (hk : 0 < k) :
    Tendsto (fun x : ℝ ↦ exp (-((k * x : ℝ) : ℂ)) * cosh ((k : ℂ) * (x : ℂ) + I * (β : ℂ)))
      atTop (nhds ((1 / 2 : ℂ) * exp (I * (β : ℂ)))) := by
  simpa using tendsto_exp_mul_cosh_add_mul_I k β 0 hk

private lemma tendsto_neg_exp_mul_sinh_atTop (k β : ℝ) (hk : 0 < k) :
    Tendsto (fun x : ℝ ↦ exp (-((k * x : ℝ) : ℂ)) * sinh ((k : ℂ) * (x : ℂ) + I * (β : ℂ)))
      atTop (nhds ((1 / 2 : ℂ) * exp (I * (β : ℂ)))) := by
  simpa using tendsto_exp_mul_sinh_add_mul_I k β 0 hk

private lemma tendsto_denomFactor_atTop (u k β : ℝ) (hk : 0 < k) :
    Tendsto
      (fun x : ℝ ↦ exp (-3 * ((k * x : ℝ) : ℂ)) * twoSolitonDenomFactor u k β (x : ℂ))
      atTop (nhds (-(1 / 8 : ℂ) * exp (3 * I * (β : ℂ)))) := by
  let L₀ : ℂ := (1 / 2 : ℂ) * exp (I * (β : ℂ))
  have he0 := tendsto_neg_exp_atTop k hk
  have hc : Tendsto
      (fun x : ℝ ↦ exp (-((k * x : ℝ) : ℂ)) * cosh ((k : ℂ) * (x : ℂ) + I * (β : ℂ)))
      atTop (nhds L₀) := tendsto_neg_exp_mul_cosh_atTop k β hk
  have hs : Tendsto
      (fun x : ℝ ↦ exp (-((k * x : ℝ) : ℂ)) * sinh ((k : ℂ) * (x : ℂ) + I * (β : ℂ)))
      atTop (nhds L₀) := tendsto_neg_exp_mul_sinh_atTop k β hk
  have hm : Tendsto
      (fun x : ℝ ↦ exp (-((k * x : ℝ) : ℂ)) *
        (2 + cosh ((u : ℂ) - ((k : ℂ) * (x : ℂ) + I * (β : ℂ)))))
      atTop (nhds (L₀ * ((Real.cosh u : ℂ) - (Real.sinh u : ℂ)))) := by
    refine (((he0.const_mul 2).add (hc.const_mul (Real.cosh u : ℂ))).sub
      (hs.const_mul (Real.sinh u : ℂ))).congr (fun x ↦ ?_) |>.trans_eq (congrArg nhds (by ring))
    rw [cosh_sub (u : ℂ) ((k : ℂ) * (x : ℂ) + I * (β : ℂ)), ofReal_cosh, ofReal_sinh]; ring
  have hmid : Tendsto
      (fun x : ℝ ↦ exp (-((k * x : ℝ) : ℂ)) *
        ((Real.cosh u : ℂ) - cosh ((k : ℂ) * (x : ℂ) + I * (β : ℂ))))
      atTop (nhds (-L₀)) := by
    refine ((he0.const_mul (Real.cosh u : ℂ)).sub hc).congr (fun x ↦ by ring) |>.trans_eq
      (congrArg nhds (by ring))
  have hp : Tendsto
      (fun x : ℝ ↦ exp (-((k * x : ℝ) : ℂ)) *
        (2 + cosh ((u : ℂ) + ((k : ℂ) * (x : ℂ) + I * (β : ℂ)))))
      atTop (nhds (L₀ * ((Real.cosh u : ℂ) + (Real.sinh u : ℂ)))) := by
    refine (((he0.const_mul 2).add (hc.const_mul (Real.cosh u : ℂ))).add
      (hs.const_mul (Real.sinh u : ℂ))).congr (fun x ↦ ?_) |>.trans_eq (congrArg nhds (by ring))
    rw [cosh_add (u : ℂ) ((k : ℂ) * (x : ℂ) + I * (β : ℂ)), ofReal_cosh, ofReal_sinh]; ring
  have hcs : (Real.cosh u : ℂ) ^ 2 - (Real.sinh u : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq u
  have hexp3 : exp (I * (β : ℂ)) ^ 3 = exp (3 * I * (β : ℂ)) := by
    rw [← exp_nat_mul]; push_cast; congr 1; ring
  refine ((hm.mul hmid).mul hp).congr (fun x ↦ ?_) |>.trans_eq (congrArg nhds ?_)
  · rw [show exp (-3 * ((k * x : ℝ) : ℂ)) =
        exp (-((k * x : ℝ) : ℂ)) * exp (-((k * x : ℝ) : ℂ)) * exp (-((k * x : ℝ) : ℂ)) by
      rw [← exp_add, ← exp_add]; congr 1; ring, twoSolitonDenomFactor_apply]; ring
  · dsimp only [L₀]
    linear_combination -(1 / 8 : ℂ) * exp (I * (β : ℂ)) ^ 3 * hcs - (1 / 8 : ℂ) * hexp3

private lemma tendsto_exp_two_mul_div_denom_sq {u k β : ℝ} (hk : 0 < k)
    {N : ℂ → ℂ} {A : ℂ}
    (hN : Tendsto
      (fun x : ℝ ↦ exp (-4 * ((k * x : ℝ) : ℂ)) * N ((k : ℂ) * (x : ℂ) + I * (β : ℂ)))
      atTop (nhds (A * ((1 / 2 : ℂ) * exp (I * (β : ℂ))) ^ 4))) :
    Tendsto
      (fun x : ℝ ↦ exp ((2 * k * x : ℝ) : ℂ) *
        (N ((k : ℂ) * (x : ℂ) + I * (β : ℂ)) / twoSolitonDenomFactor u k β (x : ℂ) ^ 2))
      atTop (nhds (4 * A * exp (-2 * I * (β : ℂ)))) := by
  have hdiv := hN.div ((tendsto_denomFactor_atTop u k β hk).pow 2)
    (pow_ne_zero 2 (mul_ne_zero (by norm_num) (exp_ne_zero _)))
  have h4 : exp (I * (β : ℂ)) ^ 4 = exp (4 * I * (β : ℂ)) := by
    rw [← exp_nat_mul]; push_cast; congr 1; ring
  have h6 : exp (3 * I * (β : ℂ)) ^ 2 = exp (6 * I * (β : ℂ)) := by
    rw [← exp_nat_mul]; push_cast; congr 1; ring
  have hexp : exp (4 * I * (β : ℂ)) / exp (6 * I * (β : ℂ)) = exp (-2 * I * (β : ℂ)) := by
    rw [← exp_sub]; congr 1; ring
  refine hdiv.congr (fun x ↦ ?_) |>.trans_eq (congrArg nhds ?_)
  · have he : exp (-4 * ((k * x : ℝ) : ℂ)) / exp (-3 * ((k * x : ℝ) : ℂ)) ^ 2 =
        exp ((2 * k * x : ℝ) : ℂ) := by
      rw [← exp_nat_mul, ← exp_sub]; push_cast; congr 1; ring
    rw [Pi.div_apply, mul_pow, ← div_mul_div_comm, he]
  · calc A * ((1 / 2 : ℂ) * exp (I * (β : ℂ))) ^ 4 / (-(1 / 8 : ℂ) * exp (3 * I * (β : ℂ))) ^ 2
        = A * ((1 / 2 : ℂ) ^ 4 / (-(1 / 8 : ℂ)) ^ 2) *
            (exp (4 * I * (β : ℂ)) / exp (6 * I * (β : ℂ))) := by
          rw [mul_pow, mul_pow, h4, h6]; ring
      _ = 4 * A * exp (-2 * I * (β : ℂ)) := by
          rw [hexp, show ((1 / 2 : ℂ) ^ 4 / (-(1 / 8 : ℂ)) ^ 2) = 4 by norm_num]; ring

/-- Exponential asymptotic of `G(x)` as `x → +∞` (`k > 0`) matching repaired
(`NHModuli.tex:458`). -/
theorem tendsto_exp_mul_twoSolitonMetricIntegrand_atTop (u k β : ℝ) (hk : 0 < k) :
    Tendsto
      (fun x : ℝ ↦ exp ((2 * k * x : ℝ) : ℂ) * twoSolitonMetricIntegrand u k β (x : ℂ))
      atTop (nhds (144 * (Real.sinh u : ℂ) ^ 2 * exp (-2 * I * (β : ℂ)))) := by
  have he0 := tendsto_neg_exp_atTop k hk
  have hc := tendsto_neg_exp_mul_cosh_atTop k β hk
  have hnum : Tendsto
      (fun x : ℝ ↦ exp (-4 * ((k * x : ℝ) : ℂ)) * metricNum u ((k : ℂ) * (x : ℂ) + I * (β : ℂ)))
      atTop (nhds (36 * (Real.sinh u : ℂ) ^ 2 * ((1 / 2 : ℂ) * exp (I * (β : ℂ))) ^ 4)) := by
    refine (((((he0.mul hc).const_mul (Real.cosh u : ℂ)).add (hc.pow 2)).add (he0.pow 2)).pow 2
        |>.const_mul (36 * (Real.sinh u : ℂ) ^ 2)).congr (fun x ↦ ?_)
        |>.trans_eq (congrArg nhds (by ring))
    have he4 : exp (-4 * ((k * x : ℝ) : ℂ)) = exp (-((k * x : ℝ) : ℂ)) ^ 4 := by
      rw [← exp_nat_mul]; push_cast; congr 1; ring
    rw [he4]; dsimp only [metricNum]; ring
  exact ((tendsto_exp_two_mul_div_denom_sq (u := u) hk hnum).congr
    fun x ↦ by rw [← twoSolitonMetricIntegrand_eq_div]).trans_eq (congrArg nhds (by ring))

/-- Exponential asymptotic of `G(x)` as `x → -∞` (`k > 0`) matching repaired
(`NHModuli.tex:458`). -/
theorem tendsto_exp_mul_twoSolitonMetricIntegrand_atBot (u k β : ℝ) (hk : 0 < k) :
    Tendsto
      (fun x : ℝ ↦ exp ((-2 * k * x : ℝ) : ℂ) * twoSolitonMetricIntegrand u k β (x : ℂ))
      atBot (nhds (144 * (Real.sinh u : ℂ) ^ 2 * exp (2 * I * (β : ℂ)))) := by
  have h := (tendsto_exp_mul_twoSolitonMetricIntegrand_atTop u k (-β) hk).comp
    tendsto_neg_atBot_atTop
  refine (h.congr fun x ↦ ?_).trans_eq ?_
  · simp only [Function.comp_def, ofReal_neg, show 2 * k * (-x) = -2 * k * x by ring,
      twoSolitonMetricIntegrand_neg_beta_neg]
  · rw [ofReal_neg, show -2 * I * -(β : ℂ) = 2 * I * (β : ℂ) by ring]

/-- Exponential asymptotic of `W(x)` as `x → +∞` (`k > 0`) matching repaired
(`NHModuli.tex:506`). -/
theorem tendsto_exp_mul_twoSolitonPotentialIntegrand_atTop (u k β : ℝ) (hk : 0 < k) :
    Tendsto
      (fun x : ℝ ↦ exp ((2 * k * x : ℝ) : ℂ) * twoSolitonPotentialIntegrand u k β (x : ℂ))
      atTop (nhds (72 * ((k : ℂ) ^ 2 + 3) * (Real.cosh u : ℂ) ^ 2 * exp (-2 * I * (β : ℂ)))) := by
  have he0 := tendsto_neg_exp_atTop k hk
  have hc := tendsto_neg_exp_mul_cosh_atTop k β hk
  have hs := tendsto_neg_exp_mul_sinh_atTop k β hk
  let L₀ : ℂ := (1 / 2 : ℂ) * exp (I * (β : ℂ))
  have hA := (he0.const_mul (1 + (Real.cosh u : ℂ) ^ 2)).add (hc.const_mul (Real.cosh u : ℂ))
  have hB := he0.add (hc.const_mul (2 * (Real.cosh u : ℂ)))
  have hC := ((he0.pow 2).const_mul 2).add (((he0.const_mul (Real.cosh u : ℂ)).add hc).pow 2)
  rw [show (1 + (Real.cosh u : ℂ) ^ 2) * 0 + (Real.cosh u : ℂ) * L₀ =
    (Real.cosh u : ℂ) * L₀ by ring] at hA
  rw [show (0 : ℂ) + 2 * (Real.cosh u : ℂ) * L₀ = 2 * (Real.cosh u : ℂ) * L₀ by ring] at hB
  rw [show (2 : ℂ) * 0 ^ 2 + ((Real.cosh u : ℂ) * 0 + L₀) ^ 2 = L₀ ^ 2 by ring] at hC
  have hnum : Tendsto
      (fun x : ℝ ↦ exp (-4 * ((k * x : ℝ) : ℂ)) *
        potentialNum u k ((k : ℂ) * (x : ℂ) + I * (β : ℂ)))
      atTop (nhds (18 * ((k : ℂ) ^ 2 + 3) * (Real.cosh u : ℂ) ^ 2 * L₀ ^ 4)) := by
    refine ((((hs.pow 2).const_mul (18 * (k : ℂ) ^ 2)).mul (hA.pow 2)).add
        (((hB.pow 2).const_mul (27 / 2 : ℂ)).mul hC)).congr (fun x ↦ ?_)
        |>.trans_eq (congrArg nhds (by ring))
    have he4 : exp (-4 * ((k * x : ℝ) : ℂ)) = exp (-((k * x : ℝ) : ℂ)) ^ 4 := by
      rw [← exp_nat_mul]; push_cast; congr 1; ring
    rw [he4]; dsimp only [potentialNum]; ring
  exact ((tendsto_exp_two_mul_div_denom_sq (u := u) hk hnum).congr
    fun x ↦ by rw [← twoSolitonPotentialIntegrand_eq_div]).trans_eq (congrArg nhds (by ring))

/-- Exponential asymptotic of `W(x)` as `x → -∞` (`k > 0`) matching repaired
(`NHModuli.tex:506`). -/
theorem tendsto_exp_mul_twoSolitonPotentialIntegrand_atBot (u k β : ℝ) (hk : 0 < k) :
    Tendsto
      (fun x : ℝ ↦ exp ((-2 * k * x : ℝ) : ℂ) * twoSolitonPotentialIntegrand u k β (x : ℂ))
      atBot (nhds (72 * ((k : ℂ) ^ 2 + 3) * (Real.cosh u : ℂ) ^ 2 * exp (2 * I * (β : ℂ)))) := by
  have h := (tendsto_exp_mul_twoSolitonPotentialIntegrand_atTop u k (-β) hk).comp
    tendsto_neg_atBot_atTop
  refine (h.congr fun x ↦ ?_).trans_eq ?_
  · simp only [Function.comp_def, ofReal_neg, show 2 * k * (-x) = -2 * k * x by ring,
      twoSolitonPotentialIntegrand_neg_beta_neg]
  · rw [ofReal_neg, show -2 * I * -(β : ℂ) = 2 * I * (β : ℂ) by ring]

private lemma norm_cosh_ofReal_add_I_mul_ofReal {a b : ℝ} (ha : 0 ≤ a) :
    ‖cosh ((a : ℂ) + I * (b : ℂ))‖ ≤ Real.exp a := by
  set z : ℂ := (a : ℂ) + I * (b : ℂ)
  have h : 2 * cosh z = exp z + exp (-z) := by
    linear_combination cosh_add_sinh z + cosh_sub_sinh z
  have hnorm : 2 * ‖cosh z‖ = ‖exp z + exp (-z)‖ := by rw [← h, norm_mul, Complex.norm_ofNat]
  have h1 : ‖exp z‖ = Real.exp a := by rw [norm_exp]; simp [z]
  have h2 : ‖exp (-z)‖ = Real.exp (-a) := by rw [norm_exp]; simp [z]
  linarith [norm_add_le (exp z) (exp (-z)), Real.exp_le_exp.mpr (by linarith : -a ≤ a)]

private lemma norm_sinh_ofReal_add_I_mul_ofReal {a b : ℝ} (ha : 0 ≤ a) :
    ‖sinh ((a : ℂ) + I * (b : ℂ))‖ ≤ Real.exp a := by
  set z : ℂ := (a : ℂ) + I * (b : ℂ)
  have h : 2 * sinh z = exp z - exp (-z) := by
    linear_combination cosh_add_sinh z - cosh_sub_sinh z
  have hnorm : 2 * ‖sinh z‖ = ‖exp z - exp (-z)‖ := by rw [← h, norm_mul, Complex.norm_ofNat]
  have h1 : ‖exp z‖ = Real.exp a := by rw [norm_exp]; simp [z]
  have h2 : ‖exp (-z)‖ = Real.exp (-a) := by rw [norm_exp]; simp [z]
  linarith [norm_sub_le (exp z) (exp (-z)), Real.exp_le_exp.mpr (by linarith : -a ≤ a)]

private lemma norm_add_cosh_ge_exp_div_four {a b M : ℝ} (hM : 0 ≤ M)
    (he : 4 * (M + 1) ≤ Real.exp a) (c : ℂ) (hc : ‖c‖ ≤ M) :
    Real.exp a / 4 ≤ ‖c + Complex.cosh ((a : ℂ) + Complex.I * (b : ℂ))‖ := by
  set z : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
  have hexp_inv : Real.exp (-a) ≤ 1 := by
    rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ (by linarith)
  have hnorm_e : Real.exp a ≤ 2 * ‖Complex.cosh z‖ + Real.exp (-a) := by
    rw [show Real.exp a = ‖Complex.exp z‖ by rw [Complex.norm_exp]; simp [z],
      show Complex.exp z = 2 * Complex.cosh z - Complex.exp (-z) by
        linear_combination -(Complex.cosh_add_sinh z + Complex.cosh_sub_sinh z)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_exp]; simp [z]
  have htri : ‖Complex.cosh z‖ ≤ ‖c + Complex.cosh z‖ + ‖c‖ :=
    calc ‖Complex.cosh z‖ = ‖(c + Complex.cosh z) - c‖ := by ring_nf
      _ ≤ ‖c + Complex.cosh z‖ + ‖c‖ := norm_sub_le _ _
  linarith

private noncomputable def stripRadius (u k : ℝ) : ℝ :=
  Real.log (max (4 * (Real.cosh u + 1)) (max (12 * Real.exp u) (12 * Real.exp (-u)))) / k

private lemma stripRadius_nonneg {u k : ℝ} (hk : 0 < k) : 0 ≤ stripRadius u k :=
  div_nonneg (Real.log_nonneg (by
    linarith [Real.cosh_pos u, le_max_left (4 * (Real.cosh u + 1))
      (max (12 * Real.exp u) (12 * Real.exp (-u)))])) hk.le

private lemma norm_twoSolitonDenomFactor_sq_strip_ge {u k β x y : ℝ} (hk : 0 < k)
    (hx : stripRadius u k ≤ x) :
    Real.exp (6 * k * x) / 4096 ≤
      ‖(twoSolitonDenomFactor u k β ((x : ℂ) + (y : ℂ) * I)) ^ 2‖ := by
  set B₁ : ℝ := max (4 * (Real.cosh u + 1)) (max (12 * Real.exp u) (12 * Real.exp (-u)))
  have hB1 : 4 * (Real.cosh u + 1) ≤ B₁ := le_max_left _ _
  have hB2 : 12 * Real.exp u ≤ B₁ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB3 : 12 * Real.exp (-u) ≤ B₁ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hexp_kx : B₁ ≤ Real.exp (k * x) := by
    rw [← Real.exp_log (lt_of_lt_of_le (by positivity) hB1)]
    exact Real.exp_le_exp.mpr ((div_le_iff₀' hk).mp hx)
  set w : ℂ := (k : ℂ) * ((x : ℂ) + (y : ℂ) * I) + I * (β : ℂ)
  have hw : w = ((k * x : ℝ) : ℂ) + I * ((k * y + β : ℝ) : ℂ) := by
    dsimp only [w]; push_cast; ring
  have h1 : Real.exp (k * x - u) / 4 ≤ ‖2 + cosh ((u : ℂ) - w)‖ := by
    rw [show (u : ℂ) - w = -(((k * x - u : ℝ) : ℂ) + I * ((k * y + β : ℝ) : ℂ)) by
      rw [hw]; push_cast; ring, cosh_neg]
    refine norm_add_cosh_ge_exp_div_four (by norm_num : (0 : ℝ) ≤ 2) ?_ 2 (by norm_num)
    have h12 : 12 ≤ Real.exp (k * x - u) := by
      calc 12 = (12 * Real.exp u) * Real.exp (-u) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ Real.exp (k * x) * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right (hB2.trans hexp_kx) (Real.exp_pos _).le
        _ = Real.exp (k * x - u) := by rw [sub_eq_add_neg, Real.exp_add]
    linarith
  have h2 : Real.exp (k * x) / 4 ≤ ‖(Real.cosh u : ℂ) - cosh w‖ := by
    rw [show ‖(Real.cosh u : ℂ) - cosh w‖ = ‖(-(Real.cosh u : ℂ)) + cosh w‖ by
      rw [← norm_neg ((Real.cosh u : ℂ) - cosh w)]; congr 1; ring, hw]
    refine norm_add_cosh_ge_exp_div_four (Real.cosh_pos u).le (hB1.trans hexp_kx) _ ?_
    simp only [norm_neg, norm_real, Real.norm_of_nonneg (Real.cosh_pos u).le, le_refl]
  have h3 : Real.exp (k * x + u) / 4 ≤ ‖2 + cosh ((u : ℂ) + w)‖ := by
    rw [show (u : ℂ) + w = ((k * x + u : ℝ) : ℂ) + I * ((k * y + β : ℝ) : ℂ) by
      rw [hw]; push_cast; ring]
    refine norm_add_cosh_ge_exp_div_four (by norm_num : (0 : ℝ) ≤ 2) ?_ 2 (by norm_num)
    have h12 : 12 ≤ Real.exp (k * x + u) := by
      calc 12 = (12 * Real.exp (-u)) * Real.exp u := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ Real.exp (k * x) * Real.exp u :=
            mul_le_mul_of_nonneg_right (hB3.trans hexp_kx) (Real.exp_pos _).le
        _ = Real.exp (k * x + u) := by rw [← Real.exp_add]
    linarith
  have hden1 : Real.exp (3 * k * x) / 64 ≤
      ‖twoSolitonDenomFactor u k β ((x : ℂ) + (y : ℂ) * I)‖ := by
    rw [show Real.exp (3 * k * x) / 64 =
        (Real.exp (k * x - u) / 4) * (Real.exp (k * x) / 4) * (Real.exp (k * x + u) / 4) by
      rw [show Real.exp (3 * k * x) = Real.exp (k * x - u) * Real.exp (k * x) *
        Real.exp (k * x + u) by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]; ring,
      twoSolitonDenomFactor_apply, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity)
      (by positivity)
  rw [norm_pow]
  calc Real.exp (6 * k * x) / 4096 = (Real.exp (3 * k * x) / 64) ^ 2 := by
        rw [div_pow, show Real.exp (3 * k * x) ^ 2 = Real.exp (6 * k * x) by
          rw [sq, ← Real.exp_add]; congr 1; ring]; norm_num
    _ ≤ _ := by gcongr

private lemma strip_decay_div_denom_sq {N : ℂ → ℂ} {u k β C₀ : ℝ} (hk : 0 < k) (hC₀ : 0 ≤ C₀)
    (hNeven : ∀ w : ℂ, N (-w) = N w)
    (hN : ∀ (β' x y : ℝ), stripRadius u k ≤ x →
      ‖N ((k : ℂ) * ((x : ℂ) + (y : ℂ) * I) + I * (β' : ℂ))‖ ≤ C₀ * Real.exp (4 * k * x)) :
    ∃ R₀ C : ℝ, 0 ≤ R₀ ∧ 0 ≤ C ∧ ∀ x y : ℝ, R₀ ≤ |x| →
      ‖N ((k : ℂ) * ((x : ℂ) + (y : ℂ) * I) + I * (β : ℂ)) /
          twoSolitonDenomFactor u k β ((x : ℂ) + (y : ℂ) * I) ^ 2‖ ≤
        C * Real.exp (-2 * k * |x|) := by
  refine ⟨stripRadius u k, 4096 * C₀, stripRadius_nonneg hk, by positivity, ?_⟩
  have hpos : ∀ (β' x y : ℝ), stripRadius u k ≤ x →
      ‖N ((k : ℂ) * ((x : ℂ) + (y : ℂ) * I) + I * (β' : ℂ)) /
          twoSolitonDenomFactor u k β' ((x : ℂ) + (y : ℂ) * I) ^ 2‖ ≤
        (4096 * C₀) * Real.exp (-2 * k * x) := fun β' x y hx ↦ by
    rw [norm_div]
    calc _ ≤ (C₀ * Real.exp (4 * k * x)) / (Real.exp (6 * k * x) / 4096) :=
          div_le_div₀ (by positivity) (hN β' x y hx) (by positivity)
            (norm_twoSolitonDenomFactor_sq_strip_ge hk hx)
      _ = (4096 * C₀) * Real.exp (-2 * k * x) := by
          rw [show Real.exp (-2 * k * x) = Real.exp (4 * k * x) / Real.exp (6 * k * x) by
            rw [← Real.exp_sub]; congr 1; ring]; ring
  intro x y hx
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx ⊢; exact hpos β x y hx
  · rw [abs_of_nonpos hx0] at hx ⊢
    have hbound := hpos (-β) (-x) (-y) hx
    rw [show (k : ℂ) * (((-x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) + I * ((-β : ℝ) : ℂ) =
        -((k : ℂ) * ((x : ℂ) + (y : ℂ) * I) + I * (β : ℂ)) by push_cast; ring, hNeven,
      show twoSolitonDenomFactor u k (-β) (((-x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) =
          twoSolitonDenomFactor u k β ((x : ℂ) + (y : ℂ) * I) by
        rw [show ((-x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I = -((x : ℂ) + (y : ℂ) * I) by
          push_cast; ring, twoSolitonDenomFactor_neg_beta_neg]] at hbound
    exact hbound

/-- Uniform strip exponential decay bound for `twoSolitonMetricIntegrand` (`k > 0`). -/
theorem norm_twoSolitonMetricIntegrand_strip_le (u k β : ℝ) (hk : 0 < k) :
    ∃ R₀ C : ℝ, 0 ≤ R₀ ∧ 0 ≤ C ∧ ∀ x y : ℝ, R₀ ≤ |x| →
      ‖twoSolitonMetricIntegrand u k β ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * Real.exp (-2 * k * |x|) := by
  have hdec := strip_decay_div_denom_sq (N := metricNum u) (u := u) (k := k) (β := β)
    (C₀ := 36 * Real.sinh u ^ 2 * (Real.cosh u + 2) ^ 2) hk (by positivity)
    (metricNum_even u) fun β' x y hx ↦ by
      have hkx : 0 ≤ k * x := mul_nonneg hk.le ((stripRadius_nonneg hk).trans hx)
      set Wc := cosh ((k : ℂ) * ((x : ℂ) + (y : ℂ) * I) + I * (β' : ℂ))
      have hcw : ‖Wc‖ ≤ Real.exp (k * x) := by
        dsimp only [Wc]
        rw [show (k : ℂ) * ((x : ℂ) + (y : ℂ) * I) + I * (β' : ℂ) =
          ((k * x : ℝ) : ℂ) + I * ((k * y + β' : ℝ) : ℂ) by push_cast; ring]
        exact norm_cosh_ofReal_add_I_mul_ofReal hkx
      have h1e2 : 1 ≤ Real.exp (2 * k * x) := Real.one_le_exp (by linarith)
      have hle2 : Real.exp (k * x) ≤ Real.exp (2 * k * x) := Real.exp_le_exp.mpr (by linarith)
      have hesq : Real.exp (k * x) ^ 2 = Real.exp (2 * k * x) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have he4 : Real.exp (2 * k * x) ^ 2 = Real.exp (4 * k * x) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hCnn : 0 ≤ Real.cosh u := (Real.cosh_pos u).le
      have hinner : ‖(Real.cosh u : ℂ) * Wc + Wc ^ 2 + 1‖ ≤
          (Real.cosh u + 2) * Real.exp (2 * k * x) :=
        calc _ ≤ Real.cosh u * ‖Wc‖ + ‖Wc‖ ^ 2 + 1 := by
              have htri := (norm_add_le ((Real.cosh u : ℂ) * Wc + Wc ^ 2) 1).trans
                (add_le_add (norm_add_le ((Real.cosh u : ℂ) * Wc) (Wc ^ 2)) le_rfl)
              simpa only [norm_mul, norm_real, Real.norm_of_nonneg hCnn, norm_pow, norm_one]
                using htri
          _ ≤ Real.cosh u * Real.exp (k * x) + Real.exp (k * x) ^ 2 + 1 := by gcongr
          _ ≤ Real.cosh u * Real.exp (2 * k * x) + Real.exp (2 * k * x) + Real.exp (2 * k * x) :=
              add_le_add (add_le_add (mul_le_mul_of_nonneg_left hle2 hCnn)
                (hesq ▸ le_rfl)) h1e2
          _ = (Real.cosh u + 2) * Real.exp (2 * k * x) := by ring
      dsimp only [metricNum]
      rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_real, norm_pow,
        Real.norm_eq_abs, sq_abs]
      calc _ ≤ 36 * Real.sinh u ^ 2 * ((Real.cosh u + 2) * Real.exp (2 * k * x)) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, he4]; ring
  simpa only [← twoSolitonMetricIntegrand_eq_div] using hdec

/-- Uniform strip exponential decay bound for `twoSolitonPotentialIntegrand` (`k > 0`). -/
theorem norm_twoSolitonPotentialIntegrand_strip_le (u k β : ℝ) (hk : 0 < k) :
    ∃ R₀ C : ℝ, 0 ≤ R₀ ∧ 0 ≤ C ∧ ∀ x y : ℝ, R₀ ≤ |x| →
      ‖twoSolitonPotentialIntegrand u k β ((x : ℂ) + (y : ℂ) * I)‖ ≤
        C * Real.exp (-2 * k * |x|) := by
  set C₀ : ℝ := 18 * k ^ 2 * (1 + Real.cosh u ^ 2 + Real.cosh u) ^ 2 +
    (27 / 2 : ℝ) * (1 + 2 * Real.cosh u) ^ 2 * (2 + (Real.cosh u + 1) ^ 2)
  have hdec := strip_decay_div_denom_sq (N := potentialNum u k) (u := u) (k := k) (β := β)
    (C₀ := C₀) hk (by positivity) (potentialNum_even u k) fun β' x y hx ↦ by
      have hkx : 0 ≤ k * x := mul_nonneg hk.le ((stripRadius_nonneg hk).trans hx)
      have h1e : 1 ≤ Real.exp (k * x) := Real.one_le_exp hkx
      have h1e2 : 1 ≤ Real.exp (2 * k * x) := Real.one_le_exp (by linarith)
      have hesq : Real.exp (k * x) ^ 2 = Real.exp (2 * k * x) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have he4 : Real.exp (k * x) ^ 2 * Real.exp (k * x) ^ 2 = Real.exp (4 * k * x) := by
        rw [hesq, ← Real.exp_add]; congr 1; ring
      have he4' : Real.exp (k * x) ^ 2 * Real.exp (2 * k * x) = Real.exp (4 * k * x) := by
        rw [hesq, ← Real.exp_add]; congr 1; ring
      set w : ℂ := (k : ℂ) * ((x : ℂ) + (y : ℂ) * I) + I * (β' : ℂ)
      have hw : w = ((k * x : ℝ) : ℂ) + I * ((k * y + β' : ℝ) : ℂ) := by
        dsimp only [w]; push_cast; ring
      have hcw : ‖cosh w‖ ≤ Real.exp (k * x) := hw ▸ norm_cosh_ofReal_add_I_mul_ofReal hkx
      have hsw : ‖sinh w‖ ≤ Real.exp (k * x) := hw ▸ norm_sinh_ofReal_add_I_mul_ofReal hkx
      have hCnn : 0 ≤ Real.cosh u := (Real.cosh_pos u).le
      have hCuw : ‖(Real.cosh u : ℂ) + cosh w‖ ≤ (Real.cosh u + 1) * Real.exp (k * x) :=
        calc _ ≤ Real.cosh u + ‖cosh w‖ := (norm_add_le _ _).trans_eq (by
              rw [norm_real, Real.norm_of_nonneg hCnn])
          _ ≤ Real.cosh u * Real.exp (k * x) + Real.exp (k * x) :=
              add_le_add (le_mul_of_one_le_right hCnn h1e) hcw
          _ = _ := by ring
      have hA : ‖1 + (Real.cosh u : ℂ) * ((Real.cosh u : ℂ) + cosh w)‖ ≤
          (1 + Real.cosh u ^ 2 + Real.cosh u) * Real.exp (k * x) :=
        calc _ ≤ 1 + Real.cosh u * ‖(Real.cosh u : ℂ) + cosh w‖ := (norm_add_le _ _).trans_eq (by
              rw [norm_one, norm_mul, norm_real, Real.norm_of_nonneg hCnn])
          _ ≤ 1 + Real.cosh u * ((Real.cosh u + 1) * Real.exp (k * x)) := by gcongr
          _ ≤ Real.exp (k * x) + (Real.cosh u ^ 2 + Real.cosh u) * Real.exp (k * x) := by nlinarith
          _ = _ := by ring
      have hB : ‖1 + 2 * (Real.cosh u : ℂ) * cosh w‖ ≤ (1 + 2 * Real.cosh u) * Real.exp (k * x) :=
        calc _ ≤ 1 + 2 * Real.cosh u * ‖cosh w‖ := (norm_add_le _ _).trans_eq (by
              rw [norm_one, norm_mul, norm_mul, Complex.norm_ofNat, norm_real,
                Real.norm_of_nonneg hCnn])
          _ ≤ Real.exp (k * x) + 2 * Real.cosh u * Real.exp (k * x) := by gcongr
          _ = _ := by ring
      have hC_ub : ‖2 + ((Real.cosh u : ℂ) + cosh w) ^ 2‖ ≤
          (2 + (Real.cosh u + 1) ^ 2) * Real.exp (2 * k * x) :=
        calc _ ≤ 2 + ‖(Real.cosh u : ℂ) + cosh w‖ ^ 2 :=
              (norm_add_le _ _).trans_eq (by rw [Complex.norm_ofNat, norm_pow])
          _ ≤ 2 * Real.exp (2 * k * x) + ((Real.cosh u + 1) * Real.exp (k * x)) ^ 2 :=
              add_le_add (by linarith) (pow_le_pow_left₀ (norm_nonneg _) hCuw 2)
          _ = _ := by rw [mul_pow, hesq]; ring
      have ht1 : ‖18 * (k : ℂ) ^ 2 * sinh w ^ 2 *
            (1 + (Real.cosh u : ℂ) * ((Real.cosh u : ℂ) + cosh w)) ^ 2‖ ≤
          18 * k ^ 2 * (1 + Real.cosh u ^ 2 + Real.cosh u) ^ 2 * Real.exp (4 * k * x) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_pow, norm_pow,
          norm_real, Real.norm_eq_abs, sq_abs]
        calc _ ≤ 18 * k ^ 2 * Real.exp (k * x) ^ 2 *
                ((1 + Real.cosh u ^ 2 + Real.cosh u) * Real.exp (k * x)) ^ 2 := by gcongr
          _ = _ := by rw [mul_pow, ← he4]; ring
      have ht2 : ‖(27 / 2 : ℂ) * (1 + 2 * (Real.cosh u : ℂ) * cosh w) ^ 2 *
            (2 + ((Real.cosh u : ℂ) + cosh w) ^ 2)‖ ≤
          (27 / 2 : ℝ) * (1 + 2 * Real.cosh u) ^ 2 * (2 + (Real.cosh u + 1) ^ 2) *
            Real.exp (4 * k * x) := by
        rw [norm_mul, norm_mul, show ‖(27 / 2 : ℂ)‖ = 27 / 2 by
          rw [show (27 / 2 : ℂ) = ((27 / 2 : ℝ) : ℂ) by norm_num, norm_real,
            Real.norm_of_nonneg (by norm_num)], norm_pow]
        calc _ ≤ (27 / 2 : ℝ) * ((1 + 2 * Real.cosh u) * Real.exp (k * x)) ^ 2 *
                ((2 + (Real.cosh u + 1) ^ 2) * Real.exp (2 * k * x)) := by gcongr
          _ = _ := by rw [mul_pow, ← he4']; ring
      dsimp only [potentialNum]; exact (norm_add_le _ _).trans (by dsimp only [C₀]; linarith)
  simpa only [← twoSolitonPotentialIntegrand_eq_div] using hdec

/-! ### Strip pole membership, injectivity & rectangular residue reduction -/

private lemma fin6_eq (j : Fin 6) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
  fin_cases j <;> decide

private lemma twoSolitonStripPole_im_lt2 {u k β : ℝ} {j : Fin 6} (hj : j = 0 ∨ j = 1) (n : ℤ) :
    (twoSolitonStripPole u k β j n).im = (2 * (n : ℝ) * Real.pi - β) / k := by
  rcases hj with rfl | rfl
  · rw [twoSolitonStripPole_zero]; simp [div_ofReal_im]; ring
  · rw [twoSolitonStripPole_one]; simp [div_ofReal_im]; ring

private lemma twoSolitonStripPole_im_ge2 {u k β : ℝ} {j : Fin 6}
    (hj : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) (n : ℤ) :
    (twoSolitonStripPole u k β j n).im = ((2 * (n : ℝ) + 1) * Real.pi - β) / k := by
  rcases hj with rfl | rfl | rfl | rfl
  · rw [twoSolitonStripPole_two]; simp [div_ofReal_im]; ring
  · rw [twoSolitonStripPole_three]; simp [div_ofReal_im]; ring
  · rw [twoSolitonStripPole_four]; simp [div_ofReal_im]; ring
  · rw [twoSolitonStripPole_five]; simp [div_ofReal_im]; ring

/-- For `0 < k` and `β ∈ (0, π)`, all six `n = 0` poles lie strictly inside the periodic strip
`(-π / k, π / k)`. -/
theorem twoSolitonStripPole_mem_strip {u k β : ℝ} (hk : 0 < k) (hβ : β ∈ Ioo 0 Real.pi)
    (j : Fin 6) : (twoSolitonStripPole u k β j 0).im ∈ Ioo (-(Real.pi / k)) (Real.pi / k) := by
  rw [mem_Ioo, ← neg_div]
  have him : (twoSolitonStripPole u k β j 0).im = (-β) / k ∨
      (twoSolitonStripPole u k β j 0).im = (Real.pi - β) / k := by
    rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl
    · left; rw [twoSolitonStripPole_im_lt2 (Or.inl rfl) 0]; ring
    · left; rw [twoSolitonStripPole_im_lt2 (Or.inr rfl) 0]; ring
    all_goals right; rw [twoSolitonStripPole_im_ge2 (by decide) 0]; ring
  rcases him with h | h <;> rw [h] <;> refine ⟨?_, ?_⟩ <;>
    rw [div_lt_div_iff_of_pos_right hk] <;> nlinarith [hβ.1, hβ.2]

private lemma twoSolitonStripPole_eq_zero_of_mem_strip {u k β : ℝ} (hk : 0 < k)
    {j : Fin 6} {n : ℤ}
    (hlo : -(Real.pi + β) / k < (twoSolitonStripPole u k β j n).im)
    (hhi : (twoSolitonStripPole u k β j n).im < (2 * Real.pi - β) / k) : n = 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [twoSolitonStripPole_im_lt2 (Or.inl rfl), div_lt_div_iff_of_pos_right hk] at hlo hhi
    have : (-1 : ℤ) < 2 * n := by exact_mod_cast (by nlinarith : (-1 : ℝ) < 2 * (n : ℝ))
    have : 2 * n < (2 : ℤ) := by exact_mod_cast (by nlinarith : 2 * (n : ℝ) < 2)
    omega
  · rw [twoSolitonStripPole_im_lt2 (Or.inr rfl), div_lt_div_iff_of_pos_right hk] at hlo hhi
    have : (-1 : ℤ) < 2 * n := by exact_mod_cast (by nlinarith : (-1 : ℝ) < 2 * (n : ℝ))
    have : 2 * n < (2 : ℤ) := by exact_mod_cast (by nlinarith : 2 * (n : ℝ) < 2)
    omega
  all_goals
    rw [twoSolitonStripPole_im_ge2 (by decide), div_lt_div_iff_of_pos_right hk] at hlo hhi
    have : (-1 : ℤ) < 2 * n + 1 := by exact_mod_cast (by nlinarith : (-1 : ℝ) < 2 * (n : ℝ) + 1)
    have : 2 * n + 1 < (2 : ℤ) := by exact_mod_cast (by nlinarith : 2 * (n : ℝ) + 1 < 2)
    omega

private lemma twoSolitonStripPole_mem_lowerHalf_iff {u k β : ℝ} (hk : 0 < k)
    {j : Fin 6} {n : ℤ}
    (hlo : -(Real.pi + β) / k < (twoSolitonStripPole u k β j n).im)
    (hhi : (twoSolitonStripPole u k β j n).im < (Real.pi - β) / k) :
    (j = 0 ∨ j = 1) ∧ n = 0 := by
  have hn : n = 0 := twoSolitonStripPole_eq_zero_of_mem_strip hk hlo
    (lt_trans hhi (by rw [div_lt_div_iff_of_pos_right hk]; linarith [Real.pi_pos]))
  refine ⟨?_, hn⟩; subst hn
  rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  all_goals
    rw [twoSolitonStripPole_im_ge2 (by decide) 0, Int.cast_zero,
      div_lt_div_iff_of_pos_right hk] at hhi
    linarith [Real.pi_pos]

/-- For `k ≠ 0`, `u ≠ 0`, and `|u| ≠ arcosh 2`, the six `n = 0` poles are pairwise distinct. -/
theorem twoSolitonStripPole_injective {u k β : ℝ} (hk : k ≠ 0) (hu0 : u ≠ 0)
    (hua : |u| ≠ Real.arcosh 2) :
    Function.Injective (fun j : Fin 6 ↦ twoSolitonStripPole u k β j 0) := by
  have hkC : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  let p : Fin 6 → ℂ := fun j ↦ (k : ℂ) * twoSolitonStripPole u k β j 0 + I * (β : ℂ)
  have hp_re_im : ∀ j : Fin 6, match j with
      | 0 => (p j).re = u ∧ (p j).im = 0
      | 1 => (p j).re = -u ∧ (p j).im = 0
      | 2 => (p j).re = u - Real.arcosh 2 ∧ (p j).im = Real.pi
      | 3 => (p j).re = -u + Real.arcosh 2 ∧ (p j).im = Real.pi
      | 4 => (p j).re = u + Real.arcosh 2 ∧ (p j).im = Real.pi
      | 5 => (p j).re = -u - Real.arcosh 2 ∧ (p j).im = Real.pi := fun j ↦ by
    rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show p 0 = (u : ℂ) by dsimp [p]; rw [twoSolitonStripPole_zero]; field_simp [hkC]; ring]
      simp
    · rw [show p 1 = -(u : ℂ) by dsimp [p]; rw [twoSolitonStripPole_one]; field_simp [hkC]; ring]
      simp
    · rw [show p 2 = ((u - Real.arcosh 2 : ℝ) : ℂ) + I * (Real.pi : ℂ) by
        dsimp [p]; rw [twoSolitonStripPole_two]; push_cast; field_simp [hkC]; ring]; simp
    · rw [show p 3 = ((-u + Real.arcosh 2 : ℝ) : ℂ) + I * (Real.pi : ℂ) by
        dsimp [p]; rw [twoSolitonStripPole_three]; push_cast; field_simp [hkC]; ring]; simp
    · rw [show p 4 = ((u + Real.arcosh 2 : ℝ) : ℂ) + I * (Real.pi : ℂ) by
        dsimp [p]; rw [twoSolitonStripPole_four]; push_cast; field_simp [hkC]; ring]; simp
    · rw [show p 5 = ((-u - Real.arcosh 2 : ℝ) : ℂ) + I * (Real.pi : ℂ) by
        dsimp [p]; rw [twoSolitonStripPole_five]; push_cast; field_simp [hkC]; ring]
      simp [sub_eq_add_neg]
  have ha : 0 < Real.arcosh 2 := Real.arcosh_two_pos
  have hu_ne_a : u ≠ Real.arcosh 2 := fun h ↦ hua (by rw [h, abs_of_pos ha])
  have hu_ne_na : u ≠ -Real.arcosh 2 := fun h ↦ hua (by rw [h, abs_neg, abs_of_pos ha])
  intro j j' h
  have hp : p j = p j' := by simp only [p, h]
  have hre := congrArg re hp; have him := congrArg im hp
  have hj := hp_re_im j; have hj' := hp_re_im j'
  rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_eq j' with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hj hj'
  all_goals first
    | rfl
    | exact absurd (hj.2.symm.trans (him.trans hj'.2)) Real.pi_ne_zero
    | exact absurd (hj.2.symm.trans (him.trans hj'.2)) Real.pi_ne_zero.symm
    | exact absurd (by linarith [hj.1, hj'.1, hre, ha] : u = 0) hu0
    | exact absurd (by linarith [hj.1, hj'.1, hre] : u = Real.arcosh 2) hu_ne_a
    | exact absurd (by linarith [hj.1, hj'.1, hre] : u = -Real.arcosh 2) hu_ne_na

private lemma integral_kernelOf_eq_neg_mul_sum_image_residue
    {N : ℂ → ℂ} {u k β : ℝ} (hk : 0 < k) (hβ : β ∈ Ioo 0 Real.pi)
    (hNeven : ∀ w : ℂ, N (-w) = N w)
    (hNper : ∀ w : ℂ, N (w + 2 * (Real.pi : ℂ) * I) = N w) (hNan : ∀ w : ℂ, AnalyticAt ℂ N w)
    (hdecay : ∃ R₀ C : ℝ, 0 ≤ R₀ ∧ 0 ≤ C ∧ ∀ x y : ℝ, R₀ ≤ |x| →
      ‖kernelOf N u ((k : ℂ) * ((x : ℂ) + (y : ℂ) * I) + I * (β : ℂ))‖ ≤
        C * Real.exp (-2 * k * |x|)) :
    ∫ x : ℝ, kernelOf N u ((k : ℂ) * (x : ℂ) + I * (β : ℂ)) =
      -(k : ℂ) * ∑ s ∈ Finset.univ.image (fun j : Fin 6 ↦ twoSolitonStripPole u k β j 0),
        TauCeti.Contour.residue (fun z ↦ z * kernelOf N u ((k : ℂ) * z + I * (β : ℂ))) s := by
  let F := kernelOf N u
  let f : ℂ → ℂ := fun z ↦ F ((k : ℂ) * z + I * (β : ℂ))
  let U : Set ℂ := {z : ℂ | -(Real.pi + β) / k < z.im ∧ z.im < (2 * Real.pi - β) / k}
  let U₀ : Set ℂ := {z : ℂ | -(Real.pi + β) / k < z.im ∧ z.im < (Real.pi - β) / k}
  let S : Finset ℂ := Finset.univ.image (fun j : Fin 6 ↦ twoSolitonStripPole u k β j 0)
  let S₀₁ : Finset ℂ := {twoSolitonStripPole u k β 0 0, twoSolitonStripPole u k β 1 0}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
  have hU₀ : IsOpen U₀ :=
    (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
  have hw_diff : ∀ z : ℂ, DifferentiableAt ℂ (fun w : ℂ ↦ (k : ℂ) * w + I * (β : ℂ)) z :=
    fun _ ↦ (differentiableAt_const _ |>.mul differentiableAt_id).add (differentiableAt_const _)
  have hFdiff : ∀ w : ℂ, (2 + cosh ((u : ℂ) - w)) * ((Real.cosh u : ℂ) - cosh w) *
      (2 + cosh ((u : ℂ) + w)) ≠ 0 → DifferentiableAt ℂ F w := fun w hw ↦
    (hNan w).differentiableAt.div (by fun_prop) (by
      rw [show (2 + cosh ((u : ℂ) - w)) ^ 2 * ((Real.cosh u : ℂ) - cosh w) ^ 2 *
          (2 + cosh ((u : ℂ) + w)) ^ 2 = ((2 + cosh ((u : ℂ) - w)) *
            ((Real.cosh u : ℂ) - cosh w) * (2 + cosh ((u : ℂ) + w))) ^ 2 by ring]
      exact pow_ne_zero 2 hw)
  have hf_diffU : DifferentiableOn ℂ f (U \ (S : Set ℂ)) := fun z hz ↦ by
    have hden : twoSolitonDenomFactor u k β z ≠ 0 := fun h0 ↦ by
      obtain ⟨j, n, rfl⟩ := (twoSolitonDenom_eq_zero_iff hk.ne' z).mp h0
      obtain rfl := twoSolitonStripPole_eq_zero_of_mem_strip hk hz.1.1 hz.1.2
      exact hz.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
    rw [twoSolitonDenomFactor_apply] at hden
    exact ((hFdiff _ hden).comp z (hw_diff z)).differentiableWithinAt
  have hf_diffU₀ : DifferentiableOn ℂ f (U₀ \ (S₀₁ : Set ℂ)) := fun z hz ↦ by
    have hden : twoSolitonDenomFactor u k β z ≠ 0 := fun h0 ↦ by
      obtain ⟨j, n, rfl⟩ := (twoSolitonDenom_eq_zero_iff hk.ne' z).mp h0
      obtain ⟨hj, rfl⟩ := twoSolitonStripPole_mem_lowerHalf_iff hk hz.1.1 hz.1.2
      exact hz.2 (Finset.mem_coe.mpr (by rcases hj with rfl | rfl <;> simp [S₀₁]))
    rw [twoSolitonDenomFactor_apply] at hden
    exact ((hFdiff _ hden).comp z (hw_diff z)).differentiableWithinAt
  obtain ⟨R₀, C, hR₀, hC, hbound⟩ := hdecay
  let y₀ : ℝ := -(Real.pi / k); let T : ℝ := 2 * Real.pi / k
  have hT : 0 < T := div_pos (by positivity) hk
  have hdec_pkg : ∃ R₀' C' α : ℝ, 0 ≤ R₀' ∧ 0 ≤ C' ∧ 0 < α ∧
      ∀ x y : ℝ, R₀' ≤ |x| → y ∈ Icc y₀ (y₀ + T) →
        ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ C' * Real.exp (-α * |x|) :=
    ⟨R₀, C, 2 * k, hR₀, hC, by positivity, fun x y hx _ ↦
      (hbound x y hx).trans_eq (by congr 2; ring)⟩
  have hstrip : {z : ℂ | z.im ∈ Icc y₀ (y₀ + T)} ⊆ U := fun z hz ↦
    ⟨lt_of_lt_of_le (by dsimp [y₀]; rw [neg_div, neg_lt_neg_iff, div_lt_div_iff_of_pos_right hk]
                        linarith [hβ.1]) hz.1,
      lt_of_le_of_lt hz.2 (by dsimp [y₀, T]; rw [show -(Real.pi / k) + 2 * Real.pi / k =
        Real.pi / k by ring, div_lt_div_iff_of_pos_right hk]; linarith [hβ.2])⟩
  have hS : ∀ s ∈ S, y₀ < s.im ∧ s.im < y₀ + T := fun s hs ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
    dsimp [y₀, T]; rw [show -(Real.pi / k) + 2 * Real.pi / k = Real.pi / k by ring]
    exact twoSolitonStripPole_mem_strip hk hβ j
  have hper : ∀ z : ℂ, z.im = y₀ → f (z + (T : ℂ) * I) = f z := fun z _ ↦ by
    dsimp [f, F, T]
    rw [show (k : ℂ) * (z + ((2 * Real.pi / k : ℝ) : ℂ) * I) + I * (β : ℂ) =
        ((k : ℂ) * z + I * (β : ℂ)) + 2 * (Real.pi : ℂ) * I by
      push_cast; field_simp [ofReal_ne_zero.mpr hk.ne']; ring]
    simp only [kernelOf, hNper, cosh_add_two_pi_I, cosh_sub_add_two_pi_I, cosh_add_add_two_pi_I]
  have hf_mero : ∀ s : ℂ, MeromorphicAt f s := fun s ↦
    ((hNan _).meromorphicAt.div ((((analyticAt_const.add (analyticAt_cosh.comp
      (analyticAt_const.sub analyticAt_id))).pow 2).mul
      ((analyticAt_const.sub analyticAt_cosh).pow 2)).mul ((analyticAt_const.add
        (analyticAt_cosh.comp (analyticAt_const.add analyticAt_id))).pow 2)).meromorphicAt)
      |>.comp_analyticAt ((analyticAt_const.mul analyticAt_id).add analyticAt_const)
  have hper_eval := integral_periodic_strip_eq_neg_div_mul_sum_residue hT hU hstrip hS
    hf_diffU (fun s _ ↦ hf_mero s) hper hdec_pkg
  rw [show -((2 * Real.pi / T : ℝ) : ℂ) = -(k : ℂ) by
    dsimp [T]; push_cast; field_simp [Real.pi_ne_zero, hk.ne']] at hper_eval
  have hint₁ := integrable_horizontalLine_of_strip_exp_decay hT hU hstrip hS hf_diffU hdec_pkg
  have hint₂ : Integrable (fun x : ℝ ↦ f ((x : ℂ) + ((0 : ℝ) : ℂ) * I)) := by
    let T₂ : ℝ := (Real.pi - β) / (2 * k)
    let U₂ : Set ℂ := {z : ℂ | -(β / (2 * k)) < z.im ∧ z.im < (Real.pi - β) / k}
    have hstrip₂ : {z : ℂ | z.im ∈ Icc (0 : ℝ) (0 + T₂)} ⊆ U₂ := fun z hz ↦
      ⟨(neg_lt_zero.mpr (div_pos hβ.1 (by positivity))).trans_le hz.1, hz.2.trans_lt (by
        dsimp [T₂]; rw [zero_add]
        exact div_lt_div_of_pos_left (sub_pos.mpr hβ.2) hk (by linarith))⟩
    have hf_diff₂ : DifferentiableOn ℂ f (U₂ \ ((∅ : Finset ℂ) : Set ℂ)) := by
      rw [Finset.coe_empty, sdiff_empty]; intro z hz
      have hden : twoSolitonDenomFactor u k β z ≠ 0 := fun h0 ↦ by
        obtain ⟨j, n, rfl⟩ := (twoSolitonDenom_eq_zero_iff hk.ne' z).mp h0
        have hz1 : -(β / (2 * k)) < (twoSolitonStripPole u k β j n).im := hz.1
        have hlo : -(Real.pi + β) / k < (twoSolitonStripPole u k β j n).im := lt_trans
          (by rw [neg_div, neg_lt_neg_iff, div_lt_div_iff₀ (by positivity) hk]
              nlinarith [Real.pi_pos, hβ.1, hk]) hz1
        obtain ⟨hj, rfl⟩ := twoSolitonStripPole_mem_lowerHalf_iff hk hlo hz.2
        rw [twoSolitonStripPole_im_lt2 hj 0, Int.cast_zero, mul_zero, zero_mul, zero_sub,
          neg_div] at hz1
        have hgt : β / (2 * k) < β / k := div_lt_div_of_pos_left hβ.1 hk (by linarith)
        linarith
      rw [twoSolitonDenomFactor_apply] at hden
      exact ((hFdiff _ hden).comp z (hw_diff z)).differentiableWithinAt
    exact integrable_horizontalLine_of_strip_exp_decay (div_pos (by linarith [hβ.2])
      (by positivity)) ((isOpen_lt continuous_const continuous_im).inter
        (isOpen_lt continuous_im continuous_const)) hstrip₂ (by simp) hf_diff₂
      ⟨R₀, C, 2 * k, hR₀, hC, by positivity, fun x y hx _ ↦
        (hbound x y hx).trans_eq (by congr 2; ring)⟩
  have hstrip₀ : {z : ℂ | z.im ∈ Icc y₀ 0} ⊆ U₀ := fun z hz ↦
    ⟨lt_of_lt_of_le (by dsimp [y₀]; rw [neg_div, neg_lt_neg_iff, div_lt_div_iff_of_pos_right hk]
                        linarith [hβ.1]) hz.1, hz.2.trans_lt (div_pos (sub_pos.mpr hβ.2) hk)⟩
  have hS₀ : ∀ s ∈ S₀₁, y₀ < s.im ∧ s.im < 0 := fun s hs ↦ by
    have hj : s = twoSolitonStripPole u k β 0 0 ∨ s = twoSolitonStripPole u k β 1 0 := by
      simpa [S₀₁] using hs
    have him : s.im = -(β / k) := by
      rcases hj with rfl | rfl <;>
        [rw [twoSolitonStripPole_im_lt2 (Or.inl rfl) 0];
         rw [twoSolitonStripPole_im_lt2 (Or.inr rfl) 0]] <;> ring
    rw [him]; refine ⟨?_, neg_lt_zero.mpr (div_pos hβ.1 hk)⟩
    dsimp [y₀]; rw [neg_lt_neg_iff, div_lt_div_iff_of_pos_right hk]; exact hβ.2
  have hB_lim : Tendsto (fun R : ℝ ↦ C * Real.exp (-2 * k * R)) atTop (nhds 0) := by
    simpa [neg_mul, mul_assoc] using
      (tendsto_exp_neg_mul_atTop (by linarith : 0 < 2 * k)).const_mul C
  have hright : Tendsto (fun R : ℝ ↦ ∫ y : ℝ in y₀..0, f ((R : ℂ) + (y : ℂ) * I))
      atTop (nhds 0) := by
    refine tendsto_verticalSegment_atTop_zero_of_bound ?_ hB_lim
    filter_upwards [eventually_ge_atTop R₀] with R hR y _
    have hR0 : 0 ≤ R := hR₀.trans hR
    exact (hbound R y (by rwa [abs_of_nonneg hR0])).trans_eq (by rw [abs_of_nonneg hR0])
  have hleft : Tendsto (fun R : ℝ ↦ ∫ y : ℝ in y₀..0, f (-(R : ℂ) + (y : ℂ) * I))
      atTop (nhds 0) := by
    refine tendsto_verticalSegment_neg_atTop_zero_of_bound ?_ hB_lim
    filter_upwards [eventually_ge_atTop R₀] with R hR y _
    have hR0 : 0 ≤ R := hR₀.trans hR; rw [← ofReal_neg]
    exact (hbound (-R) y (by rwa [abs_neg, abs_of_nonneg hR0])).trans_eq
      (by rw [abs_neg, abs_of_nonneg hR0])
  have hshift := integral_horizontal_shift_eq_two_pi_I_sum_residue
    (neg_nonpos.mpr (div_nonneg Real.pi_pos.le hk.le)) hU₀ hstrip₀ hS₀ hf_diffU₀
    (fun s _ ↦ hf_mero s) hint₁ hint₂ hright hleft
  have hFeven : ∀ w : ℂ, F (-w) = F w := fun w ↦ by
    simp only [F, kernelOf, hNeven, cosh_neg, sub_neg_eq_add, ← sub_eq_add_neg]; ring
  have hsum_zero : ∑ s ∈ S₀₁, TauCeti.Contour.residue f s = 0 := by
    have hres_mul : ∀ s : ℂ, TauCeti.Contour.residue f s =
        (k : ℂ)⁻¹ * TauCeti.Contour.residue F ((k : ℂ) * s + I * (β : ℂ)) := fun s ↦ by
      simpa [f] using residue_comp_mul_add F (k : ℂ) (I * (β : ℂ)) s
    have hkC : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
    have hw0 : (k : ℂ) * twoSolitonStripPole u k β 0 0 + I * (β : ℂ) = (u : ℂ) := by
      simp only [twoSolitonStripPole_zero, Int.cast_zero, mul_zero, add_zero, mul_div_cancel₀ _ hkC]
      ring
    have hw1 : (k : ℂ) * twoSolitonStripPole u k β 1 0 + I * (β : ℂ) = -(u : ℂ) := by
      simp only [twoSolitonStripPole_one, Int.cast_zero, mul_zero, add_zero, mul_div_cancel₀ _ hkC]
      ring
    by_cases hu : u = 0
    · subst hu
      rw [show S₀₁ = {twoSolitonStripPole 0 k β 0 0} by
          dsimp [S₀₁]; rw [show twoSolitonStripPole 0 k β 1 0 = twoSolitonStripPole 0 k β 0 0 by
            simp [twoSolitonStripPole_zero, twoSolitonStripPole_one], Finset.pair_eq_singleton],
        Finset.sum_singleton, hres_mul, hw0, ofReal_zero, residue_even_zero_eq_zero hFeven,
        mul_zero]
    · have hp_ne : twoSolitonStripPole u k β 0 0 ≠ twoSolitonStripPole u k β 1 0 := fun h01 ↦ by
        have h' := congrArg (fun z : ℂ ↦ (k : ℂ) * z + I * (β : ℂ)) h01
        rw [hw0, hw1] at h'
        have hre := congrArg re h'
        simp only [ofReal_re, neg_re] at hre; exact hu (by linarith)
      rw [show S₀₁ = {twoSolitonStripPole u k β 0 0, twoSolitonStripPole u k β 1 0} from rfl,
        Finset.sum_pair hp_ne, hres_mul, hres_mul, hw0, hw1, ← mul_add,
        residue_even_add_neg_eq_zero hFeven (u : ℂ), mul_zero]
  rw [hsum_zero, mul_zero, sub_eq_zero] at hshift
  simpa [f] using hshift.symm.trans hper_eval

/-- Rectangular contour reduction of `∫ G(x) dx` to the residue sum over the distinct `n = 0`
strip poles (valid for all `u : ℝ`, including `u = 0` and `|u| = arcosh 2`). -/
theorem integral_twoSolitonMetricIntegrand_eq_neg_mul_sum_image_residue {u k β : ℝ}
    (hk : 0 < k) (hβ : β ∈ Ioo 0 Real.pi) :
    ∫ x : ℝ, twoSolitonMetricIntegrand u k β (x : ℂ) =
      -(k : ℂ) * ∑ s ∈ Finset.univ.image (fun j : Fin 6 ↦ twoSolitonStripPole u k β j 0),
        TauCeti.Contour.residue (fun z ↦ z * twoSolitonMetricIntegrand u k β z) s := by
  have hNan : ∀ w : ℂ, AnalyticAt ℂ (metricNum u) w := fun _ ↦
    analyticAt_const.mul ((((analyticAt_const.mul analyticAt_cosh).add
      (analyticAt_cosh.pow 2)).add analyticAt_const).pow 2)
  have hNper : ∀ w : ℂ, metricNum u (w + 2 * (Real.pi : ℂ) * I) = metricNum u w :=
    fun w ↦ by simp only [metricNum, cosh_add_two_pi_I]
  simpa only [kernelOf_metricNum] using integral_kernelOf_eq_neg_mul_sum_image_residue (u := u)
    hk hβ (metricNum_even u) hNper hNan (by
      simpa only [kernelOf_metricNum] using norm_twoSolitonMetricIntegrand_strip_le u k β hk)

/-- Rectangular contour reduction of `∫ W(x) dx` to the residue sum over the distinct `n = 0`
strip poles (valid for all `u : ℝ`, including `u = 0` and `|u| = arcosh 2`). -/
theorem integral_twoSolitonPotentialIntegrand_eq_neg_mul_sum_image_residue {u k β : ℝ}
    (hk : 0 < k) (hβ : β ∈ Ioo 0 Real.pi) :
    ∫ x : ℝ, twoSolitonPotentialIntegrand u k β (x : ℂ) =
      -(k : ℂ) * ∑ s ∈ Finset.univ.image (fun j : Fin 6 ↦ twoSolitonStripPole u k β j 0),
        TauCeti.Contour.residue (fun z ↦ z * twoSolitonPotentialIntegrand u k β z) s := by
  have hNan : ∀ w : ℂ, AnalyticAt ℂ (potentialNum u k) w := fun _ ↦
    (((analyticAt_const.mul (analyticAt_sinh.pow 2)).mul ((analyticAt_const.add
      (analyticAt_const.mul (analyticAt_const.add analyticAt_cosh))).pow 2))).add
      (((analyticAt_const.mul ((analyticAt_const.add
        (analyticAt_const.mul analyticAt_cosh)).pow 2))).mul
        (analyticAt_const.add ((analyticAt_const.add analyticAt_cosh).pow 2)))
  have hNper : ∀ w : ℂ, potentialNum u k (w + 2 * (Real.pi : ℂ) * I) = potentialNum u k w :=
    fun w ↦ by simp only [potentialNum, cosh_add_two_pi_I, sinh_add_two_pi_I]
  simpa only [kernelOf_potentialNum] using integral_kernelOf_eq_neg_mul_sum_image_residue (u := u)
    hk hβ (potentialNum_even u k) hNper hNan (by
      simpa only [kernelOf_potentialNum] using norm_twoSolitonPotentialIntegrand_strip_le u k β hk)

/-- Rectangular contour reduction of `∫ G(x) dx` to the indexed 6-pole residue sum (`0 < k`,
`β ∈ (0, π)`, `u ≠ 0`, `|u| ≠ arcosh 2`) matching  and `NHModuli.tex:487, 502`. -/
theorem integral_twoSolitonMetricIntegrand_eq_neg_mul_sum_residue {u k β : ℝ}
    (hk : 0 < k) (hu0 : u ≠ 0) (hua : |u| ≠ Real.arcosh 2) (hβ : β ∈ Set.Ioo 0 Real.pi) :
    ∫ x : ℝ, twoSolitonMetricIntegrand u k β (x : ℂ) =
      -(k : ℂ) * ∑ j : Fin 6,
        TauCeti.Contour.residue (fun z ↦ z * twoSolitonMetricIntegrand u k β z)
          (twoSolitonStripPole u k β j 0) := by
  rw [integral_twoSolitonMetricIntegrand_eq_neg_mul_sum_image_residue hk hβ,
    Finset.sum_image (fun j _ j' _ h ↦ twoSolitonStripPole_injective hk.ne' hu0 hua h)]

/-- Rectangular contour reduction of `∫ W(x) dx` to the indexed 6-pole residue sum (`0 < k`,
`β ∈ (0, π)`, `u ≠ 0`, `|u| ≠ arcosh 2`) matching `NHModuli.tex:508`. -/
theorem integral_twoSolitonPotentialIntegrand_eq_neg_mul_sum_residue {u k β : ℝ}
    (hk : 0 < k) (hu0 : u ≠ 0) (hua : |u| ≠ Real.arcosh 2) (hβ : β ∈ Set.Ioo 0 Real.pi) :
    ∫ x : ℝ, twoSolitonPotentialIntegrand u k β (x : ℂ) =
      -(k : ℂ) * ∑ j : Fin 6,
        TauCeti.Contour.residue (fun z ↦ z * twoSolitonPotentialIntegrand u k β z)
          (twoSolitonStripPole u k β j 0) := by
  rw [integral_twoSolitonPotentialIntegrand_eq_neg_mul_sum_image_residue hk hβ,
    Finset.sum_image (fun j _ j' _ h ↦ twoSolitonStripPole_injective hk.ne' hu0 hua h)]

/-! ### Beta `2\pi`-periodicity & reflection parity -/

private lemma arg_add_two_pi_beta (k β : ℝ) (z : ℂ) :
    (k : ℂ) * z + I * ((β + 2 * Real.pi : ℝ) : ℂ) =
      ((k : ℂ) * z + I * (β : ℂ)) + 2 * (Real.pi : ℂ) * I := by push_cast; ring

/-- Periodicity of `twoSolitonMetricIntegrand` under `\beta \mapsto \beta + 2\pi`. -/
theorem twoSolitonMetricIntegrand_add_two_pi_beta (u k β : ℝ) (z : ℂ) :
    twoSolitonMetricIntegrand u k (β + 2 * Real.pi) z = twoSolitonMetricIntegrand u k β z := by
  simp only [twoSolitonMetricIntegrand_apply, arg_add_two_pi_beta,
    cosh_add_two_pi_I, cosh_sub_add_two_pi_I, cosh_add_add_two_pi_I]

/-- Periodicity of `twoSolitonPotentialIntegrand` under `\beta \mapsto \beta + 2\pi`. -/
theorem twoSolitonPotentialIntegrand_add_two_pi_beta (u k β : ℝ) (z : ℂ) :
    twoSolitonPotentialIntegrand u k (β + 2 * Real.pi) z =
      twoSolitonPotentialIntegrand u k β z := by
  simp only [twoSolitonPotentialIntegrand_apply, arg_add_two_pi_beta,
    cosh_add_two_pi_I, sinh_add_two_pi_I, cosh_sub_add_two_pi_I, cosh_add_add_two_pi_I]

/-- Evenness in `\beta` of `∫ x : ℝ, G(x; -\beta) = ∫ x : ℝ, G(x; \beta)`. -/
theorem integral_twoSolitonMetricIntegrand_neg_beta (u k β : ℝ) :
    ∫ x : ℝ, twoSolitonMetricIntegrand u k (-β) (x : ℂ) =
      ∫ x : ℝ, twoSolitonMetricIntegrand u k β (x : ℂ) := by
  rw [show (fun x : ℝ ↦ twoSolitonMetricIntegrand u k (-β) (x : ℂ)) =
      fun x : ℝ ↦ twoSolitonMetricIntegrand u k β ((-x : ℝ) : ℂ) by
    ext x; simpa only [ofReal_neg, neg_neg] using
      twoSolitonMetricIntegrand_neg_beta_neg u k β ((-x : ℝ) : ℂ)]
  exact integral_neg_eq_self (fun x : ℝ ↦ twoSolitonMetricIntegrand u k β (x : ℂ)) volume

/-- Evenness in `\beta` of `∫ x : ℝ, W(x; -\beta) = ∫ x : ℝ, W(x; \beta)`. -/
theorem integral_twoSolitonPotentialIntegrand_neg_beta (u k β : ℝ) :
    ∫ x : ℝ, twoSolitonPotentialIntegrand u k (-β) (x : ℂ) =
      ∫ x : ℝ, twoSolitonPotentialIntegrand u k β (x : ℂ) := by
  rw [show (fun x : ℝ ↦ twoSolitonPotentialIntegrand u k (-β) (x : ℂ)) =
      fun x : ℝ ↦ twoSolitonPotentialIntegrand u k β ((-x : ℝ) : ℂ) by
    ext x; simpa only [ofReal_neg, neg_neg] using
      twoSolitonPotentialIntegrand_neg_beta_neg u k β ((-x : ℝ) : ℂ)]
  exact integral_neg_eq_self (fun x : ℝ ↦ twoSolitonPotentialIntegrand u k β (x : ℂ)) volume

end Papers.arxiv_2208_03199
