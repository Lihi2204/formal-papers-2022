module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zulkarnain, H. Susanto, C. G. Antonopoulos,
   "Energy-recurrence Breakdown and Chaos in Disordered Fermi-Pasta-Ulam-Tsingou Lattices",
   arXiv:2212.05644, https://arxiv.org/abs/2212.05644v1, DOI:
   https://doi.org/10.1016/j.chaos.2022.112850. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2212_05644.MultipleScale

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Conservation Laws, Energy Localization, and Boundedness of the FPUT Envelope ODE

This module formalizes the three exact conserved quantities of the slow-time envelope ODE from
Section 4.1 of Zulkarnain, H. Susanto, and C. G. Antonopoulos, *Energy-recurrence Breakdown and
Chaos in Disordered Fermi-Pasta-Ulam-Tsingou Lattices* (`arXiv:2212.05644v1`), together with
exact energy localization at `Btilde = 0`, uniform amplitude bounds when `Atilde * Btilde > 0`, and
explicit localized and rotating-wave solution witnesses.

## Main declarations

* `Papers.arxiv_2212_05644.invI1`, `Papers.arxiv_2212_05644.invI2`,
  `Papers.arxiv_2212_05644.invI3`, `Papers.arxiv_2212_05644.invI1_eq_on`,
  `Papers.arxiv_2212_05644.invI2_eq_on`, `Papers.arxiv_2212_05644.invI3_eq_on`,
  `Papers.arxiv_2212_05644.invI1_eq`, `Papers.arxiv_2212_05644.invI2_eq`,
  `Papers.arxiv_2212_05644.invI3_eq`: exact local and global invariants of the envelope ODE.
* `Papers.arxiv_2212_05644.hasDerivAt_norm_sq_mode2`,
  `Papers.arxiv_2212_05644.hasDerivAt_cubicTerm_im`: derivative identities for `‖q₂‖²` and the
  imaginary part of `star q₁ ^ 2 * q₂`.
* `Papers.arxiv_2212_05644.localization_on`, `Papers.arxiv_2212_05644.localization_global`,
  `Papers.arxiv_2212_05644.norm_sq_le_of_mul_pos_on`,
  `Papers.arxiv_2212_05644.norm_sq_le_of_mul_pos`: localization at `Btilde = 0` and uniform
  bounds for `Atilde * Btilde > 0`.
* `Papers.arxiv_2212_05644.isEnvelopeSol_localized_witness`,
  `Papers.arxiv_2212_05644.isEnvelopeSol_rotatingWave_witness`: explicit global envelope
  solution witnesses.

## Source correspondence

Covers `fput_csf_arXiv.tex`, Section 4.1 (`lines 364–405`):
- Conservation laws, localization at `Btilde = 0`, and boundedness for `Atilde * Btilde > 0`:
  `invI1`, `invI2`, `invI3`, `localization_on`, `localization_global`, `norm_sq_le_of_mul_pos_on`,
  `norm_sq_le_of_mul_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05644

open Set

/-! ### 1. Exact Conservation Laws for the Envelope ODE -/

/-- First exact conserved quantity `Btilde * ‖q₁‖^2 + Atilde * ‖q₂‖^2` of the envelope ODE. -/
noncomputable def invI1 (e : EnvelopeCoeffs) (q₁ q₂ : ℂ) : ℝ :=
  e.Btilde * ‖q₁‖ ^ 2 + e.Atilde * ‖q₂‖ ^ 2

/-- Definitional formula for `invI1`. -/
theorem invI1_def (e : EnvelopeCoeffs) :
    invI1 e = fun q₁ q₂ ↦ e.Btilde * ‖q₁‖ ^ 2 + e.Atilde * ‖q₂‖ ^ 2 := by rfl

/-- Pointwise evaluation formula for `invI1`. -/
@[simp, grind =] theorem invI1_apply (e : EnvelopeCoeffs) (q₁ q₂ : ℂ) :
    invI1 e q₁ q₂ = e.Btilde * ‖q₁‖ ^ 2 + e.Atilde * ‖q₂‖ ^ 2 := by rfl

/-- Second exact conserved quantity `‖q₁‖^2 + 2 * Atilde * Re((conj q₁)^2 * q₂)` of the
envelope ODE. -/
noncomputable def invI2 (e : EnvelopeCoeffs) (q₁ q₂ : ℂ) : ℝ :=
  ‖q₁‖ ^ 2 + 2 * e.Atilde * (star q₁ ^ 2 * q₂).re

/-- Definitional formula for `invI2`. -/
theorem invI2_def (e : EnvelopeCoeffs) :
    invI2 e = fun q₁ q₂ ↦ ‖q₁‖ ^ 2 + 2 * e.Atilde * (star q₁ ^ 2 * q₂).re := by rfl

/-- Pointwise evaluation formula for `invI2`. -/
@[simp, grind =] theorem invI2_apply (e : EnvelopeCoeffs) (q₁ q₂ : ℂ) :
    invI2 e q₁ q₂ = ‖q₁‖ ^ 2 + 2 * e.Atilde * (star q₁ ^ 2 * q₂).re := by rfl

/-- Third exact conserved quantity `‖q₂‖^2 - 2 * Btilde * Re((conj q₁)^2 * q₂)` of the
envelope ODE. -/
noncomputable def invI3 (e : EnvelopeCoeffs) (q₁ q₂ : ℂ) : ℝ :=
  ‖q₂‖ ^ 2 - 2 * e.Btilde * (star q₁ ^ 2 * q₂).re

/-- Definitional formula for `invI3`. -/
theorem invI3_def (e : EnvelopeCoeffs) :
    invI3 e = fun q₁ q₂ ↦ ‖q₂‖ ^ 2 - 2 * e.Btilde * (star q₁ ^ 2 * q₂).re := by rfl

/-- Pointwise evaluation formula for `invI3`. -/
@[simp, grind =] theorem invI3_apply (e : EnvelopeCoeffs) (q₁ q₂ : ℂ) :
    invI3 e q₁ q₂ = ‖q₂‖ ^ 2 - 2 * e.Btilde * (star q₁ ^ 2 * q₂).re := by rfl

private lemma hasDerivAt_complex_re {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s).re) f'.re t := by
  simpa using! (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf)

private lemma hasDerivAt_complex_im {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s).im) f'.im t := by
  simpa using! (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf)

private lemma hasDerivAt_exp_I_mul {Ω t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * Ω * s))
      (Complex.I * Ω * Complex.exp (Complex.I * Ω * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * Ω * (s : ℂ)) (Complex.I * Ω) t := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (Ω : ℂ))
  simpa [mul_comm (Complex.exp _)] using hlin.cexp

private lemma conj_exp_I_mul_real (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

private lemma hasDerivAt_norm_sq {q : ℝ → ℂ} {q' : ℂ} {t : ℝ} (hq : HasDerivAt q q' t) :
    HasDerivAt (fun s ↦ ‖q s‖ ^ 2) (2 * (star (q t) * q').re) t := by
  have h1 : HasDerivAt (fun s ↦ (q s).re ^ 2 + (q s).im ^ 2)
      (2 * (q t).re * q'.re + 2 * (q t).im * q'.im) t := by
    simpa [Pi.add_apply, Pi.pow_apply, pow_one, mul_comm, mul_assoc] using!
      ((hasDerivAt_complex_re hq).pow 2).add ((hasDerivAt_complex_im hq).pow 2)
  have hval : 2 * (q t).re * q'.re + 2 * (q t).im * q'.im = 2 * (star (q t) * q').re := by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  rw [show (fun s ↦ ‖q s‖ ^ 2) = fun s ↦ (q s).re ^ 2 + (q s).im ^ 2 from
    funext fun s ↦ norm_sq_eq_re_sq_add_im_sq (q s)]
  rwa [hval] at h1

private lemma hasDerivAt_norm_sq_mode1 {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {t : ℝ}
    (h1 : HasDerivAt q₁ (envelopeRHS e (q₁ t) (q₂ t)).1 t) :
    HasDerivAt (fun s ↦ ‖q₁ s‖ ^ 2) (2 * e.Atilde * (star (q₁ t) ^ 2 * q₂ t).im) t := by
  have hre : (star (q₁ t) * (envelopeRHS e (q₁ t) (q₂ t)).1).re =
      e.Atilde * (star (q₁ t) ^ 2 * q₂ t).im := by
    simp only [envelopeRHS_apply]
    have hconj : star (q₁ t) * q₁ t = ((‖q₁ t‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have hsplit : star (q₁ t) * (-Complex.I * (q₁ t + e.Atilde * star (q₁ t) * q₂ t)) =
        -Complex.I * ((‖q₁ t‖ ^ 2 : ℝ) : ℂ) +
          ((e.Atilde : ℂ) * (-Complex.I * (star (q₁ t) ^ 2 * q₂ t))) := by rw [← hconj]; ring
    rw [hsplit, Complex.add_re, Complex.re_ofReal_mul, Complex.mul_re, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; ring
  have hd := hasDerivAt_norm_sq h1; rwa [hre, ← mul_assoc] at hd

/-- Derivative formula for `t ↦ ‖q₂ t‖ ^ 2` along the second envelope equation. -/
theorem hasDerivAt_norm_sq_mode2 {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {t : ℝ}
    (h2 : HasDerivAt q₂ (envelopeRHS e (q₁ t) (q₂ t)).2 t) :
    HasDerivAt (fun s ↦ ‖q₂ s‖ ^ 2) (-2 * e.Btilde * (star (q₁ t) ^ 2 * q₂ t).im) t := by
  have hre : (star (q₂ t) * (envelopeRHS e (q₁ t) (q₂ t)).2).re =
      -e.Btilde * (star (q₁ t) ^ 2 * q₂ t).im := by
    simp only [envelopeRHS_apply]
    have hconj : star (q₂ t) * q₂ t = ((‖q₂ t‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have hsplit : star (q₂ t) * (-Complex.I * (q₂ t + e.Btilde * (q₁ t) ^ 2)) =
        -Complex.I * ((‖q₂ t‖ ^ 2 : ℝ) : ℂ) +
          ((e.Btilde : ℂ) * (-Complex.I * ((q₁ t) ^ 2 * star (q₂ t)))) := by rw [← hconj]; ring
    have him : ((q₁ t) ^ 2 * star (q₂ t)).im = -(star (q₁ t) ^ 2 * q₂ t).im := by
      have hst : star (star (q₁ t) ^ 2 * q₂ t) = (q₁ t) ^ 2 * star (q₂ t) := by
        simp only [star_mul, star_pow, star_star]; ring
      rw [← hst, Complex.star_def, Complex.conj_im]
    rw [hsplit, Complex.add_re, Complex.re_ofReal_mul, Complex.mul_re, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, him]; ring
  have hd := hasDerivAt_norm_sq h2
  rwa [hre, show 2 * (-e.Btilde * (star (q₁ t) ^ 2 * q₂ t).im) =
    -2 * e.Btilde * (star (q₁ t) ^ 2 * q₂ t).im by ring] at hd

private lemma hasDerivAt_cubicTerm {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {t : ℝ}
    (h1 : HasDerivAt q₁ (envelopeRHS e (q₁ t) (q₂ t)).1 t)
    (h2 : HasDerivAt q₂ (envelopeRHS e (q₁ t) (q₂ t)).2 t) :
    HasDerivAt (fun s ↦ star (q₁ s) ^ 2 * q₂ s)
      (Complex.I * (star (q₁ t) ^ 2 * q₂ t) + Complex.I *
        ((2 * e.Atilde * ‖q₁ t‖ ^ 2 * ‖q₂ t‖ ^ 2 - e.Btilde * (‖q₁ t‖ ^ 2) ^ 2 : ℝ) : ℂ)) t := by
  have hprod : HasDerivAt (fun s ↦ star (q₁ s) ^ 2 * q₂ s)
      (2 * star (q₁ t) ^ 1 * star (envelopeRHS e (q₁ t) (q₂ t)).1 * q₂ t +
        star (q₁ t) ^ 2 * (envelopeRHS e (q₁ t) (q₂ t)).2) t := by
    simpa [Pi.pow_apply] using! (h1.star.pow 2).mul h2
  have hn1 : (starRingEnd ℂ) (q₁ t) * q₁ t = (‖q₁ t‖ : ℂ) ^ 2 := Complex.conj_mul' (q₁ t)
  have hn2 : (starRingEnd ℂ) (q₂ t) * q₂ t = (‖q₂ t‖ : ℂ) ^ 2 := Complex.conj_mul' (q₂ t)
  have halg : 2 * star (q₁ t) ^ 1 * star (envelopeRHS e (q₁ t) (q₂ t)).1 * q₂ t +
        star (q₁ t) ^ 2 * (envelopeRHS e (q₁ t) (q₂ t)).2 =
      Complex.I * (star (q₁ t) ^ 2 * q₂ t) + Complex.I *
        ((2 * e.Atilde * ‖q₁ t‖ ^ 2 * ‖q₂ t‖ ^ 2 - e.Btilde * (‖q₁ t‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
    simp only [envelopeRHS_apply, pow_one, star_mul, star_add, star_neg, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal, starRingEnd_self_apply]
    push_cast; rw [← hn1, ← hn2]; ring
  rwa [halg] at hprod

private lemma hasDerivAt_cubicTerm_re {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {t : ℝ}
    (h1 : HasDerivAt q₁ (envelopeRHS e (q₁ t) (q₂ t)).1 t)
    (h2 : HasDerivAt q₂ (envelopeRHS e (q₁ t) (q₂ t)).2 t) :
    HasDerivAt (fun s ↦ (star (q₁ s) ^ 2 * q₂ s).re) (-(star (q₁ t) ^ 2 * q₂ t).im) t := by
  have h := hasDerivAt_complex_re (hasDerivAt_cubicTerm h1 h2)
  rw [Complex.add_re, Complex.mul_re Complex.I, Complex.mul_re Complex.I, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at h
  rwa [show 0 * (star (q₁ t) ^ 2 * q₂ t).re - 1 * (star (q₁ t) ^ 2 * q₂ t).im +
    (0 * (2 * e.Atilde * ‖q₁ t‖ ^ 2 * ‖q₂ t‖ ^ 2 - e.Btilde * (‖q₁ t‖ ^ 2) ^ 2) - 1 * 0) =
    -(star (q₁ t) ^ 2 * q₂ t).im by ring] at h

/-- Derivative formula for `t ↦ (star (q₁ t) ^ 2 * q₂ t).im` along the envelope ODE. -/
theorem hasDerivAt_cubicTerm_im {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {t : ℝ}
    (h1 : HasDerivAt q₁ (envelopeRHS e (q₁ t) (q₂ t)).1 t)
    (h2 : HasDerivAt q₂ (envelopeRHS e (q₁ t) (q₂ t)).2 t) :
    HasDerivAt (fun s ↦ (star (q₁ s) ^ 2 * q₂ s).im)
      ((star (q₁ t) ^ 2 * q₂ t).re + 2 * e.Atilde * ‖q₁ t‖ ^ 2 * ‖q₂ t‖ ^ 2 -
        e.Btilde * (‖q₁ t‖ ^ 2) ^ 2) t := by
  have h := hasDerivAt_complex_im (hasDerivAt_cubicTerm h1 h2)
  rw [Complex.add_im, Complex.mul_im Complex.I, Complex.mul_im Complex.I, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at h
  rwa [show 0 * (star (q₁ t) ^ 2 * q₂ t).im + 1 * (star (q₁ t) ^ 2 * q₂ t).re +
    (0 * 0 + 1 * (2 * e.Atilde * ‖q₁ t‖ ^ 2 * ‖q₂ t‖ ^ 2 - e.Btilde * (‖q₁ t‖ ^ 2) ^ 2)) =
    (star (q₁ t) ^ 2 * q₂ t).re + 2 * e.Atilde * ‖q₁ t‖ ^ 2 * ‖q₂ t‖ ^ 2 -
      e.Btilde * (‖q₁ t‖ ^ 2) ^ 2 by ring] at h

private lemma eq_initial_on_Ico_of_deriv_zero {f : ℝ → ℝ} {T : ℝ}
    (hcont : ContinuousOn f (Ico 0 T)) (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt f 0 t) :
    ∀ t ∈ Ico 0 T, f t = f 0 := fun t ht ↦
  le_antisymm
    ((antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T) hcont
      (fun s hs ↦ by rw [interior_Ico] at hs; exact (hderiv s hs).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl)) ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht ht.1)
    ((monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T) hcont
      (fun s hs ↦ by rw [interior_Ico] at hs; exact (hderiv s hs).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl)) ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht ht.1)

private lemma continuousOn_cubicTerm_re {q₁ q₂ : ℝ → ℂ} {s : Set ℝ}
    (hq₁ : ContinuousOn q₁ s) (hq₂ : ContinuousOn q₂ s) :
    ContinuousOn (fun t ↦ (star (q₁ t) ^ 2 * q₂ t).re) s :=
  Complex.continuous_re.comp_continuousOn
    (((Complex.continuous_conj.comp_continuousOn hq₁).pow 2).mul hq₂)

private lemma hasDerivAt_invI1_zero {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {t : ℝ}
    (h1 : HasDerivAt q₁ (envelopeRHS e (q₁ t) (q₂ t)).1 t)
    (h2 : HasDerivAt q₂ (envelopeRHS e (q₁ t) (q₂ t)).2 t) :
    HasDerivAt (fun s ↦ invI1 e (q₁ s) (q₂ s)) 0 t := by
  have hd := ((hasDerivAt_norm_sq_mode1 h1).const_mul e.Btilde).add
    ((hasDerivAt_norm_sq_mode2 h2).const_mul e.Atilde)
  simp_rw [invI1_apply]; rwa [show e.Btilde * (2 * e.Atilde * (star (q₁ t) ^ 2 * q₂ t).im) +
    e.Atilde * (-2 * e.Btilde * (star (q₁ t) ^ 2 * q₂ t).im) = 0 by ring] at hd

private lemma hasDerivAt_invI2_zero {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {t : ℝ}
    (h1 : HasDerivAt q₁ (envelopeRHS e (q₁ t) (q₂ t)).1 t)
    (h2 : HasDerivAt q₂ (envelopeRHS e (q₁ t) (q₂ t)).2 t) :
    HasDerivAt (fun s ↦ invI2 e (q₁ s) (q₂ s)) 0 t := by
  have hd := (hasDerivAt_norm_sq_mode1 h1).add
    ((hasDerivAt_cubicTerm_re h1 h2).const_mul (2 * e.Atilde))
  simp_rw [invI2_apply]; rwa [show 2 * e.Atilde * (star (q₁ t) ^ 2 * q₂ t).im +
    2 * e.Atilde * -(star (q₁ t) ^ 2 * q₂ t).im = 0 by ring] at hd

private lemma hasDerivAt_invI3_zero {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {t : ℝ}
    (h1 : HasDerivAt q₁ (envelopeRHS e (q₁ t) (q₂ t)).1 t)
    (h2 : HasDerivAt q₂ (envelopeRHS e (q₁ t) (q₂ t)).2 t) :
    HasDerivAt (fun s ↦ invI3 e (q₁ s) (q₂ s)) 0 t := by
  have hd := (hasDerivAt_norm_sq_mode2 h2).sub
    ((hasDerivAt_cubicTerm_re h1 h2).const_mul (2 * e.Btilde))
  simp_rw [invI3_apply]; rwa [show -2 * e.Btilde * (star (q₁ t) ^ 2 * q₂ t).im -
    2 * e.Btilde * -(star (q₁ t) ^ 2 * q₂ t).im = 0 by ring] at hd

/-- Exact conservation of `invI1` along any local solution `IsEnvelopeSolOn`. -/
theorem invI1_eq_on {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {T : ℝ}
    (hsol : IsEnvelopeSolOn e q₁ q₂ T) :
    ∀ t ∈ Ico 0 T, invI1 e (q₁ t) (q₂ t) = invI1 e (q₁ 0) (q₂ 0) := by
  rw [isEnvelopeSolOn_iff] at hsol
  exact eq_initial_on_Ico_of_deriv_zero ((continuousOn_const.mul (hsol.1.norm.pow 2)).add
      (continuousOn_const.mul (hsol.2.1.norm.pow 2)))
    fun t ht ↦ hasDerivAt_invI1_zero (hsol.2.2 t ht).1 (hsol.2.2 t ht).2

/-- Exact conservation of `invI2` along any local solution `IsEnvelopeSolOn`. -/
theorem invI2_eq_on {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {T : ℝ}
    (hsol : IsEnvelopeSolOn e q₁ q₂ T) :
    ∀ t ∈ Ico 0 T, invI2 e (q₁ t) (q₂ t) = invI2 e (q₁ 0) (q₂ 0) := by
  rw [isEnvelopeSolOn_iff] at hsol
  exact eq_initial_on_Ico_of_deriv_zero
    ((hsol.1.norm.pow 2).add (continuousOn_const.mul (continuousOn_cubicTerm_re hsol.1 hsol.2.1)))
    fun t ht ↦ hasDerivAt_invI2_zero (hsol.2.2 t ht).1 (hsol.2.2 t ht).2

/-- Exact conservation of `invI3` along any local solution `IsEnvelopeSolOn`. -/
theorem invI3_eq_on {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {T : ℝ}
    (hsol : IsEnvelopeSolOn e q₁ q₂ T) :
    ∀ t ∈ Ico 0 T, invI3 e (q₁ t) (q₂ t) = invI3 e (q₁ 0) (q₂ 0) := by
  rw [isEnvelopeSolOn_iff] at hsol
  exact eq_initial_on_Ico_of_deriv_zero ((hsol.2.1.norm.pow 2).sub
      (continuousOn_const.mul (continuousOn_cubicTerm_re hsol.1 hsol.2.1)))
    fun t ht ↦ hasDerivAt_invI3_zero (hsol.2.2 t ht).1 (hsol.2.2 t ht).2

/-- Exact global conservation of `invI1` along any global solution `IsEnvelopeSol`. -/
theorem invI1_eq {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} (hsol : IsEnvelopeSol e q₁ q₂) (t : ℝ) :
    invI1 e (q₁ t) (q₂ t) = invI1 e (q₁ 0) (q₂ 0) := by
  rw [isEnvelopeSol_iff] at hsol
  exact is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_invI1_zero (hsol s).1 (hsol s).2).differentiableAt)
    (fun s ↦ (hasDerivAt_invI1_zero (hsol s).1 (hsol s).2).deriv) t 0

/-- Exact global conservation of `invI2` along any global solution `IsEnvelopeSol`. -/
theorem invI2_eq {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} (hsol : IsEnvelopeSol e q₁ q₂) (t : ℝ) :
    invI2 e (q₁ t) (q₂ t) = invI2 e (q₁ 0) (q₂ 0) := by
  rw [isEnvelopeSol_iff] at hsol
  exact is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_invI2_zero (hsol s).1 (hsol s).2).differentiableAt)
    (fun s ↦ (hasDerivAt_invI2_zero (hsol s).1 (hsol s).2).deriv) t 0

/-- Exact global conservation of `invI3` along any global solution `IsEnvelopeSol`. -/
theorem invI3_eq {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} (hsol : IsEnvelopeSol e q₁ q₂) (t : ℝ) :
    invI3 e (q₁ t) (q₂ t) = invI3 e (q₁ 0) (q₂ 0) := by
  rw [isEnvelopeSol_iff] at hsol
  exact is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_invI3_zero (hsol s).1 (hsol s).2).differentiableAt)
    (fun s ↦ (hasDerivAt_invI3_zero (hsol s).1 (hsol s).2).deriv) t 0

/-! ### 2. Energy Localization, Uniform Bounds, and Exact Witnesses -/

/-- Complete energy localization for local solutions when `Btilde = 0`: if `q₂ 0 = 0`, then
`q₂ t = 0` and `‖q₁ t‖ = ‖q₁ 0‖` for all `t ∈ [0, T)`. -/
theorem localization_on {A : ℝ} {q₁ q₂ : ℝ → ℂ} {T : ℝ}
    (hsol : IsEnvelopeSolOn ⟨A, 0⟩ q₁ q₂ T) (hq₂ : q₂ 0 = 0) :
    ∀ t ∈ Ico 0 T, q₂ t = 0 ∧ ‖q₁ t‖ = ‖q₁ 0‖ := by
  intro t ht
  have hI3 := invI3_eq_on hsol t ht
  simp only [invI3_apply, mul_zero, zero_mul, sub_zero, hq₂, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hI3
  have hqt : q₂ t = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hI3)
  have hI2 := invI2_eq_on hsol t ht
  simp only [invI2_apply, hqt, mul_zero, Complex.zero_re, add_zero, hq₂] at hI2
  exact ⟨hqt, by nlinarith [norm_nonneg (q₁ t), norm_nonneg (q₁ 0)]⟩

/-- Complete energy localization for global solutions when `Btilde = 0`: if `q₂ 0 = 0`, then
`q₂ t = 0` and `q₁ t = q₁ 0 * exp (-i * t)` for all `t : ℝ`. -/
theorem localization_global {A : ℝ} {q₁ q₂ : ℝ → ℂ}
    (hsol : IsEnvelopeSol ⟨A, 0⟩ q₁ q₂) (hq₂ : q₂ 0 = 0) :
    ∀ t : ℝ, q₂ t = 0 ∧ q₁ t = q₁ 0 * Complex.exp (-Complex.I * t) := by
  have hq2_zero : ∀ t : ℝ, q₂ t = 0 := fun t ↦ by
    have hI3 := invI3_eq hsol t
    simp only [invI3_apply, mul_zero, zero_mul, sub_zero, hq₂, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hI3
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hI3)
  have hzero : ∀ s : ℝ, HasDerivAt (fun x ↦ q₁ x * Complex.exp (Complex.I * x)) 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * x))
        (Complex.I * Complex.exp (Complex.I * s)) s := by
      simpa using (hasDerivAt_exp_I_mul (Ω := 1) (t := s))
    have hsol' := (isEnvelopeSol_iff ⟨A, 0⟩ q₁ q₂).mp hsol
    have hprod := (hsol' s).1.mul hexp
    have hq1' : (envelopeRHS ⟨A, 0⟩ (q₁ s) (q₂ s)).1 = -Complex.I * q₁ s := by
      simp [envelopeRHS_apply, hq2_zero s]
    rw [hq1'] at hprod
    rwa [show -Complex.I * q₁ s * Complex.exp (Complex.I * s) +
      q₁ s * (Complex.I * Complex.exp (Complex.I * s)) = 0 by ring] at hprod
  intro t
  refine ⟨hq2_zero t, ?_⟩
  have hconst : q₁ t * Complex.exp (Complex.I * t) = q₁ 0 := by
    simpa using is_const_of_deriv_eq_zero (fun s ↦ (hzero s).differentiableAt)
      (fun s ↦ (hzero s).deriv) t 0
  calc q₁ t = (q₁ t * Complex.exp (Complex.I * t)) * Complex.exp (-Complex.I * t) := by
        rw [mul_assoc, ← Complex.exp_add, show Complex.I * (t : ℂ) + -Complex.I * (t : ℂ) = 0 by
          ring, Complex.exp_zero, mul_one]
    _ = q₁ 0 * Complex.exp (-Complex.I * t) := by rw [hconst]

private lemma norm_sq_bounds_of_invI1_eq {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {t : ℝ}
    (hI1 : invI1 e (q₁ t) (q₂ t) = invI1 e (q₁ 0) (q₂ 0)) (hmul : 0 < e.Atilde * e.Btilde) :
    ‖q₁ t‖ ^ 2 ≤ invI1 e (q₁ 0) (q₂ 0) / e.Btilde ∧
      ‖q₂ t‖ ^ 2 ≤ invI1 e (q₁ 0) (q₂ 0) / e.Atilde := by
  simp only [invI1_apply] at hI1 ⊢
  rcases mul_pos_iff.mp hmul with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact ⟨(le_div_iff₀ hB).mpr (by nlinarith [sq_nonneg ‖q₂ t‖]),
      (le_div_iff₀ hA).mpr (by nlinarith [sq_nonneg ‖q₁ t‖])⟩
  · exact ⟨(le_div_iff_of_neg hB).mpr (by nlinarith [sq_nonneg ‖q₂ t‖]),
      (le_div_iff_of_neg hA).mpr (by nlinarith [sq_nonneg ‖q₁ t‖])⟩

/-- Uniform `invI1`-based energy bounds when `Atilde * Btilde > 0` for local solutions. -/
theorem norm_sq_le_of_mul_pos_on {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {T : ℝ}
    (hsol : IsEnvelopeSolOn e q₁ q₂ T) (hmul : 0 < e.Atilde * e.Btilde) :
    ∀ t ∈ Ico 0 T, ‖q₁ t‖ ^ 2 ≤ invI1 e (q₁ 0) (q₂ 0) / e.Btilde ∧
      ‖q₂ t‖ ^ 2 ≤ invI1 e (q₁ 0) (q₂ 0) / e.Atilde :=
  fun t ht ↦ norm_sq_bounds_of_invI1_eq (invI1_eq_on hsol t ht) hmul

/-- Uniform `invI1`-based energy bounds when `Atilde * Btilde > 0` for global solutions. -/
theorem norm_sq_le_of_mul_pos {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ}
    (hsol : IsEnvelopeSol e q₁ q₂) (hmul : 0 < e.Atilde * e.Btilde) (t : ℝ) :
    ‖q₁ t‖ ^ 2 ≤ invI1 e (q₁ 0) (q₂ 0) / e.Btilde ∧
      ‖q₂ t‖ ^ 2 ≤ invI1 e (q₁ 0) (q₂ 0) / e.Atilde :=
  norm_sq_bounds_of_invI1_eq (invI1_eq hsol t) hmul

/-- Active witness of exact energy localization when `Btilde = 0`. -/
theorem isEnvelopeSol_localized_witness (A : ℝ) (q₁₀ : ℂ) :
    IsEnvelopeSol ⟨A, 0⟩ (fun T ↦ q₁₀ * Complex.exp (-Complex.I * T)) (fun _ ↦ 0) := by
  rw [isEnvelopeSol_iff]
  intro T
  refine ⟨?_, by simpa [envelopeRHS_apply] using hasDerivAt_const T (0 : ℂ)⟩
  have hlin : HasDerivAt (fun s : ℝ ↦ -(Complex.I * (s : ℂ))) (-Complex.I) T := by
    simpa using! (Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).neg
  have hmul := (hlin.cexp).const_mul q₁₀
  simp only [envelopeRHS_apply, mul_zero, add_zero, neg_mul]
  rwa [show q₁₀ * (Complex.exp (-(Complex.I * (T : ℂ))) * -Complex.I) =
    -(Complex.I * (q₁₀ * Complex.exp (-(Complex.I * (T : ℂ))))) by ring] at hmul

/-- Active nontrivial nonlinear rotating-wave witness solving the envelope ODE for `⟨1, 1⟩`. -/
theorem isEnvelopeSol_rotatingWave_witness :
    IsEnvelopeSol ⟨1, 1⟩ (fun T ↦ (Real.sqrt 3 : ℂ) * Complex.exp (-2 * Complex.I * T))
      (fun T ↦ Complex.exp (-4 * Complex.I * T)) := by
  rw [isEnvelopeSol_iff]
  intro T
  refine ⟨?_, ?_⟩
  · have hlin : HasDerivAt (fun s : ℝ ↦ -2 * Complex.I * (s : ℂ)) (-2 * Complex.I) T := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-2 * Complex.I)
    convert (hlin.cexp).const_mul (Real.sqrt 3 : ℂ) using 1
    simp only [envelopeRHS_apply, Complex.ofReal_one, one_mul, star_mul, Complex.star_def,
      Complex.conj_ofReal]
    have hconj : star (Complex.exp (-2 * Complex.I * (T : ℂ))) =
        Complex.exp (2 * Complex.I * (T : ℂ)) := by
      rw [show (-2 * Complex.I * (T : ℂ)) = Complex.I * ((-2 * T : ℝ) : ℂ) by push_cast; ring,
        conj_exp_I_mul_real]; congr 1; push_cast; ring
    rw [show (starRingEnd ℂ) (Complex.exp (-2 * Complex.I * (T : ℂ))) =
        star (Complex.exp (-2 * Complex.I * (T : ℂ))) from rfl, hconj,
      mul_comm (Complex.exp (2 * Complex.I * (T : ℂ))) (Real.sqrt 3 : ℂ),
      mul_assoc (Real.sqrt 3 : ℂ), ← Complex.exp_add,
      show 2 * Complex.I * (T : ℂ) + -4 * Complex.I * (T : ℂ) = -2 * Complex.I * (T : ℂ) by ring]
    ring
  · have hlin : HasDerivAt (fun s : ℝ ↦ -4 * Complex.I * (s : ℂ)) (-4 * Complex.I) T := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-4 * Complex.I)
    convert hlin.cexp using 1
    simp only [envelopeRHS_apply, Complex.ofReal_one, one_mul, mul_pow,
      show ((Real.sqrt 3 : ℂ) ^ 2) = (3 : ℂ) by norm_cast; exact Real.sq_sqrt (by norm_num),
      show (Complex.exp (-2 * Complex.I * (T : ℂ))) ^ 2 = Complex.exp (-4 * Complex.I * (T : ℂ)) by
        rw [sq, ← Complex.exp_add]; congr 1; ring]
    ring

end Papers.arxiv_2212_05644
