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
public import Papers.arxiv_2208_03199.TwoSolitonProfile
import PaperLib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Two-Soliton Moduli Integrals: Six-Pole Residue Evaluation

Exact evaluation of the six double-pole residues of the Bullough–Dodd two-soliton moduli metric
and reduced-potential integrands from `arXiv:2208.03199v1` under standard Lean axioms.

## Main declarations

- **Six-pole residue sum identities**: `neg_mul_sum_residue_twoSolitonMetricIntegrand`,
  `neg_mul_sum_residue_twoSolitonPotentialIntegrand`.

## Source correspondence

Corresponds to `NHModuli.tex` (`arXiv:2208.03199v1`):
- Section 3.4 (`NHModuli.tex:253-289`, , ).
- Appendix A (`NHModuli.tex:491-509`, –).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_03199

open Complex Filter Set
open scoped Real Topology

/-! ### Six-Pole Residue Evaluation for `G` and `W` -/

private def cubicH (C X : ℂ) : ℂ :=
  (C - X) * (X ^ 2 + 4 * C * X + C ^ 2 + 3)

private def cubicHp (C X : ℂ) : ℂ :=
  -3 * X ^ 2 - 6 * C * X + 3 * C ^ 2 - 3

private def cubicHpp (C X : ℂ) : ℂ :=
  -6 * X - 6 * C

private lemma hasDerivAt_cubicH (C X : ℂ) : HasDerivAt (cubicH C) (cubicHp C X) X := by
  have h1 : HasDerivAt (fun x : ℂ ↦ C - x) (-1) X := by
    simpa using (hasDerivAt_const X C).fun_sub (hasDerivAt_id X)
  have h2 : HasDerivAt (fun x : ℂ ↦ x ^ 2 + 4 * C * x + C ^ 2 + 3) (2 * X + 4 * C) X := by
    have h4 : HasDerivAt (fun x : ℂ ↦ 4 * C * x) (4 * C) X := by
      simpa using (hasDerivAt_id X).const_mul (4 * C)
    have hsum : HasDerivAt (fun x : ℂ ↦ x ^ 2 + 4 * C * x) (2 * X + 4 * C) X := by
      simpa using (hasDerivAt_pow 2 X).fun_add h4
    exact (hsum.add_const (C ^ 2)).add_const 3
  refine (h1.fun_mul h2).congr_deriv ?_
  simp only [cubicHp]
  ring

private lemma hasDerivAt_cubicHp (C X : ℂ) : HasDerivAt (cubicHp C) (cubicHpp C X) X := by
  have h1 : HasDerivAt (fun x : ℂ ↦ -3 * x ^ 2) (-6 * X) X := by
    refine ((hasDerivAt_pow 2 X).const_mul (-3 : ℂ)).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun x : ℂ ↦ 6 * C * x) (6 * C) X := by
    simpa using (hasDerivAt_id X).const_mul (6 * C)
  exact ((h1.fun_sub h2).add_const (3 * C ^ 2)).sub_const 3

private lemma analyticAt_cubicH (C X : ℂ) : AnalyticAt ℂ (cubicH C) X :=
  (analyticAt_const.sub analyticAt_id).mul
    ((((analyticAt_id.pow 2).add (analyticAt_const.mul analyticAt_id)).add analyticAt_const).add
      analyticAt_const)

private lemma denom_factor_eq_cubicH (u : ℝ) (w : ℂ) :
    (2 + Complex.cosh ((u : ℂ) - w)) * ((Real.cosh u : ℂ) - Complex.cosh w) *
        (2 + Complex.cosh ((u : ℂ) + w)) =
      cubicH (Real.cosh u : ℂ) (Complex.cosh w) := by
  have h1 : Complex.cosh ((u : ℂ) - w) =
      (Real.cosh u : ℂ) * Complex.cosh w - (Real.sinh u : ℂ) * Complex.sinh w := by
    rw [Complex.cosh_sub, Complex.ofReal_cosh, Complex.ofReal_sinh]
  have h2 : Complex.cosh ((u : ℂ) + w) =
      (Real.cosh u : ℂ) * Complex.cosh w + (Real.sinh u : ℂ) * Complex.sinh w := by
    rw [Complex.cosh_add, Complex.ofReal_cosh, Complex.ofReal_sinh]
  have hsu : (Real.sinh u : ℂ) ^ 2 = (Real.cosh u : ℂ) ^ 2 - 1 := by
    have hr : Real.sinh u ^ 2 = Real.cosh u ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq u]
    exact_mod_cast hr
  have hsw : Complex.sinh w ^ 2 = Complex.cosh w ^ 2 - 1 := by
    linear_combination -Complex.cosh_sq_sub_sinh_sq w
  rw [h1, h2, cubicH]
  calc
    (2 + ((Real.cosh u : ℂ) * Complex.cosh w - (Real.sinh u : ℂ) * Complex.sinh w)) *
        ((Real.cosh u : ℂ) - Complex.cosh w) *
        (2 + ((Real.cosh u : ℂ) * Complex.cosh w + (Real.sinh u : ℂ) * Complex.sinh w))
      = ((2 + (Real.cosh u : ℂ) * Complex.cosh w) ^ 2 -
          (Real.sinh u : ℂ) ^ 2 * Complex.sinh w ^ 2) *
          ((Real.cosh u : ℂ) - Complex.cosh w) := by ring
    _ = ((2 + (Real.cosh u : ℂ) * Complex.cosh w) ^ 2 -
          ((Real.cosh u : ℂ) ^ 2 - 1) * (Complex.cosh w ^ 2 - 1)) *
          ((Real.cosh u : ℂ) - Complex.cosh w) := by rw [hsu, hsw]
    _ = ((Real.cosh u : ℂ) - Complex.cosh w) *
          (Complex.cosh w ^ 2 + 4 * (Real.cosh u : ℂ) * Complex.cosh w +
            (Real.cosh u : ℂ) ^ 2 + 3) := by ring

private lemma residue_affine_shift {F : ℂ → ℂ} (hFmero : ∀ w, MeromorphicAt F w)
    {k : ℝ} (hkC : (k : ℂ) ≠ 0) (β : ℝ) (z₀ : ℂ) :
    TauCeti.Contour.residue (fun z ↦ z * F ((k : ℂ) * z + Complex.I * (β : ℂ))) z₀ =
      (k : ℂ)⁻¹ *
        ((k : ℂ)⁻¹ * TauCeti.Contour.residue (fun v ↦ v * F v)
            ((k : ℂ) * z₀ + Complex.I * (β : ℂ)) -
          (k : ℂ)⁻¹ * (Complex.I * (β : ℂ)) *
            TauCeti.Contour.residue F ((k : ℂ) * z₀ + Complex.I * (β : ℂ))) := by
  let G : ℂ → ℂ := fun w ↦ ((k : ℂ)⁻¹ * w - (k : ℂ)⁻¹ * (Complex.I * (β : ℂ))) * F w
  have hcomp : (fun z ↦ z * F ((k : ℂ) * z + Complex.I * (β : ℂ))) =
      fun z ↦ G ((k : ℂ) * z + Complex.I * (β : ℂ)) := by
    ext z
    dsimp only [G]
    have hmul : (k : ℂ)⁻¹ * ((k : ℂ) * z + Complex.I * (β : ℂ)) -
        (k : ℂ)⁻¹ * (Complex.I * (β : ℂ)) = z := by
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hkC, one_mul]
      ring
    rw [hmul]
  let g₁ : ℂ → ℂ := fun v ↦ (k : ℂ)⁻¹ * (v * F v)
  let g₂ : ℂ → ℂ := fun v ↦ ((k : ℂ)⁻¹ * (Complex.I * (β : ℂ))) * F v
  have hsplit : G = g₁ - g₂ := by
    ext v
    simp only [Pi.sub_apply, G, g₁, g₂]
    ring
  have hm1 : ∀ w, MeromorphicAt g₁ w := fun w ↦
    analyticAt_const.meromorphicAt.mul (analyticAt_id.meromorphicAt.mul (hFmero w))
  have hm2 : ∀ w, MeromorphicAt g₂ w := fun w ↦
    analyticAt_const.meromorphicAt.mul (hFmero w)
  rw [hcomp, Complex.residue_comp_mul_add G (k : ℂ) (Complex.I * (β : ℂ)) z₀, hsplit,
    TauCeti.Contour.residue_sub (hm1 _) (hm2 _)]
  simp only [g₁, g₂, TauCeti.Contour.residue_const_mul]

private lemma residue_pair_zero_orbit {F : ℂ → ℂ} (hFeven : ∀ w, F (-w) = F w)
    (hFmero : ∀ w, MeromorphicAt F w) {k : ℝ} (hk : k ≠ 0) (u β : ℝ) :
    -(k : ℂ) *
        (TauCeti.Contour.residue (fun z ↦ z * F ((k : ℂ) * z + Complex.I * (β : ℂ)))
            (((u : ℂ) - Complex.I * (β : ℂ)) / (k : ℂ)) +
          TauCeti.Contour.residue (fun z ↦ z * F ((k : ℂ) * z + Complex.I * (β : ℂ)))
            ((-(u : ℂ) - Complex.I * (β : ℂ)) / (k : ℂ))) =
      -(2 / (k : ℂ)) * TauCeti.Contour.residue (fun v ↦ v * F v) (u : ℂ) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  rw [residue_affine_shift hFmero hkC β, residue_affine_shift hFmero hkC β]
  have hw0 : (k : ℂ) * (((u : ℂ) - Complex.I * (β : ℂ)) / (k : ℂ)) + Complex.I * (β : ℂ) =
      (u : ℂ) := by field_simp [hkC]; ring
  have hw1 : (k : ℂ) * ((-(u : ℂ) - Complex.I * (β : ℂ)) / (k : ℂ)) + Complex.I * (β : ℂ) =
      -(u : ℂ) := by field_simp [hkC]; ring
  rw [hw0, hw1, Complex.residue_mul_id_even_neg hFeven]
  have heven := Complex.residue_even_add_neg_eq_zero hFeven (u : ℂ)
  field_simp [hkC]
  linear_combination (Complex.I * (β : ℂ)) * heven

private lemma residue_pair_shift_pi_I {F : ℂ → ℂ} (hFeven : ∀ w, F (-w) = F w)
    (hFper : ∀ w, F (w + 2 * (Real.pi : ℂ) * Complex.I) = F w)
    (hFmero : ∀ w, MeromorphicAt F w) {k : ℝ} (hk : k ≠ 0) (x : ℂ) (β : ℝ) :
    -(k : ℂ) *
        (TauCeti.Contour.residue (fun z ↦ z * F ((k : ℂ) * z + Complex.I * (β : ℂ)))
            ((x - Complex.I * (β : ℂ) + Complex.I * (Real.pi : ℂ)) / (k : ℂ)) +
          TauCeti.Contour.residue (fun z ↦ z * F ((k : ℂ) * z + Complex.I * (β : ℂ)))
            ((-x - Complex.I * (β : ℂ) + Complex.I * (Real.pi : ℂ)) / (k : ℂ))) =
      -(2 / (k : ℂ)) *
        TauCeti.Contour.residue (fun v ↦ v * F (v + (Real.pi : ℂ) * Complex.I)) x := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  rw [residue_affine_shift hFmero hkC β, residue_affine_shift hFmero hkC β]
  set w₂ : ℂ := x + Complex.I * (Real.pi : ℂ)
  have hw2 : (k : ℂ) * ((x - Complex.I * (β : ℂ) + Complex.I * (Real.pi : ℂ)) / (k : ℂ)) +
      Complex.I * (β : ℂ) = w₂ := by simp only [w₂]; field_simp [hkC]; ring
  have hw3 : (k : ℂ) * ((-x - Complex.I * (β : ℂ) + Complex.I * (Real.pi : ℂ)) / (k : ℂ)) +
      Complex.I * (β : ℂ) = -w₂ + 2 * (Real.pi : ℂ) * Complex.I := by
    simp only [w₂]; field_simp [hkC]; ring
  rw [hw2, hw3]
  have hF_shift : TauCeti.Contour.residue F (-w₂ + 2 * (Real.pi : ℂ) * Complex.I) =
      TauCeti.Contour.residue F (-w₂) := by
    rw [← Complex.residue_comp_add_right F (2 * (Real.pi : ℂ) * Complex.I) (-w₂)]
    simp_rw [hFper]
  have hId_shift : TauCeti.Contour.residue (fun v ↦ v * F v) (-w₂ + 2 * (Real.pi : ℂ) * Complex.I) =
      TauCeti.Contour.residue (fun v ↦ v * F v) w₂ -
        2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue F w₂ := by
    rw [← Complex.residue_comp_add_right (fun v ↦ v * F v)
      (2 * (Real.pi : ℂ) * Complex.I) (-w₂)]
    let a₁ : ℂ → ℂ := fun z ↦ z * F z
    let a₂ : ℂ → ℂ := fun z ↦ (2 * (Real.pi : ℂ) * Complex.I) * F z
    have hrew : (fun z ↦ (z + 2 * (Real.pi : ℂ) * Complex.I) *
        F (z + 2 * (Real.pi : ℂ) * Complex.I)) = a₁ + a₂ := by
      ext z
      simp only [Pi.add_apply, a₁, a₂, hFper z]
      ring
    have hm1 : MeromorphicAt a₁ (-w₂) := analyticAt_id.meromorphicAt.mul (hFmero (-w₂))
    have hm2 : MeromorphicAt a₂ (-w₂) :=
      (analyticAt_const :
        AnalyticAt ℂ (fun _ ↦ 2 * (Real.pi : ℂ) * Complex.I) _).meromorphicAt.mul (hFmero (-w₂))
    have hadd := TauCeti.Contour.residue_add hm1 hm2
    rw [hrew, hadd]
    simp only [a₁, a₂, TauCeti.Contour.residue_const_mul, Complex.residue_mul_id_even_neg hFeven]
    have heven := Complex.residue_even_add_neg_eq_zero hFeven w₂
    linear_combination (2 * (Real.pi : ℂ) * Complex.I) * heven
  have hshift_x : TauCeti.Contour.residue (fun v ↦ v * F (v + (Real.pi : ℂ) * Complex.I)) x =
      TauCeti.Contour.residue (fun v ↦ v * F v) w₂ -
        (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue F w₂ := by
    have hrew : (fun v ↦ v * F (v + (Real.pi : ℂ) * Complex.I)) =
        fun v ↦ (fun z ↦ (z - (Real.pi : ℂ) * Complex.I) * F z)
          (v + (Real.pi : ℂ) * Complex.I) := by
      ext v
      dsimp only
      ring_nf
    rw [hrew, Complex.residue_comp_add_right (fun z ↦ (z - (Real.pi : ℂ) * Complex.I) * F z)]
    have hw2' : x + (Real.pi : ℂ) * Complex.I = w₂ := by simp only [w₂]; ring
    have hsub : (fun z ↦ (z - (Real.pi : ℂ) * Complex.I) * F z) =
        (fun z ↦ z * F z) - fun z ↦ (Real.pi : ℂ) * Complex.I * F z := by
      ext z
      simp only [Pi.sub_apply]
      ring
    have hrsub := TauCeti.Contour.residue_sub
      (f := fun z ↦ z * F z) (g := fun z ↦ (Real.pi : ℂ) * Complex.I * F z)
      (analyticAt_id.meromorphicAt.mul (hFmero w₂))
      ((analyticAt_const :
        AnalyticAt ℂ (fun _ ↦ (Real.pi : ℂ) * Complex.I) _).meromorphicAt.mul (hFmero w₂))
      (z₀ := w₂)
    rw [hw2', hsub, hrsub]
    simp only [TauCeti.Contour.residue_const_mul]
  rw [hF_shift, hId_shift, hshift_x]
  have heven := Complex.residue_even_add_neg_eq_zero hFeven w₂
  field_simp [hkC]
  linear_combination (Complex.I * (β : ℂ)) * heven

private lemma residue_sum_six_poles_cosh {F : ℂ → ℂ} (hFeven : ∀ w, F (-w) = F w)
    (hFper : ∀ w, F (w + 2 * (Real.pi : ℂ) * Complex.I) = F w)
    (hFmero : ∀ w, MeromorphicAt F w) {k : ℝ} (hk : k ≠ 0) (u β : ℝ) :
    -(k : ℂ) * ∑ j : Fin 6,
        TauCeti.Contour.residue (fun z ↦ z * F ((k : ℂ) * z + Complex.I * (β : ℂ)))
          (twoSolitonStripPole u k β j 0) =
      -(2 / (k : ℂ)) *
        (TauCeti.Contour.residue (fun v ↦ v * F v) (u : ℂ) +
          TauCeti.Contour.residue (fun v ↦ v * F (v + (Real.pi : ℂ) * Complex.I))
            ((u - Real.arcosh 2 : ℝ) : ℂ) +
          TauCeti.Contour.residue (fun v ↦ v * F (v + (Real.pi : ℂ) * Complex.I))
            ((u + Real.arcosh 2 : ℝ) : ℂ)) := by
  rw [Fin.sum_univ_six]
  simp only [twoSolitonStripPole_zero, twoSolitonStripPole_one, twoSolitonStripPole_two,
    twoSolitonStripPole_three, twoSolitonStripPole_four, twoSolitonStripPole_five,
    Int.cast_zero, mul_zero, add_zero]
  have h01 := residue_pair_zero_orbit hFeven hFmero hk u β
  have h23 := residue_pair_shift_pi_I hFeven hFper hFmero hk ((u - Real.arcosh 2 : ℝ) : ℂ) β
  have h45 := residue_pair_shift_pi_I hFeven hFper hFmero hk ((u + Real.arcosh 2 : ℝ) : ℂ) β
  have hp2 : (((u - Real.arcosh 2 : ℝ) : ℂ) - Complex.I * (β : ℂ) + Complex.I * (Real.pi : ℂ)) /
      (k : ℂ) =
      ((u : ℂ) - Complex.I * (β : ℂ) + Complex.I * (Real.pi : ℂ) -
        (Real.arcosh 2 : ℂ)) / (k : ℂ) := by push_cast; ring
  have hp3 : (-((u - Real.arcosh 2 : ℝ) : ℂ) - Complex.I * (β : ℂ) + Complex.I * (Real.pi : ℂ)) /
      (k : ℂ) =
      (-(u : ℂ) - Complex.I * (β : ℂ) + Complex.I * (Real.pi : ℂ) +
        (Real.arcosh 2 : ℂ)) / (k : ℂ) := by push_cast; ring
  have hp4 : (((u + Real.arcosh 2 : ℝ) : ℂ) - Complex.I * (β : ℂ) + Complex.I * (Real.pi : ℂ)) /
      (k : ℂ) =
      ((u : ℂ) - Complex.I * (β : ℂ) + Complex.I * (Real.pi : ℂ) +
        (Real.arcosh 2 : ℂ)) / (k : ℂ) := by push_cast; ring
  have hp5 : (-((u + Real.arcosh 2 : ℝ) : ℂ) - Complex.I * (β : ℂ) + Complex.I * (Real.pi : ℂ)) /
      (k : ℂ) =
      (-(u : ℂ) - Complex.I * (β : ℂ) + Complex.I * (Real.pi : ℂ) -
        (Real.arcosh 2 : ℂ)) / (k : ℂ) := by push_cast; ring
  rw [hp2, hp3] at h23
  rw [hp4, hp5] at h45
  linear_combination h01 + h23 + h45

private lemma residue_mul_id_comp_cosh_div_sq {N N' H H' H'' : ℂ → ℂ} {s v₀ : ℂ}
    (hN : ∀ X, HasDerivAt N (N' X) X)
    (hNan : AnalyticAt ℂ N (s * Complex.cosh v₀)) (hH : ∀ X, HasDerivAt H (H' X) X)
    (hH' : ∀ X, HasDerivAt H' (H'' X) X) (hHan : AnalyticAt ℂ H (s * Complex.cosh v₀))
    (hH0 : H (s * Complex.cosh v₀) = 0) (hH'0 : H' (s * Complex.cosh v₀) ≠ 0)
    (hY0 : s * Complex.sinh v₀ ≠ 0) :
    TauCeti.Contour.residue (fun v ↦ v * (N (s * Complex.cosh v) / H (s * Complex.cosh v) ^ 2)) v₀ =
      N (s * Complex.cosh v₀) / (H' (s * Complex.cosh v₀) ^ 2 * (s * Complex.sinh v₀) ^ 2) +
        v₀ * ((N' (s * Complex.cosh v₀) * H' (s * Complex.cosh v₀) -
            N (s * Complex.cosh v₀) * H'' (s * Complex.cosh v₀)) * (s * Complex.sinh v₀) ^ 2 -
            N (s * Complex.cosh v₀) * H' (s * Complex.cosh v₀) * (s * Complex.cosh v₀)) /
          (H' (s * Complex.cosh v₀) ^ 3 * (s * Complex.sinh v₀) ^ 3) := by
  let X₀ := s * Complex.cosh v₀
  let Y₀ := s * Complex.sinh v₀
  let g : ℂ → ℂ := fun v ↦ v * N (s * Complex.cosh v)
  let h : ℂ → ℂ := fun v ↦ H (s * Complex.cosh v)
  have hcos_d : ∀ v : ℂ, HasDerivAt (fun w ↦ s * Complex.cosh w) (s * Complex.sinh v) v :=
    fun v ↦ (Complex.hasDerivAt_cosh v).const_mul s
  have hsin_d : ∀ v : ℂ, HasDerivAt (fun w ↦ s * Complex.sinh w) (s * Complex.cosh v) v :=
    fun v ↦ (Complex.hasDerivAt_sinh v).const_mul s
  have hsc_an : AnalyticAt ℂ (fun v : ℂ ↦ s * Complex.cosh v) v₀ :=
    AnalyticAt.mul analyticAt_const Complex.analyticAt_cosh
  have hg_an : AnalyticAt ℂ g v₀ :=
    analyticAt_id.mul (AnalyticAt.comp (g := N) (f := fun v : ℂ ↦ s * Complex.cosh v)
      hNan hsc_an)
  have hh_an : AnalyticAt ℂ h v₀ :=
    AnalyticAt.comp (g := H) (f := fun v : ℂ ↦ s * Complex.cosh v) hHan hsc_an
  have hg_d : HasDerivAt g (N X₀ + v₀ * (N' X₀ * Y₀)) v₀ := by
    have hcomp : HasDerivAt (fun v : ℂ ↦ N (s * Complex.cosh v)) (N' X₀ * Y₀) v₀ :=
      (hN X₀).comp v₀ (hcos_d v₀)
    have hid : HasDerivAt (fun v : ℂ ↦ v) 1 v₀ := hasDerivAt_id v₀
    refine (hid.fun_mul hcomp).congr_deriv ?_
    simp only [X₀, Y₀]
    ring
  have hh_d : ∀ v : ℂ, HasDerivAt h (H' (s * Complex.cosh v) * (s * Complex.sinh v)) v :=
    fun v ↦ (hH (s * Complex.cosh v)).comp v (hcos_d v)
  have hh_d1 : deriv h = fun v ↦ H' (s * Complex.cosh v) * (s * Complex.sinh v) :=
    funext fun v ↦ (hh_d v).deriv
  have hh_d2 : HasDerivAt (deriv h) (H'' X₀ * Y₀ ^ 2 + H' X₀ * X₀) v₀ := by
    rw [hh_d1]
    have h1 : HasDerivAt (fun v : ℂ ↦ H' (s * Complex.cosh v)) (H'' X₀ * Y₀) v₀ :=
      (hH' X₀).comp v₀ (hcos_d v₀)
    refine (h1.fun_mul (hsin_d v₀)).congr_deriv ?_
    simp only [X₀, Y₀]
    ring
  have hh_iter2 : iteratedDeriv 2 h v₀ = H'' X₀ * Y₀ ^ 2 + H' X₀ * X₀ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact hh_d2.deriv
  have hh1_ne : deriv h v₀ ≠ 0 := by
    rw [(hh_d v₀).deriv]
    exact mul_ne_zero hH'0 hY0
  have hrew : (fun v ↦ v * (N (s * Complex.cosh v) / H (s * Complex.cosh v) ^ 2)) =
      fun v ↦ g v / h v ^ 2 := by
    ext v
    simp only [g, h]
    ring
  rw [hrew, Complex.residue_div_sq_of_simple_zero hg_an hh_an hH0 hh1_ne, hg_d.deriv,
    (hh_d v₀).deriv, hh_iter2]
  dsimp only [X₀, Y₀]
  field_simp [hH'0, hY0]
  ring

private lemma arcosh_two_cosh_sinh :
    Real.cosh (Real.arcosh 2) = 2 ∧ Real.sinh (Real.arcosh 2) = √3 := by
  refine ⟨Real.cosh_arcosh (by norm_num), ?_⟩
  rw [Real.sinh_arcosh (by norm_num)]
  norm_num

private lemma orbit_roots_eval (u : ℝ) :
    (-Complex.cosh ((u - Real.arcosh 2 : ℝ) : ℂ) =
      -2 * (Real.cosh u : ℂ) + (√3 : ℂ) * (Real.sinh u : ℂ)) ∧
    (-Complex.sinh ((u - Real.arcosh 2 : ℝ) : ℂ) =
      (√3 : ℂ) * (Real.cosh u : ℂ) - 2 * (Real.sinh u : ℂ)) ∧
    (-Complex.cosh ((u + Real.arcosh 2 : ℝ) : ℂ) =
      -2 * (Real.cosh u : ℂ) - (√3 : ℂ) * (Real.sinh u : ℂ)) ∧
    (-Complex.sinh ((u + Real.arcosh 2 : ℝ) : ℂ) =
      -(√3 : ℂ) * (Real.cosh u : ℂ) - 2 * (Real.sinh u : ℂ)) := by
  obtain ⟨hca, hsa⟩ := arcosh_two_cosh_sinh
  have h1 : Real.cosh (u - Real.arcosh 2) = 2 * Real.cosh u - √3 * Real.sinh u := by
    rw [Real.cosh_sub, hca, hsa]; ring
  have h2 : Real.sinh (u - Real.arcosh 2) = 2 * Real.sinh u - √3 * Real.cosh u := by
    rw [Real.sinh_sub, hca, hsa]; ring
  have h3 : Real.cosh (u + Real.arcosh 2) = 2 * Real.cosh u + √3 * Real.sinh u := by
    rw [Real.cosh_add, hca, hsa]; ring
  have h4 : Real.sinh (u + Real.arcosh 2) = 2 * Real.sinh u + √3 * Real.cosh u := by
    rw [Real.sinh_add, hca, hsa]; ring
  rw [← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, h1, h2, h3, h4]
  push_cast
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma orbit_root_eval_algebra {C S s3 : ℂ} (hcs : C ^ 2 - S ^ 2 = 1) (hs3 : s3 ^ 2 = 3) :
    cubicH C C = 0 ∧
    cubicH C (-2 * C + s3 * S) = 0 ∧
    cubicHp C C = -3 * (2 * C ^ 2 + 1) ∧
    cubicHp C (-2 * C + s3 * S) = 6 * S * (s3 * C - S) ∧
    (s3 * C - S) * (s3 * C + S) = 2 * C ^ 2 + 1 ∧
    (s3 * C - 2 * S) * (-s3 * C - 2 * S) = C ^ 2 - 4 ∧
    C * (-2 * C + s3 * S) + (-2 * C + s3 * S) ^ 2 + 1 = (s3 * C - S) * (s3 * C - 2 * S) := by
  refine ⟨by simp [cubicH], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfac : (-2 * C + s3 * S) ^ 2 + 4 * C * (-2 * C + s3 * S) + C ^ 2 + 3 = 0 := by
      linear_combination S ^ 2 * hs3 - 3 * hcs
    simp only [cubicH, hfac, mul_zero]
  · simp only [cubicHp]; ring
  · simp only [cubicHp]; linear_combination -3 * S ^ 2 * hs3 + 3 * hcs
  · linear_combination C ^ 2 * hs3 + hcs
  · linear_combination -C ^ 2 * hs3 - 4 * hcs
  · linear_combination (2 - s3 ^ 2) * hcs - hs3

private lemma sixPoleAlgebraSetup {u : ℝ} (hu0 : u ≠ 0) (hua : |u| ≠ Real.arcosh 2) :
    let C : ℂ := (Real.cosh u : ℂ)
    let S : ℂ := (Real.sinh u : ℂ)
    let s3 : ℂ := (√3 : ℂ)
    (C ^ 2 - S ^ 2 = 1 ∧ s3 ^ 2 = 3) ∧
    (S ≠ 0 ∧ 2 * C ^ 2 + 1 ≠ 0 ∧ C ^ 2 - 4 ≠ 0) ∧
    (cubicH C C = 0 ∧ cubicH C (-2 * C + s3 * S) = 0 ∧ cubicH C (-2 * C - s3 * S) = 0) ∧
    (cubicHp C C ≠ 0 ∧ cubicHp C (-2 * C + s3 * S) ≠ 0 ∧ cubicHp C (-2 * C - s3 * S) ≠ 0) ∧
    (s3 * C - S ≠ 0 ∧ s3 * C + S ≠ 0 ∧ s3 * C - 2 * S ≠ 0 ∧ -s3 * C - 2 * S ≠ 0) := by
  have hS : (Real.sinh u : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sinh_eq_zero.not.mpr hu0)
  have h2C2 : 2 * (Real.cosh u : ℂ) ^ 2 + 1 ≠ 0 := by
    have hr : (2 : ℝ) * Real.cosh u ^ 2 + 1 ≠ 0 := by positivity
    exact_mod_cast hr
  have hC2_4 : (Real.cosh u : ℂ) ^ 2 - 4 ≠ 0 := by
    have hne : Real.cosh u ≠ 2 := fun h ↦ hua (by rw [← Real.arcosh_cosh_eq_abs, h])
    have hpos2 : Real.cosh u + 2 ≠ 0 := by linarith [Real.cosh_pos u]
    have hr : Real.cosh u ^ 2 - 4 ≠ 0 := fun h0 ↦
      (mul_eq_zero.mp (show (Real.cosh u - 2) * (Real.cosh u + 2) = 0 by linarith)).elim
        (fun h ↦ hne (sub_eq_zero.mp h)) hpos2
    exact_mod_cast hr
  have hcs : (Real.cosh u : ℂ) ^ 2 - (Real.sinh u : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq u
  have hs3 : (√3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  let C : ℂ := (Real.cosh u : ℂ)
  let S : ℂ := (Real.sinh u : ℂ)
  let s3 : ℂ := (√3 : ℂ)
  obtain ⟨hH0, hH2, hHp0, hHp2, hprodA, hprodY, _⟩ := orbit_root_eval_algebra hcs hs3
  obtain ⟨_, hH4, _, hHp4, _, _, _⟩ :=
    orbit_root_eval_algebra hcs (show (-s3) ^ 2 = 3 by linear_combination hs3)
  have hH4' : cubicH C (-2 * C - s3 * S) = 0 := by
    convert hH4 using 2; ring
  have hHp4' : cubicHp C (-2 * C - s3 * S) = -6 * S * (s3 * C + S) := by
    have heq : -2 * C - s3 * S = -2 * C + -s3 * S := by ring
    rw [heq, hHp4]; ring
  have hA2 : s3 * C - S ≠ 0 := left_ne_zero_of_mul (hprodA.symm ▸ h2C2)
  have hA4 : s3 * C + S ≠ 0 := right_ne_zero_of_mul (hprodA.symm ▸ h2C2)
  have hY2 : s3 * C - 2 * S ≠ 0 := left_ne_zero_of_mul (hprodY.symm ▸ hC2_4)
  have hY4 : -s3 * C - 2 * S ≠ 0 := right_ne_zero_of_mul (hprodY.symm ▸ hC2_4)
  refine ⟨⟨hcs, hs3⟩, ⟨hS, h2C2, hC2_4⟩, ⟨hH0, hH2, hH4'⟩, ⟨?_, ?_, ?_⟩, ⟨hA2, hA4, hY2, hY4⟩⟩
  · rw [hHp0]; exact mul_ne_zero (by norm_num) h2C2
  · rw [hHp2]; exact mul_ne_zero (mul_ne_zero (by norm_num) hS) hA2
  · rw [hHp4']; exact mul_ne_zero (mul_ne_zero (by norm_num) hS) hA4

private lemma residue_sum_six_poles_of_num {N N' : ℂ → ℂ} {u k β : ℝ}
    (hk : k ≠ 0) (hu0 : u ≠ 0) (hua : |u| ≠ Real.arcosh 2)
    (hN : ∀ X, HasDerivAt N (N' X) X) (hNan : ∀ X, AnalyticAt ℂ N X) :
    -(k : ℂ) * ∑ j : Fin 6,
        TauCeti.Contour.residue
          (fun z ↦ z * (N (Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ))) /
            cubicH (Real.cosh u : ℂ)
              (Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ))) ^ 2))
          (twoSolitonStripPole u k β j 0) =
      -(2 / (k : ℂ)) *
        ((N (Real.cosh u : ℂ) / (cubicHp (Real.cosh u : ℂ) (Real.cosh u : ℂ) ^ 2 *
              (Real.sinh u : ℂ) ^ 2) +
            (u : ℂ) * ((N' (Real.cosh u : ℂ) * cubicHp (Real.cosh u : ℂ) (Real.cosh u : ℂ) -
                N (Real.cosh u : ℂ) * cubicHpp (Real.cosh u : ℂ) (Real.cosh u : ℂ)) *
                  (Real.sinh u : ℂ) ^ 2 -
                N (Real.cosh u : ℂ) * cubicHp (Real.cosh u : ℂ) (Real.cosh u : ℂ) *
                  (Real.cosh u : ℂ)) /
              (cubicHp (Real.cosh u : ℂ) (Real.cosh u : ℂ) ^ 3 * (Real.sinh u : ℂ) ^ 3)) +
          (N (-2 * (Real.cosh u : ℂ) + (√3 : ℂ) * (Real.sinh u : ℂ)) /
              (cubicHp (Real.cosh u : ℂ)
                  (-2 * (Real.cosh u : ℂ) + (√3 : ℂ) * (Real.sinh u : ℂ)) ^ 2 *
                ((√3 : ℂ) * (Real.cosh u : ℂ) - 2 * (Real.sinh u : ℂ)) ^ 2) +
            ((u : ℂ) - (Real.arcosh 2 : ℂ)) *
                ((N' (-2 * (Real.cosh u : ℂ) + (√3 : ℂ) * (Real.sinh u : ℂ)) *
                      cubicHp (Real.cosh u : ℂ)
                        (-2 * (Real.cosh u : ℂ) + (√3 : ℂ) * (Real.sinh u : ℂ)) -
                    N (-2 * (Real.cosh u : ℂ) + (√3 : ℂ) * (Real.sinh u : ℂ)) *
                      cubicHpp (Real.cosh u : ℂ)
                        (-2 * (Real.cosh u : ℂ) + (√3 : ℂ) * (Real.sinh u : ℂ))) *
                    ((√3 : ℂ) * (Real.cosh u : ℂ) - 2 * (Real.sinh u : ℂ)) ^ 2 -
                  N (-2 * (Real.cosh u : ℂ) + (√3 : ℂ) * (Real.sinh u : ℂ)) *
                    cubicHp (Real.cosh u : ℂ)
                      (-2 * (Real.cosh u : ℂ) + (√3 : ℂ) * (Real.sinh u : ℂ)) *
                    (-2 * (Real.cosh u : ℂ) + (√3 : ℂ) * (Real.sinh u : ℂ))) /
              (cubicHp (Real.cosh u : ℂ)
                  (-2 * (Real.cosh u : ℂ) + (√3 : ℂ) * (Real.sinh u : ℂ)) ^ 3 *
                ((√3 : ℂ) * (Real.cosh u : ℂ) - 2 * (Real.sinh u : ℂ)) ^ 3)) +
          (N (-2 * (Real.cosh u : ℂ) - (√3 : ℂ) * (Real.sinh u : ℂ)) /
              (cubicHp (Real.cosh u : ℂ)
                  (-2 * (Real.cosh u : ℂ) - (√3 : ℂ) * (Real.sinh u : ℂ)) ^ 2 *
                (-(√3 : ℂ) * (Real.cosh u : ℂ) - 2 * (Real.sinh u : ℂ)) ^ 2) +
            ((u : ℂ) + (Real.arcosh 2 : ℂ)) *
                ((N' (-2 * (Real.cosh u : ℂ) - (√3 : ℂ) * (Real.sinh u : ℂ)) *
                      cubicHp (Real.cosh u : ℂ)
                        (-2 * (Real.cosh u : ℂ) - (√3 : ℂ) * (Real.sinh u : ℂ)) -
                    N (-2 * (Real.cosh u : ℂ) - (√3 : ℂ) * (Real.sinh u : ℂ)) *
                      cubicHpp (Real.cosh u : ℂ)
                        (-2 * (Real.cosh u : ℂ) - (√3 : ℂ) * (Real.sinh u : ℂ))) *
                    (-(√3 : ℂ) * (Real.cosh u : ℂ) - 2 * (Real.sinh u : ℂ)) ^ 2 -
                  N (-2 * (Real.cosh u : ℂ) - (√3 : ℂ) * (Real.sinh u : ℂ)) *
                    cubicHp (Real.cosh u : ℂ)
                      (-2 * (Real.cosh u : ℂ) - (√3 : ℂ) * (Real.sinh u : ℂ)) *
                    (-2 * (Real.cosh u : ℂ) - (√3 : ℂ) * (Real.sinh u : ℂ))) /
              (cubicHp (Real.cosh u : ℂ)
                  (-2 * (Real.cosh u : ℂ) - (√3 : ℂ) * (Real.sinh u : ℂ)) ^ 3 *
                (-(√3 : ℂ) * (Real.cosh u : ℂ) - 2 * (Real.sinh u : ℂ)) ^ 3))) := by
  let F : ℂ → ℂ := fun w ↦
    N (Complex.cosh w) / cubicH (Real.cosh u : ℂ) (Complex.cosh w) ^ 2
  have hFeven : ∀ w, F (-w) = F w := fun w ↦ by simp only [F, Complex.cosh_neg]
  have hFper : ∀ w, F (w + 2 * (Real.pi : ℂ) * Complex.I) = F w := fun w ↦ by
    have hc : Complex.cosh (w + 2 * (Real.pi : ℂ) * Complex.I) = Complex.cosh w := by
      have h1 := Complex.cosh_add_pi_mul_I (w + (Real.pi : ℂ) * Complex.I)
      have h2 := Complex.cosh_add_pi_mul_I w
      have hadd : w + 2 * (Real.pi : ℂ) * Complex.I =
          w + (Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by ring
      rw [hadd, h1, h2, neg_neg]
    simp only [F, hc]
  have hFmero : ∀ w, MeromorphicAt F w := fun w ↦
    ((hNan (Complex.cosh w)).comp Complex.analyticAt_cosh).meromorphicAt.div
      (((analyticAt_cubicH (Real.cosh u : ℂ) (Complex.cosh w)).comp
        Complex.analyticAt_cosh).meromorphicAt.pow 2)
  have h6 := residue_sum_six_poles_cosh hFeven hFper hFmero hk u β
  obtain ⟨_, ⟨hS, _, _⟩, ⟨hH0, hH2, hH4⟩, ⟨hHp0, hHp2, hHp4⟩, ⟨_, _, hY2, hY4⟩⟩ :=
    sixPoleAlgebraSetup hu0 hua
  obtain ⟨hc2, hs2, hc4, hs4⟩ := orbit_roots_eval u
  have hu_c : (1 : ℂ) * Complex.cosh (u : ℂ) = (Real.cosh u : ℂ) := by
    rw [one_mul, Complex.ofReal_cosh]
  have hu_s : (1 : ℂ) * Complex.sinh (u : ℂ) = (Real.sinh u : ℂ) := by
    rw [one_mul, Complex.ofReal_sinh]
  have hm2_c : (-1 : ℂ) * Complex.cosh ((u - Real.arcosh 2 : ℝ) : ℂ) =
      -2 * (Real.cosh u : ℂ) + (√3 : ℂ) * (Real.sinh u : ℂ) := by
    rw [neg_one_mul]; exact hc2
  have hm2_s : (-1 : ℂ) * Complex.sinh ((u - Real.arcosh 2 : ℝ) : ℂ) =
      (√3 : ℂ) * (Real.cosh u : ℂ) - 2 * (Real.sinh u : ℂ) := by
    rw [neg_one_mul]; exact hs2
  have hm4_c : (-1 : ℂ) * Complex.cosh ((u + Real.arcosh 2 : ℝ) : ℂ) =
      -2 * (Real.cosh u : ℂ) - (√3 : ℂ) * (Real.sinh u : ℂ) := by
    rw [neg_one_mul]; exact hc4
  have hm4_s : (-1 : ℂ) * Complex.sinh ((u + Real.arcosh 2 : ℝ) : ℂ) =
      -(√3 : ℂ) * (Real.cosh u : ℂ) - 2 * (Real.sinh u : ℂ) := by
    rw [neg_one_mul]; exact hs4
  have hres0 := residue_mul_id_comp_cosh_div_sq (s := (1 : ℂ)) (v₀ := (u : ℂ))
    hN (by rw [hu_c]; exact hNan _) (hasDerivAt_cubicH (Real.cosh u : ℂ))
    (hasDerivAt_cubicHp (Real.cosh u : ℂ))
    (by rw [hu_c]; exact analyticAt_cubicH (Real.cosh u : ℂ) _)
    (by rw [hu_c]; exact hH0) (by rw [hu_c]; exact hHp0) (by rw [hu_s]; exact hS)
  have hres2 := residue_mul_id_comp_cosh_div_sq (s := (-1 : ℂ))
    (v₀ := ((u - Real.arcosh 2 : ℝ) : ℂ)) hN (by rw [hm2_c]; exact hNan _)
    (hasDerivAt_cubicH (Real.cosh u : ℂ)) (hasDerivAt_cubicHp (Real.cosh u : ℂ))
    (by rw [hm2_c]; exact analyticAt_cubicH (Real.cosh u : ℂ) _)
    (by rw [hm2_c]; exact hH2) (by rw [hm2_c]; exact hHp2) (by rw [hm2_s]; exact hY2)
  have hres4 := residue_mul_id_comp_cosh_div_sq (s := (-1 : ℂ))
    (v₀ := ((u + Real.arcosh 2 : ℝ) : ℂ)) hN (by rw [hm4_c]; exact hNan _)
    (hasDerivAt_cubicH (Real.cosh u : ℂ)) (hasDerivAt_cubicHp (Real.cosh u : ℂ))
    (by rw [hm4_c]; exact analyticAt_cubicH (Real.cosh u : ℂ) _)
    (by rw [hm4_c]; exact hH4) (by rw [hm4_c]; exact hHp4) (by rw [hm4_s]; exact hY4)
  have h0_eq : (fun v ↦ v * F v) = fun v ↦ v * (N ((1 : ℂ) * Complex.cosh v) /
      cubicH (Real.cosh u : ℂ) ((1 : ℂ) * Complex.cosh v) ^ 2) := by
    ext v; simp only [F, one_mul]
  have hshift_eq : (fun v ↦ v * F (v + (Real.pi : ℂ) * Complex.I)) =
      fun v ↦ v * (N ((-1 : ℂ) * Complex.cosh v) /
        cubicH (Real.cosh u : ℂ) ((-1 : ℂ) * Complex.cosh v) ^ 2) := by
    ext v; simp only [F, Complex.cosh_add_pi_mul_I, neg_one_mul]
  change -(k : ℂ) * ∑ j : Fin 6, TauCeti.Contour.residue
      (fun z ↦ z * F ((k : ℂ) * z + Complex.I * (β : ℂ))) (twoSolitonStripPole u k β j 0) = _
  rw [h6, h0_eq, hres0, hshift_eq, hres2, hres4, hu_c, hu_s, hm2_c, hm2_s, hm4_c, hm4_s]
  simp only [Complex.ofReal_sub, Complex.ofReal_add]

private def numG (C X : ℂ) : ℂ :=
  36 * (C ^ 2 - 1) * (C * X + X ^ 2 + 1) ^ 2

private def numGp (C X : ℂ) : ℂ :=
  72 * (C ^ 2 - 1) * (C * X + X ^ 2 + 1) * (C + 2 * X)

private lemma hasDerivAt_numG (C X : ℂ) : HasDerivAt (numG C) (numGp C X) X := by
  have hcx : HasDerivAt (fun x : ℂ ↦ C * x) C X := by
    simpa using (hasDerivAt_id X).const_mul C
  have hpoly : HasDerivAt (fun x : ℂ ↦ C * x + x ^ 2 + 1) (C + 2 * X) X := by
    simpa using (hcx.fun_add (hasDerivAt_pow 2 X)).add_const 1
  refine ((hpoly.pow 2).const_mul (36 * (C ^ 2 - 1))).congr_deriv ?_
  simp only [numGp, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

private lemma analyticAt_numG (C X : ℂ) : AnalyticAt ℂ (numG C) X :=
  analyticAt_const.mul
    ((((analyticAt_const.mul analyticAt_id).add (analyticAt_id.pow 2)).add
      analyticAt_const).pow 2)

private def numW (C k X : ℂ) : ℂ :=
  18 * k ^ 2 * (X ^ 2 - 1) * (1 + C * (C + X)) ^ 2 +
    (27 / 2 : ℂ) * (1 + 2 * C * X) ^ 2 * (2 + (C + X) ^ 2)

private def numWp (C k X : ℂ) : ℂ :=
  18 * k ^ 2 * (2 * X * (1 + C * (C + X)) ^ 2 +
      (X ^ 2 - 1) * (2 * (1 + C * (C + X)) * C)) +
    (27 / 2 : ℂ) * (4 * C * (1 + 2 * C * X) * (2 + (C + X) ^ 2) +
      (1 + 2 * C * X) ^ 2 * (2 * (C + X)))

private lemma hasDerivAt_numW (C k X : ℂ) : HasDerivAt (numW C k) (numWp C k X) X := by
  have hA : HasDerivAt (fun x : ℂ ↦ x ^ 2 - 1) (2 * X) X := by
    simpa using (hasDerivAt_pow 2 X).sub_const 1
  have hB : HasDerivAt (fun x : ℂ ↦ 1 + C * (C + x)) C X := by
    have hcx : HasDerivAt (fun x : ℂ ↦ C + x) 1 X := by
      simpa using (hasDerivAt_const X C).fun_add (hasDerivAt_id X)
    simpa using (hasDerivAt_const X (1 : ℂ)).fun_add (hcx.const_mul C)
  have hB2 : HasDerivAt (fun x : ℂ ↦ (1 + C * (C + x)) ^ 2) (2 * (1 + C * (C + X)) * C) X := by
    simpa [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hB.fun_pow 2
  have hT1 : HasDerivAt (fun x : ℂ ↦ 18 * k ^ 2 * (x ^ 2 - 1) * (1 + C * (C + x)) ^ 2)
      (18 * k ^ 2 * (2 * X * (1 + C * (C + X)) ^ 2 +
        (X ^ 2 - 1) * (2 * (1 + C * (C + X)) * C))) X := by
    have hm := (hA.fun_mul hB2).const_mul (18 * k ^ 2)
    have heq : (fun x : ℂ ↦ 18 * k ^ 2 * (x ^ 2 - 1) * (1 + C * (C + x)) ^ 2) =
        fun x ↦ 18 * k ^ 2 * ((x ^ 2 - 1) * (1 + C * (C + x)) ^ 2) := by
      ext x; ring
    rw [heq]
    exact hm.congr_deriv (by ring)
  have hC1 : HasDerivAt (fun x : ℂ ↦ (1 + 2 * C * x) ^ 2) (4 * C * (1 + 2 * C * X)) X := by
    have hm : HasDerivAt (fun x : ℂ ↦ 2 * C * x) (2 * C) X := by
      simpa using (hasDerivAt_id X).const_mul (2 * C)
    have hlin : HasDerivAt (fun x : ℂ ↦ 1 + 2 * C * x) (2 * C) X := by
      simpa using (hasDerivAt_const X (1 : ℂ)).fun_add hm
    refine (hlin.fun_pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hC2 : HasDerivAt (fun x : ℂ ↦ 2 + (C + x) ^ 2) (2 * (C + X)) X := by
    have hcx : HasDerivAt (fun x : ℂ ↦ C + x) 1 X := by
      simpa using (hasDerivAt_const X C).fun_add (hasDerivAt_id X)
    simpa [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
      (hasDerivAt_const X (2 : ℂ)).fun_add (hcx.fun_pow 2)
  have hT2 : HasDerivAt (fun x : ℂ ↦ (27 / 2 : ℂ) * (1 + 2 * C * x) ^ 2 * (2 + (C + x) ^ 2))
      ((27 / 2 : ℂ) * (4 * C * (1 + 2 * C * X) * (2 + (C + X) ^ 2) +
        (1 + 2 * C * X) ^ 2 * (2 * (C + X)))) X := by
    have hm := (hC1.fun_mul hC2).const_mul (27 / 2 : ℂ)
    have heq : (fun x : ℂ ↦ (27 / 2 : ℂ) * (1 + 2 * C * x) ^ 2 * (2 + (C + x) ^ 2)) =
        fun x ↦ (27 / 2 : ℂ) * ((1 + 2 * C * x) ^ 2 * (2 + (C + x) ^ 2)) := by
      ext x; ring
    rw [heq]
    exact hm.congr_deriv (by ring)
  exact hT1.fun_add hT2

private lemma analyticAt_numW (C k X : ℂ) : AnalyticAt ℂ (numW C k) X := by
  have h1 : AnalyticAt ℂ (fun x : ℂ ↦ 18 * k ^ 2 * (x ^ 2 - 1) * (1 + C * (C + x)) ^ 2) X :=
    (analyticAt_const.mul ((analyticAt_id.pow 2).sub analyticAt_const)).mul
      ((analyticAt_const.add (analyticAt_const.mul (analyticAt_const.add analyticAt_id))).pow 2)
  have h2 : AnalyticAt ℂ (fun x : ℂ ↦ (27 / 2 : ℂ) * (1 + 2 * C * x) ^ 2 *
      (2 + (C + x) ^ 2)) X :=
    (analyticAt_const.mul ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).pow 2)).mul
      (analyticAt_const.add ((analyticAt_const.add analyticAt_id).pow 2))
  exact h1.add h2

private lemma twoSolitonMetricIntegrand_eq_quot (u k β : ℝ) (z : ℂ) :
    twoSolitonMetricIntegrand u k β z =
      numG (Real.cosh u : ℂ) (Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ))) /
        cubicH (Real.cosh u : ℂ) (Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ))) ^ 2 := by
  rw [twoSolitonMetricIntegrand_apply, numG, ← denom_factor_eq_cubicH]
  have hsu : (Real.sinh u : ℂ) ^ 2 = (Real.cosh u : ℂ) ^ 2 - 1 := by
    have hr : Real.sinh u ^ 2 = Real.cosh u ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq u]
    exact_mod_cast hr
  rw [hsu]
  ring

private lemma twoSolitonPotentialIntegrand_eq_quot (u k β : ℝ) (z : ℂ) :
    twoSolitonPotentialIntegrand u k β z =
      numW (Real.cosh u : ℂ) (k : ℂ) (Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ))) /
        cubicH (Real.cosh u : ℂ) (Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ))) ^ 2 := by
  rw [twoSolitonPotentialIntegrand_apply, numW, ← denom_factor_eq_cubicH]
  have hsw : Complex.sinh ((k : ℂ) * z + Complex.I * (β : ℂ)) ^ 2 =
      Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ)) ^ 2 - 1 := by
    linear_combination -Complex.cosh_sq_sub_sinh_sq ((k : ℂ) * z + Complex.I * (β : ℂ))
  rw [hsw]
  ring

private lemma real_hyp_double_quad_hex (u : ℝ) :
    (Real.cosh (2 * u) : ℂ) = 2 * (Real.cosh u : ℂ) ^ 2 - 1 ∧
    (Real.sinh (2 * u) : ℂ) = 2 * (Real.sinh u : ℂ) * (Real.cosh u : ℂ) ∧
    (Real.cosh (4 * u) : ℂ) = 2 * (Real.cosh (2 * u) : ℂ) ^ 2 - 1 ∧
    (Real.sinh (4 * u) : ℂ) = 2 * (Real.sinh (2 * u) : ℂ) * (Real.cosh (2 * u) : ℂ) ∧
    (Real.cosh (6 * u) : ℂ) = (Real.cosh (4 * u) : ℂ) * (Real.cosh (2 * u) : ℂ) +
      (Real.sinh (4 * u) : ℂ) * (Real.sinh (2 * u) : ℂ) := by
  have hc2 : Real.cosh (2 * u) = 2 * Real.cosh u ^ 2 - 1 := by
    rw [two_mul, Real.cosh_add]
    linarith [Real.cosh_sq_sub_sinh_sq u]
  have hs2 : Real.sinh (2 * u) = 2 * Real.sinh u * Real.cosh u := by
    rw [two_mul, Real.sinh_add]; ring
  have hc4 : Real.cosh (4 * u) = 2 * Real.cosh (2 * u) ^ 2 - 1 := by
    rw [show (4 * u : ℝ) = 2 * u + 2 * u by ring, Real.cosh_add]
    linarith [Real.cosh_sq_sub_sinh_sq (2 * u)]
  have hs4 : Real.sinh (4 * u) = 2 * Real.sinh (2 * u) * Real.cosh (2 * u) := by
    rw [show (4 * u : ℝ) = 2 * u + 2 * u by ring, Real.sinh_add]; ring
  have hc6 : Real.cosh (6 * u) = Real.cosh (4 * u) * Real.cosh (2 * u) +
      Real.sinh (4 * u) * Real.sinh (2 * u) := by
    rw [show (6 * u : ℝ) = 4 * u + 2 * u by ring, Real.cosh_add]
  exact ⟨by exact_mod_cast hc2, by exact_mod_cast hs2, by exact_mod_cast hc4,
    by exact_mod_cast hs4, by exact_mod_cast hc6⟩

private lemma metric_center_pole_terms {C S : ℂ} (hcs : C ^ 2 - S ^ 2 = 1) (hS : S ≠ 0)
    (h2C2 : 2 * C ^ 2 + 1 ≠ 0) :
    numG C C / (cubicHp C C ^ 2 * S ^ 2) = 4 ∧
    ((numGp C C * cubicHp C C - numG C C * cubicHpp C C) * S ^ 2 -
        numG C C * cubicHp C C * C) / (cubicHp C C ^ 3 * S ^ 3) =
      -(12 * C) / (S * (2 * C ^ 2 + 1)) := by
  have hHp : cubicHp C C = -3 * (2 * C ^ 2 + 1) := by simp only [cubicHp]; ring
  have hHp_ne : -3 * (2 * C ^ 2 + 1) ≠ 0 := mul_ne_zero (by norm_num) h2C2
  refine ⟨?_, ?_⟩
  · rw [hHp]; dsimp only [numG]
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 2 hHp_ne) (pow_ne_zero 2 hS))]
    linear_combination 36 * (2 * C ^ 2 + 1) ^ 2 * hcs
  · rw [hHp]; dsimp only [numG, numGp, cubicHpp]
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 hHp_ne) (pow_ne_zero 3 hS))
      (mul_ne_zero hS h2C2)]
    linear_combination 108 * C * S * (2 * C ^ 2 + 1) ^ 4 * hcs

private lemma metric_shifted_pole_terms {C S s3 : ℂ} (hcs : C ^ 2 - S ^ 2 = 1)
    (hs3 : s3 ^ 2 = 3) (hS : S ≠ 0) (hA : s3 * C - S ≠ 0) (hY : s3 * C - 2 * S ≠ 0) :
    let X := -2 * C + s3 * S
    let Y := s3 * C - 2 * S
    let A := s3 * C - S
    numG C X / (cubicHp C X ^ 2 * Y ^ 2) = 1 ∧
    ((numGp C X * cubicHp C X - numG C X * cubicHpp C X) * Y ^ 2 -
        numG C X * cubicHp C X * X) / (cubicHp C X ^ 3 * Y ^ 3) =
      3 * (-C + s3 * S) / (S * A * Y) := by
  intro X Y A
  obtain ⟨_, _, _, hHp, _, _, hfac⟩ := orbit_root_eval_algebra hcs hs3
  have hHp' : cubicHp C X = 6 * S * A := hHp
  have hfac' : C * X + X ^ 2 + 1 = A * Y := hfac
  have hHp_ne : 6 * S * A ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hS) hA
  have hcs' : C ^ 2 - 1 = S ^ 2 := by linear_combination hcs
  refine ⟨?_, ?_⟩
  · rw [hHp']; dsimp only [numG]; rw [hfac', hcs']
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 2 hHp_ne) (pow_ne_zero 2 hY))]
    ring
  · rw [hHp']; dsimp only [numG, numGp, cubicHpp]; rw [hfac', hcs']
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 hHp_ne) (pow_ne_zero 3 hY))
      (mul_ne_zero (mul_ne_zero hS hA) hY)]
    have hmid : 2 * S * Y * (C + 2 * X) + (X + C) * Y ^ 2 - S * A * X =
        3 * (-C + s3 * S) := by
      dsimp only [X, Y, A]
      linear_combination 3 * (-C + S * s3) * hcs + C * (-C ^ 2 + C * S * s3 - S ^ 2) * hs3
    linear_combination (6 * S * A) ^ 3 * Y ^ 3 * hmid

private lemma metric_six_pole_sum {C S s3 k u a : ℂ} (hcs : C ^ 2 - S ^ 2 = 1) (hs3 : s3 ^ 2 = 3)
    (hk : k ≠ 0) (hS : S ≠ 0) (h2C2 : 2 * C ^ 2 + 1 ≠ 0) (hC2_4 : C ^ 2 - 4 ≠ 0)
    (hA2 : s3 * C - S ≠ 0) (hA4 : s3 * C + S ≠ 0)
    (hY2 : s3 * C - 2 * S ≠ 0) (hY4 : -s3 * C - 2 * S ≠ 0) :
    -(2 / k) *
        ((numG C C / (cubicHp C C ^ 2 * S ^ 2) +
            u * ((numGp C C * cubicHp C C - numG C C * cubicHpp C C) * S ^ 2 -
                numG C C * cubicHp C C * C) /
              (cubicHp C C ^ 3 * S ^ 3)) +
          (numG C (-2 * C + s3 * S) /
              (cubicHp C (-2 * C + s3 * S) ^ 2 * (s3 * C - 2 * S) ^ 2) +
            (u - a) *
                ((numGp C (-2 * C + s3 * S) * cubicHp C (-2 * C + s3 * S) -
                    numG C (-2 * C + s3 * S) * cubicHpp C (-2 * C + s3 * S)) *
                    (s3 * C - 2 * S) ^ 2 -
                  numG C (-2 * C + s3 * S) * cubicHp C (-2 * C + s3 * S) * (-2 * C + s3 * S)) /
              (cubicHp C (-2 * C + s3 * S) ^ 3 * (s3 * C - 2 * S) ^ 3)) +
          (numG C (-2 * C - s3 * S) /
              (cubicHp C (-2 * C - s3 * S) ^ 2 * (-s3 * C - 2 * S) ^ 2) +
            (u + a) *
                ((numGp C (-2 * C - s3 * S) * cubicHp C (-2 * C - s3 * S) -
                    numG C (-2 * C - s3 * S) * cubicHpp C (-2 * C - s3 * S)) *
                    (-s3 * C - 2 * S) ^ 2 -
                  numG C (-2 * C - s3 * S) * cubicHp C (-2 * C - s3 * S) * (-2 * C - s3 * S)) /
              (cubicHp C (-2 * C - s3 * S) ^ 3 * (-s3 * C - 2 * S) ^ 3))) =
      (12 / k) *
        ((6 * u * ((2 * C ^ 2 - 1) - 4) * (C / S) - 4 * s3 * a * S ^ 2) /
          (((2 * C ^ 2 - 1) - 7) * ((2 * C ^ 2 - 1) + 2)) - 1) := by
  obtain ⟨h0_c, h0_v⟩ := metric_center_pole_terms hcs hS h2C2
  obtain ⟨h2_c, h2_v⟩ := metric_shifted_pole_terms hcs hs3 hS hA2 hY2
  have hA4' : -s3 * C - S ≠ 0 := by
    rw [show -s3 * C - S = -(s3 * C + S) by ring]; exact neg_ne_zero.mpr hA4
  have hY4' : -s3 * C - 2 * S ≠ 0 := hY4
  obtain ⟨h4_c, h4_v⟩ :=
    metric_shifted_pole_terms hcs (show (-s3) ^ 2 = 3 by linear_combination hs3) hS hA4' hY4'
  have hx4 : -2 * C + -s3 * S = -2 * C - s3 * S := by ring
  have hy4 : (-s3) * C - 2 * S = -s3 * C - 2 * S := by ring
  have ha4 : (-s3) * C - S = -(s3 * C + S) := by ring
  rw [hx4, hy4] at h4_c
  rw [hx4, hy4, ha4] at h4_v
  have h4_v'' :
      ((numGp C (-2 * C - s3 * S) * cubicHp C (-2 * C - s3 * S) -
            numG C (-2 * C - s3 * S) * cubicHpp C (-2 * C - s3 * S)) * (-s3 * C - 2 * S) ^ 2 -
          numG C (-2 * C - s3 * S) * cubicHp C (-2 * C - s3 * S) * (-2 * C - s3 * S)) /
        (cubicHp C (-2 * C - s3 * S) ^ 3 * (-s3 * C - 2 * S) ^ 3) =
      3 * (C + s3 * S) / (S * (s3 * C + S) * (-s3 * C - 2 * S)) := by
    rw [h4_v, show S * -(s3 * C + S) * (-s3 * C - 2 * S) =
      -(S * (s3 * C + S) * (-s3 * C - 2 * S)) by ring, div_neg]
    ring
  have h0_v' := (mul_div_assoc u _ _).trans (congr_arg (u * ·) h0_v)
  have h2_v' := (mul_div_assoc (u - a) _ _).trans (congr_arg ((u - a) * ·) h2_v)
  have h4_v' := (mul_div_assoc (u + a) _ _).trans (congr_arg ((u + a) * ·) h4_v'')
  rw [h0_c, h0_v', h2_c, h2_v', h4_c, h4_v']
  obtain ⟨_, _, _, _, hprodA, hprodY, _⟩ := orbit_root_eval_algebra hcs hs3
  have hcomb : (u - a) * (3 * (-C + s3 * S) / (S * (s3 * C - S) * (s3 * C - 2 * S))) +
      (u + a) * (3 * (C + s3 * S) / (S * (s3 * C + S) * (-s3 * C - 2 * S))) =
      (u * (-24 * C ^ 3 + 42 * C) + 12 * a * s3 * S ^ 3) /
        (S * (2 * C ^ 2 + 1) * (C ^ 2 - 4)) := by
    have hden2 : S * (s3 * C - S) * (s3 * C - 2 * S) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hS hA2) hY2
    have hden4 : S * (s3 * C + S) * (-s3 * C - 2 * S) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hS hA4) hY4
    have hden : S * (2 * C ^ 2 + 1) * (C ^ 2 - 4) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hS h2C2) hC2_4
    rw [mul_div_assoc', mul_div_assoc', div_add_div _ _ hden2 hden4,
      div_eq_div_iff (mul_ne_zero hden2 hden4) hden, ← hprodA, ← hprodY]
    linear_combination
      S ^ 2 * (s3 * C - S) * (s3 * C + S) * (s3 * C - 2 * S) * (-s3 * C - 2 * S) *
        (42 * C * u * hcs +
          6 * C * (C ^ 2 * u + C * S * a * s3 - 3 * S ^ 2 * u) * hs3)
  have hmain : -(2 / k) * (6 + u * (-(12 * C) / (S * (2 * C ^ 2 + 1))) +
        (u * (-24 * C ^ 3 + 42 * C) + 12 * a * s3 * S ^ 3) /
          (S * (2 * C ^ 2 + 1) * (C ^ 2 - 4))) =
      (12 / k) * ((6 * u * ((2 * C ^ 2 - 1) - 4) * (C / S) - 4 * s3 * a * S ^ 2) /
        (((2 * C ^ 2 - 1) - 7) * ((2 * C ^ 2 - 1) + 2)) - 1) := by
    rw [show (2 * C ^ 2 - 1) + 2 = 2 * C ^ 2 + 1 by ring,
      show (2 * C ^ 2 - 1) - 7 = 2 * (C ^ 2 - 4) by ring,
      show (2 * C ^ 2 - 1) - 4 = 2 * C ^ 2 - 5 by ring]
    field_simp [hk, hS, h2C2, hC2_4]
    ring
  linear_combination -(2 / k) * hcomb + hmain

/-- **Exact six-pole residue sum for the two-soliton moduli metric integrand `G(z)`**:
for all `k ≠ 0`, `u ≠ 0`, `|u| ≠ arcosh 2`, and `β : ℝ`,
`-k * ∑ j : Fin 6, residue (fun z ↦ z * G z) (twoSolitonStripPole u k β j 0) = g(u, k)`. -/
theorem neg_mul_sum_residue_twoSolitonMetricIntegrand {u k : ℝ}
    (hk : k ≠ 0) (hu0 : u ≠ 0) (hua : |u| ≠ Real.arcosh 2) (β : ℝ) :
    -(k : ℂ) * ∑ j : Fin 6,
        TauCeti.Contour.residue (fun z ↦ z * twoSolitonMetricIntegrand u k β z)
          (twoSolitonStripPole u k β j 0) =
      (twoSolitonMetricClosed u k : ℂ) := by
  simp_rw [twoSolitonMetricIntegrand_eq_quot]
  rw [residue_sum_six_poles_of_num hk hu0 hua (hasDerivAt_numG _) (analyticAt_numG _)]
  obtain ⟨⟨hcs, hs3⟩, ⟨hS, h2C2, hC2_4⟩, _, _, ⟨hA2, hA4, hY2, hY4⟩⟩ :=
    sixPoleAlgebraSetup hu0 hua
  obtain ⟨hc2, _⟩ := real_hyp_double_quad_hex u
  rw [metric_six_pole_sum hcs hs3 (Complex.ofReal_ne_zero.mpr hk) hS h2C2 hC2_4 hA2 hA4 hY2 hY4,
    twoSolitonMetricClosed_apply]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [hc2]

private lemma numW_center_eval (C S k : ℂ) (hcs : C ^ 2 - S ^ 2 = 1) :
    numW C k C = (3 * (2 * C ^ 2 + 1)) ^ 2 * (2 * k ^ 2 * S ^ 2 + 3 * (2 * C ^ 2 + 1)) ∧
    numWp C k C = 54 * C * (2 * C ^ 2 + 1) * (2 * C ^ 2 * k ^ 2 + 6 * C ^ 2 + 3) := by
  have hcs' : C ^ 2 - 1 = S ^ 2 := by linear_combination hcs
  have hc1 : 1 + C * (C + C) = 2 * C ^ 2 + 1 := by ring
  have hc2 : 1 + 2 * C * C = 2 * C ^ 2 + 1 := by ring
  have hc3 : 2 + (C + C) ^ 2 = 2 * (2 * C ^ 2 + 1) := by ring
  refine ⟨?_, ?_⟩
  · dsimp only [numW]; rw [hcs', hc1, hc2, hc3]; ring
  · dsimp only [numWp]; rw [hcs', hc1, hc2, hc3]
    linear_combination -36 * k ^ 2 * C * (2 * C ^ 2 + 1) * hcs'

private lemma numW_shifted_eval (C S s3 k : ℂ) (hcs : C ^ 2 - S ^ 2 = 1) (hs3 : s3 ^ 2 = 3) :
    let X := -2 * C + s3 * S
    let Y := s3 * C - 2 * S
    let A := s3 * C - S
    numW C k X = 18 * k ^ 2 * Y ^ 2 * S ^ 2 * A ^ 2 + (27 / 2 : ℂ) * A ^ 6 ∧
    numWp C k X = 36 * k ^ 2 * S * A * (X * S * A + C * Y ^ 2) + 27 * A ^ 4 * (X - C) := by
  intro X Y A
  have h1 : 1 + C * (C + X) = S * A := by dsimp only [X, A]; linear_combination -hcs
  have h2 : 1 + 2 * C * X = -A ^ 2 := by dsimp only [X, A]; linear_combination -hcs + C ^ 2 * hs3
  have h3 : 2 + (C + X) ^ 2 = A ^ 2 := by
    dsimp only [X, A]; linear_combination -2 * hcs - (C - S) * (C + S) * hs3
  have h4 : X ^ 2 - 1 = Y ^ 2 := by
    dsimp only [X, Y]; linear_combination hcs - (C - S) * (C + S) * hs3
  refine ⟨?_, ?_⟩
  · dsimp only [numW]; rw [h1, h2, h3, h4]; ring
  · dsimp only [numWp]; rw [h1, h2, h3, h4]; ring

private lemma potential_center_pole_terms {C S k : ℂ} (hcs : C ^ 2 - S ^ 2 = 1) (hS : S ≠ 0)
    (h2C2 : 2 * C ^ 2 + 1 ≠ 0) :
    numW C k C / (cubicHp C C ^ 2 * S ^ 2) = 2 * k ^ 2 + 3 * (2 * C ^ 2 + 1) / S ^ 2 ∧
    ((numWp C k C * cubicHp C C - numW C k C * cubicHpp C C) * S ^ 2 -
        numW C k C * cubicHp C C * C) / (cubicHp C C ^ 3 * S ^ 3) =
      6 * C * k ^ 2 / (S * (2 * C ^ 2 + 1)) - 9 * C / S ^ 3 := by
  obtain ⟨hW0, hWp0⟩ := numW_center_eval C S k hcs
  have hHp : cubicHp C C = -3 * (2 * C ^ 2 + 1) := by simp only [cubicHp]; ring
  have hHp_ne : -3 * (2 * C ^ 2 + 1) ≠ 0 := mul_ne_zero (by norm_num) h2C2
  have hS2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hS
  have hS3 : S ^ 3 ≠ 0 := pow_ne_zero 3 hS
  refine ⟨?_, ?_⟩
  · rw [hW0, hHp]
    rw [show 2 * k ^ 2 + 3 * (2 * C ^ 2 + 1) / S ^ 2 =
        (2 * k ^ 2 * S ^ 2 + 3 * (2 * C ^ 2 + 1)) / S ^ 2 by
      rw [add_div, mul_div_cancel_right₀ _ hS2]]
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hHp_ne) hS2) hS2]
    ring
  · rw [hW0, hWp0, hHp]; dsimp only [cubicHpp]
    have h12C : (-6 * C - 6 * C : ℂ) = -12 * C := by ring
    rw [h12C]
    have hid : ((54 * C * (2 * C ^ 2 + 1) * (2 * C ^ 2 * k ^ 2 + 6 * C ^ 2 + 3)) *
          (-3 * (2 * C ^ 2 + 1)) -
          ((3 * (2 * C ^ 2 + 1)) ^ 2 * (2 * k ^ 2 * S ^ 2 + 3 * (2 * C ^ 2 + 1))) *
            (-12 * C)) * S ^ 2 -
          ((3 * (2 * C ^ 2 + 1)) ^ 2 * (2 * k ^ 2 * S ^ 2 + 3 * (2 * C ^ 2 + 1))) *
            (-3 * (2 * C ^ 2 + 1)) * C =
        (6 * C * k ^ 2 * S ^ 2 - 9 * C * (2 * C ^ 2 + 1)) * (-27 * (2 * C ^ 2 + 1) ^ 2) := by
      linear_combination -54 * C * (2 * C ^ 2 + 1) ^ 2 * (-6 * C ^ 2 + 4 * S ^ 2 * k ^ 2 - 3) * hcs
    rw [hid, div_sub_div _ _ (mul_ne_zero hS h2C2) hS3,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 hHp_ne) hS3)
        (mul_ne_zero (mul_ne_zero hS h2C2) hS3)]
    ring

private lemma potential_shifted_pole_terms {C S s3 k : ℂ} (hcs : C ^ 2 - S ^ 2 = 1)
    (hs3 : s3 ^ 2 = 3) (hS : S ≠ 0) (hA : s3 * C - S ≠ 0) (hY : s3 * C - 2 * S ≠ 0) :
    let X := -2 * C + s3 * S
    let Y := s3 * C - 2 * S
    let A := s3 * C - S
    numW C k X / (cubicHp C X ^ 2 * Y ^ 2) = k ^ 2 / 2 + 3 * A ^ 4 / (8 * S ^ 2 * Y ^ 2) ∧
    ((numWp C k X * cubicHp C X - numW C k X * cubicHpp C X) * Y ^ 2 -
        numW C k X * cubicHp C X * X) / (cubicHp C X ^ 3 * Y ^ 3) =
      3 * k ^ 2 * (C - s3 * S) / (2 * S * A * Y) -
        9 * A ^ 2 * (2 * s3 * C ^ 2 - 4 * C * S - s3) / (8 * S ^ 3 * Y ^ 3) := by
  intro X Y A
  obtain ⟨hW, hWp⟩ := numW_shifted_eval C S s3 k hcs hs3
  obtain ⟨_, _, _, hHp, _, _, _⟩ := orbit_root_eval_algebra hcs hs3
  have hHp' : cubicHp C X = 6 * S * A := hHp
  have hHp_ne : 6 * S * A ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hS) hA
  have hS2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hS
  have hS3 : S ^ 3 ≠ 0 := pow_ne_zero 3 hS
  have hY2 : Y ^ 2 ≠ 0 := pow_ne_zero 2 hY
  have hY3 : Y ^ 3 ≠ 0 := pow_ne_zero 3 hY
  refine ⟨?_, ?_⟩
  · rw [hW, hHp']
    have hdenR : 8 * S ^ 2 * Y ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hS2) hY2
    rw [div_add_div _ _ (by norm_num) hdenR,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hHp_ne) hY2) (mul_ne_zero (by norm_num) hdenR)]
    ring
  · rw [hW, hWp, hHp']; dsimp only [cubicHpp]
    have hm1 : 12 * (X * S * A + C * Y ^ 2) + (6 * X + 6 * C) * Y ^ 2 - 6 * S * A * X =
        18 * (C - s3 * S) := by
      dsimp only [X, Y, A]
      linear_combination -18 * (-C + S * s3) * hcs + 6 * C * (C ^ 2 + C * S * s3 - 3 * S ^ 2) * hs3
    have hm2 : (12 * S * (X - C) + (6 * X + 6 * C) * A) * Y ^ 2 - 6 * S * A ^ 2 * X =
        -18 * (2 * s3 * C ^ 2 - 4 * C * S - s3) := by
      dsimp only [X, Y, A]
      linear_combination -18 * (C ^ 2 * s3 - 4 * C * S + S ^ 2 * s3 - s3) * hcs +
        6 * C * (-C ^ 3 * s3 + C ^ 2 * S * s3 ^ 2 + 4 * C ^ 2 * S -
          4 * C * S ^ 2 * s3 + 2 * S ^ 3) * hs3
    have hid : ((36 * k ^ 2 * S * A * (X * S * A + C * Y ^ 2) + 27 * A ^ 4 * (X - C)) *
          (6 * S * A) - (18 * k ^ 2 * Y ^ 2 * S ^ 2 * A ^ 2 + (27 / 2 : ℂ) * A ^ 6) *
            (-6 * X - 6 * C)) * Y ^ 2 -
          (18 * k ^ 2 * Y ^ 2 * S ^ 2 * A ^ 2 + (27 / 2 : ℂ) * A ^ 6) * (6 * S * A) * X =
        (3 * k ^ 2 * (C - s3 * S) * (4 * S ^ 2 * A ^ 2 * Y ^ 2) -
          9 * A ^ 5 * (2 * s3 * C ^ 2 - 4 * C * S - s3)) * (27 : ℂ) := by
      linear_combination (18 * k ^ 2 * S ^ 2 * A ^ 2 * Y ^ 2) * hm1 + (27 / 2 : ℂ) * A ^ 5 * hm2
    have hdenA : 2 * S * A * Y ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hS) hA) hY
    have hdenB : 8 * S ^ 3 * Y ^ 3 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hS3) hY3
    rw [hid, div_sub_div _ _ hdenA hdenB,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 hHp_ne) hY3) (mul_ne_zero hdenA hdenB)]
    ring

private lemma potential_six_pole_sum {C S s3 k u a : ℂ} (hcs : C ^ 2 - S ^ 2 = 1) (hs3 : s3 ^ 2 = 3)
    (hk : k ≠ 0) (hS : S ≠ 0) (h2C2 : 2 * C ^ 2 + 1 ≠ 0) (hC2_4 : C ^ 2 - 4 ≠ 0)
    (hA2 : s3 * C - S ≠ 0) (hA4 : s3 * C + S ≠ 0)
    (hY2 : s3 * C - 2 * S ≠ 0) (hY4 : -s3 * C - 2 * S ≠ 0) :
    -(2 / k) *
        ((numW C k C / (cubicHp C C ^ 2 * S ^ 2) +
            u * ((numWp C k C * cubicHp C C - numW C k C * cubicHpp C C) * S ^ 2 -
                numW C k C * cubicHp C C * C) /
              (cubicHp C C ^ 3 * S ^ 3)) +
          (numW C k (-2 * C + s3 * S) /
              (cubicHp C (-2 * C + s3 * S) ^ 2 * (s3 * C - 2 * S) ^ 2) +
            (u - a) *
                ((numWp C k (-2 * C + s3 * S) * cubicHp C (-2 * C + s3 * S) -
                    numW C k (-2 * C + s3 * S) * cubicHpp C (-2 * C + s3 * S)) *
                    (s3 * C - 2 * S) ^ 2 -
                  numW C k (-2 * C + s3 * S) * cubicHp C (-2 * C + s3 * S) *
                    (-2 * C + s3 * S)) /
              (cubicHp C (-2 * C + s3 * S) ^ 3 * (s3 * C - 2 * S) ^ 3)) +
          (numW C k (-2 * C - s3 * S) /
              (cubicHp C (-2 * C - s3 * S) ^ 2 * (-s3 * C - 2 * S) ^ 2) +
            (u + a) *
                ((numWp C k (-2 * C - s3 * S) * cubicHp C (-2 * C - s3 * S) -
                    numW C k (-2 * C - s3 * S) * cubicHpp C (-2 * C - s3 * S)) *
                    (-s3 * C - 2 * S) ^ 2 -
                  numW C k (-2 * C - s3 * S) * cubicHp C (-2 * C - s3 * S) *
                    (-2 * C - s3 * S)) /
              (cubicHp C (-2 * C - s3 * S) ^ 3 * (-s3 * C - 2 * S) ^ 3))) =
      2 * k * ((4 * s3 * a - u * (2 * S * C)) / ((2 * C ^ 2 - 1) - 7) +
          2 * (2 * u * (2 * S * C) + s3 * a) / ((2 * C ^ 2 - 1) + 2) - 3) +
        (C / S) * (45 * u * (S ^ 2)⁻¹ / (2 * k) - 6 * u * k) +
        9 / (2 * k * ((2 * C ^ 2 - 1) - 7) ^ 3) *
          (118 - 291 * (2 * C ^ 2 - 1) + 30 * (2 * (2 * C ^ 2 - 1) ^ 2 - 1) -
            4 * s3 * a * (14 * (2 * C ^ 2 - 1) + (2 * (2 * C ^ 2 - 1) ^ 2 - 1) - 3) -
            (32 * C ^ 6 - 48 * C ^ 4 + 18 * C ^ 2 - 1) + 1080 * (S ^ 2)⁻¹ +
            94 * u * (2 * S * C) + 7 * u * (2 * (2 * S * C) * (2 * C ^ 2 - 1))) := by
  obtain ⟨h0_c, h0_v⟩ := potential_center_pole_terms (k := k) hcs hS h2C2
  obtain ⟨h2_c, h2_v⟩ := potential_shifted_pole_terms (k := k) hcs hs3 hS hA2 hY2
  have hA4' : -s3 * C - S ≠ 0 := by
    rw [show -s3 * C - S = -(s3 * C + S) by ring]; exact neg_ne_zero.mpr hA4
  obtain ⟨h4_c, h4_v⟩ := potential_shifted_pole_terms (k := k) hcs
    (show (-s3) ^ 2 = 3 by linear_combination hs3) hS hA4' hY4
  have hx4 : -2 * C + -s3 * S = -2 * C - s3 * S := by ring
  have hy4 : (-s3) * C - 2 * S = -s3 * C - 2 * S := by ring
  have ha4 : (-s3) * C - S = -(s3 * C + S) := by ring
  rw [hx4, hy4, ha4] at h4_c h4_v
  have h4_c' : numW C k (-2 * C - s3 * S) / (cubicHp C (-2 * C - s3 * S) ^ 2 *
        (-s3 * C - 2 * S) ^ 2) =
      k ^ 2 / 2 + 3 * (s3 * C + S) ^ 4 / (8 * S ^ 2 * (-s3 * C - 2 * S) ^ 2) := by
    rw [h4_c]; ring
  have h4_v'' : ((numWp C k (-2 * C - s3 * S) * cubicHp C (-2 * C - s3 * S) -
        numW C k (-2 * C - s3 * S) * cubicHpp C (-2 * C - s3 * S)) * (-s3 * C - 2 * S) ^ 2 -
        numW C k (-2 * C - s3 * S) * cubicHp C (-2 * C - s3 * S) * (-2 * C - s3 * S)) /
      (cubicHp C (-2 * C - s3 * S) ^ 3 * (-s3 * C - 2 * S) ^ 3) =
      -3 * k ^ 2 * (C + s3 * S) / (2 * S * (s3 * C + S) * (-s3 * C - 2 * S)) +
        9 * (s3 * C + S) ^ 2 * (2 * s3 * C ^ 2 + 4 * C * S - s3) /
          (8 * S ^ 3 * (-s3 * C - 2 * S) ^ 3) := by
    rw [h4_v, show 2 * S * -(s3 * C + S) * (-s3 * C - 2 * S) =
      -(2 * S * (s3 * C + S) * (-s3 * C - 2 * S)) by ring, div_neg]
    ring
  have h0_v' := (mul_div_assoc u _ _).trans (congr_arg (u * ·) h0_v)
  have h2_v' := (mul_div_assoc (u - a) _ _).trans (congr_arg ((u - a) * ·) h2_v)
  have h4_v' := (mul_div_assoc (u + a) _ _).trans (congr_arg ((u + a) * ·) h4_v'')
  rw [h0_c, h0_v', h2_c, h2_v', h4_c', h4_v']
  obtain ⟨_, _, _, _, hprodA, hprodY, _⟩ := orbit_root_eval_algebra hcs hs3
  have hk2_comb : (u - a) * (3 * k ^ 2 * (C - s3 * S) / (2 * S * (s3 * C - S) * (s3 * C - 2 * S))) +
      (u + a) * (-3 * k ^ 2 * (C + s3 * S) / (2 * S * (s3 * C + S) * (-s3 * C - 2 * S))) =
      k ^ 2 * (u * (24 * C ^ 3 - 42 * C) - 12 * a * s3 * S ^ 3) /
        (2 * S * (2 * C ^ 2 + 1) * (C ^ 2 - 4)) := by
    have hd2 : 2 * S * (s3 * C - S) * (s3 * C - 2 * S) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hS) hA2) hY2
    have hd4 : 2 * S * (s3 * C + S) * (-s3 * C - 2 * S) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hS) hA4) hY4
    have hd : 2 * S * (2 * C ^ 2 + 1) * (C ^ 2 - 4) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hS) h2C2) hC2_4
    rw [mul_div_assoc', mul_div_assoc', div_add_div _ _ hd2 hd4,
      div_eq_div_iff (mul_ne_zero hd2 hd4) hd, ← hprodA, ← hprodY]
    linear_combination
      4 * S ^ 2 * (s3 * C - S) * (s3 * C + S) * (s3 * C - 2 * S) * (-s3 * C - 2 * S) *
        k ^ 2 * (-42 * C * u * hcs -
          6 * C * (C ^ 2 * u + C * S * a * s3 - 3 * S ^ 2 * u) * hs3)
  have hc0_comb : 3 * (s3 * C - S) ^ 4 / (8 * S ^ 2 * (s3 * C - 2 * S) ^ 2) +
      3 * (s3 * C + S) ^ 4 / (8 * S ^ 2 * (-s3 * C - 2 * S) ^ 2) =
      3 * (2 * (4 * C ^ 6 - 12 * C ^ 4 + 39 * C ^ 2 - 4)) / (8 * S ^ 2 * (C ^ 2 - 4) ^ 2) := by
    have hpoly : (s3 * C - S) ^ 4 * (-s3 * C - 2 * S) ^ 2 +
        (s3 * C + S) ^ 4 * (s3 * C - 2 * S) ^ 2 =
        2 * (4 * C ^ 6 - 12 * C ^ 4 + 39 * C ^ 2 - 4) := by
      linear_combination
        2 * (23 * C ^ 4 - 31 * C ^ 2 * S ^ 2 + 35 * C ^ 2 - 4 * S ^ 4 + 4 * S ^ 2 - 4) * hcs +
        2 * C ^ 2 * (C ^ 4 * s3 ^ 4 + 3 * C ^ 4 * s3 ^ 2 + 9 * C ^ 4 -
          6 * C ^ 2 * S ^ 2 * s3 ^ 2 - 18 * C ^ 2 * S ^ 2 + 9 * S ^ 4) * hs3
    have hd2 : 8 * S ^ 2 * (s3 * C - 2 * S) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hS)) (pow_ne_zero 2 hY2)
    have hd4 : 8 * S ^ 2 * (-s3 * C - 2 * S) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hS)) (pow_ne_zero 2 hY4)
    calc
      3 * (s3 * C - S) ^ 4 / (8 * S ^ 2 * (s3 * C - 2 * S) ^ 2) +
          3 * (s3 * C + S) ^ 4 / (8 * S ^ 2 * (-s3 * C - 2 * S) ^ 2)
        = 3 * ((s3 * C - S) ^ 4 * (-s3 * C - 2 * S) ^ 2 +
            (s3 * C + S) ^ 4 * (s3 * C - 2 * S) ^ 2) /
          (8 * S ^ 2 * ((s3 * C - 2 * S) * (-s3 * C - 2 * S)) ^ 2) := by
          rw [div_add_div _ _ hd2 hd4, div_eq_div_iff (mul_ne_zero hd2 hd4)
            (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hS))
              (pow_ne_zero 2 (mul_ne_zero hY2 hY4)))]
          ring
      _ = 3 * (2 * (4 * C ^ 6 - 12 * C ^ 4 + 39 * C ^ 2 - 4)) /
            (8 * S ^ 2 * (C ^ 2 - 4) ^ 2) := by rw [hpoly, hprodY]
  have hv0_comb :
      (u - a) * (-9 * (s3 * C - S) ^ 2 * (2 * s3 * C ^ 2 - 4 * C * S - s3) /
          (8 * S ^ 3 * (s3 * C - 2 * S) ^ 3)) +
        (u + a) * (9 * (s3 * C + S) ^ 2 * (2 * s3 * C ^ 2 + 4 * C * S - s3) /
          (8 * S ^ 3 * (-s3 * C - 2 * S) ^ 3)) =
      9 * (-u * (16 * C ^ 7 - 12 * C ^ 5 + 30 * C ^ 3 - 88 * C) +
          a * (8 * C ^ 6 * S * s3 + 12 * C ^ 4 * S * s3 - 36 * C ^ 2 * S * s3 + 16 * S * s3)) /
        (8 * S ^ 3 * (C ^ 2 - 4) ^ 3) := by
    have hPu : (s3 * C - S) ^ 2 * (2 * s3 * C ^ 2 - 4 * C * S - s3) * (-s3 * C - 2 * S) ^ 3 -
        (s3 * C + S) ^ 2 * (2 * s3 * C ^ 2 + 4 * C * S - s3) * (s3 * C - 2 * S) ^ 3 =
        16 * C ^ 7 - 12 * C ^ 5 + 30 * C ^ 3 - 88 * C := by
      linear_combination
        (-2 * C * (62 * C ^ 4 - 64 * C ^ 2 * S ^ 2 + 29 * C ^ 2 + 32 * S ^ 4 - 44 * S ^ 2 + 44)) *
          hcs -
        2 * C * (2 * C ^ 6 * s3 ^ 4 + 6 * C ^ 6 * s3 ^ 2 + 18 * C ^ 6 -
          14 * C ^ 4 * S ^ 2 * s3 ^ 2 - 42 * C ^ 4 * S ^ 2 - C ^ 4 * s3 ^ 4 -
          3 * C ^ 4 * s3 ^ 2 - 9 * C ^ 4 + 32 * C ^ 2 * S ^ 4 - C ^ 2 * S ^ 2 * s3 ^ 2 -
          3 * C ^ 2 * S ^ 2 + 4 * S ^ 4) * hs3
    have hPa : (s3 * C - S) ^ 2 * (2 * s3 * C ^ 2 - 4 * C * S - s3) * (-s3 * C - 2 * S) ^ 3 +
        (s3 * C + S) ^ 2 * (2 * s3 * C ^ 2 + 4 * C * S - s3) * (s3 * C - 2 * S) ^ 3 =
        8 * C ^ 6 * S * s3 + 12 * C ^ 4 * S * s3 - 36 * C ^ 2 * S * s3 + 16 * S * s3 := by
      linear_combination
        (-4 * S * s3 * (20 * C ^ 4 - 16 * C ^ 2 * S ^ 2 + 5 * C ^ 2 + 4 * S ^ 2 - 4)) * hcs -
        4 * C ^ 2 * S * s3 * (2 * C ^ 4 * s3 ^ 2 + 6 * C ^ 4 - 12 * C ^ 2 * S ^ 2 -
          2 * C ^ 2 * s3 ^ 2 - 6 * C ^ 2 + 5 * S ^ 2) * hs3
    have hd2 : 8 * S ^ 3 * (s3 * C - 2 * S) ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hS)) (pow_ne_zero 3 hY2)
    have hd4 : 8 * S ^ 3 * (-s3 * C - 2 * S) ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hS)) (pow_ne_zero 3 hY4)
    calc
      (u - a) * (-9 * (s3 * C - S) ^ 2 * (2 * s3 * C ^ 2 - 4 * C * S - s3) /
          (8 * S ^ 3 * (s3 * C - 2 * S) ^ 3)) +
        (u + a) * (9 * (s3 * C + S) ^ 2 * (2 * s3 * C ^ 2 + 4 * C * S - s3) /
          (8 * S ^ 3 * (-s3 * C - 2 * S) ^ 3))
        = 9 * (-u * ((s3 * C - S) ^ 2 * (2 * s3 * C ^ 2 - 4 * C * S - s3) * (-s3 * C - 2 * S) ^ 3 -
              (s3 * C + S) ^ 2 * (2 * s3 * C ^ 2 + 4 * C * S - s3) * (s3 * C - 2 * S) ^ 3) +
            a * ((s3 * C - S) ^ 2 * (2 * s3 * C ^ 2 - 4 * C * S - s3) * (-s3 * C - 2 * S) ^ 3 +
              (s3 * C + S) ^ 2 * (2 * s3 * C ^ 2 + 4 * C * S - s3) * (s3 * C - 2 * S) ^ 3)) /
          (8 * S ^ 3 * ((s3 * C - 2 * S) * (-s3 * C - 2 * S)) ^ 3) := by
          rw [mul_div_assoc', mul_div_assoc', div_add_div _ _ hd2 hd4,
            div_eq_div_iff (mul_ne_zero hd2 hd4)
              (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hS))
                (pow_ne_zero 3 (mul_ne_zero hY2 hY4)))]
          ring
      _ = 9 * (-u * (16 * C ^ 7 - 12 * C ^ 5 + 30 * C ^ 3 - 88 * C) +
            a * (8 * C ^ 6 * S * s3 + 12 * C ^ 4 * S * s3 - 36 * C ^ 2 * S * s3 + 16 * S * s3)) /
          (8 * S ^ 3 * (C ^ 2 - 4) ^ 3) := by rw [hPu, hPa, hprodY]
  have hk2_part :
      -(2 / k) * (3 * k ^ 2 + u * (6 * C * k ^ 2 / (S * (2 * C ^ 2 + 1))) +
          k ^ 2 * (u * (24 * C ^ 3 - 42 * C) - 12 * a * s3 * S ^ 3) /
            (2 * S * (2 * C ^ 2 + 1) * (C ^ 2 - 4))) =
      2 * k * ((4 * s3 * a - u * (2 * S * C)) / ((2 * C ^ 2 - 1) - 7) +
          2 * (2 * u * (2 * S * C) + s3 * a) / ((2 * C ^ 2 - 1) + 2) - 3) +
        (C / S) * (-6 * u * k) := by
    rw [show (2 * C ^ 2 - 1) - 7 = 2 * (C ^ 2 - 4) by ring,
      show (2 * C ^ 2 - 1) + 2 = 2 * C ^ 2 + 1 by ring]
    field_simp [hk, hS, h2C2, hC2_4]
    linear_combination -6 * (-2 * C ^ 3 * u + 11 * C * u + 2 * S * a * s3) * hcs
  have hk0_part :
      -(2 / k) * (3 * (2 * C ^ 2 + 1) / S ^ 2 - 9 * u * C / S ^ 3 +
          3 * (2 * (4 * C ^ 6 - 12 * C ^ 4 + 39 * C ^ 2 - 4)) / (8 * S ^ 2 * (C ^ 2 - 4) ^ 2) +
          9 * (-u * (16 * C ^ 7 - 12 * C ^ 5 + 30 * C ^ 3 - 88 * C) +
            a * (8 * C ^ 6 * S * s3 + 12 * C ^ 4 * S * s3 -
              36 * C ^ 2 * S * s3 + 16 * S * s3)) / (8 * S ^ 3 * (C ^ 2 - 4) ^ 3)) =
      (C / S) * (45 * u * (S ^ 2)⁻¹ / (2 * k)) +
        9 / (2 * k * ((2 * C ^ 2 - 1) - 7) ^ 3) *
          (118 - 291 * (2 * C ^ 2 - 1) + 30 * (2 * (2 * C ^ 2 - 1) ^ 2 - 1) -
            4 * s3 * a * (14 * (2 * C ^ 2 - 1) + (2 * (2 * C ^ 2 - 1) ^ 2 - 1) - 3) -
            (32 * C ^ 6 - 48 * C ^ 4 + 18 * C ^ 2 - 1) + 1080 * (S ^ 2)⁻¹ +
            94 * u * (2 * S * C) + 7 * u * (2 * (2 * S * C) * (2 * C ^ 2 - 1))) := by
    rw [show (2 * C ^ 2 - 1) - 7 = 2 * (C ^ 2 - 4) by ring]
    field_simp [hk, hS, hC2_4]
    linear_combination -576 * (4 * C ^ 6 * S - 7 * C ^ 5 * u + 4 * C ^ 4 * S * a * s3 -
      36 * C ^ 4 * S - 7 * C ^ 3 * S ^ 2 * u - 13 * C ^ 3 * u +
      10 * C ^ 2 * S * a * s3 + 105 * C ^ 2 * S - 20 * C * S ^ 2 * u +
      20 * C * u - 8 * S * a * s3 - 55 * S) * hcs
  linear_combination -(2 / k) * hk2_comb - (2 / k) * hc0_comb - (2 / k) * hv0_comb +
    hk2_part + hk0_part

/-- **Exact six-pole residue sum for the two-soliton reduced-potential integrand `W(z)`**:
for all `k ≠ 0`, `u ≠ 0`, `|u| ≠ arcosh 2`, and `β : ℝ`,
`-k * ∑ j : Fin 6, residue (fun z ↦ z * W z) (twoSolitonStripPole u k β j 0) = V_red(u, k)`. -/
theorem neg_mul_sum_residue_twoSolitonPotentialIntegrand {u k : ℝ}
    (hk : k ≠ 0) (hu0 : u ≠ 0) (hua : |u| ≠ Real.arcosh 2) (β : ℝ) :
    -(k : ℂ) * ∑ j : Fin 6,
        TauCeti.Contour.residue (fun z ↦ z * twoSolitonPotentialIntegrand u k β z)
          (twoSolitonStripPole u k β j 0) =
      (twoSolitonPotentialClosed u k : ℂ) := by
  simp_rw [twoSolitonPotentialIntegrand_eq_quot]
  rw [residue_sum_six_poles_of_num hk hu0 hua (hasDerivAt_numW _ _) (analyticAt_numW _ _)]
  obtain ⟨⟨hcs, hs3⟩, ⟨hS, h2C2, hC2_4⟩, _, _, ⟨hA2, hA4, hY2, hY4⟩⟩ :=
    sixPoleAlgebraSetup hu0 hua
  obtain ⟨hc2, hs2, hc4, hs4, hc6⟩ := real_hyp_double_quad_hex u
  rw [potential_six_pole_sum hcs hs3 (Complex.ofReal_ne_zero.mpr hk) hS h2C2 hC2_4 hA2 hA4 hY2 hY4,
    twoSolitonPotentialClosed_apply]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat]
  have hc6' : (Real.cosh (6 * u) : ℂ) =
      32 * (Real.cosh u : ℂ) ^ 6 - 48 * (Real.cosh u : ℂ) ^ 4 + 18 * (Real.cosh u : ℂ) ^ 2 - 1 := by
    rw [hc6, hc4, hs4, hc2, hs2]
    linear_combination (-16 * (Real.cosh u : ℂ) ^ 4 + 8 * (Real.cosh u : ℂ) ^ 2) * hcs
  rw [hc6', hc4, hs4, hc2, hs2]

end Papers.arxiv_2208_03199
