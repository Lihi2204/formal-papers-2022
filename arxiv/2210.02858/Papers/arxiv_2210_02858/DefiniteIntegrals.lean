module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Pathan, M. I. Qureshi, Javid Majid,
   "Analytical expressions for the exact curved surface area of a hemiellipsoid via
   Mellin-Barnes type contour integration", arXiv:2210.02858 (v1),
   https://arxiv.org/abs/2210.02858. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Trigonometric and Radial Definite Integrals (Section 2 of `arXiv:2210.02858v1`)

This module formalizes the preliminary trigonometric Beta integral and the three main definite
integral theorems in Sections 1–2 of Pathan, Qureshi, and Majid (`arXiv:2210.02858v1`), in full
complex-parameter generality together with their real-parameter specializations, under standard
Lean axioms:

1. **Euler–Wallis trigonometric Beta integral**: for
   $\mathrm{Re}(\alpha) > -1$ and $\mathrm{Re}(\beta) > -1$,
   $$\int_{0}^{\pi/2} \sin^{\alpha}\theta \cos^{\beta}\theta\,d\theta
     = \frac{\Gamma\bigl(\frac{\alpha+1}{2}\bigr)\Gamma\bigl(\frac{\beta+1}{2}\bigr)}
            {2\,\Gamma\bigl(\frac{\alpha+\beta+2}{2}\bigr)},$$
   together with its real-parameter and even-integer Pochhammer specializations.
2. **Theorem 1**: for $\beta \ge \lambda > 0$ and $s \in \mathbb{C}$,
   $$\int_{-\pi}^{\pi} \left(\frac{\cos^2\theta}{\beta^2} + \frac{\sin^2\theta}{\lambda^2}\right)^s
     d\theta
     = \frac{2\pi\lambda}{\beta^{1+2s}}\,{}_2F_1\!\left(\frac{1}{2}, 1+s; 1;
         1 - \frac{\lambda^2}{\beta^2}\right).$$
3. **Theorem 2**: for $\lambda \ge \beta > 0$ and $s \in \mathbb{C}$,
   $$\int_{-\pi}^{\pi} \left(\frac{\cos^2\theta}{\beta^2} + \frac{\sin^2\theta}{\lambda^2}\right)^s
     d\theta
     = \frac{2\pi\beta}{\lambda^{1+2s}}\,{}_2F_1\!\left(\frac{1}{2}, 1+s; 1;
         1 - \frac{\beta^2}{\lambda^2}\right).$$
4. **Theorem 3**: for $|\mathrm{Re}(s)| < 1$,
   $$\int_{0}^{1} \frac{r^{2s+1}}{(1 - r^2)^s}\,dr = \frac{\Gamma(1+s)\Gamma(1-s)}{2}.$$

## Main declarations

* `Papers.arxiv_2210_02858.integral_sin_cpow_mul_cos_cpow`,
  `Papers.arxiv_2210_02858.integral_sin_rpow_mul_cos_rpow`,
  `Papers.arxiv_2210_02858.integral_sin_pow_mul_cos_pow_half_pi`.
* `Papers.arxiv_2210_02858.integral_trig_quad_form_cpow_of_ge`,
  `Papers.arxiv_2210_02858.integral_trig_quad_form_rpow_of_ge`,
  `Papers.arxiv_2210_02858.integral_trig_quad_form_cpow_of_le`,
  `Papers.arxiv_2210_02858.integral_trig_quad_form_rpow_of_le`,
  `Papers.arxiv_2210_02858.integral_radial_beta_cpow`,
  `Papers.arxiv_2210_02858.integral_radial_beta_rpow`.

## Source correspondence

Corresponds to `ellipsoid.tex` (`arXiv:2210.02858v1`):
*  (Section 1): `integral_sin_cpow_mul_cos_cpow`,
  `integral_sin_rpow_mul_cos_rpow`, `integral_sin_pow_mul_cos_pow_half_pi`.
* Theorem 1,  (Section 2): `integral_trig_quad_form_cpow_of_ge`,
  `integral_trig_quad_form_rpow_of_ge`.
* Theorem 2,  (Section 2): `integral_trig_quad_form_cpow_of_le`,
  `integral_trig_quad_form_rpow_of_le`.
* Theorem 3,  (Section 2): `integral_radial_beta_cpow`,
  `integral_radial_beta_rpow`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_02858

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology Real

/-! ### 1. Euler–Wallis Trigonometric Beta Integral -/

section TrigBeta

private lemma ascPochhammer_eval_eq_prod_range_local (a : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval a = ∏ i ∈ range n, (a + (i : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, prod_range_succ, ih]

private lemma ascPochhammer_eval_ofReal (a : ℝ) (n : ℕ) :
    (ascPochhammer ℂ n).eval (a : ℂ) = (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    ring

private lemma ofReal_ordinaryHypergeometric (a b c x : ℝ) :
    ((ordinaryHypergeometric a b c x : ℝ) : ℂ) =
      ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_natCast, ascPochhammer_eval_ofReal]

private lemma integral_ofReal_complex {s : Set ℝ} {f : ℝ → ℝ} :
    ∫ x in s, (f x : ℂ) = ((∫ x in s, f x : ℝ) : ℂ) :=
  integral_ofReal (𝕜 := ℂ)

private lemma gamma_half_add_nat (m : ℕ) :
    Real.Gamma ((1 / 2 : ℝ) + m) = (ascPochhammer ℝ m).eval (1 / 2) * Real.Gamma (1 / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add_one, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
      ascPochhammer_succ_eval]
    ring

private lemma sinSq_image_Ioo :
    (fun θ : ℝ ↦ Real.sin θ ^ 2) '' Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Ioo (0 : ℝ) 1 := by
  ext t
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨θ, ⟨hθ0, hθpi⟩, rfl⟩
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi⟩
    refine ⟨sq_pos_of_pos hsin, ?_⟩
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hcos]
  · rintro ⟨ht0, ht1⟩
    refine ⟨Real.arcsin (Real.sqrt t), ⟨Real.arcsin_pos.mpr (Real.sqrt_pos.mpr ht0), ?_⟩, ?_⟩
    · exact Real.arcsin_lt_pi_div_two.mpr ((Real.sqrt_lt' zero_lt_one).mpr (by simpa using ht1))
    · rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg t]) (by
          have : Real.sqrt t < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using ht1)
          linarith), Real.sq_sqrt ht0.le]

/-- **Complex trigonometric Beta integral**: for $\mathrm{Re}(\alpha) > -1$ and
$\mathrm{Re}(\beta) > -1$,
$\int_{\theta \in (0, \pi/2)} \sin^{\alpha}\theta \cos^{\beta}\theta\,d\theta =
\frac{\Gamma((\alpha + 1)/2)\,\Gamma((\beta + 1)/2)}{2\,\Gamma((\alpha + \beta + 2)/2)}$. -/
theorem integral_sin_cpow_mul_cos_cpow {α β : ℂ} (hα : -1 < α.re) (hβ : -1 < β.re) :
    ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
      (Real.sin θ : ℂ) ^ α * (Real.cos θ : ℂ) ^ β =
    Complex.Gamma ((α + 1) / 2) * Complex.Gamma ((β + 1) / 2) /
      (2 * Complex.Gamma ((α + β + 2) / 2)) := by
  have ha_pos : 0 < ((α + 1) / 2).re := by
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]; linarith
  have hb_pos : 0 < ((β + 1) / 2).re := by
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]; linarith
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div ((α + 1) / 2) ((β + 1) / 2) ha_pos hb_pos
  have hab_eq : (α + 1) / 2 + (β + 1) / 2 = (α + β + 2) / 2 := by ring
  have hbeta_Ioo : ∫ t in Set.Ioo (0 : ℝ) 1,
      (t : ℂ) ^ ((α + 1) / 2 - 1) * (1 - (t : ℂ)) ^ ((β + 1) / 2 - 1) =
      Complex.Gamma ((α + 1) / 2) * Complex.Gamma ((β + 1) / 2) /
        Complex.Gamma ((α + β + 2) / 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    simpa [Complex.betaIntegral, hab_eq] using hbeta
  let g : ℝ → ℝ := fun θ ↦ Real.sin θ ^ 2
  have hg_deriv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt g (2 * Real.sin θ * Real.cos θ) (Set.Ioo (0 : ℝ) (Real.pi / 2)) θ := by
    intro θ _
    have hd : HasDerivAt g (2 * Real.sin θ ^ (2 - 1) * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).pow 2
    simpa [pow_one] using hd.hasDerivWithinAt
  have hg_inj : Set.InjOn g (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hEq
    have hs1 : 0 ≤ Real.sin θ₁ :=
      (Real.sin_pos_of_pos_of_lt_pi hθ₁.1 (by linarith [hθ₁.2, Real.pi_pos])).le
    have hs2 : 0 ≤ Real.sin θ₂ :=
      (Real.sin_pos_of_pos_of_lt_pi hθ₂.1 (by linarith [hθ₂.2, Real.pi_pos])).le
    have hsin_eq : Real.sin θ₁ = Real.sin θ₂ := by nlinarith [sq_nonneg (Real.sin θ₁ - Real.sin θ₂)]
    exact Real.injOn_sin ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2.le⟩
      ⟨by linarith [hθ₂.1, Real.pi_pos], hθ₂.2.le⟩ hsin_eq
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hg_deriv hg_inj
    (fun t : ℝ ↦ (1 / 2 : ℂ) *
      ((t : ℂ) ^ ((α + 1) / 2 - 1) * (1 - (t : ℂ)) ^ ((β + 1) / 2 - 1)))
  rw [sinSq_image_Ioo] at hchg
  have hlhs : ∫ t in Set.Ioo (0 : ℝ) 1,
      (1 / 2 : ℂ) * ((t : ℂ) ^ ((α + 1) / 2 - 1) * (1 - (t : ℂ)) ^ ((β + 1) / 2 - 1)) =
      Complex.Gamma ((α + 1) / 2) * Complex.Gamma ((β + 1) / 2) /
        (2 * Complex.Gamma ((α + β + 2) / 2)) := by
    rw [MeasureTheory.integral_const_mul, hbeta_Ioo]; ring
  rw [hlhs] at hchg
  refine (hchg.trans (MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_)).symm
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hsin_ne : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin.ne'
  have hcos_ne : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos.ne'
  have habs : |2 * Real.sin θ * Real.cos θ| = 2 * Real.sin θ * Real.cos θ :=
    abs_of_pos (by positivity)
  have hsin_pow : ((Real.sin θ ^ 2 : ℝ) : ℂ) ^ ((α + 1) / 2 - 1) =
      (Real.sin θ : ℂ) ^ (α - 1) := by
    rw [show Real.sin θ ^ 2 = Real.sin θ ^ (2 : ℝ) by rw [Real.rpow_two],
      ← Complex.cpow_mul_ofReal_nonneg hsin.le (2 : ℝ) ((α + 1) / 2 - 1)]
    congr 1; push_cast; ring
  have hcos_pow : (1 - ((Real.sin θ ^ 2 : ℝ) : ℂ)) ^ ((β + 1) / 2 - 1) =
      (Real.cos θ : ℂ) ^ (β - 1) := by
    have h1s : (1 : ℂ) - ((Real.sin θ ^ 2 : ℝ) : ℂ) = ((Real.cos θ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast (by linarith [Real.sin_sq_add_cos_sq θ] :
        (1 : ℝ) - Real.sin θ ^ 2 = Real.cos θ ^ 2)
    rw [h1s, show Real.cos θ ^ 2 = Real.cos θ ^ (2 : ℝ) by rw [Real.rpow_two],
      ← Complex.cpow_mul_ofReal_nonneg hcos.le (2 : ℝ) ((β + 1) / 2 - 1)]
    congr 1; push_cast; ring
  have hsin_mul : (Real.sin θ : ℂ) * (Real.sin θ : ℂ) ^ (α - 1) = (Real.sin θ : ℂ) ^ α := by
    calc (Real.sin θ : ℂ) * (Real.sin θ : ℂ) ^ (α - 1)
        = (Real.sin θ : ℂ) ^ (1 : ℂ) * (Real.sin θ : ℂ) ^ (α - 1) := by rw [Complex.cpow_one]
      _ = (Real.sin θ : ℂ) ^ (1 + (α - 1)) := (Complex.cpow_add 1 (α - 1) hsin_ne).symm
      _ = (Real.sin θ : ℂ) ^ α := by ring_nf
  have hcos_mul : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) ^ (β - 1) = (Real.cos θ : ℂ) ^ β := by
    calc (Real.cos θ : ℂ) * (Real.cos θ : ℂ) ^ (β - 1)
        = (Real.cos θ : ℂ) ^ (1 : ℂ) * (Real.cos θ : ℂ) ^ (β - 1) := by rw [Complex.cpow_one]
      _ = (Real.cos θ : ℂ) ^ (1 + (β - 1)) := (Complex.cpow_add 1 (β - 1) hcos_ne).symm
      _ = (Real.cos θ : ℂ) ^ β := by ring_nf
  simp only [habs, Complex.real_smul, g, hsin_pow, hcos_pow, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  calc (2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ)) *
        ((1 / 2 : ℂ) * ((Real.sin θ : ℂ) ^ (α - 1) * (Real.cos θ : ℂ) ^ (β - 1)))
      = ((Real.sin θ : ℂ) * (Real.sin θ : ℂ) ^ (α - 1)) *
          ((Real.cos θ : ℂ) * (Real.cos θ : ℂ) ^ (β - 1)) := by ring
    _ = (Real.sin θ : ℂ) ^ α * (Real.cos θ : ℂ) ^ β := by rw [hsin_mul, hcos_mul]

/-- **Real trigonometric Beta integral**: for $\alpha > -1$ and $\beta > -1$,
$\int_{\theta \in (0, \pi/2)} \sin^{\alpha}\theta \cos^{\beta}\theta\,d\theta =
\frac{\Gamma((\alpha + 1)/2)\,\Gamma((\beta + 1)/2)}{2\,\Gamma((\alpha + \beta + 2)/2)}$. -/
theorem integral_sin_rpow_mul_cos_rpow {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
      Real.sin θ ^ α * Real.cos θ ^ β =
    Real.Gamma ((α + 1) / 2) * Real.Gamma ((β + 1) / 2) /
      (2 * Real.Gamma ((α + β + 2) / 2)) := by
  apply Complex.ofReal_injective
  rw [← integral_ofReal_complex]
  have hcongr : ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
      ((Real.sin θ ^ α * Real.cos θ ^ β : ℝ) : ℂ) =
      ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        (Real.sin θ : ℂ) ^ (α : ℂ) * (Real.cos θ : ℂ) ^ (β : ℂ) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hsin : 0 ≤ Real.sin θ :=
      (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])).le
    have hcos : 0 ≤ Real.cos θ :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).le
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hsin, Complex.ofReal_cpow hcos]
  rw [hcongr, integral_sin_cpow_mul_cos_cpow (by simpa using hα) (by simpa using hβ)]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, ← Complex.Gamma_ofReal]
  push_cast
  rfl

/-- Even-integer Wallis/Pochhammer trigonometric integral on `(0, π / 2)`:
$\int_{0}^{\pi/2} \sin^{2m}\theta \cos^{2n}\theta\,d\theta
= \frac{\pi}{2} \frac{(1/2)_m (1/2)_n}{(m+n)!}$. -/
theorem integral_sin_pow_mul_cos_pow_half_pi (m n : ℕ) :
    ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
      Real.sin θ ^ (2 * m) * Real.cos θ ^ (2 * n) =
    (Real.pi / 2) *
      ((ascPochhammer ℝ m).eval (1 / 2) * (ascPochhammer ℝ n).eval (1 / 2) /
        ((m + n)! : ℝ)) := by
  have h := integral_sin_rpow_mul_cos_rpow (α := ((2 * m : ℕ) : ℝ)) (β := ((2 * n : ℕ) : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) (2 * m)])
    (by linarith [Nat.cast_nonneg (α := ℝ) (2 * n)])
  have hcongr : ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
      Real.sin θ ^ (2 * m) * Real.cos θ ^ (2 * n) =
      ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        Real.sin θ ^ ((2 * m : ℕ) : ℝ) * Real.cos θ ^ ((2 * n : ℕ) : ℝ) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    simp only [Real.rpow_natCast]
  rw [hcongr, h]
  have ha1 : (((2 * m : ℕ) : ℝ) + 1) / 2 = (1 / 2 : ℝ) + m := by push_cast; ring
  have hb1 : (((2 * n : ℕ) : ℝ) + 1) / 2 = (1 / 2 : ℝ) + n := by push_cast; ring
  have hab1 : (((2 * m : ℕ) : ℝ) + ((2 * n : ℕ) : ℝ) + 2) / 2 = ((m + n : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have hGsq : Real.Gamma (1 / 2) * Real.Gamma (1 / 2) = Real.pi := by
    rw [Real.Gamma_one_half_eq, ← sq, Real.sq_sqrt Real.pi_pos.le]
  rw [ha1, hb1, hab1, gamma_half_add_nat m, gamma_half_add_nat n, Real.Gamma_nat_eq_factorial]
  have hfac_ne : (((m + n)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (m + n).factorial_ne_zero
  calc ((ascPochhammer ℝ m).eval (1 / 2) * Real.Gamma (1 / 2)) *
        ((ascPochhammer ℝ n).eval (1 / 2) * Real.Gamma (1 / 2)) / (2 * ((m + n)! : ℝ))
      = (Real.Gamma (1 / 2) * Real.Gamma (1 / 2)) / 2 *
          ((ascPochhammer ℝ m).eval (1 / 2) * (ascPochhammer ℝ n).eval (1 / 2) /
            ((m + n)! : ℝ)) := by field_simp [hfac_ne]
    _ = (Real.pi / 2) *
          ((ascPochhammer ℝ m).eval (1 / 2) * (ascPochhammer ℝ n).eval (1 / 2) /
            ((m + n)! : ℝ)) := by rw [hGsq]

end TrigBeta

/-! ### 2. Trigonometric and Radial Definite Integrals (Theorems 1–3) -/

section SectionTwoTheorems

private lemma setIntegral_Ioo_neg_pi_pi_cos_sq_complex {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, f (Real.cos θ ^ 2) =
      4 * ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), f (Real.cos θ ^ 2) := by
  have hmaps : MapsTo (fun θ : ℝ ↦ Real.cos θ ^ 2) univ (Set.Icc 0 1) := fun θ _ ↦
    ⟨sq_nonneg _, Real.cos_sq_le_one θ⟩
  have hcont : Continuous (fun θ : ℝ ↦ f (Real.cos θ ^ 2)) :=
    hf.comp_continuous (by fun_prop) (fun θ ↦ hmaps (mem_univ θ))
  have hint_all : ∀ a b : ℝ, IntervalIntegrable (fun θ : ℝ ↦ f (Real.cos θ ^ 2)) volume a b :=
    fun a b ↦ hcont.intervalIntegrable a b
  have h1 : ∫ θ in Set.Ioo (-Real.pi) Real.pi, f (Real.cos θ ^ 2) =
      ∫ θ in (-Real.pi)..Real.pi, f (Real.cos θ ^ 2) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
  have h2 : ∫ θ in (-Real.pi)..Real.pi, f (Real.cos θ ^ 2) =
      (∫ θ in (-Real.pi)..0, f (Real.cos θ ^ 2)) +
      (∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint_all _ _) (hint_all _ _)).symm
  have hneg : ∫ θ in (-Real.pi)..0, f (Real.cos θ ^ 2) =
      ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_neg (fun θ : ℝ ↦ f (Real.cos θ ^ 2))
      (a := -Real.pi) (b := 0)
    simp only [neg_neg, neg_zero] at hcomp
    simpa [Real.cos_neg] using hcomp
  have h3 : ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ ^ 2) =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), f (Real.cos θ ^ 2)) +
      (∫ θ in (Real.pi / 2)..Real.pi, f (Real.cos θ ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint_all _ _) (hint_all _ _)).symm
  have hrefl : ∫ θ in (Real.pi / 2)..Real.pi, f (Real.cos θ ^ 2) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), f (Real.cos θ ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun θ : ℝ ↦ f (Real.cos θ ^ 2))
      Real.pi (a := Real.pi / 2) (b := Real.pi)
    have hsub1 : Real.pi - Real.pi = 0 := sub_self Real.pi
    have hsub2 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [hsub1, hsub2] at hcomp
    simpa [Real.cos_pi_sub] using hcomp
  have h4 : ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), f (Real.cos θ ^ 2) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), f (Real.cos θ ^ 2) := by
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
  rw [h1, h2, hneg, h3, hrefl, h4]
  ring

private lemma trig_quad_form_eq_one_sub {β lam θ : ℝ} (hlam : 0 < lam) (hβ : β ≠ 0) :
    Real.cos θ ^ 2 / β ^ 2 + Real.sin θ ^ 2 / lam ^ 2 =
      lam ^ (-2 : ℝ) * (1 - (1 - lam ^ 2 / β ^ 2) * Real.cos θ ^ 2) := by
  have hsin : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hrpow : lam ^ (-2 : ℝ) = (lam ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlam.le, Real.rpow_natCast]
  rw [hsin, hrpow]
  field_simp [hlam.ne', hβ]
  ring

/-- Complex trigonometric quadratic-form integral for $\beta \ge \lambda > 0$ and
$s \in \mathbb{C}$:
$$\int_{-\pi}^{\pi} \left(\frac{\cos^2\theta}{\beta^2} + \frac{\sin^2\theta}{\lambda^2}\right)^s
d\theta = \frac{2\pi\lambda}{\beta^{1+2s}} \,{}_2F_1\!\left(\frac{1}{2}, 1+s; 1;
1 - \frac{\lambda^2}{\beta^2}\right).$$ -/
theorem integral_trig_quad_form_cpow_of_ge {β lam : ℝ} (s : ℂ) (hlam : 0 < lam) (hβ : lam ≤ β) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      ((Real.cos θ ^ 2 / β ^ 2 + Real.sin θ ^ 2 / lam ^ 2 : ℝ) : ℂ) ^ s =
    (2 * (Real.pi : ℂ) * (lam : ℂ) / (β : ℂ) ^ (1 + 2 * s)) *
      ordinaryHypergeometric (1 / 2 : ℂ) (1 + s) (1 : ℂ) ((1 - lam ^ 2 / β ^ 2 : ℝ) : ℂ) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le hlam hβ
  set z : ℝ := 1 - lam ^ 2 / β ^ 2
  have hz0 : 0 ≤ z := by
    dsimp [z]
    rw [sub_nonneg, div_le_one (sq_pos_of_pos hβ_pos)]
    exact sq_le_sq.mpr (by rw [abs_of_pos hlam, abs_of_pos hβ_pos]; exact hβ)
  have hz1 : z < 1 := by
    dsimp [z]
    linarith [div_pos (sq_pos_of_pos hlam) (sq_pos_of_pos hβ_pos)]
  have hrewrite : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      ((Real.cos θ ^ 2 / β ^ 2 + Real.sin θ ^ 2 / lam ^ 2 : ℝ) : ℂ) ^ s =
      (lam : ℂ) ^ (-2 * s) *
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, ((1 - z * Real.cos θ ^ 2 : ℝ) : ℂ) ^ s := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    rw [trig_quad_form_eq_one_sub hlam hβ_pos.ne']
    have hbase : 0 < 1 - z * Real.cos θ ^ 2 := by
      have hle : z * Real.cos θ ^ 2 ≤ z := mul_le_of_le_one_right hz0 (Real.cos_sq_le_one θ)
      linarith
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Real.rpow_nonneg hlam.le _) hbase.le,
      ← Complex.cpow_mul_ofReal_nonneg hlam.le (-2 : ℝ) s]
    congr 2; push_cast; ring
  rw [hrewrite]
  have hcont : ContinuousOn (fun t : ℝ ↦ ((1 - z * t : ℝ) : ℂ) ^ s) (Set.Icc 0 1) := by
    refine ContinuousOn.cpow_const (by fun_prop) fun t ht ↦ Complex.ofReal_mem_slitPlane.mpr ?_
    have hle : z * t ≤ z := mul_le_of_le_one_right hz0 ht.2
    linarith
  rw [setIntegral_Ioo_neg_pi_pi_cos_sq_complex hcont]
  have hterm : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasSum (fun n : ℕ ↦
        ((ascPochhammer ℂ n).eval (-s) / (n ! : ℂ)) * (z : ℂ) ^ n *
          ((Real.cos θ ^ (2 * n) : ℝ) : ℂ))
        (((1 - z * Real.cos θ ^ 2 : ℝ) : ℂ) ^ s) := by
    intro θ _
    have hw : ‖((z * Real.cos θ ^ 2 : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hz0 (sq_nonneg _))]
      exact (mul_le_of_le_one_right hz0 (Real.cos_sq_le_one θ)).trans_lt hz1
    have hbin := Complex.hasSum_one_sub_cpow_neg (-s) hw
    have h1sub : (1 - ((z * Real.cos θ ^ 2 : ℝ) : ℂ)) ^ (-(-s)) =
        ((1 - z * Real.cos θ ^ 2 : ℝ) : ℂ) ^ s := by
      rw [neg_neg]; push_cast; rfl
    rw [h1sub] at hbin
    refine hbin.congr_fun fun n ↦ ?_
    push_cast; rw [mul_pow, ← pow_mul]; ring
  have hdom_sum : Summable (fun n : ℕ ↦
      ‖((ascPochhammer ℂ n).eval (-s) / (n ! : ℂ)) * (z : ℂ) ^ n‖) := by
    have hz_norm : ‖(z : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz0]; exact hz1
    have hbin_pos := Complex.hasSum_one_sub_cpow_neg (‖s‖ : ℂ) hz_norm
    have hre_sum : Summable (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval ‖s‖ / (n ! : ℝ)) * z ^ n) := by
      have hre := (Complex.reCLM.hasSum hbin_pos).summable
      refine hre.congr fun n ↦ ?_
      change (((ascPochhammer ℂ n).eval (‖s‖ : ℂ) / (n ! : ℂ) * (z : ℂ) ^ n).re) = _
      rw [ascPochhammer_eval_ofReal]
      have hcast : (((ascPochhammer ℝ n).eval ‖s‖ : ℝ) : ℂ) / (n ! : ℂ) * (z : ℂ) ^ n =
          ((((ascPochhammer ℝ n).eval ‖s‖ / (n ! : ℝ)) * z ^ n : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    refine hre_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hfac_norm : ‖(n ! : ℂ)‖ = (n ! : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Nat.cast_pos.mpr n.factorial_pos)]
    have hz_pow_norm : ‖(z : ℂ) ^ n‖ = z ^ n := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz0]
    rw [norm_mul, norm_div, hfac_norm, hz_pow_norm]
    have hpoch_le : ‖(ascPochhammer ℂ n).eval (-s)‖ ≤ (ascPochhammer ℝ n).eval ‖s‖ := by
      clear hfac_norm hz_pow_norm
      induction n with
      | zero => simp
      | succ n ih =>
        rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
        have htri : ‖-s + (n : ℂ)‖ ≤ ‖s‖ + (n : ℝ) := by
          calc ‖-s + (n : ℂ)‖ ≤ ‖-s‖ + ‖(n : ℂ)‖ := norm_add_le _ _
            _ = ‖s‖ + (n : ℝ) := by
              rw [norm_neg, ← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (Nat.cast_nonneg n)]
        have hnonneg : 0 ≤ (ascPochhammer ℝ n).eval ‖s‖ := by
          rw [ascPochhammer_eval_eq_prod_range_local]
          exact Finset.prod_nonneg fun i _ ↦ by positivity
        exact mul_le_mul ih htri (norm_nonneg _) hnonneg
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hpoch_le (Nat.cast_nonneg _)) (pow_nonneg hz0 n)
  have hint_tsum : ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), ((1 - z * Real.cos θ ^ 2 : ℝ) : ℂ) ^ s =
      ∑' n : ℕ, ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        ((ascPochhammer ℂ n).eval (-s) / (n ! : ℂ)) * (z : ℂ) ^ n *
          ((Real.cos θ ^ (2 * n) : ℝ) : ℂ) := by
    have hcongr : ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), ((1 - z * Real.cos θ ^ 2 : ℝ) : ℂ) ^ s =
        ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
          ∑' n : ℕ, ((ascPochhammer ℂ n).eval (-s) / (n ! : ℂ)) * (z : ℂ) ^ n *
            ((Real.cos θ ^ (2 * n) : ℝ) : ℂ) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦
        (hterm θ hθ).tsum_eq.symm
    rw [hcongr]
    have hnn_sum : Summable (fun n : ℕ ↦
        Real.toNNReal ‖((ascPochhammer ℂ n).eval (-s) / (n ! : ℂ)) * (z : ℂ) ^ n‖) :=
      hdom_sum.toNNReal
    refine MeasureTheory.integral_tsum
      (fun n ↦ (by fun_prop : Continuous (fun θ : ℝ ↦
        ((ascPochhammer ℂ n).eval (-s) / (n ! : ℂ)) * (z : ℂ) ^ n *
          ((Real.cos θ ^ (2 * n) : ℝ) : ℂ))).aestronglyMeasurable) ?_
    refine ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Real.pi / 2))
        (ENNReal.tsum_coe_ne_top_iff_summable.mpr hnn_sum)) ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n ↦ ?_
    have hle_const : ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        ‖((ascPochhammer ℂ n).eval (-s) / (n ! : ℂ)) * (z : ℂ) ^ n *
          ((Real.cos θ ^ (2 * n) : ℝ) : ℂ)‖ₑ ≤
        ∫⁻ _ in Set.Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal ‖((ascPochhammer ℂ n).eval (-s) / (n ! : ℂ)) * (z : ℂ) ^ n‖ := by
      refine MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun θ _ ↦ ?_
      rw [← ofReal_norm, norm_mul]
      refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (norm_nonneg _) ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
    refine hle_const.trans ?_
    rw [MeasureTheory.setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]; exact le_rfl
  rw [hint_tsum]
  have hpoch1 : ∀ n : ℕ, (ascPochhammer ℂ n).eval 1 = (n ! : ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]; ring
  have hseries_eq : ∑' n : ℕ, ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
      ((ascPochhammer ℂ n).eval (-s) / (n ! : ℂ)) * (z : ℂ) ^ n *
        ((Real.cos θ ^ (2 * n) : ℝ) : ℂ) =
      ((Real.pi : ℂ) / 2) * ordinaryHypergeometric (1 / 2 : ℂ) (-s) (1 : ℂ) (z : ℂ) := by
    rw [ordinaryHypergeometric_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [MeasureTheory.integral_const_mul, integral_ofReal_complex]
    have hwallis := integral_sin_pow_mul_cos_pow_half_pi 0 n
    simp only [mul_zero, pow_zero, one_mul, ascPochhammer_zero, eval_one, zero_add] at hwallis
    rw [hwallis, hpoch1 n]
    have hpoch_half : (((ascPochhammer ℝ n).eval (1 / 2) : ℝ) : ℂ) =
        (ascPochhammer ℂ n).eval (1 / 2 : ℂ) := by
      simpa using (ascPochhammer_eval_ofReal (1 / 2 : ℝ) n).symm
    simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_natCast, hpoch_half]
    have hfac_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp [hfac_ne]
  rw [hseries_eq]
  have hc1 : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz_norm : ‖(z : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz0]; exact hz1
  have heuler := Complex.ordinaryHypergeometric_euler_transform (1 / 2 : ℂ) (-s) hc1 hz_norm
  have he1 : (1 : ℂ) - 1 / 2 - (-s) = 1 / 2 + s := by ring
  have he2 : (1 : ℂ) - 1 / 2 = 1 / 2 := by ring
  have he3 : (1 : ℂ) - (-s) = 1 + s := by ring
  rw [he1, he2, he3] at heuler
  rw [heuler]
  have h1z : (1 : ℂ) - (z : ℂ) = ((lam ^ 2 / β ^ 2 : ℝ) : ℂ) := by
    dsimp [z]; push_cast; ring
  rw [h1z]
  have hpow_quot : ((lam ^ 2 / β ^ 2 : ℝ) : ℂ) ^ (1 / 2 + s) =
      (lam : ℂ) ^ (1 + 2 * s) / (β : ℂ) ^ (1 + 2 * s) := by
    have hβ_pow_ne : (β : ℂ) ^ (1 + 2 * s) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hβ_pos.ne'))
    have hβ_sq : (β : ℂ) ^ (1 + 2 * s) = ((β ^ 2 : ℝ) : ℂ) ^ (1 / 2 + s) := by
      rw [show β ^ 2 = β ^ (2 : ℝ) by rw [Real.rpow_two],
        ← Complex.cpow_mul_ofReal_nonneg hβ_pos.le (2 : ℝ) (1 / 2 + s)]
      congr 1; push_cast; ring
    have hlam_sq : (lam : ℂ) ^ (1 + 2 * s) = ((lam ^ 2 : ℝ) : ℂ) ^ (1 / 2 + s) := by
      rw [show lam ^ 2 = lam ^ (2 : ℝ) by rw [Real.rpow_two],
        ← Complex.cpow_mul_ofReal_nonneg hlam.le (2 : ℝ) (1 / 2 + s)]
      congr 1; push_cast; ring
    rw [eq_div_iff hβ_pow_ne, hβ_sq, hlam_sq,
      ← Complex.mul_cpow_ofReal_nonneg (div_nonneg (sq_nonneg lam) (sq_nonneg β)) (sq_nonneg β),
      ← Complex.ofReal_mul, div_mul_cancel₀ _ (sq_pos_of_pos hβ_pos).ne']
  rw [hpow_quot]
  have hlam_comb : (lam : ℂ) ^ (-2 * s) * (lam : ℂ) ^ (1 + 2 * s) = (lam : ℂ) := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hlam.ne'),
      show -2 * s + (1 + 2 * s) = 1 by ring, Complex.cpow_one]
  calc (lam : ℂ) ^ (-2 * s) * (4 * (((Real.pi : ℂ) / 2) *
        ((lam : ℂ) ^ (1 + 2 * s) / (β : ℂ) ^ (1 + 2 * s) *
          ordinaryHypergeometric (1 / 2 : ℂ) (1 + s) (1 : ℂ) (z : ℂ))))
      = 2 * (Real.pi : ℂ) * ((lam : ℂ) ^ (-2 * s) * (lam : ℂ) ^ (1 + 2 * s)) /
          (β : ℂ) ^ (1 + 2 * s) *
          ordinaryHypergeometric (1 / 2 : ℂ) (1 + s) (1 : ℂ) (z : ℂ) := by ring
    _ = (2 * (Real.pi : ℂ) * (lam : ℂ) / (β : ℂ) ^ (1 + 2 * s)) *
          ordinaryHypergeometric (1 / 2 : ℂ) (1 + s) (1 : ℂ) (z : ℂ) := by rw [hlam_comb]

/-- Real trigonometric quadratic-form integral for $\beta \ge \lambda > 0$ and $s \in \mathbb{R}$:
$$\int_{-\pi}^{\pi} \left(\frac{\cos^2\theta}{\beta^2} + \frac{\sin^2\theta}{\lambda^2}\right)^s
d\theta = \frac{2\pi\lambda}{\beta^{1+2s}} \,{}_2F_1\!\left(\frac{1}{2}, 1+s; 1;
1 - \frac{\lambda^2}{\beta^2}\right).$$ -/
theorem integral_trig_quad_form_rpow_of_ge {β lam : ℝ} (s : ℝ) (hlam : 0 < lam) (hβ : lam ≤ β) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      (Real.cos θ ^ 2 / β ^ 2 + Real.sin θ ^ 2 / lam ^ 2) ^ s =
    (2 * Real.pi * lam / β ^ (1 + 2 * s)) *
      ordinaryHypergeometric (1 / 2) (1 + s) 1 (1 - lam ^ 2 / β ^ 2) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le hlam hβ
  apply Complex.ofReal_injective
  rw [← integral_ofReal_complex]
  have hcongr : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      (((Real.cos θ ^ 2 / β ^ 2 + Real.sin θ ^ 2 / lam ^ 2) ^ s : ℝ) : ℂ) =
      ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        ((Real.cos θ ^ 2 / β ^ 2 + Real.sin θ ^ 2 / lam ^ 2 : ℝ) : ℂ) ^ (s : ℂ) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    exact Complex.ofReal_cpow (add_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
      (div_nonneg (sq_nonneg _) (sq_nonneg _))) s
  rw [hcongr, integral_trig_quad_form_cpow_of_ge (s : ℂ) hlam hβ]
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_cpow hβ_pos.le, ofReal_ordinaryHypergeometric]
  push_cast
  rfl

private lemma continuousOn_trig_quad_cpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    ContinuousOn (fun t : ℝ ↦ ((t / a ^ 2 + (1 - t) / b ^ 2 : ℝ) : ℂ) ^ s) (Set.Icc 0 1) := by
  refine ContinuousOn.cpow_const (by fun_prop) fun t ht ↦ Complex.ofReal_mem_slitPlane.mpr ?_
  have h1 : 0 ≤ t / a ^ 2 := div_nonneg ht.1 (sq_nonneg a)
  have h2 : 0 ≤ (1 - t) / b ^ 2 := div_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg b)
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · linarith [div_pos (show (0 : ℝ) < 1 - 0 by norm_num) (sq_pos_of_pos hb)]
  · linarith [div_pos ht0 (sq_pos_of_pos ha)]

/-- Complex trigonometric quadratic-form integral for $\lambda \ge \beta > 0$ and
$s \in \mathbb{C}$:
$$\int_{-\pi}^{\pi} \left(\frac{\cos^2\theta}{\beta^2} + \frac{\sin^2\theta}{\lambda^2}\right)^s
d\theta = \frac{2\pi\beta}{\lambda^{1+2s}} \,{}_2F_1\!\left(\frac{1}{2}, 1+s; 1;
1 - \frac{\beta^2}{\lambda^2}\right).$$ -/
theorem integral_trig_quad_form_cpow_of_le {β lam : ℝ} (s : ℂ) (hβ : 0 < β) (hlam : β ≤ lam) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      ((Real.cos θ ^ 2 / β ^ 2 + Real.sin θ ^ 2 / lam ^ 2 : ℝ) : ℂ) ^ s =
    (2 * (Real.pi : ℂ) * (β : ℂ) / (lam : ℂ) ^ (1 + 2 * s)) *
      ordinaryHypergeometric (1 / 2 : ℂ) (1 + s) (1 : ℂ) ((1 - β ^ 2 / lam ^ 2 : ℝ) : ℂ) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le hβ hlam
  have hswap : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      ((Real.cos θ ^ 2 / β ^ 2 + Real.sin θ ^ 2 / lam ^ 2 : ℝ) : ℂ) ^ s =
      ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        ((Real.cos θ ^ 2 / lam ^ 2 + Real.sin θ ^ 2 / β ^ 2 : ℝ) : ℂ) ^ s := by
    have hcongr1 : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        ((Real.cos θ ^ 2 / β ^ 2 + Real.sin θ ^ 2 / lam ^ 2 : ℝ) : ℂ) ^ s =
        ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          ((Real.cos θ ^ 2 / β ^ 2 + (1 - Real.cos θ ^ 2) / lam ^ 2 : ℝ) : ℂ) ^ s :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by
        rw [show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]
    have hcongr2 : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        ((Real.cos θ ^ 2 / lam ^ 2 + Real.sin θ ^ 2 / β ^ 2 : ℝ) : ℂ) ^ s =
        ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          ((Real.cos θ ^ 2 / lam ^ 2 + (1 - Real.cos θ ^ 2) / β ^ 2 : ℝ) : ℂ) ^ s :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by
        rw [show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]
    rw [hcongr1, hcongr2,
      setIntegral_Ioo_neg_pi_pi_cos_sq_complex (continuousOn_trig_quad_cpow hβ hlam_pos s),
      setIntegral_Ioo_neg_pi_pi_cos_sq_complex (continuousOn_trig_quad_cpow hlam_pos hβ s)]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity)]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ ((Real.cos θ ^ 2 / lam ^ 2 + (1 - Real.cos θ ^ 2) / β ^ 2 : ℝ) : ℂ) ^ s)
      (Real.pi / 2) (a := 0) (b := Real.pi / 2)
    rw [sub_zero, sub_self] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.cos_pi_div_two_sub,
      show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
      show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
      add_comm]
  rw [hswap]
  exact integral_trig_quad_form_cpow_of_ge s hβ hlam

/-- Real trigonometric quadratic-form integral for $\lambda \ge \beta > 0$ and $s \in \mathbb{R}$:
$$\int_{-\pi}^{\pi} \left(\frac{\cos^2\theta}{\beta^2} + \frac{\sin^2\theta}{\lambda^2}\right)^s
d\theta = \frac{2\pi\beta}{\lambda^{1+2s}} \,{}_2F_1\!\left(\frac{1}{2}, 1+s; 1;
1 - \frac{\beta^2}{\lambda^2}\right).$$ -/
theorem integral_trig_quad_form_rpow_of_le {β lam : ℝ} (s : ℝ) (hβ : 0 < β) (hlam : β ≤ lam) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      (Real.cos θ ^ 2 / β ^ 2 + Real.sin θ ^ 2 / lam ^ 2) ^ s =
    (2 * Real.pi * β / lam ^ (1 + 2 * s)) *
      ordinaryHypergeometric (1 / 2) (1 + s) 1 (1 - β ^ 2 / lam ^ 2) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le hβ hlam
  apply Complex.ofReal_injective
  rw [← integral_ofReal_complex]
  have hcongr : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      (((Real.cos θ ^ 2 / β ^ 2 + Real.sin θ ^ 2 / lam ^ 2) ^ s : ℝ) : ℂ) =
      ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        ((Real.cos θ ^ 2 / β ^ 2 + Real.sin θ ^ 2 / lam ^ 2 : ℝ) : ℂ) ^ (s : ℂ) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    exact Complex.ofReal_cpow (add_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
      (div_nonneg (sq_nonneg _) (sq_nonneg _))) s
  rw [hcongr, integral_trig_quad_form_cpow_of_le (s : ℂ) hβ hlam]
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_cpow hlam_pos.le, ofReal_ordinaryHypergeometric]
  push_cast
  rfl

private lemma rSq_image_Ioo :
    (fun r : ℝ ↦ r ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
  ext t
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
    exact ⟨sq_pos_of_pos hr0, by nlinarith⟩
  · rintro ⟨ht0, ht1⟩
    refine ⟨Real.sqrt t, ⟨Real.sqrt_pos.mpr ht0, ?_⟩, Real.sq_sqrt ht0.le⟩
    exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa using ht1)

/-- Complex radial Beta integral for $|\mathrm{Re}(s)| < 1$:
$$\int_{0}^{1} \frac{r^{2s+1}}{(1 - r^2)^s}\,dr = \frac{\Gamma(1+s)\Gamma(1-s)}{2}.$$ -/
theorem integral_radial_beta_cpow {s : ℂ} (hs : |s.re| < 1) :
    ∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) ^ (2 * s + 1) / (1 - (r : ℂ) ^ 2) ^ s =
      Complex.Gamma (1 + s) * Complex.Gamma (1 - s) / 2 := by
  have hs1 : -1 < s.re := (abs_lt.mp hs).1
  have hs2 : s.re < 1 := (abs_lt.mp hs).2
  have ha : 0 < (1 + s).re := by
    simp only [Complex.add_re, Complex.one_re]; linarith
  have hb : 0 < (1 - s).re := by
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div (1 + s) (1 - s) ha hb
  have hab : (1 + s) + (1 - s) = 2 := by ring
  have hG2 : Complex.Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]; norm_num
  have hbeta_Ioo : ∫ t in Set.Ioo (0 : ℝ) 1,
      (t : ℂ) ^ ((1 + s) - 1) * (1 - (t : ℂ)) ^ ((1 - s) - 1) =
      Complex.Gamma (1 + s) * Complex.Gamma (1 - s) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    simpa [Complex.betaIntegral, hab, hG2] using hbeta
  let g : ℝ → ℝ := fun r ↦ r ^ 2
  have hg_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt g (2 * r) (Set.Ioo (0 : ℝ) 1) r := by
    intro r _
    have hd : HasDerivAt g (2 * r ^ (2 - 1) * 1) r := (hasDerivAt_id r).pow 2
    simpa [g, pow_one] using hd.hasDerivWithinAt
  have hg_inj : Set.InjOn g (Set.Ioo (0 : ℝ) 1) := by
    intro r₁ hr₁ r₂ hr₂ hEq
    nlinarith [hr₁.1, hr₂.1, sq_nonneg (r₁ - r₂)]
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hg_deriv hg_inj
    (fun t : ℝ ↦ (1 / 2 : ℂ) * ((t : ℂ) ^ ((1 + s) - 1) * (1 - (t : ℂ)) ^ ((1 - s) - 1)))
  rw [rSq_image_Ioo, MeasureTheory.integral_const_mul, hbeta_Ioo, one_div_mul_eq_div] at hchg
  refine (hchg.trans (MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_)).symm
  have hr0 : 0 < r := hr.1
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hr_pow : ((r ^ 2 : ℝ) : ℂ) ^ ((1 + s) - 1) = (r : ℂ) ^ (2 * s) := by
    rw [show r ^ 2 = r ^ (2 : ℝ) by rw [Real.rpow_two],
      ← Complex.cpow_mul_ofReal_nonneg hr0.le (2 : ℝ) ((1 + s) - 1)]
    congr 1; push_cast; ring
  have h1r_pow : (1 - ((r ^ 2 : ℝ) : ℂ)) ^ ((1 - s) - 1) = ((1 - (r : ℂ) ^ 2) ^ s)⁻¹ := by
    rw [show (1 - s) - 1 = -s by ring, Complex.cpow_neg]
    push_cast; rfl
  have hr_mul : (r : ℂ) * (r : ℂ) ^ (2 * s) = (r : ℂ) ^ (2 * s + 1) := by
    calc (r : ℂ) * (r : ℂ) ^ (2 * s)
        = (r : ℂ) ^ (1 : ℂ) * (r : ℂ) ^ (2 * s) := by rw [Complex.cpow_one]
      _ = (r : ℂ) ^ (1 + 2 * s) := (Complex.cpow_add 1 (2 * s) hr_ne).symm
      _ = (r : ℂ) ^ (2 * s + 1) := by ring_nf
  simp only [abs_of_pos (by positivity : 0 < 2 * r), Complex.real_smul, g, hr_pow, h1r_pow]
  push_cast
  calc (2 * (r : ℂ)) * ((1 / 2 : ℂ) * ((r : ℂ) ^ (2 * s) * ((1 - (r : ℂ) ^ 2) ^ s)⁻¹))
      = ((r : ℂ) * (r : ℂ) ^ (2 * s)) / (1 - (r : ℂ) ^ 2) ^ s := by rw [div_eq_mul_inv]; ring
    _ = (r : ℂ) ^ (2 * s + 1) / (1 - (r : ℂ) ^ 2) ^ s := by rw [hr_mul]

/-- Real radial Beta integral for $|s| < 1$:
$$\int_{0}^{1} \frac{r^{2s+1}}{(1 - r^2)^s}\,dr = \frac{\Gamma(1+s)\Gamma(1-s)}{2}.$$ -/
theorem integral_radial_beta_rpow {s : ℝ} (hs : |s| < 1) :
    ∫ r in Set.Ioo (0 : ℝ) 1, r ^ (2 * s + 1) / (1 - r ^ 2) ^ s =
      Real.Gamma (1 + s) * Real.Gamma (1 - s) / 2 := by
  apply Complex.ofReal_injective
  rw [← integral_ofReal_complex]
  have hcongr : ∫ r in Set.Ioo (0 : ℝ) 1, ((r ^ (2 * s + 1) / (1 - r ^ 2) ^ s : ℝ) : ℂ) =
      ∫ r in Set.Ioo (0 : ℝ) 1, (r : ℂ) ^ (2 * (s : ℂ) + 1) / (1 - (r : ℂ) ^ 2) ^ (s : ℂ) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr0 : 0 ≤ r := hr.1.le
    have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    rw [Complex.ofReal_div, Complex.ofReal_cpow hr0, Complex.ofReal_cpow h1r2]
    push_cast
    rfl
  rw [hcongr, integral_radial_beta_cpow (by simpa using hs)]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, ← Complex.Gamma_ofReal]
  push_cast
  rfl

end SectionTwoTheorems

end Papers.arxiv_2210_02858
