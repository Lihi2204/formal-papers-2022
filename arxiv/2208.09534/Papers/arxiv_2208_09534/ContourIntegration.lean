module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bobkov, Gennadiy Chistyakov,
   Friedrich Götze, "Richter's local limit theorem, its refinement, and related results",
   arXiv:2208.09534 (arXiv:2208.09534v2), https://arxiv.org/abs/2208.09534, DOI:
   https://doi.org/10.1007/s10986-023-09598-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09534.EdgeworthExpansion
public import Papers.arxiv_2208_09534.GaussianApproximation
public import Papers.arxiv_2208_09534.StatuljavicusDecay

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rectangular Cauchy Contour Shift and Extended-Cone Characteristic Function Decay

Formalizes the complex-analytic rectangular Cauchy contour-shift core of Section 6 (lines
1368–1441, Equations (6.2), (6.3), and (6.5)) of S. G. Bobkov, G. P. Chistyakov, and F. Götze,
*Richter's local limit theorem, its refinement, and related results* (`arXiv:2208.09534v2`), under
standard Lean axioms.

Given a centered unit-variance random variable $X$ on a probability space $(\Omega, \mu)$ satisfying
$\int \exp(\alpha |X|)\, d\mu \le 2$ ($\alpha > 0$), we establish the sharpened saddle-point modulus
bound $\|z_0(\tau)\| \le \frac{4}{3} \|\tau\|$ on $\|\tau\| \le \alpha^3 / 32$ and the sign-matching
inequality $0 \le \tau \mathrm{Re}(z_0(\tau))$ for real
$\tau \in [-\alpha^3 / 32, \alpha^3 / 32]$, prove the extended-sector characteristic-function decay
$\|f(t + i y)\| \le \exp(-t^2 / 8)$ for $|t| \le \alpha^3 / 16$ and $|y| \le \frac{2}{3} |t|$
alongside vertical-boundary specializations at $t = \pm \varepsilon$, establish real-valuedness of
the shifted saddle-point integral via conjugation symmetry, apply Cauchy–Goursat's theorem on the
rectangle between $[-\varepsilon, \varepsilon]$ and $[-\varepsilon - i z_0(\tau),
\varepsilon - i z_0(\tau)]$ for both signs of $x$, absorb the vertical boundary error into the
exponential remainder $(5 - 2\sqrt{2}) M \exp(-n \varepsilon^2 / (5200 n_0 M^2))$, and instantiate
the combined estimate on the centered unit-variance uniform distribution `stdUniformLaw`.

## Main declarations

- `norm_saddlePoint_le_four_thirds_mul`, `re_saddlePoint_ofReal_neg`,
  `re_saddlePoint_ofReal_nonpos`, `mul_re_saddlePoint_ofReal_nonneg`: tightened saddle-point radius
  $\|z_0(\tau)\| \le \frac{4}{3} \|\tau\|$ and sign compatibility on $[-\alpha^3 / 32, \alpha^3 /
  32]$.
- `norm_complexCharFun_le_exp_neg_re_sq_div_eight`,
  `norm_complexCharFun_le_exp_neg_sq_div_eight`,
  `norm_complexCharFun_pm_add_I_le_exp_neg_sq_div_five`,
  `norm_complexCharFun_pm_add_I_le_exp_neg_sq_div_eight`: extended-cone sub-Gaussian modulus decay
  up to $|y| \le \frac{2}{3} |t|$ and vertical-segment boundary specializations at $t = \pm
  \varepsilon$.
- `complexCGF_conj`, `im_intervalIntegral_saddlePoint_contour_eq_zero`: conjugation symmetry of $K$
  on $\|z\| \le \alpha / 2$ and real-valuedness of the saddle-point contour integral.
- `norm_intervalIntegral_charFun_sub_saddlePoint_contour_le`,
  `norm_central_charFun_integral_sub_saddle_contour_le`, `vertical_contour_error_le_remainder`,
  `abs_central_charFun_integral_sub_saddle_contour_le_remainder`,
  `stdUniformLaw_central_charFun_sub_saddle_contour_le`: rectangular Cauchy contour shift,
  vertical-segment remainder absorption, and concrete `stdUniformLaw` non-vacuity witness.

## Source correspondence

- `main.tex`, Section 6 (lines 1368–1441):
  - Equation (6.5) and extended vertical-segment sector decay (lines 1368–1373, 1405–1410):
    `norm_complexCharFun_pm_add_I_le_exp_neg_sq_div_five`,
    `norm_complexCharFun_le_exp_neg_re_sq_div_eight`,
    `norm_complexCharFun_le_exp_neg_sq_div_eight`,
    `norm_complexCharFun_pm_add_I_le_exp_neg_sq_div_eight`.
  - Saddle-point radius and sign compatibility for $h = z_0(\tau)$ (lines 1390–1404, 1435–1440):
    `norm_saddlePoint_le_four_thirds_mul`, `re_saddlePoint_ofReal_neg`,
    `re_saddlePoint_ofReal_nonpos`, `mul_re_saddlePoint_ofReal_nonneg`.
  - Equations (6.2)–(6.3), rectangular Cauchy shift, and vertical error absorption
    (lines 1348–1355, 1374–1441): `complexCGF_conj`,
    `im_intervalIntegral_saddlePoint_contour_eq_zero`,
    `norm_intervalIntegral_charFun_sub_saddlePoint_contour_le`,
    `norm_central_charFun_integral_sub_saddle_contour_le`, `vertical_contour_error_le_remainder`,
    `abs_central_charFun_integral_sub_saddle_contour_le_remainder`,
    `stdUniformLaw_central_charFun_sub_saddle_contour_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_09534

open Complex Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

/-! ### Private calculus, Orlicz-scale, and complex-exponential helpers -/

section AnalyticHelpers

private lemma norm_le_of_deriv_le_pow_contour (h h' : ℝ → ℂ) {C : ℝ} (k : ℕ) (h0 : h 0 = 0)
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h' s) s)
    (hb : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖h' s‖ ≤ C * s ^ k / (k.factorial : ℝ)) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h s‖ ≤ C * s ^ (k + 1) / ((k + 1).factorial : ℝ) :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp [h0])
    (fun s ↦ by
      convert (((hasDerivAt_pow (k + 1) s).const_mul C).div_const
        (((k + 1).factorial : ℕ) : ℝ)) using 1
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk, hkf]) hb

private lemma uIcc_mul_nonpos_of_mul_nonneg {a h u : ℝ} (hah : 0 ≤ a * h)
    (hu : u ∈ Set.uIcc 0 (-h)) : u * a ≤ 0 := by
  rcases Set.mem_uIcc.mp hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ <;>
    rcases le_or_gt 0 a with ha | ha <;> nlinarith

private lemma abs_le_of_mem_uIcc_zero_neg {h u : ℝ} (hu : u ∈ Set.uIcc 0 (-h)) : |u| ≤ |h| := by
  rcases Set.mem_uIcc.mp hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
  · rw [abs_of_nonneg hu1, abs_of_nonpos (by linarith)]
    exact hu2
  · rw [abs_of_nonpos hu2, abs_of_nonneg (by linarith)]
    linarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {α : ℝ}

private lemma sq_le_ten_div_thirteen_of_exp_abs_le_two (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) :
    α ^ 2 ≤ 10 / 13 := by
  have hint_sq : Integrable (fun ω ↦ X ω ^ 2) μ :=
    integrable_pow_of_mem_interior_integrableExpSet
      (zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint) 2
  have hpt : ∀ ω, 1 + (13 / 10 * α ^ 2) * X ω ^ 2 ≤ Real.exp (α * |X ω|) := fun ω ↦ by
    set y := α * |X ω|
    have hy0 : 0 ≤ y := by positivity
    have hsum := Real.sum_le_exp_of_nonneg hy0 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    have hy_sq : y ^ 2 = α ^ 2 * X ω ^ 2 := by
      dsimp only [y]; rw [mul_pow, sq_abs]
    have hpos : 0 ≤ y * ((5 * y - 12) ^ 2 + 6) := by positivity
    nlinarith
  have hlow : 1 + 13 / 10 * α ^ 2 ≤ ∫ ω, Real.exp (α * |X ω|) ∂μ := by
    calc 1 + 13 / 10 * α ^ 2
        = ∫ ω, (1 + (13 / 10 * α ^ 2) * X ω ^ 2) ∂μ := by
            rw [integral_add (integrable_const _) (hint_sq.const_mul _), integral_const,
              probReal_univ, one_smul, integral_const_mul, hsq, mul_one]
      _ ≤ ∫ ω, Real.exp (α * |X ω|) ∂μ :=
            integral_mono ((integrable_const _).add (hint_sq.const_mul _)) hint hpt
  linarith

private lemma cexp_complexCGF_eq_complexMGF (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) {w : ℂ} (hw : ‖w‖ ≤ α / 2) :
    Complex.exp (complexCGF X μ w) = complexMGF X μ w := by
  have hnz : ‖-Complex.I * w‖ ≤ α / 2 := by simpa using hw
  have hsub := norm_complexCharFun_sub_one_le hX hα hint hbound hnz
  have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 1) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    exact h
  have hlt1 : ‖complexMGF X μ w - 1‖ < 1 := by
    rw [← complexCharFun_neg_I_mul]
    exact hsub.trans_lt ((div_lt_one (Real.exp_pos 1)).mpr (by linarith))
  have hne : complexMGF X μ w ≠ 0 := by
    intro h0; rw [h0] at hlt1; norm_num at hlt1
  rw [complexCGF_def, Complex.exp_log hne]

private lemma complexCharFun_eq_cexp_complexCGF (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ α / 2) :
    complexCharFun X μ z = Complex.exp (complexCGF X μ (Complex.I * z)) := by
  rw [complexCharFun_def,
    cexp_complexCGF_eq_complexMGF hX hα hint hbound (by simpa using hz)]

private lemma norm_deriv_complexCGF_sub_self_le (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {z : ℂ} (hz : ‖z‖ ≤ α / 16) :
    ‖deriv (complexCGF X μ) z - z‖ ≤ 4 / α ^ 3 * ‖z‖ ^ 2 := by
  have hA := analyticOnNhd_complexCGF_closedBall hX hα hint hbound
  have hd0 : deriv (complexCGF X μ) 0 = 0 := by
    have h := deriv_complexCGF_eq_add_tsum hX hα hint hbound hmean hsq
      (z := 0) (by rw [norm_zero]; positivity)
    simpa using h
  have hmem16 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖(s : ℂ) * z‖ ≤ α / 16 := by
    rintro s ⟨hs0, hs1⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
    exact (mul_le_of_le_one_left (norm_nonneg z) hs1).trans hz
  have hd_path : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ (t : ℂ) * z) z s := fun s ↦ by
    simpa using ((hasDerivAt_id (s : ℂ)).mul_const z).comp_ofReal
  have hd1_at : ∀ w : ℂ, ‖w‖ ≤ α / 16 →
      HasDerivAt (deriv (complexCGF X μ)) (iteratedDeriv 2 (complexCGF X μ) w) w := fun w hw ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hA.deriv w
      (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)).differentiableAt.hasDerivAt
  set C := 8 / α ^ 3 * ‖z‖ ^ 2
  let g : ℝ → ℂ := fun s ↦ deriv (complexCGF X μ) ((s : ℂ) * z) - (s : ℂ) * z
  let g' : ℝ → ℂ := fun s ↦ (iteratedDeriv 2 (complexCGF X μ) ((s : ℂ) * z) - 1) * z
  have hbound_s : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖g s‖ ≤ C * s ^ 2 / ((2 : ℕ).factorial : ℝ) :=
    norm_le_of_deriv_le_pow_contour g g' 1 (by simp [g, hd0])
      (fun s hs ↦ by
        have hcomp : HasDerivAt (fun t : ℝ ↦ deriv (complexCGF X μ) ((t : ℂ) * z))
            (z • iteratedDeriv 2 (complexCGF X μ) ((s : ℂ) * z)) s :=
          HasDerivAt.scomp s (hd1_at _ (hmem16 s hs)) (hd_path s)
        exact (hcomp.sub (hd_path s)).congr_deriv (by dsimp only [g']; simp; ring))
      (fun s hs ↦ by
        have hs_Icc := Set.Ico_subset_Icc_self hs
        have h2 := norm_iteratedDeriv_two_complexCGF_sub_one_le_mul_norm_of_le_div_sixteen
          hX hα hint hbound hmean hsq (hmem16 s hs_Icc)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_Icc.1] at h2
        dsimp only [g', C]
        rw [norm_mul, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
        exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg z)).trans_eq (by ring))
  have h1 := hbound_s 1 ⟨zero_le_one, le_rfl⟩
  simp only [g, C, Complex.ofReal_one, one_mul, one_pow, mul_one, Nat.factorial_two,
    Nat.cast_ofNat] at h1
  exact h1.trans_eq (by ring)

private lemma norm_complexCGF_sub_sq_div_two_le (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {w : ℂ} (hw : ‖w‖ ≤ α / 16) :
    ‖complexCGF X μ w - w ^ 2 / 2‖ ≤ 4 / (3 * α ^ 3) * ‖w‖ ^ 3 := by
  have hA := analyticOnNhd_complexCGF_closedBall hX hα hint hbound
  have hmem16 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖(s : ℂ) * w‖ ≤ α / 16 := by
    rintro s ⟨hs0, hs1⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
    exact (mul_le_of_le_one_left (norm_nonneg w) hs1).trans hw
  have hd_path : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ (t : ℂ) * w) w s := fun s ↦ by
    simpa using ((hasDerivAt_id (s : ℂ)).mul_const w).comp_ofReal
  have hd0_at : ∀ u : ℂ, ‖u‖ ≤ α / 16 →
      HasDerivAt (complexCGF X μ) (deriv (complexCGF X μ) u) u := fun u hu ↦
    (hA u (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)).differentiableAt.hasDerivAt
  set C := 8 / α ^ 3 * ‖w‖ ^ 3
  let h : ℝ → ℂ := fun s ↦ complexCGF X μ ((s : ℂ) * w) - ((s : ℂ) * w) ^ 2 / 2
  let h' : ℝ → ℂ := fun s ↦ (deriv (complexCGF X μ) ((s : ℂ) * w) - (s : ℂ) * w) * w
  have hbound_s : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h s‖ ≤ C * s ^ 3 / ((3 : ℕ).factorial : ℝ) :=
    norm_le_of_deriv_le_pow_contour h h' 2 (by simp [h])
      (fun s hs ↦ by
        have hcomp : HasDerivAt (fun t : ℝ ↦ complexCGF X μ ((t : ℂ) * w))
            (w • deriv (complexCGF X μ) ((s : ℂ) * w)) s :=
          HasDerivAt.scomp (h := fun t : ℝ ↦ (t : ℂ) * w) (g₁ := complexCGF X μ) s
            (hd0_at _ (hmem16 s hs)) (hd_path s)
        have hsq' : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) * w) ^ 2 / 2)
            ((2 : ℕ) * ((s : ℂ) * w) ^ 1 * w / 2) s :=
          ((hd_path s).pow 2).div_const 2
        exact (hcomp.sub hsq').congr_deriv (by dsimp only [h']; simp; ring))
      (fun s hs ↦ by
        have hs_Icc := Set.Ico_subset_Icc_self hs
        have h1 := norm_deriv_complexCGF_sub_self_le hX hα hint hbound hmean hsq (hmem16 s hs_Icc)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_Icc.1] at h1
        dsimp only [h', C]
        rw [norm_mul, Nat.factorial_two, Nat.cast_ofNat]
        exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg w)).trans_eq (by ring))
  have h1 := hbound_s 1 ⟨zero_le_one, le_rfl⟩
  simp only [h, C, Complex.ofReal_one, one_mul, one_pow, mul_one] at h1
  norm_num [Nat.factorial] at h1
  exact h1.trans_eq (by ring)

end AnalyticHelpers

/-! ### Tightened saddle-point radius and sign compatibility -/

section SaddlePointBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {α : ℝ}

/-- **Sharpened saddle-point modulus bound**: on a probability space with $\int X\, d\mu = 0$,
$\int X^2\, d\mu = 1$, and $\int \exp(\alpha |X|)\, d\mu \le 2$ ($\alpha > 0$), every
$\tau \in \mathbb{C}$ with $\|\tau\| \le \alpha^3 / 32$ satisfies
$\|z_0(\tau)\| \le \frac{4}{3} \|\tau\|$, where $z_0(\tau)$ is `saddlePoint X μ τ`. -/
theorem norm_saddlePoint_le_four_thirds_mul (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) :
    ‖saddlePoint X μ τ‖ ≤ (4 / 3 : ℝ) * ‖τ‖ := by
  have hα1 : α < 1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  have hα3 : α ^ 3 ≤ α := by nlinarith [show α ^ 2 ≤ α by nlinarith]
  set z₀ := saddlePoint X μ τ
  have hz₀ : ‖z₀‖ ≤ α ^ 3 / 16 := norm_saddlePoint_le hX hα hint hbound hmean hsq hτ
  have hdiff := norm_deriv_complexCGF_sub_self_le hX hα hint hbound hmean hsq
    (z := z₀) (by linarith)
  rw [deriv_complexCGF_saddlePoint hX hα hint hbound hmean hsq hτ] at hdiff
  have hquarter : ‖τ - z₀‖ ≤ (1 / 4 : ℝ) * ‖z₀‖ := by
    calc ‖τ - z₀‖ ≤ 4 / α ^ 3 * ‖z₀‖ ^ 2 := hdiff
      _ = (4 / α ^ 3 * ‖z₀‖) * ‖z₀‖ := by ring
      _ ≤ (4 / α ^ 3 * (α ^ 3 / 16)) * ‖z₀‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hz₀ (by positivity)) (norm_nonneg z₀)
      _ = (1 / 4 : ℝ) * ‖z₀‖ := by field_simp [hα.ne']; ring
  have htri : ‖z₀‖ ≤ ‖τ‖ + ‖τ - z₀‖ := by
    simpa [sub_sub_cancel] using norm_sub_le τ (τ - z₀)
  linarith

/-- **Sign compatibility of the real saddle point**: under $\int X\, d\mu = 0$,
$\int X^2\, d\mu = 1$, and $\int \exp(\alpha |X|)\, d\mu \le 2$ ($\alpha > 0$), every real
$\tau \in [-\alpha^3 / 32, \alpha^3 / 32]$ satisfies
$0 \le \tau \cdot (\mathrm{saddlePoint}\,X\,\mu\,(\tau : \mathbb{C})).\mathrm{re}$. -/
theorem mul_re_saddlePoint_ofReal_nonneg (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℝ} (hτ : τ ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32)) :
    0 ≤ τ * (saddlePoint X μ (τ : ℂ)).re := by
  have hα1 : α < 1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  have hα3 : α ^ 3 ≤ α := by nlinarith [show α ^ 2 ≤ α by nlinarith]
  have hτ_norm : ‖(τ : ℂ)‖ ≤ α ^ 3 / 32 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hτ
  set x₀ := (saddlePoint X μ (τ : ℂ)).re
  have hx₀_eq : saddlePoint X μ (τ : ℂ) = (x₀ : ℂ) :=
    saddlePoint_ofReal_eq_re hX hα hint hbound hmean hsq hτ
  have hx₀_norm : ‖(x₀ : ℂ)‖ ≤ α ^ 3 / 16 := by
    rw [← hx₀_eq]; exact norm_saddlePoint_le hX hα hint hbound hmean hsq hτ_norm
  have hdiff := norm_deriv_complexCGF_sub_self_le hX hα hint hbound hmean hsq
    (z := (x₀ : ℂ)) (by linarith)
  rw [← hx₀_eq, deriv_complexCGF_saddlePoint hX hα hint hbound hmean hsq hτ_norm, hx₀_eq,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
    Real.norm_eq_abs] at hdiff
  have hx₀_abs : |x₀| ≤ α ^ 3 / 16 := by
    rwa [Complex.norm_real, Real.norm_eq_abs] at hx₀_norm
  have hquarter : |τ - x₀| ≤ (1 / 4 : ℝ) * |x₀| := by
    calc |τ - x₀| ≤ 4 / α ^ 3 * |x₀| ^ 2 := hdiff
      _ = (4 / α ^ 3 * |x₀|) * |x₀| := by ring
      _ ≤ (4 / α ^ 3 * (α ^ 3 / 16)) * |x₀| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hx₀_abs (by positivity)) (abs_nonneg x₀)
      _ = (1 / 4 : ℝ) * |x₀| := by field_simp [hα.ne']; ring
  have hsq_le := pow_le_pow_left₀ (abs_nonneg _) hquarter 2
  rw [sq_abs, mul_pow, sq_abs] at hsq_le
  nlinarith [sq_nonneg τ, sq_nonneg x₀]

/-- For real $\tau \in [-\alpha^3 / 32, 0)$, `saddlePoint X μ (τ : ℂ)` has strictly negative real
part. -/
theorem re_saddlePoint_ofReal_neg (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℝ} (hτ : τ ∈ Set.Ico (-(α ^ 3 / 32)) 0) :
    (saddlePoint X μ (τ : ℂ)).re < 0 := by
  have hτ_Icc : τ ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32) :=
    ⟨hτ.1, hτ.2.le.trans (by positivity)⟩
  have hmul := mul_re_saddlePoint_ofReal_nonneg hX hα hint hbound hmean hsq hτ_Icc
  by_contra! hge
  rcases eq_or_lt_of_le hge with h0 | hpos
  · have hτ_norm : ‖(τ : ℂ)‖ ≤ α ^ 3 / 32 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hτ_Icc
    have hz₀ : saddlePoint X μ (τ : ℂ) = 0 := by
      rw [saddlePoint_ofReal_eq_re hX hα hint hbound hmean hsq hτ_Icc, ← h0, Complex.ofReal_zero]
    have hinj := injOn_saddlePoint_closedBall hX hα hint hbound hmean hsq
      (by simpa using hτ_norm) (Metric.mem_closedBall_self (by positivity))
      (hz₀.trans (saddlePoint_zero hX hα hint hmean hsq).symm)
    have : τ = 0 := Complex.ofReal_eq_zero.mp hinj
    linarith [hτ.2]
  · nlinarith [hτ.2]

/-- For real $\tau \in [-\alpha^3 / 32, 0]$, `(saddlePoint X μ (τ : ℂ)).re ≤ 0`. -/
theorem re_saddlePoint_ofReal_nonpos (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℝ} (hτ : τ ∈ Set.Icc (-(α ^ 3 / 32)) 0) :
    (saddlePoint X μ (τ : ℂ)).re ≤ 0 := by
  rcases eq_or_lt_of_le hτ.2 with rfl | hneg
  · simp [saddlePoint_zero hX hα hint hmean hsq]
  · exact (re_saddlePoint_ofReal_neg hX hα hint hbound hmean hsq ⟨hτ.1, hneg⟩).le

end SaddlePointBounds

/-! ### Extended-cone characteristic-function decay and boundary specializations -/

section ExtendedConeDecay

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {α : ℝ}

/-- **Extended-sector sub-Gaussian modulus bound for `complexCharFun`** (`z : ℂ` form): under
$\int X\, d\mu = 0$, $\int X^2\, d\mu = 1$, and $\int \exp(\alpha |X|)\, d\mu \le 2$ ($\alpha > 0$),
every $z \in \mathbb{C}$ satisfying $|\mathrm{Re}(z)| \le \alpha^3 / 16$ and
$|\mathrm{Im}(z)| \le \frac{2}{3} |\mathrm{Re}(z)|$ obeys
$\|f(z)\| \le \exp(-\mathrm{Re}(z)^2 / 8)$. -/
theorem norm_complexCharFun_le_exp_neg_re_sq_div_eight (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {z : ℂ} (hre : |z.re| ≤ α ^ 3 / 16)
    (him : |z.im| ≤ (2 / 3 : ℝ) * |z.re|) :
    ‖complexCharFun X μ z‖ ≤ Real.exp (-(z.re ^ 2 / 8)) := by
  have hα_sq : α ^ 2 ≤ 10 / 13 :=
    sq_le_ten_div_thirteen_of_exp_abs_le_two hX hα hint hbound hsq
  set t := z.re
  set y := z.im
  set w := Complex.I * z
  have hy_sq : y ^ 2 ≤ (4 / 9 : ℝ) * t ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg y) him 2
    rw [sq_abs, mul_pow, sq_abs] at h1; linarith
  have hw_norm_le : ‖w‖ ≤ (11 / 9 : ℝ) * |t| := by
    have hnorm_eq : ‖w‖ = ‖z‖ := by simp [w]
    rw [hnorm_eq]
    have hsq_z : ‖z‖ ^ 2 ≤ ((11 / 9 : ℝ) * |t|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, sq_abs]
      nlinarith [sq_nonneg t]
    nlinarith [norm_nonneg z, abs_nonneg t]
  have hw_16 : ‖w‖ ≤ α / 16 := by
    calc ‖w‖ ≤ (11 / 9 : ℝ) * |t| := hw_norm_le
      _ ≤ (11 / 9 : ℝ) * (α ^ 3 / 16) := mul_le_mul_of_nonneg_left hre (by positivity)
      _ = ((11 / 9 : ℝ) * α ^ 2) * (α / 16) := by ring
      _ ≤ ((11 / 9 : ℝ) * (10 / 13)) * (α / 16) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hα_sq (by positivity)) (by positivity)
      _ ≤ α / 16 := by linarith
  have hz_eq : complexCharFun X μ z = Complex.exp (complexCGF X μ w) :=
    complexCharFun_eq_cexp_complexCGF hX hα hint hbound
      (by simpa [w] using hw_16.trans (by linarith))
  rw [hz_eq, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have htay := norm_complexCGF_sub_sq_div_two_le hX hα hint hbound hmean hsq hw_16
  have hre_diff : (complexCGF X μ w - w ^ 2 / 2).re ≤ 4 / (3 * α ^ 3) * ‖w‖ ^ 3 :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans htay)
  have hw2_re : (w ^ 2 / 2).re = (y ^ 2 - t ^ 2) / 2 := by
    have hw_eq : w = -(y : ℂ) + Complex.I * (t : ℂ) := by
      apply Complex.ext <;> simp [w, t, y]
    rw [hw_eq, sq]
    simp [Complex.mul_re]
    ring
  have hcub : 4 / (3 * α ^ 3) * ‖w‖ ^ 3 ≤ (1331 / 8748 : ℝ) * t ^ 2 := by
    have hw3 : ‖w‖ ^ 3 ≤ (1331 / 729 : ℝ) * |t| * t ^ 2 := by
      calc ‖w‖ ^ 3 ≤ ((11 / 9 : ℝ) * |t|) ^ 3 := pow_le_pow_left₀ (norm_nonneg w) hw_norm_le 3
        _ = (1331 / 729 : ℝ) * |t| * t ^ 2 := by rw [← sq_abs]; ring
    calc 4 / (3 * α ^ 3) * ‖w‖ ^ 3
        ≤ 4 / (3 * α ^ 3) * ((1331 / 729 : ℝ) * |t| * t ^ 2) :=
          mul_le_mul_of_nonneg_left hw3 (by positivity)
      _ ≤ 4 / (3 * α ^ 3) * ((1331 / 729 : ℝ) * (α ^ 3 / 16) * t ^ 2) := by gcongr
      _ = (1331 / 8748 : ℝ) * t ^ 2 := by field_simp [hα.ne']; ring
  have hre_split : (complexCGF X μ w).re = (w ^ 2 / 2).re + (complexCGF X μ w - w ^ 2 / 2).re := by
    simp
  linarith [sq_nonneg t]

/-- **Extended-cone sub-Gaussian modulus bound for `complexCharFun`** (`t + i y` form): under
$\int X\, d\mu = 0$, $\int X^2\, d\mu = 1$, and $\int \exp(\alpha |X|)\, d\mu \le 2$ ($\alpha > 0$),
for all $t, y \in \mathbb{R}$ with $|t| \le \alpha^3 / 16$ and $|y| \le \frac{2}{3} |t|$,
$\|f(t + i y)\| \le \exp(-t^2 / 8)$. -/
theorem norm_complexCharFun_le_exp_neg_sq_div_eight (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {t y : ℝ} (ht : |t| ≤ α ^ 3 / 16)
    (hy : |y| ≤ (2 / 3 : ℝ) * |t|) :
    ‖complexCharFun X μ ((t : ℂ) + Complex.I * (y : ℂ))‖ ≤ Real.exp (-(t ^ 2 / 8)) := by
  simpa using norm_complexCharFun_le_exp_neg_re_sq_div_eight hX hα hint hbound hmean hsq
    (z := (t : ℂ) + Complex.I * (y : ℂ)) (by simpa using ht) (by simpa using hy)

/-- Vertical-segment specialization at $t = \pm \varepsilon$ for $|y| \le \varepsilon / 2$ and
$0 \le \varepsilon \le \alpha^3 / 16$: $\|f(\pm \varepsilon + i y)\| \le \exp(-\varepsilon^2 / 5)$.
-/
theorem norm_complexCharFun_pm_add_I_le_exp_neg_sq_div_five (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {ε y : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ α ^ 3 / 16)
    (hy : |y| ≤ ε / 2) :
    ‖complexCharFun X μ ((ε : ℂ) + Complex.I * (y : ℂ))‖ ≤ Real.exp (-(ε ^ 2 / 5)) ∧
      ‖complexCharFun X μ (-(ε : ℂ) + Complex.I * (y : ℂ))‖ ≤ Real.exp (-(ε ^ 2 / 5)) := by
  have hε8 : |ε| ≤ α ^ 3 / 8 := by rw [abs_of_nonneg hε₀]; linarith
  have hy_abs : |y| ≤ |ε| / 2 := by rwa [abs_of_nonneg hε₀]
  refine ⟨?_, ?_⟩
  · simpa [neg_div] using
      norm_complexCharFun_le_exp_neg_sq_div_five hX hα hint hbound hmean hsq hε8 hy_abs
  · have h := norm_complexCharFun_le_exp_neg_sq_div_five hX hα hint hbound hmean hsq
      (t := -ε) (by simpa using hε8) (by simpa using hy_abs)
    simpa [neg_div] using h

/-- Vertical-segment specialization at $t = \pm \varepsilon$ for $|y| \le \frac{2}{3} \varepsilon$
and $0 \le \varepsilon \le \alpha^3 / 16$:
$\|f(\pm \varepsilon + i y)\| \le \exp(-\varepsilon^2 / 8)$. -/
theorem norm_complexCharFun_pm_add_I_le_exp_neg_sq_div_eight (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {ε y : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ α ^ 3 / 16)
    (hy : |y| ≤ (2 / 3 : ℝ) * ε) :
    ‖complexCharFun X μ ((ε : ℂ) + Complex.I * (y : ℂ))‖ ≤ Real.exp (-(ε ^ 2 / 8)) ∧
      ‖complexCharFun X μ (-(ε : ℂ) + Complex.I * (y : ℂ))‖ ≤ Real.exp (-(ε ^ 2 / 8)) := by
  have hε16 : |ε| ≤ α ^ 3 / 16 := by rwa [abs_of_nonneg hε₀]
  have hy_abs : |y| ≤ (2 / 3 : ℝ) * |ε| := by rwa [abs_of_nonneg hε₀]
  refine ⟨norm_complexCharFun_le_exp_neg_sq_div_eight hX hα hint hbound hmean hsq hε16 hy_abs, ?_⟩
  have h := norm_complexCharFun_le_exp_neg_sq_div_eight hX hα hint hbound hmean hsq
    (t := -ε) (by simpa using hε16) (by simpa using hy_abs)
  simpa using h

end ExtendedConeDecay

/-! ### Real-valuedness and rectangular Cauchy contour shift -/

section ContourShift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {α : ℝ}

/-- Complex-conjugation equivariance of `complexCGF X μ` on the closed disc $\|z\| \le \alpha / 2$:
$K(\overline{z}) = \overline{K(z)}$. -/
theorem complexCGF_conj (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ α / 2) :
    complexCGF X μ (starRingEnd ℂ z) = starRingEnd ℂ (complexCGF X μ z) := by
  have hz_conj : ‖starRingEnd ℂ z‖ ≤ α / 2 := by simpa using hz
  have hs1 : HasSum
      (fun k : ℕ ↦ starRingEnd ℂ ((cumulant X k μ : ℂ) / (k.factorial : ℂ) * z ^ k))
      (starRingEnd ℂ (complexCGF X μ z)) :=
    (hasSum_complexCGF hX hα hint hbound hz).star
  exact (hasSum_complexCGF hX hα hint hbound hz_conj).unique (hs1.congr_fun fun _ ↦ by simp)

/-- **Real-valuedness of the saddle-point vertical contour integral**: for real
$\tau \in [-\alpha^3 / 32, \alpha^3 / 32]$, $0 \le \varepsilon \le \alpha^3 / 16$, and
$n \in \mathbb{N}$, the integral
$\int_{-\varepsilon}^{\varepsilon} \exp(n (K(z_0(\tau) + i t) - \tau (z_0(\tau) + i t)))\, dt$
has vanishing imaginary part. -/
theorem im_intervalIntegral_saddlePoint_contour_eq_zero (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {τ : ℝ} (hτ : τ ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32))
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ α ^ 3 / 16) (n : ℕ) :
    (∫ t in -ε..ε, Complex.exp ((n : ℂ) *
      (complexCGF X μ (saddlePoint X μ (τ : ℂ) + Complex.I * (t : ℂ)) -
        (τ : ℂ) * (saddlePoint X μ (τ : ℂ) + Complex.I * (t : ℂ))))).im = 0 := by
  set z₀ := saddlePoint X μ (τ : ℂ)
  have hτ_norm : ‖(τ : ℂ)‖ ≤ α ^ 3 / 32 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hτ
  have hz₀_conj : starRingEnd ℂ z₀ = z₀ :=
    Complex.conj_eq_iff_im.mpr (im_saddlePoint_ofReal hX hα hint hbound hmean hsq hτ)
  let g : ℝ → ℂ := fun t ↦ Complex.exp ((n : ℂ) *
    (complexCGF X μ (z₀ + Complex.I * (t : ℂ)) - (τ : ℂ) * (z₀ + Complex.I * (t : ℂ))))
  have hg_symm : ∀ t ∈ Set.uIcc (-ε) ε, g (-t) = starRingEnd ℂ (g t) := fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht
    have ht_abs : |t| ≤ α ^ 3 / 16 := (abs_le.mpr ht).trans hε
    have hw_ball := saddlePoint_add_I_mul_mem_closedBall hX hα hint hbound hmean hsq hτ_norm ht_abs
    rw [Metric.mem_closedBall, dist_zero_right] at hw_ball
    have hw_conj : starRingEnd ℂ (z₀ + Complex.I * (t : ℂ)) = z₀ + Complex.I * ((-t : ℝ) : ℂ) := by
      simp [hz₀_conj, mul_neg]
    dsimp only [g]
    rw [← Complex.exp_conj, map_mul, Complex.conj_natCast, map_sub,
      ← complexCGF_conj hX hα hint hbound hw_ball, map_mul, Complex.conj_ofReal, hw_conj]
  have hcomp : (∫ t in -ε..ε, g (-t)) = ∫ t in -ε..ε, g t := by
    simp [intervalIntegral.integral_comp_neg]
  have hconj_int : starRingEnd ℂ (∫ t in -ε..ε, g t) = ∫ t in -ε..ε, g t := by
    calc starRingEnd ℂ (∫ t in -ε..ε, g t)
        = ∫ t in -ε..ε, starRingEnd ℂ (g t) :=
          (Complex.conjLIE.toLinearIsometry.intervalIntegral_comp_comm g).symm
      _ = ∫ t in -ε..ε, g (-t) :=
          intervalIntegral.integral_congr fun t ht ↦ (hg_symm t ht).symm
      _ = ∫ t in -ε..ε, g t := hcomp
  exact Complex.conj_eq_iff_im.mp hconj_int

/-- Complex-norm rectangular Cauchy shift estimate between the truncated real-axis characteristic
integral and the shifted saddle-point contour integral: for $1 \le n$,
$0 < \varepsilon \le \alpha^3 / 16$, and $|x / \sqrt{n}| \le \varepsilon / 2$, the difference of
integrals over $[-\varepsilon, \varepsilon]$ has norm bounded by
$\frac{4}{3} \varepsilon \exp(-n \varepsilon^2 / 8)$. -/
theorem norm_intervalIntegral_charFun_sub_saddlePoint_contour_le (hX : AEMeasurable X μ)
    (hα : 0 < α) (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε₀ : 0 < ε)
    (hε : ε ≤ α ^ 3 / 16) {x : ℝ} (hx : |x / Real.sqrt n| ≤ ε / 2) :
    let τ : ℝ := x / Real.sqrt n
    let z₀ : ℂ := saddlePoint X μ (τ : ℂ)
    ‖(∫ t in -ε..ε, Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ) * Real.sqrt n)) *
          charFun (μ.map X) t ^ n) -
      (∫ t in -ε..ε, Complex.exp ((n : ℂ) *
          (complexCGF X μ (z₀ + Complex.I * (t : ℂ)) -
            (τ : ℂ) * (z₀ + Complex.I * (t : ℂ)))))‖ ≤
      (4 / 3 : ℝ) * ε * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
  intro τ z₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hτ_abs : |τ| ≤ α ^ 3 / 32 := hx.trans (by linarith)
  have hτ_Icc : τ ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32) := abs_le.mp hτ_abs
  have hτ_norm : ‖(τ : ℂ)‖ ≤ α ^ 3 / 32 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hτ_abs
  set h : ℝ := z₀.re
  have hz₀_eq : z₀ = (h : ℂ) := saddlePoint_ofReal_eq_re hX hα hint hbound hmean hsq hτ_Icc
  have hh_abs : |h| ≤ (2 / 3 : ℝ) * ε := by
    have h43 := norm_saddlePoint_le_four_thirds_mul hX hα hint hbound hmean hsq hτ_norm
    rw [show saddlePoint X μ (τ : ℂ) = z₀ from rfl, hz₀_eq, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at h43
    exact h43.trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by ring))
  have hx_eq : x * Real.sqrt n = τ * (n : ℝ) := by
    dsimp only [τ]
    field_simp [hsqrt_pos.ne']
    rw [Real.sq_sqrt hn_pos.le]
  have hx_nonneg : 0 ≤ (x * Real.sqrt n) * h := by
    rw [hx_eq, mul_right_comm]
    exact mul_nonneg (mul_re_saddlePoint_ofReal_nonneg hX hα hint hbound hmean hsq hτ_Icc) hn_pos.le
  let F : ℂ → ℂ := fun z ↦
    Complex.exp (-(Complex.I * z * (x : ℂ) * Real.sqrt n)) * complexCharFun X μ z ^ n
  let c₁ : ℂ := ((-ε : ℝ) : ℂ)
  let c₂ : ℂ := (ε : ℂ) + ((-h : ℝ) : ℂ) * Complex.I
  have hc₁_re : c₁.re = -ε := by simp [c₁]
  have hc₁_im : c₁.im = 0 := by simp [c₁]
  have hc₂_re : c₂.re = ε := by simp [c₂]
  have hc₂_im : c₂.im = -h := by simp [c₂]
  have hF_diff : DifferentiableOn ℂ F (Set.uIcc c₁.re c₂.re ×ℂ Set.uIcc c₁.im c₂.im) := by
    intro z hz
    rw [Complex.mem_reProdIm, hc₁_im, hc₂_im] at hz
    have hα_lt : α ^ 3 < α := by
      have hα1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
      nlinarith [show α ^ 2 < α by nlinarith]
    have him_lt : |z.im| < α := by
      have hu := abs_le_of_mem_uIcc_zero_neg hz.2
      linarith
    have hcf : DifferentiableAt ℂ (complexCharFun X μ) z :=
      (analyticOnNhd_complexCharFun_of_integrable_exp_abs hX hint z him_lt).differentiableAt
    have hexp : DifferentiableAt ℂ
        (fun w : ℂ ↦ Complex.exp (-(Complex.I * w * (x : ℂ) * Real.sqrt n))) z := by fun_prop
    exact (hexp.mul (hcf.pow n)).differentiableWithinAt
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F c₁ c₂ hF_diff
  rw [hc₁_re, hc₁_im, hc₂_re, hc₂_im] at hrect
  have htop : (∫ t : ℝ in -ε..ε, F ((t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) =
      ∫ t in -ε..ε, Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ) * Real.sqrt n)) *
        charFun (μ.map X) t ^ n := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [F, complexCharFun_ofReal hX t]
  have hbot : (∫ t : ℝ in -ε..ε, F ((t : ℂ) + ((-h : ℝ) : ℂ) * Complex.I)) =
      ∫ t in -ε..ε, Complex.exp ((n : ℂ) *
        (complexCGF X μ (z₀ + Complex.I * (t : ℂ)) -
          (τ : ℂ) * (z₀ + Complex.I * (t : ℂ)))) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    have ht_abs : |t| ≤ α ^ 3 / 16 := (abs_le.mpr ht).trans hε
    set z : ℂ := (t : ℂ) + ((-h : ℝ) : ℂ) * Complex.I
    have hIz : Complex.I * z = z₀ + Complex.I * (t : ℂ) := by
      rw [hz₀_eq]; dsimp only [z]; push_cast
      calc Complex.I * ((t : ℂ) + -(h : ℂ) * Complex.I)
          = Complex.I * (t : ℂ) - Complex.I * Complex.I * (h : ℂ) := by ring
        _ = (h : ℂ) + Complex.I * (t : ℂ) := by simp; ring
    have hw_ball := saddlePoint_add_I_mul_mem_closedBall hX hα hint hbound hmean hsq hτ_norm ht_abs
    rw [Metric.mem_closedBall, dist_zero_right] at hw_ball
    have hz_norm : ‖z‖ ≤ α / 2 := by
      have : ‖z‖ = ‖Complex.I * z‖ := by simp
      rwa [this, hIz]
    have hcf_eq : complexCharFun X μ z ^ n =
        Complex.exp ((n : ℂ) * complexCGF X μ (z₀ + Complex.I * (t : ℂ))) := by
      rw [complexCharFun_eq_cexp_complexCGF hX hα hint hbound hz_norm, hIz, ← Complex.exp_nat_mul]
    have hexp_arg : -(Complex.I * z * (x : ℂ) * Real.sqrt n) =
        -(n : ℂ) * (τ : ℂ) * (z₀ + Complex.I * (t : ℂ)) := by
      have hxC : (x : ℂ) * (Real.sqrt n : ℂ) = (τ : ℂ) * (n : ℂ) := by
        exact_mod_cast hx_eq
      calc -(Complex.I * z * (x : ℂ) * Real.sqrt n)
          = -((Complex.I * z) * ((x : ℂ) * Real.sqrt n)) := by ring
        _ = -((z₀ + Complex.I * (t : ℂ)) * ((τ : ℂ) * (n : ℂ))) := by rw [hIz, hxC]
        _ = -(n : ℂ) * (τ : ℂ) * (z₀ + Complex.I * (t : ℂ)) := by ring
    dsimp only [F]
    change Complex.exp (-(Complex.I * z * (x : ℂ) * Real.sqrt n)) * complexCharFun X μ z ^ n = _
    rw [hexp_arg, hcf_eq, ← Complex.exp_add]
    congr 1; ring
  have hvert : ∀ s : ℝ, |s| = ε →
      ‖∫ u : ℝ in (0 : ℝ)..(-h), F ((s : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        (2 / 3 : ℝ) * ε * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
    intro s hs
    have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) (-h),
        ‖F ((s : ℂ) + (u : ℂ) * Complex.I)‖ ≤ Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
      intro u hu
      have hu_Icc : u ∈ Set.uIcc (0 : ℝ) (-h) := Set.uIoc_subset_uIcc hu
      have hu_abs : |u| ≤ (2 / 3 : ℝ) * |s| := by
        rw [hs]; exact (abs_le_of_mem_uIcc_zero_neg hu_Icc).trans hh_abs
      have hs_16 : |s| ≤ α ^ 3 / 16 := by rw [hs]; exact hε
      have hre_exp : (-(Complex.I * ((s : ℂ) + (u : ℂ) * Complex.I) *
          (x : ℂ) * Real.sqrt n)).re = u * (x * Real.sqrt n) := by
        have halg : -(Complex.I * ((s : ℂ) + (u : ℂ) * Complex.I) * (x : ℂ) * Real.sqrt n) =
            ((u * (x * Real.sqrt n) : ℝ) : ℂ) -
              Complex.I * ((s * (x * Real.sqrt n) : ℝ) : ℂ) := by
          push_cast
          calc -(Complex.I * ((s : ℂ) + (u : ℂ) * Complex.I) * (x : ℂ) * Real.sqrt n)
              = -(Complex.I * Complex.I) * (u : ℂ) * (x : ℂ) * Real.sqrt n -
                  Complex.I * ((s : ℂ) * (x : ℂ) * Real.sqrt n) := by ring
            _ = ((u : ℂ) * ((x : ℂ) * Real.sqrt n)) -
                  Complex.I * ((s : ℂ) * ((x : ℂ) * Real.sqrt n)) := by
                rw [Complex.I_mul_I]; ring
        rw [halg]; simp
      have hexp_le : ‖Complex.exp (-(Complex.I * ((s : ℂ) + (u : ℂ) * Complex.I) *
          (x : ℂ) * Real.sqrt n))‖ ≤ 1 := by
        rw [Complex.norm_exp, hre_exp]
        exact Real.exp_le_one_iff.mpr (uIcc_mul_nonpos_of_mul_nonneg hx_nonneg hu_Icc)
      have hcf_le : ‖complexCharFun X μ ((s : ℂ) + (u : ℂ) * Complex.I)‖ ^ n ≤
          Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
        rw [mul_comm (u : ℂ) Complex.I]
        have h1 := norm_complexCharFun_le_exp_neg_sq_div_eight hX hα hint hbound hmean hsq
          hs_16 hu_abs
        have hs_sq : s ^ 2 = ε ^ 2 := by rw [← sq_abs s, hs]
        rw [hs_sq] at h1
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 n).trans_eq
          (by rw [← Real.exp_nat_mul]; congr 1; ring)
      dsimp only [F]
      rw [norm_mul, norm_pow]
      exact (mul_le_mul hexp_le hcf_le (by positivity) zero_le_one).trans_eq (one_mul _)
    calc ‖∫ u : ℝ in (0 : ℝ)..(-h), F ((s : ℂ) + (u : ℂ) * Complex.I)‖
        ≤ Real.exp (-(n : ℝ) * ε ^ 2 / 8) * |-h - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ = |h| * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by rw [sub_zero, abs_neg, mul_comm]
      _ ≤ (2 / 3 : ℝ) * ε * Real.exp (-(n : ℝ) * ε ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right hh_abs (Real.exp_pos _).le
  rw [htop, hbot, smul_eq_mul, smul_eq_mul] at hrect
  have hdiff_eq :
      (∫ t in -ε..ε, Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ) * Real.sqrt n)) *
          charFun (μ.map X) t ^ n) -
        (∫ t in -ε..ε, Complex.exp ((n : ℂ) *
          (complexCGF X μ (z₀ + Complex.I * (t : ℂ)) -
            (τ : ℂ) * (z₀ + Complex.I * (t : ℂ))))) =
      Complex.I * (∫ u : ℝ in (0 : ℝ)..(-h), F (((-ε : ℝ) : ℂ) + (u : ℂ) * Complex.I)) -
        Complex.I * (∫ u : ℝ in (0 : ℝ)..(-h), F ((ε : ℂ) + (u : ℂ) * Complex.I)) := by
    linear_combination hrect
  rw [hdiff_eq]
  have hvL := hvert (-ε) (by rw [abs_neg, abs_of_pos hε₀])
  have hvR := hvert ε (abs_of_pos hε₀)
  have htri := norm_sub_le
    (Complex.I * ∫ u : ℝ in (0 : ℝ)..(-h), F (((-ε : ℝ) : ℂ) + (u : ℂ) * Complex.I))
    (Complex.I * ∫ u : ℝ in (0 : ℝ)..(-h), F ((ε : ℂ) + (u : ℂ) * Complex.I))
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul] at htri
  linarith

/-- **Rectangular Cauchy contour-shift estimate**: under $\int X\, d\mu = 0$,
$\int X^2\, d\mu = 1$, and $\int \exp(\alpha |X|)\, d\mu \le 2$ ($\alpha > 0$), for all $n \ge 1$,
$0 < \varepsilon \le \alpha^3 / 16$, and $x \in \mathbb{R}$ with
$|x / \sqrt{n}| \le \varepsilon / 2$, setting $\tau = x / \sqrt{n}$ and
$z_0 = \mathrm{saddlePoint}\,X\,\mu\,(\tau : \mathbb{C})$, the normalized central Fourier integral
differs from the shifted saddle-point integral by at most
$\frac{2}{3\pi} (\sqrt{n}\,\varepsilon) \exp(-n \varepsilon^2 / 8)$. -/
theorem norm_central_charFun_integral_sub_saddle_contour_le (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε₀ : 0 < ε)
    (hε : ε ≤ α ^ 3 / 16) {x : ℝ} (hx : |x / Real.sqrt n| ≤ ε / 2) :
    let τ : ℝ := x / Real.sqrt n
    let z₀ : ℂ := saddlePoint X μ (τ : ℂ)
    |Real.sqrt n / (2 * Real.pi) *
        (∫ t in -ε..ε, Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ) * Real.sqrt n)) *
          charFun (μ.map X) t ^ n).re -
      Real.sqrt n / (2 * Real.pi) *
        (∫ t in -ε..ε, Complex.exp ((n : ℂ) *
          (complexCGF X μ (z₀ + Complex.I * (t : ℂ)) -
            (τ : ℂ) * (z₀ + Complex.I * (t : ℂ))))).re| ≤
      2 / (3 * Real.pi) * (Real.sqrt n * ε) * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
  intro τ z₀
  have hmain := norm_intervalIntegral_charFun_sub_saddlePoint_contour_le hX hα hint hbound hmean
    hsq hn hε₀ hε hx
  dsimp only at hmain
  set I₁ := ∫ t in -ε..ε, Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ) * Real.sqrt n)) *
    charFun (μ.map X) t ^ n
  set I₂ := ∫ t in -ε..ε, Complex.exp ((n : ℂ) *
    (complexCGF X μ (z₀ + Complex.I * (t : ℂ)) - (τ : ℂ) * (z₀ + Complex.I * (t : ℂ))))
  have hpre_nn : 0 ≤ Real.sqrt n / (2 * Real.pi) := by positivity
  calc |Real.sqrt n / (2 * Real.pi) * I₁.re - Real.sqrt n / (2 * Real.pi) * I₂.re|
      = Real.sqrt n / (2 * Real.pi) * |(I₁ - I₂).re| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hpre_nn, Complex.sub_re]
    _ ≤ Real.sqrt n / (2 * Real.pi) * ‖I₁ - I₂‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hpre_nn
    _ ≤ Real.sqrt n / (2 * Real.pi) * ((4 / 3 : ℝ) * ε * Real.exp (-(n : ℝ) * ε ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_left hmain hpre_nn
    _ = 2 / (3 * Real.pi) * (Real.sqrt n * ε) * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
        field_simp [Real.pi_ne_zero]; ring

end ContourShift

/-! ### Vertical contour error absorption and intended-domain uniform witness -/

section RemainderAbsorption

/-- **Vertical contour error absorption**: whenever $1 / (2 \sqrt{3}) \le M$, $1 \le n_0$,
$1 \le n$, and $0 < \varepsilon$, the vertical-segment Cauchy error satisfies
$\frac{2}{3\pi} (\sqrt{n}\,\varepsilon) \exp(-n \varepsilon^2 / 8) \le (5 - 2\sqrt{2})\,M
\exp\bigl(-\frac{n \varepsilon^2}{5200 n_0 M^2}\bigr)$. -/
theorem vertical_contour_error_le_remainder {M : ℝ} (hM : 1 / (2 * Real.sqrt 3) ≤ M)
    {n₀ n : ℕ} (hn₀ : 1 ≤ n₀) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    2 / (3 * Real.pi) * (Real.sqrt n * ε) * Real.exp (-(n : ℝ) * ε ^ 2 / 8) ≤
      (5 - 2 * Real.sqrt 2) * M * Real.exp (-((n : ℝ) * ε ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2))) := by
  have hn₀_1 : (1 : ℝ) ≤ (n₀ : ℝ) := Nat.one_le_cast.mpr hn₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_sq : 1 / 12 ≤ M ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hM 2
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)] at h1
    linarith
  have hden : (1300 / 3 : ℝ) ≤ 5200 * (n₀ : ℝ) * M ^ 2 := by nlinarith
  set u : ℝ := Real.sqrt n * ε
  have hu_sq : u ^ 2 = (n : ℝ) * ε ^ 2 := by
    dsimp only [u]; rw [mul_pow, Real.sq_sqrt hn_pos.le]
  have hrem_le : (n : ℝ) * ε ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2) ≤ (3 / 1300 : ℝ) * u ^ 2 := by
    rw [← hu_sq]
    exact (div_le_div_of_nonneg_left (sq_nonneg u) (by norm_num) hden).trans_eq (by ring)
  have hexp_split : Real.exp (-(n : ℝ) * ε ^ 2 / 8) ≤
      Real.exp (-(u ^ 2 / 9)) * Real.exp (-((n : ℝ) * ε ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith [sq_nonneg u]
  have hu_exp : u * Real.exp (-(u ^ 2 / 9)) ≤ 3 / 2 := by
    have h1 : (2 / 3 : ℝ) * u ≤ Real.exp (u ^ 2 / 9) := by
      have h2 := Real.add_one_le_exp (u ^ 2 / 9)
      nlinarith [sq_nonneg (u / 3 - 1)]
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(u ^ 2 / 9))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
    linarith
  have hconst : 1 / Real.pi ≤ (5 - 2 * Real.sqrt 2) * M := by
    have hs3 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hs2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hM_quarter : 1 / 4 ≤ M :=
      (one_div_le_one_div (by positivity) (by positivity) |>.mpr (by linarith)).trans hM
    have hpi : 1 / Real.pi ≤ 1 / 3 :=
      one_div_le_one_div Real.pi_pos (by norm_num) |>.mpr (by linarith [Real.pi_gt_three])
    nlinarith
  calc 2 / (3 * Real.pi) * u * Real.exp (-(n : ℝ) * ε ^ 2 / 8)
      ≤ 2 / (3 * Real.pi) * u *
          (Real.exp (-(u ^ 2 / 9)) *
            Real.exp (-((n : ℝ) * ε ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2)))) :=
        mul_le_mul_of_nonneg_left hexp_split (by positivity)
    _ = 2 / (3 * Real.pi) * (u * Real.exp (-(u ^ 2 / 9))) *
          Real.exp (-((n : ℝ) * ε ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2))) := by ring
    _ ≤ 2 / (3 * Real.pi) * (3 / 2) *
          Real.exp (-((n : ℝ) * ε ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2))) := by gcongr
    _ = (1 / Real.pi) * Real.exp (-((n : ℝ) * ε ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2))) := by
        field_simp [Real.pi_ne_zero]
    _ ≤ (5 - 2 * Real.sqrt 2) * M *
          Real.exp (-((n : ℝ) * ε ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2))) :=
        mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le

/-- Combined rectangular Cauchy contour-shift and remainder-absorption bound: under the standing
exponential-moment and normalization hypotheses together with $1 / (2 \sqrt{3}) \le M$,
$1 \le n_0$, $1 \le n$, $0 < \varepsilon \le \alpha^3 / 16$, and $|x / \sqrt{n}| \le \varepsilon /
2$, the difference between the central characteristic-function integral and the saddle-point
integral is at most $(5 - 2\sqrt{2})\,M \exp(-n \varepsilon^2 / (5200 n_0 M^2))$. -/
theorem abs_central_charFun_integral_sub_saddle_contour_le_remainder
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {α M : ℝ} (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) (hM : 1 / (2 * Real.sqrt 3) ≤ M) {n₀ n : ℕ}
    (hn₀ : 1 ≤ n₀) (hn : 1 ≤ n) {ε : ℝ} (hε₀ : 0 < ε) (hε : ε ≤ α ^ 3 / 16)
    {x : ℝ} (hx : |x / Real.sqrt n| ≤ ε / 2) :
    let τ : ℝ := x / Real.sqrt n
    let z₀ : ℂ := saddlePoint X μ (τ : ℂ)
    |Real.sqrt n / (2 * Real.pi) *
        (∫ t in -ε..ε, Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ) * Real.sqrt n)) *
          charFun (μ.map X) t ^ n).re -
      Real.sqrt n / (2 * Real.pi) *
        (∫ t in -ε..ε, Complex.exp ((n : ℂ) *
          (complexCGF X μ (z₀ + Complex.I * (t : ℂ)) -
            (τ : ℂ) * (z₀ + Complex.I * (t : ℂ))))).re| ≤
      (5 - 2 * Real.sqrt 2) * M * Real.exp (-((n : ℝ) * ε ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2))) :=
  (norm_central_charFun_integral_sub_saddle_contour_le hX hα hint hbound hmean hsq hn hε₀ hε
    hx).trans (vertical_contour_error_le_remainder hM hn₀ hn hε₀)

/-- Concrete non-vacuity instantiation of the rectangular Cauchy contour shift and sharp
variance-density uncertainty bound on the centered unit-variance uniform distribution
`stdUniformLaw` ($\mathrm{Unif}(-\sqrt{3}, \sqrt{3})$) with explicit Orlicz scale
$\alpha = \log 2 / \sqrt{3}$ and maximal density $M = 1 / (2 \sqrt{3})$. -/
theorem stdUniformLaw_central_charFun_sub_saddle_contour_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε₀ : 0 < ε) (hε : ε ≤ (Real.log 2 / Real.sqrt 3) ^ 3 / 16) {x : ℝ}
    (hx : |x / Real.sqrt n| ≤ ε / 2) :
    let τ : ℝ := x / Real.sqrt n
    let z₀ : ℂ := saddlePoint id stdUniformLaw (τ : ℂ)
    let M : ℝ := (eLpNormEssSup (pdf (id : ℝ → ℝ) stdUniformLaw volume) volume).toReal
    M = 1 / (2 * Real.sqrt 3) ∧
      |Real.sqrt n / (2 * Real.pi) *
          (∫ t in -ε..ε, Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ) * Real.sqrt n)) *
            charFun stdUniformLaw t ^ n).re -
        Real.sqrt n / (2 * Real.pi) *
          (∫ t in -ε..ε, Complex.exp ((n : ℂ) *
            (complexCGF id stdUniformLaw (z₀ + Complex.I * (t : ℂ)) -
              (τ : ℂ) * (z₀ + Complex.I * (t : ℂ))))).re| ≤
        (5 - 2 * Real.sqrt 2) * M * Real.exp (-((n : ℝ) * ε ^ 2 / (5200 * M ^ 2))) := by
  intro τ z₀ M
  have hM_eq : M = 1 / (2 * Real.sqrt 3) := by
    dsimp only [M]
    rw [eLpNormEssSup_pdf_id_stdUniformLaw,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (2 * Real.sqrt 3))]
  refine ⟨hM_eq, ?_⟩
  have hmain := abs_central_charFun_integral_sub_saddle_contour_le_remainder
    aemeasurable_id log_two_div_sqrt_three_pos
    integrable_exp_log_two_div_sqrt_three_abs_stdUniformLaw
    integral_exp_log_two_div_sqrt_three_abs_stdUniformLaw_le_two
    integral_id_stdUniformLaw integral_sq_stdUniformLaw
    (M := M) (by linarith) (n₀ := 1) le_rfl hn hε₀ hε hx
  simpa only [Measure.map_id, Nat.cast_one, mul_one] using hmain

end RemainderAbsorption

end Papers.arxiv_2208_09534
